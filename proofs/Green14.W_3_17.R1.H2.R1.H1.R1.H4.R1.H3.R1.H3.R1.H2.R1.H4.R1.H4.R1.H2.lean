import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2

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

private def cellTable : Nat := 0x40027e0017100107800819e879e00030799e580008400038f1bc4791e180012c0044e0021a779dd80008c00014edbb4771d980003c00000ebbac761d5800871d474e0020b0001d3a2e81d273cefb9d00006800021cc72e00210729c98000fc0005e00212719c5800891c470ce3b84721c139ae01e06fe0006e6f9bd8006b1bc6ecf4b747a9b98002e4001f4dbb6c6e1b580067c00360d9b650004d362d840010e001b46b9ad8003b9ac6acd7b55000a780050c0042a001eb000f734ad21a668cd3b45000e3342d04000f0cfb3d0004933ace1a866cd4b346d1998002640011a0011a6599532eca40029200147000e48001c4000a2001fc6398d31ec619062cc8b1464989326c44002c6000d8619858003b4002c20014d00041302c01825fcc1afc6117d30ebe1985ee000f7000b92f2bc4001ca000410001980006400056002285c9712e6b81745bcbaadd0001c8007796c5acb6ad5000e02d2b4400154b3acc5d9652eeb24002ca0006d000df2c2b0400314afabc5895d80035400190adab4571592c6ac4002ce0005b000f98001395454caaaa5000322a2a8400384a7a9d0004529aa615652e0019d00079292a414a51e00069000ec8001ac000a4a1a845114128aa04000f6000724f93d27e9e4001b89da75000c0800299384dc9ca6c519352ae9a17a4ce000d1000562629840007a0002c4b92d8001312c4ae00219001018000440000c93a4d0011624a9212848c94a45000138000112047e0001e4791d8007d91c46c90a35000eb2328c4000c48ba2c4a9158006a91444e001d1000f18001591043c88a1d0009c21a8611242c97a150007380036c001e083a0c42105212824002da000b04090180048c003707f9fc400fd8005640011e00205000f81f27c4003ce001ba3d8f51ee7a400402000423c8f11e6784000b2001f5000221da760ee3ac779d43e8e91f6740fc39e000a5000501ca724002960009f000ca1c2700e237c719bc398dd2066e40012e001a7000f48007ec0042e00014358d51ae6a400418699a5000148007fc0006c6799c340cd1a2660d832e001cf0003a192640ca31c6c98c368c58002540035061985000bc182600c42fe000c1000c8800688bc2ee0010e2e8b917a5c0be2de00193000ae16a5a400262001ec2c8b18001d8b02be000910003f800150ac2ac569542b8a916654400276000b2298a58005f4003ca001d2288a1800170a027e001142789d1464e0a426c539342d8991b64c13225e000a3000408006689424c4a9250005b8002a09023c4891d000618005d4002a4459142308911a4440037a00047000f010a424000904190500033102400861fe001561f87d800434002fc3d8f41f07980061c002f60011e1d8750ee3a0781cc438e500067800328701be000bd000ee80046400068358d41b0698004d86819c368cd000c70ca324002ec318c41b8618002bc00112001841785d8003140035c2d8b4170590be2c40019a00189000ad0aa2a05614c2b8a4180510e2284001d6001f9000e509a264003a82589500030092244000be000250011008a224004102188411841800768400fe001c40f83d08e1e4002641d8741383980057c0032c1b86d0007106a1a0380ce000850004e062184003320010a0b82d8003482c0ac178550007c8002d02809e0007d0007f04a1202608c148440c8218002fc0036e001b20781d03e0e4002d2001a0068190360c400176000c60581502e0a40024a001cc048118006301003e0016a0380d8005bc0034805815000978006080801c0480c030050260202000c2780425801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40021000500000000000000000000000000000000, 0x58502a04800200000000000000000000000000) ∧
    ClosedState 279 (0x121000500000000000000000000000000000000, 0x40058400a04000000000000000000000000000000) ∧
    ClosedState 279 (0x400021000580000000000000000000000000000000, 0x40158400a04000000000000000000000000000000) ∧
    ClosedState 279 (0x1021000580000000000000000000000000000000, 0x440158400a04000000000000000000000000000000) :=
⟨(br 161
(br 151
(br 135
(br 115
(pk 8 22 0x3b2ea737e0deb45eb778e1b2cdd4ad6a7ecba331e29ede534ba9fa320e24d2e337cebeb478746a05f9333edeb00ae2598b1965d966fae86efe23cd6b74b8b3a7078366a3d37dd233274e389fb533d76f126fe41b496f321dfa6338b2df2e5d5bb8d12322ae3677cba2f5c783efc68c35dc477e2f2086c665ff524bed1f0f0cc3a31af07a843a9a97537db52baf5a750f47275eb3843a353343c3f816a75b8e90737d16bd2ec3acf4734a0fc9)
(br 123
(pk 8 32 0x1864bc1b0d923e9645ae8c2e1fc02cb6a034eafe194ba0c96c9c132a390ff5b5f3f4642bc3e9c3286007069d74e6f5985357f43ddccb60a088ec95fc1e30d930f65bd6b779becb2d7c571690c66c153dc419c4a0f20f8792d82d7dfee8ceecb1b17a86883bdfd11d0c97a332ec923a0f7591885eb24bcd6e1b2be9d3bb04b221c3218cc3b5e2384fe857affaf5fd0b65b24cfbf533a99dde4921a0f6f87ada8750f5bf7baf9)
(pk 9 27 0xef01ebc0dedd14aacb5bc0bbf188cc82a2bf8cf007ce8b41e36d491e5ceb3a3171e9be8583ad083ae99e9701afe7584a31746e321acc8e1eb01904eb18aff975202d2c35c1e41999078b862c15c743ded2be5da16e3218cdebaf2bc7669443335ca77a49146cba7a696dc428e5d1990fec33678d4d6d7da95bb8d448e5724ecd2963b5bf1a8bf381bd797f491ac36b77791c8a1d21a0f43c6777bac9b747b7491d9eef6bec7c9a9fc1bdf86619aa98fadc01ea48e35afc819950f39da6473b4b9481afa171b765bb37d96bf33d754e0fa1e172b6fcf6f5a2d9683c1baf37da87aaf3b47bd7c05add5ea28e39ddf63fd4b71ad4e67ba8ae1d5fcb2932a9968e959574ba463b486750595ecf2a9a42e7b534bb0c96959765bba8391ee96eee9aa285b5fb98328788f36bd4ddec33bc7887afedef44e83a2b3c769a5236be21e9d6a7ad25862ba476e51bf917de33c92f4c953004d7d545d4ea2b702fbdd514b98d463dedd037de17e92f63c3391d4ced134bdc1cf33e1e332ce1835b992d867f187a895dcd470457ba60de8b4572c15928dd2cbe62cc590faf30d448683608cd5ebfba8ef9)))
(br 123
(br 169
(pk 8 21 0x4462fdf7311d9b8dae24dcbfa2dab07917e480e8e3325c060ddb5c332f042c9c511a6ae2c1658ae9fe8c27f7b05dda1bb33a7cf617f20044fc1376335cd3e0f85def8afeb02e97191f93d76ed056fbc1748b8cd1f925f68581d073a3a3c1bf90617773cd6fa90683c2e977da467460e3641bd64bbb80c23288713326972f587db8bc9d1e0bbd5e5fb26476f0d47b9701baa9d5e4f5b23a1071e8c6b96bfa46af27c2f)
(br 166
(pk 8 25 0x16d9ef2b75f45721e07eabdc7d69e1fbec5c8d6e46b21e415d85b71c01c92c801b8bd654f59e61e03324823f18b3c6b00cc721ec22ce0c3f00387cd5f96ec4eb75b30a0d9eee9d0d63f79bf86b7d87f2090327f53afa97309d677dde21e118ba750636235767730c5e07d418d17abb1acdf11fcc1afcd34369e323f2feddfc35ce85a43e36e20680c8d2a5ff249ab8fae7c7d83f7ec90bd1)
(br 167
(pk 6 20 0x30dfd922d4d1543fcc85ed05cc2f6a0bbcb32e37eb781a3f9fab69d06d68bb332b46c9723835d4656e87bedde9d210d8abd8840618fa0bcd93eb)
(br 210
(pk 7 19 0x136febb64c3c540d2b0f127eb353bba3c11767d00cb223808f662f684dc12a21c379673a7109987b77a698c1862eb068795f25925d1bcebcf6c98a8435f821b64a9c8c8bc66c27ac8f6f)
(pk 9 30 0xb3b87f18e59dfe8bcab8c582062674e1732d3a3f867f67daff5a0ba3802c4b4e63e873c2fe254d2ae77cee05e799e666b268fd17b52c1189dc04c2153048efb6a73cbb466ef33c62f2118d5f069a2337cd2327bd6e610942e10c68cd922e68bda68d8317860e4a9e785dd189de5d4fb471505c47a786ae43247018eb24a6e3041bbb8fd9bc4866e1180c03ca86b13e619b4ad9874c2e6af92ea0c624e1bd1137a673c433a7463381c0340c2bfec0e851c9bcb84903803fb69486cb6485e88231f8b3a3adc4ec177306fe7b1139e651703811dfadc4ecb5b7526ebf9ec6e0c3129d25f6ad2398486de1880319bccee0d60c1a747e2ab88b929c057ff58fa1f4578942e02ca2bf93219571f6f7d4405a977c5e42f7b038bb57232a3cd1242ed182eafc111f24c9bf186a2c92bebf87f6a4ae4a8fa7706fac5112afda93bbd63ea10d6b46c665fd842481d9358e35ab44e0f8cba8ae2e416b630a11f54eaf15ff0f66964d39d691a9bed96bf7ac8e032e2651927ba9edeb609eb2a7e59c7b35afe338cc03f30f)))))
(br 143
(pk 7 36 0xd48bc7a6b74df2ae05a5d3e5d4727fa9dfd253fb3cccc921de89878f3c82af0ae8683cc466be9beef3b92aeea4b3ad2e7724b8c76a8a0c15e6db9df7d91e2ed8a7358f862a373223513d8da3d14b21d19dfacac115)
(br 125
(br 115
(pk 8 28 0x1251aff5fae2070dd63a17a6aeb28bf239ad2b6a46618f3e83d0f64887f58b03d35789dde1e4848e59d165baaf4aedd461eaf1f4ee492128b9d078fa4971ffafe1d6cfec34f9e4c70dc6fdd1ce38d100875860f83a17a69fe104c69e53a6c713831199dd7fa246e544674ba9725932cfc5831f287cad3c8b3cafd3d356e6184fce4b29eccdf3acf876e93f9e6fa5d51534715cfff99ceba83c92ef64afef44f07d7a644f1ddce421bd37fb5f24af482e3fb)
(pk 9 29 0x13ddfcea6bf82b1b0f22e49eb83d2b7d9a4cbb70e3e6d7c651e46de983061da215c32f66982c34d75339ce38bf464b22a83cdf4f9769abd61f189ce71e8cd1aa29d4f862f5a790bc14acaff31712f6e38082564d4c66412a83c9eb9c3c4f1d5ffc862189340506c15b9a6bc6b5fc3183d712ca7cbb8b01c1883d7b9d861f0df1be1ef97bfd514254d1957a79350b5f2effc6f88b5e170c307b8c1f4f13efa2dd8cd06495ea2abc6e276c91643ae741ea651bd472bccebf39d82d7defb8d1e0fabc3a433a0efb13bb8b8a0d36bc454254c25d65afa616962cbb5fcb215e716f44b2c98fabfff93a7a3a51d7f459acff59a0f1defc6656a167d93b6181dfa2e7785d245ff9dfe9d2111e1e59becbdbf41e33a639d06bd1706be983ce7598f5e62cc5b2d74646623d788f6e367a6bf5ffc945ce87afc920758ef7dfe15194eb26bf24f4a0f458ccb27b29fcf50eed1cbfff93a7c39c2e82cb3bc6847e77af04c13b39977d19177d471237df0ad78844ffe37d443e15f2658ed139e9fa07c9d46298233590f463cf9340e3307d3e0bc3cb3166591a1f39cc4bfe0a7cdf5329e1f9a7e5))
(br 121
(pk 8 27 0x154efff192399b52a607d3d12770c9c47741c6954eff25fc277e4ab9558218bfd832e77cc1eb7d0ca7f23f38a3168be53febcf37479f3b986a4e3dd75f24fe7988dfe3d7fe92afb63053d86af419dd1a541079e6baad9c268d179df21e032682c2b5ef7c1c7397fe41b7987bcd928b35d5ff07883c8f6c11f2c83c3ec987abdde773c95feb3889e471f515e4ee5563e43d95e62e832dd93701cb4cb8200b2575246212cd2e7d4af19b2d7f4b9dc8d6173b954ac58a313b578b48e4183ae6c100e57aa4cf5bcc6203e08cdce8bf614c1e2dff1e53219ec8e1745609be75f319d0b1d)
(br 115
(br 117
(pk 7 22 0x11197a1aef53d06ca1def9c729b52233d29a7f29bac536a4562793b2dc45f9dd71b289ddf840fbcd689ebbe8cbbfea11375977e758d9eb41e4fed5c81a0d7edf2f49e8e0f6fd92ba47208029e25936f4eb9c738e9836c0cbd58ad572ee52dceb23915997d67c7495f4482b7a9ae94d0da867debd299e87bd44bb78f)
(pk 9 30 0x12ea68ef698418f383976c9a7438faeae745f63d663e677c794ccc92096dc570c67c51e74ff53b8837f3d79251879d23627c1b1067d12a29f94ee8bd06f5bed1e6ac983e34181b298e4cabafe5bb83d0f7ada99aea332981f8934c19757641eee4d5e90caa2519774a72e5527d126ba82c2c5625a2842f72a5cd4ae54f273e538f22f515d41a3cafa3833f32141a272477750947ae890f46a69206c0b61017451e429a4f86c84afba359ae2c9b7cf10c8f20cce8a7d6e32475fc0efb578778cbaca7ac1f21ff6eb4d2e431903edf2697227d55a8aa9fc97be89e921b2fef5c46a23ccc45375bfbbeef517d907fac679e41e03b0bb85fe7c7d57a9dde1b41efb312c9dd0f19add94d0f1f4e241f1e18becbb23a3d5e01648b76f599bccb30601d840241e35b52a30f64abcb28fb78b1df2e2b508c3353c4f4728c49eb41e0211e8bbeea653d663f627bec85be7ac9b0fb7166878d86901af20f64d7fcf063e38f3a34ee6fb3f2aec015fd24cb8fff))
(pk 8 30 0x9f5b8ed2beebd7712cafec1537f8cd3f9d3de33bbb53e435d3bee6e2d0cffaff171a9982e4ecdf27f246a9f43da55d6a5faa7475b93f14c1af11e99ce76cd1eb6a0bcd3534d443d8f19e9ff0c9b4e3357971eed4b75bd13a05bab26f41ae7d740b5b84ef2ceaf65bba4d1e187a8ed4bdaf510d8ccea9f8be6257753e2a07973158b0cceb2ddaafd0b0a39b4c83ea2ddadf45bcdbd3d75e7eae8712d0abfb3e45b466093fb3d3e03d7601fd45c9a0b1ce7ac36580b3b55e8f944684135cfb3dc65ee0a2fcc79cfe53cfd9cab859a745a7cc28a661da7985efa7ac77c1f0f188c26677a1f4e8a43d1c87b7d7f57b3ef4006e6e4753bd6af67a286b332cb057f61def4e644b286bb7b664734a2bd6af2ab2cc0ceeee8a70b5d8b0ecd4f)))))))
(br 157
(br 199
(pk 7 32 0x23ecb532caafc83eef19b3c60b527fb7656a6d1f46b923760f967748f4f65d8aa7e6450ce9a8c6a6dbf11d76893466bbaf8d46ca2879e5a8b9aba9a490786e5c47fb2ac498b59e3d42d36e63716ed483a1133c8b4851aa26fbec1f1f59e1ba6cdb1e9580160946cff28d16bd679ab24d0b5f4662091e6becdf211acb8fa6d2493ef4544ee719)
(br 143
(pk 9 28 0x41f6ea69a20f1ea993d56af016313328ddcf20f18fac373507aea993c575c4bb7aceec655897437daea9b193ee629b1b3df71a558e813e38796ea6a23141eaf2f61e771721d2b6cbdc120ffd25e285ca21b9b0369b379453ab2785d15827b7eb29aa39af83fc6af5963e8aa1e2d55938b21b3b86ee3457e93d451a67269362ce0bc3fdef1cccd261703973d80c9bd2863019ec5c599382e97319ee483598e854b3918c66218cce9936c1cb33ed89a03f58fb83b725c0eb6274d8753c1747002ee097ed736a4931ac82338f7d1c1c011afcc55f2ca661330ccc23a239dc3a2ba167d00627350b9a31f40b5cc36a75b65bee0c3353a0d26ac83008c4f64b92f075618b7da95b0ebd63315af00b0baac7dfb4bafcc269199abd663878ee611ad17875e63120a0c0bfdbbe5edbd56013ad06590957a57255fd93d1cd0b19c8e7faee9a3126ed91cbd27352aca3079ec62795167eb83fdc3d34aeb4a2a472496e985d146746b044e9b8f)
(br 135
(pk 9 27 0x4781cba66b8b29657a83cba8b564aefc338780e60dda203af4ce35fba8791f7a2e3cee9e62e55daf81cd1b28d344c0d8c4d1d5d5153198b51ec93aceec76967bcca4d6799f82f58cfcbdf3ccafc1b72dde7565b968b212a496e02c623fa68fa473ad0bfb0675663072f5083305c3c3eb6956f22187a0f4d67e4b5002bab37d95f0eda91ad56168eabc9738eada93dcb29dd7484cd92076c28e2bc6735a955988c631bb894c0c1d5d9373c21fd974d4f9658b779ed43da655c5733cb471bbdb8c684ca6a55d3a27d9f6c605a46ca8f2164cac4224b1935ab52f3198879f2e16ef3cee631990c4345beb2878c9f599266634ba1edb6c592398f2995096eda81dde650f8c447b6b98d698b205e5995250b2fd712141e9ad5d5e2b8c54cf6ef03ed7f4b65147c96be5131e089737600ef56da967a9bd69b230cdb3f8d5451d6fec128cc9764b5f7c471951da8aec15f87592d7d118b8b6b255caf976316a59336a0d0f41ef7dde85bcc5705763212edde4943deba233535fb7c3341e171b156d5078cec99ecbebbd066aab53b649ec5c660bd343c3be47ade70594dfb7f7)
(br 123
(br 117
(pk 7 18 0x19651715659d6c95b03adc5b3073b6319bd683d3cc915298ea1f360bd103a2e7af251cd6cc1b76a318749ec933afccd45eb55a1e0724c59633ac03e0ab6994da329bbb05c54fc76a7f268ac4605cefb7ce9b2bcc68784a3f6cd6f820acdd13d9d605efd94caae2f72af45dafbccfc3fb627659ec3a9b3ac17a25eaac1c173383ad8c0b64d0fc16a55c7347)
(br 166
(pk 8 22 0xbd5119cef8c64e2ba469ad7dfa512acc9d6cb0b89d35fa312acd653a0c3f358c4c635be9573be171af9d12ef1b76cba25f49dfa346bea2f2be2b8d70f09c7ec0c4a157637d99c358a83e50c4c51a2b804ee83071fab1af79670be50fe3559658c345af993233ee6fdf2fc5d9d664f3850f1dc059e2b97e3123a6cd56efd2c86ce14693e687fca73fad08310c7570617352ae8bf2827cb7ad7d2339f2c0187bd69b7e99b80979cf6a6cb858a6845c8c48ecb55bedfa17ca9b8e63bedf)
(br 183
(pk 8 32 0x1fa419844eb70ec5e99b99a69655e546d859958c920fca925fa5303ceef3070f58cd4cabcd0f3b9ee6d7bf63ce6e9d8b396642c5c3f4f0aac86d6e65fbcecb710a381ec71eb87abcc6491fc172f7edd60ec2e3a4d94c8f949b0704a842b63cb994ce4d8637593c851c661d6a1abcdf7949fc6659afc2eb1cca5d36e91fb6661172bd2481cab908c5f6661fc41998b331631aeae40cd2d28254d1d8c2f6538b8667b34b6617a67d86f2c832061ffd673a3936fb1379777c8c4d8c58ceef5906bc066565821ca8f7a599f74d6f7acc62dd999363119a466357b3b4b96738f994c62a24e5f9906f58cdf663bf11dde890f0afebc9)
(br 55
(pk 7 23 0x2b4c566ccb4d6cd1fd87669259951c859b5ec9b0719c9bb729fe865d6cb24801994cfdde8a7363dfa68e4e192b51d56518cc0ebe83ef7c3a4914fee1623db6be19bf0d96f9b10e5d129e489b0de52b4ab2c3a27648b8e747372be946fd7989d36b737d6c3ac95fb5)
(pk 9 26 0x1ce32cb1fbf4494192e4f03bd65347419064702ceebd0b9f8ab924d67d9982e5572a1998944b3df48d6bce0950f009a97719b3c2b0641ace1c7d099bd63188d6cb355b93d6c1f83fcf4c8e31a17adfa9b57cd39d0b5e80f39cfcbb0dd99d34476a0fbf55e9b59ca43c87e79875f01c252361ecb6f9cf7304f4c03511065eb7d6caf95765907342ee7128d600ccc49b2654ab87bd63186756f5a492e63198c47eb6b76593cd6fb949b43ceb1f425738ae83003ca6455e89acadb409c07a17ce0f8b336cb15579370f04b5673a1e2f94d63989597e9e542b4ceb21692129968e4d8a311cc8332b367b9f675358e0381e19128b3bb8ce156f855ce7f949584a37ddcb77444be532a79b57d65c2f35f1261d2c96ed9e3ecad0f30908051a776bef9ce5326de80e87954d9efd12ceaf558cf947be0b31a68b39f83e5f8a903559904a3e8aabd560115e2737ea6e1607dfa6a174daad2b8e67bedf1cf0b88ce71d7afcc43e1633c9)))))
(pk 9 25 0x2345aba496790c0e8f42d763f6795c9df4792466606590b7cc0785d3234922898f755708e70b210c8d2864b531ac922b953c9fceb47affbc6321206cb419df4793f9d6bf1b04225a2333b9676a4ae47d0ddb84fe3bb6321ca0742da9fb2faf22d13b0daf4650b79bec9c12689681da8ab8abb0adcef8fc0b1c431b467d6a492679eb410c2831ac9968d643ca9dee2107a0c56359302c8e03d7d5ee50dcd4ca640731bae506f31bb1692688ce5ccf104b4d50b4bbed1e432b6cfe83d9377b52333b976bebcb2c831d80e4ebdca42da93f83bb70c46c59cf04a55e56652132499a1761f4b3e545ed4b3c32e72d832de34858b5571c223b18d6c9a7877d8cae09463342d57c55fd63bef59504b0f0b72441add1ec94d5596a9cc6665d4d9a8b464079be490b4ab2639875906572cac19ca36da0860f791c492bee51547b2462bd79a5683063cabd29e0ccaab90a3e345a9583dba0f699f86b9a8ff22526b501)))))
(br 166
(br 143
(pk 8 28 0x9f26c58ab37e6d0f26fac54eb8f0e98c8bfb21f2ef3018c5d3ba27f7a2f37d7a758276e4fff90f970afd8f43a2ce3c55c275635f5d8b37c3ac76c7547becbfb72de2f5593d7a6ce7c672e9bc035521bf471cf1376c45aedcd8d9649d13cca716ff27c4d234b9edfa37b4a9b3beb74713756cf18a698c7aa2f34b91c9f14158f2726e509cb22e16e69364ebd87965445a830abdfe4d3c04b4779b510fe590b6e677c018799ccbf59cd3ac2ce5ce1832ad1c5dbdf1e72e4eb98bb18758061f232f56f2c6264d56413e8879855764c57cd677ca8074d9d603cb91d8efe9d26fd65bcf07d9b77adc8efb009d3fa748b9eceb17eb308254c69eef5b1aef59e9d9f0b48317278fa9d53bd62aef22f0c736fb0735c75bad8674f18e0c267daaf7f9348c6b1df7)
(br 135
(pk 9 29 0x55c170bbe45d1798515552c77470dc7d217512eacef498ab6e19970caad6eea630b8d82e5d9753238c75bb26859df2ec935e914f42caabd69d5bbfc5be534630bf7afcb7770058f95771ca4d75c909d0101e57cc37a0b907d592e8cdfa718474cb4cbdef075761b5b8cfba7c7381c4b7b3ad36943a75aabbc775d778c52b37daf8b8ab7b1e036aa49a9a2bd67723967756e5d4be493616518b37aab7b995faa6a737c7abd3de9da687f65a2bbc0e0ce369745e01ae2695323a2b3d7b74977e8dcee37f245fcbb26dd097417ea771eae68abf6317aeaaae33b98fb9c5a5967974025dc9659da3eaaca37baecb29d5c7239852bbab7906eb6763153b0febeb2c87a4cbbeb2e9bb01d3fac731946f71690f515fd953a01984628bc5a591ad9f7a5dabf25e916e86cc7d2e3eadc9dc90de7da9c64737231d12919bef76588f447aca0f5d68a138f24477586ca76e958eff79458d353e2116ea6f5bbe8befd5631cc7ca2df169741d921e8b3a621535be4cd29a74eb2778c36433e27d66abcb01d3af75ba8a99b39a402baab4711d8da8d4425198d3f7e644203fde67a1bf10c5e9f352fe8cbdb)
(br 123
(br 115
(pk 8 21 0x598d9a6d0a8df8b9bdfb1946172e4329b53be2cd937acc6d5cd26f9d68bde5373e77e5946dc6aff095cef34d512ae633ac4e971b06ba67e3190a2342f3518e9bfd1c3f41b570732ad8de52b2137c4e5fcba2f2ff2c8eb73ac87d4bf156c23f2d14f5682211dd969ebb8bae539c6c1fd587f7ac0231e58799e419850f7ac628255b18c771c3236ab85a41b18c53a1b094572e79eb267984a94ddf18d719a1f67c31c9fd99437e26f455961b7496b2bcc27636cfecfb6e4630b50993eddebf88cbf073ee6cbf03a6e5ccb4dbbe985a45f7be4f1d97d495afd96892b97915749a5366fa2f19039f8b7d32df7e7d98ef4bd8bd2e1b9f10a6c7ea6ea9f10c6de7fd3c429f75c9)
(br 108
(pk 8 31 0x104c59cfed377af7cbf0f82a849c017df53ce9d812a0e764fcbb246a3a1f4569862b8a7d7d28c3a2baaed99d2d24d858df42cdcafa6a694b8752b6cfbc09571bd42c3a639e6649f38592b9b2655cee2ba6bdf191399c1ac62ab73ac7648a34101fd2f3530e8c9a83963831e16a76ced921695417fbcc677501e1d4308255c4bbfa461f342c6710593078bc431708bef53e87b9cb25d81c864d2741754de53cc1d9ab99c2c942c672aeca79f52ce777ff93a9d5cebfbf5943af3a6173f15794cb931f40117fbd5dae6593efa99512ef53b4da132af5132e1d3ed1264eb6fcb459c3c3e9d4752b799f04ef7c7fce63e709becf1f4b32115d7f31630549c84271d0cb9327569c2a758eab7ebbede01e63ea65971b)
(pk 8 25 0x1d4360779ae259eac0fcfb565a55c1ba32ae1e16e4c5ea1ef109ac5930952e3964b377c7389457df0b4b39a0d69764d0f26f2dceff011cdc2c9b5187fd185a3ff22e0b3e5429b746c9a6a235121e4ceb2ed3a615c75fcafb3deb4d2d3be1d532689ca8c7e42cc5cfc138bfd946defc632e2655da36f56e18fdf9b4ed5bb9fea285bce4a7c1f4040089481bcadde68d2d17afb5305c1cb4f9fc670b471f2710e480238ac862b76b98772d746cb1d1ec0e1c7dd1b3b77ae6cb0e83ec94fe006415c764bf4c2021b6be65b1e7cf264c3f904b23eb24c29d9f67a9d562d79f50eec97daf5734f96afc0793fb2dd5e73613a3a75e7219f10c19dcef3acf895567be4e0739f257335b5)))
(br 159
(pk 9 28 0x3093c7e7993caa7caab8a3c3edcc3f278f5de8f4b26c61279a1853deb4797be4963f51739bc5ef94d8fa153f1063d35644b128fa849d3d736be77caa9f27f7eaf47aab20b25defb0384aa2970da684e64062c85557214b85d92ee2cc621fd0b0f41d4436b764d3632ab4b8fa2af353b3b97d8b37db9cde3bc7a7c043bd3fe41fbd1dc9c4f3f1dc1f2ceca3f075d97ecf558c2bf9df7ad0f446cb00add4ceb25efcb3420da9cf884976147003c0f4d857e7e0fcb3a655515d8bf977799196ab3f478c9be4345e7591d6e1bea1f93861ab2b9208c447e9ce15c70d8559cceeb8f0f1e863eb2dddf0f7262cdbff619f472d7ebd79804ab2a2b9a32690e504ac995f2ec0317802ca4e5e8ffc8879b928deb2bee979ef1b3aa8cb994079be1b92edcba47ef2fb2edd4cbdea61b9f4f1de9f011fe4db)
(pk 9 31 0xea06cfce99d6cb23b8df6b7ea1bb9a5d7aef479767b93ed5571cf2ae85a698c82a7677169377ad3a5953c6b262ad9f4cc4ab835b957452b06b3e9041fef5e8365400ae356c0c7a553be0fa6b9a59e50fc9a5ccfcc48e973513b6ae34635dc4ae47afabbe65b726a5c6c4f1f996ffbc55a227b1a3e2c8b274fc9e0146ae20722e6e491665903ba3f5e95715639aad1e77dbae21ee53a9685a8e1689c40d557a9e4199566c7e43ab08041b318d421d53c8ef33acd659ac753039d68f27b5f242fb79a69f69fc1bcb20a998ed8fa3890a3ee8d75f0c46e3274d6e610f8f34f339d4aaf33ac476abb0b446234a66b65b3d2b0da2fb6bee5452fe5c79db326506c6b9a410dcae5178a61ba5edf19de64d515717be3ea239b3d97ef26f2dc7197679014f0826ba61aca936e632a7b7c53e3b73cae79e193e91a86d91f118ced2ae37a0dfe594eb23a9bdf1f51e1bb3c254462e5b38fce48634f71bece3cf1945ebd4da3c8e3b9b769592175c403329bcf68a7e2747d535b967e6e309407b286ecffd9f)))))
(br 169
(br 135
(pk 8 26 0x4b82e4b7d8972e3df4a56fd321a4cc50fb7bba8e30466da4b4d71bbd7f6e2ddb72cc1a65bba5be0ba97d55427f3ae4ceb5bfb5142e9d0947d6091db5deb8a569b1e4d433b8c64537bdcc50dafaeefd07197795e6ee6a75eb1998c5a9f2ceef739da0393b0c81d4611d9696ef4febf2e9dcaa1fc5c42c1ca776882e8b2b114769462d0b9cfafbbd8e738cdeb5fc93608b4c69f41947e6b701dcfd7c8963691fae4996797da9a3afc3632352dabfa7571cb364c3fa0dfaf35364cbfb87a36adf8df6ab094c6473ba7582d7d44037786e1d6df00d82554fafcf69727f7b563bbc371b5c4341bbed45b30db24eb74a28e534337d6e223f2f5a3deee9348f492e35325a160d81bc6866307d47bc64d9bacbdb)
(br 143
(pk 8 29 0x3f5441ca8cea66a5979a3c8e0a806efa74b7d39b0adc719ddc00d4e11add837937769118a81e00dee4eb1253c77b70072e4fa3859cd91d6e97a200fccf69e77eb9a9a7dafb96e153796492433dc86e01dd12e91925e6474f80d74a34ac371bcfa5fdb2dd1e01c5067270d806fd0dfa86f13806df0a7e6da88cf38a5580d1e1b2cadc3721a88de2516d141d0bd711bb58e6a5907cdf36a16ea31d118fa3384af3e3)
(br 123
(pk 8 23 0x1ddfbd2f7cab6a56369ac7be0328fdb363762721664e75d92b6a738da9ffa8ee152ce0f044d8b9f9373e3ab6a890b775b8c8fd931ac3e00fccea7e81d12f5cd83e7b931a785a2a774d0acf8ef1cd71b62d9acc7c2eb885aee19b69760ed1c36f5a21ee2f3ba6ae2a6d4359dc1f956d42f2cd370477531dfec07961f49a95a8adb060d6f26e4635473d73e970fbd49ea7c910b772ec7e23803fbe5bb836ae915c13687e4915d36fe3b9a99892973dadc8e2a9b15de7d45399805d4bbb624adb9deb4d919062a4d919df368163b99d78c1c98d79e7fa316ea6472785cf36305cfd5f8285e88c9b05cbf4fbe92633299f96e882f5e5f495db0bb2c66b1daba969345c936dcff9)
(pk 9 32 0xcd3a5973804c2553557b52b72ec370c983855efe7751a95d89487f9fcbb3495f5cd139967a264d64a26b7f5798deb26bb935ce552d55888d0b6cc866944e695aee0c9a57c83b277da5c6ae332d4c6bd1b248f471beeb901e2512d1fd4eaa6c677dd0456bb19bbd123c5a6a63a56513f20c9db40cdb4b484b31ad3ac971bd61c7c66e8e6129763ea6986e27adce6327c764927a398c6a3de2b93ef331a0cdf4736a41f55dd38ca89c5afb4bae2036c3be6df85cda59cf6533f4b9a99327164fa19dc4768c9998b689de6c79f30afc7bcbcd5e7e6f3a9e6c9a2b73d89d153e6459f7ca64f21b5f03a5caaaf350dd6e322704e32ae49e17792ce015ccb2e771a39a5cd4aab7f3c11b5ef8033e8579d5fcc242010ff8c5da7436b7579095507823684f3ab72183e6a3e86f9c2732a229b6ac9066f0dcce79817f26ffd))))
(br 200
(pk 0 0 0x0)
(br 181
(br 135
(br 115
(pk 8 23 0x2ae39ce95c8f47d29ccdeb1060ccab3b5f1ddbe8bc570aeab8b25a19967552ac6a6bcf2b67c73c18769d2a9579a0ee1e11d9575651ccb3b3d35de3d5f966c677b9df68f28dd4f9cfd19ff0f349feaacf319d18dadd843547318768f7faeb5f0dc6523779259655c3695946b727547ad783094d1d1ead35f39be2b8d67c47fb2b92a8d54f3c6fb1847bd35af0d37f19a0d5663bf31)
(pk 9 32 0x39d1915f6d295a8a972487600cc7ba019a00355cbce03b558e3553ae9ec456630b8f5156e9d03f51cfd1ae203d15b88ad9efdeed3a357afcaa35bf4ed0577be38a9dae8fbd4ae54407e8d359eb2645bf543d3e4b5bd7e1da46d9bbb5d207ea0fb57695179d82b880e5557f461f46b0fe8355abcf675ceb3c2a8d7ceaf5fd0f67bf4eb9a00dd5715cd2e451bebe3645cb2fdd573511f7fc8b4c5d5b8c72b958ecf7e99349becb1abf6285c7a25d101fa475ab5167ba34d0b9d6fd973adcd4d1c0cecfeb957e3d37c9b142efd0cd78674acb26ffa9ac75c546651d6fb6a1c707cf6654fe1724b5f5fa994ee753b48dafcb996ddfec111f2fdc3ed715796afb940eb99f6b2bf6be9f5360bfd2365adcaa1b9d1ddbd1d56e8abf77b9c63b57e8d6e8d46e9fc917af731a3ba37f80633579936e7e8d96fce51b5f7713a0e45bd53b73a9ae29a30ff9d6778f))
(br 81
(pk 8 39 0x27ffa6b3d827b2fc7f7a5193fabc2db1d234acffa75f5361fddf7ab1d2b6ae51b4a239f8ce7b3bc748bdefd9f636b72dd249df1c2b7e4bd31dd2e9e673d7c01a9bbc92339edafa576f0b4fa3ed1d4dd643f2f282b94035e8ef7eff072de3b8fa2d2a0182aeffe23bad9227d8e7f8950c4dbb8c48e632cb3d4eaf28c4700cf72b1ceb6bf94b1cfd2b27f6487cafa24d0c4fac93bb50170eb5bc0b008dbbca596be5d67feb9af65b252b12a7f3507c9e2debee5e88f2e5190c9e8f649d61b1e9ec92b1c1f510bbaafcd4c83d7eec22d15c66592f63573197769df6be7d4eb3c0e12cfa286eba55)
(br 199
(pk 7 31 0x43ffd9231169df6a53a2ba6ceed0951ac95ed587618dc44bd1af47367a689ed91b74ee209dcabbd69aaf43ca9fe2759c237fdd55f6d347d43c9f615d67b5f5ba2992756403199abdf608cee7)
(br 123
(br 92
(pk 6 20 0x546bab30b3c9fd6f650fe9a412b6fe44cf9960c6600dec2a0187f5c7308cddc4f878bf8c44a5beac641a69dc2e4efd22ac9779ec0343da919fac8927a0d5a63c1)
(pk 9 27 0x1d94cd60186c670bbdf4d1390d820d6f44e2a2d07c867d1bb3484a4ae6a7956cf0bb5f7768ce0fb9e2316d0c2ffe2796d27a8b79f60a7f3042e9b7fd12f544fc87ae2591541bd6334ea6bdf3555bb8c7c9b1a469ad1ccb3abc9d2088f5eb899feb0b6ac7b1b1369d8c976a5670b63998836e77b90c72e28eee188625a01f7c469df9defa9d178d64df7b52cf55b08c2833304e5af6710736eea76ea1902d3fac71f8d60304a4fe27f4d0187f07f415abcd6cb2194e33a65789fa859ebdee4b79f8aba7e08096343be716701aac12a39bdf30877ed43cee63e7d33d57f64f3f5bc6edececb18ebea59fc42ffb433ac2e9726cd91a4e5b579569badeece1ff50dd8c74ba9adaecebe85ccf9b4fe5d9c86ee4b91cd2ecc129bb535f42e2d21b2d82f7c2d9b75a23e9529a6c9b6a01876339fca09506095eb5fcc2cb41db27f6482518afe61198c2c7f3c129ac9bf7cf7ddc15fd9c258e61f84ab38b6627b26e49b52bf96466617be2dac91a7e2d00c666a5dd5a612a338a712accb3d585a63469f41fcc618cc6bc2df593fa757f00cd1571f816b64f8796d9207683d5373e11df66107e88c9a2ee21a784e2d5b9eceb24a7d2e7d1f99f364d80c4febfedf))
(pk 8 32 0x3ad39a5eb1054f0630b1f0a86d6534312d43c358c6aedba34567a6defabcbd1f87e82572b88f58471ad9cc0e8f417ac9ec34d1795c94f3c1069b52c2572cf3ac62896be91ba3a70d6926e6d862ab4ed7adc1965b613facf5c4695a1e7b1b235d4638fc07fe2feafb6ee328c7ffc1051cd38b2bdf4b98f87d5ef38c99cd400d5abcb37ad0f4e8f580bb93b4d9e30a6cc4cf4f106e627d688293fe0b4c4ef119ffd576d862129500c665941967176ec1d95783319461c7d0fca6fb3d710382563e31f53b5c5735d53b240315188ccb2fcfe53894c61c7d04a77f96abe35ef9ed2b3560d1)))))
(br 143
(pk 9 33 0x1769a2315418dc627b45eb8beec867b6eaf441ff09454639b98f3ab7cd24d8276c6c13174b863a792fe60986c671bcdafd29cdaf49ed4ea2a831bc67569a4f6b9a6c2ea6ba12bfd23a20b59e9ef7c828d5ccda772de584d06fd0b82c5d0136a346fe79dd8c8d3db16cf1f4aa04ac6496a51a1be061882cdaff2be7fd689f7afd1bcff9b29b49e655067bbf1b729d436635d51654980e0323de6a27b7ea6d2e339268e5b2db18c62b5a696be8307c59cc63ecd9ec36339f7445fb1b50b8ef3341e5996b69226cc74e5c55c820b33d3abf92457fc1f56d7a53a0fda99a4f68306e5d0b79a8c8ca214eee566c0bca12eee179b0d8ce49351526cfa030a97d1dacf154495f57a9c031aef4c68e007364718e2ce367ef98ce4dd12f43e93f70026687b3c2541a34ee0191e549bba29cdaf5b50bde67b4ba893c8f14019857a6d530872e92312b7a816156a57b1459c1c59e56cb12e91b2c2fee4f5320a2cd89e67676ba451dc31db4a90fec059ee4533fda9a3847e5df6b88c5e6015e91c2d36e764346ba8ce67773631b454d7cdffb43d7fff063c509fdb4cf1e21bfcaa2b924ee8315530a99baaedb27)
(br 135
(br 115
(pk 8 27 0x29c8fd15d539e52d235bb2a386c3b08e0b9732e565fbcd32dfab9e54fbcfb17d33d5e0ca603a3afd2ed2199759687a56ca330ed7ee905bbe2434fb4df65a49de02fec6544fb471441776b43468bfc905f66e516e9194ad62b0ec36972494d2e475deaef70866059057f2751d5a69313ecca8e8bd9e53f19e661b70ec36a223a8f953128596a3115d063373b5f5cc029186d757e6523a257a695f65c9295b8c97ef29fcb1882ba354912faafd4f244ba1ff61b795fa89a54d9e49ff08ecb5e9bf0b0ed3a8948c5acf18e695d0b6b4a35b96ff61b2de5649198f)
(pk 9 28 0x5ba3c2e24bca8ab76582e885d14f6a76a767655fc80bd7c1f533c8d8b31e47d78f332da12dde66cf79530db660305501f37a14edaaadcc2ab53edd06d0b6be0716b9d730bb2d6eff71a3d2433f712e01355bcdf47169dc92cb0dadd4c66f77fb8fec02d2eb7bb92008c8dcae41f4cc317b36883334920fdbb2be2ac51b6b40e1f4651c05ab97906e3d9d836169646d9d6a4c22ce53ebdf5cc57164049dcec6d02c1d7a3dfb80202fed1c97cf797087d2744e80b3d4dc2b202f9c3323e7b6dc36bf971256e8f63e4bde84105adc36f285b3fdc615723873b82b0b25b8c4cdc6fcfe12b3db5fe59bdf308553895cbc9684ec7dbd008aac7c05fb8aeb9aae4e8b43e99d792e8b924587d2d105c6d4bfd237b8087de715d9d9f79e834e89dfbad22f2ae8e4be4973f34fd422cf719c04ab9b457a771a0c79e5af5cde51ebf8decfea79770b59e775dbd63))
(br 123
(br 159
(pk 6 19 0xaa3ad90c030da884ebd7b3485c6b19c895ea784e37ed85c7e32ea7b492da6c9e965b4d8bd6fa7a5c642fde5e8397f04b6c9f7e28af6df913a2a6901af)
(br 191
(pk 8 25 0x7d9447b91d8a7f6b183b070fee3ae28ebf1b4060ed7f00cc4b7732de488eb9f90fca98420d76a75c7219fd96f32ce8d1895f3e938c60194e02612ed261bebfb6bb1c5737be1c585dec6f34eb52cb2f47d498b8a382cafb245d80c3e9881bfcc9bfd95792b512635bbbcb7f6d7cf6bd7e8c8f65ba22aea8e18b690b018545cfc4a1f4f7c04cf46aae2bc5b6fe54468e59bdf24aec0701885f9b980200dbe9cc01afd12ad3db2d1a41a3ae259c3657c9ca201e49ef95770fa53955b18bdab795f3daf66133)
(pk 9 31 0x1f88300e555c71033f8c404d5929753b5cc4a19d8adf6f304ab3994fa019d46ccb1398de0e3d55c893713aad9aa8bae513985df55e894646f5c4b395cae6c7c8d198674e1be0c71f0e20e395e571010383f1ccb60e3e77794c73ccaceb9e351ffbe2dc695ea7eab15a749e1d8c2828582c9854fd4f728915dde95a9d8955c8fa9b157b884f498fcde1ecfe399f6ee0704f37e53badae2859655e662fd3c00fd8c95e7e3ee521607cb0fa93ef9518f91a1296cabf96cfe00a7f195d95c8718e623dc4b6469f4ee97bf1bcb66396e24f32b3ae79d4ee8e69723dcc47f7d8c2a02ddd6cb387b03cbaf56ccc106df3a255a7b24efce71269eb7967bfaf9d62329d5f23792fc256f9391a32b65f5efa16491768d273dffbca9d24c7ecd9f803959a941951965c55d6d7a8e654cc2b9218c4a97648e20597355c5739fdf06d5f1251a034e862545b833199f56d)))
(br 117
(pk 7 24 0x411fb9c9e5cc1faaf9cc5ea3b2afc0eefff2ca5653ea5726a07e75d579651acf15d7f5cdd51e1d82ccac69d1ce025a3fd572fe0112a75d4c22b8c25a710c3d4ced9fe8f3badde62d095155e499518cee572708cc2e7b451524d1e4e00cd88f068b)
(br 185
(pk 6 24 0x2f54df63f356d5d20afea765bb4736a51a3eb24635b96718e8a3d9eb889d92255ccaa1b32c5b8c546601)
(br 159
(pk 7 22 0x5311c1f46e0120fd8639577520a9a19a400d3a494e3ed8fb4f270fc06538dbf41c5de7e1b3da3e88a76c92fb479de360e6959e0d96cd97a6f11d1e30ab6dbf46f13951670839416513f479923c9cfa5915cc2a7449550b6487e924d9bc02a23213cb87e3e93d0b2ab3c022baae3a63fec3f0709629af82a7d43cc7cc22d4ea5cbb2703a8bf46f6784a93)
(br 83
(pk 7 23 0x92278331d32db7cb6d455ee39463c5d8d8478bb74525cce19bdcb8dfa23ba990c5c73628dbc9298abf5169f91613e5648ae9d2cade9b20fbe19278627e6f2dae89ef4832380db44101)
(br 193
(pk 4 12 0x2ae6319bee436bb76c96a462e31547353b)
(br 115
(pk 9 22 0x14ed8d9e53650da9d871f18e256be9d0db9d76a275c971b69d56ec6d07d6d31c6a74c46d8f1b4ccca5d96afe6061699b52da0b564fa41ce95f274c46d8e6b89d504e22232d655ce2c1b60c838b2d094a8251e625cf6106c3f155d2be758b348cf9859cfa322702cd2ad21e53cd842a7685486b702cc25bb67ae663a3e5615ca20596a74ca7e333082dbf651fac8da541996c5945be3ab6a3cc25d9bee38e70b32424c7b268b2ab487a75d28f530ed928e0168d59189079ead0d8faef5345f994e546d2ecc7d9e3698f19458554094bab2da59ae3907ed538cd731b4a8ae612fd947137d962a610db8c57310e25545a6d7371e788e4937e5c46e5432ee494d45f721fae86db5c6cb37d2b15fa9c65d9be1b90d732ccafb246245c799362b1f99516b999862516d1299584a28b8d0adc4b557)
(pk 8 26 0x189afaecca929767632473d8c466b3af48b926f8a88f71d74bb9631fd8928a369d1974e3c9d445f80616a78b398ae69589dae9f4499509cccca645d8cc5a6f2ff253a46d13f29c714e8cdfa57d5ab78a86d6e37a0d1e9fc331398f87d419f8c81d9f80d93363246f2edce05b8d1a0fa233f0a9671c4ca3c6710516a743dce832be019f52efd26d3fadc36ab8bb3189e8f452ec6635cebad4bdf51718cd9e9d59))))))))))))))))
(br 182
(br 63
(br 151
(br 164
(br 165
(pk 7 21 0x3c52ed22827ed6c753b63cf30674a38595be6a061547c4d48d2b40fda59b2cc95fb2298bda4927f206bebbd6d9647d1f0bc3277c7d77ba3338ef8368eea6a2a7d949231d6f03bec1242f3268c1a239384e677b0c87e8e8f2e4ca9a05e9cab2d3c2399049bc2723ed93c8eef6589e6f049f73e4750f)
(pk 9 30 0xef4f7f83142c146849f722e7c915246d2ab2fec4242db582267fa71f2a939136c6d0b946a1470ef1f826650ada3de6222af93113859478989d1a4159fb6835861d3ec6f332dc091dc13e96e2cde29a9bb44ef25b9f8ccf26f19ceec7a497474e71c78bec7fb44740c2e24c1a33d490fee206f76a5d1f788ecb0489ded0669c4ef72a18a6e2e46edc1259efd1835e43afeccce8c549b8344e078f7b8305a822a7faa84ce143c3c77d826bff9656e5bbdb2cf7472788f0f7711c668d2cba37fa1e2a1ea14fce87e9506b5787b2939fe1213f8af57409226a63c49f9923e335305671906c5605cc9ed235d7b908fb4ff8d304344f3788a931c5f6b7619dd820df8d7a26f7350fed8963890d2b5b2c871132fb86bae3f3ae0ff5e7c43961506a38428a38903748f5de8320eb87f1135c5cfff260c79dc8a4ef75b0691fa311aa771eb999833a418ab6cd))
(br 124
(pk 8 25 0x9e17a8924fda671db8dbde430c284c8647e6f22a065bcf33fdd3a21878249397f3f415ccb2bd79bdd6e931067fe48a8383c18f6c640ef23a36bbc9e493466af4d6f29b05037929a0e0f4e9830f7088eef2d8390de58233134fae7e28d1b49d7e6f9abdc5464333e2ca49ee0310b8c4c3ff213db006c157c2b0f0750c3f21c6285731560b0d8433a1c559f61a9d06661fbee40383c32b6192a3891d94867587f12492109f39f4b66100665e44efb9609867e21b84ce73e1fa7d64b6072a95f1675715fce7078aa421fd0f41e43e9f7883dc6b2831c59ece6276d1550f3a65a99df2e34e9d2e70ec3339a5b368faef352be471bc17322700cc275310fcc7efe2a1b5a8fc64cc333e138b)
(br 204
(br 176
(pk 6 21 0x10a08dec30989d6de56e6175368831a4d1fa9dadadde5d544266110635bb42b932dcf72ee8b2a8375cfb21018175beb9869c3f47)
(br 186
(pk 3 3 0x33b309dce731)
(br 206
(pk 7 20 0x34a5b7180c4e00dee5e5940345ebafaa2b64ca84ffe0eadfda04bb8b7ef795f4d7175b0691c19fcfb4f1b550fdce4d061d3dc9dc320327973fb945bc91d1795730a4c1d7ae0979d289ba7a8ac2f341c5372aefd3be65b70e8df03cfbea006938316fde03cdf075f44dd033ec01f7a4e763ef5ceef76506ac564d0190884eef7138351795f2aff1fc22c5fda833f3da833accc20714ceedfa3)
(br 216
(pk 8 19 0x8b8fd7b788d32df57b8d51fe4d73214ec37a204f9d3372bedb9fef269cc6a96470675718875d4922e7912e3df6b63307379fcd28eb5bf5e29f6a67764b0189218dbceec8f92d6c1cdc5618af57d1124bddf6ad1921449df6e17bf22c276d0fddce8e684434a7ee1b807bfa38546605e77b5ed9c0c3a3e80bcab8cce130806a647c9f491e099920f261b8f209d79a4d709066f1f41347b682e4ef72384e1a13bb9df6d03)
(pk 8 34 0xb7adc4596f7cd47be279db6f3670740f2b96ae77e58f7d3cc75bb8ee3e77b7c030c45b142de9e83b8fa3fa9152c3f479a9be8a47755fc93385ed7d2993c4e8a32b63f490c45a77419c28187e1fc178d71fb0e99543a770fc7ffb105c26bbad7f64c7d5f7a43bf5c7167379bd32dd547d0fe2d1ac18d49d9456b743a2e5176bac607a57bebe94efe5bb8481cd3ca3c8f7789dee221fe5658c0fc88f749e45ad73d32491ff6303321f9ec86471943befa8b91e23947ee9bdd7129c510cc839b94c06615ba1c9e84fb00de56d7a1bb5f18ef111fca43b782336765ba4960e6833d9034787407b570b8fa0e0bcc4037915747de79758d7ef2742b0829e6b913d66753daeda67d994533045db317790a0cb649a0677fb839924035b96ef68b4c0e6ef3279be9d67917bf)))))
(br 188
(br 186
(pk 4 11 0x9313a8adb545a1d1f46431f2aacf21)
(pk 9 33 0xb61883d8b64c84829a6e48f9fab7a6f7bc74f2df7d0aa5a8ae9ceb2486493066b87a318a833aba38f10d1f09efa193f114031bc8f88d15a5ad9d620a0fc89eeec3dad6af0bc1bded1ed8f9bae3ea0d030c49a9e37f48cf3dbfb2cf1c123f138b2876575f2c9bdaf667ada6df893ee16ad8883ebd7bbdf7dd992493c06bf3add23f29c9db55ed56a3c0198ade79d3b2d9275758e04c06277b29d8aa3dd28bcd595ee01afc9e861e9ec4e8f5eadebf45e75f514e62c9825865547c6b2fec5bed90bef41a3c2798bbc24da5b03cf240c88d4de779f96f131a93fdc097bd6878f1e4fd7ea24807e59389fb7aebc89cda8320603efe0fde53c856c4e2283ca2e3f1e277b3abc824868337c0e493d95596f1c7e6d7beae6bbc7755f89e28f6b571040f2ab269baecb1e391594e6b706bf79b9d394bff72de9e23f2d7eca130ddabadbdc9e04dbc03effba64509875d1baa1c8db61bfc97e64a718fb4f69c30671cd7b83119e745385353cc343ba32abf51af75b7924c4f945d75b64f327712a88231ca836ae133d8ca294ca862f6c788e7931c43a7b9017aece8370857dc8f20aecef75ff46478fe6b68bff5453a36a4f1f462322a18d3bca1e2cb9))
(br 228
(pk 9 30 0x20f5d61bcbfcc28d60b3cda87af41fd5459a089f7f152ebc444d5d4eb3da2904779f993c7c9751c2aa78a806759efed2641e7b869ec7f3ed5cc9bbe1649383d0f69573248a9bb5c677c3a9f2e4777d81e7791df6c113d554ebe9ec922a77ee2468b50efb5b538ab0c60b8cfdb447346b79e5165dba4675a29ecef989f62601cbada9e1d350988bc824efa7df6b62b16438c50f00d0912f2b68b0641e110d188079720e8b9e97fc791e271fa89125ef921ca658a2a791323fec6d3ba3c1a22274704c12f264c3191f76da9e2d09b3ceec179152a857ed0f2100ffc41439871a6d67892ee3ba11089a0c53a3fd89fdc5cc983409db6b0c3aefc99f89e920ffcbd8173f45ad9240f098c13f2aadba98627748b56fd87e0d369556d9e40e0c7b42798a41ebf87e1a22f730a28062a1777bf)
(br 176
(pk 5 12 0x3054e3ea6add5f5b0d2130acdaba75ae2aef)
(br 212
(pk 9 24 0x61f9169378f164fa3f0c508c0e347749b05867af7138b36e1cf9331cf304b8df8e88ec14553a1c839a3eaff162da2cc46f299f8767f7748ebf1d1a20a2d359e8316cc60f4e8de5b18d30de4e7a82f13a8b39be7608dfbdd4d1e4753a17a3e11c83fc73d4179d6b7619ad1fb2d91662b757c739f4829a3f45cf88e53f4a0f5bd96a61edd24c3d8ad289d3ef7790188ecac11bc12498d6ddee538f112dd5f00c4ed28688f3a9fc1e32227be79089d8230f047427019ef3e11f0fd398fde6cac32388f39ee118aca270d27c3ac1479034d73b0c3fbe84d4cc360647b523d54035df22e1c49367ada1cee538b1f58618b9d3e7e1d32a7c47206b89f81ac9a1f3992c3167373aaf07994628422d341a09457392cfc3866abf07806f1593b22c2131ce74e28c1aa642f313cdfa41c594d1f484633a0e9278205b34093f0fa624fa4c3f16f9b87e9a1d25b8d3e0f0787b0bc2c8e335c641678758205e18e1fbdc4ecec5c633a4ea146c488761b8caa4261dd9cc4af9dd35e39041dc121e74e901fda784dcf551f8ee3a85ee9459df2161)
(pk 8 19 0x1ae24e0f24addfe771f42d52e43fcb06b04d70190e4f96ae984ad556194d09c20d234e36d7386eff60985ef94d08db867e1fd383fd740c425399796089d1636cfb0cfa5cc8d1f5b526621b43f1569f3835aea731376a2c378e9deee9a75f1d37154ef3ce094edbae3474defae68d30d8255e729cfa1fc552e4a66ed5d7b8eb3c2af4e7c6d38d575c4c2c346ae7346d06d8d315cd570fe18e187455d7679dd3e2dee95186ecb5fadc8e40defa345cae734ba1b07e4c83cda878d27f3cc5142d8b22d030278c3f770fcfa04955937b5ef8faf2ff00e6849e5a2806553bb5caf81b35ef93b22a1e17862c230a2cb929a48e7ca8407214d173d37f))))))))
(br 166
(br 124
(pk 8 25 0x239ae51bceb7985d67cd899ebc4ca6751531129fbbe49e322727ceb1537c4ea7530b91fdc4dfbc1323838bf806cf26e86d9d50ea237a759e59bca7cfc2cde67d515b0390c54dae721d17ac8fedc5da767bde1e181977365953795b23ff8a7425c79dfe29d0cdbbcc33f2d9912e1c5984dde87969ce0a5e9390c18e87dcceca83f43fdcb687f3f345ba6d9e03a11319166d9762f7789c38fba0fa304c556cb67e278b)
(br 228
(pk 8 26 0x1ec771fd86270e8b9ed1b63a0c1713075b4aa3fddd267fe4c8e23bac17368ed7be22ea37b2dd0fc4e1a06a167589c1d01e2e01f0ac1355c33b6882627f8d8bd327b1bdd48e6a9bd28dbdf1e5d3286bdc8436131ec74eb9f05c26091be2d6e194d9b40ecff910fb974343d83e5d8c4abaf486dc650b46b2ba887fcdaf7793f2dcaba2b28b4daff197b974ff0c9f75a2efc5fcf91d6e7713a0c0d8f458de42549f2ef893e373b83a71bbbc536c3798dbfa7e0ffee3b80a5508131615ff0753e77138a9b514d57b0b4f23d935b8fdde8b78eba6a1b1adfdb)
(br 86
(pk 0 0 0x0)
(br 212
(br 108
(pk 8 18 0xcebab68b2d8391c4ea21a0b87d26dcc12e161874fc774d55cb9b0cab8c4aa3ea8875165a5b03a583121bfdc25502806840d18d38629b5a0ff3dc6ba6a1d53b26c5a8f3bf4340ea2e711144247a9b379572e8b9ef7a7baa9ee3f470fd4ee70b8dfe40d2710a7c4e5a13936f484629c7d4ec2e37ff97aad78e606708347e8bb71201d5720a8a1e3ebc43f13ba5450f223a5dd89d1295ab6d90ff7fb)
(pk 8 27 0x11e3ebc9f48f904374d2b48a290e273ec3538eebf7f87f421f6dc773f146dcd48e0ec786843fe4e1932c535458484b23c3464a63a4dd5aa723ee7f5f9e862671033f5b89ed81a438eeefcc6e8968f4561a989d73faee7682f1ce8ef2ba9f23c0fd27159e7f25addd60d445feeb14c91ceb23d7f6c0d270c80c47b9d4eca8a474f9d6b284b67e3ac37386dc095b82f8e5f89ce98f4587f5d00ceb511d76fa5006412ff3e75fb86f12ba76c53b77e04b5154133e5bf741796dd65fa3d17a57e916228a4e16c3fecf13de6c963d457544bed2b459aa88271e7b81c24fb270348e446bce23eede93628c24260561bde1642c85bbff9fef709fedd642d7e098e8b3144eba22649af77508bddcf4c9fd7a9589d89c4ba74493ed4eb30eef917))
(pk 8 19 0x270e8b953a690b6825ef993051f79316b8caa9a2105024dfce00c633e327ee73a7d16126dad00e12ee64d0c9a157773694643aef7d4ec538fcc63477a25b68c5cbda2dff0153e075b1f8b544346d168da559aa760198793326818745ca9c04cf8287f1a35dfe850c6d8b3b86f4d0d87126389738d619032a946a757cc98827e9a1fc394f3b0e8636c4104c58da42874d708b92b462af9eeee795b0190c49a6b261b7f)))))
(br 157
(br 121
(pk 8 24 0x78c50b9163c6724a24eb3d82fe4df1a9a61b4afec2aea42f93ff27a1679257f6ca6a324f1fde9e20e5b2da12cd924d9b325b464d49fee229f9d6fb0b9aae93c6703a1605cfd8394ffbd44bddc2152aeb62d332695f1e1718b2659935093c7eca85a186df73e9e2e383256609f84560debe31ff2c13c83cd28c43ee1d093fc9e7fdeae88a83e27b0386c6f93f29a8fab64df70d)
(pk 9 31 0x49aab5f2436314785c9e2e43a259f4a7d4b26831fa1e19e583fd7648c4c0d6e5bc543d4e31d5a5b8fa66760edb1fb262f09f92758fa09db98d451436ba45e333ad77ec14177b6d08e7efe27bad8e253e7a0c0565926a76e2abdddcb6364d9c6db1e7bbd89a1e3f4243289b48b6e3249b8f2485c4c8798fde98c70c0c4ee9ec9b2d579ee4f64a2f2be3a432a10526cf1f993349b3889b499545abb38fd4ec625b60653cf421564e1e03eda2a172781c7d1ff19920a7b8e90c137755c550ade8159e3f21a88b4c8d4cf5516a985b4574862bce5b2ca1ee72ed1a7b965197bbcc5113050923d923304dab9d3594647e4fc121e09b25446db6e75b93cb9ace997a4f5b3769c295b9cc0c7fee1b698ff2629ebe79f66d4d3236bdff8260905cd63cc6f7f24dad9a86c9ef738cfcc6050d))
(br 169
(br 141
(pk 7 24 0x53753f2180d59f9813ce472af573981ac5663e2fc8cd805fe4aa1af1a1c247b95928cfa4df89e4144e7389805630161fdc2cbde7f24f118d17fb5b49b31b768aaf2ee7984c1a47279bb5b5592630fe540513ba896545bf56d09827e4c957fb96f363696659a7060ff269b02a3ca30248f9b132be463b8dc09e73564d13a8a93c8ebf3ae487f5e278b)
(pk 9 32 0x2d9f4e71127a755e8731f0febfa7c5a771504dce1b45e63eaf19d0f063f7ebdf2c8c87d0074cc6891abd87dfd19d1cd23238a824a77709fba13dd767b86b3c40d459f932ff05165b746cb4e96fd42645640ca6df24aea288a5651906bab6c9b04fc3fbe9d615f9b459463fef4e9996ddc9b26ccc0341869f62e53470dbdc20ed39afe519ed14ee4740de21706b505cc79ef6c3717906b72a8abaa46cb4509976cf4e8fdef5e103b68f5ba56171548c4713451f992fc9b0d1f9976c037b9f4bab63e87f4eef439c61a68d3a4757a2f0da2bdc54ee329e24892f7535bb50b9ef968a5b3f2791cba653b922b5be9b65806771f4f72e8c01ba3f723e2d924dddfd6d0253eba3364f91dde6550dc7e049df047d2119c5ab9bc4a60ce74cb96a72c7686743d59287039dceb3ada37d74c7c54ef98ceef7d1642f36c0b5df2c776d64cc7d7672ec7d0cc34c6210979f727))
(br 181
(br 190
(pk 8 21 0x7ba99351bae6a49cee3dcad7a2f39d6e660482b8c5b9b236e871f3d8c8a79c7273dd6cfcf73bfe84ea666eda3a881d304db0288d11b57e32fd357500cb35ebdf3c36999642baee737833ee20d789d9e771ea2a8969b69b69eee9d43e719bc6d6a4da7f29e1c2bd399c60a27f321bddc652a935fc49968b2b32694e5b9e0a9c4679c7b1b7ab2c2a66f69a3af06fa75d3b912d4059b5b4735d37a313)
(br 195
(pk 8 27 0x289e4e389dd759402acc4d6c5433ce2cc0653e789eda6ed3d9df43cf77f8fc716d52a8b4dda10343c86e7c98778888275cce66de8c4f1df172cf59a1e7bbf82659b094e873b966094f3c66c4441f747afc3afa5370279ded372b71ffa5538a181cdaeb9c6f5159d645fb5beae3fe9db438aeb3cae47e62b20ae1c8b93ae749dd641bcc9b7d74795723e99b50e47133dc26030f1a7ae2743d946746b3cef6d43db38443d57bf8e7d729ca91424b8a37fc00fdc6f09bb9c2c3a908a3be13fee8c03026db3c01fbadcd46a27ae00d64ff3791d3a6daf)
(br 185
(pk 6 17 0x559a1c8e3d21d3c553a77dd19842b6c6f2de2776edef96443f7db9ae87df8ffa2b4509a6ee8cd73fd498c4326ee8d179647e59bdf43a76bc612d00605746d430ffdfce36d)
(br 177
(pk 0 0 0x0)
(br 205
(pk 8 23 0x7e07c498c91319bd3a71c3c4ee8c37d386f3387fce116af1025efa1f6c33889265b322aba31127062ab9f87eb22ab280c1bd1a7f3e056d088c0cde8624cb5aa1e6d24c8e5986725ed166c6051a80c323607d819d4eb7ef62ff52c9918935c4daf7caa57237d310f43cb3a90daf95c8ce557bedf5b0ccd42446eba1c55b88ceb9bdf02992da632cc124fee1a9498da4ec90161cc67d80c499fae3ee8a1bca7ee1219a7636f467b8b50d75c7fa1905ca4dc6ba6d57afa176a7e849cfaf8a9fa6d7b8074c49b9dc6b313ed47f09bd7fd5dc90b341152ee498da943b8cde067baae53ae937d9437daf1db13f36f14ad74bad56ef57f1571730f13)
(pk 9 25 0x7b8fbf73df5d1e4f5fb5f4d9fbd7c4078c92791fc4c26f353af4fc68ad71f5f865ed17862ef93d0f05cb93523f801fbe495350fbff9c7c9eea89cdee6a788de49a8b8e6cf71bc4e89ccc88a4edb7a7b9924f457da3f5d4ec7beb938d7f7ea4fe632d2c84e16bdcc287357bee31bafc4ec6563911a933bf94c1237f38e3097b80af16ba4c87999f26c649ea7438064dff89c3249b69845c93e516d09cc28bdfa09ff0fe2d29fbaae7ba38dae331f1104dfcff19c93f164dae71b49c113f1578992b9024cefd1ce7e1b5e8cd14ddd033cb276a4674d8c9ef946dbf0b68a56e71d5f633f1a6d2b117b91e98d7fdda8da271b4e2a76f7cc219953543ee94c26d89bc94794fa90dbdce309298ba1c6517966af0fe189767515eb87f5329f18154ec8b925d476a18ace124cc69f169850f7f0dab2552cd4e8757b8c0ee726c6e093791ec95d04871b77a539c60b0f13))))))
(br 141
(pk 7 26 0x26ebf818d37f84d0f8f23e6dee2247f78136e4951124c89b9af74fd49c21c5ce2d3f3530e31f4d3d29cf91f5b98b572dd0cf7204fb5e21e912de15a9c07bc74d87a65debf27b2974fc87050e3ee53a993fe2b3bef767f91b49cccd5de56e79927dc265bd3c922c4fffaf)
(br 121
(pk 8 28 0xf34e02a4b7feffc457308f93efa81d7487c79368aca7b63fe34fc3ee28fd7a22a2b77adffbcf191e7db6bbfa9384b67bfda56660cdb60c6d1dfd49f41a99b4e8f5158bbe3ff5cc7e55ddca709ff6baad478ff523303848eada53ffa1cef9dcf4753313fdde4ee5a3ec4dd0f2ed7f718fe68c47a330943ad812462c9aa78229a6d950e3ea352b24c67a903a46ba75924d49bbdcf668c5a3d298286854048834ff6497887f95de6f82fd1ff8cc8a1a26c58f11ffe777e409ea06bc8265671c18fab67945779251e82b19c7e433dc8063171c5893ef5e6560893feba8a45ea79a68bc9)
(pk 9 26 0x1f8a7d4a2b2c903512a92677c234ec89c99b0fda30fcc936237477dec3f4f1df173261e4d4396435b4c9f20cd9efb1f8fabea0c87debbc928f0cd9f4566fb68c8d7264b46258a6663d796abf67306bfc651efb77cef6c09f5197bb3cee8b60becccce70f53b219819f7c6a27be79dd1632c19b1579c3f3d29ff91cc346493ee8ab9c65fe43f5f48c33ca36fdcb8cef6c4f172ddecc909f9a70496e43fb97a64bf29849ede219131f5167bbb992c0e1e1903f90add1b46dbd8f0ef91e547d78a2cdb0f0244f8ca6f73da5936f771a2857a999d79c6d136db4c87832089264123e94f9d1e1b6ec594dded9fe0facaabb6bdcb2e7679f934ae4446645f1b3c935f4925db67b1f82434cf43c87b3dd44cb7459487c524c9e2224fdd1ef24d8691612d75248c713a4ca1e19dd9c33a7627a4c1f9250fc979608a8ccfa4313cab9e157b5ccee5a26ff84c093ea7d6cf26ff19d62cee453faf))))))))
(br 77
(br 151
(br 115
(pk 9 27 0x1d7eebc63ba40319e8e1377a6bed749ad41d4357c79aa2f5d778cc8847ccfb018d4ce2cffd7f3d01f46fd81d47288e7eb78d545a919af5de96659de8b26e6d657f9aa89debc66bfa48ba8e491aa0f8f758ef6b92d6f74c78eb1eb528f51daca3f19dffe4218ccd40e75925e659a0f23fdba9f75fee57938cf0e9ee669f6a91b2bc90c7eea27c932893f6e35f5e4a3126b47af1515d2b48df87a3385ca58f7315bc3a7726df44eda9259f92447a732e24339d2de224903bc50f79827ecee7ec98fa3345b3c0e198ea69461ba7df6ba08dd5183c18e47dca36f0037fa0fa2219f8886f941d04f883da2ff65bdd3e9a31dc7e4ff49ef20f44e48441f32ee93f98686111d3ccdaaa5d09210c5866d3e8029aca824964811889b78c0ea1aea6e32dbd92c32b113dea2491477596bf27c34414dc493e85a87bfde59ebf43288c7579b41abaef7a1f833f744a1e95fdbcbbd757d274f)
(br 117
(pk 7 28 0x515855eebd3f1f4d76a63cb1c6eff54ec15d4a6f1838ac81e8b53658b98f9657ea203d06c98fa879abcd15d4571da22f7010054e8fcf32b3c4454c9a2a78b95fd4d3a6623f3d548d1f8fa4de3339faf1719662a91ea64f5fc05ae6671f03157261f4d730a58cd3702f5e03c37f57b91c9e60631de27e19e7cf89c37b261723a99a8b76450b27955e263e131d)
(br 118
(pk 7 27 0xda11594577dd4d1116d04cc53a8730f504999d2c7c9d5997a09770deaa3da750f7467777a693426bc0709e18a2b334b35cdaafd29d641ed29454c07805a5ea2e5105fa8ed1988abe283d57f5228b868ea2e1fd7a38daf15a2f3724e138aa4845344591e8c2eaf36bcc8eea8ad46dcf)
(pk 9 31 0x5453fd15317f80bc59c1e85892858dc6aa31d241ad8bceecbd15891f94ead6a475a8d0b1f85d1c108fa712f4de8d7be594115dfeeeaf10a3b2a79242ef304a188e7a018c2bd8a535ef19d4d434c991c7401d3dded7d2b37a16490480f35419dde7741b4fcde1745746437fb2df6eaf36bebd00cd7c453fb5fba9e69a77439a81c9231c37f71d7dcba55c0ff56d7fa780e2e01d3d4c06757fa6c514fedde31c93e26187ada13c3ffe27fb89fd4667fcad07949c27a0a1c923d00cb21fc5751889f3e3341877241bb01ff48e0fbed5ebd1b4c4fc474306907fb87ec9832f628c26d41f50fc0f1dd0f6b85c12ea023307e9e4944e6c91d20d8609f30de0979b0c079b41a33a0ee812eac96be83f11928ed6897e64de603c85077164806a39e0d7891f6ef0783731216da21ff4f1fa7deacf41a89ec032480ff72257b244c27f42ca20de1f4feafd01ee80e769d4f6bf53439ddde0fb2d741ab1598f8ed430dfaf89ff6150913e694524eb927e1335118b))))
(br 166
(br 124
(pk 7 23 0x9e27bdd7f5fa28ae4dffcf13f0b89e9ba6216a8b3dcde1bdefd43f499e2ea89f28a95c486ef1517bbabc85d6d6ebf534e38856cce0726e5ba1afe261f93733ef51237adcf88eb75b15c7e27ba2ea6adbbdee26ea2d79138ffa3)
(br 228
(pk 8 23 0xaaea7cbfb71e85c591d13cc66d3e7cdacaf744ac774a88f517265bbde0d0b22bdc4eef9d63b8aaeb3d0627fb882934533f2609cf93f6e3613bdd1c00d084e7a5dbf2248e6b3e75db3f4f67583ecf354385c261df25b8b10364e6de7fd3e2edb415ca2231c347682f9e0bc2c670ebc73f6dc17ba379fe237f4e337952127eeb0cbb9e7ef982b9320b693ecf368e9d62d3c0d0b91c126dbd26d9fee04bf5e3bfd0b757bbcadcef91cbabd1713a46b32f6d9f82e5d310740f0da6dded2b3b169d62ab6b78f)
(pk 9 29 0x7ff00b0d9e13b6ba874baaa1fdb26fbe09ffd6c55cc5ef862da0500d4efecf2d49a6d9fc980fe31e9c9957f716bda57c00cf8fc3f6d1574246f187f143147538da27a76f213db126ee1fa89b70d043f8b166e372155cc9ebb8ffcb89bcfff7c4565529cd443bfffbae96720b0c5726c58743f6d1b41a0a00e34413126863ee0d2d3f44e6b4ec55c822d2ce31f057be498c67e1c3f26a2c2c3fea1f910ffdc9fbd0fc4f7455a765d13af45704a6c86846d1d2fd757b6efe06ae962bbd09b0df6f70f730e99fdfa25f613799b0493611ea0e868240ffd9378675c7936b745d293efb47bdd36d54e3c89a394de44560d217981c260e8fc9ff2536ac3218f22e8bec1347157ff034062e7b85cff3d797506939f6ca9f1fa56bd5bafe4b47db16ff77dd90d740e595e8372eceef7221fdb339ad849dd8b60e8796e67512dee89c19ede7e5be17b4a5bd2c7a170d298f47eb7d3844270d8a719c2b7658179fab7ba5fe555f5868590d36a765694d47a28d2de4ff2708fb9fe2e53de9976e24a6be85da51eadade02f0dcbd4bad047c7752ca890bff21ad90ff7417fd8439c6033e3ea2c5a44aaf26a27a769eb3)))
(br 157
(pk 8 27 0x10f64fbd315c033ac6643468f492e3451de79c7d31ea286689c9048748649038985d4487a384231778ae33f74f21e36057a6d78794e694d64f62e4623341db855422b74a73dc0ed7d1a0142c8ef378a8b521b2874abdb32403419ee4624304e98cc7d00976e31579a35fe2b874b413fdd340ffe8a174790d74b2b6093f32c5bbdcd9976cb7e67be946b1e155bba3ce3c63806859d6ba63a65bc53c4aa1b5d16a78628e27a2fff01b33652393daa99e8339b5b3f1a8bb68a66a05132abfc34ca1aebb210fe6391d921b5b303278abccb39dc671b72957048540a1bfe64d17936ee411f50b4d3181cab966ca6a69ad9f68ec92f53c8d6b9df5b65333513d3424359a1bee3ec8bd924177f891c9e55d6ffc6d59cee0699c7d03a34128335e327)
(br 169
(pk 9 29 0x1b5455ad2f564cbb3b9674c8338c5424de53339079e0a9bff43f8589eea170dd9e07550ace9c6718f57e8bc1b762deabf335d6d7be1bc1bccdb4a94c2d37946baa751070a8280626137d4fc6f2dc7a1745e91806bf5789f8837a7a1d5e174d84cdae8c03ef352af42cb24f0b95ef68e1b0ded592368faaf16966c92ae27608c0229f519e0c0a771da4e3ad383339b0e3967ee949bba759377e531757a1cf722a4923e2a887e9e6a01a2f6d048098f166ebc4da5528acaafeef3ac3d419f9257e154f17deb1422d4b8829dcde275a8246c378145536c62790f15061537b5f13fcd361b270d0886f2a789f85c2663352bd6593e436b50d8ce5521baafc8e71a788f3ab727435922af213b65379452ae0124df72ce64e9f9762ceb86f5987f7bebf85c7d0266c6be6fcf5b57b245a139f)
(br 178
(br 141
(pk 7 18 0x241a6716eab3e00a7cfdde1f98b529eaf19a8aceb419ed089fb70cd3ca86d3f7ba489e79a2d4564b1e8493edabf35ba7fe49fe4ff964c508ae954a6852324bddde3d13087fc7e2aef7b893927b78ae9df418349ca603c77ca954c484da2759ba15a6807898124ec3df3778e2b998afc3c3fef8f)
(pk 9 30 0x2dc058f6a54493ee015d4504b8da510db8f487df9ef1a27ff85e989b13c9001a11e976bc75fd37b077fdaf50ae85cc7f52c92ca2886dc6601479f8ee13af2b453b734a92af1e9d6fb5f85c9eea63e857402a28d47b53fcaaaf19dd4124d07350263fc8a7373c425bb5278ff21ba8f50d7a56015d678ced9fb160fa1342f700aebc90faf2edfe20cd45b3d939f00a2ba95d5b0fffc02159f0d0cf3ba122db96ebccfe8dfad2bcccfeabf0b9929e8f04b521b8c54019f835fe33ccd1ee3153bbfd7f06ade993fe4b45bde9eeb70ac780ff68ababf788567e6c7a02a7827fe859ee4f2081d147a9f13cfd16830fc9fc6199374e3c6a71ea1089b266b9e4ace35d2a1a7d80bddeff48cd1a1e4fb6035fe424f3f35176d3bcd486d3bf7e1ba1ed2d316825c7f6519a5ca536aba759256cfb5d087dceadaff71a1f6f4f163bcd6f4f873263e8a9dd74d5e27793f52b62d419d603075fd93dd47fff14a6093d09fa90f7a9030389e122e457b8244300c7e09208ae33188faf34f22f5af0ffef1ebaa9a7e4831dee339b57869fa338f1fe874535473718b56de2099a0719f927))
(pk 9 27 0x3a8fd5d1bc018c49c07b6a9ddbc53ba26172592a984eae931b61bc242202099858c860c56d4ed62b00965ef8075ebf88a7c2600e98de5a1f9edb69f1bc478c6d5b2d93ff86d13117b8deff051c6da313dcbfc2e8d31a7d1282b0498f955a92a308ac3c2a4dd0e593be37a7c0abf806a6a2b6a4d4c3c7f0962624ffaff921b7663e9b4ac447e2afee330fe092cafe7b969fa8d36cf833dbba024d48ad89f8c5d0da3d3a621fd7f2756687a9814c20075e664fe48d4a99ec6693f7133e8d54c14139d3bebf9377462ba1c8f378b2c61b5d13b28fc5a3f83f80d6c6b5e0fec9028090f64b09b5dc1bdfe0ac907f13168a8b8f7ea4c9e8d94a7018fcef84ee8ebc0169c574e98f8047165376ba33be3fabd6487bf83fe795e637fdb10ffe2aaf6a61e3bea726e876d56733bc15b4d4b0cd0b2d4ca5d13789ee6675ad9efef88f4c4753018260ada098a9bc64806a7ee2a772d2dbdde22d270b53454af270983))))))
(br 91
(br 181
(br 195
(pk 8 28 0xfcfe0318fbf3fa0902b20b774eab907808b9b8863eb305017818bb763f8f506f15a0adb557e539724370304c1471596c389e1674ef743f257e2d2ccd99401c9bf85ae121e59bdcfc00dc42677d62b7bd6936ba9b827d180fd4e02053dc382739ba30bb5f37696497de8798f8de22557b9c39cd02091b76d7c96ad739047edaa837b49b84183caa4f43d71f5ccf70e649e9bb75c2e5aec21f8aba04aa410151a031fca7e71b96d165df3b94e5c7fd056f6971019056b2052e266e450e6e1a5cb4f71f1ef9403a2b299dffcfe2e2c948e9f8c4f4dc7bf7aead9dcb24326f37ae64c38030adc4ee04f1a1c7120c3ce10aa77d57bf8a7cab891dd18a95c815056f6a8ac5a4dce12cd87522e82a0f30ce8b720b8e9d0ee8cb308bbe3f0049e3fb3cff37905e26cb13c0600fdc8e71ba35923c7f3a6daf)
(br 190
(pk 8 22 0x5beea79466e51093251b079efd42d8bc093d20f228a13d7855fde1cf75720508eb71553b5b32992ce4fe1fc565a56ba7755db441fee9b5d5b19b8f6128d6b817c42d0c4257e00f525101788f51466f9e3aa8cde3a9f8278c8a897d97e2b6e6a4628e35cce3c331dd375b96ba30462e788f0e263dcc88f921fdb1f712665bd717264c55314628e9a342e62f8f3dd6efc21e9cc56643b9d44c98b6e5bb8d96fb2ea39031726a7a31987bb78a8faf81)
(br 177
(pk 0 0 0x0)
(br 185
(pk 7 21 0x2d155ff4e9d1f5c6e8cef8ad16c1ef7591531abc37a1fae6bff84c8e7b9a716ed2624efca7e8d0e599c202c5eaf16ea46489c12ce7ae874dc2d23b24abb8cfc2cbddffa94e91d9259a1d1780604adbf9934fa929d3c1cdc6b91eb8c8270ba326e68d3a7fa1ead6d52c8f5d1bbe2d43a2f31966c204e0f6d)
(br 210
(pk 9 25 0x552dd118e572fd3543b2adc08e7b77487848b464d40983cdb1a6527cf96e3988e33d5e2518f20488bb6c1f5f815faea5bca672196d466c2799406573d4440a36d31686e65b6bb3a560178938d7369f9457f6d1cd5e4fcdb24092702555e233c67b381c2e918c7239a92d4e495117101ca5f87c473396eb4a6ca44a6c9fd3f7a9fa53fb09130055e8bce06035fcb15f38b30530862b26e133bee33845a61538050fae5b41e8784d1e77c62b238b49300ca92b155b19c9ff10395f623604fc9223f8afd4c815d4f2eeb86466012cae87dcb3645e4f9f32d744c4f090cdde090f6fe63ed2c79bc2de492745ff63392d86a22239f39a9c550f199661745e9e133f4fc5bd079c29e1775249edafa246e188598060f31a78067dd351b622f4391f694b3fb918875e5fe48327d21ad8fcb393fd5fe65e4802267b9b13e9e8e35258ef4defdd5d277d32251c479f2dea6664911cce23bd9dda83c899c7c8ff6351303ecb23889fe5f7)
(pk 8 22 0x2c56318705ca964bf1f80c13dc79c272aa7f2ce763f7066356ed4a1c24cb5fa250c873388700fde0463ba29d5f0e339a794dfb92626482965a96d0814f8d3bebf8ccb33182427019e8475bf519ac56434fae9a815365904c50b4aa59d026d7396464333ee8d15755c8711fbee33499662d1b49c88336caa0575049d4da4fc604729908a790ceb3658af8c83ee87e4e63057a8493ed7ded53ae62ae72c9b4c7ee6f03e9f151af19929f2cd1c0fc79d424bb3635590a8e20a01863fdf713))))))
(br 151
(br 103
(pk 7 25 0x45f6fc921b52cf24ceb6b9ee239ffda98964ffba79e54efb4e9994c67a30395a92127276e22ff259c78f1871fe582ebf197460793e6daf0687d67b2dd1afc4cb79182673f98a4fa28f378ff236a3c64fc3207996f3a503e6547f705c661a07dfa9e09d7a08bffb19a3c8ff232369f8679c6d0d83)
(br 51
(br 195
(pk 8 21 0x96472c576cb79e16ed3c26220333fc43f59005670fc1c89cedcb7c11a5cad7c19b259e9fe5fa919d67b038fdf622b73213cf3960bee8cc0264fc8a9ed0f1bfbc2b456130a9f8b39d0cdd66091cce7de33c92d91726fc27eb9aff63f150fe7c666daf0c8826f09966c9077cfe004ef957e8acf0880dc607bf87e1bc9e64fb0189f7f6487f15a509a485fdc62abd3a9c76495e8ed292d6c9f4f2481fef088484de2788389f837d)
(pk 8 30 0xfd662ad75fc198fedb5c0ef1694643fa9da341e70afe55c9d2d52dd30ccc562e43f9ef4e879dd3cf60fe2fb739c7e009987f6be6d33f5d23154fa1e7b0c62ffb0e2590fe3f42b5b8f5de921666d71805e5aebfaae7bbc9377d8fe7cf79de4c19fdea4599b454eb5fd6b90febcb7326afd741ebf8c5df1f3f8cca6e3772489818acdaef2b743a2f42b7cfed4897df1e11d7e4ff93b9ec0e77c7f93113ad5e13be89f14cec47bf93e62f7457977b526bc791524b60dcca29988e3fbe8b71a21fb89bf91920f8bcee19d393f0f4f41105ee75afc26b779304ee9d03ad8c4aaf17b84d1f24227d991e6bedc030cca8348190bc3faf8a1929ebdee8e0a8c5dfd28668bcb353bf39cdae353afab8bbe0f23426f779678ceef27fc983))
(pk 9 25 0x13cbf4ffb9dc4f0f49da9ae9ecefa2a0cee03c24ba2e7b91c34b7131669f103bfb613edc8e2fe25976c329322fcec2e0067d97ee0b89975dfee42793bf27b96fec8eb779f373c9df5b3b84d4cf7fb20fbf41f79e47675c582d7369f93e779d35d3e2e4626d5b9e5546d834ed78b25b9fade49e25d0915a9fee1b97f379ded28f5e2bf899ed1e47b509e81e48fc75c50b89e3dffc24d5e28f511988ae9ee0348d6e27e49d19f99491df6d45147e339129f1fb043f77809ed1789e9f1fd793fe253e49d64adde3f4e9ede266458327c67b6a24f8cc8f93ee5a9259edde8bd06a36e1a6d608c76192c86d285d6c3f47d9e01bfd6e9d27bc4451c26e0f941e39da918f7a2ace77ac8e2794980f2e6ef30f9e488024f999bdd1a891cda0d13f17ae24174db6a23a2bb86a9e927785c92265babc6a9ef15fb5f0ba460f7d)))
(br 157
(pk 8 23 0x134e0d16869545a7b971a3c4909124fd3613c372c2b6c4f43027c91e1e6524f39a945ec9983ee172a91db419795b4dea47abf1253d17abc825b8f125c201ff04e66d76a4efbdd4e5bd30b9fb929ee224acc6d6a9b3febcd71fca30de68120d7f9895e6a172196e6626103f70491f6e0c3f7f84e0f6a6e3e875159ecef8136d333528cee1fc37339c3c64caa5cc5e5f8087e273104c6d8be0c6d68c6d1891c4e8a3da708e7a0ffc6b31050f4d47a0d9eb7af082da0109a0cb4310253c7e8f83ced)
(br 178
(br 164
(pk 7 30 0xf7fbff7d84bbd2b3dcbda2d00c92f79a43fc90f3f26e8f5d4f93eea7d3fcc4f76a13db29c7fc604c192dd18cc87869353e335d069bcc14d7464dc62d49645ab616ff8cd06388985a87b8ddce3cf)
(br 124
(pk 7 21 0x175fe9f8a6d01e1a89cdb2881a793f8ce271f92dde7bb19046b609bfdd54d95d1a496d36879d68a4324c2ec11a35b89a7c5db6661b6da48879df35678f6db0506fd1992675adde42e64f2ff2726cfe2443e7c9e77654d53f7)
(pk 9 24 0x93febe84ec266893ee53e08b46226e41e833e26cfbfc7d3bb3c4e49bf865b427434691482f75324d9e774d4f876e575fb12427fb105ff74cd2a0613d25e5f7de7b26dd407acdd0ad949313d241a318a18db83b50f1b5d69d6b91890dc65d379260d5daea6a9ae7189dcefb3ca6da7b2b6ebbc9be956d4571e43cdb7d035e2f27e24d751ead069aa34626d1df53c54d21e263f77b2b3c3ff22fa911e3e89b37a9d46555b5b8929eb8f99637525bd159f3f975a34f93f0786f346c14fa0f1b8b42a4f3beff3b8b58270a7c7f0f29d74f4d725b369f64e5f4899f151f4ee277d9c2a641f7493259374f778d737e1154cde73d3bf4245a329b7794e7537fb91b6c261464e753f197badb2afa7b3a8357635b47546d31f465dea714db434a68d538379de69d8120116ade78f71db4c933e2b920b6ab8c81bda7084d7e758fa833f62a3d7f35c89b3797feabe8b56c6e418fa20dfddeb600cf86f1b9d56f3ceaeb11e7a922077d7dbbe6621ee8eb8abf24d4f23)))
(pk 9 28 0x18ff381a53a8d6ca78d3b4774981a3f96f0267c624336834ee9bbe8cf326b9b8096f9e7c86a73b8dc73cd7f8bfafbee32ba768bed6b8d0515ce9e02b2edb88f4e7c27197ba8a9e945dbfbbe26dd4326e1db4e453f3ac1ff95f4f23f8cbdc4e2e227c93b7d049749c0782b3ac9f3e93f360d27cbf9db6c4dc9fad4986e26ee108f3e0567ab30b67bdf806e953453ae7d34ee0521acc873f77a9e1e02eb3569373ae7c554e1f869b42683ea74adc898b2323a29532f967313b3b2ce70966ba9b18add05eef4182ed182f0b11ed8daeb05ceb5b157fbb914b73e7a239b44e75df4411c76c545acf3689c340dbe9dc86a74f8bcba5b2a95713bc5b46d018bb2ace6879663a9fcf89e7757c4d9f0104c149f4de729efa455f53ffe4df7c916f14ffe9f4d2356f9cb3ce63ea79ff2312355d1a5be0685670a6926e9bf21cfc314dc31a2b3be878a8e7008ab28247d4ac05e7753ab53d0e1b9c5691e76759d45fec22f67642c63fe3ebcb3cf47e7159ab9ceeb38f)))))
(br 84
(br 151
(br 124
(pk 7 23 0x831b69cfcc49fd9689350384d7e4913ed8bb49e4e73f91160ccc3142fa2b22cf88aff3f5b3c669090bf284c8a6722839e6fd96194922a1f572e4a2479d2293c77fc9256d4577f224cad7bc4af2c974c9f7522c9fc9ab36c4e8be0f)
(br 164
(pk 8 27 0x10a6a89245595df320911fda7b437ed52a9664e4fa17f97032e7f4132b81b6aa2f26ecb19ef1df79e9077da532559a3151657b4ef15513ac66cbe49beb8936c9e0ca1114ca19542e75fb0484e543f10a1cd3f517a30929f6c8ae94735b1983a08d3c6ff22145a6a3d39161ee5df5b45267f6d543ba5decb23967363c6520beddf4527bee43ae9d373d84e628bd0e6d23967fe2cc3b3a0fc45a3bef3b77d6d3aee0f72b39d82b35cba0bfb47e4711cde0388a113ed9feda823bfb553ad186227357984e8e0911cf73596e8cca2e19f68f7e4a75daef5b0cf1f0608f49f6f6657d8fa8eb619e7433f24eb2bee7c4f493db1e78e5d37a17c18856ffcb9)
(br 188
(pk 9 27 0x2566a6bdc7c0e4ae3e994424a66f650d7c72233e9a9cc9234e642f4b4397e8f511fa25faca491bfa54e172541890bbe9ccbaebfb3dd232d3fb431bf2a825969e2289c469a6bbca76d74d5d1b28ad159c6eaf6a2f6b846da8924557d5fd7e6aef74b2ba353bbe1f4828b41a289ada78aab0d9fc6f6a8824e951ef0def6a0d9e86173f98aebabbe9bda532204d165749275c27a70badac3272a3dacb4e9e0de5cb5745b3cefc5ff62496d3dd1b2dabafd14065d47b2afd068953a2f23dd2a7f649451dfbeafe260486f2700dd1b2afabfbd81195c52dc7a8b294e45df5956d66e759a8b9ea2ae590bdd2ba0e6cb227bd7f61a7a1fc885e4575ba36530bbe34e65505c98c3b39a8bc92c1bcc54ed74128e6f6ae7f04603d9418b3e2a6fed3925d2bf0433165a70dd34034f32a9dd1bc9249a9fde6791e8a65090b3f9159257e93990330bd8a76708c4b3278b98ae97b48fa8addfcc9b55dea2b75678747d9d)
(br 228
(pk 7 18 0xa267b99b4c9dbcf4390e6f05dd6a730d44fc37bb88f7959a398fe299fde0c4fd950e22b601679dffc37995b5099e9219d94b316716daa64ddd0ff64588b37d3a0f127ed20f77157ecef1d67837997926e3f67a2e7c8acf1904bc9c283ffc2e50a7859ba8c50f1e1bcc8449ccff247db6542b36bbc560c4fb29253c7498a8acee83fbbf)
(pk 9 27 0xb99a014d7ff3e4defae6bac326e7092642daa3e806791bc37a11b7fcc4315bc3f7fa399fe93384abb46ea01a694e92d2a2eb863faeee6b8e8ba631624dfcff4d5f6179ce85fed4f8a79a35d6d1b35d4b98244ffe20fbf930bafa4698886326f7b48a73e5048c6fe0dfcf3e5b0d0ca39753fe60f0e1c9926a72490e783e993e7e30fb0e414687d4255cc9e09dd347753cf0851ded7534794e3b89e3a9c188ec229dfd060338cf721d676b8d38829a63e498fc3ee79c040342a76709dcabfe3b9ee5ed515a683a7d9d3aa0d9ef2a62e4268e6ff2e3e2e726709269d311c223a29d4c9f86374babf018ef8c55a3f1394f9dba7ec3fbe85c85c98a799ecbe62c1106a1d348eba3bfe6d9e4de457d848f34d7118c790e64e9610c59d80c9e9d9f06f4599110bac0d7ea2b3afc72ae1cf1e03452b5fc0f6c8f007a7c812f24dcee9315747b9cd574ff873121cadb6cf26e7498cf9ce23e8d696cc49ba9d34371316cca9917c80c118f45965facaa2174532d1c6f0d2e245cd478cb0c1a01938179ab645ae9380e8ea213862126063794ed6547ecbab68745a9c9ffca7c1eb3)))))
(br 166
(br 86
(pk 5 18 0x1732f2a22d79a6c4e22ea097fb3b2391e55946073e3b46f)
(br 96
(pk 7 29 0x2eb547908c76bed5dfa43038f1eda2cb6621221bbab46f2586f2761b285c753ac467ceb1fe514b60c581f9473c8971f36653ca5dd3caed38b2d5c8e0713889e3c794f36a2379e3cffd96f2566ef746d7)
(pk 9 23 0x92389acd35e6ed5c574eb293cfd1ac2dae3e9e774ebce2a64eb9fbb35fe1711e13af9fbe64f9565137e72380eba9a6a2a2623e41747825ae5d09f9159b13d377e0b7f4eb1067c6c1d47aeb68ff13e684806f21b479d65bc12ba867ff8875918bc42548e26a7b6886fc9c9b166129ab78fa2abaf7ceb00d957e4f1b48beea749d443442ba9d1578834cf6a13c5e959d2477945e834ec9cc05677c4fceceb3ccfa3c6a376c2ea1617658907c865da8bc5d52b1a838989e4e44f92d803277933887fcb73f925ce7d668f2112c8e4de1c864dcd15d4e7733bff6b9b44d135d0fb3f9264953c8cf3936ea9f794f047fc9c4f9e3c52ab9d7eb34d29cd4e4b6b8a9d6f16551352786843ba6586a8ba54e95a6bc594d56f3a51f0b4d9e24ed71521093786f2d831c05affe27c5bc46f0d938a8599be7cb7875d596e956a89e386ec36509c376a9b017acd1a2a1b5b090bfd85bd0bca7d969e2b9373bee73688626fb64ba33ac1ab68fef)))
(br 181
(pk 9 29 0xb71ccc7c8f6d6191cf5d142be2b1b6ece4791e27365b3c78f832dbacb7e491f9e170036d9ef147a68bd5e1b32a39b3cc8da6489b3fbcb62d771b674fb7dc8157ee3789b69a74aa8a95f385c362a4dc12ef6b8cba343abe680a33977a806437eafc33d326cdb8d1a5b0e9d7449a445fe6e78b693920cec97dd30babf2c099d08c539c65179b592a6239418e26cb476a5b2a9b4eed745e3126ebffc1b4f20d34ca9aaf26a995090c674aafd2986677a786d4f2bf4cb17aece53f11129e0ccb340a9d6d00a12ee4d959cee8defb24663145e01157e968af411725780c9e08ad056618806fe188d72c2158bcd7052bddffc9c1f83a2c95131b724e39f3acccc7caa32504277f083d61dfe45472eaccea41af27d3c8f23c890c09ac8ea62139f15249d78dde7590ccb3982792654f138657d65b8d732cc67e27d04ddc2a27119a1913f382a9e4b26abceeca0151fb5fcb275a997d1131f45e873ad7f77a69ddf71e126f)
(br 157
(pk 7 16 0x1a60fef3b04639a5f838aa3d77c9391f0b3869657464cb6c5a7685b446b9e43992668f1319cc9d9313ebdf68f1b62f1556607ff035fe32bacf5109ada4833d7b2b3c8f91d4df6a2ba3b57e137b)
(br 178
(pk 9 30 0x2cdc8be3aea069f795cfe2d5657891f0bc9f7b24a884e3d8482071e6f8aca1bdb4553437cfbda1b90d940377d44c914f6264788f8ae8ddf6d52becaf6df471a2a0dd1806efa488fa1d3e0f9675cfe557b384c4ea2e365f2199fded7da7330124ed4a71bdce6d11f85e877b5473987f996aece66d4f9a806f106c2f7594e137942fc9026326f0df368736b26d195fde35b633984bfc92875fdf7204d7a6d0bd34648a09273c7253eb69e3fc26b6759af96512427a43be27512499867097f93dde13fb032fb4d4fbbebebc4cde5fe4f5bbf01de2369e21884b031a9bd921bd9336ca7d9aa6e7c8f2d062daf1d367d84b3c9b37973f8244ca2b9f2ffe48f78a56fb3546a9c0ab6090eb9cfa1be0c8375b27a8b6ba8a75b2f51386999a3a657a3cf622f2ce6bfa1d937d809274f77a7c1aa61317)
(pk 8 22 0x35937d976a7334732ca9d1e2ef2666bb6e9a7436324f6d7e9c61264f9046740d2be754db433f90262cee19c46fe459b6d94eb7064e14edb5076c2e7b57b04b37e825e43720cee3e86e1a8f8c99b5d13075c19a91c030695f6d27966af7904a2f3c06ace7cbe8bfa6c3f1ea67727da9d5257e5d3f3cd791ff604a78ee4e2a9dcd49e3f470094f65f180732c8a2f53addf1e053527d151c348f1393db40917d8f13ba516a77927893de6627dfcee9d23952e8cd3f926f))))))
(br 164
(pk 9 26 0x3135136d798266db63f157f7049dccf1fd0f0825aa7676758751a0d608fb86ff10808866813e8c41ea01eb99d8c4a8fb35d4f37fccec6c0323925949e3df2ba36a65ba0c7fed8368ac1ea6b869820d3e8a74f00db4f71ddb47406314275c6736c59382635e2d3e10e2dc7ed2495486dd963f139d53c1d4707404ee2dd0ff8621f924f72b73e9760d676da09c67fcd5748f34fbf7378b78b74734847d069abade3afa4509ade3cb768d9647a383eade9cfc8f4911d0478e8f8a3f812cb479ec9c40c1385f6c2bde5b96e8b315109ded23346ff7523947a492cbfb1f683ee259f7140921ef5c7c82e323afacb4f2e89cd4fbb6872cc8e4f7723df636acd3be556eb65ba26aea8b439041a5991e1e6737191de3a1e27a17e587d759ec4f2713fec3e8a8497d45893944c47753a9913c9d6c26e8d0f41307fc4728fdcb981)
(br 124
(br 151
(pk 8 19 0x3de7c0e77a148d4c9f8a213f04de6897d4932c9c873316e77d321e35ca9d24036a0ce999ca7e449f10060e3f48d96d896f2b7199248190516641dc3acf41e339ac524f8862be87e84a61f2fad2a7d440f1728cad7dc552490adc4895e52381c818ae3145cb19cb2335c4622b8fa8e6e51beec7675b550dc6a8544c9946b4d07bbe2d3c653f19d6e75b5f48c475f576afc4f490061e458fe2fcfa41792792e984743c031662c930fc1e212483f5)
(pk 9 24 0x9a0f85d9f9f4ab96d0e4e5b35c87e030fca73e021f482aa13e731653e7127dd7dc0a4fa6c4c4d87259d649ba31ae49b8ffbc4910780c8e6143c01ae2e730fbe5372e8c59cb4f259969bfd4483c4f3627fe96f2c9b051261e21e927ba7990dab79596498912483c0b37231df362641ecb47410924dd3bf238db6e5fc497f2327827d1b3f8c278867fd46b3714e75f97ed4dae35b94d0fcb04d1c872d29ff893e253919e29b8b34137bb2cfa109c4ea707cdb8c032195745177e2f20def742b22dcd9f9ee371c2c2cf067420a0fe00c1e930fc0aa247458592582ee12c4d6c4e5b2141e7753ba3f7156087d6d2989cfcf23ae7f3b14fdc260743e58e8aa49976a17bca6b52aa88db4c26cb04c15e5143a5c8dbb543f89e31452a11c846227c6c10f7434c93fe13855b5e59e1fcb4ef369f421f777352b70f026d5156d4c9ba1e3ec1e5b01eb700b3c8678bb8fa0701ff4648e7f86065b4ccb67e0093a1ec118827369f8b))
(br 188
(br 226
(pk 9 33 0xa6533ea9dadafa8575825db294ee2c9f2a8fab72c8379b368cbdcde02437e353b217b9155820d4586dee414565e8ce72afb4e7f21b474aa1b69fbd9306951ed41f6ec379150835e5d65c49b8cdc932a90fce6264c7d15654f9556ca74101035e6c13049fee27c5ad8f7e4f741651c7937b8c471656d2706f3e9eef6a14fa9d9c6daf2312ecaa5a369c67d2dd9c259c86878d0abc8740a420291b6db43e9b5030dc2786146da8d9a3dc34a76c9b68c5e51a550de837f06f154f1177f4d3d0bc857d23e8720a2824c431daa1313c54fa5b9ae8c865b6a30343afac3f25b278e9349e49327b0de47c5537eceb228c4f675bec8afb259ecdef3701f4e0de9f0aca641619091f194d793d9d6130ea2fda023ce61d49fecce62769e43e3156ae4d321095ca75e8d7df1c1ba34a3f729a2835e67c0ed31c22bd15bda43a3e132ea48a8c5e50aceb8f81)
(pk 9 34 0x270a71a51b6a3c361ba28fa09073767a11745b86499d640c021b955a83713104de5d834eafb7b86db6fb792ad34509b3e041b5b9d68a40db54c6018732a9c587d1054560e6e844202379260d45ace85620a780a2b98b7b4da59d874e3edf3fa9c7d1bcc0dd4e72abee4ca7457f6133037b764b74f8eef3bed944c9dfe4e8f29de92415c542b0153d0566ebe9033ade2b703073708fa0903162a01bdc4e20a35e5a978adf720e6e6a481b3d1a09385bb49b89fc0e9add14c443b550e77e4ded1c2d5cdaa1aed57bf7a3c8f8c69903d1b2653412efd88fdf4ef4936abac031b55037489cdab4e294c62b77913807ed77c6d22c827581d47bcb737b8d025b097888fbd9d1981f915cb8c82f3d4b74919207da29db3bfcb8c0af6ba8253c4f6513fbd456433d9d705e339c17c52de158094fbe8b73bc9cdb4c33f51916f71f8a04b2a7afbe39756c4ef73acb984887bfee9c4d9ee4e7baad319c7ba7d6e6f28efa11bc27febe4f68fdec640d8a493ad7d27dfeb8928a85e1881fea35781cb5d2fd966ab989c710ea784e8184c2737853bd70ff909fed550c63d14653f797b84d6d75efcd8ef9c28698da377f))
(br 204
(br 108
(pk 7 20 0x3bc6dfb2138534823e86733796caf05e36bdfbcd75c21a70696604cef0c4998881df57f2113d3a39bdf658243fafa6b9bc1a2d408c431bf9e48ebf65a1d7d4516e9dc5806bf8e8fac33f1ae12cb35f0c5af7c8454dabf03a29243fafabff48bb193ef40eb9660d036fe5fdc30f)
(br 44
(pk 5 17 0x271ebfa6f4b0f6763f5b515bdc79ef1bd9db2d45687b723d033ed1f5f91dd231)
(br 206
(pk 7 23 0x3ede5f6e8d74b2050684cf23fa209108e9af17df4dd4797d874656e8725f7e76379ae6d77bedec5daced86498a2df3bf696cefba4532ea61fdbac9a437d145f68a7f87c09427d89b8f4a6a07fa96f7d7b8fc4e77869dec2e8d6d457025d47)
(br 68
(pk 8 24 0x37834810975229bc4e47355d09c34b8fbac088424da2bd38f29db7235e2c48f66453b8fdbbdcdaa28dec1ca68f1b8a7ae92026cddd5eff60edf232f70efebdb9257e5dfb04bdfef16e8fa64de56594517e4123236a056e1fdec77d0806eec051ec438f61a9a6f5df6205c6a2ea414dbef5d09aefbef134ff81d70f9fe2bdfcff2048546b983e77e189826d46b8fea2cabf3adde5d984b32aedaa09e1869aedaadb0f)
(pk 9 31 0x1b5df7d84caa0166d09c259ba09aef60fcefebdc7c3ee19d618993ec650b4dc524afa13a2cdaa53e320a2efd74260d2d73ae2137cdbdf22e04eb147dc4ed4f749157c8d4a68b7771e3253b71057ae35fb7b127320a8cd8ca3cd52c04fba8a3c6f0392736551038fc1a0979478df36fd1aeefb504e01bbe6afd02bc8de0d618fe53759ae9233d287ef01fe98a3ba0d448fc0e8f65cd8ca04a6cefecef6a779df408b4da53cec13fb195bb2f39ba99ccefae3e7de764912ba71e32b77565a3e5379197da46eaeb455f400fbdec74b9fc3e80377c769257464f7de1320af5d6eb8fa1c82f4164d14d72598f6b7075a8b547bc839f78fc769c561fab7ad343ba5157d5da041d7ef1cff4c65ab99ce3cd7b736806269d63ebcd74da3f45d313806492ed068ca0bc128f61ed516fecd41a01c0b2dd5157d8790f2176caa43e6d7d24c6a8441f719d1240c0e15d24f77b1974a1efe47)))))
(br 86
(pk 0 0 0x0)
(br 108
(br 244
(br 166
(pk 9 25 0x1461f9c22707f93208dc9a9fcdda1f8ae82f872fd033c73b1b5e74ecc9bdaa7a7ae26f5fbc38acc8e04813ee2bafa1a4d0ae6f13a9afe840dd6c372c64db537ec9b195057301e9bbfa9c0d59825defb8b35caaa722e1e3413b147946f7bf8e7b8cc1781af75c6ece417cd976740c815ba220651f78ee8ba7620837cefd02cab88757675b7bbec84aa9f1af93effcbfad2fe9da8c389321cfe3403c4d51e51467ea771883f640c55e34bb3d3b3fe89350813dfce0687fd4d55aa7212387f46fa06ea767e42f69bb4ae13aeadba935a926a2354271992dbdd025fa2c93caa27e8d3fe28af7f01271f0267c854464c9f3957052e68d006e25fe7ce768c8d15d5719f6ca7e70fdb48e60e9f2ae1ff8c46cffbe2afee1b4fd9316bdf00b8c3fd74ac6412050dc7b8fe35732e6a3e7271f2aeaa7b956b4f328dee1a7b9eda6ef09e39b2db0151be5042700ae2498cbeb021b80f46bbc27f3fca65752d4d8cfb99aad849037d237df8b31)
(pk 8 26 0xe73fd0ab457bfd3069bb41cdc329bb6a8e7551ceaa0d02a2dfaf301e9b1f4b8f93883ee63a64f9779ca2859eff10593f745d731108396eff872fe3a38e9e7673855532ea1e74581cee718eb468a6f155ee0506ae6dab3440a998a1c47c9b8dd21fdfb2ded450eb687f1cef719028ae2d42e3313e87e377d88d4098c2d44ea0e1f40442ee02cd2089bae7dff8148e3c426980a3f6d5f4c79335ddef68ae7b906ae815241bd09dd3403b54ff4d79b6abcb9d9320a2e1c093dc8e87e4987f3be6ae60d0df0ea2b6656d31e774e5cc13f19f95703bbd14074ff8cdef7655d11e6881a35efe424a0fb4bfff9ed633da2ba9d4ec3fbfc876142215136bfc1ac9bcc14b9))
(pk 8 22 0xa764fb3e04c68b3101e9b1575f5094d9e8ba2387c726d049673a2c18c5b844ed15c65ae4d4f1494db3d1263bf9c6ff5fc1b0f298aa4e31cec3f0fc13e5bb12f10fc4f7e40d139c0fe403835c296fd03698bf8b3d5863eae2ced7d139fab43fe702f989635079b39cc998a2fec3e8340fff4f9dc828b40a69dd975540de999ca61271cd81def99e842742e25f76cbfa04d4857113ab5ce4498befde0f07d83de607510c62ceef1d7d25a698c934e7bb0d7f1b09dfa4fd37b90afa811d))
(pk 7 23 0x321f109381c36770743477fdce918a7f658ea8515020740c35e9b621ba06c1eff2ed11c4aaf30fee22718db1dfdc1fdfe69478cc64d87eee6a555d423bb5b8119d14934c9b1fbdc65d20731924efbca05079023f31c3206fa2dffbdd0e773be7fa0a2c67172328a21130fe1e79bac3344921bfb)))))))))))
(br 189
(br 91
(br 123
(br 117
(pk 8 28 0xb720b5372af0396e667b517889cc65b894d2e6e6ffddbc481936dfde43cccefd28676ebf956878b7f7c1e33b491233df907e590797d61999be0e024cd262e233ef3590f184ce049640982c6ab56b3c162095ab79a7bc0e6f4f09e2d259d6c153635118eada940a384e19d3fa90780621e83d56435fd0b37644b9c64d4d197d4309cc2a967587516374641ec99acf62e5fc8783caab63793c329b862b24eb4bf8946333168662b0f57cf883e6816a2814bc07e7d5ed702cd1f9aaca66933752dbb0e3afe33ce8322e4b57b3d4ed3e0f8b4178115baf4d6e775b3f)
(br 127
(pk 9 33 0xf69a8956b7e461c7247119235b0f84ec65be980a66d2a71c91d8e13abc66d2814ce17fb65afe4b3565609d6691be6ab8ac765ba3695de9231a2f24e786ea2fd1087d20fb602fcd5ed2a6fdbf4d22ac67aeb6924dc3789d2af3592cfb6a24e532028ca74afe8d3e37902550f5fcd242c37f9849dab3cd569f7dc1e6cdf623f440ef658e679711f79881fb3a71c96cf7e90de283da50b86fd4ab0381ffb1dd075e1942ef0dc6f2be04334d4325f0cef56d329f89e707db8d28fa65d4e918cfacb6503939dda2533c67c4753eb2e1c7dc1f6c33823513b02abd3acaf6a9b4aff7701507b727d83433329d40afe9765a7c6ec819a5e29c75692fccff75338d47713dbcd24b78b3cde34adf78adac779b3c9607659b919206b78dc2715248dfff755365bccfbb330695a9619b72cf19fd30441ff669f30dd964b20689b73ec83dfe9a64630737c969d409126f20f87274170b4f)
(br 77
(br 110
(pk 8 25 0xc625289fb2d0eb79d64ff13fa5781e748fd7dcf0e390b40fb3902d4690f8ab1283ea766e070a95e7e6b32da502b2663ad0c6879b59e23e6b029eebd5a087d7c4bfc5a3e8d67779a1d1f75d38abad272995ff68618c0e33bfda5026e50b208da422d57a050f59b976a9fec63a67df9a753c6965abc03004fcc66a3883ebfa5f3e618fc2cdf402a6ca84becf946dcdc90d2c9f27e1e053b90f24bf814da83fa3)
(pk 9 28 0x107f5215fae2610086e3dcea1e378ddbc4d283edc65db8a23776fe7f63b3993d264a0906033199e4f99ed39283cc6308099ef633d3f917ff937af04a83c8fbab246ed075641e51c902a5e3786eee3cdeefe5ca2b72074ceab6f37498eb41516bafda7d0b5fc38e42a677409f9ece83d94690b485d4032ce878859e63618369ebc8931e5324c6eeab2ae0f18efe5caf9b3946b7f477db2ddf8061b92cd27b1bcc6c953430f3747da5778c77e5da03c74dfa9b3b1891f6954e21536950fefad03f3a618ad78c707fd8066965273cc3381c92bebbd4cf76ff151bba709c7b7afaa74ebf258cff43397dfd690079cfebe9eec6e34a25f67533a16c61536bae4c6e91e7125a43ffba939861a5b8ced9c4b0169d67a7d6e0f8d9e1da584a7113f76f4bafcd229ccefa6ce61fbb134c6ee3183404930cefdea40d37990e4b5353965ae0536bbd3a57277ff5b15ad3bcd743c8605e2a6692bffc38ef33c4ceea19efd6ecb4316f25beda579d3866c6beafcd9c1adc81fe1cc29f152ff9eaf4e867aeab2fc2d9a8bc0e36cfa9d0bd4cd307912dc866d9d5f4f))
(br 92
(pk 9 29 0x225e76f40bfc1ccdcba4c99510a987695ad20f9f0cfea0c87a7c2b07c48c65bfcf3c3353c3fb0ca064fb666b19c339432d2be887d4fb13fbf4d299c875a34e5b3cad21bf566e02f530468592d9e748737036596a8d30f37219db38d9d5a8196fca67321d0fab20f358ce9f1a72cab6e435e55f463d2907afa317f90340f9b06253c9f198078ed12b663f06ab5d1b4af15f46b19cd2eaf6107db3ed3fa53e6e506327b9d057dac1eb7bc466918ce0734a9bae481da331afcc0a4b32eae8d7d27f249e770e1f318a166d1bc8594eebeb181c7733907907fd83ec10292c1ae8d92d441e421fcf34f13f12e0640feed822519c0e612260c96ff74633fd53971e676a5d82f15b41eca21e7d07a6b52b52c97359129e69305080f92a76e21113fa27f323106ba467359721e59b85e5d07fd89d4dd4d203)
(pk 9 33 0x92474d10d0a780f419d2270afefd9fa83cce356911fc44fea153f09e460edfb7525f984b47cf3ee74b666038abbc67c93d9d609eb524031566d3b87f024233b0d1e89f74f2c2775e57990b883af00dce83cb364da953973180789c3f3f52f55a5dce0b82ec68767aac550ad9dfecfbcb19c1775a39a555dbc3f7675e177389cf6cb694673519893ed3cd24bdf474fdf789e6a17194b0689e27333ecc625df5b3491451e98eb0ba466944a6bbc9627a483e7b3b8cb66a6b75a09d442efd2aa6477d8fe16350cc8487aadaeef8935326141e9acb21edba4673ac2e73a3a9baa8e48fd4751679262735194b93c17ef12e9896842147d98adea6653238860f2480fc935e5033b5cb198b5079571bc841f20f323afdb243741e42c110a8bec9d43fcd0799ca73cd29becfc9727a9ba91ccbf683cca07e8a130e460de68fcdd89e278683e4b4b8cbab2fe90edc9d126bcd466ea64e56944e4719c7e83c2eefe8c971de7e61648ccbff4664867a39787671293bed171d2e790f5b9432c621f29ced5facf4eae2019cec64dc7f078cf4711c0f0fe69568ccf673c1e3fcb9f)))))
(br 127
(br 117
(br 151
(pk 7 25 0x186ff10f057f198dd91e638d67d9e1062acdceb34afeff0f81f0bf98ed10cd50ff664fb7cd9d135e98d538fe218a88d5ba355c5c6f19d39d9ea60fb046aa582f946a4b1aaca058fc87d7a0cc23b4df659b3a63307cebef15e1dbd9d6bea9db8d54d7d198f496d99bf6ce72ae2ed3b9d2d825bc1673a6e4fb7c05b5cc2015fccc1accdb381f00bf5a5517f8a8d573c54f)
(pk 9 36 0x1142eb8bda2a43b49dd947bb753258669eb63547ef131f259f471062129aa558e61c4c5655c025db9bdae8c0d5ca8f49950fee20ff2ae631e713cb387e64b4c1773078ce7789385a316a1266a863e62ae705d709c13b355949e1735719ddce2dd7059ce39d061e354b22d9a34bbcf11fad90c2eef718b69bda9a87b181da3e1682bbc5c8c5687a9cc62c99ca7caf6a69a6bc578ec6abbc5c8c56173b81535c7066b92dd26a718771e3d9386771659ce7a56d30f6695a9e699d0b9ac98c0b55b52f119c38f8fc5ab8eb984ab804ee5543d342de71152cae2fd4d5dd7128efcf9e3c6685f75e2935a8ebb71dd3dde4b65229387e6ecab830fca838fcef393402c9a0c2511fe7cf26b7dd4aacb379953aad7b4c6e318b04d737ba313dfc3791f3a47d7adc9dab5b25b293ceea7ff1ce66cf1924d0f0d51ae3c75db916990f17165e63558cd731d135c2f34774db64bc34f86e5feba18f38b93723cb596a673f50622f142d8bd6f20eace79f05c87eba1cfc8a3b21ec9bbca8c63fca0175d950ec3f33260fdb96f6c776adcd5cdd6e51afa7383977ccd186efc4ad739a35f58cad2b66bc67dd4634fb7d3e0f))
(br 114
(pk 8 23 0x55ffbaabcab53c178ab73fdc1e53bbd6e7487b8837811eee97155a0fcf3fd2c4bf133dc74c71997881c926faecb82d321bbc4878233fbcfc9d25de683ceb74664f3ea3f01eeb2fe907aad4dd1b053ae3339f6cb6192d5a533ac7582998ab6a843f69d25817bc974ddd191e7dcbd79744b4f12e98fd96e8e047ff7e4cfb83c02d7c18ad879849b9671ac619741d59faca0ff5a230abc31dff5621cc74f1b95da5def3790f40a246682f172caa2f13ad4caf9765a0f5f4f7140a9e7586e336cc7bea9f478640b74a313f2ccbd18ce4335e990acfc97278399402572430466579feb7c9727f886283d0f37d3ef6743b261292c7e78a7b8c54a7ea6f3f4647bf37191f45063f0290d93c1289e37d8a3b)
(br 118
(pk 7 27 0x9d90ebe943b43658d1bb9145caa3676fae9bcd228c770dfd0c7fc1dc39ae41f127a7fe19a56a28ce17f9bef15349259d674fbef33ebcff757d92cd5df827fdb19089f3531ea166ff4bf596073ee29afd466ba0f9f6d56c814b0cfd1d11f66a8fb2da542c86f10bba8f5ec7b39937c671f9460d25ba365924d260b579bc5756c4ed290dfa7fa8f5ad)
(pk 9 36 0x7d8d58787681a2c16185d992ae1726e9f4d02ffd5e6f9dc8961ad9240eca6483c76af02a9d13ecc73b90b6f8cdd1aecb8343296be9461a4c9e83e4e938ce0d518e88e79fff21199370ec05652d02cc90b6fafa2cbfd4641eee24c087f894823ea6b2993672df48d53b9be79a68dc9281fb3fd743344ee9f5f65c31f2d4c6720f07cc66920b4a1b944d565a98ce9a0e0c62d83d2e7fa11aa648bc71cff5196f5b1b8966ec660d5f467cf1be73ff9386944f95932a6919c0e7771815ff829e0a710c1e6989259fe926e43541cc8ddafa41f5a9ed9a983466e8d963381adf5dfd3fd11a19f6199aaf633ff7c4a2d47f93f500be94926fb26be8cefd878341f3bb043b40b2dd689f883cd2bfbf483dbe24eb8f5e673d31f93a0cc6f16cd0eaf3d90c1acaea4b3537813f5dceb898c6683fb09ebbf75635afa7da161b04d5957f7eba93c5))))
(br 117
(br 151
(pk 9 29 0xba24cf66f98e0f81f27a2a8ba9aa04aa715af38a1cab91416a647ff91e5a533c629987b354028aeab6389f8179bd1eba7d2f64c5509412c3a9d976e0649994fdae6bce8cdfec1bf934012ac37507c5fcfd44aa6a97fe066141e019d69c3fc12db5ccc9ab89c5ff0f1af1e014ff1835444c7c50b86add00a98aeb9de335b0063cb22d788d5c3381dfcd71aa7e60f1a19de7164daeb719c9ba9c1ea2f13bc5c0b199df4ef691d15060d6ef0bb4a871e26c7a7c0b19a0de25da9d0e167f3e7f11c7693d85a53103e6ba7f8e74379b3a7c0131da311c2f946b8230153b2ceb9a245b728d6d8259c96ef4e8a871ca73ebc408c86713f25e1c48e8f2dd8c56cab65d8168aa21f3541d938ebf153d8fde275f789c731e39b9a89a6387c9b7670ed5da07cde1ae2327688f9fda594059ab74d7354fae2cae9cfa8b3a3c68ce3ffce53957007de4997644d12e82dd46145478a74f0e6eea7b5fccc53bfcf971e8c5398f386aae22a058c26674e7d1b9e74a730e68ab3eea55dae1ab474affcf)
(br 155
(pk 7 23 0x1999897057300612aa83e159b0f04a7ee318255c6c615059a95b988650f65ea32b0462b1f57318ebbaf3a5e23f5d5e2682aa9bc3784b062a8776c879c205ff8eb0f21eaa2e56dc77f3bc867e8ecb4321d9dd34930291dc73a0b4779e2587d339f)
(pk 9 37 0x1542e3374732d96867d4eb64ae69d2758e3eaac9a648731867aa3cde1f67cea9f193ccde1f3cd3e2d4d19fd09c2e13f5a72f09c6f31a69576ba16023f094ea6ab7063f63ddd7479cf950ec7896bab281caa3126e35b25d18fa438fabf9d4067cbfb0a7453a0eb9d1c184e16a7c0a49f8cd5d2fe7e2bf5602bbc1e1682df183d7165c32b61e00e7a88e39d2ae1add5922a55cb69ebeaea9c7f078ed43865775cb64e0033fe6d7276758e65b7720f9a78a761e4bff3f85b5cd5731f43a9cd53e5b5bbbb3c65c7e29d1dab3727fa9565a0151b88b65b8611d7e2d55cb73e979461c7351913e52cdd3ea2412ae008a98ad731689c644a37f3abc2ee5f82309079dc5bae8bd731de1c935160aac0acf1de9d9df0f651379f19e9f6c1587d79de47c3d079ce337095b30e3aae746930de0b3bb43ebf5327b05956dd726f939e255b9cc40b5792dd1f504faed492d94eb64abd6e4730a28de87b3cd1a2f60a1dd5454e9c3102816bfba36a4b34fb3d5eab1bd0f9dff)))
(br 121
(pk 9 34 0x6b849d787ffa1bae59cfb01e0fa9ee65bb02cd4aae8db402c353c0d330082b9ea2baf7f2168e2ae5a0dcb38ce5e1536e4c330284a6d388471555a1ed70dca7d90d5b078ab3f229ac7bbc92cb7d93cfa0fdb42a6f7e8b508fd3f4057f47353b8caa1a97e099412dd9f0c5fff447caee9a4bd7e0141aadb3746ad3d90c0e3f7d9942b56491f8cceb6b868cb2f55c27aff2a1328cf07a6a3c4fc3e72988ead14fee2b0d34d2e8ceb0692386fec7b25b40d0cceb4eafeab2164b5e5e6f11f145c37f39a807e23203d32526257d19f29be3300fa665cb28df68569e4300de2073506a23b639e293702cf60193fb666fa46cb5fad8324de25933bb67f4d42b19d3a19dbe57244e19839673dfa7937bde2ad11e99de88c673ba16c35b1978a182510a7ab592bf7889fdea69313c34bf21f51c75a495b45ec1438f55e6ba791cf61c7c87a5e15ab2bdd287aace253a1e97bac37cc7152143c1aae4d73ba693e1714094714f154eaae0f29c02b499d69a4bd0bbc59d32476cc185e1862879ed569d1ebbd4f2fec05f4661807aae29dd0e359f67a21d79d3d191f4ebbc2eea7b1923c7ff89e69568fd1181c0378dd)
(br 103
(pk 7 29 0x20d0d79b46ad100fcf19d56653e884de19c063763232544aaaf424b35038ce83cf4af43003021a8e97b5ceb2de92a6918df798de0d02b9c11a46c10a8cb69253e3d4be3d7eff7e93d2eb7)
(br 101
(pk 6 28 0x4790adc6719806fb2ea4c096e1a336dc60c949cf3b8dd83e32e3b7ce85883db67c815d3d206230290c6d41e7b56816fcb72f78ba36093d15946f)
(br 81
(pk 8 35 0x609826f86e4b07cb3b8d3f02453550b126356e98cb777193f0aa1afe4fc1e7daee50bb4c9655d737476e8f4fa0f40e79141a0fa0f3babd94de1b3ba358ef353258c78f170280629a0fb7c90541587c0816018935d8c9659255cee6081dd73023ea9d8c806432aea685c657263e369583308b2c930a9c025dc1e5d658729a0f37cc7d73008aa747a87bf9961660b18b401cf33d0e019f3f06bc51c00c7d59552f7fa5cc942c0ad755a0f4fbc55a9ec3)
(br 125
(pk 9 35 0x81512053e711b5dd7303e7d0d50128e09be2a3b90c54340dcf3ccf3baa76d564bb72dc378d50f90d967727f60abc5acf1b48a3d37b057f0d42c41ff60788c9679db22f461b604e701339a5491b7c63c8b920d254079769dd4edd1438e5b8ec8f8f4775bc95fcb7ab327a333c35a5ca5b9ddf6a62d42c0df287183c6223f92b8afeaf369262d0d6b2f3cae37461f0e395c9967c38dcdccb962c9521f8269482f5bb4dd811b576acaf5b37636e791544541f15e8784a02b69f36afa49a231c4afb70774e04409884a8942c55967a67e4886fe4083e3d53376e3354354061b6899c86651ddf657dd655381204dd80307b3c862a87378a2419de2a994efe1c78121b3c351c8a3b81f5d1c68ae63ebec3553aa6022d204de4186a1cc633a38dd843e89453f9a5fb6bafe87815cc5a842d64e7867431b6ac694678b3e019257ef11711cc1a20db950b1ea38d547321b5d2347a7df76c6f0bba37899)
(br 102
(pk 0 0 0x0)
(br 100
(pk 1 0 0x49)
(br 95
(pk 6 24 0x2dff925dec921a79befb2dcb91d71678923b2d9e98c476cceb4b81d2f71924869199ce701837a65ff9a3c1ae8d96c1)
(br 118
(pk 6 26 0x3a46b6bd15792d562a8586e9f67bfc1a3321db28db99ef374a8fd96f23087f6f3ef69423946431948ed9eb05d18de1949)
(br 104
(pk 7 28 0xef27e0fb72e9e997ccb741eda5bd8dd244683cda3d79a0f8c4f11db4ce10fccda3373a0f3c1c6e8a8050b4bc1a2d71a0486826591c866a9fecb018cf8941f2e492e97e37a6ff26e3553c928591f578cc86cf1ea9c87a0f6341985d2473adb30c407ab54eef23dbd2e9199b6c1107df92574de7b51)
(pk 9 35 0x224594b5bbfceb4bb8cf66aa13fd4ecc7c7de73273c0a431ce87a164d7f2a1585a0c355365e0d54fd779a46631e7952f35ffd5ae34904b560816d19a7eea2f2ae0d25db8f492ff37cba13b1749d8f51c544b9c727d56df5f728b4cbfe5300dfa5e18e1a33d96ec4685a797406e327e5cb7518447e775c6e9778f57e6300c93b306ab9c66b1c1f4fb3ee9469733891ff8029e0e1fe631aa490feef89367238cc854ead27c0fa110955589610a3c48db6f56aacd6319aa25b08ab89878c72e0ec63f3491e73f7e33ca0728d3ceb48cc821a75d4b070098454afbae719c0112ade875fdfeab64d0782587976858b51cca21654771abcbb26e2d2e87d06c9aae1e817de278ca4ec0a383e6158ed9a0f43cdf00a103903c62d01ffcbbdec9db9744bcb169bf92038bb028eee175fe851d0b0399068a7b7b2db33acd2ad3315a9e9219c0940e6383e0d26e7742b41e1db7c9ef319cb88e2398e9706b2e9812f3994c8653c33cbae6ebea1651924df71b3c18a136b8cd5038358c427725c76058420f9de25075ecb778f5ce4b64aec8e884f0d13ffd9691aea1db))))))))))))))
(br 70
(br 127
(br 172
(pk 8 31 0x3527ade1c7fc3c672e6afb1885b6c4a20bff8d71029649303866b38aba9dc1e2141e07367f71561177122120abde683fda4ba4885a40b1c0d04f37be5a83de58c83c8987834552f8b14cc283f9c0aaf45a1e6b01b0f73b8cb35790f5c77b8c45a6621693e8c683ddca25b79887c6ba7b18a5f4c2bfb1e1fe70abe25040b0e1892d7547ae39845caddd2f2a7144328c78fd873dc1f5a25f5cc20771a0f5690797233dc36c55b54c6790590792ef65538504760eeda999574381689184fd6e7b1afda2867d493082660a31fb94dc207fcc0124dc68a859e41ef2ee553a93c345d452100f39763c1c077b9aaea0f31cb9d7fc27c3ca89f5e6f)
(br 166
(br 152
(pk 3 5 0x6bdba5dee7719)
(br 68
(pk 7 21 0x64ca22a29c3f03d1c9f399ce2d3e4245eb9dc18f38a9644a3277538fb5c16ad3b5077e2a2518ac3b8e1721fded31aae3fcbcac32a9be1fc54ee49bcdfa1fb19968e4c85ae82539fb71d2cef6ce1e18d6a791537)
(pk 9 29 0xb8f86dd51444894311039cd7325d09543f8aa5e5902cd18dc28911584d673d171d38abd692ccf26c0f031ac5cbc4cf6125a8944656cfd5a592b9e725e0a04ebb7b79d570eb4fce812c9577f926054f8094e73b1bf4e79f63e228e163b8efbc30d6aa06edb9cc2a78786b2c8360a73b1f2a95c9971c6b73964fb97954a7615cddc2d18f9e2c4d0c62cc6b8d39a37b4128fe7089b4e4d138e2f6ece1b898dc659cb4b8eb235050d6ee4bd74f0388b8e939aecae4efcea7663ec30fe55c9897b1b84a23f4b176d68a9095bae309ddab436058789b12550da5ee06055c71eb39964c26b4f3da08548bce9b8311f9ac367ce7ec33534d3bdca71b171f9d12c65335ad1b3569098d3ed8c36e06ddf71c4ede3a27ec87cb9ec9a864dd1f10f0d6e153b398c43ff3354bd6dee4fd686b8113a78d46c867b8704f4fa08b9308a8159e1bc9add1463678020561893f2b716ae79db398bbb89669c271bf6c86eaf2739f9261f96a2ca7053273e44a6e53db954c453e4c9f05512edd4ab8fc3f24eb4d65bbd8d9b1a7d9e0d8ff2e79c390826f9cc4f9a4b3dadcae5ab95721e702a1d2fae216799e5526c0e4d3e874593415c23b)))
(br 151
(pk 9 32 0xd99aef92b94bddeb6e358e071f925a57f8aadd2efb21a76a47033d99ade3c8727a9981a5d6e43f189d84d98663ed382c51fb27d6f386ffd0974374662158f609d182c4f5e06ab84aa3ff2077387de06893d8decac10b9ff3fd09ff5a56952bd05ed293c66efa78787fd13ff284a37f3abcaaee06b12c3e2c4f5b24a5df65728a8f1ed31a618a106fdca7ad1ef2d0f3b954c2ff15cf0a8d51161fe5fe43d2ec277212cb040b4bded71ba318a2c7f0746671ee960b2985ee4b29f8ed54e5b9729cd5c6ff9538f4b8ec792dd0c769725b289ca7d2b5734bc6e06d483ba6ff8a2ef95b539e9fe8a70bc9e7c4f296ad352b6991425f9cab697334f289e6f4d6ed5d0f15279a9fffb3fd74aa05804937033b8ccd5a920b6a9f64e7ffb83542545bfe9dee54b72afd187a6a2ab8e27f684eba6a9e0c4964f5da71edbafd7)
(br 157
(pk 8 27 0x836d6ef7190ce5d0ba4d1ae21b60816f335d84eecb64de42dccc4a327da79a8d7ca28671e7b8786135cce8bca5fc67da3c0b18e944f1f44f42c66a61cef1aa5c9242e33ccbccc6a9e4be3c4f0714ccfdc64ef217fff64e3c9e75dfacf718cb55b7d9e89e219ec7699fe54ec5a27e724ae6070fb15fa5513dab9056fcca7344531b726cb9e7c63b09c8796d0ffbdde24f31bdacb35af)
(br 163
(pk 8 21 0x1ed64c6345a241a627729cd653ea4d29e9c75692dd190f04820512e5ac68a8f0d8316b93c588b97e323fc8370b0869dd609d3d5704f4ead78bed140ab9a3dc61b0d18ed9aeee66352eed4e35198353c75eccd9e1c3ee99176e1b3bfc99bd86be5f64b192486c9e8a7a35ccc637d9a32ee3cf3149219ea50e79f76509c2766674fba794eef738fac9bc5d24b38fc745279acb91ef6bbc9f6e6f0c4c61fd3e77169df0bcf62e40b0dba364c7ba5)
(br 178
(br 156
(pk 8 23 0x798f27655cdf7886ebaea67d386ad3299769acf2aef10dd0e894f3c9353d046be6e278b2e14581c6ab53447093ebc9679219d7b3367ab8df42f1be4e8af158ee97e89e96893cb53ac86e8f2827a70cf1e92171f8f313524ec9319bc73ad5eca19e9d34ea924b7b39c79bf387f19dec4ec65bbfad5dc6af2254629ceead5dc66f29d2c494f2eba9fb5e37bcdf676e014cd128ae8e5c6a4b74909be07249b3a3d129779db)
(pk 9 27 0x32a3e84b632611fa2a3d6f05e856f2655c4de2da13d2dd6c963f3ade42771ef1456950bdd37d3cf3815fe42e303a3e8f38573157ba15bec65148a7a4e6a47bab9973b0865c7e8f138abfde5143d4ba46caf145378f31eadc973b4cc6a86684fbf7108f6d8e13dc784f5a19eaf4c4ba17bc455fe8b4f0ada9137d2ba4c47d99c380a35add2ed2f46171a63f5ba8adf65da856bb3d3933fae3a1c8268db55ab9857d29e2b3b0fe8f878a67b12eb8bed5c9ddfab9d385ac6538a5b9bc3da0b81bdaa71e4beae66cec3f9850ed2f8e198ee1f8d9f0335274575cb3cc4f1fd329bc314b990cc5ab0adc6198664efd1f93b25c6f9c72fa974e2998b670aa5c0b1229d162af231ca53d114f178195cbcc81ae6e971ea470c3ab43322dc75687f4df6d4c3d3c454f0c49e82f78e6fafa19d98fc4b37891f8fbd3891c5258de866a279e9fe9745ba47acefeca7879ec4b90991fd174679b28fdfe8b1e8dea3ed194cbac608de27d125e2d386e75a2dedb70872e2b6c278faf))
(pk 8 32 0xad04a87e731695ef904c0da900d3a3cb6e102cb2070d7ed7e8a7940b29d5ed4ab50e626a82543f19ce4f37802aa56cf87dc10fee8dfe0943b2a7f8f659f38b433355a9613523546665359aabc543e84aa782094061e033d10ec3662af7d9aa4b7f8ca2816f6ec54ab87f2a9873cd4cd14c7e431957a2bdf609a904af9a625789406d66624d3d58af9c6f0c476224c76a82555dc616416c7c3f8b25a0143c2d8aa7d39643b21a9da1ee06c2168d58763)))))))
(br 123
(br 151
(pk 8 27 0x1b7a89cee35c96969c5497e8c33cb09efcb77f7b43f9842cc33b0f564cf97f36d313e6771238da369980c24c3fe61c443fabfd11b4eefb83c87430b8e49997e036a4b32aba3657512f264fbadfd2313f2c3364c490c61b727d1c53acfecc9b479e2fe1c8283d4467e4eafd5790cc2f2bf3251f0455d9401dfb0d0ed4abc555aff5b29c93d4eb41e30ab699d4fc333cf2ba320fbf60a1d6d5a75c484929ea507cbc8c864390fa909d3dfa91abc558661b551fb3bc7fe4af2bf04afa287b7d7)
(br 141
(pk 8 24 0x2ff5d2fad48c31a7656589ea7f2790fedc9710599fed35c9ed48058455f2620a9da31571291c2727a5eef21372d2c1e186e2d4814da770fecb239a3c910a7c6133bf9ae05af0cc8261ab2e2f341eab5fca819b6abcc27779b2dce64a399de57f6b9ec0e3f2fca81497f7a0f3ab2caa2abf41e0fcf9deab1c512013509efd6e473ae4ca46af3bfdc38059784a13f56761fcd4979f43702d7f2380455dae3285562a6bf963)
(br 121
(pk 8 30 0x1b43329f24033dabe5c3637ceeda69e10f3957f8ff53eb804557d278687bd79190d7ec26764afed29b9ca85bf55e2d04e62a2bbc4f69190cdf1ed7eaf48c3fb25a549ea06fad694d92af1690f23470066ac91ad3b4aff2191e24ad35d4fd261f9866361fc8e6102533633aa788712618ccc80d63598b331e08f618d6a2486ef6949e61238aa9f9fec0729d3f463564bfdd582338c786bff90862bb5270a8acaabf95764a5e31fbe4996615e68db877ee8de47d305dc8e7927d39875e2b7317f5a56d3449a4f61fde5924727e586661318677ee725eda498c654646f80bcafacb050d4ff3ecc7ceb8e44ebdf8d6a7776a9a79375fc86c9225ce855ae8e0f)
(br 171
(pk 8 26 0x5163e9f25edf31bec57eaeb948cc3b9a244397fabf2a8e23f7c464974731849e5a9da9be1f2ac6b214f9be4fecb7529f260f0cf799261adc3f4c1e386931265e9f03a25deb98abe59f74ff507954715face19b5205afe9a61e4c033aa7d0e78429f533ab1bed47f4eb929a388c9508f4507babec476aad33c06870cd8d976c5fb24039748dd191c33f6cb37dd54e165b3f25e3538ae62b87dca3f77)
(pk 8 30 0x7fa7dfa63e0d5781d45732a88e659e18eac653e1b00ed86eddc97f4625ffaf686d5e63154bcf64761bbf293e3d99d6ed4efa6074b187fab70d946073d9fa9738e0e3bf4d688ff9785619ba98d3e016523a68b5401c2b2587ccfbf1beb70dd686af388e7e3523c495653d7a1c7f2325e2ce0f86ed50c4711eac36335be59fe9f5133cd5218a9f67d0ce251f96777db324970f924eb7e93daba255a635b3d8d51c36b1cc991986032bffcfdfb2199425f9faef0b79089313cf3a789fe76a27eb89f7f51339e947787003fa6b5a433af465f9a8399e9b925316a1325933190d370b40ebf8ae7739d046b30d58e7a6c939da9377543909d6437468948c36a34e4baad4dec3b8eeabc3984e7c98ca5daea7fb1dc64d3efca7560dff4fe0f)))))
(br 115
(br 121
(pk 9 38 0x5329a6e62873098f95c90343d7596b9afe771c5ef90de27e97779e7f64d5507f49155f427b6cbc2e3969998cb7edf25e1d93d7f3557a1e4bc1e1fcc2777db8c6cbf2fd4cd6ea9e40cd27e519d6324323bbcd4a7f6b9a2481ba3e805ef971e1e18c8c55d542d4920f1b15204d72d7d1ae1b9b2f8b1029e0ed4e7723b5de243ca0b0cc3f87f0780c4f0c9dc56e9abc52f29d2497d357a1f8616a8c91c5ed1069da92cc0b438c267ce73cbd5f9497fbe557880688d0834a6326a649caf156df9d46d2e23a0ffb2998e24ea41ae9c8c0ddf8c73ac02f123bbdbe53c913c920306ebffc44b0cef94cbce697197e925f50f2a1b9b3477d80eeb75de1f8d9c4fbf23984ee16ae1becd4f7d078ac5f381fc8f957f598037699e665eaef3ad75f66a332187ab31bec300afe2b0b25f16363680cea97c46447e2af06b19e219b9cd58d0f0084aba73c0954a627fbbae19b9c368141e55ea73f784797bb9ae542ed8daf7f7ff9)
(br 151
(pk 9 28 0x750fdd6fd0bd4e8f2180b47a3a256ed9886e974010f92d9ecb3b99516a25d6d71b3c1b7f1c5de4faaa5e30a11dc8586552fe6b01e667799319dc7c6e41e8621b489e3f92487c78034c50f610fe03c3b47b8470a590c67af4c41e8e4f10dd071dec907de6b1c0eca13b779bb7544b669e433aa3a3d0bceb5d6f8ea49a201fe50bd3e3f0fde4c72999c7724a7c7f955e27f79ef21aef884741f44bbd465a3f6e88c030ebba7a65e485aa05a0f64996898f23f91e46dae1fc0b3b90dd264f7b524934bdb7e11f33779a436777616adfb2d848e4469f83e9b51a976dd4cef83c4f6f924ebfb29c5da63950dd538e21f3a11bb24d1258660e53cd28bb9552f03b615387c2198e3741e44cfbec51617ddf9951200ccd7efb03c426a69f0cf37f9b507a7f8c21f5f4f232fc92a76a4797)
(br 106
(pk 9 30 0x43176cfa2c712e06f112442c319d128a1d381f70373b8cb32abc4da3b57d6a40ef375bf1254e5fc1e5aa19c76b3dfef1373b32fc07ff00c969afb4f8762d548d84d4c588659bd127f25a7c9233a9e980700f6d73b3c654c1f218d5069b95fe8a38a26f834968b79a391f539aa68ccdca7dde49690064958e2a32691249fbfff75534f036b8876df45a881c07a7c918dc43491dd8fe0f80d6f86f12a76e0d5315a9d0f61924f68c4549b8054e16e87aeabaf41e3e95443c1280a1b819ae6251a778bae4b3ce8443041a7e757b0cab965ef9559e84cc1b9a58e33979fe4741e1d8e28466ea510764dd2f31f492217f8da2d2f03ea34d0c1b9a58e4563765a0aba5eab2d388aa0f00876898cfe239da21a5eee44bbc923712e7c19e7b68c621f443390eac9fd7175cb571f50a7c1b95d3483e5e23f88cc960fba924ce5)
(pk 9 33 0x2062d01e12a8a793f907d8e5d55f971b572240649649d68f5f8cb75b3ca88d451d929c71e9b3946e37f8b48f5df26500a7e1ef328c2c16d175cb52cb230c7cb184cc5dd9f52e8f4d9d0b79b8cda1d909768bbefc0eccee315c1cc5a87afc478f779246e06663dd6ba5eff48c5a51907f534b0c4bf249a7328d9a13670ec6391d2c5743c4b6d168ca96376f9cf2ece3975ddc63872fbb44b0cfc86ef3b70078dc7a3367837eed36fd86713ff90dcf3d5fe97867d9fccb6e9a659f47a46214e3a7c1f4765925f7e20d6631b5645a85a964cbb3ba1e6735cc5477ab212ac6b87c1e38507a1ed48f467ae5d690ac783d6cf2805fe879ddc6697dd3807f28b4ee6389ed9c6743c37348f52371a3862b7199e5a357c896ba65f2f15fb2c767e186ac369816a3909fe83fee997fc6514737f110cbcfb85835d50c0ec4a07daeda79b3d4fd4bab261fbe0c76be7969e37f2ae0f29cdb0b326aa0cd96da59e31aeda88de668bbce56aac5866e0241f2f25e87afe012cd5e8b19cf812d11f5351287bdf18e9f308b52f00a10716196702d7f1f5c677212d2fe168b432ac35a8f31b17fe70799))))
(br 172
(pk 7 29 0x14d92b72483e6f2ab2d1efb1f9262a59a1e73bcffabcb2154279c10ed2e057a8e2426f6d11e47a0f97f91b4573f0ec6d4297450da24ea8e3686a081bb678e3d4fdde97357390c02ff1b7cc4a06c58968a4703dd107834b302b9ffd9e010955ec15c4aa8b0ed2eba6a978dcf38677)
(br 121
(br 143
(pk 8 30 0x4567663fb14fa948dde7fbf63c8637ebb2914637d8fa5534d364c3f9ecc287bfe5c65e77f8092e0e22a263ca8d78f03a1c87493594cf48afbaf3fd2f0192e3631acd82650f4fb47c50dff81c0335c31a58a8ea7314380649718163f0084ab990e55f637a286eff3542cc2cb1f4eec12a8155e87a786d8f5f86c9e27b19668791ffec1bf8f1e9b28677eef1e93cc2c132e4cb3326e38713efe739f48faf1b5dc8f87854025561afe4f0dc8675cf51292fd18da032fc9e4900df6e3450dd5e33afe2a879dd82364781)
(br 151
(pk 9 30 0x1ae60ba95dd19663364c8b75af239a86ca6ef5377f8c79e20b3ed2431c98a9dca6d4a34babcf1a741e875fd74330191cba9e5d23838bb1b6d0fc66bebbceb3bfed4e83d2ec92387e9eba85678b51b41c61019d46c6d890fc0f170f3c43f2e8380bea8f0d8c77fb68052f15e72ebfc6e17f17fcd55e01a0f03a2d0c8a04a5725e7133239e30f5fc12953c6e9ce4771a5ef16b8386e78a18db5ef7c55773788b92af1ce47d0f4e0f9674f0fed712f4ffecb09e0e6224f88934c19b5f9cf7d407e8c431986d4fbc7b4bdd2e91396553ac9b2e0fa5ebf21b25160f2feb4e73bb53ae9be8a11f0fb6afe1fcff79cd39ca86170e59f802ea6a41f145487a4d4cbaaa1fe09357f314bc0b57a3e5304ebd18199eccf95e26cee8aba68fa05b0e3f9d0acb9c590c6b124befe83c5470c523f9)
(br 117
(pk 6 24 0x14d8daa9d16e744bfe5e33bf4ea0e2a47f986c8f44c53bb53c867531b258643448df9401cf65e8e1da1e83d750b)
(pk 9 40 0x5322cb9d6666143892fb879f69ac66a4fd7f0d9e2c79ec4be2991d1c52a9ed875e5798d1c4be5c06ba657db53ee0f108ccbb43c6dc9a9d8d0f2cdc61f585a90c61df6e8c0b3fc9da3c92653300f9c6df30281f43c3d8fc640324a7f13b457460f8fbce8fd71571f492e8df68f1fc59e6577be1f8cbaeda5a1850b5ca80b21553ae596232c7738cf7682bf75a0a3cada366a466af1b5093d16eedfd0cd078561e2d7be550294eb4de738081fafe0f6d04a66ad45b24b37768ae4287dfc3501eaf3b4bbe6ad00bdf1518e2c367f93b109bddda2db99ce3f430c7dceda2bbdf5f596011990c55ddb8273bbb42d20f16b19fe6724f2833e7f7c0ce2d0c2730d72d5e73ada53dafd960595c9c233731f48c93f30cf26459532fecdf1670dd69af1e37fc4653321e8e5fd4738b65efb09f2f57bed17ed719d73a93a9bc1b43126468f44b24df23ba30cf96ba0daa9ce0217e9fd42ae970087f7dbdf15ea2d5fd0ec63795593078868b00ae62a856af1fa2523747fa879a92aa5e2d718a807fbe3390c37426925e0339e1613e5ed745b2403719a704499a88ceec307))))
(br 143
(pk 4 6 0x13faebc099e556ea247)
(br 157
(pk 6 19 0x116ebcc3563cf678a3c09761640f784f8142c02551523aed33c60f7fb5d97023347a28aa9d7313cb4aa85bfc8e32779a7f8398d2f)
(br 85
(pk 7 29 0x37dd355fe0fbc4ef07e05e69ecb3b90c78e754f77b5cde1d9a4ee3de95f924030ef0344cbfa7b2e91d7e7b7890d0b453bd332bc4cbfaefb73bcf6fd1bd6ff6327e298deef7e9dcfd0f1e550da5d2f35)
(br 125
(pk 9 34 0xba0a34f42b7a6d9fdfe276bf169aaf33684f437f206be8843e218a13f9aa65f6f2c974a3d07b663b38dda7dece88c47d4cde0fbec76ba47a840ec9a2c6779997ce5d03e6f3e867be86d332cc3b43abd3f1e1b75dec43fe1b6981d16f335cdfc61bf249f07fc86f4308617a3d92fb41e6bf927f00cc915d25d1d8ce03d5e0190c83e8a38095edd735455923b44f471945bca0f01ea1095ef14d089fd1cab89dae6c921a8bede4651ef341ffa6523fc4238a839b2cb325ecc7a51bccfd074501ed5dd190d1e2eda23690f59a2946f37391f01cde91dbdd070f8c793b0bec7f8b2f484f1a6dc7ae9ca40d157d47f91b46aa2c7a876090b8c964301e389dc388a8c53e6d2ca2379871c818ed1bb258f5d24937805448f923babce94f47bf616bf0c2cb16f07a1ead19bc8f6ee571907bb80f21867ae3760969f74547d00b8d92336bbcb572180f2070b4547d3051a784ae37fba348d7e2764fe8f03a1ef0662be3a0f48c7abf27ae9e66f77fd8cb07c4b8f78d348d7e32d383dc65d3d0e3a1cf66b81e27a4a2a9d5e45e903e07e993d97e45ff91bf2447c532a7df4ba3792566ff65d0f7a4f68e23a1f581)
(pk 9 27 0xc7aadc8f9165e29e2e95defb238f421356bc8a35dfc474f22841d743cbc81ff97e4bd3e0f2dc5516926059c73ed48cceb0df63a88f796cf6086b2a87f8804314bc4bc567cd6d492fa73f557746d28cc799ac3e86a90fbbae55d9e661f5266f35ded820d67e0fe71965e0bea598aa15066abaec15bdd42dde0135238ec83c73cff5ff4fbcfab2fa8d7cee9b3f68e11fc4be7db393e0b2ecd12db912d3f86b769c6aeb19fd5ae4fedf06add5fc4a890cd24faebd83b27896d6dcfd19a5e432df2fc429f033353aea0f43d7f3ad13147ff892d4e43514492f5d6a8e2172fef81f23ae51a964a79786133f50edce0fb3f0792f2a8920f07f2659723e4802da92d2f4fbfd0eef192391f1e8057f07c6ff25d21e3dbae47cd40a6360998677f4f81c7b01152abfc33ad117fa332ff24bd6647ea2e9aa06abdeb8053e8a0702caaadea631d9dcdaaf8f))))))))))
(br 84
(br 127
(br 151
(pk 8 34 0xcecb7d86f3f7fa743f355cee8d0fae8bcb364decec3068de27697ba45d9eef41ea267b9cc23343834df718041f4bc4e43a1bf58273ff8de8b1e451b9fe0e2cdceee7941ecf3bab4c20702c668b948f792ccc2cb4386ecaa22d8b05efe22f99f2ea13ed245dfb3cb2f8a89be4b5fcc2361cf349fc2e49a0ff24b5d4f936fefd459dd8273e7a892485a8d5e5f76a756a25c6ff24a3cf2376c5c77fa2b4b4ea26b8079bce9f511da53a7edc1e24aebbfcc77f96ce657e87efdffad4f)
(br 166
(pk 8 27 0x4789f4dd7f4386726a75c62bbc773792f152e986778f358865a26f3e02d682e364bda81c6301e6a7f9ccf31a7e2ff239fcf46738d4cd1229350670eaeca47b1afa45f121097e597aa75dea23b513179bdf5cd2f2a9e6b24b24d178b4ee42cf3372631950c67c6f7fb2c63871ff124e16a11aae98c5a617578a890a1de6cb1b0a98d3e437f4f0760ec770ba6f3934af912f4bbf9d4ed10fcc9fe8e999da3c6f0b46f27fb3c974d573216ba1c9b92c8621a63b5c745e1b7ddb)
(pk 9 28 0x9a0b925c607271a8709bc31a70df1fe41723c9ebdd18f70bceb249e582f31673c8f90e9227354591668ef5c47939727510c762e46aa2cee633ad63b3c6fca16dfc1bde31e3b46af48f2572e38f789a8ccebbca7304544e8b651db8cf1139bc5cab4d278f7bfd7f4eb2d3cd706af58f34bdaff3ad7f0bd11e79cabf19f8b40a2a498ecd9cc6e8d357f1a80ac7b8f3acc6660e60ef66039bc8f8a2ce7693bfe23cc55ae8c5f5c6ab322f9d3067ae1777b3d9544cb3bf6791b39d1e1b91406c7f57f93bbc2bf679ca0d65524d74f39cfa09ccc0b27baafee8c0aa76fd249268b6a09d3d95e4c94f825309cc5068bd7f2cc5cbbc272a8f64c7d630eb6a4f1b06d14df2485c6386e8f789dc649f0b0367e5e278d34df76ccaff3d85c7fabc664eb1d97151e1ab9e478f14f8a6f09feccad4ea6a32bf91f2ae759a40ecaf6bfc2efb0dd1145ffaecb77966bfaea9ceb6535a610e893dff6dd1a1)))
(br 115
(pk 9 32 0x2d2aafa6cc3e6531c0f81e774bc2dc329a1b2df76ad34a252337c0ed1fc483e3c032486c83c84d2fbb4f9b481b2c929e109faffec1d8fc656ba76b68a1b25ed7941ef323a7c83fa9032248e9f7579b1cef1b88947cb4f2248e0311de51231de6078f1b39940e4347a65141ea66f86e07841e8e89038cef164d19188ff2eb13d12758d92403f492594d203d0689bf19cd1e8bfbc83a6affb812b484dad5cc6695fd9227cfa0c4f01903e544eb2493f86d7ef10cd07f515f8fba1e625d6fb45925c638c6db441c0d31a476d722724f28e5f48e97b18a7d2ba0dc4b2df64783c5fc1e2af9309a44bfca3a2c66499f2bca236a62d4fa5efb422486d3e1ad402135c1f12364fa4b548cc8426d754f6497f07b57418cab4ca8e858ef1191265ba4774bbd8cba032ebac73a168e1ba9dae83d86ef28d0acd23321aeafe9833a7a480329e98da675691dabc442e2483d1637f6439a48e018c7649d6caa623acd7f57927fc2d6bbaaeb0d3a2aaf3bab453070b51d7e6e49ecb2189eeb94d7ba5d893ac08d4c7dfce27baae9defefff20d27)
(br 143
(pk 7 26 0x17f18473c09d6128ffa8558c4df305102336d438de75abcd27db1f88db0b205a90687199f430e50120ddc6dc12a9068fbf93bfe65c3276794cd47171bda9d0e3e359246f23e872a9985d86ff60806e8d7f6522d793eb9f63f0dc3fea6aaf02a2cc631e1b3d3e8f470ad1)
(br 121
(pk 9 29 0x33c7924a7f6da77579ff8601a5e03d12bf3d9a42fe39d633c515f149fd12d9afd461b4a357f5739dcde4532c91d651a38df4f0ed753adb3fa257ea64f37c2a6f19d0cffef0fc3e578dcead49d530d9ec85e237dd0adea75a627ae9bdb4ee0e3ffec36b7d96e8fa86e45476495eea64c357ba46f0d81d0c1f10d3d7ebbfa43bfc8fea473b9920e6acb4486917ef20c0360b1abc1f27aef90c9fee8fa8fe162fe9c5828daebf8aec9a2d0bea7e63199a86797ae9d46d12ef13c1d3586a6318cd124bfbd77ce5cad74481c8b7d608a9552f56a0c5d9b0791f3d9d641e2e4925f4c07af10e3c8f41f960b8f37b8f3503924efe20c33be57fcd1578bcf38168f4709be5b365bc5fec324a3f9c0e41e2e5527abcee3673b5fec61ffbed8207fd1f64f45790975c33cae8cb33b9a45b1641e33bf8ba9ea756abc0b5fd0609ccd4eaf32ed348c70bc791e927da993e29d51c03d37461dafeaf23afc2547c4f872bd1ffe7520d1d7ea6978cddef111c1f2806789a8928feabf8c727a1cafff651b6d81)
(br 157
(pk 6 19 0xba29a89d934a957094aac142c3b3bae6fd71a3d2f7f91e35e045c8e447fef351193cc767fbb97464cdc66a1aa83c123e5e7f83f892f63)
(br 125
(pk 8 24 0x1745d1df750d969e8345746e381328ec1f23cda2a6ced9925969d7d82a6fb5748d94def1fa4c26341a8f5062b375f93c2eef37bc4c8f1c1f40f503e62d9fc9fd7d7781c2ef17b2fc7b81858038aa75030bcc29e40f7e48ca8764a1459dd9ec9a750b1ee8abcc6f34706d32817bbf88a9e8f2ea3c1ff47d9d5be669f150dd0b64c0e477f9d476172cdd1afd92a73ba29039699d4f6cacb27f8123a2c9e85e07664fac171abd3e6a9030b207cddefd06fbaaf7fa9da7dc6ea3e8cf89dd9e6303f9)
(pk 8 27 0x7fae8bf8cccf9a355ae0b955fa88359a9840b34b2c870374ee077fe531a3c6514657fc387b7fd8e6ecd534aa3ccddbfc5a4bcde6360c2d4c6a8273658764bd079340b8367a7ceb5f42e57e5bfc2d58f23d1e0497907ff8391f47c42fe6a89da160102d4466bf03e55d4798c64a37ea29a87fc88a2eda5f83e85f6455367816038d78f3cd2f7f877141f5d6532128f738e4b10ffab49ebb14f3d2cb249d37f12c663c9795c8b926a81f239dd78b3d3f4cde26e2b8ba9b93f81c9fad09f3e5725ec6cf41f9459e6250ab682f4e430783be8c4bcc1e9f2d42a83d4d4eff43f383541f23e9f23fcdedb319c33b671cf169cbbd193f2f3f4fa538b8127d5a8e3f594d5437d88f83d968757a0d4e8b1aacaff31b6637d437)))))))
(br 123
(br 121
(pk 8 28 0x92097fa163bb0d28ddf2e41e5219b9438ce029a6fc0fabe5fb6701fc8eefbb4d5c6c6919d92d4b6f233bf4af90db340c2b81e0f3bfa306cb3afdd2ff43b2d0b7e9570dc8486a6f631f506eb4214f03a392ee8da5028d51d96c93724925d3c550b25cc67596bf5fef3123bdd436f33ba1afcd7199ae63ef1ddd6ac0b5a8318f669713f887d5ec4353aae0f299ed1c33b2e2478b19241f7512623758c6a62ccb5d467859d5061f6b48e7b3ad126cfe8621a78b32ae33f483766ffa0ad6b66a7199ecee4707fb)
(br 177
(pk 9 24 0xc983cea556ca709fd21cc7179806d49f6b364c09ae8791f0c83d8cf692f7f6b816634240adce9fe6d154ed58d95730816d779a8b0c03418a947526bdfabc42c627c1e43eac9fc925d02a2f3de2ec83977d8fc866318e0bc56d8d5456e4f2100c83d762efec8e51a60589fe4fbea753f071fccc65598cde0dfd592e8d029ab654fb7506f4d0cd67fdaa3ee04a324c66b730a9a0f29c67d55a3f3cec7279028640f93adb0da9d832b6da7c9f4716a0f20f4240d32b7ab513c4f6a4ba4adc1b42470074dd45a3f151b82b2eb6c653a0466ad1fb2cea8ec95b80f27a25de497e88e866a6fb370cc0969a110ed8c66a90219a14b0865ebcaf2a3dbccd606d7de9207cd5440a78ae9481ef0c4c3078b32b4c69e1cc6a2ce05dc006660d6b8677a9e59d46dd71adb1bcef565300dd3930bceaf361854851df6756300cfb648c68f6cb76e6d18c7e4fef16bbcd6e493adde6f0eb6a495f8aa9987e27df5971aa0507b0d9655c546c23)
(br 185
(pk 7 22 0x35196d5ae1984ae8d5604ad979930643ebc12b26aca2f627ffd204929a41ebe19d1a1efb7f9b60f20f16b1837051ff44b7a641f88c6d4afe8c8305096b806bf64bfd5697cb93d6e06db531af8987fa6302a1683c0f06da28e7e23adf914cb44f23a1d96098143043a7c3cdb026f)
(br 115
(pk 5 17 0x6b8d442078fe7c66af6bc083586978a98d5664ffc04e92d1aace6d)
(pk 9 36 0x83e0f81029c55e91b29036ae69048af4ac777a0d1263249d613fa50283db3649d6d5cd28306d37ea19ed449792c4337abd025561a39b93680f354b86f078feecd8ca35fba344cb9ec7e3b39d46e53748de9d19c0ac94190b525c7677467e9a93d1d923f0df28f627b56e4474181f6a75903779ee1c15ea072cbdf65168fcff0901e053a9ab44ab03fd7c81bf4baab4f675925f624afd4cd29e83814982135506388abc8fc079ab263ea6ac70dc0a9f4bc34745b46f4990edc0d564cbb4fc08fb47ca91f5449a4cba20720f3251cd2d44f858d7bcfd7595ef64913dd41cdd06d77f93f9d356337ed320428fa534c20d27f6a51eb2e41ec355908dea2c6319a807b2c7e35bf4ef53acf6ff03825448fe4eac379558151cd078aac71bcd4371fa68353e9783f6e024b8718143cb38b56386e64cbc7e83e97aac5a83788365d7ea6c96acb42c7b238cc7ea663ea23f9218030780c78baa0d96f26a354fe29da4cdffa2ad269f659a9552f9d41e38945078de7eb543ceb9243f0c9f7502c7ecb41ed2bca5eff8101298dfcc6a408abfc3774683e5d7ecb42cad41e63ea754f1d6b44f83dd1e50672fe2431b)))))
(br 127
(pk 9 25 0x1086ceb42c354a96486d77983f436e0f80f8627c0bec27770549d07cbcb741ef31f93cef6c038db538c93008fcb3a0c2a61db21c0b265b7735efe6186bcdd42ac62ce3ad318eb884a856050f01786bf886c60f9865a7730cc7c66ad10252d28d7a0d7497bb85bc7569f0b41441f6c8135455340ac1e9eb758e41e36e8c0ab6abba5d1b802b79441ee8c1c5ab6d48f4f8b507f52dcbe2c3f7e804d27590d6e5b975785c3725fa8864e5bbd907a08f679938dff80d272dda0c920161be24b3276e419f9d44aff034f1b743d02425bebbfc251fabd750cba8f016dc1f593b8ff274bd5e4b5b8aa3e69937984a772c892879497b53793e77cbd344f85819f5e5e4e4bf2c979f4ad752a719dec687a1c96af0edd6ff27e046b446ba7e5e87aac964bd8d447e2e13a3d47cc4bfcd0c71c09aa0385de63546c4f6b8014f81b6279fb1e9f41e3f78a69dc86cb77addbf9)
(br 125
(pk 9 42 0xda37ae9e314028597eda07ea88c717be2d0fec996534ee01678d500c6d1d837f50fbcd96c94588627ff0daf323e0fb24b3b2c67ea7d4f8ed325ae82f5586e37675e924b2e9879c1e0f8d52195a6fea1732c6ec903a24d3e3bbcf3f12b54c9289348ed77dd42d3c0d5424fe0171bc7ea858b5960da2757b00e0f90b6a890c377be9a19cd5168fa1ab0b0367ceeaf779a4925d67f8c787f8d54f579b4abba8b1ecfa019ff47aa16a68eb7007c84e7fdf83538e35402f14fb3d7516a2f24747aded854a327f5fc9e2d3ba0f1f4b7647210081d77f4ba3e89322f97b4623ca8f58f719aa32f95fc9fdde1ab4455762c7935724f3343559659b8d7f64afc923b536167547fd82baea762d43c1e79ff055359302c63d2a6bfa0f2ec96e32ca3837dd478ed779ec929af33e15f127c3427f8bb821f490a1f5a696ae40d0bde6496480f4791fd48eaf3be0f4faea0d7fb61bb01eefe935fef7cae574549cfd3abec9fcd2bebbc9cea9e59038570f84f94fb49126fd4738e89c6853e751381ee9d4774f13aedb6d81)
(br 114
(pk 6 23 0x552f7fa683e78d1039dd7e497be0118e8b64b54bc83ceec370ce9d128320f6b2e51215686e9e657fa0f65b243b01f0bca28e35f36c83dec97a743b18f4cc36b868336dba3acbd3e6f)
(br 121
(pk 9 30 0x3eefe9ffabd2327f5c43beaef349e6921bae8e3ffb66e4ff873ab18fff131c25e5e866d3dab7280219f5197fcc28347f88d9ff0b15be64f16a1595b941c174ba3dd4367b28dd2af5d27fe88623ffc49fe439aabd97af463a3ff75018856daca12a167b7beaf4791c54fb23d69d7fd0e775d4493cde4bd0acc6af00a683e050e39ec551e470dbfc9e19a0bfecff85aea2628663ffaeb92fab57a0f01e158eb0532654868596fbd1287f90cd4cd7ad44afe1da1cc28790f692253c69b67da3906378056ee8a76d0590faf25e6d0c7eca33a99e289ebae8de29764bfc868aea43fee0f3a86ff344ae90e3c9722a791dd5d190c06038662a12994aead753af467dc786b9d6d3299cc2011b3aa3fcc08921bdaef30dd127b6cfe2d0ac3fec8a0b1e32e2e6908693946728ca60e7db51e7f7d449bf91406046ca31d1186e339a8d994d4c2434f5b06d149212a1e2b56757daad061c50c1fd2e546dbf866027880c36775b631e6dabe83eaf779d677f88118da16493b92f430de3c7f8ab9bfec2a9af14300c89519dca76012ae37352786c9b0b053fcffaf4081c664f43d1e6aabc30d)
(pk 9 27 0x7886f47f53a9e31fe640d79ddb4c769e2eaf3778ed44a79d616207aa8d4497a1b3cee0086397a1cd1c72f0f99e6bb3c0fcd12e7d4486e3813ab19aa40ff87107c02ff0ed34931266a9dc1c40e51dfc51c71cf9ae05318c74d97bc49f859039e776a3a8660255c5721bfcef2fab0a31ec367a7dabc407ac77986e42bf0d51f025fc1ecb55908d8abfc86ca19a6abd169f24a1eb1c3771806cb7928b73de4fc1efb8142f34a78d7246a43096adbf7daac8643079d68331a3fa87692d235f50b2b5d63398ca35eea85eff21ac77db2b25568e2fe04633bc66bf31baa7b3c36867fbb9021f01e21d8e1b3fa1b195707baafdfe448de5107927ff8c776a4706981095084306348680c6316f195463ca5f4ebf30cfb32bc42c68e34ff9135667804a8860f271dffd406c4b55fd197b619d9e2a15e320fff25f28c7d475c78d4a3029c74720f23ecc49fb6d13d12693ade600d251efb23badd)))))))))
(br 91
(br 210
(br 166
(br 109
(pk 9 29 0xee1b5de4661ab11f178ec8a4b4b91f533befb4d7fd3923ad2477d23d17f7859c5e7a25c619f24d3646a647569ac8a8fd72fc9f3dbf93eb60d3dd1485b46f4f9f2d772192659d1e325f49de2ea220d1e8d67e8994d4e4fe31bdfe458bc3eacd2e7b93e1b7f11e0b56370767bfda6a3dc64f86f4c2dc33f29c8ef74ba2a8bcae8f4bfb5f2f465f884875643afe1ad73dd3c06c49267b2396884fc3f9f0775d926875fc85aea2f17506a7bec6f09a468f23b2cf75b0f269e53e47695874d2e8aeaa2270693c276d27f29d4fc646d43c653e36939bd461b485c6f2cb4f455319b8651cdc65980669373be498de359de07ff752a8ad4f673757f8dff60dec61a2cc9bc78f2eebf9c247c3eac1501068de1ea4c667dd1cbcba8a49babdc9b84c8a0994663e9593cda97bc4b76ea6b96d39ee8684ba0aa653876837f95f29e1fde2cf46533fc9)
(br 87
(br 181
(pk 7 21 0x23c4914b8761727ae9ced76d2c9ff0f694ff9f357e9ed147fdb091b4fc2727f510f3219e727cfc126f3ab9d7eb78c9346258939c761ad0f063854e59e567e8c9f9ce6118965767e061dc76c943aac629f4dc5befc471748d4cf64fee2d97ef70189534ad3e23fea2bab81bbd749313)
(pk 9 29 0x3f497fd7791df6ab6fa47eee71c4f24d6f87c7913e7da54094602ef7da291da88e3712cf76f84863db512fa47ff18cfdfb356d39cf2ee23fd9bc015b791318d3e93648da9f06824020efdc6db67e3ca7a29dc4f477f84df67d84ad8f5061b5bf561db25a35d193c83f470ee04816aab27ffcda23e4a5e0d39c244d094f13c7e6cff7dc2e9fbbbbed87f14099717659dd26d4389f7f11cf52341bfd7eab1f9ed2e644dcafbf50e557fa5e1c67cc4d67b9be3f1bfe435db7f8c9389f014bba3791b4fd567ba8b2c6ec1f27a05e79c6dc903e1a190906ed1de49c2679ffea138c8a993fe4d9792f870a8e33e1fb684e37aa8b6bb59c32c3155926967368e2b70640854fc9a12b6ff3ce4a88f3cf7141aac1a0768ef24f3793fd180838cd3ccbd860d5c4bfff9b4b4ab2edb132da04127b1f84f152e3bf44abfb1b434fb319bcfbff4bddced))
(br 65
(pk 8 27 0x243f5df39c213b6ae91c8bf5e243cfa5c9f05d84a5e9f238f78dd1afd744e45e6f127c06b8db27c7f0275368efc0d13aa3c124f5c556279386883276ed299928e263212e3c8e21b67da3cf447d29cfd48a1a45bf11c1c879928f7b241eafd0899ceeab230988b3c99d46409179fff001e75cc7d5fc71632eefe2a872c8faad7395c8dfff5c67c276d3f489323193b0e5e05c71bf43107f7af81c1c40d019f59c2ddc426fb63770cf4637df68e15cb0667cebce6d3f2e29f0cfe8fc6e4fa5e46c9f701242e3d02ee4491c6b0d6b80d276d10a59a9461d813eebf27c934f13c8e06c7a7cd65e27d3efa6b899d72f319c0e0f91c9e97cb8778f35ef13c18cfa5e35917fa884604c87ebb926f)
(br 76
(pk 9 29 0x2fa35a9d9343aac056919bee8c9670a2f42c31a69afc976fb1737c030dd446f48d56ba3b48fbf624b8e6f90f359b923e1b94633aac45a97f6c3b0cdbc7ddf93dd6f2d55111369d2be88b7c432b36dd92c9af7368f5f6e139cce2be6f024d743c091bff793f75111369e6d90fba0def7c9a9c11b4acec76749ad17d68777b393fbcfdc6b32664ce663f257cf7ab5d0d70f1930efdc6b5d43ede5b339a3ea3084b4562f2ebf5b544e710d684a87aacdf129e2afca2f25b0cda3dcc915d0ed6f5b3f3c91f1e84f9a6d4f82de76124d56afae9b97e92ce156a0c9bba35f8ff2c0cebbdd121b84a6d1f90f42fb171df35833f943d464b171d4e2f0e51ad746ab5bd6d961deccb64b4bc6b086df7ed6946136be56f9746918f57e22830bb2e987911b8ef74fae8de1286e3fd725a2f3536aac6e7cc3b1da91a890bd8172183e3208c7686b3df20e6ab7e92cdaa20bff82fe2cb2afecfb7fdb08899f74e3ca7797036766d45eb8efbb739373bea67bbca9c3cafa88fc87f88b54c2918f5d1a0d75b3c9)
(br 208
(pk 8 24 0x3b9d728d5b71c09a274c4a9a293402c697bc92f0df10eb7dc37c4a889416dfd0eda51bca789e27dff8185a4f57c55719ac1ad178bbdcc3d19371e67c025922f13109697f0d6190ffe9a2793e847d2c954b3bee575c6615fc1bae28d34d77e1ae0c32e5e9e128b4efa3c7e42ff4d309371660dd1f392e8a8f918f731809b534379c284ad870f473f865ef5c2d13df4c9c5e5b831d8ade71e6e38fdc2553690afe634198407e8cf33e2be024d008d4da3b2cebfe4cc99e75cc61b8c20131fb8f7ad421be89b53c1341afe426d7fbc8d7c6450772f23f370599a12b9f5ce7832a984c68bce8d3f7f2ff9309d35c69f2d171c5c041747e94017193e79e39a6be193f1785aad425fcd69e48c84772020096b8c6f93c6e16c3a2f09c65d63d063b276ab)
(br 43
(pk 9 27 0x4d1e99325d677d10e6b4bff89ec9fb497238137d1318c05a55d3c8fc4df31efb3c9670680437f73cdd01566972ebdd3e074f1707be73b63113cfeba8f4bbed6cf6cb42b05d1f69514d18fb17f71da56a7ede4dd2382f063fb8fd0213039670dd3e8f5d1e97646f23b225fe071fe487a7b8bbec7ebac9a243b25b4013b89c0100d098de40a6d2cae9275637c450d2af13686e7ec9e12811b7ab2c42676abfb40b5fdc8f131dc132e27f9004933472f13c9ff2635d2cd56458f0a807aa8a5d461b435eef34fa8bc9467e3b814d52ef75dc9379ee9784d179e6159b53e2d4d2ed138fc6431c96518fc7aea7b993a8ffc81af374224e2e5ccaabad764cb213719b45a9a9f2ad0db2463d3cbd8ec634d00908033e49ba89d2b7035385c5bfdd6c255a324ff910e188eb6fb4b85d0bee812ab4b4f024963d2ebda46ced56811e45d44f679fd0bd23879775cab1dc796c4e0d21197e847fcbe9096fad3b9be5399ed97ee6be1aac9b74fd3f2e9bff67e89df8977bb7cc7de4a27f92e1)
(pk 7 20 0xb323c122e3f1263b2560982f2b6fc5191eacebee1efd98ebf03ba84d237468a4987635a1e1b9472e559aa8876ad79b2c7a82fb611e99f6abf7451ae6b0baad2f31f905cfcb72e86558d79d863f7753ed081de63d7928c935136a7d3c218c71f8f72eea91fb8f431a8d2f1fbffc9e67efa7b8844d235f97f6c01f2abc9)))))))
(br 151
(br 171
(pk 8 27 0x3fdee64df3bba33a3b60d3a33f1760ef9d9359d3e8799154d0c9c4ba9318395dcaf1de0dbe57db0c70c1d9e9743497e8d1cb67b11c5dde3d5d1311d6f8cf72be5e465fd074c43df68e9e24866872389fc8f079432b67ea6919aff1e489f4739e1e43eebda8719bbcaf7b7524a9e59f61fdc512ef18e226a7783f6c91995d8f21e23affa96bb8c6635b6ea5fc2ec33203ecbeee319754fad325fa0d2e31e3101ee37dbfc664f38faabc71114bc5)
(br 178
(pk 8 26 0x1ee1db6706b79ec2e37ac715feffe5b4330b4a3d77ae93caf182e771a7bfe9c05e45978ba9f695ec86fd170ec7b0bb4625ef7ed25e21ef64f9f1fc49b0935160c0bf2067f7a73df502601db27a28ab4a17753dbffecd9d319cdbe7792d0f35b609695b33da284eb42ea8d4fca2305d4c1f389744af3655124c07913fae302d6f7b90bec373b9255a7e7d9de977b1ec5dd5c644f942b29fa44bbdbdd8f6f3f7619a9ddf6f1d1d1ad3dc8994a31e9240b378860192c763c88fc2da5211bb7d8dfdeb37117bbda1da5c92af676170fe4318a78f6977b6fe5bd84c87fa974a8acef8c9d1c482305d71e1e7090accc3b25bf7cade354901e9190fba7463df9ea04d69d44c449135b60ce12137ffd833898a77d38f)
(br 167
(pk 7 27 0x22730499094eb94010f93fb4a5726ed4731765433c0c5a3bcc22a0335d19371763cccbfa4fc80f1149fe7f43ddfd96f2a6652a5fd1c3b2b53d6ff72fe3326e0fa1d950887dfc34caa6474507dfa8783484fcba4993df697534530baa1c62b210c80f6535f722a6e8f00f091f90f0d2ff341f3c999bc1989e561ec98fc1f06805ce712df19edaf)
(br 179
(pk 8 24 0x47982fffb93fed8fd920ed1c030de83a647c54b9969eea18405863e80bc2564ae81687a9d064ff23ca1e68dd4563dfef691d5a8a2e506715fd1d4e837b401791f950c80c92c17460de7f4cf23f7b10f3f171848e1741a9e494505641fe7f56967388c947770c26f64806e8c6685924713560c500fea04cb83551ed8f6474bbc85dd7ff28598ed746c93dcaeddba8d6645986b77cafab40437a1004a8830126e0b64c37bca9a5c8642b60d4560824cc1bd2f6099158785399b4be56d05621fca1ebb00c9fc078352f388011764967ffb8832b607a5dd5e4c21d93f8c11cde5ddfd9319a3c337b4b397637ed50df5a19f19b3fe09849b06167719ac9e1db26f6a6e27a0d93d298643dbff31)
(pk 8 24 0x11fec9eba4df253dbcfb334501f4f3dd234bc44cd6885670650bab2d7515e5d1d795e330486306bfa5e8aba439711d4f9216a6b04671e23808422ac9b281647c12c8b4c2c94bc02bf91fe7fc214719cbb1aaf205a9a3c0b5764259e1ec1c32580506bf9f83447fb0b90c1aff878665e279981b4cca47c910ebe57e5886282597354787e33e449e4c4359049bc2ed2eaf8791cc283087de6afef15d21e7ec10ff25d1835dc3fe317f0bb25e52eba79ef218ef5f0f418e2e30089a3b2466311ebda1fc02e311e0c96ef7d92487d3bfd2f5364d0e77c79ef7f7956db)))))
(br 163
(br 121
(pk 9 29 0x4781dd235a9a9c6724a1c8fef1e8cc6487f5228c7ec8783455efe33754f14f0f1ebbf3b105671352b979bab0de58c4ddfc35c4bdd9d8c4c65bd7fde47913c8392464e9fb0c76f3be1d7f7b45be9ccc443f80bd3c41c4bedd181d1ebf98c5c45a731947563b91df6458f3ffc9969c8a474f32803ff0d0021a6f1dcd5276554fbc44f7601ba3417b2bcbaafe35beec641cc7a49278d2bbeb4d437bdd3d7f48d95d18f46b0ce56fdb040335279c2f69a343efca7b3248cdbcbf7b55a0c9b7da2556a71e7d8f539bacdc0341794eb7a7b4aa6ad18c51bee8ceff24f455306ab51e2e29d687a4dd3f2791700ca653fd909b51198fddb33c9ac491f2324876bfde51ef678a3ffbca7363780f5182e64b794f153c538b8cd363207e8c9b26c07c500cee1b7371f7fe3d7b3806497b4651e3788b0424f4fb88f19ff519ff2b3dcb4321f05a7f951be28688b1f8645ca77a78846f3549deb89e16f7a460d12728ef6ffdbfd7e326a1fc4474df81c6b5fd949233ad3cbfeac4783b64d99da2ad81d965bfa90d3c89bf228b95f6cc0719d56e8dd28ef696fa63847fc9)
(br 141
(pk 8 21 0x27ab5fe9a874d85cc80a45e264b56be27a3a3ce300c55311f4cf7960c9679b4337c4573ffbc4f1330381fea3563007291464966a9af16580b0efd6518acb3976bfcf80337e464a119ca42859f593004b382d7300555344d320af16be00b5d937e19e59760c8cefc0b2ed96713c50c471c49e436f96f10a39be0504b5a5fcd446cb64a0c2a66959f6f623b55315405e2931fa02f14ac713d9afa1f5f7)
(pk 9 37 0x8cd83e16764a7990dc02194211338df432fffc918c774633039253ecba679b9ca954f608c5febf91eb50ed755b24efbdaa71bec68313d2c1cdb332dbc31b5493edec2ed1cf64b1716fc94f98c07806538858c079dd2b7fbec8edf5582ef72e238b5a51d9de631cc95620f265e46e8c4ba17480f43c42026958c9e77746ad21e865d92ffb7e05b375a4febf95f6cc8ec9aac31fec3c9756aec6fa4a0e99066348c977b5391dd195cdcc3bcd8cc71350ab5c675a7e87c3327fb465ab3db0d964b746bfa3856d8f647833bc667ea491df664b8e3242b6ab07d8db7dcad11e5d4d9291afd3624d5b0f1261b99d067b005a99687d4bf7f86844b7f6116f90925d19a88fbd8cba85d831e44c5017ff3abdc786747a9ad91f7b8c9998c02d0cc63fb663bbf41f5b19353dde2eabfa253d16b463ca21b28ef5a8e1998e9ca76cfe198f31f3f9)))
(br 157
(br 156
(pk 7 21 0x329709353691c7eba9b3cf8bf44f778df156573a7bc42b2ec6cb3d89e84d4d9a174c4a3f038f6f1653380573839a5d0f658169e129bf7057dcb3906da058fa495d47bcaa813c637c6b32ed88fe4b74c635d9729e462b4f736bbde65be8f77e4913)
(pk 9 26 0x5b4904deec100b616316924ba0a04eebd90cb79ec9e6619f8c7bd489304b8c5a073c9998e994fff0f2be0c6ce994fdfdd12abf7472de0e8567bb1b8d3447136a49f2e2bd1e0c8321df8ff97238b86403238f4864f6a4dbfd96d2b66473dccbd85aa5f5ec7f11eea111c058276f878680f82e7258c4ca54866f9aa798336791313f8c87a388e2b3433fe27bf6fd746a8345d21b8c26ff65c3edd685d355ee8e3f7cb8c92a62e0d3f1366a955e2e72784dfe1fa3ae9ab2834df24a690c535245172492cf2f6794da38c46679ef3bcc91f21f6cd5347b1e0cd26b64f13dee3f32ad04b14b79677c78250c7ee33499ee5823158fa8f188b449b6425404fdd263557414b6f7ff2dbfc9e8f07f8db4ad3d807bfde27b1ee6e281d9431f9456555a39fe7b478498202cd6a2bd1ed9826acafd45ba1e8671f88f4f057e3191d3c0e2d5d37c926ab61a23991968906a17a79edde497890fa691fb9fe092ef9278351e311727))
(br 172
(br 141
(pk 9 37 0x878179fc83e1251bc4aaa2ea7084cda494dafd95ec87daa39fecd78f7184de40b15924f194b86d274d8c96a861e715194dba9b57ecaa64f4b83492daa70f030cc7fee157e771954256730aa6e4996601028017b70ff9e54454a336437ebdc65957e9764a993db5516de0582609dec24dac97bb9c64336127b6aa10bb5eda55f4fbdaaef43b247b61186fc77a636f034b8b542d54f0ce523d2cd502ef62d5af0af8733df4a35afacb17285eb7976abd443b02c1193d4fda63037decc2d2a39b83ff63381d5e4ed7c8b759db2b5cd4ab92c17c90989e7bf2793f1ec9ebaff7ddb5f1efc990d5631947f6fa63a995d04bec1a027ddece7ff09cb97515e54cc7374e2dff6137ea8b292d96bf3094605b243b2ecba998f6623c4a9702555c5c2a9323cd504a490460e6e7fbb0dc47f2ccbb30938f51a98797bd2c564816638308fc7b4a119b5fbda492585536ba0fade5192c6ad389745949b1364936d441fd9912c653557e665c7b4bb240b18affdc65c7ade17ef3dc4e32c620e5c760c92c0e6a6fdbded4b83445d2e30ec12bf02cd29390ddecb4f89)
(br 171
(pk 8 33 0x238a91ddcba45234bbecdf03db1643e3ea399766cd52b3dfc4f13f2d9aa7b8afe87fc68f07147354da9c541f71aab0425806d2b2c0ec1510ef13d28ea663152be0c9b3bce3a567dade66e347898542ef2bb8cd76ecae47107d2b08fefe223aa9aaeb8d1e933dc5445e601a168f070a5a388e3f8321f4ec2b2332b1a3edb8de2640fd1c2fee3178b8d751e239aaf629d0bdffc018ab250f27a9df8c91f926af3527889566e2855c93127a92a332ceaf7396462f321e0302dfe0f9a8688e7b35258fd36e747834649b13ea0bbed920ed0f4f0d5a63d99857fc7b49318463cd7648d519925fe7fb5c66c1fb35c8f4c5db2dd15f538f8a3d908ccc62382d4d0ff727)
(br 156
(pk 7 16 0x7b0940aeae06870086aaec128313723ea6e065431367dfce13c26e2008e2322730a0c9249b9f2859709fa594dc4e8790c0b0092657d065dfb8c6e7385367b5c412fba1e8741954920509d3912475fa6c47f73f)
(br 123
(pk 8 32 0x14d1c4721eea4996454ee4dd0e592d7e31dbc6622496b7a3a179f96f0e65bd2485e04dbc92630685d7e0b93b573b2bf5fe15498c982ee27188eeb26582867b783496f2af09d8d1c12919257e43c0b2c804d4aae67f198252324afc5624a62d57bb0cb423f475bfeefa42da6e9dbfbc32bbabc0a87bfd08241a918cc421324c1a43ca9be054732ec57a1ffa711d857f2e34b0f26e8977925ed19a9c2e9198c27dbc252eaf5fdcc0b5512e74390c49b513d39951d7e84437343c7e63e060ee8e2a8787abd235f839bbcd4923357c775796ec193b8fa9b7547d2321e868492b983e7dbbd0f270dc7e8bca709d1c5c47cb05fc90f45e17386fc47d2bd9823383)
(pk 9 30 0x67e57485130f29c9bafc860519a46ef7d9254c4c441309edf21f95ce8466bf126e892d4a735f2793fb611fc8848e7ebf7ddbed124927a5f044d9f8892384a49536ba113278cee78a10f27dbd742eea22c13bfcd395f2dc4b666af6a5c247fb29a9f36f2390f279a926d96ff69902459f2b1a0cf2653f21f3607f8cf35e4b3509bd8261a00f00f1711f4a04dc5de74993a7c82eea471da3242775d7b29cdc3c966af6813878afffb81afe8726ef2311ab85ed00a0f523da3f1e3febc1f750af92105d7e84934acee331f8ca6dde878d57948d15ecc6450fe9e24a702627f75c0330474ebbd9cf7feef42c652442452398d0bf2a322d311df605bab2d2b7390b525f914f08b508e49ffca0cca80b318cf5ceee712728681a19caf2227b1aa8fba7932ff8ff24ff3ca3db27)))))
(br 181
(br 134
(pk 8 21 0x239ee275f8ccc4d496027cdd3c758f357b83e8a2734e67389ed80b79bb184f3100cf81fba5b6d3dd968f5b87836a7924f647fdc318a45170adfa46ba278484cbf28a7db05c62495b8f27660b8c2335fe6d1bcc87e749b596b60930ae8dec15131996d7ec095bd12a2c1719aaea781264263a56d1193925fa3784d451e096098467ffbc21eb327645336a46bbf81f356b96f112723c4c33b613df9ed3d29dd0cf048f490d5378e9478a4f304c81e0a3b7d3f76bb04da13015465dbd2fb29c8d0e29f492cb377915d3544a88da53bf4f23ded6cce6be8d68e1fc59b)
(br 62
(pk 9 27 0x44068e6327f4467b2a89e4f913790ae3c9f8a454fcd93e05958b794a7378cc4403a25b6490da94ad5e059735c670f0b36caa37814037107e5559c713b8079cca6707e6fe32d9b52b1971bf46f9a6a29d3d14860119888064e6b92595f632a26bb69ae6f47816bf89b989af2ffe21ed7ff47ac76489e8f8ed7e8fc543b351bf2e9f2d0549d759cca33fd5f9496b9a8a7cda33354ba3f04358f2192c18fddb20be284e9247e943b7e8872e1bd3d94ff32124bb6e491c0a9f6952b046cb11d2c8a2519c92a26357bbc2e227b7da3c471d97e6f3ed2e122618f288e73e4a5993ae25ebe18fd92efb278a8fc1f173252417d29f7de1ae1e05d8c24f65bc6fbdff845077e5385b068780cfd7f9be7d84a192e16d3a7dd21d9c202849ed7e879984dd4f92fb7f90c4e873d9f6ffef11695d21d87f0f9188e60c3dde7bcbf7)
(pk 9 28 0x29a29eff67d98ee7608a6e7f7ca77ff8888a4e6a983ee3792dce6318e87a78d57fa49175f18e4613dd2ea28dee75124889f85cbaf732027bebbd3d444f379ee6b45b786f259a88bf6e8fc2e134e533dccecc320d74e0719dc7d4446aa9a6c8bfe0185c8619baa6d75ae878d5c93673f2e1fc4d93c1a3c6a0bfb9460491258fc47917bf50deff3219d2a6c47da5cb00c0900c8649970d48df8128a995d778fc2e339dda56589f282a4f15ec5fbdae8939263452284b66265390f6b9b5943b71a474d7ebeb2c0321f929f02c6235e9d2e4f7dd80bdc0d857f5787f29d8c45076cb6ba09afa960b9258c73bce38d60f81c02857ee8f3669b3db047a4e36dfc621695ffe8674abd7f43f2c1bf298cc82f3e076835993753b24cbfe009aa6d193957d7faff6c27d7c0a653171f396f5d04f240e22ea9f8a2cc16b8476a743c5b12816ce6bea1f5e43babdc029a771705c87ea4a8dafdc93f47)))
(br 141
(pk 8 27 0x792b53d6f1ff9318c51e77c1bb854d5acb1496479e9153e8f9b02f0f5bfdcca64b798dde89753be1d8fd0f05e2df83d8f2253c0bc5bd3c39864ef8f49228cd9ccefabded24984c68f5c70edd41605c174f8792c9257d7e613196a907b31d3e4454eea0d0dd446447ccc17494d90faf21f7e1d8f5ec09a6fc84f55039392575944f6d3cf88264449090c4f14f5124afdde6d473e739d1e6fb2bbc92bf4d4dba9b5a90f4d86974939f0aa7cdacaef0ecfc8a8fff23d75fe64453df9af519ee0d73b8d4c86ff9713613535f628fc65eeef0467ba4b6661c9)
(br 121
(pk 8 29 0x29c7dd3dbc05e57db3110ba0cfb3a45d1f1f8cec148cbb5a507d7f6519848d6f602705ceef1eb4af171baa4622e8cc84435fbd6a6c3be9fc9aa7b93da97185efc31c4814764d9365a553be1db28f5824f43cbb5a524b8c2e83a61aa6a7a8f2f62e495360bf63c3d84a1c376bf3b4e795bed362d658a278d57ddb014555e15c10d16f757474ea62ffeda51ead8d75a31dfc627decc2e832fdec0d8f063f6ea4f8a3851ef7876d1de49817a920bc24d49888ba8f57f1ec5ca31ac8b1e57993536dd1b291e51adf91dee37e8f59515e5d6b6fc3cc7b6632bfb8e8a4922fdadafe5bfe7f915ff12f7c9)
(pk 9 32 0x3dd6c03ef34670825d57d5fcf797791acf63f068f667650460e697448f6ef35b6651ad879545d87d78045d9ccd4ed51ee0caf1ed0ffb330cfda612bc33896301a771aab98fdecc2fd31b8dfef2c12be35ab6fc7a27ca9dc0a015d512279c449fe3751aa6a097b4b8fb1839924afa78125b1ff7df721fc6e8cb8e2eba13971f8f433ef79569de3575235d38f2d4a6a6c33b8e82f7da5e1e60e5025a9e6b4f3ce79fc1a137f9131e018a16da587d38fd82e924b39bdded5f984c657c623585d15068f1ed3117ca6c7e015316ab6632b6f7c900ba923df60553b3d8fdd492661fa4c8ffd23c3405e940d5119d1cd35fe3884c44660f9ac52ddf83891325fcb94c26aa7f8c8b82a65de63569a9b7ee1276f450a80605754538b8d3c8a4489ade4b690f2d92d8d1e496a4da9723c6aade9b00e69d4fc0169f13ee1fcc25bf661c56af539dde47b123560cd989865e4d4da3f4db2bdc6bdef63da2486e31aaba323f117977df86d795f8cc6209417b9d1f6f27a0dee22e92495f4bd31bf923b)))))))))
(br 151
(br 171
(pk 8 22 0xca4f3dab596e8d07bec3886bfc38fbb8853abf9d1e080665b61c4de0d4706ffbbbadc97b62b9fd133f70c1aa8e5183d827b7ea5c93068df74b78a355bc7807f18a68eb71ac0b23e875b1eafe9d77863f62eb26ad35b52f745e6fdf9c6664565c91dd4d82c341a1c677db29175c92f7648b94ec867cfc477463553a0b73b046762b0f75f211f433f67081a3aec5bf472335ffd16ee976d7c7d7b894b6f71f4d49f6387a83f0c59dd19aa884b9209fd7307b4a177d907db908cd06c9bf16e0c6683c93019478ca3fe643f0cfc6fd1be4b131927f5)
(br 178
(br 164
(pk 7 17 0x6f7facf7668cceb2edb9f73e61abd7cba3094498cc712dee83e26346e8ddd342519f9619080f7984c13431bceed445a74f2dc34f36c746a32efb150ec6fa1bc887d4891727817ee09825f2320de3)
(pk 9 28 0x20f5103bbbe48feae30772e3addf2300c77fb60a2afe3cc5215d757d84a976d500c1a91addf8f33ea2c3008c5150790dc6eaf373909dd82b69e2784aeab65dcbc3793f84af37508f5db7bbd953ac9cd1aa44a9cd9cef334f0cc768309e6575d5ed0ec553a25f203cee12d3d3e91afd2f651aa3b484079dceb248cdb069e6e8f7b5d1afeef655b3f0995b4c01ae3fd9e827f79eb52077da3ffc2ce253ae5dc3b00685fe7de0fb94c335bd0fee01b8cb67e2ddbd07eccf7b71e96e26ff0ad43335bc48d48cc0b24cefba8fd0ebeafee8d3ec9afedfe4338325c65ec53338a7dbaadcafb3b7fa2c7b04388c8056d45712daec25307dce8ddcb612f186a90def34974789907adc9e8a3fbe8ed7683f1d8c851ef4f4ff929d2db329ddf3aa2bd88fd4bad0604bb8627a27df87f4cf22627d691e83f2627fd867a313cf6ad24ba309b277d2e3dff4a7f84e774ce7dca3edaaf687f156a50647ff91f4c839d53f90686ccd7e4de7dd80c3d7b02524533d9dc1a671be291394129e63c93746ea07249dc844cd49d22560fb912d4a29ee5c3fad23fec24dd2caea6fa2a9e0f4f1fbc6a73c5665d466ea65d80f03925f649909dd941b2f17))
(pk 9 32 0xea793587f5695c9a3249900a284fa78faa70cd7f4186b3e9866993ff5d9c0b41ac73e7f5fcc9eceb38fc1accae6e6ed6d761675d9063b6695ca2dd2af921c8e0580cd1f90f7674e984871d95cafeb38faf675c46ed2f07d1412bb0cd0c0957ff3c600b8efa2ceaa6f005c61a0940b219fc1ddd9c669f3500dc6eab60786f6564d064707c863388e7e0d79825e3755ba77ce03fe49e3345e01a5c1a03ff4ad2393d7d4d0ce495cfb8a7f202d2dafb280f3dc8fa612ecf23b43b41e01992b919a5c92a7786354f72d0760104bdcc2e3421934d1a3832b90ed9d21df3f89fc64ea1d063315430eb33d4753f198adf44ffff20de701e611bce20a8ec667bf48f5c75e26e8707c025da5e2a35586c9835063f19ae2e37fa4c153f6541e97bf5743b770b390b3f3b8129dcfc07ab492fb87357571b0c9e43fb391e0481fffce3ff9d3f9ffe62386976dbf46abde88ee5d9cc9e724e7e8c03150cff8ed7519ce7e37990dfaf724f04754237fdd6d74d466c99850e97790090d7f13)))
(br 166
(br 124
(pk 8 30 0xc8cfbaf753db790057fe7219e4fc5aab2dcd93ecfea5b8327d747e710e2f74216fe96def44f72a4ff192642c73a14524c7e27795dcf2e7153ba254e3f218057534de11daaef464dd569d3850e572011f506779b27f38d76350f89b4de39589f6a3e9269b59c6a6713f366f2dd100f28d350e276a285ae7fa37fdcbbe487ef085dce8e7c1dd49a86264fadcbc598259f27537ff)
(br 163
(pk 7 23 0x19f0390a5df64f8de119a6556b89e576fd1bb2ce553f464019f327c643d46bdb42dfa379d567558d63ea19c60796cdf6519c6ec86ab5c4b3976250ca4c32da23d6c6ecb5178d677c932101e33a284a557e8870b77193f2e77d8b7fcb635a7c348bdf68f21454db7)
(br 59
(pk 8 23 0x7e7e89e6f750d21804753f15279dc1b9e2d3a8ffc837b6c1886d4fd74b8c5653cb50067cbb066f90f6e42ea1280f1bc3f2dc7e251d8c69e3bc2c1dcb84812645dcf2e6f711f4b3a3d86858ed08868b4843b4128048a1e7c66d82ecf3511d089ff212ea37c84122ef0c25117524c1a758bbb66d4fc780a4fb0e3c0e6d2e6e859ebf3ac47f4bf04cb97eabb7132b45a775fd9ee8c255d4b8773db642b704cde0b9fb4a028ec9ee7368ccd02e59a2f24c9ebea7d57e48feacfff)
(br 46
(br 228
(pk 7 15 0x4b3e6d619080b066100b84da16b18c70641dc4849f613e8c623dfd064de6cab0fb3e0521479ed631c29bc159749e9f47f7802ab308aaef9e2ad0f6e3d3193d3e3198ba3b674655a6e54472fecf8f19155b8142a06dfe7c05f2046f6f465fc96bf61b4acb00d6e7eff26f93)
(br 215
(pk 8 20 0x251e17668c24c8bb4d23a3ed864c4095b5db791e9ba7a16b6bae321974357d7fbbcdfbf16efc8f4c197b84f52de2a470afb9bc178a478962e47132281a8ef351739b5863285a682e12f708dfad9f85d4f312e21ff7a29ad7d15b72745db847e61868ab3c6190a9d2b30a0edbf47d06dc5d4ea0a32317fd596c099ad7cdf3bb5c849b865b6d1f5fa2eca8966f005543a99e72167cf91eb6263b)
(pk 9 27 0x35808b993f370e383e4267accd7a2b4178ef5623add0ccf2ac7a4eed855c3d35df556c23adba2a991d0e82f5b47e762ce0cf37f23dfe426d1273e7d10adadcd7093227a7e162a2dc357f11d2c9e32b774ab7fa6e0e1b8e2e507930b93f26d39083b77c27eb90aacaba73599305dc31e1eabe43b26c2351b488abfc653702fe7a3ef0d57f07d9dadcab74771d8d4fab6ab26e85bfcab6d1b57d0d2b4853e434f3265bbdebce87e0d3262159a7ba3239ec87a70f53701b7f35c90e0def01a9fa59b2749d4257d71cdacf1acefa698dfe6104c1b7f137ef1660a1ae9cbfcf97f9b274ab5c5c640acf1ae53a3f5336ae835ebcf91e268a7561a38a82e7761ae8fcda1353ef0aa28697f6d6e0f567360c9eb5f4a5b8f537c989ae71ae48fe574446454da3793f6d36f71b7673dfcb61a456326d8438a1aad4e9e1c454c980909938361aaceed709a9dd47605e3109bbf59870a1efedd967b3728f6948f751d9a5325d453d5f5df23)))
(br 72
(pk 7 30 0x44e531dbbf02b0caa02c3b5f5174fd9884c4184e25f769d71cbaccf6218bcb37b73ed1f6763dadcc6b64343aea8a3dd621cd70acbfd2887bfe8c63a65bdf505e1afbc2d34a0cb1cbbbcf74e83259ef4d1e2cd5f32db98474fbad9f43eff8c65bd3ba44c05312de1c8f10cb9aeac5fdbba82457e3c7b1445090c88db755f54c4ff46a232a71fbaab4867bf70ce94b7de3b)
(br 215
(pk 9 32 0x50ed71ac7d2b91c462615fd1193e7d94b3b0d711bb2a8a85b739fa9daeb701351acee5b2a15c32dc463bd593ada27ed805094c6b6eaa5bcb97e634fcf0fcd47d5d8146d06ab5a53daecee31c5737d8051e6a858b3aa88a56fda22e9776e6855c7e7a187a22bf10adaaedc3dca1d884c744bf971b98a177e8983180a5688d443b73909f9bc6790c02e8e3d15afafdf6cae706a7d2e472793e3e9aafd2e4f03fa8cfb611ab0079179a7daec315fb4d088983b8afd22a98b83dd7ea21b51de7e636947a1737cd57427945121db5d972ddf66f136dcb74b4f0928ff855f3c2e1a8299e38f38e7cafb93848e0d5fddcdac69d0bb4fef25e68aba6db86949e239eb719cbb26e3598534f723eae6e876b3e1bc86a29f67ada109d894f55a99dcb3b5d0b0240f35efceb109be4f970bba807b2d39fe8600a7c62832aba735cc31c3049676b8c756359b434ca9fb73cfa32256feffd0023b2dfdaac85866517753ff739c439533c067ca30b2ce5be338db43b473e79af0c6a67a1152ec6f51b9b99ef77d8e20155a3d542237f5005d4a26b214d093ecbfbde7d1e379ef7e6d61ff99)
(pk 7 17 0x3a3152ddb170d2deee785a0ac3034ae4cc9c3937538c62ac38327d7402b61d93f7ea7369f993ff18eace8c5a49804863f4224ded5ba6c845af713ca8850c9f013df0c6d7b86807db2fffe7d18d9409cf1f81aaa652a318386a268479cabb2b4c63f06cd88f09378c6f77460a7eafde40a3f2eee9ee42daff77)))))))
(br 181
(br 141
(pk 8 23 0x24a7d949f4f5b83bf75fc3568825831b6299e1fa2add2b3569c128288ef7af0da6abdd71451aca2935567c51b4fa5bb53ab43eaaa893f73727f27c0f4190def36651fa0d7f02aece55d3602654ff39eee77726f8d348ab70153ce751b2bf443af67baa7c2432756d146122ac61d72a8d968f0947ee7b7c8909039943ead075b7d92175356bbb5c66974d8059fee37df6af6595993744c1abd53f2f)
(br 135
(pk 8 23 0x7ea396f4c7d53b09ba3a4c7bd15d772dc05c6c9450079e993146fa5916dcb774bb9495fba88fb36172d912db240f2e7badb3c07a56123dd1ca3fac95fa563bdd1d86fdb47ae8dd8fa7b038157e97455bbf43e7b4c6ad6953e49039fb1e13b116f946c56128ce0f8760951803d9f1e1fceb4ba9d9592f75ba0c4baf1f41f2dfa3ea4b34db92444b7cafb1f5ee499360312fa807fb3b2c0f94f929b9c6c3772dcce4f8ce57e7add1c37744719240ef6719ddebf7d9a52b6fa7c0304ec4b9601b6649128f74376f7ad04b5)
(pk 8 25 0x12653e5076c19d16cc794047edac1306741da8db9127cab8cb08b7c12a538cf61d307c64fcb49d30f048637736006129aa9f972ddc4c1833246efa9fa5d9f04fa770fd74655cee0f9fbae4672b06693eae46d6bad8dd9d65bb4b9dd35d78c28db38871f152195ca563e9dd3fce656799ccf55134042b9e17752dcd525e29f69e752d9fa3da5746052ab9d71a208f1c19d4c8bf89534654ef04225bcd08e794d6e886aa7fb3914331efb10c44cfca3f74661b708db03c498fd74ae47119cfa0af1bb848c14d2df1ade376d28c8493dd4c1a2bac94d9c6dad44d1c7296c24fd128c93f93656ea554f8a863eeeda7e9dcda7d1a99c6d498fd4984acb61abc38e6a33a690f042a958cc7eb9bafcc67b2be89be6a9a096d82438e0f9d50c2b9d72d30e7fb93f2f)))
(br 157
(pk 8 30 0x19e33fdc53e7db07c933dcc907a5718b433cb5691cb6a60973f9cf7c104cc68f056d0490c55e44dcc797f4acbfbbc894f640caa2d5b946cb2dc863d199a4b848d60165d25de5b358f25efcada6308c40fd69545a971875c9326c39b453090b94b45e9736806cb7b4cc869e195b9183304a57dc4f09098066d0583b7cb3cd56ee75f9beca4736c51aaddd1d936471da2d24b8dafafa171535f8a7e36cbc090d1b7fc47adb698d36830fcca16134bc6d239664b31a2f55abc3f84a7b953b6bea3823880486771502ae65571bc824d5)
(br 163
(pk 7 30 0x13fa68713556f95b93b12332493cc93f9433ce2aa4c3202959bc225a5d9b5230abe456d8378d532079c7d1b2c0df3fe5be7ec525637a193e0121d30c6665c1937ba9675cd4e9d00ba337d564ff18b5340af33608f919d9517ae28aa69b1bb1aa55caa6d7ebb821f27e75dce49b2b8df6a6490df3677558b4dbfe368de33bcc717f8a925949e975b83e430d)
(br 178
(br 201
(pk 7 23 0x9d0b44c3f9a09407b9daabc970d0b9fc119c79c5b6cf720493a033e23dabc8777313ffcb68a9d56d3e71f8e26fa9dbcdc35cf83407bbc0113188c813237fabcde09523830768fc12fdb49f7fe483347e4d061d952b46b27a5d3a324f9bdfe9a368349ea23d5fdb799b0097927bfcdf4ecd536b67b90ec2577)
(br 141
(pk 8 28 0x47cd55f55ab78354d1e4b9b3468723cd64923cf4448f274f54e972ed0931993de189d4156e3b1ae511726fc22b718f2992b46433a7456953c00c788fafdde54ee6d648cb29f91e13703156d57b43fa0cc67b5c753a5c05e322e246129b009debcc93f7cc1f537543ab486048a8fd3e874ddb95e9e4f9965f7268055e0298c4c9d2aef039d4fc642066b5b9d6bf5318a9d8abbc9e3b593741da568a37688c64fa28f2a6c8717546cac945753190ca81c7e774d3540924c553536cf9f0663c879aa61764abc898aa7fff205ccba9df6d53aded0fe91b2b4aba9b44b66b7afd6ec92753cd2c54b8ee35a69a3a722d78bb5841756b182bd4863f7b824760b)
(br 134
(pk 5 14 0xd1997e84c7fd465b4ee4d435d5b150080e434f8fcc68afd535d519d1999fb23)
(pk 9 32 0x27dd4f71ee746f82b9cf79f4d1aaff0f69d6cc0eea33fbdf93c3ea7d934d1aa43b78f632834dadd7e4f35ccbae80515c80ac6b8e794e31c12affc634f976947a120f62e32fbd5cb9bed28f44c4f968569d74253bba31eb9eda99faa70fa65735fa0c837476c7a2ac061308d3bad29d45c1ada4b98d847dcdadc2e7e0ba5f2433cfd749e6a770690e6d5e0900c52dfc82506ae63b56d364316bda3115746ff755bbec75999d2119246d7b1835e9b9d1dbc63d295f0bc6def1b40affab1b39bf4c13918d63d8f13cef18f93550601351ce2519c5ac1f748db33ac0ac67476e57839cf3424d9e9a6add0b7f789224918cf44f5bd842a9ab1e00db4b626a60a9ab1401afd154cfc8a329a13746e06d9b9cda6ba533d1e431f5ce6d13c67f71ff50fc55d523738c92e2a91fb9b5ecb894c3115f382f351017b28cc5a1912a46055b7b9ef34f244321f01cb8afa49984aaced0675f948d34e27e7f5cda501067c9aa199d63d6c0226746f74d0982c2a975319d741280aac5a4f352585a7e25cd55d9d15771c7e92248fc67be86aae66b02b04aa3f50e6e78496c26f75375279852ef3923b))))
(pk 9 32 0x2d8b7094542dc64f3ba6ccf23db7b9265d9601b3b25f246b745b970d1fa5bfe3dd8dc6ab8c1498d5098293afb24ae91d169b9c3241775ee5d335698c4465ce4ac640f12ca359ab81b9d2b77889254cc93300ee88ea67d18e4631df8f72a81d1dbe44adff6adb67dff92bea2ecedf6bfc61f5260d6d33c0d02e5da91ac13771aa875698dce0219f90db6d7413cf16834867e90c89770465ce057fa2b5f2d84983e4031e538fa35954ee85825f70685b5e0503ae926e77fb04a83551e493e95700ad9cfc60166ae78355c6c94542fc9a804ab84aee3c9f4143540f82899ce176c7e59e132a569e5c6cf355262e6f6ceb1ec960926da048fa388b4abba967008c6dacf24cf635817dc76169b4354fa5b12b8d750b60982120115765609b46205f39361a2b933153f))))))))
(br 141
(br 117
(br 151
(pk 6 14 0x79eb8ea282535ce0e9d68f433adf8c84c83c97cd02d4e8aeed6a73b2a6bcdd42774436575ff0fa26e93098e2af4adc69a433549f47)
(pk 9 28 0x4d809f307c7d3adde5ce7d93ae07d366a4fba1dc27fc048cbf75dfe0233ce7d7f35526c2788849ac64a87e6b9acd7e7ca653cc1615224f649aa35daa6c17cabf530a9195811d779b284a47d341fbabf1aa324764b2d462eafe6b3ac02cd605e5191d1ebf0cc6b849ad2b2223a7f16b293ec623df517854d564839e69f6f817538d6bf8ae3ea593c2a5d050273c3eaa8665667f199e5a2a87d3647fe8c6ba32195507d366aeb86a26050109f32541c3f4fbf4022bfff518c054d8a83584ff87e8f53152d0a99897ceca1551854c8547655156eeb9ff9247d7f9d4ec7d150380496a71f9662b9713302d17b24112a6a84aca2d4e866c69b39ddd5ebf91e0c87353cfa91e446a4ec9b773ac23d2bf64822962e25b5f5f10f3eaa6be6bce4d88d3b27c22d7bc8e2291fd4eb02d17bbd36121f02536ef4f35f22cf93c8e07af02536772a3a27e985c648e07c1732440f82c37714f36a03a793f964fcd39c176a3320f4f4505ded36ea4d91f4b2983848078663a43452381d17966cb1aa75331e6b9fa9d2ee7d54d71c40bff2f))
(br 113
(pk 9 32 0x1ae408aa5eff798256be852b5bd2ca357bfcada71eee38c47b5d0fb4a1aa3b1b47f73f885d7d629fe8775fb749a83ea11540b266a8e150ab5cea66892cc89163c866a5da9d74bee6dde08e057ffe8a9035ac9ae7f3c7d77985537ece15f64fc797ae877cf69625d8e2cfe3aa06af5d58f19fc7b0fc54ebbc92e9351705d369ec912cd40a35955e3bfc9ebac97b6fc1f455ae758cf3e8b4d0ed1e892126d3d92ef0a9d52ee9af0208eb89b15935d9f205b5efbec2bffa745592420e1370944deea9c89540f2fcba479e0f0eb2e924eb1250c7fd51e3dcd9d7fc0f807a5abca32315d22cd5ff6ef64c8c7fa0f811501d751fd425f9cd96688c9b95bbc217fc50f8421f2203a39ae8f28c7671a2c45fe9b23a1ddf5ee92eb51e3a1fb22df8984790c8eff6483c088d1083d36f38b75feb79ab5f1df3db663af5c3b4ea0f59badee94df51d7c7354398dceb79d5d68e1f8cc848ba521bfefe20f07e28eb14aa56e917f8a8e433ec237fc08d68bbc83d3c7bbf64e5)
(pk 9 33 0x2191c0d00f86a56a21204426f657c250915d0c0d59f503e7f86cdb4a0269bea497b4b26c130d890372c6321ad1ed5485d205a0c0d83d02435fc0e51b2ceb77899ab8e80f2482744ea3543e896f8cf0d4e814c642a213fb1f6d73d91198d528d6f25b5f37ceb532485d5a8119309a2ee04d0a050781df6ff4bcee0d450b8740722da111dc4d028f1e33c6603d4d4574134319ddf93943d83e890f7ae04f9b9dc4ec0b01e57c2542b3191d12e74adde2b89c7a7d4e4b65648ec13bf29d3cba21ea493bbf41d9588f442a769d6046ae3a477ebbd3be63b8aa2c8e0e53a05166a916474fe500fc08663a79e7f52e9aa40e51f41d67bf48b695a57c866323bec4412bf2ccbb0eceea765a603ff97445baa66237c31ba5f6b4c613efad2c5076e7f2e3e38f7ed2b67419d3e52760fa95b7e27ff8454d71c5c43efd71d674813313efed75379a0f24fc45d741ec9a74ee050e8ed3ad7e33946e74093d44c649068260e22fb6aaf)))
(br 151
(br 117
(pk 8 21 0x13e9a2d61875e64d6a0ce9db0cf7e4fa79352f1ab9457cda7268e197805e7175dec1283cd2890083b14aa9d6516883cbb9aa651ba9d6dcf934d50ca3dfca635f5f35e5e3f1d3bedbcc9b078d523a760c2d00baff9fe2627d76ba0113baf1cdc64f539a586ff23951943b4af5d0b13b799a49e79849a9946669d62934ccafff0991f049a83ded16a0c6627db450991d1e1d34c59e6a64fb5d931fa0d1e2e34db0a7358bbdafc33a9a5603c9e6915de714e95360bfd3ae34781f274cb093e022aa723ee9d7d44f20d4e758b9ff1ebf10e2df4a6131fa389aa77b53aeed5cdc24619f5fa28376d4cd24d7b1677d2e8c9375f816f3ca4ff51c0d748fa7cd2bf534bede836592f7b448f6c0d9204c53323b5e7)
(pk 9 29 0x9e9d30a0f3ad3e8e69afbe909f6c2061d4fea0b991771495c2f05e0c07657b39cffea010ea2d1cfce8d9283fbc514f7d80cea74db4d8f289f7946c019d600fed0b608ab4ae8c2ebf753ac547dd2dafcaac3746859dd961dbbcdf7da6b04b37f85d9203d1698bafbb67b7f85d1e8a47f30a27e8b4f5fcc21d5bd14f6018f68e45c928c79460f2dd321431d53c8eba8a1b0ce99ed1e1a20c9d1b22688d9e98375a6923db42c9e8ac1656a01c8a2e85ae9ffe8c9ffa0f127ecf609ce88fc861d8cd3407658a27e979dd1b2c9b5e747747fa7a8c9a84d719746cb24ebe3552f30474a34cc16af34fad84895a680473b5f6a2dd2365da653d70a84bf4eb079ec0380523eaf3739dd3475a7756ca34ae3c29b5fb0481e39fed0c435b0d9da5fbaada9e534907a3c5ce9369ed825b0fbf51cebfe8a578cc43fb0db2b8a6ac9ba8da931aa19bd8bb2a0066909a7a4336139c0b5f957fc5a35c10ce2c75af448cc675d228ba3c95bbeb600d15aba461ef228ec6aea0fa0c8951e50fd9a76bee47ae368872a38498a8323ba6fe746652b9e77be01458aa3c5b079917ed46a0ea673f5c913))
(br 156
(pk 9 34 0x4f0e9553a2a3275abd164203fd40f8d68f20aeb8dd2f3a632697be19e788be6bc1d07c88650915241f93feb9540781e88bbe53c8f3ccccd11f533d8652484452c241d076990b68eac115a60f9850e8315c7d02a2d82bf24cee4311f204aa9b4875cf2eb23c3b3f945b5f22e56f7cda223b4d207a2478c566e493aca307d0ee95f93ccb2d0b35469512299d4f0c19eacb3ac04d3f29f3be513c3f19652184954ee836bb0cda7b3ad4fbc22b053a49a7c5a4fea7605f909113ba2d34dad479eb92753ad92551541e6ac3470a71e77c93368ed5102cc7ae338bb3295bbcd76a048c92cee6a84448f69114254e68851c8a6b8647a49877e10e1e489807eb48823798ced5cd2ca2b488ce860e7f0250c8b9d3e338ddc4847a95a4f4913dd55a830496a9e5b3862d721bf0999f860c484126f8ce9e65a20e654b13cc886eb3ae491ca2176df568988a56434e88fcef2bf19b5c12d437c43120941b2d0acd7bceb755fa3c2774a2f24b2183e09bcb56be0edd5f9030b34734bbd3a779fb5c8b2c0903c78aff51a7269db)
(br 166
(br 101
(pk 8 30 0x1d01cd69f2a80ff231a7c2522453e92f75802fd4f84af7c76dd3adf9d7cd16a26d25e373e6904a88ce6301795f5681c45de01a9c9f759beb8e8bd976c5b1b36a2f42226de497465aef7ceb45afd15926dca26f93ccfb29b4642ec947298a7ce0967874eb6522d743babf544366d45fb22c959145759b2dafe17754da2f05cca297fcecb6177587690937095361b6bbaae39b56ee8d1bca6c9bbf40e8aca32ea8593ebb534729ada6d96b375c75f56fbf26c9b91c129f73ba90a98375a2df7f309372bea6ad6ba0d93b63bd39ac5b9f0b3b6844b73a9dd48775df922633d3e2b5ce57d4fe4f23ad2cd0942544448e8b36a78cf4d43874efa0cc6c36ba2c5a53bf04a89bf6d179b5142e4f0d)
(pk 9 31 0x31f90c6f36fa8b3ba3cdb2ddd650b84cda449fff0962eb6424319c24ea6ce42636519e2831db4ff3609888d6098f29c6b23d688e8f4bcd9d45fe3bd6fd8dcbab729b4b1dae94e9e4f22f1ea70d82eee4fecac30cba51e0e01c24f3d52f0dade1d27f0f82e8609a11e45cce0bb680904c89b45d6f04cc909e3a6e31751db74d7dd5fe226d0ed111fd5755a9b3690d311fe44ff368e5d1b5af3e437e5dfb7b0faf305d1e67acc0e4233a690bc323c4aa2ff2b4b3a6798a51918853664f2a3133fdc68b7472f1ff141191f4e9dd4c22b038f31a9cb342d6f65aef91e7e4cf13ea04e3d34b307cee420744f485a53eb9beb790a17865da2539b1862eba4b751b35c8849d4f3368e0986efdf7fa5b27fa94e6c651247c900e4342cc7e53a049923b25f63b4da33a5e9e1d63d3e26498442571d17a6a2cdaff012afc55bd4e53119b08a3886030c76e8916b63b5d5c601bfcda75afd47ed949e1a328757536650907c9be91726c1c9ba223c4c9b09322b7ca79d64dd37d83443b6c9ef))
(pk 9 35 0x134897416dbcf659a48e0565048c0c02093ac0aa76e3323b86669269b113e89bf4b74409c14e8af139f26b1f42269776e5e198a0da7a2cb8ee702afebf60b3cc2835d57f935d3e324f02a2de5cf9233c8bf5923a04ceb11473739aa5e0908aeb3d3ec91ad95ae3399e33dbc22c604dad127d1ed88f1e28a74861723b5f4bc44ef1e2584d6a1459ae33f34c0939cfd9492fb61a287e8ebf7460991ccb268710dfc091d48d2f07d423619f93cd783b17bd96c35fe6aebf4d81642e8c6b37d06e9b6cb32da5126675ab4eb14b73e1ae3c92750eb0dec00fa990d56f24dbc91ed931794d1e2e2066b884c8873cee531ac747b03cfc8fa27db51af78f7179106b1d5b4f98d869d64a3845d7fc19c1a2996bb92bf56915ec67f58f0c8bba3114f7af0e214731906216b7f11d86cf746bf9a4bb7fa1e2f132d85b42d51dde0565ba37fd783a1123c75466cb8e8e1365579a8682642cf33c7483051aa220d43afecb4eba37f8d88bd4454d92c333c846c8e7fa98cc78343bfa068cd179a42efd19dfe8f649941b4d165e4f6d))))))))),
(br 166
(br 153
(br 143
(br 127
(pk 8 28 0x4f9d3eb17c35a1028ceca1aedc5b91f1c85d903779db659ab745fadde339a40a836c905d2f34d7baffa5214b7a6eddecbfa9a3e5bb8e5bd797ef757cb82fbf57abf88a4a9785215992e42bd6d9157baf506436eac51a5d3678ee3f71f90b6e51bf9d29cd9a4b6d7e315f5e3ba571d7aaf3d3dc3ab69acb0e3dd9485b2a736a28b17c67798b9a5117574c2efd8f3dc2e533d27)
(br 169
(pk 8 30 0x3d64b53779dda4aa79b2a9dc8b4c28734814e32a83852defc426b2d96e3ca4b72e1ac28d69723e439857d4ba46bf4d9493906358da531442bfacc177c77f211c5eb29c5b64d2af439b506228a7a21ca54cc28f5b8d6ba8e06d29f6ba47a6ed4732ecd4374d9381d4dc69722a3b5f4951685a8888b947248a13a6ca4b31b6fd5ec923a39a899364db8a668c8eaff59ef8c14cdf790ac2b67e3d6d947b55b97fbf57b24711ad0657a39be17454b8a5fb9e0f66d92327376ef3117fada8b28e85e5f9482e6b4b92f25f7)
(br 190
(pk 8 28 0x9b97ca502b285ff7c2f95c30a6e5a26eaa17c0517148221e2ec8a9dd7f166ac6be9bb2bb3da452f9f89bd9470bf3a0beb2f17981c3719d14d444ddab88fe893b6c17f64d9b79e6cbdf438f4548b3547d616c8ecb242f0a3d914d91757939672cae6f58aef7d7f3b9b27e47016ac42cd2fa749b8b1731ecd9109cbfd9972ee7a897f6ca40530888057f275dc37c161d9e4d97c4d2730adb3ca4159be3f7)
(pk 9 34 0x366e69dbf42db7894d6e3c8f533396ee802df0d7e64eb3c550e4179bd67e5314eddf97c20a2ead661a91692fde6b65245fa522f47966eb24a435e4daf5d22e24a295be6d5ef7dd242f64de49732e665de80909aabd1ca6221777a1692a46759be6cca57a895bdab85a8e11693d9e823bbb25eb37e6cb99f8299b2f95487f41fdcde26a9acf2a9675bc52f5b6592759732f90a3efa23e50c9308c4d5eb65bf539b088a5facf7acbe17ee91e296e88206d9bf17cd2d2e4c88e756f14a2d4e52966850a6bedc9d2e69af7c547d538b4537f0f414bf777ad9ea242371381fe6c5fcee6d9b31c8600910dd8dc2ffdd8da7672ca982a772cfefd29acf26d0ae87df31aec9ee31c9c2ce8452e786e05153badc36a966d7f142f90b150293a6cabaf5735b948bf2fc5884afd127452a65c6fc778b217186ab3d15bdb971eb55bdf5c482f72aa1c5abfa759e292fbbc1f71b25448ef1239a2d4497425f9ebd68f23b8d936ca67e7b165934ea5c978517c0225cbe84291bb8caff5adafe4e7e8fd0b6e57))))
(br 127
(br 115
(pk 7 19 0x9190bbc61ab478777ad2ba4b78fd0e1b8bebafbb45ba545e37e74a4a610d60ec2cd2767cb7dd38d3e5f2ff4a1113aafec8ecab5f8769da34ce3f58741ccee4b35fca8be42414191641a7477b2899b26c4bb7afc45d28957af4f4d95b8d956d945a68745f4fcb97e6cd596f3d2fe9d928d6af4386f2f19)
(pk 9 30 0x25f90882e23e5dc658b2aba791843b71b7db2415d27014d6bd0acf817f25f15597c726d9688446cb99dfa52f1eb779a8d0df10734be9b03a8d342f3cc6d733ba5ebd1197289e66d2f150bf9436232502e5a4ba34c297a6e5f71b3e52f42d3ababb9dbfbeedb30dde3a235fa17bdadebd32c5e358e98be68d2ca3590aded9fb545ee65ef468befd04bf2bd17928770e7b83a2cec88cd9ef0e2f92f3ebd20e6a5e1f0ee4598482a2557614971b4d46837eb5ea1c432fa7055b2ee296de53ba5587d964bdf97fa52ac5d5377f593bb26123e35cd86785e652f8657746d5de82aee47c6be905f8b2166c85c68d16d39b2b30ca9b2e1d6c97b74a355111ddb81c77aeed9fc6728c5c97c3b3b0ea4a47d4e1df9155d8f17a2e4ddb91b2e51a5ef73213654147e8f2dd9bb4b38ae01384a52165d250a90bba5e358432f1a214e97c2a6487f590e3a0151b0a775c411b77b50875251e917992de74330f347bc6bd616c3bdf17c65363bce8052f411042375363f17d254786dfaf252cf81bcea88c4b25296ed05659c6b45e8f53815efbd642770a8952fabaf))
(br 123
(br 163
(pk 7 24 0x17f4d6d417be3538882bb15cbf9496635010e96d41494a997cc52db2df8f8aee349571d9ccee45235a08f5934d45e5fce24e97c5b3e0a47a2bb68bf4e15e0c1c56ee978f8a43fa6a08c54e8bc389e8bf5e16a0c5753a5d5f1a24a575cc5aad38e0d347a4ef8fa35dc8d0ab68d8a5b88bf6d5ea6cd5c65fcbe36912ec022d0dc365cddc55068d87)
(br 167
(pk 7 21 0xbfdbab3695ca32f56c9733947195c996cbb222ad797a5a5fc3e6a5796efe2d010af0e64cc980e7837157e8fa5919438f42a52cf5f4621712843dfef6b4cf08b53892e0ec231793a37b6096b41de78daeec1f72fb393ad4389e9e6a34393a1f00122479d15af9b0372a363296596cf3543dec69360a64c556a35294d97f4d9c43ddaa439f55e2a05473719371d)
(br 119
(pk 5 20 0xc9094a54eb8db43fb29c6839720cfa0178f86deb9b5b8c888ae8d4d)
(br 171
(pk 8 19 0x14937af9366397f224da7f7890bd722b92b326aaf1cf216ee0e8fcee3e904aa92bc5236595047a52e771f57307ef42514e6c257be03c6707de23d350acb957494572f4ce5104c9a6c752e33adc4594363265bd788ae533f0d7df29b649459bd1e86cd4522b97a45be7aeb43a85a468e0bf89a4457e0bd305e14df10fe25211ca5eb2d328a66c1705cc9be42efc6c2a321b5f91d6f128369d9727)
(pk 9 29 0x8305d552538c07656d46a712ce7937473209939d0152b271aaae011f412874a96844529fc2d4194adaa8e64dc574eafde399e523e907c4e320954df0749efe076146b7bd22173cab6c853bea75bbda68d7e8bcd4e12ce71e4c02ce6411f50e351d02fac1c7ca6c7a64d65c65d80485af4e9be557ac9b8fa411387c3e8a48215fc601b68e77a6fbf5731396fa6ac5c72cb8ca87f28d731f5960107e349a5d89a5b5fe3e0286bfebaf294c2c98fa41096fd2511094f6d7dfa690ba98a435c5e1b14a3b3dbb3ea34df25fa6acabbf913960296950b61c835186af5f063a7ac3f0b012955b15f3deb33cb6272cabcf60cd18f595010adfce90afac44c231c3b5ea6cab956023d7beaf354116d5e566841ab4732b915c6b5b00957095efa9984d1a68f5179f49b87ca2a883cf2df1addd237c6c9a41f5afe16a0c14cffd2a68cb39565719ee32b7316f88da9eb0f9eb0177)))))
(br 119
(br 163
(pk 8 30 0xd27a1679a832b91b4afae65cce2d7c028315eff149b710f674e9b65cd546a0d6272b88ad85c57238b51af78574dca8483bf9077a8597ab3c393a1b50c5a6268a575c9375f36ac1c50aeb39369a14ead9551cc5bc645ab1b55ec98b4c714abf17e85b463904e3abb70df835fcaa2ba98a535938d1361cee4d22b96764cc7caa8d5377a5d711f55ee35bcf97f15f6d8b057af3518e5543a7c6c9d4d438aea70dbbd068bf2874faeddbc4df13a565bb4959d9672c92657d94b33b91688cd20e74da971b5bb459d3558afa0ed97363e5585c6c6db7d9)
(br 167
(pk 7 21 0x97b9aff6c55d051463b8cb67d2db8c044bbcdfd3a6936b8ef57d03d71806e6cfb6c991057cfaf2e62936ae7a761ccf5b5bbf4c8b41f8a45ae3b9b3c666c558d21c572feda757d57aad520a66c148d2a4450ee9169b56397e4bb60514a6c7d42c6c5e86d755452cec6bc0cafa993ae9b66fafa0086c173734e85c0a018722355b5d4564888a65c55ca8dd9)
(pk 9 31 0xa5f21c477c6254a145b360cab8f31f1521a4b5eb294b2eb58e5edd222710ed7a42e7362dd9c8708b59d325bb5444ec1d36764d5fabe0b8d628d9716797ad66c6a277bec9494251f45a8d24a6ac94d81d14a5b9967292de4d6a075ecb92e3aefedc41cba6e50857739e114ba0d4674bf8b20fc7c97011739d4241c3907eb1a9dc964a53670734956f65a156e970ec6ed82e29457388aef7d64df1a56f759442f6d32d9890f4ed0bbf209933aaf2feaccf31cc9a7429b221b667d3b0af3a49457852d98eca6f96da89c88848f274ea6d0577d0579d13e762951563b8d0b1c47d14a52af93a0a275342282691f5c6f7c63dcc4e85bf8af9685a222942c71167bf8fa5fee65fe9cb9876317768cdded71a10b286bc436e2110e495c295fed97f050c774cecb96c40cafeb324436d9dd10bfdf415c9d0876798b92e0ab1c85b49eb9b156ad9eb78a854eaf4434412915b2fca4c87d15d9d89dac71c4b76b994ec7d42e96c9a8b47a92a1453a9452eccb97e2e22f6aba772e3538ae97b6cb3646b6d2f0b1b6d)))
(br 115
(br 163
(pk 7 20 0xaf7f21f653a830bfaa5256579d314a2d3e7bfb271a4a55658a6742ba0fc92e52db906375624a2945e97bf654ea19f346557be8b71a1cee2b906852b3ad71d253688236ef3d0dc910dadcd5e4a3af1b252f7cd9cafb8c7ae942c639d647494d53ef3925fade5fcbbc7caaf11a8d99)
(br 167
(pk 8 25 0x8befd5645ef8fa552b948c49b6b6454412908d30292a49766e64764a2f478ec47ca0773b6e2df4d6e370b7dfefc676514904eb0dc5da39e9b24eadcaf8a5b336d58fa9a5b98aff2e209de372b8bfafdef8ae68ee66d2ff921bb2c3854447a9d239921d7f1e88e1d84ad49a5dafc251ad937b47a4536555b984749d78f9677be70ade35b269af23d438fa6de30c2358759343b8cabc7c296d19c7a6a3626afc253d14b653a5fd5c83bef0f54a5f9eec3b8765155931b83b2e67ad9ba48ef1655483b6e3652d1e18ce3e55c6c6732aa565bb30aca3d34a90dca5bd11cc8ae1ad3a0ee6cb8bfb9b64252cc6b65778ae972b9f1fcf)
(pk 9 28 0x51156823d65a3c64c9615c65441bf9a8579a6542cab55c1f18dbc2b0e5342e4c4d9daf2e66555c3ab22cde83d439afbe848565cf06d7335217d72babd1f484b2ee2987d95fbe42c6c5723abd757a2be47d60d9ebf685742d3abfa2209eb24ee46497bd5baa86b4d2e2b9ebb786c9590b4e4a1edd5b91d7be22991a67e96f7c88e6c524b83ac96fba78a9e520fc94fc7c79d34d52a88ab9765b66e95c73be9b7e4ba0d96eb045764dd6f5fc943ad7b2e2ae9790ef7324a3b22d287f212ce2f1965c970178ed7f6e45e1d9360cb785659889d5b97e837374a895fc98bf1a3234dd2416aeb79e8f1c014118cea2c7d7be55515ba2f4d78f9d68e3ac41e79b48455165ba9447c992547c8a8c788f2218a3b668bd953452c994b0e17a64e0ca4a520eac8b57c853ae9bf5b91d472441d349462c9a1ceb47adfd642889360d25353460124a4787154d1adcd507eb20e5c74a2f15b8a5bf3b97f124bf490b2502aeefb5bf497d678f0e115ba4b961a88c5e88c9c65f8e7a8f1bd9)))
(pk 8 31 0x33e2b2659c825da6afd0a2baec390b3a171ecfccfaf1acd9a6ab1adfc3fb7151beda00fea5cb98d86e351153655c3f93a4a1113c78465d0a74291715e22a9ab4f9934e9934e914694a2ce3ea7573658777ec822d55e0b8fe2bbbc7d55f908507e2c98527abf9b69c42171121f64da4fd5a385fe7d4fcaacab8f651a8ba9d2e2a6d57c2d92b79797e830da5d1aaa3285e1d569d45a6a35e3e47887d9f2d57f4bbf56ec92a9b5dc0ee5a07e7c887b94c7c0ed1eb47d5d1bb4ad6ff2439ad6ea76486e2a5ccfcaf85a9faf023b2ab4ae5e856590add6f56aea6d921bb527d5422a902b0a44afb6a5ef438a6c25355d054da8dab21979951))))))
(br 125
(br 114
(pk 9 33 0x45d26161a7d16cf4681f5d2f81b4d3a30c34ae1ae6c35db32e14ba155b3690b5e7d453a8b46b4b5a428dc8bd74bd874d97f1647c18dfc6a742456e7accbf33e2f78eb7b4a2fa751a472cc57f708bd695a17bc72cd6f149914edf8f9ee116d568cb653e8d154246e674530911190266c8e298b08c51eb5efbae8251a8b1bb1b9b79371ef1f14b65ec5ccf71efd04afcc6ac2f86ef72f4bd3ad742fa3eb5a23edbb67337cf79b1914913cedb6465910978fd790ea67742824c242c596614cd793d7ee6d42b5c70a4d6af23e3a6bb3c84ee552696413b25cdb544f2bb5bd16cf5cd5612a2c932ced73694e07874ee430dc88bfd942b29d6d5ee812eca097e5dbd092f6de56d108b2a8ba7c43876699754d776ccf3243859b99d61db68b368c46544bb4733c572edaeb990a5a1df717bb31a6cc50ae53afee8e2e335ed6c329e98a52d364240945db3dc6e5f2bc5f1961874bb45291d81d0ab7d734d0d0cf7a8d78f8a437190ef24a6a2f28b719755ada5edf90e3af1f1e51b7409af5f7d67978f992f724f11a635eb5f8eb32613d7e3ebd8a6bbd61babc8bd92cd0af2bd0497caff781)
(br 118
(br 117
(pk 7 24 0xb84b5f7eae9dc0e6e5e623357f08cfaacc21d9b223cdb60efa89b6d0316f1f01c81bd8d1df6c2f6decbc7d1aebcf1b2123b586f1f30b8d16f303afecf4f81245a404debc7c45d4c9eb6c9077b14bd29)
(pk 9 34 0x830eb3d16175c733e2f1acb35eaae29ec10a2edb4cc21da1c3cc75be85e8720986561a5170ecc23dc58eaeb5f5cfda5daf51a2ff533e7cf3b651288eada3a985d0e75bbc869b166294e050b2983b8cd23a4129cd18984bb1a4c2ab5fd9f1622d6cc23acf0d2a5e3e79de8be9f46c466781dc50bf02f1c8fbbd0b5fc8a1ad3fa1d689ddb4868b67a16f16cb4a9b29908ed6cb355a7dfa9abb5a5106947f46e28c0990b288fa848df1be4703a8a1db31d23b7589f64d27b19e88d1ded37d36759a534b30d1d75e06a2c5c91990357a91aad161dc50df67db2a017cf95ad6f6b8cc2f14fa2dd65d696cde3a1556ef23e5da65f0f79e9f446428a2fb5d4482871395e3b1528d6fa87bea1205fa8231ac651417bd15d7d4d89d0bd2365bf4ea06c28b44eadab036bc55de7594ed9b27b779d68a695e8ec0eedf88bdcf219f2e8ceef71bf44eb65f6d221653e2aeda2ebdf5220fa2833b6bae51454a92cdde6171a68eaf413ecc19dc6943a367ef854391f5c705d6648d748f90571c178b4d5cdec23fa359fb5e8abd038feca56bfbd6bd2cecf830b48b594aeac34158305c770ccf0dfeadb5a753d9929))
(br 110
(pk 9 45 0x47a905c633a69a53aca2bb684591d94b1512c054ebe86e32831b7f41f4695586777ac08f571afa2aad6d46d5a16367075bcaba2af2a5e3e57d6ca21b484abb629579c68238cfbd67733d38ea2add927cb48567f52ac6e4fdf48a0ef455f51b764639a32be59abcd96956a0de3ea21dadaec292710b4f90b162aa7718a4bada4457039e77a1bab4df3485d16983b55b085e91d91470e9a2babd7d3d8ca2d861d5bc52f1f46bf4abe42a0adeafa6e523b1d0bceb78e1dda7614c2cb43a0d231d997d6110ec2e8f93f5e43c6864dd96b88c9ff1f5b32af689949fa76f30ca42d858f66d0bf50b23b1df707724f710b94d9bd008c516bb5a376b9a16435b2cc175d9f7ad5e4f99247d4f7be8dfc91a629848b833d6771b93fe40736bd6f2b678ffb8ec08a3066d1b6e641ce8dd9848b926795c4464668462c8385e511d4097a83f7076de2f6bca4292707698bbb2552cec34f8a9089d7a6d79a8a0d157d30837cfab0d)
(br 102
(pk 9 25 0x3b296532da6fb65e243718ce690dd344dbd910ac6a0cd91ec8f91ed5240f8f8a3eb679be8d14a6de3ffa35db6999e116d5171a343714a6de97f1ed7e810e8a59622695eb693994ca52e941a69a5861be490645a99b4bf57b489c8bca36decd90ec241cd6486ea2cf0d32834bd2573511a054ccf52c1bc7c69423599f869f29b69077f0ad59340bdae35f368cef179a69e6a9fd6c8eb81750b8eadad7c9c834dd30341de579bd29a3990bca2d9e87e9bf33c9a87836ba7cdab1c649b7f6231b3c5ebf906b3907020693ba461c1d319ce0c5cf6acf8187ee49b41f0a502bd0d22eac1ccb98ae977ee922fa613ebfacca29506d2f5aad9ed7af03441e7b4aac3b6b907034e2e654421aea2b95231d935599e437e1dad607717eca2cd75790a235fd56f6b8c596d272f5739f225f)
(br 100
(pk 8 24 0x52d26d19e1deb78aebbcaa2a149b422117b8b4e8467d9ef17bcd839b2c37e7d35aba340e6926fdcc76481a4ef1f1b688d302139654d118346da2cb6be22d70086e65fbac70735cc12815e97cf7438a7a82b9174cbe692986ac778fb25e211bd4f8250278fd13dbbdeefdd98116bde993c7d0516852f5ec63b2c331a5ed5874fd78f8668b2c5a1d06fadb22b9be65d304b24ea4ecbd23b88d0943a6deafeab71887f58bf8659de3e322b944759e74b3d4ec89fa4d818b0753546088cf9dbd55b6457e99f2f4c39f7ea99dd875e389d889461945c08cfe917feece90f85ff1f3a5dc537305fd7d3e7e8493ea34583ea2639d2813c7c74333e42c88ae4e94fbf9)
(pk 9 29 0x42c36ba1cae5f3b8ca7de431f65e3e7b0ea0d440ef98106ad906bd3bdf761ba163bca91defc5f13ae946eedb378a17e583b75af4519481c881b6f0a566ad0bd29d9bcd456ff728a2d712ba35e5c22afa53a6119efda549cc0565fabe5983997ff767dd8ecf710bbfb76f152f2851d0e1ab8301c45e62a8b1390b2874a30927c55bfad2b4a43b911641b37ce6bf9e72909848f815eccd9917bc7cbe0e68d138a574b63a1b88a74b3655691612f77914a6147ddfead5cf741b8d16d904bcc5502c33bb4a6d06bd86d422769176afcbfab23ebf8ab410da1daad177fc64b3bef4850eeb41d8dede2fd566cef3b786e57cee4399efab85b065bcea5424eaf73be099d1b21cc881d9befd12e2c45efde47cf371be8f9ae447efe799de8261213599e8b3bcbe85bc4459cc120de307445ee67f33fa2cc2bf91fb373d854911158761bbdeff2c090737ac81afe106ff2cefc5e558245d8ed062a22614eaccc32585db6af5e30a36910690b640d8b04b4cdd3))))))
(br 118
(br 156
(br 127
(pk 6 20 0xef215ab7e350fb3e4c215e342c3736668a76ef37ad294e4675f3366d986579153cb2985637f487778754eab1573a34a73646faededa984578b34a5f1a94e2d0ec36919)
(br 151
(pk 8 28 0x1253ade21d64374912ec31deda241013bb5f21925d730b26a2bb4cf3d492acdb24b1411b6d9a6bf5b3925be81acd23b28b7ebc93845a4cf2cb66a764c55ae929840a5f17675bc9a593539850a7ebcc94ae5b1b1dee76a5dbd83a69515ac5742dfaea5147c42c8f94735d0eb6071d62b97d15961bb70039ed708cd5d2c9377545438a9065f029dc83e37e9b56f7a17c366173b5d255ebab3de6341123e91bbd07b23ae4ac991cf66922e996c6c472a36c6bf40b5a1373c595d6d45a8bbc9bbab26832f9900a2bfe91f0d80506a69f57965b277115068702804555e44b4673be6ca0849968cfbe4dcfd5d984112d2282f194617e340ea9)
(br 121
(pk 5 20 0x1175995f5b423066ccac376181483158b3724dcbb6590b5a1d2386ceee779)
(br 190
(pk 7 29 0xd764445f28c85964778ad35e2bd5175852c2f68eb08db33486c22821ae5984ee690522fdb6cea723d3468c9aec8ef6984d3362da88ce51abc82bbb22958ebd3086dc68d548eb3216b0cd1986288fd5fa7b)
(pk 9 31 0xfbb92d329e5a1c928c708dab94d04ef311c7ce1d2a5efb09ed1d7abd10455fc98cfcb449bf6381189367d937ceefa4531185189852520a38da9f33cd1ecde94d125343e581cdf148dae71847411aac6dd76cb5792b272b3a463a4a613bccb6a4737c02455655758b1d76e152121bc544df7521474a91b90e67a46eb1d76e2955bbd93ad2f4a9336c5710ccb2a4ee6d6cabcbb64abeba5a54d8cbbc6dfa7b451234942edde411669c2a4a43eb80443559d65d99f5aafdb367d5146af624b9f7bb26117b6c526ad9a29ed865bad06bb7252ecaa0eb675dd79c6cc395d7d469251b19f2695ac34968c8398eb150eb8a656c337a47d44df18ec99174a1ba6cd7c57a6d9c05e3a5d6d7209a318ed9368b5569b75355f545dd829454dba9aa8f0335d5f64c6396a8d37419854390556c988fdd510dc562495ecc149145a8ae847f4d5de8d36c94be5b088cf22f7d1ae361a8a2d9343984a9c6f7d1a855b43a2cd5dec9aacc97d5a1b2d8e9dc8ef27ba7)))))
(br 164
(br 177
(pk 7 18 0x35d924a553eea6f85c57ed9d5e3e572dd13d8bdb62fcd8b7112a596d5c6a77e84a3a0be3acd6f563910dc3b142faf4c86c2fdac119f5ea9c62691ac1db58ae325b591c5eb46bc7dfbe41b77)
(pk 9 27 0x25e4bc75949544e0118834294faa509dde681077d62ef641da214a046c1225eeebd38452551f5060ec0a7cb89a94ec8ac81bcc090720e5e4bc9cf1e2f5b5eecf938ca86bb229349bef1f4950a9f068447729f25e844255e3e43ec8662f758674a6bfde4b20c5a2e22fec94be77044af8ae5f78f9af03eb2dcf34f94a4a771978f8dc452714bd6b74f8357606f6e123ac6496cb23db2282459b64232f1f1d0d42502d29a49692adbc7c6de725855f4bb748fbae0ef18c4f695d17966a73484b8bd2f8716e13fa5380852640a1b10fb30642a1ca349517d61bf0a92bd6e37725fe3fe668b7097b56b4522bac0976b9a68d65e9f25e64d94f9072f14adc8342994d3ac0482c08134e4095c81495b2338a5175c81f5f91d22ed7b09695b35e91d96758a8be324e17d5213812546f1a17c43b2052a8a8b46b7519c7d057f534f6ef6c95c452f9eca4bebda222a97845763123e52aac0a424e8d08bbad6114bed84e5da5e3634d10a3148151b6b349d6ab154bcba0521ca8a5de5f5b5e996d))
(br 172
(pk 9 31 0x886bb92edfad5cb2b75ccce6b9c5e79b486e2b92a20e8ae7cef2ad29bb97309454d9ad29aa46b5ffa42f99cf10ba2cec6b28f38abf586123e8315b9e8a08336d17905e405092ec6dd8faf7c93211106b097f42cf99e0d794ac46296d0a1ba9cc28bd5a3242859e65586a25d8fa41793ba7ca4d93cbdb3dfa32614db2d6e5489d14446c093c9f65e15024b42997a7c7d11e3229b2224e1197a8af4b39ed2523ba8bd455fc7d1525868be2d75519b5b8544e64a66a65a3e9281da5778ae4bb679adadd452fad2d8db680d0dd44da5f0be444b2a0f8529290ccb9799cf64da40da5b62986acee978f84417c8bda612aa296734835440ebb4d250baddd5a9faf6057778c4b2a729511a0c34aa2acf3b924cc26d71db4534bc7d6f7312f23e4b724be544535a4bcda7086ecb0b8abf4f6361108d13aa3e92a5e2a0ad32eca7b2f59be221b473b63bdb8485f153229b697f220d9516a5e5c70925e22a75fc5af6a2ace77278b)
(br 100
(pk 9 26 0x8a5f23e6a5335753daf444a4a64d192216b694fabc7c6bf2f11292715a33169b8978d25f2d19e30bf1a4bc292baf502149108b69e35adf0324547744d2f9aa345708d39f0a41b9a5e2bd74939a90d7314775af868891b4a4d21bbc5be83f32cdce34dd112716668c745bc7d254f916d63a3a94a2c65e285a4a1914915d833939b2f1811b3aa6a354c371945bbc978da16226af1f4953ffa0be8b06ad0ebf436239e13f8ce7a2c52ef350cb69dc361d7eb5f739774419c65ce8d534bfa83b3408ef4bfb483a5700b021d4adeb67c18446d7c486f58d97a9f10dae14de87c51f3a5e44298b3f5dfc86b457a349765c61469d92169875eb73a2fc8d4df751b28c9464f24092fd7c36d5ff4d2168290aeb9db22d5038a87408fcc658679928366944be4d459a5e2fd7181c5f069109)
(pk 9 29 0x356e8174af4295edb1bc8ca4bbe6e978f9bef15ac6d275e9522f96d073479a6d74751638f896959be54835757a2fac92bd7cf34dd695b1b4cadd98f6ecbeb774952816909d364594bd86aeb3d990daf6365b4734d194463bdb8484f91d7cdf26af59e3725f0d0a4a9e7ce2f64a75f8a341154c08ad536a9b3728b3bf91ddf49e52c2fb68522fb5779326be928aa39a469b14d1299a8532b4d8a7e5232211a2308ac941d4b1aa4adf146790ee78cc71d14682f129d1cec51a4ad5cb5475ba6b45114bc7d855adc8a7231b8a311336cb66c9be1ae4a8d5e9669bcc677ebd66919438486c691c61a6a54a6948d2da8d459059e3386c9a1232a2817bef09b5922378f952bd218af6c3396571ef20a564d8374db7d6e54a34126a9be66bf4479b6bbeb409f207335234db30a3ab9a5abc89de6b748dd677a899164a76d2b193689ca95e9b9bb0ac1176cbb35a89179e8d6aefd2dbb91a36d0eed256a5fef2b7a454b48cf6ae3b6d984a65f069a66d0e01a6d6e7bdec14c89b7bc5f516a4348d17a1fc75b96ee8d7a9a51b3ac4f964785)))))
(br 167
(br 171
(br 119
(pk 8 27 0x19e5d3884c529b0e1c9a156ef7ca54d0da76e643f18b31a2d01b2956ea79eb9a1f262d19b8934d57ae2a73ae3552349d81410e2e3ab6192eb733b2cef77b57671c56436e33e993197520911046240cd2b8b245e7d3f4d6ca2946cf1222ba7508a8d4e958ad67518fa2288ded169739a3370c7ced94376af8affb9032fcae02f3592f0a4badc05eca64f322b12eca6b355b21346d5d3a03c1f4382bae7ed346d5d3a9367aec949a17154394a853bc88b56fc6453d6941571948528ad42793ae0a8ceb76799326fe439046caa10e4c56e60d969933a2f5369770add4c54eedb3456762d2feee52509a75a4ba330a5ba6f2cea2a64e14b22d220add0dcd05)
(br 135
(pk 7 19 0x5b8a873ac75db5d29469751c2e149902ebf18e6beb393f948ecee979dac6b4c8abab67a35214a64afd0a56d948e85274e2a65fdb8c8166ce3531c48d59c643b45e4d9eb2b2d0fee6f8643d618563442b2f657c9b0ec0eca8dcb5fa2ada5c5b6b251b0864a718772e7ba3bc4672f5becf74bcc7a5fff436b5829b5990f6990b6e8dad)
(pk 9 28 0x22f4097e6aad7b38c72ed25719f556424bdfc5aad438633a0d7cebfc288535179aa1c5b862a52149d666d8531192e0a2dcca4abe9a51c92934761703814297b44614b52dc0866f43d5e94692a38b4ba23dbb7165be2a4429494b2f33d866f50e310ba23028b6b288c0a6915d1dd56e1b9b10aad21214895a7a55b64dda50a45d6eb8fae14a9892db23e23bb4ba057a710532175db295e9ed75947a4ba396f02171c4d2bf3387aeaca978a650d037f45b8a6fdd4675f50a694be4a341b1519b8cec33506e6c7a0f8b2ea9bad214541f3522494e39b2b902c0ce34bafe5915d862a71196463d4db4ab6758ceef4386cbb2f48a237e97a0711354d8ce2e4badd3622b64df86b7b6f217c49a61dec6992dea6f1ceb35112ae3e8c9376ca77a15c930c551c9b39c578c7146964ef1b5fde39af8b856bc2b932e673558b937d0ec98bb9b678e23b25c3edb2387d874df529f7)))
(br 177
(br 145
(pk 8 25 0x1b5f915ba2bc5e6bfae6bf40ba9b29a6cdccc22bc8ac95a270e11bdf23cc378757cd844e2a609af4221b48c0aca610dd970af1531c4d605ceb4d65b211af0dc715eeb8455ea61b3cb578a6853957a38c943f5146756f5f3554b897f310e81f31b21584012b89653fd59789166c6d58142a5c3e4bdd3cfbb49727622cbde8379424a1bf9a165d056d28f4c25ef185f5c6bc52bcc725c5ceb0e4b8d9157ed4d72ed79a8c7dae4bf2045d2f931ae6ba657a74a55330b26d9b5edc30aae0fe5225f1748955955e5b89a38c983659d6f15d654cc20bacc1b57c3706de3a7511d7814be17f295e1ba050a3898fa6db2129545a5bb4acf69a6a1d56af75c8e5debe2bfcc62c9985367b2ecab8eb7f15946b4c51a5c4cb37897f7a4714aa4f255e7)
(br 175
(pk 8 22 0x26c2217d7351732f8b9c3f94d9880f94a9b2e6b246bcbd09b0329808adf2af82e3a497cdcd4cafb29aa6d6e74e63aad57f517d5ef9348bf925cc0245d7214d937929d9721c266a8e4e975646c256d7f2bd34981807cd9457533ce6d2e1b2e6a323aa975361da9a6adc853a5d5503ed51782b97cb2e937d2b3d8755a81871646c8e88f5f0c44236a9063e5ae473cdb9e4ed5365a6d925496ec712a9a946bb324349291233988a9010775ddea645f7a5297e570c65c87421b326013be852c94a870dbc714b25056559d0afc2af48e59cddb)
(br 215
(pk 8 32 0x30954d1bf5646222e7455c5c61488b2cd15c5552814758096e742cdba7609b1f1c61d598e65b0eaec53b61bef29eb8c9bd29436ad15d95d4aa59bf61c8bf6a8762ec5c55136b34ec015bb2ae7b90dcd45281f735c59dafee09949c41b3aaaa6d6c526ccae428e61daf0ebee874730125e0452431a15565fa1a29db2d8c4f6fd658bc1dacd757d17f6c3b9b276bde20d8d6c9afd1abfcb8e25b3243c55c4b73459f396d4ef4b68ed725dd724c9810ae1aa9)
(br 195
(pk 8 23 0xce60207f30b5caf6babe024baa845961b3372ed68b614ba2e5bf1f0beba1b3897636daf4b78535d0bfab15981afa5bf1f2dc3e42e582ff9171696d6ecad190d85c5f05cd6872a9674b8afee06fdd5ae9cd9dae62d6bb2d74e217def1b0217caa35c061414b657ada1ef56435b6308c2aabff72d8da5c85326f977f4cbb7207a73473451135ce23a5b0ca2eb9ee2e05655e9485ad7718d6af46a285c710c61c4c850d04d734096ec1ada8d8a432f109af52f6c2f9c4b74c496de591c38e48741aa9)
(pk 9 28 0x109e619873257f1436afb9b9ca5468368a0dc38348ed72e72e599df0aaf54971176e6f15eaa9d50e028d0d72e1764ace3376b908c86ecb7910dccb9b515c213585d712206c59b98bbf4b9c56cd6ef115c43139c397c6a3de71d61444743d78fa1576799732fcd9d59297355d0dcb76bd1c5ce1142524690a3d468025755718b3c388902362146f362b940b8f5c59dc63d4686ec6c6596713286daeb21adc62d2ecb2755521c6b2abd9ef51acb0dce3e2aa1c744fe1d0db8c6595dfe207c476a5216f8ffb97e32874d8d46d4d525e888a434974d9fa5985d926e56e0c6f47a596bf7e7b9b992f94e365e76351b2edee65f390e78fb55eb9d6e2ca1ba0d133243a17e6233b55d48d96f14ac6d1cd94f23b5e8eec897a47592dca4bf5483b970ab7ecb1ebc7d7a148efbc1dafc119856f36276fd2b0dd6e15cf43af6984e377cce670c5e1ea38eec8d3b793)))))
(br 156
(pk 9 28 0x6d2f5ec33df28b36c593cc6aa800fb82955940e2cdb30ee30a32956ad4cd6795e813ee35c396d86522c9f404976ad9d2a669eec31a9acab93186821295cb77304c52af7eba594a538ee6c9973c34386b2ab8d6eb457469517a8259af07c52ba324b0990f342ae320c2bc8c55661051aca5002c36d959315c886b31f3dc95747361956bb00b2caaca4d3097e61c32ec1ba7f2155714a856a56e58d7281f4d5515d3bee2d94952f6e8370200ae6975ea14657115fa87bef8b25b35ba911c64b9f4318516406dafaab151317fee22712f444aa6a1240b2c6a12e38de7001f77915048c6bcaa55e1a1d6c529f40e9a49968173ceb25bb19148e2128250e9b37ca9168e9ef8c26b0a94a7b586c22bf182629871a4531a43db90e1361fe852eaa931f04c635e1497e273a7be8d5794a872ce50c84955088e24d5a092fc6c13f3276dc9dca03d2e3edb26f389b6d36bd29269dc910bb9a549b5e2b8123a4204c120e519522979a1484557a2fc6892874572ed1cd0a91f918981803363559d963039a2f909522cab48e6a268d3c8496f261c3ac022d73905ef86cdf64cea3a49f94d5513aaa0b2273b6d144449bb904d818e229abd9)
(br 195
(br 175
(pk 8 25 0x171295d97748043a2a8740824b714de9eebc6a7a4b92529ef0ebb63114a5fbf0757a0dd296c9729048d5ecaa362bcbe2e4badaf4d3924bd520eabd1ccb1a216dc18f74240257c7aad2a4e91118eb743db2d8d95be3e168257fde5b970be97170f51c175ee4899e396637c530a172a90eb61f6482d87af03f7d09359528ae2ed0f730bb855d5e96756afcc7cb2551662d8715c59a95cf6b1020f9ee1d731685ab257c740ec294c242e2b83b71c3143ace0bdcc3dad22dfae83b9257a975c9d2af8f802555b1765a52a34b63f964090045c8e94b0e0bb252fd7c9f9)
(br 173
(pk 7 27 0xfe7b91510405157145e42af61c623e862b0f93af68fa598c7a732ce3f73b531723118ad6459d527b4bb8d214d61ad0a2b932170c22f2f7ad064078c6ac2046151cebc62c99537323554b70d13ab396801f72e652ba871e8ced047a64af21c122fe45ad74c4415c727624a83de02507269d308f6fc292165c834c59e28d2c2ab6dc2cacf925cd53ae6b8243df764de22d2cca91d)
(br 179
(pk 8 27 0x358c971bf1e9d786598745718fb9ae262b9091064a2cbdde2ba1335048cdfc0efba7f068bf9acc32a835668e6518b8c0282b327af6cc983371c12337676cb5b5341497bc135482fa5104f63617fae0db8eb61b05d773a2fc45bf5935b2d6c36b8ec20afe42932091a8dadbdbb46826a918196771aec7aa5036f6bd25e4a75a9ab4ef495af6f11005251d0751c1b592563d23966e2077f3f95fe306f4a3dab8e3a2e3511cb850270a8d5eae391fb7274d71d5c51ab715d2e0106aea295213c9)
(br 120
(pk 0 0 0x0)
(br 114
(pk 6 23 0x776f6b4a6ccc4efd791f53450fe6164d7e5cd0b922bc25a537d2e312ca28aea6c9afd04af2fafa8756eba2f2cde3e8d)
(br 178
(pk 9 27 0x14f98c6dcbba5745d9105d0ab980955040c82337d056e94100987dce2b58be9be528d63158ae59c71f75d19090740b8256b5d19e5c966ba62dabd0574eb2ca98c9be265ee4835acb3b974eb2685748465ee48b3b52da057a010eb7c410b3f8dcbf0d1aa142f4d6b2d8c89844537316d5c84b4a0ca0a74a564d0a339b92aa986b1909025a9beb584ff78c59326dc390abd1c4b2f71a9dab8a98a4a564afcf4138a2a8eb53221490361aebf5257bb284cd52b1716629675cc22b77e4bcbfb9de82ebd03bc5fa43dd42c17a6b7afa496fcbdb8e122dc2d692f3ad7aaf017ade6593e4a8ca04d57a137bb3b494bf2201718cdc37077257d1cefded5d359856717e6b67659dde55008e23f820fe925b7cb92c26f245221716d79c7732bceb7488db2fc1740ad9acbc3787694af3d1eebb2e178517fe42442cbae65500b4ab63d0884d30e2ba871935429715bbc92f864975c5159226a9)
(pk 8 25 0x45761238a35942663e20a3e11f7659677986e548f3173dd76645dc4e6452eddc88fa397f921d05917454b2f729ec3714bc4223a194ec290a8e42fb8644d5a5fa092f190917e26a92142ec94bc82296b0e2e6412cd9687811f471568a86615941bb3d470ca1f25542be296765491c5f2cae6832e14868ce67a928622e4ee4c2d5d962f429552f24a1285e79bacbf47c226b0e11648f452a77a5ed694fa4642247c570eab50e8e4e8c74a97b77f)))))))
(br 189
(pk 9 29 0xca32fe82080cbde8b502f1f1c5c6baaad902824438b3931f6fe8106734a59760a20b2ce92fd9364058715de3f7121fdfc952026f44c97afe05718c9492f2a8a508f1f21ca55ce6be747de2858e2d92aa5c35aafdc5255aa5178be055fd2f195e9d41c4fa362e38dcbd157502d93644ccaa937630a294a012aa75b2978fe0d63684170b39bb1b213d1c66ecbb5b8be337856592f6cafebd8701c026c87dfa978e3fdf73c8f4c8be123dd672be134eaadb2e721d5571c96a0948f81214cbc85cec145acb015642ce763238a9409e9cc871eea5ab59ccaf7358b3a5cb20e5d132f4fa04af429f297ec93ae0677d0ed92a1f435a950996026e3b2c8fb8cb2f28bc598b56152cce84d5f25ed92c8b33a2a872bd781bb083764cdd9d6fd0ca950b2e3f9535d5e8cdce7ad04db364c6b5d45e6fbcc28abf7592acae8106cf1f2b709848125284d1f0136f9655aa43f812842b9086c2677d0ac987f18face5f4390a3595c3)
(br 192
(br 135
(pk 8 23 0xb981464f64cdc059286e548a9325b97ce37be2d1f55a59d87ee6c8257e4975ed93632b221d92c86e6117d0a0523ab47db591cc0493197b5c6f78bc17212a5dd997e6b9942de45f02bbca31564b5f7b96f6ca4852a4137f0b3b26dd3a1bab45a3d16728a9e5b3b883e5ad5cbdcbf569936e5242f181256db8285316f4f2606b5926295691c64f3c65ead60a2a422f85fbf2e62b14b98ab5cb3b70aa746c05affd)
(pk 9 31 0x10adab4b22ba6c1a64c66ed4c9d74735e888ae52473db669284a8142976ad06824928e845649782414d72de325f7f2fe82ca106fe111d5eca595865537dde0900837251bed4166fe532f5d9732ff2f81107cc5cefe35b5d1cddeb70d9d76cf33e8525f037ef82af42075f26af6cd17a4a85e3053ae0a75c881d9222b1da8a475b9e3e51ae4d21b568cdd17dc7c8090b3c4ab4f6092fed2645c0082c9435bf8caf40b365fc33936d7110a68f5f8cd72a94e62e474552ff5a2b874c2b8b8d1c5956968d77e9f4be57db93a6b8ae2ef6984d741049a596b745e5991f26111bf735ce32fafe12965950a4107576541b215496c3b9220179b5dabb257ef10cfd20f8bb69088372f6a7511b7176b5b24021b812e73a2ef29b308c095c6a9d2fab46ab74bc248bd036fc87dbdd9))
(br 135
(pk 8 20 0x38f5d7f55814af59c65ce5bd7008e205853be315fc5dbb92cc235e33ae8944394fd2e65a5ac14bb2a41721576022eca90bce04c737194a63ecb5c5efc2b9c547bab24b7f23b721776efd0435d048b9d711517e832e6f909521a2ec1ab895f17d5a35094948e9b11fc8a40d31c2e5b25ee3ebec86f9524dd73152caec5d5485ebc5f494f1c2e05d93bee7211b1710a56797c91eef22f9eed614597b65adc3653b6472ce2cf92bf2135c59decb35b91c1ac9b8f93)
(br 123
(pk 9 29 0x8e155fcafab95bafc5c759d7f0fecedefb8d5ab6a647371c28575983459216d9675c70fe8e55db96c65af7e8223b8c5392718c87155964891ebc35c3faceb74164a9ba9768549536cec522a0d350535cd7246bd77b5d250a45ebd94172264629598b2c7cbf3216a15cee32ababc5762a82150dd36ef40869562086b2b7271f8f956af5e8c9b974afcabf1f3adcf6e5c2cad9eadd7e07b5f255bafe5587caf5db9cb700c28e23a4f4ca08489b29167d704dc45f8aae3b9d045da4b0a77255aa8c8f67a579496596ca00f8f8d97e73c2ad9faab07f22a6b655976b808e2d2afc2e2aea569c2bfb72bc2e8e2cefee741031ed808259330b9c54aaf17547315c41fd56f99aee33d0c706e5ad5f18f5ae00dfe6c23a6dfa0d5be3572005e69b75fd5935ce35bafd96f46b92ab7be6497b8def9466106a14b24bce252428a6e22cead1766537e3e1e95f2514837b6cb6578f8c3ce3625)
(pk 8 32 0x852cd7a88c5244c25dbc4b25fd3189ee56b151c42932e72997f8c293d38d561a57e53840cdca6bcc7d085f5bbaafd4cf64731f2ec255d106d654ab4120a16b2f94dc417bf99d8a85c9b0485c89095f0fe6138acb39bb4622dd712eb72bca4be0906feb64aa5335495561b23afc2e55cbc5255915e84185f310212bf0fe6116ae65518b9c0a3645c4b92aec65e6b7d71de897dcafcabf7c7a82b8ee75edb0535655b505ed6028d8f51277d67057d770bc6104cad556bb15d735ac656604af465efb8d6e3370b414eb0f51cd224a1741149675b1baff2046e38b9a4377dc8c8854bc0fe57642cb2cc59cefd70de98abef9520af712f83244536da529868656caa472ce5cb65c5546d6e5e956ff2664cc992f5d9d36ceb497c9520dc9)))))))))
(br 181
(br 69
(br 135
(pk 7 24 0x6a46fdd635b5ee6690dda50c8b9fbde11edef46dad0cc1965ce5ed12de6a125bdb11eacb74cb72516f7f92238e78d4199971735905f835cfdf56a1d6f25db51a14997e859fd9a6564cee8761df88f92091d9ce01dce3b551adfb4a0efbceab1c5d9e220bd382eb7870b32eeec3004c2cb25db39cf41f7f43b46a1cd4a9af1b)
(br 171
(pk 8 30 0xeb111996b8a6297683e97edef1db338c02e4daea74eafe5f9722e59ec2325238641dcbdb2dd1f35c0b4ca711a5f8b565d48d733dade945d97ef4bbeed256ccdf19ba75d29acb652fbbcf6a66afd12f8bc0a6fb5db5c955954c57115ac5655dd52559c6391dc62e0289d2518eb79213ad8767a12f730b8f44e53b2b95f2f41586725965f2f41c8e076a553afe9d351e91c2f4da4389349295d81a59fd2f13993a6bf86b052e8b8f4b9d592f8bcab9748a4e6acabdc912f27755fd74d54d178520a349892f22b35ec5661db95759c2761db2f0be9fd2b21c151181daf84e45de17e7497bd652ae66e788a56e66fc292d8a564ab8e2b71d0b23bad1ed7e6a6bcb8b23aad02d125656938665ed65d5e89d456e6a1d0d)
(pk 8 34 0x12f0d862054be692f59b0c226b21f5c658dfd1b35ed7595590e3b2f92e46a5c897dafb0d9641deade46b543bd65991f5fda577cd5585c7a121d25e57fbe09ea25e5f12f2f8dc90eb97bf1b2f0748aa48e111496e290dbdf2f876648d6106d6e2baad3ab98fa59def9668e638bd6f1f495b247453b95229e72bcb70d948520978b2a0c647a1b9a37526e548ed576cb625c235e2ccd4731f4296f9a98fb0cfd832fbdf26bc55217f24124722f64a68bf6e5e1d25fce04965ef8ec22c261c6f181b5d5fbd6f1f1e9662b8750677456c8a42eea32472a79e88bd51091da0523984b2d7c570ebdf5cc65c6e75b5517668756c375ea985d3a472a5a577aac7ac97513869b21b28caa1bb257ab1581b06b98a48e117d1d90ec7a8314846e61bdb20aeb453b63a75fd19cf)))
(br 97
(br 135
(pk 9 29 0x16c5f0ecc232367b33efd1a3d78f9a87bceb666e7585f92baaf4097eafe5d4c52d9b248e4d7acee8d57b3d0e3bec95fd42f8c2b2541df3934360cfd4951a32eacf3ad7ad99ed4c52474bdbc45efd7399b8a5e3e22bd1969505e539ad591d2ea675966c945b724a296cbf44bb697dd497b70486ebf2ded81c76d1c437738d9ce44d98307bce52b0914647a0ddbb5f115b39f64ee2941bf5eb9a11e6aa42f86ace111dbaf44476bbd5f0e5daead5cc2694948e14a7b92834b8ab6a830dd2e754b6191c6b26f24b70d0bc52dc5f47c92aded88bcf69914b70e8d579b4a96ba5ca4233a24b7e6123b2506324b91452dcd11fb796fa8c34c76366d96edc24439503ad956da358d4d695de3b9a476352a674b745af0be2e459297e7a377321ca36c12329afd678f452a65b43a6b4b6ed7ad)
(pk 9 31 0x967b53223d4949a361702a5d6b788a53669353bec8777315d36a2830b86de3e4d97531ad4ec36b937354465f25ff44d098d17e47d9272dabcd7a8122cf4554eaa9308c83244098d419ae55cf2e71799e83c357994b9e788ac812d7a2771343371daf4be870e9377ac63a8db029526adb0caa54b65479c0ed11ea2f2a53627048685556612ac7655c69544d7ac1a5f55ec8f4518b92bc928bf444537a14a37c40d6a150681d9453d49599238331a4e9b0eb9e285953b15438faa65f5b7b40ecbef6b248e32f14d8c75b2b92e531da1c8a64bf17d705f2b966885f57b65aec35e85f294db26dc751b8bc59d2eab92eb67ec522b5c88633a7e8a46cd75503b2f9935fc463dcc9ac9935670bf0e31d4464ee0a194b9a917f41b270c4c7d5c2deb94a286d3632b751111d166d622adc8a8b2463a4a4bdf8f48e270e868590362a697c4b778d95703e6224da91c651a11d906f285fc90bf444e26988efceb26a72b8756b696d))
(br 62
(br 135
(pk 8 26 0x25d731ad86af0b9be5f0dcb994a88b336156e6833251b664db4ef85232fd4d8f56d966fbdf6551114df15815c3b8fbee4dda4dd179df0feab2ce3b1166adc3864db4ee32a2caaf110ed650ed18eeaf55ce8d448ed9485eb4970924a1700a28c8b33664e748bda8b34e1aead0e3625d36363255446c30be22a336af432549719d7d5a6c848f15c1e48651c145920e6ae645e32bfa5251eb0c2e1b8566d3a276e76c6a8ea21a17a2e4daf629ac1217f253a357b68b5eadd7)
(pk 9 36 0x1b6897e5fd10ecd92d06e5e36f1948a35188c5eaa434928767a5f9edfbbc9289b537a40d47b66911e284ffa8d0d5b4360da37269cb35c4311da1deb3b6ef5d0560dc5eab06db4d184e5706c8a38e65decb228b8db7f007c76cf291f0656b78ed99b72b5c573d32c942e3f0794db11a74370c916f688ca2a928cdff545b288cbd830de6ca36c8a97ad7730abd6a74e9aa8afe873465cc142a572ce4d3125d15730d9aed4c3050af362ce4fffaa25b329d6d2dc18625a2360c9b71f5b372c9b8cda82b22eb8c86e61dcd2505c6c369ab8c5dae6bb726bd7cb95e578bce993df2f292f8694d4e8d8487bed95b272a65e0ecd9af0bcb8cbb69d0ed447acf6baf6fc6d0373bb2fd148764a439b78c1b5b32b583b3ad566aef23e2943a8b6625df8f4b6d7d2f2525c5c979924b965f1d2418ee5d5ab585f32a21d69013953509f66689d9fa27d7d7a177bea232327b39e03c2bb69061d8ae92ba5af05e6cd8e5f0e92f1b3bad61ba6e284e836bafea2e33a4d6b595232ab7acd21745e72d875debd3daad0628d7cb9b42e9b0d164fd7186d250dd44d4be4ddb2f5b2c7a7b28dfa6c24cf4ea9d9dd4e35ad61d4515739b41ae35785cd2297ea391))
(br 76
(pk 8 25 0x975bc3a87029847ad94d8374b837360dac81732123659e3635b661bbd6a7579a488466994a417d7136874d46bdb0997244cbf0dcbc97de826eb4954c1b036442235ca291d837179725c2736c90d30e977185ceb1a46c6b7488df8d71db2635afe9829dae5d2df17ec90dc37736cdab8f54dd26f85e230a7377e222bb089b2bb66882e975f9be1b1ac29d9c183b46849fa25f3636b79d614cbaf47a220932352a72cbe64993443413d9d9e95e844be295bc314d92888d062744ef9a36ae18e78ec29df8ec9b25513ba0de3ecf613661db30235ea0c8fb2a6ba4516174d378fab4e9976aeab3592556ba41dcbbac9a528d69b0eaf5eb534953ada34687494871de735389a3618d143a9ee386d68c68e4af15d7996e9569e8bf4e94e4db)
(br 135
(pk 8 22 0x28ad9aaf5d48a5231c710a5953abf34bf5d4c8f62e2ae54ada396ceb11b72fed7ccb1b46bc714a3b0b8e23f96e293ad4c8eb6bd6f8f7cbf922d94a0d2524a5fc330cabb74194646470776cb5af43761add156e688e2e494eeb77e5145321c5b477539b5475f2dc365c7e97d6ec9136299d7276dedfdf9abf1ecd61c31e357a19613df1c6e27e8692e6b926d2dcb7af862d96f0ca497b70cc50ca5fa4bd6a3b86bf6e60be58332e6d73b256ec35bca32dac1aa6d95e997aadb0d96b7473df0765f2230b25be4b92fef9d5a96edf2dce24bbd8dace1486c97bf07664abb712e3b4eacda506cf42ed753ad25c4497b7190b95f2509)
(pk 9 30 0x3117f979796417192d715564592475ea6c09ea4523d33255678f8caf5d4ef5e9bb721c5d0e13cacf631c372a4d47b9b3265c2f9109d1d6e719925c4e2d651b05f6bf2e1b0bffa4761bdf3d9a86e9b8abd20fa8f19a1b77979d76459b5948232f15d8631dc6f7caa11095bd56d764952474d8b404c9148549d7a0496857ab0822279a611923a6d25164a59308c39a993555e96716ad6ea7715f3764765e825e21d6b9dd6b2a48e049911a22dc25eb1e85d7a5b9964a291ca9234a5d5b255e708a5d6e9b0d07ab79378d11a88561ce31d9be4d0decba9483b558aa5ee3ad658241b0ed96f14dba82563ba54f291ed80b86f261d94993b2bd32497b265c549708cdd7238c9384ed471948be35f279517cd844570bee39ab24bcc9295e88bb845b35a5b17e2319317ca5142fcd4d964ae51a7718f73268e80faf49a4e415a4d4ec54bead0dae61d3bfe93617ff44e1a356b8be1b11cedbb8caf55a23446f96fcb6b6d))))))
(br 97
(br 195
(br 114
(pk 8 34 0x1edce36266137d39bb3cda0ddb06cbe939976ae38d6bd42b06e5c8e04cda377ea60d917dfa5dfab5f99eb048696cbf1b06bbf73a1791d2e827b3491063ab4576cc558682b66979948e7368d6d7578a899a5e2091117c8ebd4bbccc96dd6189d714d973ad8242b876054d6f42f90d90df39f8e40d7a6948cbf3142f41791d147aefdd637e161c533cc25fa29024bfa538adeb1acf5c399da94772b9eb708ebb8f167ad961eebd04d214e94cbb8ea61d42f2bdd61ae1d16f6ec75905e3884a1fd3ab8e2e5179d9df18fdca3e1a5c29745a299f9cd667e96ca36d79b2bc5cebd39c24d9239edb3049a4372228da82fcacf609695e664d9291d8d5e2295bc9)
(br 169
(pk 6 17 0x24d5c6bb635a7b2590bb50b9dc848f5f76692dbbb0ed22a7e48136b7d925b47166296c76992df8f8e129)
(br 213
(pk 8 26 0x6eda2e4a2acb7e88a995a8e793880fec93f84a52110d165e3e2a777e834df4581c5c0d9702f2f1a2145cdbf596f5c27c903702656b16da86be739e044e1197223172d957e8c8494c36a91b50254a56320fad622f2cb8ab67afd78f8a454eed5e959a4442e32528d6bf298ec8e03b83e78a2ddfe49170c1acc876da199711d922936a2b7c7addda2f22f3b4028d29417359b35e872d910d6ee0ed84d96f8ab0c2a35b6da7aff46c4c6c9105)
(pk 8 28 0x204c57f79533b815ae1b984557a2cc4d5a0997d9f2ead0046cc2834ebc7d16775fc23eb1e99e524bacc016b951b4b3bc82fe82e6056b029026d1d61f65af47a3691bb7617c6e67c19062e40238b645254fdf2ad2a54620fc86c5c8309e4b9c0a4be0bcbb2597fa1a0ddb3d65bd945e35966bfb9d0e272dfe4b79e815e6221709364bd6c97dafbcc570393beb20426b20dbb9e7c429225ee18143b0a75c54136d06986d93bbc7dce8bc3b5bcaacb5ea35161b409b4449ca924a554e84c1cdb31eb2c441df79254eb522f14d3186f4d95fe0cbd275ae4db06b6aa61d89c5f090da1d97ca93bb0cd50b788341f5e825e6130bb252318cbdf81a6d56876293f44d6d1c796be9d03876918f6fceb1179b291d7a0d93a56c94b95f14f309db0499))))
(br 216
(br 135
(pk 9 31 0xc9153262f14adcd240ce9e3f5eb8e3584a612a9661d8ef69438fb54b8f42e23e771d8a9e53a35bc7d544447d1c5230e48c3ae0f5857f6c5dcacf34c410f584b2970f614f34d1af5c5836bfb7171b70de701b5dc6a6cee45f5b148971c5b905d0ebb7dcce99282d98d36f327a8d2b3276dcb72ec7a8d008c452a2832be093c8da0446fc372f323a2a151acec3659db904b7f1595f5d9cbd298bc1b5bd791a8e6e72c9cebb1d87af30bd316d769288a2f2ae3e9640285107d62a8d43c5ec95ac96b86d2b34955061d9842fcbe19adcd6f2b9757386eb6bd18966af42b6b94951797349516ea9b3da17ade59a1584bf31caf8d21b8b916870bcac8e23ba912dd697e642fcb95abf9d10e0e6d2df9a4b342a5c65ceb7abc8fdb8b2497ab28dd86b0bf382fde2f9ec5444a79b215b25953a0d5f6c2a17971ed5f6e36152c81cd7a2e3d0f61d6f1ac97173c975b8a9760a8ba5c2f9acc85f4bc58b279dba8976ea9fc4145eaf4ea16d9be32cd9373acf0f42bb2e746a75a4cf2fa4a42cb8bbf1ca36c8bd4bf57db8d91cb743868b28a55deb428aa1d448f8f453cb86ba8536cbfb7c96d)
(br 171
(pk 8 22 0x1aa4a07ca5ae858e2bd3eed3a62ca4e913d8451ca72e1e9906ed61123a4a2e4b8cb496fc48119604964f1427c9365eb6aeaf42ade474ba29ecd2eb6e43bd62ca1c6c772a77765cd4a6f8930ba995c64fad040fb0329939b25ffad5f0b31b2e0d9f4593242a4aaf5ba9a5d933a3b9294d6188896f2e82b0cdea6d4ca27114b4e3e96febd702feb194dc5936ceca97c2f87ef9948b85fa6209724ddb87a2fd13bd937a1a66d1cb7456a07fa8afd977a2de629739dd7e47220a7cc5cbbc1f45a4a3d1c54445d592471d0d)
(br 165
(pk 7 23 0x83f6c2db189aa6c851b538d61cf6156939c55d997176096567889a4f612a3536c27b7d637c5c8e650df24eb6b45025ed0e9657efbb02699b3eb33e1cd94d984a5143169234054fe409321673cdda3104a351cdfaa77acd5ed1acc25f33d4c448e272150ed4c25ccd61299554831d53964b6cf7719364aa341985f58ee130222fad9e472de488fce290d)
(pk 9 29 0x271115d78132f5856a1b5c745e8a3518df85d92468ec872f8bbaff2418ae812ed739737c8aa2b72a4729cd9522ed936f6457976b77b61d922f8afacf5bce191a23ecf8f81d81611846b8057a1242b09e4f5e31a4fe2a8e613aec442a7b584762ed6610b1a1d84ecb0c8d8a51972351c6178f9929826db24a9e70d9af6df961bc7c3a522ed6cb73a92a6d2e8ab9adc9fcee4737dfaf1f1acc21d618ab9d541a188b6228af247312fef52fb23581bb6ee07cc9736117e1bb6974535fcaa8b3532a95f1ac1d80b260ddcb32be528ae8e6c9805254688b2bd62a8c7a84a5b3238f39ce5f97fae45e677171d422e72af9816bdac81308aa023a11ef5d4ef23fa5cc6c98db5e9496e6baaa0ca85bf1f0957347381495b26f9ce9fcd9f17e92b2920cabd6324191468e2175ad763654d5514f6389a4e72abd0ba5d6b23ab468d6e610d9ed142f9891cd7f259c6b3bb9cbb0e910be65fab20bf02a68a6af3655eb9d92322923aa45b551482f0653bd239a9525c65c3423a9aded9842fb39804444a83539dc2e3119bad6548c852719bcf))))
(br 135
(pk 9 25 0xf24721674afb72152fd463e6af1f1eaecf37e8ac90e1f35985dac94b163bc5fb2fd16c1a57e74625515376a059cc82409ac6abfd65fb270c9dbfdfbcd6d7aef4ac371100a292b1b1941ad399769d5fc252a8a8a61cb73d96ed52e476496fae79abcc92bf26c8c7e04575f1ae54be5b868b28d438be1298f8a9bb41b6f2dc9df31141de8b2114d955d86a1ae56ef3117f7ab22a2e717d32e6252dcbed706dbcf1af0af1f294624dd935fc5edfe4835712cc028d610233a40db2ddfb293baba296cd504594b18faa9e75f655e6cdbd16a730a1dfa3594ac31d8e067764ee6554158b920a9caf94a5fceb3b57a148e45ea61757facf1c414ec2a2f679fa2e928be17debbf14a6b0f45f57c8e63b1b165369d2be0ecbe332e3252f7e17bf8a87a15f595e209a6147752a9c331a5ae74546d92bb076325285fc9751ebd65edbadeb8871e91d0a294bf730d6d)
(br 171
(pk 8 25 0x21ca47a8b4533bf4528b0c44fd4553b2e0ed7688c8e4512d9f951655c8beb0a3eabb618a8d8522cf2e55cbb65a6c8e638d91897c672dc9dafc57364a4076f9572ec55afb4863441883b591c4be5fc4a29458a976474d910f45ba2c7d68d6f2dc6d7e5f4682357d4bb513240954744bd30d8a463e62297d2eb1da57e93fa9b248e9b3668bcc537a77298ce4b26c894eac1d98b0c0ee566a365192b2489bd06cc8b21d47b61925336220b9b9952ae8123add4516d7d7a3219baa80f799dc14bd2df2e44644af92c2a4298efd45a1cd9a25fdbb24be929367a12f14be52456af312f928e0a65c592f938523a1a355ba35036b)
(pk 9 24 0x67d39553a89cd6c3b79abc3a831f4ee5d90586274aa1df9234cf22ea07376a2f2f94da89bd7118e646bb91aeb11844a423af92bf32a5160b34f3dae796a351b0ec88c8e1e99bce9161d91c885dabc46e263e5964dae8bc3b412243b291e3f9fb314e7516b8a2f296e64e981de89ed96c1246aeca92095d930812113ce9add940a9296e652e5b1ef506cabf422b719cbe1745cf16f3d38fa4abd009045fdbd90ecb6b980482d730a946b364aa5f5ac41dec6f903879cb1a5bd959035d3b6225933e4a470bad6972de5195b8be67fac128d028b2ef16793cf986ebe0415255d7a496e20b8956d6f029bcf20ad63e804ee5cc31f5c58bb458e92546a2d1cc81bf56902d2408da74459eb2458ca5fcf7ac4eeaaaa26794c38243b4de663ecafd41a288a5f048a4897e2e5b8729ce8522fdb9ecb6d4b7bd15063e7cb8445204dba0c54a95d9568e0dd16b79214adee6270d)))))
(br 76
(br 115
(pk 9 26 0x419230869fca5a989ac553a4572e351489496f273a141fa6530cf2ef58ab2aa897f71a94990a418c2cb8dc45adf4d03299720d6d464242997af42fe581d8b21505b26d7ac6e6759e0c78513104a64a02de329973725519206830e8257af21378b2ebcaf146918b565cdca0c3af11dc875d617e99b3611aa9b261bcb32ccb61419659340df82fcba9f4854b903a86a6bf091030a2a65c375a1aef488af0e8d72587196d422e70ec941df70dc1d776517ca6da115cd862aca40f5c7730e4a1d155e9494c5f0939cc93a0903fae1286ee7494a9618745454bb9565c221b658a52553cf1d90e0ea4ae9113ac418937e145aa6e45756abc36b78c9e8d72470a32fcdb94115369dc42c94db6f0257679eae4ebac36bf35f3c4b917b9b59ebd65bc9bb4eff48740a32d2ac286e77c2daf9717297af481b2ddc8821ba72e291888cb2bc4522e5b374b3cef8c584771268230f3a39804572c8bea7191578fb29df14c589d104c4aa1ba9d2f97c98bb4461c0ec94f6e38555e8f5b5f72f4a4611306b08e0c573c7e5f7e5fc2cd9c0e21daba5d64ea58ce5f8dcfbb918526483caf10ec7a85c9)
(br 82
(pk 0 0 0x0)
(br 113
(pk 8 25 0x6b17685df89dbd681428819eabca3f70bf97b0c936a4338ef4b15f8f9efc8bd7afdd2f1efea2c6d35ff7789e3e81134bdfa2a362e0bed5fabd7884cd2521d85f74af5028b1b9f142ca90733de4852f2eb0556b926942bf56b218f426bd4ad5ef1b797f23324f70d6362f9d6d4b21da56432ffc47aafca7b92f00bef7e5da175c416d0a79c13e34582f9ef116b41c31944d527bf8f8f1ff781970270b6b804545bb8117c1f217fabd2bda497e539d52919d64414a39984b2c93ace3975ffbbc7c74619ebf4555e42fac3b6509)
(br 133
(pk 5 17 0x131b97f3db3965ceb25d657e92a98350b23e2e52f5e8f50ec9)
(br 117
(pk 8 21 0x1e848966ce30abdae1e91928d616358b24ad21ac94748b5941c28c28bbf04c85095f8d97aa72f167b986c577ecbd0609495e3e8b027d67ec28ab8fbce42e790b16ec845613b40c741115ee6e4bdafa564ed5e694182409850b4752525e9ffdccf6b88bd652ba5062c93b2b8520ddf171d735afcf5c59ced95d925e333dce5917db23697c08b90229088aefd3b86e5eb79030a40e782e26408a50306fd60deca4a092752f2181dfa928be3b4c0c12b7afda48519f0297b5db22e2257a142483bd6a75a470e204495a87db20ced5b340a4b7af12be37685df9023a3d3d8ae85c9)
(pk 9 29 0x96ca050e6d4bc7a0bb2b514995b4ca6b328dc1bf9abc97dbc679725a233086b369ad325e4bd6ec1f22650d9e802296e46a125f06fc5cb804c2696504868b5ebe1392b5f649685955d2ca43899dc02c30a65e14f9b9cda5c70d309a4cf817888826fcbf2be5e91bc5949785fb5bc7d027736cbbd6c30b827f46c9aebef5814b39beca2e59e8320c6ef1f0095503925ac1205408abf4da877ad2f1eafd761d0aabdce0d87d8617c5c41e78c45f168526fdade3e013499f1a0dca97d5ac14b99b5048517c9fc5af1f07c1de7ebe36ce95f2f0be408dd8637c82772bf6b3ce5e047252bd94da8d9d1b952b2617c522e1ac94449797d975f24ab5c2eb84129e79713a5f34814ee0d65386010dcf15cca8b965419eceb408f7240b4a5e21ba4b2e3a0d7c1d2f6183e367a65227f4afc42237970a725d28d78f86edd6610b8cb9ac1a9d0eceecd2e930df8472a1deb1ec8c6fbf427dc73a5f2e86bd))))))
(br 171
(pk 8 21 0x351b7e964aac30a6fc548bd90ab24b62b6e932397a18db2de04be352f4be47649beb9cbcfd4b83e1a17cdf2392e59f706b2ce25b871f725edd6825ca7f4b38e22a5f659dd0b0c6d95c297b9104d7a6a471676fb2d5a97a2dac9732a566597b5a1cb2220ba291566045bb978b396634f7b703b8a5f35f5b14ad627674c3853ce5aee609c6bd69d0ddf8312576feebfbd21d2b61fe9905a52bfb5f6b85264bfdb7890ad455966fb656e8a3a6b82e527bcb88e0b94ac81b29979940b3fc0ac9ad32b6f4ca3492f971c4a4be43973f94913dc36bd6517c3b47c97148755a1bb60be5887290d27)
(br 175
(pk 9 27 0x112d836fd0654a9bc5b309d92d2bd05d0b7b29568521d86fdcdca5ae5a5f19c295daf4aa6a431bb0362c2ec3ebdb6548620d7485317df85fc9972bcd74395243355ea0476c9658f4f675dbc2297494a900b5d96555ac2e69648e92f579d36c451c14afedb2d92bdb709dae69446928f57ea6d7c1ab79546ede2b9a1d9695af56cb6d424376295b8be47d96bd2aa2e34e90eb290ba2c465c29a6f1f78b256e1d3daf4866a478a0488e418e94c257b6c3642dbd6e49724f1bf05a9d97b5d6e1d42913c6290e5ff2450f721adf6bd73749afca52a42e1f17665c5068041ddf50da515fe5921b4b952093b45d92ed51595afa39b0301b31da95f1695c8371a5db5f03e9300424dd8932f9942db63aedd1a2ed1d5e07c88710d2a4a44194ab46be46eca92cedf2fd4c6a362f8d55445ae47b58d59237edadd2e2fa28a41baff1f13)
(br 169
(pk 7 23 0xd8ee5ae359164f42d833e7f30378954bbf717f92a5c642435b9fc7c303190901025161eafeb5cb4a32f11173c0829f71b897f7795b24a13ae7930ca5168e6224b579e75d96b7204cbc4137d453c9da5b791488b7c092ecab92657c5717283193dce254a9)
(pk 9 25 0x2fc1f9742d6d02bd2f9e27b4ac9d730a4bff1f215e99146f2f09c91cbbc769434978487671877ee2fe2a4a0d13bdd4ceb3d0f44c2719027309cbb28f4122a92bdc5d0a5324a8df743925f253792d450719794902541c65c12e9535ba568a1a06a0552149ef0a549ef1a8a3712f6c4f0c298b89c173d5fadd25979521da1489255b7b8a42647d0ed2a16b56fc7ca716836515c367b5ac4efd78a28265da38171313b257af17b9922c884e5245ac9e3e85548098b5b869175c83568537e853cc2514bf173dcc812293b70cc349592bf09ed86cbf8b2be288e8f9d623e4af4950e850b8a4b2d70d97fd61d9049cf70909e3984eaa3b54dc67b25ef5e67906cc8a5e3eb28a549c62d025a9543764bc952bf135b81b192c8b57e26c90baf54de6b725c9e05162b7dd0b0dc3654afd6ebd32c09e4251f08593a3e5b84a04892e8564a4a1b9528b5309a2a041222b70d25c526b899ef2525c35168a006f6dc441391810a47a171b9599426b70dd7e8a5486c139613a4a41e19ab2d7a5ef91de143d8b18ff19863d42fbe78fa4a3d2cc35bc7e1438f95c94af7d544baddafc0400ae4a7a975b8c849251df85f5813bf54dbe7)))))))))))
(br 161
(br 182
(br 151
(pk 9 31 0x2169d064d336ce78faf7c41ad8c73f52410cf8cee3bdf8716102cd919cebfc2fc694e61198fc0b5bb11b36e9d8570133c4989bcbdc5c8fc0b58807045fbb838a8b63700c2e312d93b04ea7eb12dcac4595f919a3c63e5f2d6b747a684de4e2b6a43d8a0ce9c02c1a76c90b992dcc9588fc2e8a32c7de62a7b19dfc582bb524924f3cc2a6b77be8a8d4d0096ddc540342678079c6a125f7c1772147b9d4eca7f23a5eafa1069b52e32bf6cd942ac6dc2e4711d6c74c1012dc795223bdcfc4e0cefcbe608c584b717e34b65b1317c67038fc6e5eb05eea201208ae3e8a9081cce18b701cd64d8254a8a2a4a47cf0bf1e6a6fc9a2e27216d8a8abf3b240e64d0afe011dcc47e058cc829d172aa5b357bee317d344d7fdb132a400a8993f22d749c17e289c6ddbcca918a4aa2ea673fd34677311e34be91402852aaf544ce0935fec18f0fd1e77c0b0ce76856c90db9c64ad8205cd307fcb38ae8f755b4695463e4f26091cfc4e058beb63be64a92119bbf521d0e917c15bfb86642419daf)
(br 135
(br 181
(pk 6 13 0x16c570de7ae25b17ffcb8809ffef9151cc9992be34b76791c526f9dd92b654cd33d849de7)
(br 145
(pk 7 23 0x42866bb6e8585d7f6d0a3b79a17ca4e066dbd1262bb07253765d2f7dc67716ba8051a2cf82579def51cd47c8b71b6f96fee5b86de6ac79039253a1bd9659b7bc6d00bdcefb079c5bb68a4d7c5d15743f9929d842ce64f2f7a21fd1c32ab91c4cd7438fa8a4a17454198f86a32daef91dce1fd7f64bc8045f8b)
(pk 9 29 0x12d03b608c03756fd829d3d85d1435333bb055fe437c937e2ba2edc5f45b5df9330bc732fc57e9111871e7223553bbdf2de780582b11df8bda871d961778e36ad23885f5a852b7bd06c170301fa47fdb15c2ee960a4afe2f82f654e321b984b71b33a0db6b8d4cc2bfa340266e75e91b0603b642f5a1f4da8345bdf322fdded482c5af7dc66145805ff7300b32e13f57aef418c86c2ea742ae6e745703016ad2746db54cc2ff2aeaa4eaeb651c1b7f91d535615b4cb619e2c33b72df04c1c917c5bb31d159402f7da96ef679de95eba835ea56c175a229238013addb7e485ff05ca76fc2ec915d064756a2f5fd0aaf05eca9c374980faf55a491adbb046af3746f94804f2ba9332e399520035bd22b8a5255ea0c57a09e4f43693b656aead83e54b24639b55e2947d90dc64c334cf332ce57d0a2d2aebd56ec97677039047d15c02b8b8cbeb2d06170d9b2d592cf2dc3e6caa51cc03340bcd551563435f2cb512f6ea4a8a54b245fc1136561bf716cc42ea6292fedd62d49df0aad60b6866c210636ac6d2b64aab74bdd92fd30adcb7c15786e0b304daaf47c3)))
(br 119
(br 175
(pk 8 26 0x1369ba8a94ed9b592b74944e36aff874d7633866da494aebd1ebc80636c526f25636f2ad548a5c97357c8ac38929aff063be377e67c789bef05c8bcebcee9e085c8da55a5c529db791494dc567761c54d83de1b00de3a0606c9205b5238bc75b5f536efadc535e78e0b576b99b545e5afcad6eb6206f1c6c831737a68c8b7f326534b3af4adca7157a74cd17260a0d9e77fc7bf6a3cfe715a56ca4b3266ce817248db0536eaa251b70e38a986834e9092452eab692d31074cae0dd79837a5b75917c789d7f85)
(pk 8 32 0x6277dc62dbe8aae2d487f1f50a6655d4c1b8b1b4fd1e3bebc6e3a5de64efa14370e3e55c5a0b29fbef22fc7d1fe1a9bdf16fb8064580984729d7fafe133f9de3655fe85bdf4d9df7ea624d7f732fc9c8d198dc275d9250a96f6d428042bd3d35f592bd138612a2700cac3665336c4922cfc0255d5e05a3d732d0b4458567d4586e016a648fa8f16a343758804c38602c676bab0cc41037118cdc62d46cea99c3562e42bd20dd78db0a36dfc02610dde56b55228c816bf9675cc575f9a976619a3262a8db6e783663e328a59c7d64d6b3561b3d732aa6aa49a65322a57fbea62b97b9ebf1691aaa6ac34245aacc7d7f214680631008e59eb99766a5583136b7678cdd11a3ccfa6759856bc30dca95799e8f158300a69362d3affc1))
(br 181
(pk 6 24 0x36431390dec9571f4d4cd16ab463fce01308ced9b3060b68e199f4e450dd78afb6556b33cfcd931fea2e6958057119ba28a81dcffeaf32f7d1a1d)
(br 133
(pk 6 27 0x720dd36e3738cd0633d3d4baa1c95d737be9a5323b9f3c2e4193bf59241c7abd155b9eeaa46cb17247d866115495d45acaa74eb8dfe33ad6ba17453dbf46c65821d)
(br 123
(pk 9 30 0x13677c12483e6f8ae38b9c09fda838cba8a459ccc74df6d0c7db5733090bc11c4bb3f1b728f7f04049bbd29cda779d3df329dc666158d5a1663e92865243fc106756c9f502c52e72a1269c8e291f8e23eae62a2d11dde0c19d8924ee3f5ea74835e55956664e15c02e35c4ee02c660e9fac4b4e7415cc1d1f9564c8583b645ea6778d67a689319d33f5fa4a0ec5e19cc7dddace31076acf7a3091c36b7cb01cef4704711f5ce3372be696ebf0d85d249b88c3f84f6c41248cbeb9494743677191f5355ee719ba230fe275b2a1ee98ca89a9d6490ce4a33773a686c9be44ebd1f56e560c9f9256dce3ea35569a60d7c2cbf56b7c5386126ac659ee74d038cefe02eda0ea6610b674c7d4e4d939768d588ce16a391be407af24befadc531ecd9951cdf419dc174ac7495c2c1daf793f06632da5216f386669252fe6c3ab7608d8959f877a86526d65b8cad83692a9ae2b6019b39006298fd04aab4c2012edd44eafff)
(br 125
(pk 7 23 0xc91e45322979ea75149393b0b3aad7946384adb3d57ab747b6ad6c1bea696d4d563130a6a2d9f5a56a567b2b4f63d9b4cd5b3d5e7760a6ff96c6e790129c1a98ca6dab9a37b48f94cce3eb6abd7100cee85804c2e35bbc8e8daf386097376db3defd)
(br 183
(pk 4 13 0x3aabd9e65390ddce8f5d0ebbd062ac353)
(br 117
(pk 7 29 0xb66a42e6eab517afe77e4a4e9ca14eb0bb9d558ae3941affd51051cbfa6756dd1e513ab5a68cbf39655315dffd36cffebb2f7dc67fb0a3455aec9fceb6733728946b8def8b4672ace5863315c2e7741d885a5f86dd4623319d1e83d95ff3c394d738cd0a95c5a9c351baf36474ea656b)
(pk 9 37 0xad6d1f50a859be0715ca436bac33aa6157816ab3ac1b2d519a924d9e8bb95ae6611f58636b72dfab8c49799c745cec33bcc47205b6a162ae559c98fb9d9e3d30aa9d64d7794b2da892a2ebd206ca49d7a06da9547142dd45abd53b8d73011d51b308e5d2b72aba89cadab2a4dba95c35168a9546d0b06e75d595d54acd94e94bc730e6804331493ac57a6a6dcb70e674535617317df89d0ddf9056523d4d57a2f58a156e2756ba5d7fc1c8d1ecbda415ccdb56c3199d23fd32add22b95f02d17ab50aeadfed89d172015fd46db0cf68b920176d751c2ce1b12555d44ec97e85d156e29ab0167d3bec9bdf67a6990c84e364aeea6dfaa6a2cbb58e9092369a759764b71adc33e75d30917d50b2aa56013a4e596d4557fb623ffaf4f67f990bbf4331427b5a9c7877f0c754efab94786b95fd1f16a21aa497f351e411b3aa14b2eae63e77512074d5a47d9177ed53b8cab061fe6118955d198047a1b35b6eaad38d675fd73169c224c58ef5eafeaf3575b665347d64d068d3bbdf5ad9e370d9532b953bda5da3c3bcb9d942ba54e68deda261abe270a656e77180bb1b6f7cab8fa1499cb664ee4aed6da01805fa611d))))))))))
(br 186
(br 134
(br 115
(pk 9 32 0x106473d24b4a1eb46554d9de5bdebc72adc43d813fce2757ee76492a3e2dc6f3c77a4da5d4975df1f81b819f2e277c0bbf3fc2684d96795102bf1b610df05826933be3f0dc319aff3ba9cda2a82214097159bfc839a1b9554e2af701216fee32a41a9eace5e1e8d5ee2923f121fdd2975b92f7e91a4a44afa974940ac1ffc560a484030a9220ae2a75ba5c5771a7dfe135d1492f491504db4a92100984163f20c9229107cd4e9a3f75575a521bfd890241a1a23cc9209e0ca5e50567919baa849cdbd26cf83e9b18fa126ff8639fb24d9f8ef1392416429a474bae8bbb726f38fcd99f5142bdce27f952a54e1b9847621007fc07612be215965152ae4a729152ec42a39e97849a4b688524d27dc8e6eaf90bd138a41603ecbdd64c0cafb3c54a91891cc3e679799b20b51ba149b3945a2a97addfe6d7b8b882d9e6d7fbdcaff9f8e3fc54847637364926d7f89c6c83248a4628512527c60cfb9764b898a41b90cade4aa19bec9b67ca27182efe36a56e33fab)
(pk 8 25 0xd94df2495ac7e1b5d2ed9e9b148293f60a8adcbf977e4650609db49f07b584e5acfd577a0db3f6b2ef9c3292755522a951b5df3fd099f03d46d299fa0536ef1ca46bab895654dea6bcd3829bd77205a9e4da394d1567e5e025392ac16709d677e5e559f46a4e2c65e9a1b6d408d73dfec173a7fdceb55bd75d93b8fa9753a892f56170dc05add629b746a95bf43707d457aa73b85d2e49833aa5226b55e83e1ba89254e590b9b7bc854199177647d00b8efe7581137643b71a88cb04c3ce03b650bdc5d9b73c8373bbe36aac857f9f13))
(br 110
(pk 9 23 0x38b1d955976bcc12b8a80bf74bcbd390e66c39ff691a509527f93ba84e370a74212bfc72cf16d7976772beb5aadb27e28d58ae7fe7a04b797db02a7f82da40b04db3e3649182c5a6a979cbf4ab3fd23653967a6fb97d6e47ffbb5fc916ce508df29608ab73fbdacc9ea25feeff33b6aacd27b259b9428762ba16c9755825548c434d6b9f2d6a2c940ba93e84d44cab0390b8ed884167720e6e70de464bd2c032d899ef3405dad0ac4e57949362e5e99c815b9f89144afbaffa5e8109b0534d23389d6b4fbf4d5523c71342f5e9ab053e9b2a54eecb80781678fc012ce38aebcd0b0dc54f2aab5b067ccfea54a5e67a11d5b52f449a9499e6d55d12bc070b984629742368db76ac859f26954046dfd0aa0f02548998209aca05e44ee77b953fe7bbc9c8ab48e8946053e25f9ba9529789cd6d99)
(br 94
(br 135
(pk 8 28 0x14e1db8d0215d095f37d5e6b6d74afc12d6429742ab2eb5776436cb2c151892ad0c420e355bb8f96b1aa12d53ab6725d5242963e3c0805fb235bf2ad3ea74b9855f3d97e211db664a365b03a249a05b53bf064ba497e71db51d299e4fa173a683e816c80f94575faebf56b34af55ec1ef3aa0d2f92368b859f648497019b5456b290af7f174c9cd199076f645710a37565b9f3679cb79e5b20f6607c875a9dd2b259d9d9d39c29dc98f954bb2be3130804d7d6b0ae9fb75657e0afe5b473cf27f9c6a75b699)
(pk 9 25 0x1b2138c85dcfb84296d25e363e8376db74ca9213cacf2c24bc7f4d8da546dd96590b3d449fffea3fc6d527f9d5b4fd0605293c6b884bef210ce9a694ffd0b34673f1afca2729f1be932e03908e47e9a85a7d75a55e86ea6495fe5750df4be0c0e41df9854eb8bfd3e6d25fc67a0a4535dc19cf4764d92a2d0dd5eeae34fbfd4e3b14f2e9f214767597e549742e7053c72f30db8b38aebf4d6ca2330c9471c1877e535aa27336730364d2f495ed57a7d5649309b39e73a126b84371ce87fc3ea5fc655a7db46da71b10804433e59578532f1f5741b516d38e0c97cd10dfdce5499b64bc9f3a8d8cb8cd5822ed6779a88fce75525f4fe4caaf21a169586eb89557f5319356c9394e5cc1548847ffe2ef9cf1949ddc511b06fc9465c1b9f289906c3788c33c64fcbd5e57ffdb81))
(br 86
(pk 8 26 0x19f0297aadce9b149b5822b99219f3d4375f89cc1a69289feaab36bfcd7da2bc93818328801f527970d9f29fca13991b3fddcab00a145495cbc95cbd054dd21d8f4e4d4149684a41d30b9ad38c929db52745960398f9650a2a128fe53ff92fd41fd07022ace493bf83397bbe193f2d782248cf3c97f383fcffb82dab40bc881559f13a4a776112f678d89d36eaa6a92bc1b3c7b742c97910b08c4025394e574188556acab219710e088379f911cdab5f1b38765ce4d6cb68bb6c9087f9f13)
(br 103
(pk 0 0 0x0)
(br 78
(br 206
(pk 8 35 0x3acb390b522bb6acbd6b03a0d363f79af248f47bcbc845d7426211b0e52c2fd32a4025577b259d8c44bc046502d5f2e979692f6ea655216761954b25e4bdba390e4ad5956270b8ab425402597bff8330d96677dfe2f952d4926efaf138fc26bab764b3b18bcc0833b89572f0fe9acedfebd3de0ddc57c6a075d2165abbf817ee90c72549633109fbc9a84c42b224a07dcef9e0bf955e817b8cd352f09bcad6775b817820985f5582c559d9df6a4570d8bb09afec1498fa14cd25ec1391f8332fdd6d)
(pk 8 26 0x178ef175da6d9675b9c13b9de39bebf8e465eebb9706efd9eab2ab254e0c5500dc6cb513097c6437063f210b3b38209fb4d9811566dfe1f7dd6e2acf9079ee10e7f00449966b165a884fcf06d5ee6ceaf28dfc623dd261ba7d7f53ab7f8030db9d4e5e53e957cab4fbdc5714b064a57aac26297fadd25771afec9e41d92b7138fc6536597f9089a4998f898e5fe3f13a6c57192cb8d54d95ebb85f4db8c7e2719549b2b8ba7337cc2a68d13bcc0864b5aacf826f29b5ad1a6cdc53e2b8c8a5ffe66c8aab26a5dabf3c2fa7c2fc095392165933fba7337ceb31f4db24a913afd6ea68d25a7c395db65e6779792f1c81c54ef816b8fa9873250e5b398f83e3f7792f3ee938497eebf8fe6d))
(pk 9 28 0xd484ee919bea2367b6ba3904cd9d5f7b8772ed03b2424db6ab05cc89dfaaf0be521513cbcab5fa046582cf739dceb5ad6fdc821b25bdf02ceb9795658d39dc3675fbafe20f3954b639d9679ef82678a6e956d92101982d9a23bc6c9bef02328a669dc0b60bdd7562e7195589cbc484bcb545c81cf37dfa271f8644ee74257f7903b285e1dad9e81917890836c1355539dd5e4bfdd0bc962fc964ff123b1ddf7851c4c2b28bddd62158b65be5386c27022be9aaf385754e665d24498ba360ddc7c118f50b03af6fdee7b86e8581d7a2fa6c9c2677579be190ba489242bac11c9ee2e432dd13defc1b548c89c2fbc76ca69aaeafe526789cbb5740c5b49c9328715db2a8766fbdd247a4b3bd306c21af3f6f48632018ab1b559725c92eb033132e6fb9db23d0f92e6f89912ee3bdf99e44fbafc86d95ecd82ed9c67c4a5e3f1c8f55e435d79b6a61cc0be2ebd5fc95d39b099d6c9cb83)))))))
(br 190
(br 156
(br 135
(pk 8 24 0x57bab9c02b99c277d2e25ccc33b65ba6d9ec86bb20b146b734294ba884ff36e98782359df30a35160597c975b01e9b05fa7b7519d7aa93656ddcb7935e71584ab74c971bd496e2d4e21f542ffbe3ae29cfd4d917ddf37c6b02c4dd9c9365ddc68d0d7670524552cb65e57f567929cd470d51544028d5f98f9ed2ef7d82e7b155990625f2ddba8e2b985919d7db2ddea5c9b8618b05a97517c6ebf53b6ccaf1ac6cb6ee23d364b9cc284abf7)
(br 123
(pk 7 19 0x2a6649ac5b315b874c4de18d9951c67148be2d038c353c11579b24de48e91bdf1d75156531d9b5e87f2c85b453464527e4d1c45f7537d7aca3920b660b03a7e323358b9d2e9acb6b25c3324c0382f2275b154d90dd47a771f8161fa38e6bc974dc9)
(pk 9 36 0x5de192b3ab4d2e351b25eb4a68e4ba9afd9f4488ceb53291760fa2d963902c8e41513bf1e1069cd0e41cc7a694804eb51535f89c7e6afd7a758a54e5d9214dd49d930b8c18cd0d9ef44e842b1191362b986c371d6d98f3bd2b58af47ae3b6066522d7ebdf718e6bd1a8b22ce24db153b0dd7e7732ea66ce79b2af5499e198ddc638a99673840e1665704c1af0ac6983e70cc225f04c26b1156335c6bf795ea98d68d30b06d65895e2b926c19a8d446f6b3c9a710dd4c6b57ca7b3065af1677589c675fec92735118e2396cd4de51afd511967aec4decb2a2abd6b797ea893582c7c55543accf2b868ba709aca36c11ebca8eca2af49770a9936d688c3712b3484a05ecaf5463d4e5b4222f66bda97cd5b2272a5e658cba6c6514e4526cdcce72a9ed17c9c2bf1f42adb49ac562b9ddfa5b5bb2db1f0bbb663f1639e3d94b467ec84a8f7e8b6f5c68d7be67a2dc68d7be54baad900ca85f3f02d4f562b48b8fd9655790bdf46b04b655b31ddc5239527b53ad6bdea039d9cb2e55cdf168cd340b1da88c7ef2ba3ad3492a65245f52571e1cb08c38661992a4d942a771ac897d9533579b52b10946536ba476aef6804c2ea55791d)))
(br 216
(pk 0 0 0x0)
(br 164
(br 180
(pk 8 21 0x29cf6209ad9cc85f66e9b107dc7ddbd86e294dbaa563f65a17f8e3da48525f1246b67329ecdde38d833939bbdc5081d381657c3f966fd1fb4b57208e42fa48f65c8b9b5407f2cedaaf23d23e35abef15d3924d1bdb0bc2e42f2e5d609bdc723f339a38be198be85e05bad76849eabaa8b52f76590323db0bdf524177b01f67efee89125376d52b975a179ee4105902496aeeac8cf7474d9520390ad24f375a34be17d0852a3b2148922df7b6150bf1b744d2ce492f87f4486cb27b13aea6d7a6f926a3142fada46175d8b134be1b7b9c88203c524f597)
(pk 9 30 0x22cb97c263fd4a6d1e27352974d89c0229198be363047fa93dbaa174789d463d1465d14d1a17ae61994885d489bbf64176cb91c27a91ede881594cfe046d9bc50db3b9702de6f2efd4cbc2fbbcd45a59c7d09f65730c89bc8a417e5c548b7a17cf47e4747bcc4e6c94a2ddef3348a1b23ea4426089c365f97b769b2ee4beac0046647d4c59a37909a9c852f479dc7b6c24ded16322fbbc715c7d0a3f5cc0b25e69576ceea74100fe5ec6723ae627778672e54a6c47b6492dc78fc1b25d6e2cbe128163d8cd1e5cec9b2515cd5b2b9352e3b464a92c936daf582ea0465c9ec0b7e953065e60bba9ddc88435755eae6335b17284ee468d89a3fda09f18c106e6a8a14714797ce4979edb63a0979a3291a88cf05d47449f91df827e68d94df3bbda4102d1a1539f7))
(br 172
(pk 9 26 0x16f8cd1a16590396c4ae98a7645aea9de2c67348b61c8095745618065359d9d488f7548ea73461b718b6d80636615456ea8b91ad4ee3393dc4612639d9678b39688e7eea8826b619aa9c0bca2decde8498e764f605a9ec4b62cf9fd5ed3bc29972a8e2cf53198b5d51fcee72ca5d62b2a8be129a323a3c7f6c0b0d46d163217239a5fa7b5365390d929b64719792df57edcc111db2396e3e2de4b762e7d924cb54e01a2b8d76329c839a6d96577863aeed85f1b00dd4668f3dcbc15652f96702d8659754ee3973bcfbe1520ae6738d9ce5a63e59cb2c300d16e339d54d2477be8a7b6112f2f92fcb1a29d2679cbd4dce7be778af94e46a660185a67b5e32db0872a71c50b17c1cb67e20a5eee06f2c691ae7c3f705f9719a2a2c0e176cf3aac2597b8a5737399906d9bec90cfc9b3477be29e5ec46ed209a37bec96a48fb25b3b91b13)
(br 76
(pk 0 0 0x0)
(br 184
(pk 9 33 0x4599514e51a6119dbd8be5481782774d410997e2737d15d5164feb992c672ec9411dac1408be0e6e68de45109b39966c11ca0a28be3f47bc92576693bec8937b9d617349247e058af4e421d6796cd95523b8cc28d1ac958be9b0ce3c8e8d4bde6e31ae0dc7cb8fdf9a4c11d2111cd6c42fcb839b897a0d399ef70ea5e8a6146b8dde9baa679a9145ab4ed9b57449245c9366af60f94c27d512fa72904ddc772fe5fee458752f323da386b953e485aa6cea76cd1247b67a6730d6f41ff57a91626f704ddc8e5529f24f43361357d49ed35a5d030746a1ac722fd88ee6dd3bda8d3b955347981cf1dcf38662641304b7a9d91632f5b09bdc82492e42069dc7c5f09bf4ee45cb3e2c172eb0bb3992cad6a42ea77e0bacc174718362e3f70ae4d49678e4d625e49d55fb24cc77432e6108c3db39998c2d25991ca633db2f681745697aec82771eda98f954d18a6afb66b32997cb10ea2e9c8e7a23a5d9e322f9ec82a735996f6d9b8611e99a3cd19244b8b0ac3b9a7312c42e62b66d5cd2ad479ec63a52c42622e3ccd022fa3e3b93462f92e267b53e4c2f)
(pk 9 31 0x1265e00cfe3acccbdd54285d44529723e51c4c7c0b5d114bea90e8fcea8dd394e570e47ebae315c3b3631fcf0be816a49302c2f94a6b8c362af9e2b8e43a54ca97ec8bbe79c09484525bb31f5ead62fd3b9c0b130e42fefef99cbc171b1686ecb75514a925d4e5f46a9884a4332742c8e469affb83837b2a20d6365bb31f53b23984bbcf3dd979c338bfe400f3ee866cf02c1be76cb2c8eba422ff54d897468059600e6b04846b7bbccbe851c59ee70dc0e724091dd57b433f74bb9d0aa22929f3ef473ec86b42268b6a12623cd1f9350c290a14f559e42bda70d46c52e753b522a923535891a3c2b23e4ac4714c2f53bacce675aed11f42b4ad9642f36731ebc7199dc8398cbf1c92e315fd28cfaa4ae9c3591f666aebb698af9d5a76ae7ba3df57e01702f303908ab284c421bd926f39042924c59768d9f1d34546b53bdce4f71ccbe5ed8139a16984139a5de789b9fce5359c0b2da891cb3a6c1ccff7c6713994ba33d901ea76b69b17c0bf25b3f06f8c49c683685099a34da99848e5dfb934b63f35739269b19fb8e836026ca6d6b2186e327b99d750a548fdfa9a17f2af42782095b213425b13467286fdd148e9b0bfe4c1432fc3)))))))
(br 138
(br 163
(pk 6 28 0xeb608d617c16896d56ccdf25b2c7a53cd90486495f85d2553385ed3dbaa47793c90f50d92ea70ffeeef)
(pk 9 31 0x46a5c721ac082e97214daaf0dd2ea5590b52c1133cecd889ff77fb84475584db2ee757ffb440d8a35fe4e2344d541d3dc3a70a6caaff46ba9ee4e2c7add1c926adb2c1154d6d1564255321d3f0c36d0b82ebb473be4c132fec4cc13ef3be754f3d56e423f13bfdee3b1ee2965ba84ec45a014689c3c80cf86ed4875ef802573de145a794f9993e931f89c7356358b2c704c313989639e589530e6cb9827869aea1d1573a6cc7c7e85fe0cc68b54c3b7f8fd3e1f5161b42f52af9d3627678a9ffa961a6b05021d5503bf777610d4d5a7c82aac99672be85190d8ae9760ac534ee4da55c52ec05c0a25b25f0749a05a6c7e1b89c35f724adc663f0b9be3a0e94baa8a0ef90fde44e3ede9efd57473621b47d450dc5232eb622665420aa12f8c4aa8b00bfe9c1d0164d198b50a128e90b9ebaf34e31658fa5511c9c1c69c5a128c467751fc2d6a47255ab754c1bd1634eab248c9b4360feaa265880827b206e320bff755c69c62ef5bdafb2c7a75924574942e1fc8e270ea88a4b209ae875736a466b16099154ba6db23f4225e9d626a13609036ae6d172a2eacb1e95f7b56e92b64be1dc162d00ac5b21bb05041736c5af))
(br 164
(pk 0 0 0x0)
(br 198
(br 172
(br 135
(pk 7 25 0x39d8684b2aa77263e57cb3a2ad65db8c57ccc33414290567782c0459f7c59bf95b621296cae2a94ed8b98b1673c592ec35d3ff03b2135ac4ef292151d168a129696d7f216c45a5915dfabd3db0c6661c6909e39ecad473a6fdfa2fbdca9619ac6a46aefbc2bbdd6e9cf9d506d0a280ffe5bde8ae47530dc437319cc7dee01a7)
(pk 9 27 0x329162f9aa9a39cfafe59c3b5cc3346952bb3ab622af18a44591eea955fcb1f20d99cf83b32d48677115291f4b2499545700a15d2f6bcafeb7ad23db0bef2d4ac6f4bd5cd6c6786420ed1b44059de0bb8e76d7f9ff2323e9ed7ab889d6b2a4851a33e739c9f8bf7c8f45e782af39df956e73d3b6738391c2b7a2b87dddfa350b290af4c672ddb836a929cd96d55711f8c96f2bf4337a479f7be8a693d9c86642c69ca722fba92665afca688f9c1dbfa3435ab6f4ea6671959f0534cfcb123b2c0b5ba98aeb989c3a693d92d6b73a3466cf2df722c3b56ba4b27b58926453f239c28f07d866aea8e69c1ecfccadc5d8535a05bbc9d4cbd5fa2d62b8f909dd47e37738aef70df107cbdc8fa73e7382ce167b521f5094d7e7233def2502da91c8d642a765b1cade926cfc4e47f51de29ea990af6f6cea84eaa2ba2cc7cbb6917e5fc94b303a9d7d75190a63d6ed5c4f6cd28a5fff))
(pk 9 29 0x338b6a473aae799f6d1f7f02c3a397b8bf352d4648be71763a2933e2a3cd48ae5fbf86ccf139aff168d4b3efee72a39c759eee18d394e9f6797f5517cef82117dfa9826cf6a4aa677f02c5a1ac04cf850d78219d390344ee8f1387a8e1b0eaa47b8e22b87f151def135ee5ce19732fe6b5c4c7d340b2aad63e86cbf8e8a9ddcec377a124a6b86f7e6c523a3384aebee5913952e95d5acf3d50b94ddb6517c81750e27f1649925bd18f854beb89dc0e843f2d0cc841b9a2621ff109c80ee5839ecf70f9dd4d9426cf1caf503ce1b9214e302c10e2182d464522b9a416a7ee3a2c8855dcd73dac5ac3af22f86d7173bdd7d5b5db286b68c5ddc70ec0ac24b6f3db54565207aa664297f454954d5b6b60b1f1acd96b2a6f41d9515ac7c2b89a10e29b4ac3fb29a5d542c375ea2ae90ad6548eb1acbe81052d57a436c173ee6432c1f259ba158ce2978ebe8d936135e8be1b5ace3c15b2185c39fb1))
(pk 9 30 0x1820ef64022a473dc5c6dbd2ddad60ec4cf716a925d5bf8267b871b632fd5fceeeab28a57a1309ed76225c2cb954a9618268408d3eb7608d5256b2a464b27bdb039085e5e09a472eb791d250179a35ad7fb17523ecb25b4a1705e1408cf4f719692de5e818b37b50a392e46cadc8f8d6fd0e92f6b2a47e369383b5ef93bd887ba5077dd2f189c24dc5cc2f1b4751faf595b497a49a5b711da5d55aca9b121098774e77dde04d3eb5acbbc8f27619aae6d90776cf3f7caa0ffcdee5a1af5231dc60e126ed4db1dbdf2abdddce3bf81d7758bc8fd751aea2d1b6d6c32a9a688528471aec6db8a35d79c07589262b8fa129dc85a918eb7027629f2aba89d1fce2d3ceca9c04a93dc09bba3476f32ed04c235c7755ac256c8b9539896236a37de5f567b8f7b134ba8e426da149a76492098ed1eb75f8dac321fd2c65e2e4248bbc7755b348cb7b20bacc6b2cdc766c8994f6e855d2fd2e5cefbbf2646b657a55367bd932a4ef8da06b01ab15cef2d209ee6db269a8d2acb89c00427566b6cae6e74d64cc7c728542c1538a9dffc53fb8fdce42a22e5a96c982f34695462436a57485ced95aefdfe5489c47133beef81)))))))
(br 156
(br 178
(br 164
(br 118
(pk 8 28 0x6a89755aba8ae8232760a168d71b3cd62974fc53c5ff0ac95d6548a96f8ff23e417e2bca4a6a0e7fcd9ab902d6d8eb0bf14a445b3722aed3c846b7bd08ad190bbee09a8a4811db796d25ea3cdbbab57d997d78ef65ba147d2de34ddaf12ec11a0cefbdab63204a443778bf56f17cdf372d5d8683468ccd75091fe6a9b21af44e7fc0c51d7e4bef53ffaab66f99e811d0ddb30a5ec6a46a6db84e94d286e1d197fafa2fa77dd25f1f81d7b14be8fd6cdcd11d644d2aa524ba772bd419a8cb8cd9f208c92193f0893a4a54a6cf259b61ff2531cf08bfcbb0468d5bdb33d87464a51f364929734180485d728562a922726b544af4bb40ef244cf1d0895cf64d81207a43733cca349b825b17c11cd9e757ef)
(br 98
(pk 5 19 0xe8ccbe31098aa169b14c527f02d6f5d5b0dc09dcdffd524bbd8297)
(br 123
(pk 4 10 0xe17b43fb3c8283608be70cbcd02c7aea3f)
(br 114
(pk 6 21 0x5e8d1e0dd03bdacede5fe23e44af8df9709351d65f0a5758ce296b4934a33baa653615d143a32227e25c26d85f5b2922824f647c82d99245fd9)
(br 127
(pk 6 15 0x19fcb2b05fea2429a1af5426f24153db1336703bc839ba43f95f294eec8264eadbcf2e9351123eff4d9bed94d20bd8be3f)
(pk 9 32 0xb66ccd2a80545c6774edb13427d52cc08273641832ed1acf7f84e9b2ec268d7eb66433ab2e81b993483d967a6c7444db57c11d941a9d025cffdd2411fc1dea41a063fc4b972ed97aa8d1a89ae875522b8811df2c118220b066c497c1d7b084b29a1650948ae09838049a3a8d618a953adb0ca870c8c139bfe7fdeb3c1e89e0f55ab80be44e89a68064db647de6a240de4af94acfba2f9901197d497dd8f56b2a5abbf7aae920b284ded538aec117ede3f194525189976895cc675bdd4df13814ee5516b643ac11fb3d7a099d4a5d22a2737caad95eff8672e3fd659e3f229b084ca24afb04c1cf134c69c9a638afdc72695cbd0b5d6baea4b223f08857959dfcec9aced3709e342a77ca746bac52ba31ce2b376ae3937194929ec442baf12ae82b3673fc3237db3d9ba25d64dc9b27325b3b5bcef927398eb44adea72497b9d94a60abe59bce6e1b3a952c425700efd4233866f8621490cf02a78308b04fcbebbe42d7a296e81d12cecd9ca7b78ae3f5cff273358266ccd3673d1a660b455d6c11470225ff97b6f18286461acafa481f25dd0c537972fc5))))))
(br 169
(br 133
(pk 4 10 0xeab21293702cbb14805c799ac53677)
(pk 9 38 0xf574181cd04955732c8aeb7c294f3d7e08db5133e99c49b9ee0492f3976fd205ce2c6da0c022b8fab99dde2095d8df16aad0b2ca0c12b1038d7c641e7f9081ebe535cf6b103e5fa8f271445d925cf0a115913db3db7e3e9d525a6fd5acf6da67e491e113d3f14d75b48fcd8769867b679b5351325f724b140489cf6f7518597089ababc8253647dee30c5323ab68dab22db70eb1ea7514bdb384c233711193b8eada9a2d3bce167c79dd62a730894570b66cea224e2caaeb5bc47e4df70fe1fbabcbd9eeeb0644616a4abf7ea5cf6dabaf255d6e3f1385bce2bc4936278a5239e4a093aa65926d47a5d6f82176b2012ae1295493418ae2dcf376ae39a577e3d0b127aa6d7e976499e49b71df049c1955dfcf5c753ea9079d866871fc42926b9b843fa5ceacdb3bb79067e3460b20c1c68d369b9edda0ec43f67bd844b314cf2eed643939d414f559e758e192afc75db8aa498b4ee56ed2abe5398058296fb39add761e3da34ba9db45648664ecec3f2b937588552c9576483e07589372ec7d532dd927d5daa5bdac857b6d11e49110a60ed91fe25bb2a8e16a9296c5205a5dd502f649ed14b64791275ae6802fcd88234b9e6dc2481c1d9))
(br 173
(pk 9 28 0x17136b9c42c7d4eb72ec43151a5904e68eada6640e7801ff71a6b9cdaea5dc79370c6dba656f37d251682284494799b91fde46d391ebb18ebaa6b796266134e827345a9297db21947cd8497509b163cc25f5d42ad600c0a747b417389226648f9bcec128a467e419cbfb8844dba77636a12ef50e3ff15eeef3dddef61b6ecdb243bb6cc372f9ec86dc2299c0bfcc2b7f909c52d94d5baebaf546786e2921992ed6f209ed25530529a4d8ab7ffaedda9aa4aa26b0fffc4236e110897e0423364959fd48a7d08dd738292233468fae7f27726ecc787765f3fd129732d7caa19c5215fa4dccf2176dfc90ffe0124cd63cff3239c3fc69985ba09642517c7a478cb72a5d19cb9ce73964678d091e59c81ae691964675d46bcc645f0df7bb71ecd268996fee9b09)
(br 171
(br 118
(pk 7 24 0x175c6bd2e9450b14baddeea9eccb644ad991f48c52ef0be64554dd53da4a44d45e992aaded9baaa6ea4e195f7c43336451108949a90a6c4e639d75f0abf5be138cdac112f89ffc3f2d0cf39d42a32cf22b7533da5a0899ba0724aef6fdb)
(pk 9 27 0x19d84d936b4954d6c4e4d26998a9a3469096c879c29928fab125f6473992eafca4c57e91b9d4d74aaab1c286d852d9b7c9711929cf1ab38b22c89ac59d84aff6c9aa9d26212ffda3d24d354e149ed1aa755afa65252b8810cf559c079ab64452567b2a9dac7f99c91680e32b9db8ef335d15e6faa0532e9284b5fcb99baa9bd817ee2f89b7fdbb644e2fadb573f2be04ed6a66f88b25023f5e92e4e9b21c9baac7d7030cd4ed9213038d662a6425f17d77d354a01d74be89928813f1fa5738c880f919a1988c464d1152857618e2e35dcec8566b2aaacbe15cfab584c2724902529741342625f559865209839027e75b59909c5932cec96359371f5b2ab09ce2495d48c2ce279ad9edbb5ad7a19130beb594cb99dbbc922303cd8939a969b84b5aadc6bd6ca34aa19337212ce294b24457c64972e02cfeaf999c413e7165922aef875cbd3677b545ccaf9984f35751a1e8995536295ac293f64d3c50be751115210be650b40c52f466d617c16850fe6dd52239287fb2538987fee97c1))
(pk 9 31 0x1c782f34d95d52ef205905ed0176e9d5b7195730cb564c1551481c53a312d49a35ed429c2b5962abe797ca508493c7ce23c5f24cd52e9b19c123c612d3853a83158d2085ec7c6b6a9c7ed41a5f9c05a942af2df0914eb745c13dbaa8f37c52e72b814bda2a65b3534da116b245f22e0bca0d4e26111733097c8a9b63e8546889ec098f29edc6704a55b149f8a5249735387d5bac9f8847e643ef38922630f794e0b0c3ce8a499c259ea8b21274e9253b08176210d89732d1560b9ce10729d0404f180b01212ed9e2d46b04b9cd92b118a117945754cc7ff822cf17c825513b9d3a2a0133d570e3de47df564931c3b548514a99044e9d6d53f126fc05e26e3fa6d2eb1d90298f5900ad954934d8aafd2edaa1fd1aef9747e2e686dbb97eea2229305ed06320b3250714b252e0bf72d824eacbb05739a33)))))
(br 186
(br 172
(pk 9 35 0x4d8aead2c8acfa0fdc36495ad7447270ac6a8baa2cec882d92ca0c7123f91692505024fc2b9e7be0872eea729c88826452549369f46814522cf92392464a953898120ddeec11488b648e38cfa9cad131502b3fa80592554e1589263f26c24ee4a74daa454b1f1487e7d138e1d9ff2f4b75913bfc54c2928b25222328400955e4633e19ba17b8a95f16a9d9e58ff9045977337ea82525172a2b1f5f72715976b8ececeaacc82856a592e10edd80bcb8ffdd805e022d1895fd901b92a0d4fd516b0888c71391be26ba3f7f8719f0dc59a719470c2e182b29d5252861ff0984ae327c04e11c655309c4e119bac574167f9f49f38cc508c31188426e359223364e2548fa52aec2c82defc18012c9c5e2ca82b5c56ea2552a5252b9792ec5ae30dc937bbb884bbcf10b6e71de9fa9eb44f8aa223475975207b21ba5d4eff295c20de4a53a4952bf14d3b61a56f4eb62acbb6aa34260fbdaff30a4a60b56c94a34828fc853e7725f)
(br 190
(pk 6 22 0xbd1360902408daa4d52e9b1f89cc1012da6c5582120dc68b2727e8fa892904f35022a3d5c7c572fa1169dd4e5d95f7bb3b)
(br 198
(pk 5 24 0x21484815517d73151c84c528d2a59d8c42fcd3844393008167c7d609dcefb58b73ffea7)
(br 167
(pk 9 25 0x4a7104b26a685008cded8c51a7faaf544b3f2bded9459132e697472bca90095c08809c26fdb198142654d68e1c1012548a5c625738aeb9ad8061fcb9808cdb542931494b3c38aa5f2d85db9ca536ba8d97648be4bb48fcb75b795ea24b6d5711e9d5ea2fa5d34921200bedb24b6e117c92260e56e130e173b6075335754ba6c1fdefaa44c94d5fc9417daabe2ae509aafdb210e2a6f11484de40a9b732a97669472d92c84522167c38241f3c8284c555ea6faa756c7025d7a41fd25ef3aa5567ba5de71042b20fbabdf00956dcb9747e55473ab3d2eb71f8a44699535a5b10bd59b2a8dec85b5b96615c245e5622badcea849675fc494a57cb7f7754b8f237251f9041b5b964f3251e97a92ba8a908e3d57b2a45f07f2a45f1f9a764f76ccd0fc1fc2634d91c535fa597b9a43715031236e14f7552c6bc8457468fd1cf773909559ed91f9528dad81)
(pk 9 30 0x1dcb74ba4aa30209f908bc6e9712cf51d7aa33091277379813349b3921c0df55365f995ba101f290e023bbb9676216cab7bcc9aa893daa653da9a4ac94b8a436552a524892a413ed065920a3f8fffc815c55a2d0889a68e5a9b2073b8c94226ba8e3675f5d96b2261c5740964a531f2f8821cc290fdfee189089de3a9806daa137ad01385343f8fed82f824a515cafc28b97bb2816b655b1205ee04cda716ba76cba8059a4213494894717e1dee073aa72ca05ac4aab654d91f87f797b59d8c8bef700ae8cc722ab5976a7cf3aae8ba3fcd204048e8d17249038b4aa3f127fe75416c11c805e012b21315267aa165be362c9eb849a5b548fd75d4653659012941308ffa38b3250c85713292de3466e8d2e3898f4d5362719718a4b38ae5480bfaaff6a41602b28aeea552c80c593acbe09964a9022465226095ba6d2546bd902b6bd2ced4825d5363f138be9746adccc5e8bea2126f95227354d8a4929291ce45bf547e54a4b82841fe9cc17fe785f209c2771f4b21300a4a57dfe549547205b073baf10a09d95b16f6426847bcec556b3b9559e39e7)))))
(br 190
(br 165
(br 151
(pk 8 28 0x35775189846aa6df649a4f6b584c6412271f91d820cd8bc8676c93594b84465d4e13be49a1c19b5757188a5d5e3f2c8b6d97c5b2fc7962475d138e2ef0db25d54b9a9c277d1e2216e7b1f33ccf339a79b995e543323a0c48beeab3cb6bb2ca4640cd2ca1676d7eca59ba48c4cf635a616b1f2bed62b92e4e17e296d751c13998eeed8bfd46a6bfc96cfc8a77e1c5d8335db523151b6593ac515cb68e115f93d8fd233ac3c787f93b20999e7aee4d294ee598d)
(br 145
(pk 7 25 0xbe672e2fbcb248e9b1392bbbb23647bea0ef37be52b245f6a3598fa1cd9c1176ef893b986e19f38d9af290cc534e0be6a22877576592c109bc8ca9dfbde6c8e85fab054cf3c1397c5abf1c48f96582cb0dc6b53a1d9241117551a47738cbf43b34d92ed34375119154684e5f53b9dfacf8f)
(pk 9 29 0x8f1cbaa2b94a49d5b6a8392a31008cd821238905734d148754abdf332be2d008bb499d41383aef291fe624d8f91eb21391e2fa291d366a77d2bb88c5649aa8bbb98ba4b9c92663e5f2c8b5d521ae6479a1726aa762d22e55fbc70d9036cd4c93291661c29535d8fc72b8f91c41a657c5dd897e625cd66010fca71e294d2d2c40616504ee49e4677ca62fae6395d138a69d9a85d8c5601151955c9680fef849b53890358e0d93d3b3323ca633b523a5cd4a98ce44225a20a23f30668295b4a376772bf0da3e2ca2308c2d6f8927a19a5e882b34375e2c8880c24e5d2b37cd45a1b53295186ad48a534819991d2cfe63e315ae605f6c2d1e3caede494ec9b5ea2152f88a1d9257d92d8a4ea8f16cbb518b4b291c468700d4443355f9254ca4ea9e83a8e14e494e5d1435b63d7546ce52a68a3331ff3b212f648e1bb2a5d0e8b3429124b71ebf2386c03794534a9ec86e4422293235f39dc23d765af7cc7c2d3f5d654d112aa1c57038db3be9bb25485e70b7c8c805839e578d457092cb9e3421ae85f4d91c5a49aed95b34b8932e7769ec8665437539dded13)))
(br 169
(pk 9 34 0x2683fcf4db525a63e8584b0a4d006612d19138aa1612c46597beab048723f6489c8e320c0dbf0b6cab98f9dd9e84aa4b8a6c4212acf559dc717bed5025e59eab4d8a8ca29de17885db2ec65b54ee871da42272ae5978f38f729eac13c976b124c4ef7dc6612c81faa324302754e4ee754a97725820e6d99ed6b3cfb9a47e30ceeb26f8ab9d35e2cb755fa0e69bc6d98284d5d51c3f1ccd8d273867d699cf6c84b734243abcea7752be5d966d91f71bf582095ad24c35b094a4f1d6efcf314f4004b36e6a889cdf3468a36ed4ecbb4bbaa6c7e3df738f6eaf558bb923959fcd4f8ac773de3f5d4d889572be011aabe28bb87207043be49bccb2d18f582092be55d363f19eae1380fc89a0329009d4a9e098ac113aa47a625f525214c38039b6ceaa241238a6a1d9364a3d3647455d8369b6f9c9028aea294d3be77257caba89348968931ca0449b85d4ab86fe4c54932af1e3f110ee6046b1e1b4b83e55dd42abb4560805363f333bd030e5bb126811142f3da5de6f100d8255c7ec7d356b15f3f6453bcf14abcee2a2d138933466ea9)
(br 172
(pk 8 31 0xee5997337b6a28a291dc912aef1d930b8cb67e6ce790a532cfb22a5a176723f7187db31dc6e16f5415f095a92d2cbdf209557a273d91cd28bb31e1a9775131f6579888045c96ef647d367df20985c6b15d0dda82d6a764b3860e4b3b2b10580239a7055390be9359350dd0a17cfdb2229b47bc4eeea91f04010fc0257ded7becb9e35a9deec1ea67bdcae0e556341ce7804ee8a2ae9254ba9aa3586708fc0b528523b96d542523cefb20a6daedef9c8ea9cb081cdb85cf0a7ab051bce0add1b2c1559716a9d869b19113505b4ed836a528b679ded2f7dc24b6358885a8d9716781984d9e09b3921b94aa713)
(pk 9 29 0x1ef86daa1771a0b7b48e55d347e4d591c8b263f83faf10bf9445c18d02db547137d445a290a58217e286ce2b17238871336d52c8e4a902d42760f5059606daa55cd197d445aea0119dac81023c11e89d442fe57554983362a7aa4714604fc81b651023e2b0462716cd28c0b1c5b54d4c69bb65d6d3617cc8f5d424fd20668b7da7eb6a8a42fdd0dbc74086e8d2a5d5b342b573dbbd9609228a4eed1a3882574d4f68937db35ef54292a57a11149917d966a52bab536d362e993da389a1125041760160a88265293d526e289c82d5c0dae66fa14822d9a9b75149b389dde0597c1245218049302ca904baa296906c52f6d9838408d0ae6852f804431b35822a68af4b1b69b97052275d7be8d608715d97d6d0aef65816608b2b7345b2e88dd5360df96cc1b7bd4811afa273f02bcd2fa6c332cdb1be4989c2f910daf5d5752908f96cc08da9093cbdc784eb68fb2609769b1c8abda5b1763626290ddeee377))))
(br 138
(br 175
(pk 5 17 0xce695bbc8a5fe79c170a6a1faadaa2d51f8be6ceb12dd5f)
(br 172
(pk 8 28 0x7f82bc5e05a2c3a2d196d1089b9d822a09ef4268d17d546e7dd6c70b522ac12e40179ad5f11a0b17ded6a56617da961a6cafaddeed209a2bb8afd89048e0947d008b40efd351d9f7fb2bc426497dd7abf3d8fc822b93f1a27005622d2d89a3523472f51b8220adcd8bf2924602b4732059d4dbd557315c45b35b2fb096d71f1f9b4d2494badc9ba991c15d82f28d3b93bb520b678fd4dc2f72be412945f85)
(br 198
(pk 7 24 0x14f0abf09a0505edaa8b20658bdb575f43881d35cc294e619d15833291fdb57aa8a27faa7b4535886348a5f05ca2cfa947082c35c3819bbeda291c523b8d6711d2c4ae2f85cea4efbf3bc870c2f8990f829b1dfe48454140ea4685ea6ca4b6a4575fdbdceef215de4b00b28d65c9efde4a166da7dd6cec62ff)
(pk 9 30 0xff70bda68e29c50a2ba15295f6096c7485ea83d1d14a6e0982852ee214f71d7509d3afd2e02f00d885290887da47af778f4b36734383a430a4babebf537559d8b965ac825ffc547d346a72edef95f5cc26a558d78435eeac3afc3a8b028fe53c083844de25bb24baace57c4373008ae2a1fd02a75fc69ed9285f55c7d24a5c5a775389d0af2b7528aa0ad16cecaa0117257c3fad815ee1dd489ba7417bc72a80454574bafc928a6182e4c53d88a9b504a70fe291728ae7099e6051a36a11623fcfad9628aa72f85cf554562047d61a9c03150aeabda678fee73129d04cc7b9483a388b402e37be662a5387f8526e4117c818d6a44fd787502b15b9b509d517d6f24b530e0ff7e1b50a66012be6cfed09733b7250b6a7588ae8deaaddb5dcea8c9245f7badc52d4a7c852e8185f4cd62b7356527ca57e8d1515d0e2779677d51fbdc5f8927f05fe0b))))
(br 194
(br 172
(pk 9 30 0xd4c15b81a9c8222f348d937daa57cee4d1bd8246257dee5dbdf459b59e92a35c21ec0acfc36949dfda531ff51c2641cc70adfab925d9b25964fcbadcb98bd09a9c6b85ed27d85d471112eb52a804daa26e58eb7846c94b8c2aab9b84c338a106b57ec4b98dc6a5aa73bb9c56289f53b84ee72013a9169c2c249909a30d809a77b30caaa615a73bb48da6469d5c7e97ef16b2a41c75f97388cbe17f4a1ba9c1b9fc564adc12775b0247297b7812d2d5d24221b09b256c17cabc9642bee771fadac42661a70cadd0304a5c1bf3e45eda7faa5ed6f5b17cc245e615fadc94d484fb4391533e135b1fafc9261a1049c2370266fbdeae57db90a4b171a6c645257e151a7f93976b730d65e5ee0936855627746bddfe2d8bc0b3d8db30cadc6bd7e86e1dc962c2cb5bd74d1db249a56e8a1b3d8c9c438c4609e18bb44622f1d6e32972173af5b4e117be6367c855b5e9c245edcbc7778e27e2e8fe15eeea70a28a4274e038934945e5d8ca9d3e539fb0cd51a7754d68126d967fdeebd29cc52e31f426772b98ae00b46d4a34b6b7c3350faf6b68b34e0096d681f634625d9a4aaf7eb5c24695adaee0b)
(br 198
(pk 6 23 0x60909457621b33267f439c56c99375d21928aea60960981bf472e3192becb3acd67b34884ef8b4d18aeb9a34547f9f649dc6201)
(br 164
(pk 8 27 0xa8b5914ce9caf9a316bdacf6d06f86159715f1fc819f008ff272e734d259cba073122f393462bc5512f9146e0fe7e3531473ed0b270c54d8a48865358b902d44be271c8cc02cb1b38e14f6b625c7f092e9649371a353609428a4fd32bd19d6c4c939a4a11754e4d1365a6e29a3415a2c550a2e4038241081f6bda352ec122a17725cf6eda47a40bacf60929edcd18ae41372497b48a1fc6d822e6c4693dacf1b588fc4eb6cb60aa4f22a0e508db052eb725)
(pk 8 33 0x6c447f5a5729a8abe926396080bcf6b0509c565399d63c745fb57da491a60614a73415a29c67117d1a452cbdf313dfd48e74d824b35a822aec3c115669cec33e85fcf589990ab6ee4d61aa48568c212a420ac4b15c0ceedaa3e9891a372099b6638bc764c391492367c36093e84af8e4d63078c1ed8965b46d8764c3726e8d3b9522d4d058bb1996302223918964aa855b1d39d8d68ae41346b98ab9e3f9826d5208bedae767951b4840b30c7f1661ceeb6c1ff0c8be2be66b9a68b51a2acf60c58bb6184ca93b9eddd890809ed06ccda92be68d0569a3723fa346dcf3b86bc324a1c5c95201778a8163160dac2912cb7bac5235ae66fafb6e0d787156c818b1b4823887f2c950d2db0e42b4620416572d612d482e46b6d1e8c6b42e457a6ff6495201a7))))
(br 164
(pk 0 0 0x0)
(br 200
(pk 7 40 0x14f55b517bdf6099b64eedf76690d9036e8dbe9527bbb905c9ea2f26e77cb33bb4bc292c175a5507b52edabf215c734a351782db35c7dc0cafac4cf0d4c3de739e7c1dc87417de57d356ea67769f70871050c3dea71e2deb5de3f8974299a09ec6cfaa053dc390b4e8a4764b3b1ac62cf)
(br 198
(br 172
(pk 9 25 0x39d1be426058fc8eff5512dd7dc0175656ef3aa7bc966c8d09c50b69c412729e3c2a395d451f80395d4851e7393a356b016264115426f4098daa42ce515165083e05ba866f3e13abe29cd84b66d5d1e5f1268f2c4b4894e644ff54a4e717b1a7726f8be54ae2290e8365a859f167c16597b444408e266b73dc4c7d92851f56b172e3703427b9c85f125c1f7115684c160b5552622e3e9da88477948ee563259f04a2dfe35212d0ee45b3f0a2167c251682c459502f11d04b7bfd523f0ee44a41459165b1e20908087d708ee55f0cdcef410eddb8191c224175412bb4dd26a57c4e2be59bd15f381ade595d92882727764758c28370fb1f5a2d21e7123928376f5897c7f8b508df7725d84a4100a4c048beb34f6cff1547a4a38b9c12134f80f1a42f72b85f3fca42bd890b24ff3f5ac2faa459a21b138eade990497ad48e3ce99e629a824b98db248e261a4be0927ef50561ba9c7e5e967072982469dc8767d445721f127c9fff3043a572c807dc71d88b6d96d7e852a8b5efb05e21d2b9514527d651a435d5ac4e0921e7c3)
(br 208
(pk 0 0 0x0)
(br 232
(pk 0 0 0x0)
(br 124
(pk 0 0 0x0)
(br 214
(pk 7 24 0x720a1d1360a6a2fa1e15956caf80a423917c265a02aa45219fbbfc0558963d52ceb98cb294c676cb8c0904af9e3bc56555c72cd6f471d55bd733672be6929bf0ce2859d4d37621c8eaa454b8191dee413ad7f0e798f2c4bf3e106156f6d52a499fd6d0ed49df17d1657fbc558d0e23ab59b3a29098f8d655b13d9a35eae6d481db60545d6b28be57dde4b46b0d6457)
(br 192
(pk 8 39 0x7a2dc946421ea9c0eb45f3d38184a6e82b6cc820eabea7304412be7a8e1dad212cc81b573bb74b665489c122f8c876ed86cb2be6ce473593e7e48c4dc6452691fb7282b208d6f65bd0a0b0751f5cfe1e91cea9afc719d89867547502f1cbb55a5c89bc1792c05a4a2be6b384d2425b04d823f33138bea973a3402b8523bac589dd1a2fdc738aefc2ccf8d73de0486b32273b8e2551f965ce2a015fa07fc2ecce28b19f73c58676b0bb4b93be7b452be693bb046b98f)
(br 202
(pk 7 23 0x1836f24ec64a1c42942d8bc7258816a0dc29647e272a49b9c36f2c4f4d222091d7484fa13b9b65d955d604c7d714daf5956b1ac0e39f2a22bbbc9b861300997051a2d3bf54431e19ff)
(br 88
(pk 7 23 0x2ba9ee3a271e2b85320ec50162c052a756c452756d9983a6b22f28ae6b19afa4b65af5731f4b5c9c2ef478b90286b55590551d332d06a6702358b4262977468338515aa63ba8aca73267f5c792a28a4cce2b6a4745535af4330546f382f874cd0804569a4d1af5aad629211f8be57da91b39ac9f475fa2a3f0cc3ff)
(br 226
(pk 8 25 0xb23a07208e2548fd362fbdc360376f7564a9aaaca1c4a917d94b29a0286ca596c13aa64dfc30a508aac18b154b2d49c0fda2a42708e257eda9c1374778e40db9853d5bc8f8ae548d6be83b4e538d9057e429521b7ba8ac82bfd990aaf88fab8be1456d5d6391d363a2bbf7aa1b5e8676f2fa8fafe4b622b79c72224f898ae2a9a3f0ae0a9d162c9380a5f3ab6c35cea40542b8e23866d9d7596d9824afa9c81b575fd8d303340df5d444b2134179377fd15c516c74523895222b59bea7028245f45218f)
(br 52
(pk 7 29 0x6a05621eabce189cb29a32ea7ba6e09dc849f472c6d93e26568c91e045500f09650fa8502b7f397681d47408055f0cf6b8514e1504ca4f948d9031e1c84d44ee228138c1b130513aa461cfffa3416a6b9d1e053bb2bfc2638604370a0120444122bbfd34022adf46c58d2c34797c569b93673df56fa29e1954cb5a417b976a72ed2bfdebf)
(pk 9 28 0x6e55a275b7fba40a42ea95a4247918be4f90df573f80a2b508aec12a4122f8ccf8423a555aca909bfd740a2f89c1232303cb342dcd1d7f8c825824dce2b5d53b295f6e7c5639cafdb048be728b01d4702b3f1964b962de6ce40c715adfb255f4ee4e2b2cc3b7602f53b5774b2cafb66361253bc2f0dd6f739b3c1587f7d8a7b30c13f55e445b93b91acaf8dcac82605e4da71274477241553dc1b9ab58ab04262cf39571650f8ac61cf95f53b9d37fc477727e2c811de99f88e42c3ca3dc15ce2a8b32e7ce4f6366b2ba61aacf5a3bfde8947aa592a47e27014be0e81436d22a950ce260e914d3aa649f296514e7736b14c5877fbcdbb80a1d2aa7d9677811dd08550209755d998d18d724946c1f417af412d295f206cb206b447a6d5c24b3e9a1bf15dbc15475d2cbe77033b91f48257cbb53a2f3315485df384eaf78754cc257915238e846e8fc72ca295ea6c5a1321771b956ff8bd9f48c72a63f512588bbceea9b60a829021d14f39088b1d02bcbbc7c288eea9d5214568d961b17cf6a73)))))))))))
(br 172
(pk 7 22 0x171073aa1913024670ded0e9d50ac852970996826f2d442da04bda4e223da2d0e825e46b2aac95f009525d88752772e33bffed85285f707ef20734af57e52975ba4a49bdc59b65b549efec812e1b64358b6da7f0b5545db15b0ebdf71857e157654805be36b8d62467c2b8b254e08a69f64bb2aea2f6ac45a597be92897596d4d9b31e8d023f2271fadca9609a485f777)
(pk 9 31 0x2a9b56c26f710c687a9f32f27e9493e4f99bd1643a11812b8520ee586e011c66c1d2104a049c2b95f381b769d5b8e555cfe87bf0b309bfe56d92f4ab3e5b9b15dfb2528954ffb64fb695f42cb81d3aa12b34e0ea5ddca76a0a7aa3da537d4178c43d19799f3db0a349b7bc6dca47e5b52f71b485fb36e6ca3e428a5d464a96a595ef8e5e56f1e966432a44e8195bbc52bd35757651a690884bdc29351316e29d93e9ee1d2a7047b4f5951ac132ec93f6e093bbdf0cb7bf75852421d5bbdcee810984616fc7d90089dfabd2a505e8177a14628251288fdfada8d191e96ebd35192927d52365b44d7e9221c0a7643e770ce8481a2f658eeefacada40cf8c443793cfeeade86f6dfa54b040efb8a56f215f5d54386f364f9b63cd3251b23a42775389c44853af556e297ba4a32da360388ee734950abd4db6852fd11420946b04493244bac5fdb42a6c928d60888c826de5c9f34bc7608a805b21b439dc809cb8fdb5ee9f0dbdf2ab05b278eee41b691664a01ce63f597e3db8cbf1d04a2b8d27d525f5b222f1ca946a4b02a7b133))))))))))
(br 151
(br 164
(br 182
(br 113
(pk 9 25 0x3f60a0cd43a048b9ec662a1fc59fe7b8a3aa13b59656dfa2a8421137f9b5163f0f72a746df79a3fe2a4a69df8a870fe830f5ecea5ca148fbbc829d7bc2f06d6b8aa2fbc0ec1ea904eecb378a1d0b8ce446b804aa5942f9a0591cf71d4ef91247f6f14265daef208c42e47c019d6a56e514761b04d5d156e5db0bcc1d70f7c876e935e63c239eb053a8b790eb52b7479f62d95237eba582b722fa9168e4596e627b608cf52239f4d4bbd24b6131fc3305b8cc14587f9a51ff34a18df534eb0c60ac77f6a94e7b1424cd1523ec30e9a37fb8d6fae4d1e816d4bbc05afa8e826b96edbef6f35f1d41c7fd511f2bdc443f919446775845243dba8a3ddb9345ec46d138ec58faf236e55e88916d4e0974636ec311f16546d2ca17b857fcba139d2747d0596e6d6762a0588cd30485fe9d24877c49a36aca085ce6a4dc6708c50aa23890bdded3467190c1ad61dd701674e0d893aca5f62a3de260e1bda425f474ef493dbbd48f68fbdcce2322866d2862ebe93462e4230abd0491f440b0dc8b7523229b5348f9b927f02c375e88fdd6be9181ede42a8eae453d146e88a2a49fe9aced0605b521f5df42a066af3aef7b917e4be04e1dfea9)
(br 127
(pk 7 22 0x2c8b74334beb73b8046608cd6fae635b78ac5bc445db90bcc683a9a2e3f6f6f19bce08436e8bff1775d04d4f789b6cf468daef20238577b53d8764a2dc3ce8ead38673a7b17dd23fb13c9383a6bee3047a41459a328d47c8fd9562770e8a81c853af717)
(pk 9 30 0x5d1fe0aea2d0b35d5ed4e9d3a90fd3a83ea9fa8fe4373688fee5e83837b79fe85735b2486abdc111fa27b36710f55acb260bafb803b2455178a2c7d53b755c61a473536de6dc8b0dc8edf2a420715b2ef2146bdcdaff4ead93b6e5f075dd4e8cf045f3dedc9449459ea5eba967238fa7ed4a2c1a77c12a4daf68beb71e3642fc59dc0eb68d837b91c9cb8a2cda18eb778a1797d757c91ddf6ce9e31d5b4b28335c17e8ee5aedfee239e96c05fbc94f7273dc8e2e09db4278b796bc51d0f7d4d5de334945d3523fed0ce11b2c95dbbbd3a0ebaa676cb7177c98c5152e90bd3a662a4e3cdd45172db04eeb10eba44eeab723fb8d5b2ea6faf46ed832179727762ab5bdc8fba42e7b495241704edc1ca9175d274cd8acb4e8b90b5614ce60b22c9417ef2f8bb4428b9b6ff5d7e975e6dc2fc51503bacbef5239e56e8abdea935fe4e42c945ba3ef1ca37b111f917d145c24b55bef09d14b98b9440e1713bcf79e474e9c13bd76b52b777c4754c791)))
(br 178
(br 118
(pk 7 16 0x16e6a9ad51f367b89768553a0c24bd6cf92a70423d422a295fb42d4bed82e79216d91e329e29259af6bbee315d454e5480f1a833ddf422307c9523f138bebb79b8ded5b68c60ba66a2adade47d44b26400e0ada89ed325b45e33b9528dff09c856c92f5b6a172cbaf919455bd456ea71d)
(pk 9 34 0x1e4b2d92a45f224b0bbc4866a596beca8d7fba4110e9e8df7bcbaf422eb74f7a7ded1072e133495899df29ccc2fb05240b21049bd908baf52324b28be641ddf4af463b069ede7fb047a2289469522fbcd1011f94eaf4fc4ef9111bb48c923b562759eecbb4dca8833e46b1dab981c54a937ceb1f8cc847b2249512465f835bee9ee7bea116cbfc0ea36c5d17cc151421d112becee9cea2ea6b0576b8decef8164b1465c1c23f773b2bf7a199f1f96f4ba4b65abdb9e4d5cdc8f5abaaeb0492ef9293ab885f4f66af5c6ef24a0ca266eb781c77c9575e6276c1d5d8d6c4f2b279ea5ee5046dff9fe2e098b3345d9abdf251b7992c4efec93a1eba56449eaeb7924eed906a4aeb824d3c993f1c6d7d94886ecf4d552b7066131a3cdc69d37ca9b375b11495e3cb83a1e9103b8c7e324fd5088743714a59ba5ed3ba97a66a24249039e4644d9413ff0683a7e2df6f1a79272e8c88cb9ff250b3d881522b2eace42ff22384ffa7321512a4a40e693fe453cd494aedaa3cd4e43360cff68c3fa28d2fc5))
(br 186
(pk 9 29 0x5c92f0729cc05e68db54eb1ea9c8e2aff1a83fc941fdd5332068938aca2b738ac451da90588f7415c161fd74eb0baa4f711831f8008d8b880913554a34122369edc3254a39d4344d01754ba5effb609836097f8af6ca924c94112270a36a76a4126971a5ceb331fa108fed0fe171c492b71a912c4b9384a942cf9128284362a3e864161985e978352b1f8d6d8ebb988e6fb4a232bed488e32442623de866dc334e971be271f4b3ae657d119042ef68fd6e0d9ec688e2bc95b40fe0922832c976a70cc644ca97f8867c7e274b9051af779ef03d1b0ba89a8a922856e334d238fcbd7720a4af779c10975d8c96c644ef76ae8920aca5e3f0cb4add82daf254a4a1fd0647cec9a115b7daf892bb78837facb169abcc43feba48db451bb6e7f9b634b7f690681869970badfdd6dd5e443252c67cbe4fa5ef70419ff22aeb7a7bf6b37c1a5d04bee121072fee92a204a111c4c32f2b8b8d2f1f57a2e41b094bae6d4a9ccce32467b4b995d38e4a8d23a7d525d2ca149c8523a7edc831a65d3e5f05)
(br 190
(pk 9 25 0x13d48cbcc4426366a78c54de91cca7e6091e689d6cbb7926fb9a92a4cc9734a3d0ef159a346a8ac7a17172f697c822146924644207103695b248cc979097c4271103059a919aeda71726a50419a775548a9236f48eb6106346d0bc332a4881233e3935ee5f234119a5f1797234e32fb04a92da49a47af6bc90441f768c8d17c8d8a413fb108a5c3a8d7bf78a2b4bb5235baa7b173624dd94dda8d346469f9c2ef24d35ed8b1c78223844cad8acd06e34c11316dd44d64af9dcbc976f7458cc830a2162ddc2d150ac29c24dd732c90a9308ae7c619a0af4f691e6fa5e2c8e7687585c8f16a2f686d1f1712f824d48ff23d872a4852a52ea2590ba29746c54a4e092f155c582a2795dc689226352a90ce268417d257bee0a794b88b8f352146c92422497c0b289f885032e76f52353163f79b125e179a90763d83de172d48988eb9c69e4df1eb2a8ac5c8aac57482474b801c1499d5248947ba86d731e97d1a058fc26bb10b1e275e8beb6ca422ecfe1c23c28b40e495cc59b60dcb83684f30dbc481b57468232f16ef2165a1c7a172fbaa4284eb6a3468171e3f9a05d749b1668e5c1a2d5e81c85ef9a50ec151478fc2647107cc5d9)
(pk 9 36 0x2dc6d32f738412ea8520b8de6b9a5ea221ffb7304c983ee2c4c976c106bdc2185496d1a488f67a191a6f4118b594efa345f16a8b9be750baa46d8ba70be7e7bf782fab8f63f89c663490b0ddea28b3dc8d368dbbde6332c7046d8b0d68227a710eaf2e0847f7b928337bf2213c82fee3f9b67c5cd823acf66b778fcb5fb804647da72162d3e276ae92952dddc2a65cf2f627d90c92542210d1d9b98832bada85af4d2ef92e8b15be87f51248845da526e763fe5c2fb25f2e87b4e75aed2dc5f3f0fd256c96704bd7b0fc877b54e664e1fa7fc836337700ac33217b723f34d39eda51e85c936314970d92ceb1edb3fcba45326adaf31107d6d8e6f1c5ca2c8a63a4ad7d962d0d8ba84022d138cc28e217e346d7706dbe5e90b6e9b3e13bd9523be0bc92b60a179b5960d0d90beda69e5df0ba4a4affcb7bd2d90a3692798a34a060c704fcc1548f64fb21acd65937c86639976ff126d96f573cb7fbcff60a89dcee5e6f28b098f)))))
(br 180
(br 167
(pk 9 30 0xf22fbdc4eed53285e35b572485c975285fd720602c288fbda5617efc8b6e6bdbd4cb671fb8dc22abe7e95ca9473d94aa6d702f228be54a35eebf816e9534ea9cc3473a548be52b480b07ad1cef541214a657a8d21797c71354b9521a345f92ce8d2954ec9238a5c5f09276dc3d177ae66ef72dde51a2fe78f622bd5bbdf1f86e38a5c32da8d2a45e99f717d048a0be6ee5c655f276d92f11f6e4851c6a474b8ca2b488e8745e15d0417ed275c60d618062cb3faa3f21dd532ea00cb36c2feae67eb95229f9928a516c7eaf82467ab6e2ce01dbc826b8826401c950aeab76cbd86485209640b2a85d2f3aa63f2a51c4b97cafbc90466e9291c7f147f10a5f7aa69452beb6411f52f6190816f1d9cfda3580636718f73d32654774bc5d50c90a46d96ee8376b11e994cfd1436c2b695e3b2db87fb254d684d855b9656c031fb8f5d1465ee1b34ab48e4965c5c8e847428e88257349edd51f8850ff907564856b0d2eaf9092dd694d7447f37a3aabd592f412ca57da545c28ccc86492dbbf17be6288275db88592e78b63d494d7aaad193cbd9a59ef720b4abf5ba28d986b7a98160905cc5e9348b7b8a4b0a9d2f88ea961)
(br 163
(pk 8 25 0x5c6e26e4be03c0323865d56cf5abbccb217df72da8b6090fee0abfba4c68e39a8346bddd4035bb576732ae674507f0a51fc6b9a110a97e0cea9e9afd683ff49ec6d4ec13cb9241201a98c8f48eb77bade50035956add0424cbcd9d60afd6f79b87f75407b72aeca7b75218b79aea8f42ebf6be65148ea7603ef42cdb2397685d2e7b92bc8d78af26bd158d64bf552525d030386b2e505e5f46cbb5d217d06ada656a3e7482cf2548b9195b17d71117bf8e4517c5902c0faee97585f2a5828d048b8eeb5c4130adee8708db32f92e23f914d60591fa701657d2e2fb6aae22e43f86e74cc3217cb3c55b86cf6eaab50622996a4360d353ba9a355275928651c56c95066db619ca36ac8a55698fb5cf6a6b736bae0a1)
(br 165
(pk 7 24 0x3d70a4522a38360c6b1c56432542a9215d90cb69c66d2f88e32bb6cca4753f20bfeb56db94a494076dbda69f1e9db56bdadaace6b5ae9b4ee554696cbf2e2297cd645125b74deb6112f06ad19d1ccd2caea94fd68d15138483517cb9f5f4906b68d3f3d86d2e4c9eb53f2154d771cf59eb678bed4819fe0c3f8d647d1b4e1b54c25f46c2b0b93d1b33)
(pk 9 27 0x1ae5392ebf8aea86517d6198549582da5b132d8d87e42e34b9a957655b04bdf017ee02c4dce9b6e0068505908fd2e5486e8e8d268cdcd18af977aef5e788e36faf64f71fc1b2a44e13218339debf21c48584697aa6723ef719afd4ed866a605b9d0be4f27e7b65c4eb7193c723e8e8a30833a15d1ec8ba993f20b9f925f73274c1105a3c2a28f6667a25692db195f85d5a55caf8448e01bf42edf1fbc9e5ed6e8a9719c48c224aef0a331fb263f9714d83144fc1ea3fbba54c4e1b5d0494ca7ef6cb6d76f80b975b8c99930af4cf5f7205866e4ec618567eb7a4a3d8df90c84efcbdc3692a5c7b3599ac8f70c913d7529ede85647cd274d6afd1525534badd2417299eade14cffdc03455b9b5a92be2257174fc2ea65bf77e88912493d3dcae5db7dc4a3ab9a96fb3c3e965a91919f074e1fdedda8adee059983db0bcb9333dc97d60456d0b360d962cb461982d5a0b9f259f59e7df01a5cb6885838900b6d3d65c8389b0782795bb33dae2e2ec366d4d4b86646d602c978349d91d4e81729d2f9d5d70b9130b9573223b7c55fd0dc25c06da19ae858217c149a32a9071bdf73dddc12f22c976d93f1b53ad72714b9e61ff))))
(br 178
(br 196
(pk 9 33 0x5d1eeda612a4c866d845d4c2c147302c7eb5ade171d51919d73cf2aad6059e467a825823f138122e1099799a191153139da7a5b2ecd0389dbe14ed9c54d46d90c19ec07a1c1a555ac4e276799585c12c10dc70f53c991de43d5190dc0e45a822115d10f4c83e17eab8dd4f6c15accfa63f7ea49d47573cb287b612816ad3694ed7b2790ed9a5c5e69825e3512497136a1ed9d440fce7886eb233c8339b710928b3ccc78e72ccd21346496c8a279046a2ee5fa176092fbdab985ed5d8f3b94ed68594c1cb6120d0f7ac943277d3794d138ed1ade3925ebee3a0eb65e462ca2bbda1b8fc6426e3209841205b720cbe8d4e879d92261038163f212db68cdc17e3c81b572aa4aaf96d96b447bd7de326102a56eb231c645be7953d29d704324212191b866dffc23e69113a67737aa358f1da5ed30ab91b634a12538f57c8fd92da1f3c0945caeb7f93ce5088dcea82f7a4d8f19d6cc99e8f0887a124d8f2bea6b7965e3e4575d5accffd0dd964a718c8247afd69524a902f7abaf35b309f843f9cf2a4375bea3a6d8cd68d48f32da0b87b5bee23c84897c6db79f)
(br 68
(pk 0 0 0x0)
(br 114
(pk 4 11 0xc8be2bab59e0530ae85fc32b4fc921d)
(br 188
(pk 9 33 0x77cd92a0fc87730e01803e6a6e7075735fa9bc5601cd24a8eca9cb2ca07069e4fc9a12751391f6d026f4f5f19b33a048afdad9466e0d1c47e1bab5c68228bbe49ae79e27356aef697eead308a8a3e0194d34aa05bdbe47420f3c0323e7ae9a8ad5a3a7594a058c4f5957a752b9591c24795f18bbe756fdeb87092e900d93ef7ad07c647a087aefa736674ef6c265b327ebf701d41dbd978e13208dcaf544eeb9a9d07ef2e1d3e506ca13597b9d5cf71a746d8a414b992a415efd735b0ddee874e825de5f075c654b3c5f099b5eb53a0c151a20c2f8b8fbc6bcc7f5e92514cab32e2cf1914f4ea228d0ef9137c87492ca8d7b9bb08a11e62b29d59d4686f0e106342441a2cd17d5226912291582506b7904225f22f97b993dcf736a1c65c67abd418bf6cb79aba81d12272a50e497b506a71947cf20e21d139de6b52c8c93552ea8d458f9787568bf44ef5b6a34a91f8be328f2f5068f8a0f477c91a267aded468be549dd079e5b47a2a7f64194b95ab67147b691f78e421b825067196475df38d2ef68299e7b2a47e0913b8d3405f236ba62a3426f787c3)
(pk 9 30 0xda62050fe0743a354dee42834bd44440b5d30b05fead2e93baa4bcb9cff925c242f9f9de6afd4fb3cff4f828be4d6d2c806cac1797ba899174da4992a8a9db16db59e42baff1b4beea984a902a5e228379609e6873da3582e9091f9e4a9337a2f5252a493978f4549111f14be24d24ff248be8f04a4a5946a13ce525e035110e18922619cf07f56a3f65747e117551412492a4374b85f32198f56b2cf88a641aa6192fafd952509b688ffd7fb0c0ed7cbb799be6a6d00bfe4ff99be4bdd350dd065f00cffa20d23d0654938db1a4f84b0422264f9d28a2fdea9d9e2bb051a83f256c9415d7e7b548be5d9bef32ca3403537535165065e99f22297db4f212103326afd23fc80654939367d259784f94f2a22f9f9ac124d72f1eb3d44b20726a4a22a22717db432f225ef4d6776cf17cd67c49ff757afdc5c9f1fa3d28fdc7ea66abf6537c2627063de8aebf1efee582cf206d5fc8f31f250df8f211eb2a8b3c26f71f9b63432a91727d4edbd6d947cc986b64dc633e5d52eb605a0ce3610b2d96d556dc70466100c922232b685ee98721f0515eb1d)))))
(br 182
(br 159
(pk 8 35 0x190c97e62dad93b9168e548649c07093afb8db9eb77929db0c57aa6593ce0ab41254a4acee3c591900c570cc59848b9a21ec89c178f0cabec10a8499e2209f26cdbc296e3bc2a5617a8eb24118b682c3d38d08ae1bb0412cf79e723c12b98b723c2bca2ccb04337e410511714ee9aa65bbf02c8fa92fd1f3cadb3b7dcc5b5268cb7677ce108bb96c060b89ab5ee2dde7af59385789a9a6715a9d98fb0caa072173816439dda92a54ed86bea56c1d90cb68fd7fde22cc8efdf9dd8233816074d2f765e56c4eefc9)
(br 186
(pk 0 0 0x0)
(br 157
(pk 8 27 0x321d5eb55df201c745d925499e5f0cc7df74941d1f628d416789f87d2ce8bd2542b2593157bf19ee4e648fd1e8e0090b7316806611f4572cb8d2523db3047f6e5c433c14110a3f1d24dc68aba5489d9eee066d42e8a472aea39ec1d93044c85951a9a2dd68d9fddde4943b52c15d5f9936ef109e29a80624c14c15b8f26a3c828509bf5a9608fcccb6ba2bb8c1f0bbf4b2c16551648fd16562eea4c40b9ea6b52858cd943f658a42495b84e035d5b2dd13219451f56ef68b94950aa6f74aca2825f6d)
(br 169
(br 124
(pk 6 25 0x40d44df75476a2d6f6dc61bbf582f2795da55cf30bcc1f108733b607ef2d82c7b925a926b732173c9f89c7985f145b9fa38333bb6a1c0aea5b0d30a1)
(pk 9 30 0x51aad38f755b2f1c0e0d0dcda14e0cea91336766136afe2e6d81616e9c464e67a9f5299f90624ea4c8f1cb93be5158fe3205dbc23da817a959b9769a300f39a28e98f33e29b57f3464532a24205e940ff4c6d2e54e7b1b49caac17e8249232f28745187be1781fd14126d333094c9c5c806491f8177e16e9ce11983535ac123f2a89cda8e66102c6d2e4f4384c9d3419df6a4aa668f23f39a4619c24f1d1f1b49c715f91b5e6294efd0fed0b9935f9c236d35fc6432a7210463b4efae2f3113d6091ebfcf0488b15f6d7b69b6a87f37c0324bc9557e328733ddf346a7694ef6ca72ff4f5205c5e0fde62f19846dbafb8ef94f5205a9cda87364b945a17db96c6d08869abdf5ccaa6100e7aecec17ead619f90ccc7caa9333c91f79e45c1b1e0902c28f7b5d482e7e6a49c0301f3da6619c7806d9844788bcdcf139b266d0d212467e13b7cea2eb5b041260aaa0cb60960bbb8cb7e6983f326a11b7ee3cecade6d30b046405fb98212e3b78533ded38ad4ecc7c8b0d33f64cf8bd825529bbafd6b3dbf45d8519f90b8333e835828bd6b0b9b7dc338b2521465a2e142ebebabaa6f9fa2bcae9091f9eb747))
(pk 9 31 0x4888b95694c9e3d9426928a35bd44ea9129cce2b65494c7c5c9a904a89a95cc62597729cce2b29b1fef6cfe51ea1175a766db617451751eda8a641347790a3230acabb6c3f9672cba8df171380785cbe04e68e4798a8822bca3880f8a04a0e179e6de36dfc2aef9edf1cd2a3e4d3da73bc2ea62a5399c56a7663e6d3bafaad23e8a7e17c1ab6337e0b893a92ead60d17d62b31fcf2de53293851c79df1721ba4abf85e68cf656a50ae142fe419cc9f91f455fc382e09889ea8b647e43994f7c87a4923e79d4926a33df87f0bcdf33e4a0b8897d4c2f8687eee00213d52397e327e429c45f0f757494bfd95f4636c173cd367ab56cf6998f2da3de4648ea7d4c5e08c38340e2a24ab5b40371b284cd48134403099d50dda92dd8d69b649fc8b28130e1732536db02483ca2fb3da94d3a8be442fc3990c9f96c1a536aea87f43bbcf63141df8334e3e80419a75951530fe8742b5fd968f8a4790e02596ca154fc998498cb8c96010cc79576519c85315175514853e90a11885095b0090524858bdd3a5438fd0bc85d95fdb8d5142e5bea750b9af91b44cbf771391c49b7c9)))))
(br 157
(pk 0 0 0x0)
(br 198
(pk 8 42 0x3c96b9d16d739f73a8b575695c6cb7f16b3d5ad486d7a13852b5049b925388b31467b9fcc6952275a56f6a4be3ab6fbc9f2a3aa26ad6f717e14f4d33e4156a2b524dbf0be3315d7e8a1d8b778a86db549b8e2549122c9c02615b559eef2feaab5967d564afc9baf471275a8be8a412a4c99eee0e83b770422c385ce2fc9be438e84da58520a34a922a9a9da92f9933b7f1390a36ef069dc14c9b71ceba1b8cad6c98ae4741aa29fd179372a4823c8c904b254cf91f6e51a0cc2c5a9c6b3bb05a9470570e8cfbad6bd2d8489dd49b8e2548be8aa25fe34361321f05deb70711b7f5b424730b98bcd19dca96090b3d4e9d5280a338301dbf824b36a564f30a27193cde9524f97cbffba883b060ebb83b82ef5b9f9cffe8f)
(br 119
(pk 7 27 0x3b96df6a0caf87f6ca362ae3e36b464ba0d12828706adae394d254b80c19a4c869c5bb1265ecf4954c84da9f0574a153b7f042a51fc5ff2de0b7789d3fe1c1452c598f81c7e41a7764cb1255f8ace8cc921b879f274164f81642d95380c8aa7552e9152f7f6d22d3a01bdd450e8502c341fedda4ff4fb6545d20d5b36eae8f)
(br 118
(pk 0 0 0x0)
(br 186
(br 190
(pk 2 1 0x11a0b)
(br 159
(pk 7 20 0x2a7c89f64ee4ad1704f5ada5bef5f97a56ecea44bdb5df2a8b3b5468f249a5b6d10838acb682ca929582e112fc91889c44025985c54a1f68ee3f80759795b2a58257c9201498127554bdcdf534944ef297239b414a232e321925e238b2c375f8248462f2b75b609f9347e05806d495f00a5e54b043f4259d380a00a1cf)
(pk 9 30 0xe16d73bdcccef9370b40b413dbe4859dafec1165a4eaab6342e669e5d5c90f5828e106e3babc96649028b836ea9a8351a090e1bf8b27b4b30e7b414eefaa7573cbde7f25ecb99264f56dc353d0679ebf806e10f7cb4a1edf9d726d90e02f7cd1b6a8cdc638bbc840acf36b286e0deab25ee97928b236a98b3e7dacfb585999113df24325b35167c9e992b6df494337338c6e11f38538de6351c0bdc77dc90ab9af42e8d4b96db51c3133695de822e38cc8519db221b1fec8857f07cdaeacabf0b9654c851552e64bdbffbae86d5eafdfae34b9be45d5494ab6b678daeaaec694cfc23b2b7ad9f2dc8e43a9108030068720814b392605a34575ffc98fb8cb31059e5bb5c4373b946a696f6614221a2085e5cf73f568034738d0f9264db9c6cf333e67aab52771fc73cf91d4d7f3bb52d91dc147ec909a8b05521991ada59a7)))
(pk 8 26 0x27c195907f43a29a55b3e59908db828567917fc85198b3fc9cf3b24bafed92f54a9497c6baa1dcdb71bda68d0ed48d6c9608240b1fa9dee42e7195e9525983067160a458fc0b470d4c5b059eb8e1733da3494efb2a73694f0eb7a2f4737b5f72851d429e8cc927b6a54d15c68325eb2876083a0a413ee5b2f6ade8b16bd4946d8d1262653fb887fca505c3b2e0fa3a83208c4576545990c965d546a9ad91db33e03))))))))))
(br 121
(br 163
(br 153
(br 186
(pk 7 22 0x3c50ebf5cde59457ea8a454b2c9910ffb6478c83416a4121b4acd852757ff24c92f82e664663e536b64b21725afc12652fb57776903749be6946cb92ee3ad20d2ee971ada39ce10726f447290fe14bac47b62ae365c2946ab9f711c4775adafca564c572d72ef1987f4bb52e755d30536d5ebf58e14ac8545c299b2386e23a09965cbd6f8531a58aacbe03)
(pk 9 29 0x45ef6259469a30488197ca7a66a2e6c5ef9625533234c56c9236fe38cbe02048a474598b2bc7a5764c2a52e2a4ae4a4b26ae5f0be6ab1c5c85f37d527b25ebf819e2b20acec5ef968b257c695ea926ed495fed29e99a45a169a8dbdf06c24a7bfa13be212aca92fdccab5e88a1f9e0c2aa1c2f935a9dcb9d9319ae60943dfdefbbd92ab833bfb26d063ae6ef148e3ff6d2c50a365c46ac90a2f251e2be423f86b62eb2695a84aa63ef7ce13dbbd1e2b92cefae6a92aca92a2e687646bce5fd1e5a199ee1c4d592e6712a43bf0ea72ecb1e368ccedb48a11bbd1a589160cccb177258a091b5620d09b4ad7a940da117c6af0762ab32ddc8773d5a72248e82e76cba4ef9b497b7db0be6a2964db2e720cb4a53843fa9c3a08db14a6ceb468be5da169acb85d7e1b0eb5240dabade7b23d888e1b0b9df6a5df0e5885f970dc551a468d875575e03))
(br 118
(pk 8 26 0x2d452fe856f5c73bea602bcd38758fe0b7bececd95be3482b1c758aedaf1c11368b4ee5902ebc82a6e32a65afea9738523a02d1b5a0ed58af8aab14a46097953ff748a6da14910d7151a0926b657be44153bda9b8d92a4b22fbf51b34830ae440b750e94908d917ded14d3116d45336945c70af4e44ef87465d4f2135e779d2f6dc8b21b888b4eec6ed2b3ba0de6ac8a68dd48234712293beef26ebef2a67756825b3fe0a45c16aba45dfe385ddbdb71d0685e9192c4126efb967337283048d691bd867e39d3161f5c14d5b64db163daac522a33217bbeb78b91b)
(br 181
(br 69
(pk 8 21 0x2f88a5f349ed5a1b18e43a2ec8c9137c1abd04edb95aa597df1e917a91d739a88d2b2ce8d58ac448e7b7546b1cdb23abd5c7ef9b2eb6cd91131cd7c3224d26a0ebd292fc577bed957ac53a3acbf557a55ceadb35ccb522c8e9ec8e6cd683a1ada294522f8c9a5d48ebf08bba9a28d6296c432126a6fe5b00f262a6b4548d68a55d2ed4f3b2438adba864beb135f37ef49ba3594ee09d7ff)
(pk 9 23 0xda831ad336406388be4d8ca5c5f2211e319634c75e857cbe55494c2e2f9b94386c031b67469c920653dbd7a06e0edb6483ea1ea5c034729025b35a1ecd33a876cb5def8951cd5ea655c5ad90060075e41c3f55c6699a3497ca4652957cd852d48d871903ea94b57fd091f54a4232eca095b0d8bffe41b647a87198535ec986e3432674a4036a45f530db69ae5301dbcd77fade6fb64dad5d0617469a47a9b25ff6b45b5486d5e830484728be6d4699ef450dbae830dcd4a72fe01b65a945f2e6bcdafc88225f71838b7e58d0a885f14bf7a4693f9902b96357f4e8f57ad915e171ea57ae88d7d4e9a57f0dcbe1a4547054cd7fab48f8bed486bbf22c9b637cf67197dabafc1d019b51a53ff8035fcb9a5178d973ceaffa911bae759a57f925f9239757a23349ec370ec5239492e8d364bf299d45ead3316d955e02c5c1a41ea674cb1a8ab78d897d90989))
(br 83
(br 202
(pk 8 25 0x3df97e35b9d0ea1c44ceec853ce4bd88b55d214ecccadacb1e8da8d1ef542900efc75488a874d99a6cf2ac4da364bafd0313a52974711ede14bbcefbaaa738c89370e8fe29d06d2af6c8a9ab1bb23eb63d43907dee7658b93be75a9465eaeb8592a48a348eb79bebd71d694e12e75a94d23f5a1d2b6fca7e95e9d5b3365288d5bfaab8bdf5891f6a57a88de2834d6ced99d589349d522e31e33a8e4114f9)
(pk 9 40 0xd7368d2a688cee1d5b8b2e697bf7974af4a75a5494c1fd4af247c65971a1146c4829e31b43852f2eaa69b0a7c75b052f61b74a9cb92c976965ce8daf695baea7349e88fa1d7ab60965ab50316fcbacaf5fc5ae95fdbc9d29d361d19534bae6b21fd062d71996da8bc1ece8d9a4a78b5bca9ea8f2eab28c9b94466d9d41e491f0d115365bdf57875dda08c0d37685e88daf97e81912416f94f5735dc25f9e92b25c369c7b41a9defb263419ca46d6f2182e1b6aad754aa01a53af94295904829a6c9f204992c5951cd7648ce88c86775fd4def95595e232ad7548eb1b6156bde8bf0b9b974824654f5c29d5cd25f06ab8981ce85c5f24d768d2761caa04e4c2db985244090d618ae2b6754a7920ca4a51dac9d70075fb229ca57aad0b9a4648e9717db452c5cd))
(br 110
(pk 0 0 0x0)
(br 76
(br 164
(pk 7 20 0x30d94a4292254b67aa4e8fe0cebeae772d49d5877b904a53cc1fc06eaaf42e6e47af21b9a8750ed482417329b7b34679daa35dd5190c91068bef7754c72ca365cd7f21372975474dccd3caae1666a4c2b0e7755883b2059a383)
(br 209
(pk 6 22 0xd5f2bda0ae23b970cd1eba5b54da199be7fdbadd7066821d3b964d382e4117d6d06030d9bb4d19d536c386d419b348a76d05b5219816a5)
(pk 9 34 0xa75f86e1b296aea66a54824ea9935e1c3a75dc767317d6d2e4e9c6050fee19d4d0483be4b8e50769030466f825e674eee1c5a6bd3f54ea9b46c1b417ba9a2ccc2fca57ab6959dc8f7aa1d53a2d3632417be483647f5214f3bd5ab054b8c7a44dabd468d7f1f2a68b336a4d99b25d7a65ab8645eb422653c8dbdded4c399ee29439ef662d99e58d475433b59d6482320a9a9c3f9ddbf516f72341b54cb9997e64f281835f90d8b993ab8bfd225ccc0d9b24594a9274a4671528de3337f9dfea8afc393ba9067d540c14a1cafae62d0ff71db365a9c5c161d535c2370cea461b458d6410cc9aa958ad119be9b5e8248f9768d45bfeb43aaad9d33f217fb5675d51fc2e350d8163d191ad4e47dfe5d9be1717fa4adf76aed4853931268c1b23fe486cd47a6d1b45d4cb8f9d8621183f82c87d4867c614d5ab67516e742f0eb489d530db2ccdced48b51655c6b29d581668dabb6617528daf25d8be2d14b8c4bd6a0a6c0b7f8c9ed0e68ede5f94e2d4e9af0e8bb8e71e73368523a5286c5f4b9a40605f9753cd0d94e031e857df6ae696d53bb9db277d1a68da943a740b83)))
(pk 8 28 0xe14465f58c56d5799523d14b24f6d3326f414df868467423d504846b5ee36427cad9aed48a50e36756aac033a22a965cd4ab45cb2c52b7b9c02b682f745f514abf6957c717bbdf19b904556d2ae529e6e6c9236febeb522e517a1c627700aad1669a70337d99d21c3141d756bdd7f45e8b1fc2f853acf1cd2a60cd925faac4b1831b01bc68bd949d876a56f2d8d95ad24bfb9ae3f905060b0f4da291d)))))))
(br 159
(br 153
(pk 9 28 0x2748824aaef2981246149bd489b6d1b648bf6d4ed88b1852fd62d49666e47b3ab9b2dd20925956b456b6cb8be7ac36415887f2a94ab7a5eda3c0bac6751cea8466c8e090bb24b302b9d734baec56fae2ecb8c5aa730b52ad6d349a9050cdc06bd478d65517c1a0ddb0074c68d4a474bae605eb52e9b5b1b75285648cce8bff5c515ac982d3b6242a28daa514b62359541a02c6c0ba286db52b017af9be1b9c75a012a837d6b39152ed946e512e0a122d2f4a535f292f62836df22facbd31f327ada95cca8447b3a196a72825635e5cc0dd48258508449706b8c2eb12f7abe6e92a594235e4e94bc91b14856d710d91a1069caafca78a5fa13dcb2612a952251ed419d58ada94b1e712e7d3db3a8f5c42571973421b29c16b173baa476d0854a36c7ec82a36a623caa98c568d17d96ef3855f2ced9162370a756d8651c1b171a3bf21066c4244142bda54a373b0ccefaca6069488bd614ecaf45f5b1b6287d612152fa91b51cb6bd3203ab)
(br 125
(pk 8 28 0x65233625f54a524c3894b528f1f7641a327ce9c5f94b66342aaa2978c79948065a14ebe114dbb846683d37d4ee316f54eed4adec90ded95a8e3dab4b3588b90ad3b26bfb525506a1cee9b14f35bc321d6dae1b9856209068039a1f4aa10ab2bccc87abf4eade7b0897fd4ab95f4506949d511f122b48bf2917e9842f16cb5253bf220f8bef39b26a9e182fd342b25d53aa7a1734e53adb2399417d7588ab912c883561edb327adbe09deba3d86ab3ba35eb3ad3b23f6407bbcead7ca55ce9760bb29923add6b6836407d56b905a94462faadaf9137c5f56257e9d9daacdf42b6c94ad4b4a5db14ca5208c52069d37d945c8f09af1d5d94791d145a8d2a9575a695fb8cc232778b)
(br 118
(pk 8 29 0x453d85cbda73647730a7590c8c42bdd7dfa7ae981b436f1564516af6ca2949ce11d9f2149b4be4461b3ebaf046e7ea12212bc1245d979f5c39cef5a6aa421c53dbf452a626ef58dde42a45ce8b169dd0e822ac8ba9eb292be6cdb48fdfc3dabd56297e9d62faf54fd7867dd841ebeb0595679175da9aea9eed23533676959dc28b5de57c85e20baaca5c617db46d2ed8a111d716bc8a3715757af5166f5cf22229459d606ea50e4259a2b0d84295175222ef4d6ca2dd502cee090bbcb0d0ed23a6aca95bceb10698c76a4b886cee1711f4129718530e8b77d691655d6a386baae9cd184a612c94b145497277dde7b3ad0ae744a162a4058a77907d6af2278dbc231622e29088f53ab7a1ae2fd2ab4d8b93be47779a4f675b9d12bdc30499)
(br 165
(pk 1 0 0x29)
(br 198
(pk 5 21 0xc7d5659cdf3b8ef3684afab41232532fb2905eef255cefa1d6c0b0fab667)
(pk 9 25 0x2cb2ad169ddce055394a299d5319779569d55edb3caa92e2957c29b7eb96c53eb21c24f5ea49d4be482e692f8855b5c7d96731aca51b195ebeab2436973227488024edcc0675698f46d3202b4801bdea4d7872354ed4d597353aacab708b56f1b06d3612558ca5d4eb4918f6529b275936afd55f9a9a60dd5839b2c0d915355f49d5c9f5de91d935fceea73bef7c5f439af6c3bb1f5cdafb9c5f23b5e7401f5ac4b129668df17c5f8bfafd56c3dcb80c2ff191b948eda5b0be44e7ab325cc49a9db452d59dc36b18bc872aa69b592a75b23a9ea41b0d1ae520d3b82ffaceeb9a5f656c8e1b8c852d9ad58aae438492e297e85d15963d4ac8b945f06ba92e45221b5b02d3ba922a385f58993537a09af339df6cd5afd4ac2f7302a14f66f9a48617d165d36d491c346694edfb662f861b5f57b477aeac52db7cb66f816a7649e9afa39494e64fd677c0b5fd3a8d4291d2e9b2193f86e64d48ca1f28320587f25912db6552af008dccd97679597faf9be3e85c9b2a53c532cb862abade3623b5d3abd0d0370a758376ca78a7551cb647151964d157eb7cb92e33ae4575434298d1af155605a75eb2f80c3d6c84c4a1))))))
(br 157
(pk 9 31 0x341d7a872a81b954ed7c46968481ab2b6048e956198efb8770065b57ef80b41d1e3a1a4bc6a9bdf17d7a77236af8c06a5d4e52f21d074df095345172315b8cd4ad81ca5e35e8d04bdaad027d6bf6491c368f34a9a28fcb5af83aee0bbc6f46bbd61b20b8cee12c95fa991fde69aef580f1ad4904d2bf35cc95f6c9b0aa61ebf71d194b9523320b5d6ec436ba46ec83b1e0d8752e69536cc522de8b4e32fbdf2a428133466f7d1e41455cd7a5d80b65c691b95779c58cd4da1c8e19c6a28b133e30cf283a7eba8f17d848f037e5c342a36e734ab43a6a4b4698abf6bebd29792a4b27ba5d1e1334295cd14d249b53b2053de839abf4db8c9a664745611f3fabeeaac5f7beb10538c4bc54d6c81c031ebf5561b73826350869bf295ee4d8a4575dca26efcf74c2f8eb8a45bad7c5bbf34d1d60b16a172e3a6fed853d53dd1cf58e9dea6d70bbd6ba1d352e995fa280cf717ef42a85fdd4dd57be2d3deac8516b44bb491c47f5937ae2929a13befcf5eae1485d17bcc850eabad01c52f64bf557517c4b62a8d6cbf452cb4bac4d2174532cd2c508d89ba653b67e198f6d)
(br 164
(br 143
(pk 8 25 0x29f2aada901bd68758b8c2b95605b528597395cc7a6ca9c9acbeb1e952658d1b0282365e2a18332fb4cad91caec8a670ab2a6cbb6a5620520cac19db4746d47c7ac7562414d12e8d2cad8b45cac52b8345d95eb8c439f51a388978bb247c540b5eb69eb55a346e4ad4e1d052f55252096daf6050b329395e9d695a0ca971ce8b9b660c557a14c6eb83a36aace4df5e97a2ed74d65f726a75d439f709)
(br 127
(pk 7 24 0xf612e2c225a55c67d623765eb0c61e0d7a597b48f8154ed72d66070677f65ed46ade6faf5fa770bbd63d016416c9af1e33217d6775ac858bf235528ccd00f954e7702d740b624591f53ae3af4b356653a5d489501fdc42cd468c8ceca7afdca5392e8a86dee399d1352e4468e6c9d8d196ca1)
(pk 9 34 0x42c883b17aaf4336b2d7941df1209df2e47a3e7505b6805061dcc1cd2da2a0ca9e2b5ce84b8a7aa1db6198a8d4ade2030034eb66e96ae7b2094ad4a3d1452cb8bdea65b5068dab3abae1b821973f5d07ca52ecd556cb48c0a33c57b48b1e44528aba75c9b62d5c41cad620b7bd4e432e5202ce80a45431a5b14f18e48f25c4357153ad5db42125cab5e281506d5d3a6429088e4676cc53d033991eb2db2dafd1540cca0716865b5ed7ac7abd3ad1ecb02ede274a4576537291b525dab6324b6b8399035bd96e908cb8dcd90df15658a6af6b5c0e85a523e2929cf4d4a06b8e05aac5ca153ae977b2c370197c323680dc69abd18e1ba0d1c37fa92cd52e91b665bdebbafd448a4825288916f5ba4828d29764cb8a4ba2f890b3932dd58f0b9ec6c1d2fa2ad585ce51a0a8ebb8da39ef0741425199afcd19dd46dca14ade9723805076b0e4b61b6d6f81d3462b8a9dded5b4d9573be4996bab2ac57a3d7ac0b19f5fdc0ecd77a2cbb199dc8252ad6d75581562e93db8d4e174547a353a419cf9)))
(br 186
(pk 0 0 0x0)
(br 169
(br 143
(pk 9 35 0x8a5964d3685fad4e2bb9c85baf1038d612956538f33153c5dc596b8cf64e3bf82eabb8e53cb1c6528f88fafc8f0eda691775cbbeb01936596a50ae90fc064deb976fd1a6eadd88529b03adbbd74f423ca7d63621fab8de29700c36694264c55736c9656c663f8e300da906e1ca48ef5ba46bf18c72eda974806475d43fe82c85588aafab6c20d8b147531eca52e0fee0fdefd8a5dde7ac168f5d1690b660c755852ebeb5f04b2caa8f7bef75f94f4d735fc2e58c39df16909b5c67b8a4a70b78b26b981cbf998b51ccdb3658a6da852a7b6558f51c41948b5c6421fdafc50a507b236906538db16aca42e6a64f9c294196819dbe79c8ca4970a149e88adb36d7c120ba98386d8bd62ab78a14670a4ddb2c6c6a5f94db2988e7a8a8478ebef35b2382300d2302d061be326c8e5b4dc8cf68b9231b0485b7e36be7f74fb81b9b216528738d0e7a6afb214db2980dd200dd676face4b123cb10b9ffbea9)
(br 133
(pk 6 18 0x5f94a5dd2d4a9a2f20c6cbb0e6ac39e32af55e25521168f556d5d12b79c21fd5a8375cb5391cdf)
(br 127
(pk 7 22 0x569c79d3357b5a94386c67857394ede3aa44367a30aa8dfab039a623d57e90ba5cf6242cb911bb9b3348f75d71905aeba9b28be3da9215a323e987a4442cd8e6419723666ae39dddf214cd56ef39fd62c5ad380a872d2236cc585af59c9d5625d8e511a6b085aeaa9cdf92c439f5bc556d7308cc457ef24da6ea97f7)
(pk 9 26 0x1efa0c9a3d15c3621cd66d56adfde5aab65962aa0b4aa32f21fd2b419850e6060e3260fcfeb12c6df5965d2ab2a1e9077f32d069b1b555e4837be5a2beb0a6ace4859b4ce1ebf345e4253a62bb645575fbeb8a22acc594c8b2cb8a3e873ae455eb8cdbe75c8382e51f5b0e5fc2bebdf92ea6d9ebe4519c66c9166fa97a71d52bc584fec9d735c255feaee8a9489ba67b53888a50fa93d6553bebfa142ecb4d9367a37dae858f23e2aad5d81e3f9fadbecb6bebfa62a42fd6a4f591438f7a4109e94a2f4bf552e2b91d6f4db2d231e8aae2572fdf36a5d2f582c8a55dd4bb6677236f76d176f75337dfa5342011516b9c0e7ae2c0b7be876a452037941987a9e476bd63a81c6718feb446ba36b6711a621169486dea97e33fac6c89195f4f2aa22ebee0b509548f8ce14fb9d6f142a9d11b2f246af1534d2123ebaea8e35f9e5c9a39162bfc1913beb99b42d55791b5033ceba5c40ca483beec80e5578ab5ae11c0b75f5fb8aebaf21b73a5c8bbf094292dab1c6da2d00976e900c9647ceb438f48ecb2aa0cc2f214cd6fdb))))
(pk 8 30 0xf59c8371e7ac5f22470fab9d3864fc52a3eda14f5571cb3a567714fdf16afc7d5cd2e3f2945f23db5696c8599c18668f53aa85f0922453d56ae9b0b96e5cb6efade418d85b733d9a41b25c88a8be12bb0e5c567091d14588161514dda3f551d53f17d8f885098f07e8ff5a39ac5669451998f8a4561c77619dbad0a76c1f7531f5cd1a053be4b7ae0c065883fc2a1cefa941721b0b9d6538abeafe85f5b6abaa7b4788fea20db35224dba80cbfcb91c97ad34b6ec838bd6a76ceff396cf5b57293d715e57300c36695691d2e34a0cb319806a51e63c24ee4ab3485045d51eafd949be7d6e71ac6aaa7ad4a4d05268b8ca5c24d9b12c809d9ab2fdd72f7c65152eda14ccdebca56d62997d757eb9a6b2515d5238d47bd4b2294391bce775b61)))))))
(br 171
(br 106
(br 178
(br 134
(pk 8 28 0x85bc724c5a5b83e3afd1530d6e2a3ed5805c39b2dd3a8442aa19f64f7ca10d8bdde392cf6ea88536fcf7f12ca3403a16ddeb3d95b3fe61bfe98ad8a0af6dbaa7590a1594e39b67bc75377bc4ae5d27ffeae33e5b2dff911ee66ab2c81de68d4dcbc21a3d47ecfe08fdf73ad255375210520f44d449a7c536e78e66cf13366d68a20ad6bd4d468ccf1dedd5429d65afbd14c860e1a5e8232b5b654484df4517)
(pk 9 28 0xcf6dfeead58c34df8e4fe071316cce5e199f2d8cb4646ed53c4e3b77e221ac85d40e1a208b39997c920c882e33d94aeb04b74497bbe718e9e36bb78069d111bf4e42fdddb4fbf41f0e90b36f102bc75d609e36b6cd4faa4bc34b77ed9497bc5adc67194a8ace2bae61d5e88291b2a7375ba34bb4b27b53e032affc9219d10670bdef602f046feae92fb81069fc75d295eb65251672f8537e493ce7cf1faa78f82ff2beb7620536f8cdf1beff78b66b7a25e944a5ffee15e34cf46ba4c9625f123c3c1076ec2b006322e3fd377af751148bed9c9033630ad08cd4e677364cbf05188fa52b045a29f0ca92534efafe55298836268c33daa5f82a697e567cbe3fc62ab038e2f375301efd2f93edf2ed5112eef5136fe34215c8d9efd07d94beea9ec9fe929f07249f10d5913cc0e7b7eba545957f4d24a98ce25b2bf4f774bbe222bd1711aa677d0a6ae85c661a24ac7641a81d35e238e490b290236fa6cfd4d80f21b10b8c87096527565f978b75589a99be14cbc45b36b0ec5))
(br 186
(pk 7 21 0x43d55ea6a4a05af3d96fda2da38ca69a4f73e4fdfd741cbfd7f9b0d56a3400e7d56c1195d132b48253db2a29ead5aeaae2f30990a9dac9b7b9ff44412aa69ab75d10db1c8821a15bf9488473b25ea6c032f8411ca68e2b7ee112f872b6035c49b19470eefded6291ed4fcdd506cbc5b6f8ff14ad6d27ba746b65251b)
(br 110
(pk 6 13 0xb2866dee55d69a5b328b7db2f74d01c8c56f8ed4af6fe2b7dc5cab03abe4a7b9482cb672c95d)
(br 94
(pk 5 20 0x14eab151946b0d2f58b26bfbda5beb574b7132bf64b77a29455fad6c9)
(br 194
(pk 9 34 0xf6ae6437f12caec92ce2d6a59ec12ff622ff2f9a5f2ad378a2a1c25fc32aedc178d0d834bffbb6abbd6b0a563e3a14bfecc2fd7ad93677987569793725e73eebaeaf1cf78d3dc4d925ac2bcbdf72d496b854597a1a0db073b6be4dce3458c8a9dc8bccc84329bd59161b58dd1089956d49659da3454f7856efc325f92d24599d8365f7f5b1edb6b99dd8260f51519a9867695fc2fcbc071cfb857bcf758b0436a2b516d51ad0a5effa992fbf9df4d4129a8c5836f717c34418d0be1b19ba7f898b7a21b4584ed6428d624d9e5133779a320d5b051a2b861db774586b5add2f46c8d16c179853d7251ea51333df5f18ecaba458e52f5d199b9cedd83442261b12f292fa9afe9219bbd4472c1c9b782105d651cc935e2aeeaed2f8733621bf8eb324be2c5459c30b99cd59df19d34928217d370ce158276b054becee3442f2fa68a9df533721342b46a5e492ed1d76e1a1275639c98b4e7bc949b5fcd4b39094e6d49df346fbb64a886d6b588376403d5956ef3b8a93720ad68da76094f2f365ef7f3be4bd0963353ea639ad)
(pk 8 41 0x42b5fdb42d171a685b6eef1d38cfa172a93ef19b2d996511155ebfc5133c31c90a852f10a6e5bec97fc130636b5921b17c168a0d0b135d39df3462bae677202f3859d86deeb62e5252be1d6caad0b5ed5c326fb97797d1a311919bfd9d9372be169d861d5bdb292aada44bd1ab76ca885c16322942963fe8b4fae86c5f57b25ded5d568275b5851ad4d8c849195bbaa9eaca4d246ffa4a2fb657f5d05a2c4cf71910adf9b7b))))))
(br 101
(br 135
(pk 9 35 0x11a854957a44db195f42e9b1ad9dae62d5172caea36b7af4522f94a92d7ac5a9209a92119ac5341a3145feb0bb3d774aa31295967ad08662816bcf5a0833ebdaa4ddf5ed34914a57a92b26d67af0455fb40bbf106fe24dc6389047d5cd2534a345f455b4f9df00cab16198bf0dfac669314b7d2e98e0d969eb5bed53031c40370bedc8544b7b633b3c493d4942e5bea440cbe5da24f48c765a2975efd6efaf149a53bb2197d68a6463a89becb349eb0595f20afef75b6cb25168e558851958a74eb7501893108db3d341b02e148917f59951cbb1abd21706bc42ab649d6a7a91488628850fb1a85162168ceeb14eb3b609056b5e8a54a19bfd396b157abad0c9d38d8675a8d4397e5f028bb6e19b8abdb816c92ce95999df5a7bdb510cc1485d48baca3653db8f667511bf14c40e2ddd2b3bdcc0dc62fe0fac473ab295a4ab2b463eb42ceb293d68f861ecca9bdd6c526f8ad7b45695de75a4aa249535885d92292297d73c365d7)
(br 123
(pk 8 29 0x35f2d753acb792770b8eb558b4cc0e1ccd8cfad341b5b292fe5e0cfd6314d90e724102fda1afa48cc934d1d019a41c6b674f6a94ea414bebc2d7506b04033babc2997a6d39eb75568b3a4a358b4ee32291f41cfac39bf9dd82b134dfa68e8bfef8be8eab58229473d6474dba92433a64d63e7b5b9051a52af45f4ee597a2fb2d0abf8c98fab910a332ae2d78a4ad7f5b2c6224dfcd2474e94a2fa357aabcf17b2f1ca156392f2fa4a476781debca2b5de828514a98bef591c36ea076f83101f6e1c36e92ef3d63a929df4cbf4d290b875ebe5bbf327ac6c652a8be666960cd9e28f863acc3479f)
(br 119
(pk 8 23 0x196487d7a85b2d366967714bf9a4feef0c8155f746774e726b8e244d730ccba5de226fa99ae2937e5f1e5d2bcdf14ba63c164542f1b2bdaebf5d55bbc66b68502c360326a9c44b72f1c62c4bf0452426f9ae44d701afc0b67b5285bfe4d6241676c91f5736ba2836b75ebab5c52ca920cc6c40ca40a8ab7bf116fcce6774cafba2ee18c927821f4bf0decc59b334b7532145c78858b3646c1f719ee40b5e8c97a84e57f197b2b1c82b1652ec5ca2d5657d3afec99ee54dae47d635e28c723f0d562977a14d2a605ad96c886c039f0897beb9d)
(br 189
(pk 0 0 0x0)
(br 115
(pk 9 23 0xadab6babdbe6181eb991e1f4fafea637cb9cf912e6ee14b5e720d9d67e7422add48e9cc7df7cae53e75a98f47144baa778b00f1e35aee9583e759d5b75bc039782e6b53e115280f67a8abd86b7806a6176ad22a6b7ac5869d85cb2b4d9395153a9a1403470f442c3eadd06d6eea9dfb3d5428cfaadf4d3ab0e56c9593ae6b8a4f4a7a64949bd7bf9de33568675677c94ee8bda98f4bc723daa76f80c29c070b7401a399e92d795b963a1d744291b11324e93b0ee316b2d17aad62bfba425ce8d90492a2394fa2d6f53296fc5599a6b65a91dcc40eea9580749b8c5a3ea6c591603aae425203cd9ba5d157bf71816f12a90af5ce725d38e2cc9b39e5329d5a16fe538cc81d697725ae7be6ccac66e3e9b2ee679990911a561b55067d73d4ea02d554d2b18e5357cf723eb3f9ca724ce12ce57ded53658b3fbfc6678a4c9163e9dcb46bfb2495554f5c2918e2ed18eab3b90bad1c93cc9599c65ceb764dd23c6fb521cc2f2de03058673c7a02d76bbcb7c906eea9f88876b8e5c6712abdf0f69aeadefc746062d71bc447bbc825b442d0eadda9188383a0301eba3387eb)
(pk 7 26 0x17321508f58d97b953e9a388b7ea175fbaa75cea8a2990af1b42df2df6433aa8a57f0bd336fae1491d6f2f06c0d2ae2c457a9f9b14a5e4bf5e3ca725035eb6ca4a29c9568e35fbbd93eb1031b32576fd01ec5678d309435e736069e8464a9a6919d44b701b3d5a5d5bf5148e8a5c3))))))
(br 91
(br 134
(pk 8 35 0x38d3685046e97fa7562d29d6691eb5f4d2488a7d7f6cb2bc57e0c7f7fd164a42129ea9dc6ccdcbcb777bd74c07170fdf7498f453d49bb58b5acb8d1a3e814a56bb0c6608f56d955e2a2ff3dfbd2f1250a7595586ff4dbc546dc17072db0d7f02a35a919b050a7585dfa474bd0ba990c8a4668565c79d628f7e302caa171ea757f47967208fac35b07c59719978a2ba8d721eaa77ad3a52758d6ca89dcfc4739)
(br 113
(pk 8 26 0x2250b6a594a5779d60760bc411eab5ceb153f0a582f19792fc90887567c8bdbadb93e035d215a06271e7d36ca2a27e74a48252955e2ba75db174cb2fb5806d2a25bc335f2aa6d3ecac978affdcb708ae9d6c95b2680e7d1a75295396e5ef1510aa5fee5dc3470fa42c34d695deba65b596cc72068978823d57bc8d92172d6c3d7d7ed702affeb0ba8574f6eea89778f57f4bd3e9b2e8b97caf27cfc72e9539af9485f97bd6c330e8c7842d948b253601e8e25e8e976c0e8f349aec97594a21b778847a9ec29f70b89af75bd3e69893d7d5bfff)
(br 183
(pk 7 26 0x49a7cb7afaf6ed0bb2649a95a95323efeea91d56058bb5e850bcea111ffbae1672faa857d61124f644f97cc70fca33a49b134faece173dbaa4734a3f8f0c2cb2cfdaca7006d7c32991fd6bffb9dc2fa7c2beb535fc0b295b27229e2a3db29d329cad67b0bbaa47979fa13157ad1e2ff5)
(pk 9 26 0x19b8f6d8ceb5bf41af145ed98157f17d742ff4a9a4a1775193eb19a7d14032094aab02afe7ae9a766c9d691c8b7131fbda5e14a6c2eea9d5fd3472694bfdca6ef20bdd3a334bd6ee95acf5cd3fc16ba691fea4ff4f87eb285bf5445a42868be0517314a1755a45bd5e760fee631c1f42d7471676778a10dcfa8b2f62d88e7f732d9c4eb4c777aefe3fee6ef4eba732aa2059b05f45238a50a842db61fcface4f884fd15a937cd74f97c1285297d3eea0d435e37efe1f8bc796258a14d64d4d7e695cdd53d96e7d14df7e8a45a0d27cfce42f96ebcba3f14ba41f5fc6601a28b386ba8be39b996e165bc985f9d6bec8b6ffb98729f47f711ce39fb59a91532db7565e7f8df4dc7aebf47e449d76e9f0fe98a47abf5385c9f7f8a5fab75f8e41fea8af3fea0be555f14d969146da38cf3f1c43455fad252e68fee24a3d3ad97548e38ad834532f3dd15254bed6af91))))
(br 202
(pk 0 0 0x0)
(br 86
(br 135
(pk 8 28 0x365eb56a34670393ea6f594924eb42cb78a7aaef1ea4a55a75119d6ea9832545c918292baaf5cda16b5d7925a27b8b8435bd442ba6fd3bdc2ebf28dd545e5bc5bffd67ac14af9d5694ea52ec51bf3ed9a23789240e9a8d4946c2960a38caeb0a2a1ecd924aa4d96ff59146bea4575a12de9b749256faebf35cab49448ceef3ad34159b3dff19dcd10b6b9f8582a1ea945ced63167623d5a17bafac23a155ace1758d795682e068e6294d675b5ee87a5d152feafd601c599)
(br 98
(pk 6 28 0x3ddedf79f45b643a56e1b57348069d0ce5e3b8e7fc4fe2e42f33dc1c393d3043af59081facda28f6fbbfde6ef21c907de2bab5baaca1b)
(br 123
(pk 8 27 0x30c523a8760a88175c710fa826e512ff0d95b3aaf4bc67778e5343fd821d3f9b48c672ace53a9ac9a73ac92007171160d3ab5fe97bc4527a0bc2d7eca85e493ad6f328d3a9be78e46dc1d4ea5e8e446111958a6c66a23a0cb2bc54d7e7e919e9df5e1114b8734c9492dc88de264e41b6f854c342c74a44114a8bbc2e3d206c964cee77d8649ff0fcabbf5d726fb2582bf19a6d955ee7ebeb)
(br 120
(pk 6 17 0x851490b71a953e53c5e1a0682a3d8647ecab48501cd8756f468668f6c8159485118fab79253587eb5d)
(br 163
(pk 5 18 0x19ba9499248e4842ea62bb651ed497edf26d1d821ed6b2403)
(br 125
(pk 9 30 0x450eafcab332ec85d70a444c9bee4c976d75922a94ab41658976f652adaf3e206df6cd4fa8bb17f73165eb4251aac9338ca42cff93b22c12a9dc7d07c3a1e9eda6c100d17ab46b94c52384b1d4565a70523abf00cd722cbeb22a0f5075ff6f9b0cbd6292751caaa2f1ba26c7b9e3043332448f3eb78cea36b1565accc2e33b8ddfeb294f5a090a447c632f19f8f8adf294285de3b66d7c63a237ea885245d5534d3b9379423c623dd47ad6338383a7214832472ec629b40c03589053ed294a55eaad8b27429ff6b9fe8ec1459a56b8d2e6248e88f0a11f1559366631676d4896a50762cea80cff413483b8275ad2e67223ce9148ead479a49288d441c23ea55ad7ca33ec93633860ea6f246bf3eb99c6c345291964ade8b6a582b58751b6e1148b25d473b26c9c70a589df42fac4bab694e3ef0a45c1cca67a29ca6291f9e3396f9255a99af8c7853be35a39abb25d25daea495bbbf523a0f6e6a503b7f23b489bd941468d73d9f1ae3371723ad9a68aafed485c84624155b251a9fbf0ace936422b846ac54d28dff0d)
(pk 8 27 0x4d3cedcf5e5788ce3db3e859d729488fa3a88479f01c726c915fa9a9cdf2ed5d294299f55dbbbe6c03f1a280cd714d68ea8ea949267caa3e8aa14e9b76090351176e633a8b051cca98e4df6cce887fc919ed1d2ed1f455a55ccb2376ab6086b64e32979cdba40a437d66fbc5de820ebbdd235aac83ae172e73e4956a8c797f218d0a23ad702cda9c3dff446494ea7d1b92c3)))))))
(br 182
(pk 9 28 0x1107c39a22def1799f8be3938e3e6c8f4245fe8475cb783f863acdc50b8442fc7ade8aa2c3b738cb7d93be08969b8b6c9240303835e639bf4e88baab70bb5708c7b9c85c5216bdd1865f1fbc41aff30e6c842e45a6de242b66fc7b574ea2948723f5d37c421a8e0938b6797c6724ba92bb70f4a5aeea91c4cc309d69176b0b79bb2fed6ce65dae71f4eb788becf7b70c922de1926b594ba56e55f54d238e57f3a91f7003149df25b6518f43dd5cea8ff158834f11452de2b11efb66c8fe90a229b76f07377835abaed32c7e493acbb6dcc321fd16fd6e885b2ca31506ba8ceef248673fb7ba6fcf777d685cb6ba9b14bc4eed62bf7b910a7394948fbc485faba293dc359391ab45c9d6175fdaf8f51c3ac5b2d5a43361131dafb5774bc5601bbd4452490381b750b2ed494676191dbe5d0df3f9bb589b3f148f5a542d6b3ac8e92afc3fbaf15bc51d)
(pk 8 29 0x92db5bade8d259befd364fc9797e3eac847a4beb4032ae8a9417d4b15d523936b66ca3bf41abaa746a4a97b9c52a256fb9fef769099365f9d26d5a2fadae91d3e3d0be036a54516fe494296297f04ab1f8a7718e259ded4bd7f2fb48a5c15b7555a478b27d2514badac58ae8cdcb3ae6f6b3b3ad6b1f91da58386451d0ad6f8a4fd6c9b7eb5f37c7f1e01adea2c30e36ce9b3f1be7ad98a374536ca7019b29bb72dc8c91c948fad1d2de52c56ed2853568d8a1faee084ecbe9cacfe709be38bfd3e18e526cef6b6ab3cbe26e1433a2c7dac2fab44c37c52eaff0ea4675a6a5e171ed68068d17c0ec124bdbefae07f364deb8755ad7e283eef125d7f7115ac1a6bdb84d969d5d5bbf)))))))
(br 182
(pk 9 41 0x95b06d580277ff1df523ea0e986d157300c62a72c8ab8cc2b5a1c53174ab930a7c6616a617df23ebfb62d5cd0e2a773df831d3db28683a2e7f9f973fd190e4be3b8999fae9d3537a9ac305d0a8f0e4be5486c643a9d2c8a82a34154e4a95d15d5a0186f647d5ac3b567184da398e9a88d30d5acb39570db5d0eb9ae2ca2d1fbaa759ef7c64522f84d7ad9559999ed94dc935c6be25898066b2d735e869547d3bad621524d19344c5c9edd3b20ddd2e608915e7a6b52a251dbbf4d4e528b650bc0e7b55c504d1c02c6d95fa3e8be832ddcd827d4b69b238463d524d06ed94826035576bb2cd23a287d9b06f8c52771b8029b06baa884854c1c696ceea2292d89ce84bb64d835e8b4e435e68c44c44eb24dd5afaf47d32168ed786a335c4ab8a45a832adb43b5d6b1f595b205753daf4d4ff956b70e85dd464253a538d6484f9d0ac516f7)
(br 181
(br 106
(br 186
(br 159
(pk 8 23 0x2af8edac43b76c11c6df1b2c671f7573c28036c8985c38d45c2494d8aeeac1ead796d7e7097685dfaa6ad34c94ef0bb3c7263e9f4bd5e6929052271a00bc6534e2b6d896eaa9ef52f46abcc8af4d3b808e562a7069a5fa0542b6085d1aa629471c626d9494df5c53793931481d7ae75fdb29a556b83626f6856ac85b60dd8a885d7e609ef24e360b251cb6e3ad53548b986d6f5eca8d24b0556b12be4a52a7d935fc628564bda5f)
(pk 9 31 0x57adb7da95586c2a9dd54411e354ad6b897a1283034362b341ba7f04b75ae72d86c4c01ec82bf2838da8c697ab7320675d625298f8af70db9f0cd6afea6051f5b29a7753a0d456b2918212723667d5abf4d0ba357f5373b04720509834e17b64a00370cf9520d4d73b04b7d97881a0ab155a4a177b4a50a5ed5a3920c275738f2441a15aac24a91926c5dce92b64521377b25a4a2199f64a384dc171b15468e4a703bbd74671c9250620c89df3dc8fb828d693672941fd9406d5c529f05c37620dc941b40dd56f5ed92f84ad52e96cb2807d55cda93df78c1825faea8d03fac4a5495ed415b6a8a506d2bf80feebaf7780c62bf5b6b97ce35bd682fd7e084441d7f1adceea6335f86936f6353de06c6bdab149582360d85306a77e9ecee54afd5ad7171b9472bc8eb665932f))
(br 178
(br 119
(pk 8 26 0x19e7119a14174bec405e678aee129c6bbcb9d5a4a1d7141c79f5fbbc05e928af1253e907f09bfc15e386ed999506b8eba5915d255bc03778d6cf42cd0494d078222a24577dc81685017a4a41a5cd7dd9d668c60c5b11df199a3e9227fc9a0aef78e1bd7831f978376ba5593362923898abea5e058eb493becf0b78dfd78e9611172bd528577b254f05ed304a946a98ccc1cf648a5b5cbdbc626ec1c32c41497b7267836ac24d7844b1979c6c7cc12a18fb412e7c57790adcaac1277ffc2c5757b5e0741a6ae69b64d4c6714060b382b9bda3eb2ad8ad5a68068313a7)
(pk 8 25 0x58baa0900d455e0d3be335f93545d56413cf0533e73d174d69dd933be1fd734fff95b343a24a159536bcaf4be0c836780c716fbc40eff216f496d990a4d8a573ffef372347d271dfa993738c49ff73a6a7d5214fb7aa1620e54baa4b67d589db17a1200c4dec3d849df5d679a8355e01c69565daf0dd6b1e24baf3ac375367a5eadbd3bebf0366d3e1dc10eb13354692dd4df5fc533c71dcc0e831361b9d2f748ae1d7551a6a9a25f37839271abc67aa67c297f952e767de8abffa278ad638e18141360cd1523a71a2cbc24652264b7507de24319cb21baf594cfa36c77db019916fdb25))
(br 190
(pk 8 35 0x60b28aad68d1486e05ea4bd40c7217778d4e08e56b0d8ab8c0e8d02ca5690291cc50bc2b17252b2bbd24be6a6d8ca29068b96d577ea536548e65e1c8a4c71abea42429a26a58209324cfe578372f11b5e1fc0b1ac5cb658734890be3f62d794617ca5741f8565dabf22e5673d480b6b428eb8ad7d74f75ebf0b9520527f24c6b1ca15e2b5e997544bc6ed912031528a3a17faa88d2850ebaabd5b6ae0ea4a88c849a90e9a997cdd889a5f11a091b14b6429e24a50dc1192646690886cd9c5c82f4b2ed06fc71725f307bebc296cdb1523a04d10b32f29406e76ed12fb74cef81b97fb4d947649b285e148e9ddcec102a8dfc9a26cf)
(pk 9 35 0x654dae86da523038b54974f5ed9367172d5d255f97d9309adaaca70c7c63e352c0ed96ec4634f56c9b6a87f22f2ab9ff9df468cd34b7126349394ba72653e8ce225f1a5520d98ea217fa88ae35ccbe520feff3277126c40d86bd916d60dac5342403cd77925d51a31d45fe096cca9d92e677a4dbaf07115cbe8d6a4f65884952b72f00ac68969c35aa4499a4d8e62a4b9af1d60b26e6a615256c84d7f82a503470a5f4bd86347febd77b2632b74f12e718214a92131f7fd1ad929d55626a77ab454d8cc725bcbc3fba6b45b81692a6d6d4e2fd5b3d7e0e301abad0d62c6dd3b9cb61a77c63eb79e55d695aaa5bbf52a68aec99dffc3ffb421455b55efb39b8c6b1725f19d7ae61b7f829fecf4d60ac5255687f42a340ad925eb603bf803048e808d7ace1361863fe55dcc12d9a955a7fb3d541b0d2c6d99f7f74b067c7be8dab0dd62d99bb4efa2f0351a130eaac9bd3803c98a7019a46670dfd1401df85580cb6b74de305fb56b2daa413d533d579278e17608ff7b5a9258e56fb602c879574d4cb3637efe8560d494d2fd0b8a51a035347))))
(br 96
(br 167
(pk 7 21 0x2fb3c7e5bb1354e96faa7b216dcb612718a56eb60191468b13580336c259ceb0b8d6ab24d9e1335469521aeb82034ae2f4ff04525485d1ce32df047430d58cd1a558cf063c5fd56b4c10fe2ad8242642a28dcb63a386dd3a22054fe6c3d367b7d50fcb70974d68456ef63bd7168cea2e59c528a5da1fd71c60c2b0bda338fd7)
(pk 9 37 0x1823aa91faeb28ab9d341226c7c957e2dd5a88cdc0ce360d89c7ae2d8ee7b096d4562a52da4bd4ff8a2d8ea6b3dceca8a8e23ba983362a59450511d85ed3b954eb28dde33b3c726a07162cf5f9661b6d3455cefd1d0b83bd52545294f41f6d85c7a8aea4de0a6b267758826f51a3fed814a41fe12cf4d8af0adf6a5157ee72951ab76e47bfd6f5a07d1dbf8ab2af5d42564dae9a052154ac14680cc11f9af6cb70187f29455cead04a35370c9b355b2a525238a57f1302b9fada36acd2479d144d46782b731f294375cc52b106ee2838aada351e1ac670b9256e2945039af1e55895934d5fc30b5d4f6fb7fe029c9d245ed3fc243fa74be00857b64ed88737f2ae5908829a8be3486914cf6473ac4760ce91b36f821b3f56d936032ddfc5ba73d1a8340561d1e97aeb35d53143917229a4a95ea6c44f6ea948692ff782e8e4560866d754adbbdd31f2f))
(br 164
(pk 9 27 0x35227714bce3195bdcccf9b353625cce48d090469d0b825bdb0c1d94da7c88e40e0946b978711cae3735d0bf141b8d06cfa775ac6468c263c321b3d864254eef29f52c19a6c8a5fa47cdba9ed130ba343d2f8c87b74228d4784827942d149c8d49146baa6d9704f69ec8da7650e5a332cbc81816479725f7525da291b1bb48fd48e452e33521b444d2f889570d87f1c5364704ca43ad98b06e925e45130ba4a45419165e65c10dcc19285cbe5e84d2f0d0c8eba89a1ab12a9064d58f1b7c6576d9822fbf5d4f68d478499ec165a258b066c4b5e88a2a68a48fdbeb8ca4464120e3c69a0978baa7caaa2cf054f55becb4d13296d883b68e0db051a336e5cd6ca435f1b659dc7217548256e75cbc229b5bad97e7446cd1e8b41a011ca887f6946c925516bbd967594ad4db2391b82b980f146f86fa8d7c6da9928368d9f0c94a5e34822eb8a5f029429dd35dfd5b63a03)
(pk 9 32 0xb6f7c6734a2a3c7445363df22929578c3382adca517c357ab8a3465ce194688848a5d4090bf823d0b6342dcf64d0e8319ac56928982794add94e8bee300c0b297beb13d91de2b74460d7534a2ae27188f626be7a141d9b6c910cd0ab11365026641c851b0886eac1335f3d62a50be6b9149423142336477503834a9c1304361fd9e5186e8f14afe0d17e34bfa143654f388d34c2b65257ebaae29b17d1ee36084845b2292edb96f5c1fdfb36c9162c7dae2a5ecc90f0a38e1cb61a88c0ad773ae232bafd0bba92424b65496ca4a56117c0d04b496c651c611528f828d2feab3b3e0c0d1e556495702adf9c748e1b17d3b34496fe4dc0aa716b04aab1390be36aa3d6c372fae74eb8e77dd2ef4e9ec29ea8df172de49824edbbf05fb1b7569069f1d2c51c26db9d1b23477f04361d6a55a19c194e7242f2e42fdfdde7b35f9d18ef7cc9166c12b6be478c6393f990eb8a5f06d3e5229634df49596173c6f42961c6b5cd5a38bdf0eb9cc7d3a29392759724ee11470a63cbf37c6fc18749d1b31f4f8e6daa429e2d88a536bf779edd50b875252380cc1ea4951e1d75194d9af82125b4791dd536f7c0d915cd524d239c43a1b2f))))
(br 118
(pk 0 0 0x0)
(br 106
(br 186
(br 163
(br 153
(pk 7 23 0x41ba53e5f538be17b112595d5b24abff20ccba492a3a0baa772c96e83b67b84962f311eae34bf20fbe98a72f9a9df04475bec94cab2f85fb146addd54f9ec2ebf019eebde71a9d5b6c95faa415f715d4d7f4d4f9a5ced92ecaf2f9ddd529)
(pk 9 40 0xb2f9ef8ccf6525da99131a468f74e34f792bf6b9fdc7b0d9afdf9491bdd0332422f64174a485fc13dc5f589c6032086c05ed9739b3c180ffeef7ab86419cac771fc9bfb9535a6b893ee322f86d066be4b52599df5e95bdf2b79ddf2b4a90da6c522fabc1a92afe1fcadb1ff0831be693b8ffde59afeb124967f73de35fe590696e125492b71afd6ebf8b3d8bf51af765137ff2c8ccbe03f48f6050090c1a59adcd2032c4071fc12928d8f7822a835932c966c960bfdafb20cc928df7ad9a56962ef2ce69033be7bb8ccdff6cff2a594199a98e432ca981edbabf57abf3f6dc098d125ceb12cd7ab719ca419949926c06c10a727aa470d47155ac43f9a307faa59daf9257a6a967f03a5619c6e05537894b3b5cf8db2fd5c471d88a595b2555fcbe350908bd9c76b6496cc95214a08ab228e17e34235a04a6baf504e3ad03c92b52bcf7fa5687cad321a9c6412be2bd78feb652495c6149c6e223f481fdddc68e309ccbfee7546c47c19f))
(br 159
(pk 8 30 0x2c571ca95b38ac62c99df02c05e57c32e1538bdb74954492548c89b6ca49ff7af3dd25171edde2afd24a3482a74d2a54453920a8df172a4533eb727efd9ea35bae476a4070c57b0a9b3bb52176491f645883b4854f54e4af39069b95103925af5fb286d6ed79b08ebf12db469d52911cfa15feeb7397b0056fa8c8a9d52aabc249b5b048a898f7551f454527b6dd887b6da38886d92a90fa04a09534e4fa9b5720bdfbc5e8534fee3df50d8f6a95b4904a49029657a2a8d0a55202c24e12c4522609688fac1ad04f66ac0d2ace42e4dd2542afe3104a6db544bf681d3e5f)
(pk 9 28 0x10a560cd197651fbaddd5d51c441de86a347bd586692baea6b992f7aa0a1b26948453449609a414c13375153be5f6d52e8fe4db120ddc12a341a2a85193be78097b8d9065a70b3d44f749a6c2a64efbaaea072adacbb2506d52059921fe17251a5915cbb372260975025be149949432a93cd557f7b3641a0374b047723600dc66f86c1dd8e7c76f84962557f04ed6eac1778033254a4a19c9ea8713247f35d54ab1bb265ecd5378e0fe1f7483fe517fae410d106fe676551a29f7071aa81534547e99baaac07ddb2ba346be99d706389949ef7f136e378bab3d25d737ed6c1754a9ad2d6cac900cbe0486536091fd1a2f994b122baea093dadc92410ddac2954d7cf8e11c2ad1d5ab77a69577eaf12b9d9ec982357625fa09efd25580c5471d78cc7f17c1fc29bfd953366fe548e11b9f53a0cef6cc124abb20aed2cad6007de34eb2df8e8567b8b9ef822ac9cfb3cf734762a61cd10e60d925589b9c20cdec89ff72935f78e6fa15937f27e6ae95ea947)))
(br 178
(br 167
(pk 8 24 0x2b859ca7dd0a9b5cc3ad93dc24af9df25137f757aad62f68504a4a5bffb65b302cafc49576b2b3f8b13affb0d73457b0e825b2b5b4626e9a2cffe5ffe9635603d79dd8ae5f1fe5f25f35d56ef70ee49fa6489a562fde315fbfe703b786e64b5530ea5e572ea29549fe6a09cdf54bf77db24a7f96d96c5357a17290a7f47677507d5fd56f11aca50a4b537789fe4b3614dac0c71341d9125fd093dfa4b18a7faa6b45edfaaca737558b3d6bc1)
(pk 9 37 0x15c8b8fee38965d2c100c8341ad7de29f77490cef5e0dfc420cbc35ce2b9055fa2af6681fc54bf62a23de7b0ccfab32aa48bfe0ce2bc4ef90caa010b952228535513bb9cf7ed346ea5880b5e778eb7785ebc852b90b94331e3365e4992f052f9ff574e0ce9f0ca2bbf0bfb897d0a77d3457f6b644bd7acff768d248326c8ded6ae2ba4a3a61926262bcbe12588532f167ff2ed25a9aac2638fbca937277ca20e778e8825799c49dc866031043b0a24a0658d5c1833abf6afc57905c734eeff1fc1d20ebda3b62fa71cbc26ff1df856ca4bde7f83ac4d1bdbd52c5fe4681fdc26093468b5a0a76822bb649ba4cbd562a41bffdca70567a8bbcd7c75d5c9228b1ab12516bd9e77dd578ec93bba7125ecb7a9cc0a048e8675a17d623f83fec92f68edc0190611ac48297cd860ff90bdf6f0fa12d7bc71679a1d2350b5a538fe6ed2aefc756afda7b4cc97a085d920b))
(br 190
(pk 8 33 0x18217c11b1337be77738165ed92ac29d90d85f4bd4e1b06ad61b9b211156c9eeae14b77f3f56b411abdb77d3338b015838602fc58836b51a15c612b0471149989916bfe491c208be3364a49b91bb5fd66eef37cae4b2389dd0ae7f72c56012beb595723a6d92c1718e8af0d904575fe5e22a26bf640fdb088495e0fc596d0c2c414be9c7d0ab9baa0dfd17fb63a5af04f74764b9d86139a32845257ee7b155b64eeea0d2688e095e0a608e84d364764aa46190a5497f6cccb63a19d10766c8ec929fbd59860a9b9e30565b2b60b3bed5faa6a75c57326e4b0d82fec8a573119b15defb0471755ce2a58fba14a7091ac1a4bd640a3767777b243a117b87f1514a283471428120a3768b3bd79ee8ea2cf39)
(pk 8 30 0x5c2f8a7978723f9ecaa4beb46b428936b61a96c461d8b055a85ff649ee24a95835e61bff3cc1ef2bdfec377b05ed058bfb64063a248e4141ac4d6d7f4bceed9adad05825b28d38e5e56afeddd2c112e2c91a067b6ae24da4b78d8be8a0d8b893c9493073999f5e1d00eac0f7b21d1fe6adb05df2ac392dd7d39988d04a6ca92dc1cdf495b29a395782cf61b648be5bb10ff123deb43e8130a58d5bbc6205804afd90d956aab98ab5ac9150bb1fd5aff3477f60a94b1458759ee3b66099cf89a66ef46b26b5952095fb24adab58f5404ead6b64c16d92a472c947))))
(br 163
(br 153
(pk 7 22 0x1e57e11e1675baaa757b9d5695b2dd52b9d90b39f929dc638a412c1a56a778db222dea5063707f8700dc6bf8f438fabc8add3eab65a5773364835ac927c529a6437c45066cab4fc696d06a910fe704835bafd9320b250e74eca7d6d825f)
(br 167
(pk 7 22 0xd99a02295add59dae62f9ae1138faab9bcc7f5bf20a6e6f6c94d85f18e3d2a80412e932fd15fca3dfb845b287470897ab9a39be5b57d2506b5717c9284a09955220ac4131a02d734d2a8040a414690bcec5f6cba595ee36c1)
(pk 9 31 0xa4d7ca937d63ed294e3a72a804ee0da083fea59429f7048a9adad419a43f91d0ea757aac1bbbbaa6c65facad72a80412f7058228593f8df090d814ee497565ad3df1fcd2111e9a59277ea8d2520d26d524792883494dc1fceeeae3588b92490e0b23a0c53b8c3f999df5c33ab2a896bd011a9e74dee23c5dc2924f38df54aec19b497ca70aa47fcadc0e79090fe548be1b35ebc290d330243fbc5dc05e4c8e8365996931a4697a87718f4c97575d36b6558db28f7a93311a0924a569b0f7dd6c36675a0daa45f1e51a195499bdc1a2fad9485f8323afee115a1c7dce17d70eeb6e7d737ee2548be29067ae5a69237df4191abb3521a756bc02ef845945ae706c877be0243469dc887ae2f834a94d9d5b62e2b6091e817e5dccc03a345f1fcbb2a5cec9293a51cf7e0cad49d90d729eaada35eeb134b287ead7ae772598b933028cd68f79d8460c290d14e34246bc949201a0c5222b75eb256d6b0683844adb6a93c7676b6548d83653f7a0d6d925f2c50641f964dfcb71660764c5a6bddbb676175cde3e59254ad62f80b07b258ada3cd2ac66759aec90da6ca9d917cd9833be1f79d9647c1)))
(pk 9 33 0x22d20c5deac2e09823600db9766cab0d149ae5f3dce40754936d64702c048b82f7ebfa6c1a54825737981d57e47a0d37c372a536fd1c8a4095cc4ded96ca1739b7b2242b096e92024c2ab17c2657dd52b5acd96979f95fb29b924806290dca94dc940beb987dc22e91ea6dd51a549ee5f14bcc035bd31523091f148be95967f216b7bbdafe95fb5d264afb65030f54c7bf70bf568d6cb292452b72a7571ee6724ba8557b9dd48595956a906a1db2362ea6925efb9d1ab12a8e59ec99a4eee14b3a561bafc710377d208d740ee76aea61bf23d2aa57b25786edcab320f436e778ecaac6ec37196be5219548d2dbaac3485cb037241b532f4251aab00c92b706a6ca9ebd51aec38243b643fb2cb5d7ae9d6c90ddd41af746954a9479f034d71b2af07dcf34886e5f84ac40914d5a989a45ee495314a1e4a04afc64f4328208d5bab7f1be3203214e11b17c290d8e54d523aa256b8a5ce9abfb262f952c33e528a9a73bb528356db)))))))))))),
(br 98
(br 115
(br 146
(br 140
(pk 8 22 0x77963ed36615f47da6ac8210ec73def5de85956465380fd3b49069b5c850cd21d1683e3bf66223b5abf92573697351674e696ffb25887f9e5963bddde18d365c68558d167f7796592d7729ceb143ffc13be77b463ef7896386ca10fc69986b30e923d93da5dff96396534ba248cc6fb7f9a4a737dc9234b7790fab3be65dfdb9089a4696307377b2d2343c55c4d886b7bb65537fade40efc08d6f25bbd39b9eecb142c8ce36e46381f2d43cbf3bb25afe35cf891a1566ee0c791b5cc62b999fde259c9b8c4ef8d62a59aff9d8b8a2f91967ed3bcd9b4dd61)
(br 172
(pk 8 20 0x163e6533da72431a47673516b9d7644a64bce50a8731c696e441d929e508482728743d8615ec45ae72ee88ad2cf44932a8a8d643a0bd6bf9238543caf8238d12c6f8b57f0b61cd435f3994bb2b475773977ef9671da49a1c632d009efcbcaa3b9ca7cca8d5ae4878ab0310d94d2df17e8277640dde6b082bb42d47cc7ab963e7e45bd04bf81e4339e15178e10b5dcc68790c3882a669cca73162c62e52353215057f77648d66ea7ed106fc41f58375fd0f8d0df59165dc86e2b103535bd7f3594f57f7)
(pk 9 31 0x6385871dcb4398d7390a42cd15dce7bb61217adae77c85879de9ae742f7d9a37adab90b5c826242a1deb346d5ecdca71cbc4dcaea17de812090b9d0f6af45eb58e1bbed0bd2b3cfe715b5c96bb44d857198d3e7ff390a1ed7bb39454ec32a8e5aedda1543a350f73b5deb6ae4d4121617bec614b5d8a30a42f92c9eedb33727fa5b5c6e57626f69eb169c7cef34696742f7da467743c85afee39c3aa3de6b5fd954c877b4bb4b1e15456f3381b1bee469ccf3f923d721fcdc1cc91c2f2c753d5c8508cdc8b3bbb0dc77796f5afe5fcd6792341cc17c8deb156cb2d0cc69a88c3732c877f02df30e635197f0d797363559b97c2b807fbbd6879b25a1df31094f7f1a442b262447b235bd644431a737b411863ae703776f5aff4c416e51f2eb2feec458c8c6c2c40ac11846c5f7f85643bddb9da5ed43c82f5876a8c497f972ff9dacdcb19183997f1b1a4715d9bdbc61d71852c6143a1eb11179966fed5fc4d08e254cd63ee6c5961fd0ee77b5ae015b092e3ad943db91034517a35ae87b33f88f91205627ef5352f4b87587e6cedae919121cc2caeec7535bc9aa679ff64d7667f6302323e8d40c7f9a5356f87efbf)))
(br 151
(br 106
(pk 2 2 0x453efb)
(br 76
(pk 8 22 0x7f12821fa784cad5cf3dc7e1193abb5bdb33cddb926d32764642b6b904697bd60167c3c53418b3d60470e3a29a0f035f90f3b9e73e412471e3d0e87b1610f3f8c965f89a749ec2d55eff4f847c8c3ee2074d2313a8184643ddd99cf8c85cf04af58c30f5d7bb0d9f44858b2743a7a1fbca2c7af7516ce0463bb0c5e20d6a866f7eadcb09f853be539a2c8be065d8751cf21e757a512fabc7e59295a408c55d04d29d5d3ee669353ca27e1addf26cfafdebe7)
(pk 8 27 0x1f63b3b3db30fbed5aaf70eb3ccb3da623e1fd6aa1d9eaf651e98e1c7234773f01e2c3acf43a7f0c74ad9e53ca3d4f33e7c9f6e512678d99e0794fc4df1a32ec9bafc965ccae428ea755aa592955eb148cd29f73dd1cf7516b14d6521d17b32ed8e890d8f5e6e36be6f8fde3e42bf677486856bf588ed28c7a267d9a516448707c26af28d3a6e4bb4464b0386d4d75162247c7f1e5f923d98d6ad558d11a408c91b09a5e628f3c87e4414f088b3f91f4cf3ee18f94260373e8802f24328e7e18bfd1046694d038460bca39426f72ea1a98fddc0779a3c075d946bfafffef47388947e4b386e1efbaf586433b9773cf71b3dc445f692f576c5717be798d3c898f227118271642abc9b62ad559badecb074794e8b5)))
(br 106
(pk 9 24 0x38c46b4a46cf4ed1088d93d4cbf01e0e1d426e4a3ee8bef7ba14f3fabc9eb78b35593d0b9e44ecafca291afc9f1a895fe357e4f37c45ee95af55b94ef6e4af07cdf4d94d0c1caf652ce6863b5d2b42c1f3556a69becb16c6218c712422606d46241cdde13259370cf79780fb19be31d2f03a4ca31628e7c8c4dd0a95abc77cc29d134ab51ad9807df9462fa10d99d946bf4345887e60fff8b157d1247129a4329c2f2ed0d8bfa9a1a3e23ed75703bdfefe252326c59a46a72ec865be9aed6cd58cabb57e9b47c2b9ac21acd1a358568d8923ef16629a1d58877e53b139fcb9bbbc1f2ae8d3bd0c361cff0ad4a2deb36cfe8d039128608ca54e9370ed78ef31c0ebf114b13d7e03dde1cc3fe26892dee4f5fb3ef4e418ecad74d3525bbd0a9bcc46b5491aad0b7fab547684cf32227c480edf26efdb30daf67cf76ae29d5aa6fd5a1b66ca1bfb)
(br 101
(br 99
(pk 8 22 0x19edfbd4597b45af86e79fc9dbb33dee1cfe8fe3cb11f9773742c77b2ef516858766843df0bc2c76e4e7f5fd457a8b692f516a26942d73756aacc36659b977b653acf42c3a0fbd6bfab4f48f4fe2fce7f31d3111f7a2d6259a1797f3d349de85d3217343af5908019f4dcb32d571fce1ebbd627753459b92110dea16a26f9a40798c4cef2ad5e8f86ce73d01e693ddafc0f98cbdb1db27768f6bf1258e9fd73719685e1f136ba18818f6a761f2cf76a63d20996eecd288c36a28b4b)
(pk 8 26 0x894d8956aaad7e8746af5afadfee099d9dde1ea1cb355adec20ecf0e7bb724271d6a8bed921e34768378907c58e7a0fb7c456d22253e7a0f8894f9e98eab0f41c6fc6a1cc282878f727c3e9d4688ac86eed0eab54f4dcb5f5bd63bbd3f84def1a5b9532fe24ee59fb87a9fc08deedf0d3df05e5fc3d6f630f4631ed30f6250e7bb372b1e2303ecb530e3a24dca7505e22b49893003ee4b439841f3d27f1b2994d8c2716268f721f4468b34bb6ec86ef4ac45682f5bc4c96bd4edd0f408d0ea7779a43ead5357a6b788756718e39eec3dbf372d7c0f87ad374518f62423eef73a75c608d4cbad27a8b03871f2cb374b1477a5d5592d7ebf91f43c38f5be4f31e23ebfa14dc8dd8be690c7cec3a677d79bead518dde7a211e8bf7e4791197d2c17d1fbd0a716c70b18c7a8589d1))
(br 96
(br 93
(pk 8 27 0x6ced231b1bcdd76b5cab878d6852e3f6231c85c8ede1cc17b5f2163fad50b476af438e88d63c2b2460e27856ab85c63b6ad2c85c2b79beae4da3e48c3f1cdbc63856d727bb56aa15923d5daf81cd2860c7392de86d7c0ebd42186de35afebd18ed5d0a1dab9a71c0f98e91ac721642edf7ec332de97e84afd59a5af88f83a1fb30fddf1b3630b3b1a1f7e6923526072129f5f21e6931c3a77c1ddd5b1c283a8d552587e61358c2919ca749fde3d096eecab82b276fd1657c7a0758fac630c37e1f8ef11eccbf074e8395dad218e8fd58f47918e47d8cd1872c28bdddadae4d3de2cf5f2fdafbbdae3d53a1215df1eecc642d71adb5cc3c02bb140cef13a72e743d9e0f81cbb274753c8565f34835b85de41bf0feb547ab1cb055ce48cb5b2f2d7eac5f6591f8f)
(br 125
(pk 8 32 0x3cec4aa71c0e60659c9300b5d0f2aa68863a2d6190b9cf34d1bb0e3909e77a3b5e39e1cc460e38dc1f1ae45dcd7ca0b50e34b1ff0ece4df32f8cb02355f1c291f38cee55e3562157e303b5723f232131c798e392d38e88d6f3b8c710d63f181cbb4683e1103ff8c7940fbdd9a4b1cae55c31d5eb5408c8f9dddeab5fac7d618e59ec90b1dffc7fbbe579bd9cb381c4563bc6b573cd0d7e0110c1f631bb4101cd2e37ad39b92d9431d9766ef01f2c47c9fe0d4d18ad1a556cbc8b439ca1cf985ab385a0d798e4a34d937b29303e023bf3838e18af295c773764d8e81b9e06871c850698ebf17d38e416c918b)
(pk 9 28 0x4eb1b1fbbccbfb79ddb1968eed05639df24dfe55a468427de67acc6c97fde5bddf230734327f07ce4bf1ccf8966bfdfeb1030c7d99de8fa46f16be85e1186cebfef8b081f7839a179df6f25afeb16cfe22cad7cb37ac0ac31cabf358b6609c7370710d7ef7604691aac1fd5c7bb0b8fd5a16de2edef07358957ed0c740d0cef2218feb18f296f8b4e6ed9fd8599dfeb433d11f0c779a79f75aa45f7afcfb3dcb38d163ef2ce4bb48b1cdbc88d2c3d4fe2d13bf7e61cb8ddf0727a849d58a085b865896620f1ff87b7e0dc865bfdc59391e9036306ef327f2090923637fafe7c28e2c776c6f31e910f44c414e89756bf039b1863c8c6318eacef93c81839a750a31d769e6ffc33cc4c7bdf362190b215bbd0e9ce2b2ccf3f8f3432cc5fbf166858b3652cbf4f29c63d6a8279667b2c5a53b1bda45acc969a42939976ab549dbb3ddb5f1d9c86371eb4936ef6ae2227d3f923046cb5ebbc8fa1e0e226380feb6788564f31dded99462b965b2726594feb3d00ec6cb778b335df8c63d5fa6d2301fbcf76f1259057acb39b84fe4aefd8cece26bd60e7ad46414697ec616e53dd89eeec6369147de9b5be2fc9e41ce5b5c824b0467a8b31a46459e6467791f7761b8a34bab8f)))
(br 93
(pk 8 23 0x1e74e5f654292cbb2c785bcae91e7e79fc91c467fc5e11f8f5d2ea5b72448dc91837af01e85e596f3721ba158becbb106e3f58bcbcdd968bd0b48cdf6c83ed223e0bf62d37f0013f226377bdd6f03aebfc85875aa65798394bb1cdf7937618c73e66fae9765bffc8934f90c66ee4634956318ad79668f9f85b7f05ab231fc283596f615513b6e455a3ebbde57e5ecc697b9568fb0cabef79bfeb4caad214f)
(br 117
(pk 8 26 0x2061ff9e78c7127b94e39be44bcc3e56ab9c9191fd98f03ef33cd0fbc23c3f3aca2a88cdcbddce824fff9119233187c0fe537cd2ee111e7f99be7707e681c36763c3895d59b3d903b3e7c9c7b13cc440f717accf58a8c28cece1f367c66c8467ca3631dea543390778739657996f3cefd340469cf33eb5451f7b8cdf35c44e781e46e77f9be9c7431e6868fc73737c5b1eef65871d7f37220bdca5644a1887b3f8866ec9643a0625f99e64108c3b58c39b78f731195aa5b764b69023006adaeb1ad08d8e638c6013b9639cb65c6f34d4f14667b29bb349b3f30c743c311f47976448469d2467693e639e6819738d33ddd94d231f38c6f3ad36618ea503fe7b2046ca697bb3ccd2dcdd)
(pk 8 26 0x1b3e640cef0f96b13ce25b2e7cf1e79e0279cd6500f5d8729b05ead06ed231a6bcccf3593639b8729af5b9cc2d79d0d6bb33d4a34dfd0cbf1da9af6708672bb30ac4c6ca823cccf52a187cef1322ba2de9590511a68dc6ed05eca08cef5d80f34ab41f06e2685a7858e7798ebf8ab66294e50c630f92cdc86e26f9658f0b00f3b488444c4318e07372958fc76cd4461c834552b2a804c0c26b9b8ed61f9f1831c31d0cd20f91799973ec35d27b7c6158efb6542b42d0f6cc5f7189f9e0fbc4df48c7e438d1e637231ce5ce276d710c0f446441f1d9d7121d3dc6bf2ec0ffe5bde6308778aa0aad0a209c98ef3918230e5030b639b8ef1cbbb4377d8846b47cc76cd7e8e6e4442c677872b6eda57f10a1eff56903046b1d56f5a1c72d9bed7eb783a1886918e40f0e5b9f7))))))))
(br 117
(br 108
(br 151
(pk 6 18 0x659cecf074ed2ca2ee9160a6ce89df7d350d7bc9dbdd7a97938e9d518a9674d776a1dabbc6e89d9bebea99aa5ef70c37d43bd641bd9f)
(br 141
(pk 7 25 0x17534960e639a51cdd146ed4d7e28cece1b19e079e963fb80ffa43b9fc41d07dbe7b8b8543b7d2e93ea342b43dae172e6feed43dca4fcbc51de96380ad4e855bd74cb5ea8d4c87ca7201d6f778398c701d2dfab9bcd28c4507778398ecea631f64264bfc66c25af66857df0749dab554cd5751a28c141d88dfa4d5ecad9eca5f4a34d877c4caaa58e376ad543d569fff27d757a2693)
(br 101
(pk 7 17 0x27f257120f8392d0f3bb23e95afee9be7ac28c762556bbde33eedbc0700f1b760efbad6fd9f303655dcb00f7556be9475a5f544df3be44b19da4ac0e656304d4603c284efbd76f49a6328d86870d95407a2cab80ed5f8d14cf28d4e5d954079aa68b1301c967a34a6a1d9eb1c3a3b3bf49fdaba980f9f498c72f)
(pk 9 27 0x4d9de7e80f78cdcf8fc6922766ad3bd460e65e5512c7073455bcf73cfe28e2a9bcdde336bf299d9c9bad656322dded99ca7f5109bc51603c1f1d9d12ad77b9db329946257eca0709a283ee7631c9b3d90bcac5bf66bf658dca8cb7d68ece2df36c628e293b003edffa5194a3b5e66f80e96ad1d9c4d9b535bd3f8fd45975cd9a6de21fdae1d653ddafc0ac4501ef34483ef19b6cc056a263568fc730ac55b1a2b640a3918dfa276899b29d173b29bb3664f9a476a58a303a2c769dee6e37628c0fa23f37ac119a73c47c769dc11a2c3aad0e603c5babe97e8903bf50aba8728c8979afda4118b798eba9d7eab4adf31470e825be2a89122acf61a15bf4a34f98556851bfde28ee83f946776baef9ba1d158c37d56f5bb917fcab359674fa9815d3990adee5346ec774dba388a331c2bccbbb2737a25b2c97f8eae22440fdd9e7bb4ad96173d7e736f156811dd3d))))
(br 101
(br 146
(pk 8 25 0x446ef752f75c6396f4fef7dab8f427f9a178517c051ea8c67899da776dcdc0f9ee75f0876f6bbbb70cd7227ad6f0735e5e2a9dc0f1942f0a2af56bf33c4deb11e721e3bf38ef0ab156a927639de3598596b1009be09c3c22936be17106f449ac99ffa97c083d3098f9d0f24d0e4fe0540dd0b339ec66afe11cf408ee9fdae45878458deb1d1fb3562b0d905731c7ef7100f3b39a511b9c1ae156f28d744c768be4d978c77a56a8f57f149ae327f5e919f)
(pk 9 28 0x8503dac74b6edaf83e4292d57de4140b5cbd31cd7d938d8677c933bef61c872f6145f2092ddc9a5ada596de1872d6feed0ef6124d1f34a1efd25dd0f40eeed3bed75fa254d56bb1544431467a366580e51bbc7476a8b2a23259df6390a4bbd0be6e6de58f7d01d6fd7c07d7f6704b2ddcd07778b5faca376bd4fbdcdf28c0fb2c3def5693b5fafa65452cd4d7ea2d5ede77b9ca3811318443fbb9d62ba97cf926cad7dae0785fbbdeb0fe1388d731da877e92c0374ef073bf5f0c3def5ae6e8a59815ae44bb5aa97ac55716007dd9e13b0ecd111052c6177daf90f6f6512e2dae0992ee876ae9d9c36a29fc9f099ef11a9b5f5ea5fd49f1fa9fd749def3d3492cdf43d957a65498d3afa88b877fba5e7a77839975f21e867787cdc9ddafc0726fb9463a34c2f39c8756163a8da4877a55afc855fd5640ec722589662cd7a3fb9d577d2ed68bf1ec4ab50fae35c5cba11eae5fd32ad7512f376af6f2ad7e3dea06eec56311273e59bed5dfa7b4386e1496be9662cd1f61a5ebd6b885cbad508f9161b9d7b025f45c1d8a25dd8f))
(br 109
(br 97
(pk 6 18 0x2a5da759e1cdcc059a59d1628ddc4ed38f84697fa3b4b9bbc2b301e59de24d7745778e55e6935d5e4b378380e4bd911546171ebd81f13)
(pk 9 24 0x35cf64100bc5b33e45394d25e1664ec03ec74aca324dde4d13af33ca9bc22fdf08f76f3c34dc63b9e6b1f3d3ed94ea2c47d9eb7cd11f03a4c874f81c3a8b4d4e81582e77157e1b1ce4af015bc3de3aeb8463bd638e3a7d9e376ea4bc0ffa42f215839c937c4de43b5c39b1d0a1d45838f356f03bf6561c93fbbd5685514fd30dcf997d6be0566bf6f1038b0e6e6a279bf7bcb783aaa58798feb15c77feb80f5e3d7ae7681c748617ff402411878c9351595303b3ebf18e8b51962af6377aac1d26c5a56d93db3b1ad5ed7c056ab77c383a9a72448e5e1046ff1da51959639bc1357f7a9c29eb00ac74f0d8ea6319daab00aca344c2ae63977ab463a8bb8ee1d03bb26f28eb815169a1c97ec74c884ae6d898c51d6a9e763814f6a6abb78e3d701e7defb6402599639cbbd572f1dc773dcd28de64fe3bfe8ef5e0df3ec66bcbc8e716132761f06b9f18def35dda0f80ffea1fe67ebcee6e3de7d464fbc476b5f3bb3c9d91184bfd9a0e4d3bff8851a6df34851d319ae857acc7735596758a1e16935ddeb43c1dee4fa17fc8541f089baf2fc3))
(br 100
(pk 8 27 0x6aebad2979bed7d35fe1fc08a3bf1e874b37ad96408464f8119a6e8ee72e72f66bfcbd37963f56be97a067af5d2cbf632c75ebd71e79c4956cb1a61c5f3bbbb3da4b1de1c88e68a35727fa09ddbabd9cbe9bc34de9c9fa367e9f897447b3d5b18d9feafb1e2f5a47a51c4d78f323ff546863c52dfa697847e776d779ba248628eebd87b73fc2cb259e7f5e9a465f76a2ee8359beff5586d17ed7b35cfc5d51887e68b4d73c687e631edac51a7f11aa35aff47b978e44fe39f7ca5e8f5457ef09ed02fd5d28fbc518f78562ff3db9d2f42a1ef6724d3e6aea35e9fa79d1b1de23f31902296f5a421ac937c474d77b3fb8f7a2519159ced7ddda9ab5bdd2f31e5c3)
(pk 9 29 0x162772fd351a697f98d17a04a7962f6056f4f98d35ae979ecf7f6386b78de697fab56f4c607534e6e93995aa35a25235f4c622b312ed45803d9bdf999fcc6bebdfb1417a1787c1aec4748156aafab31b93d1c83103f0259ab550e7abd8f2fca8447a960c4d26b846ff65de8f51e4faf5e3021a6fa3d1540a33f97aa37897b452f03d8e40a3ff4811b2faf62fb963a5f52c1db9febcbd2deeed7d0ebf61d59e6438573ceeb15189d81186b378ed5bd2bd712da4856518381fbdba5881d51af5b2ab007f5c73e42aacfc4ba73f5c60e1e81c0ef849f3ff31e1875380f0f75d5714871b0f9ae6bd8899620fc581bf654c3ec66c80f67a2ca63daade7e1b129963df8e391f2c71f9bcbf23f7a5f83bf7284ac3efd85333fbd6cb59bafa8bcb3458a871c07e1474eec1d5180f176d5ae7f13b8f01be7c5ae75fd4eff5cf6a77be2a5ff2cb3559e1ca6cef4bfc57ed6a81d9f23c96ad57af5c8fa9ccac61aefc4ec1ff9a2deaaed60e96b79a353a0fb3ccf3780ffa3f9f00f16f43d4fe458faf15e20ab55169654c68a0fbc225b3cbb6c8a9b22a59cb9f8854fcde457b9f22db394071bc4c8b1ef3ddeaef)))))
(br 119
(pk 9 32 0x28cd81b7a57a5944fc9b03c11b5f14fcda57e799ead625fe89734d7e1661c683ce8e7bfc07a68f7edfad7c6e7dcbc0d579ed6f467f01ef36581b36b5a6839afb3fc4d7518f35d467ea6d6b58fd46bcd5ac078e48fa5e7ec7897fe4de794fec4b6940a1e2c6afe61f205e1173aa2cef97b517af6d5c0e97b5f0bb2f289bfa07f2ae72129ecfd894fa6de90afc285e42bfb0e52cfdf12ae3ca39625a2fa963a2cf41efea1581e156181c1a6bd790fff29c2b5bc49bc29fab35ec70362caf1fcbfa9dfcd83deaa69acabdb58539bb1d6f5147babc234d8becb1ebd027de59e6a2cabf25b5f40a2d35ff7d12decfccb58e85aac7a8d5127ef52f6b142aff7ccc6b5a2cfd4fad60742bcdcd2b361cb857f5d76587f4280ad3595563f38c1fbd2591f28fd9d699f60698eca0fbf46e0340ebd7d92e2c091e4b42b50fdfa5da0e64b01598cd2ab448a87fef3ccb31aa7d6b7dbfeadae5f6c455d37bb116d5ee5c6a3f1ca9a8b2ddf7e4445956cbbd3e814781ffb67a6ad6174b9aba916f6e92f2c77ebc29b959e4d39788f5f67dd125fcccf1b8d4882f967dce8cbfd355d45f530c1b87c559411a74d251afc968a97ff1b)
(br 118
(br 135
(pk 6 16 0x15497d6fe4b42feeba1496bfa8c07cdeeef1229674cf431af0750af695af4bee187a2ea2ef)
(pk 9 31 0x10b74002b91a5c2b9cf4cf59f577af4a6ea58e1abb56ad5039d790e5e87b6390eee65bbb1ddbdbc2fd0f6994e6c2afa5fd1f10ce67f0fc090e3706f851eab548f8756b1ff78ad51d07dc5655ab54ab0f80f5ae1667a33f9e11bd4c3eea77c3d7f034232123e06d59ac85449ddbd9c11b2deb43bcfe5ea06bc07cdea33eca91055e1c848fa99eafa85642f84963f78af437d6aabd12bbae4adde7b1bc0fde81c8b1ff3a98a9b9a20b6ac659cfc6f0a9d17de21fbe68ed851b380f7b3be17bda55fad7371dddf57a892ad2cf3f91f0c646bc23f4482bae321a16854498d6623eaf7e94697a6a23046ab44eae428db51df1231c7a8b154bd7a37ba94639068234d798b82ee8b9f3c8208c7e9af15355e1807c8af556ef3b8fe150203fae8bc8fab54aa81378a9d6bc3651c330c5d0b5325ff94e0de28ff43e0d629e17a1d666f5f434f4cf56acacd7ff531e6227a39f114efe85bc52cad585607e890fc333ccfb375f6bc1679d9b3a24e2b37285abd66ebfd6a8d77a19f7daf6a42959b39eed39b8ddb5f7381ceea696bd789e3448622b49cdf60e6890462225ff8967758f5aa0decdcd59ec357d5c5))
(br 120
(br 108
(pk 9 29 0x12b513b4ba9a394688bf41c3d9d27f3cc647d6b2dffe01e759ec309b575bdfea3e65d6598f9d2f1ab8dcee8bba02b2a0f9638398c8fa5e25f99767495aaee709ad6ff5184b55a2516e88fadffa5d9a5bcc4b783acdd05e6385e3fedf2e2de6f4bbf5a4578df457f44608deb6586e814d4fdf4cbf706e6f4adeb2dd91f5bd2e0f93fa345b344d4acde5191fba634eb3c37a1e9583ebe91f18e5198c073b53acf0f5ebe71141deb28c8ac4c51dfac77ea8963afc9647d2e449f269be5e40ac74ba1e22bf7efbb528ae9ce0124caadaa4b439051a596ca6bd6c37ba5ed50251f330cf40fcac6f7f86fcbca224f42e5d6a9588ade2aefa1d7ecb9abfbbfcfdcb425106e0dc82fcb58e6fa169dba6f5adfe45ca5bfcd2f7b888b7ec1306eba6fa69bcd5fdd9445e62d01e8bf4bec5f1)
(pk 9 31 0x7caf3cc3e1cfed7d219744cba13519dcde657b3c4eb0be10abc3444bfaf1995127b09b8c5cf0a5ed41afbd8b80ac7b85886ac76adf94d79c47c818f5e15ad7f355f4ab42967d9ec89a417a7b107dee529853abfba9ddbc42470aec68ae39df29cd0f2e6e5fc6f3bf3b651cd1a0e75679fc3c3629d387da2c904553f566b1a614caf1af02eaf38ae88d399450d2f75789e7f6ae4ebbb5da7507303ecaaf31a253b5665bf8dcc2bc4ab0728bedec9184642b71b4e7655abfcc655dab42d2cb13529cc1cde239fcf76cecf6ca51219ed3b5e37c1cdc756f3259197163f841d6a7777e1d47f5d259dcdee74d150e9a449e5a8a1622b103f7e6a813dc52ade10e4af437853f2e48c3ef58f511b2cd5ee9630248e69946e8595e2e46b2e2afff485842b89bea1642b6be86978936a2cb7ca302359b2e87258f5fa9f3efc4377ad1596bfc3))
(br 97
(pk 7 26 0x519de2c742f29be0fa748fa2318e58e76777a8d6b4d3180e64bfd3466f83e52a8ad143acbe69e79d177b9c57008e7f2cbf5021be2a8a3534c6b5bcd3cdf5cdc1cc1ca28a79ab73db29a85b2a2ced0a9e7dff6f090dd57a7b)
(br 89
(pk 7 31 0x9a8556aac742de618fef8b557e10c36f04c77bc359c8c60eff3bca90acf7dd4485cd890efe8399673da46a64498eef094598dd4407fb919fcf5b2978695f1451e1a5e6c1ef4e6db24fe1bb2cab873d9d7689d95767bcd14352f1eb0fec3bcb1c1c9ad50bf79b1fbee118f6bb52f3dd4631f99ee72fb2aef0b0c5c9bf122f573af41f1165)
(br 73
(pk 6 21 0xfb2b572d7eab58a2834ab4c4ec38e7ffeb0ceed913d7e47d3aef073ffc336e76514d56f5a2517ce37a2d16bebd)
(br 123
(br 108
(pk 9 28 0x3c44fe3b3dac376303bd637bfc11b2cfd5adde40c178e29a959574cb7facefcb56a90b3f4893fa5622b893c4de03cc71be7b3adeef2077a9744622677f465a77f52b0b8de1196b2c76fb1863bf7c5b918c377af572167ef79be2d55685d2b6ae7a5e886c71ca565ee5b5718e9a04bd3796f5fb663d40c39fb861303b9f287a2698e1d211a7f485e710f1e580ac17d7226de5be5cb7de9963d03cf58df8977c896318c3a0df8c6381d737b1c26cfc2a043abf4bb2af4ece7198d974da9fa37fc4375f875949fd1207f3dae411b5cc202b13b1da423b393425633b9467191073fabf98e16135f5ab8cb8958e28db96a1bcc6d24fe257fa42b561a16ef1cbccf46acb1b90a85863fadae1d099a5974c6e50e4ff7e7ebcd638de0e3cca75fcc7fd2241c713ce6afc272e14685bf62556877f9bef33f489f35f4767b7838e3713fd32265c7ef98389fefd673644a75abbcd11b66a6630386f22d70c74ddec36bcd8df3d217943a81fb)
(br 109
(pk 8 21 0x2ce9c7c9f2bde17798f3d2f51882ee21a203fd8b39ae3217fed5d34c75335763038024df5f98ef19fcffa24fd890f01c85dd2e61f6701c7772e51a16f3388079460ba886f2b43debcf11f26bfd3ee3b10bbd6bfd7c31e9faa62ae9b187eeb81e243feae0badf9605e15a44403c97f1d8e7ecbb516386af16a71c89d726bbe26b5077acc3770b54603c6158912b367a74bb2c58dd5c64d5789888f4703b9bb59f3d9fec747eacce49a770dcd2544f9df4d1263bec0e319fa639c81cc4ee1c31cdd8f4771d01e1b97ef19eb13b3d0f7ecbb4776c620d5eae7186e71b7c6ecbb52e226a4f81e7673f43a31ec73f4c6ab1e9ed63bbc91d35fbd68765d10d)
(pk 8 25 0x2d7ecead7d8ded98377fbe66e5638250bbbcdf01eab2f4b4ee841a4fe34aed0d7de112eeb12d63037cc0795e542de870cc677e72d77e448995eeffb39ce0102966cff0d10dfb5bfc1a44b5b0cf092347d66e893beb590b66851b5cd598cd9eaea7f655b734463225efe9560e03a245cf35aefcfd39ca58ea2fb3cfed5c25e33c234b99fc7761f84c3ef2c76b932b0a75ae10bb8696381e57b0f3ba26bf98e53e9a08ddd96b0c7fd518cb71309041185ca2af02b0d3f5655f19c7ae217f5ce770b875c61a023fd51eff118dfbd41d2faca9afd7850a857abbaa7c176911023ef5fb5)))
(br 91
(pk 0 0 0x0)
(br 157
(pk 5 15 0x67feb5f0ebec88e9afa7b40ac76cd0b0b946cae7)
(br 104
(pk 6 23 0x3be99976f6cccb876ae37c6fd3f113b01e42ddf44d5e17a7a249d8129bcfe7789fe6636ae6e4bb50ea21723e03d13ece27d7b5ca7951523756be7b)
(br 103
(pk 4 5 0x4ea5e7abdfe7f8e3a23)
(br 146
(pk 4 7 0x23df0aab6b954d2a663)
(pk 9 33 0xa32b540da6ab22ec721ef5b64850485b129b1896a32cc89a4fd8acf7f9149659c391563839faaa56aac7f329eb80e533f6c76c8e59e2a8a068e915f56fbf0b842afd569a1a4103699179f796f799a5fe4baf35d6f0e8d99c874b20e68b79c2c39b1ca3157e6e33cd1198f361cbc66863846308c73be74cb778235fa06d756885a07ed2fd968273b497e47c1cd05e8542f632277863bc616694584edda1ce616448fea28cffc6158b164d2ab81cc73fe7f93b298081cf3c2a855aa209cfe7880f07337ee6e7feb96b3f8dc89e278c2cdd9b34491f0c7ef37d9688d6f9a0ddb34b08863e5a8cd992c1c69172165193a69071e99c9093fae7980a68736f44658e8b4d79a235bc9d8023765d9e651ace79e62c8e511f1a2ffcb1cb7b72f3072c75f9be046a34b9bfd20bcbfa6a269789e79642f575f42f94771dc8fb67fe01458236aebea17ac70e9a4a34d29e58101c58f96cf22ff48581e07115997448963f39170bccb511b9fb6f011618b85d334822554dfab7ae2594d3b3847294cc70b8638461fc44591518d23b41bc2f01e8965eae6f04b34963dbc379b20a37f511b9cfd519576aecabead6cb2c7f151408762a78221ca17f435716781cd78b446ff79823fe961151bbf5f)))))))))))))))
(br 119
(br 143
(br 153
(pk 8 26 0x16d940e6f95ef63dfb01ebe8a6d98ef6f2df78159e9acbf7750b04acbe65d8bc7b95b5f3ee98473d0349ccb98292c79fdecf6755169f77e03cbadf34bcd96f4232e51659a47a7b0f90b4b8b89c14af5a15afa68c7b65d1a74a9af67259ec858e38c777008b4dfa6176c917e502a1e6c9777abcf63d588432e8bab65a1deb67a8fe8bb6d163d20a1c1f37de67b7eb2a8c3bfec5a175e9145e519a63c1dc2e0eb15bc078cf74b245f7a53d901e5c0a5ee79749d95709d62d901e3f07c767678ce05e6c7fd7de6084eed95f47fb781caba2f3da5d7a2aef351a167ae2c85d3bca558f42ebf79918a537da3d6cb1cb258b9bdd78439eb99df7d98537bcb1df6f5f499e118b647ee9b95eba6fcfb16908156fe316fbb145fa102b3c63cb9713d76fdfb7)
(br 165
(pk 8 24 0x2163d7db3d5655c0e8558e7edd0ae23021bbbc5d232eea354bdb2056dd4fb8525b4a22b3f4f438e85846ec790bbf12bba2e6397a6889afcda5c23f64bdaf9422d4d7c44ce58f7671afcdcf12ffd5d114b8e3977bb497a8c88c696a7b489dc0f6cfd4df305797871f2ce38955f6075b2ce167988845f677ba25c7b8c7128cba7e9708fe9e715364d80463fb9798f4c2ecd4be294e5d1e0b4aabbfbd5f61b9f76c5db79e7ef9c732e97d6b8cecbfa814bbcdd59e6ec22b108a68f68fbeee9a5bf01f5d152eea1be440f6cbb1e60697db8fd8f4baeadcb89f81e5d117dac72de5640f787fe6630960e8b4d0b350bd1)
(pk 9 39 0x1fa5d2dd8e97424be9d8d4e24bdfa33bd6932ee58c722b5c63a5c045a166869a14fd71a5e1ba8bec07ac781558ee31dc7ef8373505757988764cb2065ed76caf52eeab1d44d9630f8d5c6fd79ac715cfd03c7e2d38ddd754556f7ee2445d5bf4b14079b942f1ad7d23f7acb1e92db35f915ec9fc7676be57ac50a6cff4d7eb73eb3f8083ebbd5efa230037bdda289ed7e33bf62e53a88be77aba4ecca5e8ac542196af55afb140ff4a95c5bdca5d09647d4cc6beaf4fdece4fef32bfa5d3d6be0fafd0a2d7551865bd01f1467798b863f78ba5604ef5d973f506370b2a795a80e39dda1e3590955f862b0f8c740d11e8f60f86ea794d4f307e28ecef7d1194564ba6713b3bb5ffb1942ef38ab700a04551eba1bcd0ab8fc9603d7eea95a237ea3d2e6aa64ff7129ebe7686ad9d1b631a3cfdea75851ee0bceb4ca7f65d2153b1fec9765ddda7e98e0f86e47a5df6bf6a750dcd4b40100614714d18eb159ee4374bf990bef9fa1f80f18f7488e89a86efb2ad2fe60fdc44b2ebbded7e1706ff6ea13b6b96356b9e3d35597b752e6dd8672ed30dc31da90fafa233dc88ac1f227cc0781fbf514bdb3265ba617417b5d2ee34579a89a8d63c4ec07c091cf)))
(br 125
(br 114
(pk 8 26 0x1956e9f9bf6fc554ebaca44166d911d8b62a39fde77e59a154ed25385e536532eeaf56f0701e8132a9e5682f2ed44613bbdef1cae6e338d61d90bc2b769d62e323e11bf7b196bf00aaddefa34a987647d7eaa655bf11037e1da3d7628ee7b01efc3e3d9d16fc5778e8f535b43bd67aeea175c8158ef1c5701eb7aad959f861bf75035e26a2a15de2dca0fb5d86af74b2d11946044dbab63b2e9efc4074469acf13b61b2df8ced7dc6ff798e74a01ebd21ed637695bf4a7ae394683eb1d02b6b7a59565ba66fb4aff1518eef79a23271c6ebaa23bb65bbf29eb515ecacf5eb97b020b4e439a21f3bcf1ead7e816bade1ba231ffe61f23ef6455e80ff8ef6e940a1ed7a73fcb3865ea8b2db5c8a8c7456bbfda565affb)
(br 102
(pk 9 26 0x9d9f94c203cb2b9bf5119362de4446c8d9ffddc2da75583fc3909ffc67fdcc1fef6c7799ff3e137653eb1ee93e72bf2aaac01af4b2fe9b2cdca17b4a4dd3e534b5e879fad2df4c999eaad91d81de530ab5517e69f03bbf871fbafa590e4b82f165e7e39b2af7fa8c9a8b79146637459abb783191b16c9bcd3a7c044159096bf52c3b8c597cfe53a116487ca6b14a59551ff94bd01771b2ee57c029a03de67b2ee50b34e84639557aaf070f3fa5ba40ea7d4a8b28b4fc088dca3392ca3792f67de63ba055e8d4d26dbd47fdaf87ccacf5d7578a34672577ae32f40f449a5f957ae2cb585d7a775df21d3a55fd8b2bc77f89d1ea2659bfa3d84ee91722753262d4fd8bf5ed4d28d368ff327d6258ffa887ccf32a96de184d65fe4deb6786bf0993d2a35faa696510aafb9e15ff12da551e97d8c4ca2e259140897e6bc5bfa484ef93708d7984a7b253a583e8b03a9da04a37f9d30e3bd72de0703ecfca6bde8ce5ecfbc4c7caa81c3)
(pk 9 32 0x3a496f6f08bdcbfe5b9ef1c54ff9f71f4bbc447ae965ad8c03fc2429c963bfddc774470b2f4a3ba3fce4c72f604ba2317e4bd3484efa6884bff273c90579e31db2ba1bb2ae64277446b1d96277f8e5a5af1b3231e3d838bbccbd16b7b47c7b0e6d2b6679b1985968f206776b7beec4e1ec7bbf7ac4fae3da6b1f4acaa7fb3c38e37603c4568d18e85d9966d28572dde05ded7aee11f10e463a4e68d115b4aef5af2ade85f48cf33e3536f7d9cff816aff61dee6f2ca694d0f97b8603d9637651debcc72f142c0e0f8c74463388ac11aded5da546a2dfe1db29f763bc29592cd36d36655f8bff37768ed45f532950e5aebb7a08de44ebaa8f978e1bb5707342ce9f14ac5c5e86e47d4eef65175bd4674baa590b9d82e3de5f68efb33ed0b0ddd57b563eef44566223fbcb03bd72171a3516f2858a871c9a2e28f2a049b6b139d6eaa896d24e3e18ffea796b9a52c1c4b6b80717f5a68e411b2c3b61bbe3ccaea88cf3b1d8631d7418e554679eb9dd7f360c7f653e8b217f62b98cee3bdcd7ae32a9cb0cfe426c9dd71b1c32915e78dd1a25738e22bba22e6d74c6879651a42c355c46110dc39cbfe0751b74cd7fd)))
(br 197
(br 53
(pk 8 25 0x27ccf27cf381b990ebad659c0df3fd9c810fb28441f039672be31ff29ec8a885b2ba970089c5a8163e1111b3ed7c56e2d97fbc3e4b99c8b1cf0956b3f571ff7910b1f6c8ab5f3fc652f0227af194a8cb3d74e13be49971158108ec9ae62397fc59e16535e5d4c45a4de24b9cbc885672299fd6c9b21f2993cbc8af28581d6b533cb7c323733e6c443b446e96b137ae657444737e2365d023979110f8b3a992c724e728b3dc9166edeceb583e8594fcd0f1ea5e6b9390b4bc6c8a231e5d15cb3cc461c8a22ff1cdf86e5df24bde667f668d98b40bfcc0d3e422d4bde2229a0fa5c72336c21f3de113927e60951aba9657ab933e2734732ae27663e59c139b281c2b1651b6423955087dccb3ffadadd4d02634bb5c4e2d2a91b2fc3)
(br 44
(pk 9 29 0xb1d3e00c092f34d9ea44234c774fb64775d58cdf21029645f6a6371d3e4a80fe781f8179f319ee3772119de6d9f7cbacf8d18d362c87f0c52bed9a98456f0468b7ea721d7ec243b19bb443b86748bed5b862a743897151e3b076f23d6ca3c3e74e948b64d3abad2bec7af3127b6b54e9f588d5be7a7512a70a67857f3c46fd0ef0a9ded5bd8eb8fd7713becf3754e327220cc87297912069b755d79bdf7ad4ed0f216347891cf3ad6a92f4df213c780e7997c086f5e2bc721b228abf4d229540a3c23f60ecfbbf47a6c3e791729a07c2b780f8760ebf9702f14cff93e469ee5ed2ce55c02b88d687a2f3cb9ec8b31cc816c839faee7987c8472f7d548a4543bda1b19d2b798b4968ff09544b1d80fe7eb881ac8cff0ec8fb873b85fbc2d215898d0f115b659e39a67ed799ef312c1f4ad9ef353ff7e99f7516f2af1981a2512994c8688e6e86de6e906fc2f129cda5c66d8b584ab12ce772cffb5f13a5d2f5bc3)
(br 62
(pk 9 26 0x1fa18ebe5e076960e5bcf59e25fb3bccba1cd6a9a4078a1d91ffd35d5aadc994b4f1ec65c4b3d227e88ac7a4ca971ca759e9f77aedfb2c775d08e54badff65df23f4d74bdfaf676af95f6ad58ad28f574270fbbcc9e5e63d31a75de47ceed963b4bb95ece25f16fc7b4ba1556696791f658f5fef313bbe2c3d13b5fee6c4dbb9638462c9c03ec45a4be359e165bf6b0b61621ba25e45b37989ce4228d7b3ad63919c1cd745b3d0b5d8108acc8b89ff35c45562158d0380f16469ca7554271b857e59edfecf34b66077e918f12bca4df4888e5b32aabc22bacffd2047603bd9e61f7786e4503c79e72c813d1eefce93d83eca8d1c98fee89e1b653bfc59f25112f35fe8151795902f2bc8545b27753b9b10257cd59128b2aa8b3fca9afa581feed1da7997122cf4595404598d14e02ff794d8c53a3bdfd0257ac5022a55c9734f7d541c11baa272038dcaf64cc72f3ed7f6c6c26fd677ff215898c332f5bc3)
(br 80
(pk 9 21 0xa80e015142b707de64da5ed80f34b716ad9c99407bb1a115d16bcd1bd4ff102372c9106f6d36399f14456afc27535f79a9dbbc240d1a118b4d96f4436394d7b057ab3cb2ff1ca6adc7846bd8e5dea36ecab640c374dae8f4c845fe8b4d22e5d757e323b9c8b86503e9d80bceefd5d1da0707c939db86d346473e4dca3e7c8faf24c4e8b2bca94476199a5794ec77748df08b789574819c9449f339e3dd009ffe11c93b35c8534bb168d4fbc2768fdf1d1620646c5abc726b7ade10721cb382f22de574b1e88c8b3341fd1a724ac1c5c158f5d4fbc2bfd6a9fe591fe563d0b784ff9f1cd5c52689b3eb75300f938d37f5a557ab54fd8d26ec93643fe8883ef28dff32fbd1e47aff165bd2ecb07c2e0fe97328d7967685ad9c8b9bba9d0e8f7fbc3572f)
(pk 8 22 0x32a9d1e85bbc8aca2ecb1e9af7e6bedf329399e454bc85b21767e57527f77cd86e03dd1941ccbe59eeaff4bcd34c5d79072c8d9e60a99cad94790ae8eda24bc12cd390b4fd0966ae9e764025bb28b299e6b590841c725cf3c1bcd2ddae31ccdf43c199b2f409fe549793d79b249a74b38d6f7c0e6fa3989d748594542b1639550c86ee34bf0cd74bcaaba4d071cb0d443e5d1cdb)))))
(br 206
(br 53
(pk 9 26 0x15ff1e3166bed029784f5e34ace6476d1cf03a5ef240a5e43347264d4cd29b1e2267bd6020f89ccfb596f2bfc80b0b58e2a4ad94c8056b0e49e29e465f7165a19f144e8b5ead65b2e3ce790ec38155a2876ff1b234bd110df3d45e516f59affe8135c97af2a08938ccbcaf4b8d897fb442859674681d2f79ad6393a61c4f14df7af266ba16854086e833ce5c3e7d91f1e86d161ba8dbcb7c3cca4d9b34aadeba60b52fb8e1d885bc07fd950b5d4b8e5e4c646a273b894c465e5aeac43cbfc4ff812ec59eb2945a8b21d72e60a30b0d56aa3ec9716d72a9b82765d3c4ac5d703bd65999f5600c3a5df61b23e4b876ffaf4bcf2673c43e5335ffdf61b16c5f50d2725beea35941cca36cc5a8f44a1c0783e321b4bdb25d955e1c9ecf7a78a8d6b3c7ccb78aff8540f268ac5c5289911b2e3b65e4b8d9d44b759758eff37d95b3532267baa2d2f1977b2f9fd3ec1191efb25908e4db76974beac9cde356279b48441bfd83751a625e55f5625d6929f4f8e7daadeb1b157b3779a61c4b1d8ab390397d8f7934b75f67ddec5b7)
(br 71
(pk 9 32 0x77796ade3af5d2b595637753dbae8f32fd82eea3df9bf472b79fb4d0b21f16193cc66689cf3ff26e5bb077165bc1c0e3dbd4d2ffa7981e0bdac593390ffbca1031687e942b4c2564c07ac72ce055add5732c90abc6767dd38de77b147525b8ff52e9a8b1cbbc37650add2ad5e8b7a5d34b97eedccaff4dbabf40e1ba5e050f88b16ba3d02af5a9159e42b10ecc6052aa5e07cb70e6cb25bb26e51ba41bdb89dac701e0742c67799a45a978f5e107d026f8c92f6abd4794e5d136c03a3e298d168577a16f0af48b74bd391762b285db374b0fed6cbd6b0e0ae52c81c377502e1d8c5031774ca074267e19160a5db63d9c916d46cf082f359516fd3be049b4cf0ff94ce4397b752683adc81ba67857ddf16815e7169aff1476e547b650add75351bf224cb99ed2a6116a1e83409644ef3cbd59de412ae259f0c768f1cb37ad7f45f32dd8c341ab0ac3c5a830b5670ab180ae9e6632f4a9265bb07dc659050250df3d081bff8380e636bc582ab7a04d2637903cb3a3dfa4fe8b537bb2bcaa129cd1)
(br 176
(pk 0 0 0x0)
(br 80
(pk 8 30 0x2897bd48f9a8ea8ad7cd63d02b7e7ad96c8b5fcf0737bee358eff5f5020fade9786eb6bd0ec46dca20eef08846de6803e29ac59de3d8be51af901ddf4c44a175519b08a0c439323eef2bfa4c2e32cd4c934295ab7f10db815e68b676ab971373d5611794551057524cc23d1b19ed78a47ddef5897ff42b5d9ea29a83171718b1e77ab5517d34387759ab0df844b971f1af64d7f29a6c2dde5343c2ae64da2d133c76bd3daf5a2bcafe40c7ac987687224ddb10b3eac772bd668b43cbce408a34c2a376ed0b268b4287626e0a813d7de1722d46bfa1d565967badd)
(br 102
(pk 8 28 0x1fa2a978e24145b8cb37be3956a85d7fbd0d81c57cc47246e55fdfe40cbcc7c7126fbe03dc68b15f45b8c3b46bfdece56c4d758e1863cec82e9111885de4ee0241787363060b362eea31deac77007fc015788a06690b5caf6b95f591a58cbc319a0b90952b558199ed70b9ac311dbdfc985534726345bdff31dc4698b5deb1679daac018b71ff88555069b87a4dc145f56631eb804272c5dcaa0d7f55986655eaad5ffe2dffe727b0ed072dff6d7f58d77dff89cc6551c87635e4cff1cafec9876c341aad63ef934142cd87626065541a2c592a0147abc97b1815a56ec2a1df2fea5d1e3d9f2990dad61c83a2c6383e07d6390b4af675bd2f40fd84f7a4bd16d4bd37633f28b869f3223d81c3584e7e415b1c457a0fbecf624cd22ba508c5d12d)
(pk 8 22 0x1c6cf145e6972d40fd9dfb3f8b26725e5e519f6a23dff329c9b3359a28ccb5c7285a2f459aad6d28f43b038232096c787a6aef3481c65a54bdb33e6c223a68fda6bfc1f4d9e38b96394a37b0551f7fdbc23eef977ada5194dfe9fe32359a77e7ad67840f08dd6cc697bf234cd5d9b676050b5dc3b4086e4bfe83eb7bec9ad451912ac0a215ade65bde353d3efd64df49e663c302ef6116be41eb54bdb1b))))))
(br 215
(br 62
(pk 9 28 0xcf7fbcc9716b5b1d749b5e7dff807f98764bdac9d67afee38f3fd8f9108e4c6aaa67bfcf619c8eb8d59fb3f84467d115fb5ac4e7b16a9f6dc954376bf49fecb4d6cfef31e96ed2c2745a8d6f1a99e07e18174bbbd62ab42d737155bde61b9558637647fed76fcaf39187e65e8b92d74769a993fd352f58e8566374b4ad9bbcb5e52cd0b5bc371e9de55e6bd2ab2d7e33fa112680af4d73b95408b42de30a9938e5e31ae9378b3da9ad5c1445ebf98cf77367cc45efa2e897506338ca8bcc0af7cc65dc9ba4e4d75fcb3ff1627258a5f3c6b0658950aa3986284ef804c7ae02939456b5d2585cef89cc71a58a350401ff55d79450b654bc656b3531e1c50725532e78f5450b164aafcee7fcbc9781e31c5856ec53ff0c56aa6a5ef6973bbfb22334ac76caeb59b0c7f69ad761aadb258e79f65aaf799a46ec724b654ba6c651b6c015b215d2c9ff94d5afa2c59220517f5b00e7cd164aa5e7dd596ce458fdbbc72f0a5e4d2ac36c9df418159d9c2853652f5dab13763214c6b77f773df2101668e49d703cfaf1b)
(pk 9 28 0x15d70c9a73dfabd5f86e5e8edba458b936519e865f0a2d6b47c56790e642719ef5566f86ffe33e6ccb7405b5bda852b5406990645aff7c13c517a5b9f862fd86b77bfd3c60ddfa5e9528c5a815d6ca2ccf3b4bd339fa59b9b8d86aa4d26c4e172ae8537ebd0b43ae9c9e15d0dcd2b716a3d2e8771937e6859be32bdb66792f659b7ead66cdd71ad914e5d46cca00c592f9ad400ff1d7a42ca3b7fd568599f02051688acbd01ea7654df1b39e639d3fabf5d329c855b22d71a166fafc63ae96efdf3545d11148e791f5588fa14e8ce5502dd38433ef9571da88cbb95e6158b7191536167bedc551abd5b798ccd26dd4c9993611392677011086d640a8b79ec8b45b432f12e19e5ebd195b42855fc9bd9309dcb3fe23e5dcf537bee319ca36befd1ead8abcfb77f9e633ca946a53ff5f8a5115052235bcd00a562c8b2f8f07a5a5e8b9ae6122c3904a971d0fb216f19fb352f10ef6ebff82dabad50f61437e103fbc57e83423d67655d0b4e9fe8b64e9a350a6be0a4df31df64056cd126a5eab323beaedc42d9f7c1b77357379e78cffd64d457e1765a1d1489fb747771a163b5b34788adc078ce7850ae8cdb394b))
(br 224
(pk 9 24 0xab397f971af4e3eb5946e6d7c930e493367fcd9b9a3dfaa29c7d1187c00d7b26612946e35a04ffd735d6ec0cffeb9098caaba54d7979ef829eb0e50e2dcb163d716971914b2f15578b6d96f8c8b4bdc62d02b5228b9acef7c03d0808372f5acb28316ad9540a63c30b9ec9a367659c8f2d409aeee53c336455e60b44b72f2d9030f3e10c6bf47646a3d020579987df239fe8894a35a99672e3746407ad66ac37180ab5fae7def8d5dcba9dd7f2536b89f8df6f842718eb637603c656b3b8a6832ca1d1cdef80f0dcee56e88e53651e552acb5023beb9e60a71cbe2c6be4d3ef7d6d1e59515a741ad0c39ae2eef4591fb26be767861429406ac8d156c90d7a14b31392655ce2b53b558896ec0441af31f215b7be8735f645517eb0052f309a324cb21ae1cb342b3b77ff0ef2e71cdb260ed08e2ba3d44a1d5e320ba6e8adc36169b3561db269f44abd0e38912dc9d5bb0b5dd734fa34145996f5543a3d0b5d3667e289b7852bb65bde9148817d628bba16f5a7e23394b)
(pk 9 25 0x750de3c642dd8bbae7cc0eb6b78ee55f88f4f67f956be3da8cff28c5c2b74d4446f6ba4e7e8abc4f66e485afae81fa877ff78cbe28d5e29785c4ec551e47d3aff4486eba2dd9def56deec25ffa5bb7fae974a9960eb5bccd1c5ca72a285a057a0fb65365107c2ebdeb92164e1bad6b6cb10f52d6d53aef5dbf3ab7c8f4bc0a70bbc8a72b71633c63a7d6bef79bf4cf97455d02a88d9b663e5bb13bf46b2dcd5ebfc977726e5e727e9dcd1b27e11e672a31628fe839119df362e3bff63cd75d6ae9b3f557ad31463b8737eb9bbc76be97946a681515d171dfc25fb525e6b6f7e9fe33f50396b26ff52b1c85633f82e9fd70ec9faf2bced354080f762805398bf221583bcd95fe8b1ec8b751aef65f257cbcfd8722f56586ea20ecef7e3df84af811e99e8b6a67bc386354bdb1b3ab5d5ebf42955b2b6814d4bc63a5cf101e5cc89a667cf5a2b4a47d7ebef48432eb6cb750cc7a8c7b3272eb1cee05647a687c21fd6f97acafdb5859faf922c6eefb7)))))))
(br 140
(br 118
(br 117
(pk 9 26 0x12b8b5ee907dafaf433f561b66d75b1103b7ec535d5fd44b7b12dddfe2077aa23d8de456c81e91bfde1ac63867a3fdeefa21696436a6ce1e04e6bdb8a1e773462cfc76becf15166c616915e87abd8b5e2be16f1c7a7b1945ff97464337aaa7ac0be24688ae886f7ff38cf817388ad4ed63946349aabbfc8d51e187b115fb516636ae28f6620a57d2a237eb8c373fadae79fc6f3da25dd9351a2a69af67b8d7f749e71535128586f43591c7e6414d46c29137a8b7f9dd867e71467fc0b5f5f1a689162f4b26a8bd6bd6a2e579ab5f428caf5d5b31105a7baf22e1657a8d3ef12a8c69f6cde91bce28ee9e243515ea1633ac773a5886b8b517096d43e453b94ed5b31185ec35bab08beb747fd7a2cc2f608d56e9619ddde693544a3e408aaea16ab37d45b3085aad5b0d2c8591367aebe8c9d496c33d12e156ddf23)
(br 99
(pk 9 32 0xa757a16fd42b07ce36cdfa1a7734a2514af679843b4ebc722ffa46f7c91ba5961a106f6d8d3b3035ed7d0dfae861ed966bbbb4bc57a85cd9d12a731876a20fba5e11da339dd355e696f8e365c587606ce9a535feaf749fee96cb2cc6eea20e28db3ef2dbbfc406a0c3a57ebbc742d4e610edecb355a15441190b695b42b6a4fc2f0dc1f30ba4de47c67168ed58e31c2ce9708572a2181e33cdfde67a68e88a47dde046781bced91516c2c586fff1c2f1ceec8916aae3e6f2257685c0def9d1bfeb3d67acdeab319845a07ef5d69c5d93a7e0137defa6ae886c63d42c3b6cff196bb457ad562d77f0945746f7acdf01786e06aadeb4516ecfe749fba9897ae951451ea16ea1d7beffaf01a89bd1515c2eaf78e8b4eba75c19f5c739acdeab5386ff7c76876d79395e8b6b9845daf1e463bb7723efb919eee41751da83ab034de03571e146b19cefa16a2416bb9c633af59af937fbd82d4ee598ce07def5b5fb)
(pk 8 38 0x10f42c8d67a198d2f150dc7a9a5187616437cf0fd8a42f3678bb9ffc1f1578d78993c54474c31afd167c0f84f0e59cfde25c282b5f7421fe8689c858ce4306a6bc454d9dd28ef481d728f5097162c7545b9d2f8b73a0c6b1e8c59db260f965ef9852b519163a55daf8ed2ede86e6799c03c5c097f4adc6cf0ea05afaa887aba16b1dd242e8c56cdde2737cde517fa1685e37b4a2a9a9781acfbd1e9468b7708b7a6f26a1a17bf437cbdde47d7d28da9fe6bf3bcc0ed9bd818c2b429868ad96ba0d9d8cf0fb66bdf6984822bf3b930b4c717267aee88ee37b181f3b41d4e838cfa35e79cd0fc640eab57baff8a8409f9bc34cf6a9786b83d18bfb5b)))
(br 117
(br 108
(br 125
(pk 7 21 0xa60f1667e53080f39d6cc23b3480eb77e637185f9da95d3a201e17d242d6dbe7ad63b299c95992161d5d28c540ee32e9bfc4d9b2c0795f51464b8a7398dc69a32a2378b86f510eca396caea63be9d481ba85a8a1e8df322bcc15d9dd409e23b57d2ae5937dc73eff03b0c67fd)
(pk 9 25 0xa6b344a2f3b5d17b64a773a2d0a53b56aef14553f59aeafa1ed98d9bb91aa69a3883a4159f39cf3ad739fd673937362c73aec147ac74bb739ae79e3a2f514e55e678cd29d1a879572cd4d7a0e3203cd5b3499ce314ad162762a7ae75e625cd4ddf9b330a1ea3b374789da2cf98569d8cad95cca4e77bf34a9dae62d1bf35d2a2f110fbf1974a8bc4d28d2b857fd3f45c9b14958292b8b3c42d175fade787393df85d45e28aa76b9ec9ce6777e8aaf6c9bf7a16b55363229cf75d25e99d63936997656fd271cae4fe03cd4dfcb0d5773ca543db213a0535faf72ccae08d9625fac9a0a458394ffec37084b42d3a69366a60fce1ebccae16af4863bae77765dfd057bf9b1b3308ec6f017f53da4b27f24ce1b8f8632cd77666912e25d3c0c5191259926f320a4e66315606b8fa1e8bcc2f1703bd39d76297f42b9c3fa9b8ce7428b566d964cfd20a74a8c49fd0ff5895adecd15dda39fd5f3cc4bbd7e98d4c6701e4fe2ba1e2e1e3b32ba9a240edf359f))
(br 102
(pk 8 20 0x35751a169b3cc768f6e81bf5f431ec887f3c28d4b10b23741fc7a85de8e7cb518bd5ff495773c202cd4698d162d6c9b96a4d115eb9cce4d2ef98fdceb1ddda276bd119f1139e8587441ec876cd40904eebd7acd6eae39515db21d3bbdf08a5773f966cb208c74ef59e8f59fcf82e9f65988c63b5457635e1f81d9aaf431ac95aa94615e90f6242b4e2567a5a1fdf8d62c5daadb2af0ed2cb14d9f12d4d7b445ebb8ee1f19f9c1c02863cfe133e1e82b268e87f4ec07abc439b0fc3b3e468fe308ec39fdf312df715e926abb1c32f4b78ab9bd4edfa6e42a2e3f0fc7f24ddd2b2a8ce755bd2cbd9f0023fd7887021f991571de16e958e9f579372a9369d4c22f0a58606ee55b28b1374996f3f07ff)
(br 100
(br 125
(pk 8 27 0x33d29a67eb944824ec77fbb3a5ae7671c4dcac8ae9f469d258f950fe70c957b49ae78b3a58cd75d9037e103e932912a3d7bd08394c646955d45d58e943f5d75d59669514580934e9b8aac3fa35fea2cb348c656bc7ae043acaf155a1e67f3a17866bb0c433debe638d7619877a276b28b46a1e011537c3f9872b65bc545d78c154134af43ad95fd9e9a74ebb8dd516a2d7d2c58ee3319677719c07ae8b3ae42d2d38e1fcd78b1dffc456ea65d795e63a891)
(pk 8 24 0x57bcdc0cc0e693554aba9dce79c68bbcfba7affc0ecd8b366cb518bb3aa6fbb6ae69046f1ded2ec5bfddf517183a8592c625c6bfa4f5eb9d2caf1d17b8d449b811af52efccb2596651b51eeac6bf8a2c4daf43176d736741af72874afd91644e2d5315dfabaab349b394a776d987f7719193d70cec0dc0efc892177ef1196cf9c95b65ab1902d7f0c4dcd92c8a906bc627b808c7931666b277fcbab5aaa1e5c405ee064131956697b178935d8d1eb8bdae2be785da8f9cbf35d2f8c9b867bb59f1761ea8b8d7f0e96455574e1158ee4ef9c0ed3912054fe6206bfd730ccfa76be9fa764297f01e81b81a599e4333ddca7f3789ab5cae54632d3b5d8c636ba6e67a698dae571470cf5f8a1e630297679a7f3d66cfda3d53d71e656ac2be59a9ceef1be1))
(pk 8 24 0x7798ca353bc594aad74accbb78cb78917037adfaba606959556f9f22dbe071dc864b79bb2b5d6f2aa88f7c2d5d862565994a6ce9bbc287bd67767a2c40e6835cd2df840e34acdaba197ec61c33ecf45981d58965a2df369da862f10e65d6553926c33b8ae229af090decea45e56bb0d44d285ba4867e008fbd0c9c73f229585745876b7a5814625188ad1a6caab5dabbcdc2e9ff5cac3d984374ececde26f81ca323ecb3a52c3b2deb843b74e441cdabade7b2aa2d44cb42d0a0e6ef539ed6f2eaab5f2b0e461b3975fe965d634dc95bc7c251652deba17b5f7769de968b3b84fe2570abc2f607a57788c7b6777769558734cb27d352e159fec31d7288efd2318ec39a5196eea1886ab24d065d4b6bb0dfe77ccefc243d77d6157ba79b))))
(br 121
(br 123
(pk 9 26 0x31909e39905fd68911266f50b0ab4af7deb26e073515efc33b7c2b85717d9aad2316fbf06a0bdabac73542d0627dee501f2c038b84a0537c3707cd407b7a5ef36548e6ceb9224e3f89566b4d8cc838ceb148c17bf7be979467722435960fa16bd40ade6978889aa1887a835d8c6746aff7ef59050b01e2ce9db8d3a2fdd50b632bac701e143a0dcaa790de3ce4d7b02b3a7a0af34e9777ac740c791cde71660a1dd0a57d061d9afcfe03de3c64d2cddc89fcae40a55c87df075a33c569d7b6c43596677282f0f45ded673676852af05671ae255cb34dd932be8357a15d334c9eb8ae82b26e31ce15a732c5350a9d9df7ad044133bd7978d488ddc54aaaf39d3d131a17a320aae7cc4dceeb788b5d0a68de2836cc3d8581ce9bf39c3e5bda93c4f076dbcf57a40c43d5cef9a8b34bebf3b536339d4e2379cae5518e9d80f4d80bc0a9d2be06bd9d5df234c47bb10ae1f10b5086def683e852bed9a35dd842a8588d5fd87a3515fc76ba15eb3c6466b99de6315594f63e1)
(br 99
(pk 8 27 0x176b59a3fb086835ead736bcc21d82e97e32238b0463387bfb5eba4a5d700f9da586b8462e0f52e244563b4f69191f9b0d7fb038cfd297a631bed5e17ab05cc665fddf87879c617ad17aeab26ed9fb0af5e4bd3afa5292c979b0f9f6b5a698c2ef686e9b5df7cd74bf51ec86cb5fbc23f519a49a4353458ff289d89651df3794aa606ff7b32241c6369298df38e03cd0464d3efa7d66ce159752cbb2e2fdf6d973ce3bf4a375cb8f2c9a2bb652685e5ba49318bec572cc8194a695ad932cbcded0ea7431d3764bf6122485dfb18d73bb8b0bb2c37d99ce3b3f069078974a5cc2ba1ef8efb53268474e038766143c576c8c603d6b4d75e76584befa780ffdaad162d27b5)
(br 84
(pk 7 24 0x4581d6f25a6c1f4bdaf8977ad5cbbd44f5d171be3737bcc86f13d8e74bcaaf121a0d62bd37bcca6d5cb9fec5061ac36babc2ff67db526beca34734acc86778ec622c37cda7aded99be43788ce27f56ae7b618cfe842b5b66eed6ae09cd161bb79dd752e8693656bd65a78c6d4f795e1)
(pk 9 32 0xc60521734628794a217f6ee2b9bc0708ca37e956969d26e51572f1a7daeeb81fcb2f7d629e2c0a45eb9652f9b22c5d866a163e52101e4b0dd2b23eeb9658c7d48dfd7dda6efc4ddf83ef5b2dabb66858c87ffa970de2c63912638153a104c70469615b78aef5ba934b3308af166f1d9c694de6ce68a34b9842731d9d7628db301f2c1b943f3da3b5963b69193f5be7edf9ed4d63ba1512e2e230f5eae58f129d4acd26322feecdc83822c1f9f2a8c5c0683e07ca333cecb37cbf65a5c1ccb3be95bda9d21ea82b2355c97f1789b16c65f8dc63eed2e9dac37e99c0df368518e88d0b4bc5f48e71bee8cbd69b01ff50b44646f50de542e5fb1ac84bbf0e1073bbf53b963b536e931d31362cf2a9bd631365a40a638b61bda9d24cb3e631908ca6cb3749ae7383c5cbc7ac9a9716d45f66a165d4d59984ef9277a10de8768b1f98c64d2f98bf9aebfa03fb4eb1a4d6a1bc6fc618e5f9e775eb8b4e9036ae8901c59fcdf22c6ee93b917366a4dbdfb4f))))
(br 86
(pk 8 30 0x1ae55eba0e501e1f79b8d0fecef9465355869fad79f373ee1d9962d864b03e57fbff8aff7eaef26835a93e4e3f34f69ea99d238e35e332c0f29ff8dd9be7bfea2c5cff07788a3ba22cb2012a02b7507c1ac379876292b2286a5e4e87d56f7c76ac4a30ed86ca8b32e79fb120fcaa7d2b00b3c7bfebb7e0ee7e9c737c5c1a47c3f20b5fa64574838f5de0685e7c9b5e6a446bfd83ff868a5e6d1a69)
(br 115
(br 108
(pk 8 28 0x17ef70f76a3d72ba3a6886eca8781deb367ed25a741cefc6cefd043131cd208fd81f9b6cd443f07733f94474857743147c6af0a9642c3f2ca2cf70bcc627e5191f42f01fed74cb0e667cade2c98f776f49cc0566982f32c3fe908c296fd963ba642c5199c447a0e60dfec5184a3305e69bd3197afb1e88851315dbb37cd1a1f7b74fbb3746c48a2252699ebb073ba1bdfde3917a88fbcfb8876412ecdf03837e31f8a62b87c6effdef841bb340faf4c837f707f75f63dca0dcb8dd208f41f19039bef16595c099433d11197)
(br 156
(pk 6 21 0x4b07d2ca52297a611f11a69cbfd280f26e56259e937ee0737c5288a5c5aacb431debf5d34d36a4bc692e635d6af44eff1cbf8919)
(br 96
(pk 9 30 0x33d0c5fa1f847a21f597f3aceded2cc0dcb0e3874e70fa2310d8d3e1ba6887f62de0faafd6c9dfaac0fbbb294eff59f6861b99674fac1c74fae9c21d5b191ab7f84776910d4665c1b52e338e539eef9cbf0e95d0b79996bfa2d9fb877fad56d50bcaa49a7ded6aecb25bc476b6685a237842310c43679df676f6a564b4d5fbec9379cbe53a646218eec8631f2874fcb7bcd627bb6ca7538ed5cf3975c4d285b2b66219f9261ba2f10cf421fd808dda892ffc26f78e7f4e3a89df2ed2cd0616dffb887fc630e65188de64b10ccff33f2ac4b3f31eaef128887fdee9583f94a2930fd9e1d01f2bf98afcac86e061cff4e5c4a7d7c5720fafec3676af58fcbb5865d92cf3ff42de33e10df76d293e1f3bb10ce396751f7799eb10efffc7ef124c3a4bf0994bfff979b1f67e85633a71d4ef7dce95946d2903039a4864698e4b35ba1f81c73f88ccb65ba1fa0883fe258dc4bf7c19c1f1c7e31b30ff886387f96e37becffbb06fee0d1f487da8cfd91ad3a31a9452f7b2bdf18e86799a91f77b5f28d7ef122b1e8f7ca5435d6cdb25d4b2463acb1aebe3d115b48f0d5cb91)
(pk 9 35 0x1eb08bfd6285f4b2853a67f30807fcfff0955b20d24efc5a2345ed7d947cc559d9669f4d9700743e35c41cded6542c6ca1ffc8ce3110868cbf8886b7b3b2cded3cfed779a7df79e0744594bb16ac4dcfba5c65fb19372f682330a2f7394622b1efc7e31c9378a7e05a50dc1aba0d0bef2eead9d966f6821430ed12ccdca3e7483bcd0bdf72e9f08cd0463f48c370bf8da249ac70469f48c7e1bc0eccb781d94820fb6631de233a172b3cd3a31c374d67a34dc9057165cb074fbe35a25de86b11137d3feef10dcf4fbb21a2323e6fa161b837209966ceefd5cf52b0f7d67767ad574e9728c6847c2d2b52deab42ceed0a10da916ae0e674e548c3744b18f0e5dd074df9159b9e63221f7abc675880acf33f35c7f7131aec8ce31b9deb3737c377b397633aadffb30c8733dcf4115cdc4a6060e693990c17962d973bddfe4301ee93bcf72ce3071fcc7b6f4bfd87e339546f4434b08644a10e9df24db32cc67a28bc0ececa3e608d0bc969a9f69))))
(br 113
(br 123
(pk 7 21 0xb9e335fe1bbbd57fae75bc1f48d9544aafb4490b8943c54370395f2953ca7f5a89d35e91886acb7e52dfde48fc6f4268bade27c4afdde4fecbf61d825a203c37813f42eb7cd9f6ab279d3eb6a5131a9dde6a4fe857e1)
(br 108
(pk 7 25 0x27f25b2ac70dc2b6f42cbff333fc7f5ce15ba7f9e7fa8b2a90d13c701e2bcc33894571745839a40ad715d6f4eac7738ed07c7a0defd7463bc48b15defd101f2b3e04f12896bca2a8574b36799e9afff3174a8ceff6af172e06e84b302afed73180e97bf40b9de32f1fb359482f33098ca75dcfbd19fe6a767fcd0dd2f4593f9851bf64592f4b2a9469d2c8b5f66346a8b5)
(pk 9 35 0x5521ffc316ac4d29d01e77d9ed285c936be1b8eff98fdeb1fe16e7ac5afe1f84c61d87afeffda525c5ef4f1cb9cb966bc97f1113e6677de1c75f9b164ffbd91ae855ffd1a7a15d3abfa1e552e79f027fb0d2c2a5bc0dc0f5e54b7e1a898dd7f4cf1d42c97b5f79a8b9c3a6701f1f926615fffd9e1fe1c081dcdba4d553ffec42f2881cb9eb1c432f05da49787cc3359a58d33d1ababb08dffc35d0e814845b44a733d63867a15e47e10b5e557a6d2cb7dd0ce61e942d867f83a8bc20fcbc50519871a865d02453f28e79d2f33729d4d48fec8d7e87d74452c8fd350b26e54bf0c81f84a27a635edf81db73115bd63f1e9697688cc7c960719dce2ca057b975c9b6bf188173cad2eeabeb6645170dc7a1ffe8f3ca1b87c935cc3fbf4bdde637db5e2c3d517adabba52ebe84a5d4b77afc2e519657a03c6b5)))
(br 106
(pk 0 0 0x0)
(br 123
(pk 9 27 0xf6a1eb2a85b7a16009a8ea5eff58e864ad54656761fc07bb8745a9598cae7867c37ddd94ef888ee3abf1bb21805a6ee41d07006249b3e58ffa1b8c685874ee2e0bc18eec0f0d256632986afc0e890ede6a3299352f0ebbbbd12554f94c343758ef30f8efb7881ade5586fd9dfa528de61d9dffa1b80f08796563a69aa9fe42df3cdc1ca61d1711075a87fa70de17429f63b5e209840e8929f84f0b469d7b45be985ddc913627dc8c3b3a512c7ae1158e7e99644ae42b79b3a67de57885c6e46e7db5224856f5ac1f78a161ba2f3031d9d946399c897dde90f3bb6a2396b7a9b66ca772dff64f8b94af110616613c6f4338dc01f3f710d225e2f1c2e2ba161d07d94fb9bf32757a1bbcd5e2d294ee897d908397e295097be26a071d93e18ce9dc069142a9b5c1cd6f79bc50b5e83f35fe8d7dfac1e8e90bd67dffb3de61dd39e20d03ade0f81b7a2b9be7ecacb1d6f9b7d8170d6aa6c69e186f4bd1b81f4d2263215af9c27fc7f4010f81f389543a4dd457aa72fd3617558e21d6313ebde127c07a5ee36a9c7655acbfe721f5)
(br 91
(pk 0 0 0x0)
(br 67
(pk 4 8 0x598ac0cb3941a0fbabcde2fb)
(br 95
(pk 6 18 0x33f66856b2df74d21bd66f37b421fd1fc1d0ff14799595813987cf337601cde23441d51814f6586f7498d142e2a42d374d5691b2ddff627f5)
(br 89
(pk 4 7 0x6bb2cd03feb3c02d718ef32a0d)
(br 108
(br 141
(pk 7 27 0xbf7af9d7146984b2f6b4a696cca39e1710d34f90bd466cec73d7fa2ccac0eb660f34570759e012c8ed212a16dd83a89a5357eb1e2865c551b66a6d5c2e33afabf3be50aa8b7c3b7ec5d01e8bc935f573719cdfb1d713b8749637ff4cb8a451722ffcd9b2e9996fd3f61661e90768a3721ee74574a74eefbb01e1da7d041d01fc67ed122152e6446ed3e1d8023aa29d71f5)
(pk 9 28 0x144cfba4d0dda6ca3cf74a74676571bfc2da214796d9a2cd9e785dfe3380f0eef2d47a4bbae65df4d98dc08cbf8b859108a2c71910dd8da469212fbd2d9b0d441c6cfcede28cd28ba23188b5943fb8c07ba43707307d446765adf17f44482ec67708c52238b07c8b0722c34cf429d0ec45912dfd32a08070734569463a141a170ecdb66d5c67446b783e1bf1d8efb73d8eb9bcddfa5d9a1db5712ce923364d0f844854134b570ee165d2ef9b09b34472b213ec833a45917f7dda217779c6732d9e0f83bba76870e583936110ed3acfcb5bdabb67c6115d1b911ad60f97607ff319736b8043afd214ac1a5516b64cf59459ab83d139de6226cefcc607cb4ccaa21573ecc3b5f5f673afa0e77e1777689d8b4fd073d7d27ae178ce6cf8d163408d85bbbd7cecab58c75d00a1f44bb166f9eb072065197656c34fafe4d1d42f58e51fd22cac08bf28bcede9d039cf962a170e98e9a17a2f5))
(pk 7 26 0x22b2c976034456518ba2ff4cbba5f404fd03dd48876d2a5665aef9b5707312ede0708d8e0f96715c3716b2d7306a234ac935d4f8048586f3fd28d4c2a5d88e78623b2fe0d1d8a67fd8cb221511210de2997fde651876af61b3ced))))))))))))))
(br 91
(br 189
(br 125
(pk 8 34 0x35cf68f5acdf0e3afa338dd92c8fb654e8b2d7eb790cee37843b3ed64e3e537c5d1e1c701596bb78a90ccf33e4fb37c86b7a10872dd23c3e0ba1e04f2333e1dc5c96d2366014fa16433fab51ef148d12b7b2fc9083ebbfa73bd6b140b64f587d3e35fcd7aad443b4aaebed962837c535fed0b75c81ff35bd964b655fad7ece05f9d5e47cf83e797722a3cded921195182bf68a727db2db2146b23ed7116ac3e1dafcaba6f58efce43c0a7cca54f21dbcd44df71ba4876c19bae6cf0dfa4711694e62aca726b8721f5b79877e27db5cc8cadca29a4df6b9b3a647d6de232a32461da169cb78aae9750c1f5b3ee7ca33bc1c55fdb7c2ed31f12ac54e48ad2813d7af5e4bb732adea6d727)
(br 134
(pk 9 27 0x16c3b2aafe1c82a145b2de67269e2ca1b5c415bba5c6b100a9caad70bc3c551ce59ee1effbdede695b79bcdd3c2d131bfd51786473627b6cc2ecb3a85d17a1f1e028ec7ddb3575bf2dec9fed9f25c50a4f19c0e1d8624f42d947dbc396e635fdeefd754796fc9fe35bec7a8bc9b94b9d8729632e061725ec50a8783212fb89e26ff0bac4962ad91cc384f32b6879ed2e1758bee245db7973e16bfd340e9d73b65126919d751efd1c92d94a7e49c3174ade1ca54ba9d06c99acb8f3a0bcd7172fdbeca74f787642bcecfb3da8646219f25dd291876c65b8bce75fbb9e49cd726b1a7e143590f0b0f3ef2f0c2e2153940a7d3dd62f65947ed3a58aed33ec9c2e8f6bfac5b0dd77ecfba25ae5faf10990b2e61bfe2f3dc157f3eda9a49619172ddf6ff21bac790a4e65355ff90a93f1795f1c266eba3bdfca20a0dfed0f3eeddeb4fab)
(br 179
(pk 9 27 0x3721484ff42957ae74712aec304a0232b643de0fb818854a435d3cfef1274aba29a335b8c4ec4ff72b12ad876b1eb5f9df42b258d65721df79866962b2ad769a799fd90e2fb97730c54529ac968330987f9fc4e7758ac89ed91acf5fe7f13e7414212a87d393bae23eac9f30b8c61ab5ac826b1870c35bb861c9fb4f73886b0ab9aeac38b81e1984c9a7f3fa461703851231dd390af3b29ce9cedfacf58d68a51637848b1e1afdcc3177b50abae31bf5c278d6f09a8c6fbd75f44f421d89e642e8fc327310a3b603bbe7b25bc29f4d32fc484bb1e5ac4f02bb713c6e4ff505d0c8f78b65ece1badb52dcb938ff63b9e6d6f670dc85f71427dcdc86b5df45196b0f9384f7acc50f15429b958aacf66b908b9118c0e6a9c27a613a15afedb33bc632b7d09fab8d4443b77846abe90b66f14d27afe5c0fcffb8efaac86f12ede1319562e78629a9e1f6987345dcfb3cf5fd935964e5bcb98e7926a7a3cee7aec740963d3886c56d9b5cdf712d6ea5db70aa7bc837224aba4d264f27b1c70d67b18f344f5d2ad84762791356f2c614e9eba656f6f3a56fc2192713d1219f2b7518b1a761b5fd65fbee2e5)
(br 89
(br 206
(pk 7 22 0x4558bc2853dae989c26ec8f81dfe1fde122dd13b13a145ccf61dc4847f93fd9ae09e7f501ffbf72bce9d743ae92cc827af79195fc82794b532a3d689f77943db4b9eb42966e7b259c35e77dc616c3a3d2e1ddb835fdbc9f76efd2474d7def06bfb5fc96775316a5d128739)
(pk 9 30 0xc7f6871f6635e8a3185fc9afe115f6fd5023abf485ebd740addde5bfdb0e3c42af13b4b3ec87c519ba619efd2ef7dd31b22688dfe59536198c65756b5188b6e597fbdd4db2725bcb8721cabc5a2159cf5e7fd8f5127189bc8cdb3a5fe0f8b48f9a40e7dfbaad4c5979c33a4c92d75d49ceed6c9144c96f670dc84d2eab68f4bb500b6e2a79db7196f2678b5f3c83fd35fc9a9935904d71773ec9cb73257fb827eb326cf1c466e1332655d5b3fe6b189be77c0e9d2089d7f2beced0f2bffcc23902b2618bb95e716c9ae77f13c614d702b1f2ecb65668b38630d6459b633702bc455718160618de10521ffcf08e76485f6b0cfbb61ad874c6f89ee8eeb72e43a14fbffd73640aff388b75b3861dfe3f9710b7dce9b99fe26c989fd63bb0dfeb8c08656ea65bb7d965eef68e462814ea5cafbfd84c9a5c178713b6bac4e3f59650b779075e55373a92c2e8ac36c8de975d16f1ea330cff6c4e099d317fc136a77ae992ad6e27681779f76de1191de99f62fee25))
(br 80
(br 215
(pk 6 26 0x66d90bf342b028dd9dd6b658de6f84d457d6cbc5b313edcf6ea37e3c6799ba6a0c73208d757e2e2fa656ea72ef0912d927)
(pk 9 38 0x395bdae59c5a1b984d2cf2174ad687513ba7bbca378bc251ba8fa709dabab655623cf4118c946be876b79de9eeaf155ad6d9f202e6f1da9b91f23fa908e575957d7b09b8d31e6ff927ade42eabe89842ba6f872a37f85b45e2f26a83a7b62afa698398fd98f6d9c8d963c8bdfa5c3ffabf5e73e48c1c91c7b3b2ed65349d51f04682f512789feb5f5dea6cb5fdb89ef3654fae832791bb9a9ebec4a159ff6f75c89fe22fd56f34f690269ea3023057cc4934c9570b21e158118b38cff9033aabf58a3ca65bf1729d844f28d6f13b6578908e575bed93fc70ec86e7acdf9a6af1271a4131c9e86e6fbc8853d7993735af6c8f3126fb64273a07cdfff09e7b4459cb6c6974afcd9de12ae3e9a461cbcabcb2cf23eff446ca1eee27a487bf13f8cb78ed1e91bcd45e3963bc77bbe5e22748d96b79844edb2cab7b304ee3cee0fafa1b8ded977bc2f1138e574859647d235bd45eca247f93855ecabeade4233d485cb8eb3e751364db2ca393ba69a56c639fe64446f2cafd53dbd34cb074f01e8a98dfef5fdbb03))
(pk 9 31 0xfb750fe34a3fe183fd30aa3c4ec5c7f957cfe42ddc2e31e2eb74d8103e81ba79b82fd30a2e3e514642300e74c7ade2b4a6f886ebddb3385f633ae1905da72887f37b65bdf661318f77ed0b5a4f5e76348cf9bba80e9be4f59a6dd153d2e13dbe798d6657d19dfa693ce5de12102df3327a51ba7aaf7489d86ab5fd2334b667fcbbc243dda19b1db21b8a2645c177b3ec9a9efd4bafe388159e6340b6576d62789935b2136a58e40e1bc24288c63937f4a2aabaaf3b9fa4e7fc67f0ddb237b667beb928cba16a1ec37f99350ded8bbed5c4cece45bfb0e53cf582a0902d432b635ac5f684f6ecc65fb7b10c8cb1692d8ccb96c64f70f4ca7abd1398973317864a3588b84ca2b8f9cf35c7616909372ddac40791b18652e19f092ec6e93ec9c425a0b89e1d39f6326e41f3528ca374723784c3db6d2bf63cc367ad84d63962781da509c6ffb654bc509e65de2cdfefcd2e51b64eecacb0989c3766f58e3392ffa1b99e13ba19171ac5bf3ddfeb642131c386618b8ce191b96eeae2d9579be2798e518de8f459f89))))))
(br 210
(br 215
(br 123
(pk 9 29 0x15697a20d7980f31afa9a9f59b9137e27df7d2bf6f884c994f437788e932d4b7e94af65ea65cb194c642a7fa65c85e066125c35a5658f70c81190ddfa3d65b0de223de3722ccc8f4670dcd5ed43b2ba8b8ef5165fba60d1a16185cefa9876639769f798eeb39e631cddac7227f46fa1fbcf33390ec355dac2cdc3c63ee7c0f10bbd96373bd0f16864a88ba49fab2de842d5bf9c1a215f8e22aef61aafeec2d2eceffdad2dea52fc6ec62be33b08d465737e85d6b5590bc4a50dd0f3a9e217ed5e3d4485cf30d31a18e7ca22ea433bf849a2ad0a057ff63033d31bccfb779de9e3d155f9de8618b0bc4c93ebfaad96c327e5cc622775b9be07863977e1039d31350b5d7f1eb66670046463a246e31d10f53ebf86ec355bbd7ed6d8ab87f0159b91519ce0bc2a6fc28c42ff6108b93f5ce927f53effc435635f08429e773dbc5e1c35327)
(pk 9 37 0x4ad1ee744b2c86bf1e91e875f89c886e3398fbc2a6f104211011eff8b5867f4379a2325e88dddb23c5c42d4ab630effe716b897428f4b5d2fc177f76f6c6ecf6bae308a596cf52ef10b9a90a4e11a734ab3fe3d2f14972ae3ff4b6b70b89d46210d3fcad44fd89f2831c14aba9c65fdb7787638955ae8758abc1aea816caacfc03c5496610dcdf51798e297046baef1676e8745655bdb2ab4f1ae1faaedd0e4b77abcfd5dae8277c76cb66225ff946d913ed644895b6a2eee25baecbcf8518c5967dd59f766e853a7bde2bea9a5c9fbf2cc06bdc52bd4a57fb5930ecf15bd3eddd512439140bf66f89f349d88c1bb84867b7ebab663aa791366993aa30bbfc9c3f4f89c9b12974b351dc63b2cba1ad9fc77b1de6d290d147a1ea8d35faea3bdb8d52c4ba64525ff8771e13e53796f0c1b8defd3ba05e14ac868f3da5c3d534b98c4f31de68fba27f88639ed7eb9b8f54c6ed2eb58284effcb5e1976233a6285c2a43ea23edd135131aec328de652afc934d30e5c42b7ca27ff4f99))
(br 59
(pk 9 31 0xb639b75b5d5f6b5e1bf13fbd948731dbcb785e9184f3bdb90d7463b298de15be98ef4f2d5089fb4a21d3c260f90c1cdde3f53372f0ae9852cf279b5f515a9eca433d274f3d4cbbb1e795f98c7a1318e9ecc392dc79b9258ce29dac33a1affaade75f0ff8cab74f32278c8e73b84c9bceb0c8633e4371fac5ff12791eb290b2c4562435b6a5d4f863db973eeddeaf372771c8c765259843912d7f6e9e65a9a9ec51258cb96e390dc96b7baff8267a0a9e8771e6335379e447ff87f231c9e4c72ad0e339af2306abc89d44c91cb9772c97bf102969c77dd81c1f5bd86bfefb723dab4a3d7b3fc13b4ebfdec23f3a73ad7fe5f7293e731219ce92d5870721d9cfd1f7f9e11378ce6e0cef6ff098e63c8725ecc3ff3712c4eefc3ffa5edf760511fd98cf5621f12f11f92d7e11ba8417f4a0ded125b768f2fc230e62ecad8c4ba7e4894f02332971735c37762cb438f7fe30bc43e1bebc3799c3701ed90fde2720bdd01f8f2259b9ec6b417b2d7db71af1fd4875fb50c66f5f9ed5eb10d654b93e28e765975dd3c6701ed99ed15a521bfcab2745e3ceb91b8fcf36b789e49f4c7febbc8b40e0578437a1ea16b51927)
(br 176
(pk 9 27 0x1763ba7c9f378c567e6a2d24cb7c37b909e72854155a4f57c5d7d91550bcc8afb053cb54b96f6d94b58fc88c9df5a03fe55ed7119f2d966d28ca1c2e9e5d9cc0cb7ad0e2bb4ffbcd3652ba202b64d2bbeb459a11ae586ab0af034f89a1c14ae4e15ccee2a38bd68aa203d56b6cab8a0586d7a73642a7e9727a9dee32f30e33eaf90a5b95f5345213f539a55f56653c5e55fe7f61365750ab5995dc7177f380a2dcfb9c87bf8cb89df3e3f655b7dc9cec215a71cebbc310ebd8c73acd2e49a3d17bbb54e2cfae4b715850ad58ee84e795827ca2e552e3869f181aff5cf594eb319566d7e755b0cab120b90bdf5a26aeebffc777385c936198cf2ba85695d5f6271924c079fabc37b9e7c275f7649fe321b100f1eeeefbb88078b78cb8d8a996fb231aae3c27af18c4eb758e50d)
(br 85
(pk 8 24 0x75457ac6bc7815aad7e27217ec02b0d619a8d45d94bf513213adebc02bf71efbcad3dcbfad02b13a15f6320e69e694ad4f45396584ff70e5940e33bec965fa7abc7b8561db84c333e0bc48079dcea966bf9b8760ef0cd63c79fc9eaf516501ebf589ababf436c700f15f6ff6f77eb28f5debf1932cf76bf695f6ad4f1eb3965bc2b157bfde6e91a24f77d2fda8394f8a7decc19d3c4ede0c49bde7dcf9d20e61b7350ba2514379f9bef083604f33d6a773a79ff4c1a2799d943d37da519fdcb718f5a5ba1afea20ff2c96443d0e7ee3df6b73916adeff79ba5955ad284dee075137c96f15f90f660f4dc9cb4a88cdf30307c0e0d25ba5eea3125f993edadb)
(br 72
(pk 9 31 0x35562de1f1174963c657eb95f2b09ce5755aa623e15f76cd4d63adebb567b9efe663589eebb5321a2319db2221a479ffd80ffa7d91fa24513618892187c9337d5ee96cc55aea742ae88ab7cb294d2cab4358e59d7137cabe35fbc912c747aeda57490e11b2c111c81d0ffc9606ba69b284de2b797157afd94e167631559b92b41de101e3961a7fdd46d847de574dcadef16509a8bdeda9f79160bc33afdff7d3ec7740ae88b5e3c1af75fb0de2b7afa82f77b2bd81669b5ec98c50aabb3715f71bea244d8a3e5fd696ba6133dc76215da44f39ed1496bb2e44b2957d2970ecfbd72b70c2d4989c43af10fd2afef3ec07fefddec1df88fce9bf2b7f496ea8f793cdd324ba2becbe90f94df6bbd92d932cce12292ebc033fbdf4829576d59c28f7bb0b551f11f57ecc7b1eebec4af2ebd868f6619fb5d66e08c1cdece47dde70aead90c960dbf097b37bf5f4e9ef19adb7)
(pk 9 26 0x27dc68a85a5d6ea2f25da1506bf9de632a59bd616c367d4f62778c5eb774b8badcc7ee63e92be20bc4622513b5732dda7cf10f81a2af11903c0db12fd2f6c9f10ed99c2df30bfb6441f0b9f9c93e633b908987eef451658c1a970ce07e1844b1dfc3fa9ca54292c9fd9954710463bd5b0c4fc48b56feb3db84b73dd3ebc395b195ac4ef72c709bb85ab3b0c6f79ca5b85d2e4f47bbc0b02618a964846b30ebd02855fcee21e58b9b852c9590a2e50fe2129f0d5a85b656988723bfeb31a2b0d5f3e4fabd6cc6c3213f9a55a5c1cdba9bc295fac84859f1382a2e64b747a7e2ba92f5e12d81dfffca71525ab444a573489635fa789e2c9577ec2cf5c0f48964342c3982e8b750a05eb49bbc56b5f48664656c9cace7aca557a14179a3f8efad1d9125f9bd0857a8966a0d21750ed5ef64561588177e9b9197503876af56ac57fe7fc9a6f98dd41aba226158876af015b4a1fdde42273f07263f2ea08d148ad49b8631868771e27a2d32b5127b25cb855ab654d5d2cd5a8ab1046568562dfb0cbfa60d42f12ebc9f6f273))))))
(br 203
(br 59
(pk 9 32 0x8723b6ab25b5d5eb17ad968935efc8a1c0e03cdf7e8de0f48a2357a56691fc53d97eaf43aadde8540ade071e1d15b3748abb3f5570355e721f8774c425294e736c875f55a961faac728777963e5a1502b791f10ed92d4c6ec0e88fa4435581fadb9d2ea436b2e275458f44ada5626115d09bc2639722b50e45cb6fd5d2d9c8f4c68a6a9e3dafde131b4a6fba9a8de1f9ce50e4c88752bd6af64ce75d9dc93657eac59e6fa5c9e9f1cb0d6bff1748f773d08aec382ffe8a3031818e29d2b92a83558145a59ce4c98ec871c59fece174d61739b133d6c8b4fe119e467c56ba4e4d502376fd4fb7c4f21a23538cac5142eca95981b1817c9adcc664d81a5647cb9bd89ceee11b61ca7dbe327e0ed0e1fe7a2abdaeab08b18145aff5295625bbdfae778444f63f2185ddd3e8119355b8777d1639fd42bf3d7f45f3e6bf395c8d476c33b8b6d63098d1221cac96b1dfa2760f81d6eb58973eb64fa793f5a7ff513f23661cf375144f894181de13658c5b76f31e7988c37f51dd0e47ecff8874f1286f3f5ac776ab11927)
(br 215
(br 123
(pk 8 30 0x56ad6eb96fbbb4dc8de870de1af34f3ee8ac47a217edbb3d4cf3f85c44f491240c469f7e3bcdfe9d98ee03f2ba913ce15775214dfb5f8de4f959def62d7125167afe424ef198cb5aefa44dc305d3deecc3616533ca991e667c22c73255d7f655f505e47c2e0d756be9721225af9dcdd81ad206bd9be01f9640f79975a339de45a837c87ed63f4a6baae6e858f4c689350ba1854a78e6ee7214d2cde230c9bb5fde12ceca0099cdf3b8888689de33b2c6ecd2436a21b753b6448671e81be6b1fb3cf5f5fd56f08b19ad402b22279cf6b85b29d34c2e55f527)
(pk 9 26 0x865d0d6b00acdfaba5ba78c647ebac57f19c852eb89c76c0ab5cf8e702acdfb44b12167cabd5910fd76d9618a8c8a9fac57e4b01ad78feafd5ad74d21fd6f4ba8fd81a7eab5f5d4a57392e9615ef3be7c9e3cfe4f5fb9c62b9a7d6b6baaeedb81b8601e4288d757f1bb25a5c4ba2c32fc96892aec33190bbb4b769e5d95db13c03cb1fcedca2bb5b219847ac33257896444f5bf49e76cb3886431ccc395986696ebf0347f5fd6b44b9d9da5d2b1eb0d44219165db0b8c774b74f338d9d4e6bba63c9e27cacbaf6978a1147b5cf16e3f3a4f76673cfbaf2edc403cce7eace2957601eee19c30fc34d4b603f9c15b73766fe5095a3fee89ce2ec4f7e81ec330b66fb1bb9f1dfa28f327de50efd24bf09f6670ca1945bffe1dffd11ba95422bb1938da814857586fd068ab29380d2afd2eed4d6c8ef19fde62ae5bbb8549c0d85b371de881b7f2dd2c274f0ee851e7087f31bc23392d3eb7854fc0f22adebc0d2c4fe046c90db815ce3d139453d7f31919fe2a6dd09da05a9235f92e5d94de750890d2cc6f0a5d6cb7ba9585d148b1237d2b5bba8dda789f8644e53513))
(br 72
(br 106
(pk 7 27 0x64e8b9c1f0cc1b64eeb5bf5d4674d37d6c76c35c467517854efb1c9dd94a7af225f6d99846757aed2bd1f28bd9cf7e53ab5e16180f07d953edff729c4ca2b5abde61d9125864adfdb727cdf7d86879dfb294f5fee4b0ecde1963455d)
(br 64
(pk 5 19 0xf7148f83f1517876e06ead7d19fd5b7eab13835deaf657ba88c823)
(br 104
(pk 8 28 0x1f1535b9edabc1a9d2260679ba4867226f996fa407fb88685d47981cfdc0f6eead2b7c3f6e4b73398c5ba1ac7755d072ef7775cbcdd5b356d2c788603c3ff311d7c6ce02f9b5f07deec30ffa699e6b9bbd9d8674f5ff3d9dd25db3c7e7b19d876b2b7299eb7028a99f86e7756b8e5a5579e79484c6645b7659b8ee814d11436cc1fb6d7decebacaff5add51e633d0e1ef366bd7ed281f3d5898cd9d365379a51eb26d758abd8714ab6b94c5b1e47c0ff559badeb15783689a500f3d473713b1bdb22a53d78aff7f33cc34c659bc53deac03c8587c880a4aebd4ce433dd27)
(pk 8 36 0x890c670ed0b40955aefd5d47ab5a54ac0e6fbd9d6fa67481f8f69407a56339d20f159603d79151ed729910e38e5749c450fafd744438ef6579e7ff0c3f58abd2b75d7cb61a7542dfa876955e96caef09b94b7eeed654ac1ad77034179c2a708d797ed9dd25839bfad2ebd97ef347cbb96c996cdca9d955e5691fbacb5bdafba7bcbf00ad6dd96b974acddafb2ec49f58f514abad773909eed62ad42f5bd2b37c0e2962ba9d52e9db8434481dd6cdc459d80f74b2bbd6cf48f5583bb67707775344baf0d35f965bd8807ded4cd2e774db90fbc0763694ea4b3d35c449e14e907ca73d9beebe426ef07775fe6bd3217863dabd2c7a27b587a228b445be93d8ce89785e6b590876071e89d47dcf212fadb99))))
(br 228
(br 46
(pk 8 35 0x4bad19d446b6789dac71519e97932101e9e773dda90b2737ccfba37b66d93da3c267b9112e990c7e2188a16815f4f715960aaea7dfac4354dc3907303a5b3b07c553213ba756b2cff3b913ece2a176ca7872444f6cd30962e25ec8cea6cb0ecfc1f87cf66b158627c087a5f596634faf2ad0af58a92c056ba615783e7b12d3c4fced961fd3eff21557bdc9e0f909af52fd5a77153af48aba7afa8161db96e43966bfaac7a4bbab15f98dc65d17139a84e9e47c2d02f70d0fc436cc71d1203d2b6947a4b618dd833a194a1f19e7e79d32fd3cc63d0996ebf4319ee83f1c760619c1c55df93ee396e5dd9d12fdbe111eb4b1e5fbdcc9adb)
(br 20
(pk 8 26 0x2d70b4b319fedf21e5643aa93ed48665ba34e18bb3b3d63f8130ac55e47f5f22a9aae90ac5d4f36b156501e6442c5cd57d23d0d7ecec056f70fe65810f6eab4444c0d2c69d6b56ba9ec864b973dc760238f778fd118cef7655d449a8cdb2b41195f3f4322b5a0761cd762db1d399306b7312ea11296fb901e95a5efeabbf29d840d3a6b61c4d216c97e7a63690680f529de12fa78cf760d6ca0bcbfcf75438d1fddfad3c046ad4b5d2ad3c7b5b27f79df0bc6ce97851efa9ebbedb80f81bd4ef4f23eda0bd2ecbd25fb4d306ae9f2220d13988ab5f5b9b38fcf67af23ee2eaca1fdb2ba03cbf9727c5)
(pk 8 23 0xbf0349c8903fb8c839ad6970652f12fd439be6cebf170342fb30cf50645d3705fc94f4cf26aeab697430550c0e0d4bc52faa64f1cfe42f4322df915b3a7c9bdb88a1ab689650edd5a5138cb0c2e7e1f8bec500fbaea43b70b97f2e6a897b25f3dff5659a1cd57465f22e193d13adb2cdae59e37a782313ee6e77d7b6627fe8277ea6967905c1b156ea642f512f0c22d43db71e12e685d0ec34b8678f036997f6e61bd7de42c9a0a9f47ada5f8cf7778cf561d8177706d887251772a26a785d2e8fff3d6634392d6d86ab0be5ad)))
(br 267
(br 134
(pk 7 23 0xe60bca5515b4a3d09d9adc6429d31c396643a79b31dbf45a32f721ede27b499de943d7b5bc29f76244df411b77d9a4c77e2cd7f7f2c699fef7478358627588b96efbcb13fbc135c484c3772e2c61d84f62278971fb258ffd59de2be27da39d851a3cec5ddf408efc4fbf9c75627f8acb7623462feb)
(pk 9 26 0x7b339e4f44dcb188fc8b9e7f3c87c6af6cb05efd0e4286a277db9e57488556f6badfa96f4c6a13b3ddcaaa221dbb5d5ff62dd0c43f3ee2050f0c9e3542c9a3033979a8bc21edd32c7a69bf1378f6c877e4f2af55b2fa873b30f61c1722434b3c87242f77488b6502866fbd6890f5aa887a9f6ce34e3e3590b3cf335faa226eb5ff8aad887ee64457ad0e019a89109ae426e2d276ee7dd9b97158df57f0bb61fbc137fd590eab5fcc2cfcec892a30aac857f1558bbcd61aee616ad93d0eaf259c252a563580334b396ffe32f3392c5e13be35a6b0d5f21c4362273b983a711ff6a6bf0bba45d8f5fc51b3d891e43ea588e49c9619d3c39618a98d3e172127fb9a872315a230e394a8f2edbbdcdf33d3ed544fb4f40db0d17efb65bced9ec1f7e8def241799fde7183f56815f6dc8f632df5da525886167d255f22e58a8f52c4772a58ebafe810bc53ecd9424e2afc9909fa76dd515023b17f71c33f))
(pk 9 29 0xb71e8b5f1a7abd7fcb0fe892c642ef312c4f7eacc5ddf4cf1b91ecea690afa71ae26b33ce4b8d3fb44fd2bbc9d47c4f13dfc85ce606937af07bed4eabde61190abf8c93dfbd24f8fd9ef7215f57f695b2cb4ed8c48c0d5aa719d869f2be44b4644df47e432137dd4d9ca56cdde3b2dc4e83627daf62796fdf4c0466d72176e4773d22cefe4ddfb131e32627acf9dfecf295d485e15d7da9a0c724f9c239f6ac471a7b5c6b58dfcb8e6afb5d5b58ec8545ddf7e3beb389fd3be3f9d1383982f7d5397dcec3766f94bde3479cc5f4c0d3fda1edbc852cf2ce3cf09fe69867a8d1adea76c59bda748bdf8efdfc3039b5e53d89e5ecad05fa49e27b3b779df57d3fd8f6c2c7fac338892789d75663d37279fc5c64f6e797f6f23eeab6428f7ed4c3d08dde8f631ce3b5887f3af32c67c9d4fb3cb11dc7333d3a72532789d1e1a1acb7d3ff89e09bfe76164795e0d3bd12a16e55ddce1ccfbfd8683e31dcb1b64eeca0d8eac775795f6e3d2cdc9cfb5f94b6f3a55fe4afbe8af2a2e13a79e575a8ef7f10c4efcfee709ad657cd85b0caf0ad8c0c5))))))
(br 175
(br 115
(pk 8 29 0x865c50e72ff7998cb38041ddd9c62b7391798b5fe554d24c71c876065bf299e7986dd21d7614a8660695b2976265b838437f84eecebadf3496e1cf9a23657f84d2cbf008c7219be4b27c3eba538f2dfcc22a529b181fc8fb5fd9b9e87ecf43d179f7349ba5612b9d5aff346606b7bc9a4a525dc71964b03dbbfd1213695231c8f68bc425a06bf7381b0f12fc5f656b7ca30953c9a8f6a19ca285e17d8e53e91917b597)
(br 118
(pk 7 16 0x3babc02b37c8a4eb7752a42a6a18443e553cb50dd8ab9cbb2144ec1f18ae66b5f45af82bd52c0ee1c8591ae6138b9dc02b74541782f3e0159c40c5dff5d78aeba887c54a3695355e1365a9adde4d59e1c70aa5dd)
(br 117
(pk 7 25 0x15394b5781487d77033a79ca7950f4d175cdd056206056cec3f83e6bc8c1f9be0f915f8552d639639cbc40e95db81f4318ede0ed3e9a95ac45bbaf0b89b9627faeab3a4ab9e28054dd7d23ecb513b81d056ced7e4b137d767b507a87528a58aca3d8ceaf7892ced05dadd3abbcee39352deed683944a2f5d23ecb5b97656ea3395abeb55140cb5c3cdf4f)
(pk 9 23 0x35d0f8777c2915bc3b13f0acb0fe49f510ca93c87c513fc594964f87e6f09ad6397f90ade4f0396b1bfabc5465aca309dd1563b5fcb90f0150c1be61dd0e7ecb24c9b9099672ca2953cfb8a58f3bfdeb25d114d11e7a5ccf1fdae4f428cfaf5fa1445ae4f1da6ffd99e599c562558ec3167a115c90ff849dc67c420a25b720bd567f872fb875f5ce338afb09cf34c69ecaf16cc25a7d3215ebb59fe38e6cc86d726a59102d4b4f17351fe9fd49ce94295a4303e7f6e2be6a7de158fe65fb4956b113d30989ae73b90db8fc6fba459725cb78534b4abf09a9aea587efb154fa5c930d0ddb18bb7eab695de853933cfb877506b26d709b4a378e4c7947a1da8c8c1f81587f3f42a9a5c96137fa8d8e25d5a9f1fdbf8bccc63d1389fde554b1fabc4f2abf24d6b51212aa5cc677138f426f127627ab4860d1bd71c7e7983f44f39a4bf889e965b9c8f4c7745aedd2e5bdd09bfd4512278a5ba5fa9745cd62f))))
(br 182
(br 228
(pk 9 33 0x9ef326e4319c1afd1bd6b419dd5e7bb56578ae84c17a2223f43ba8893d8ff6bbcc985f4affecd2ec2682f679a302feeeeb1c9b02a29e433da3c7e2aa1fa946d7d2163997b84fa49b88ab4863f3ddfac4081c2b32a58b966af12d3cd187b5aab103bf5ad63d21fd740ba04d40be2b71bcd2b5d510f5023f71a8aee7a0ce9b1118912d941f2066a79fd05e85e0bb72be9afd8afd754556ef57bd83f175393d5abf13caabd77eefc8af678ee8177ae86a790d5a3f589ef2c220e38e31ec4a58c0efef37dd93f5a4d2d4f0f689760d626b6cef146ad77a78c51e5f93feec6787f4ad3411f9294841ad2ae89d622eeacb4cbe9027e435d558a8f42aab8f05c349a3daf0fc0f1e45c1abacb42f5890abe1cf3d5949f14bf5692cf6cf439945cd2dec1a5fdd278fbbbf2587309ff776c25a799ef0e5eecb3751ec5574814baf047bc436d74b38f26b265981c86875d42f53417c513eacf159d22b7ecbb1b7)
(br 59
(pk 7 23 0x171f28e60d1bdd56e3bb84b3ac56052a8b5732fc874f3dbaa9e79fe8f1327fa53d95e1215d357b4f6a6798a2a271fa3f2610abb3b80486e33a679ff0e1d2f62711b88a909a3c990e134f23e28b8437727baa05159ebae063f4f8aa560d53d7aac0fddd0e2af71f20ba9cd94a6df4e9d2c9a1402f1596b9b7229e96f40adf5f2fad4b71ff50e49ec4813209976e6236b)
(br 172
(pk 6 14 0xff2756e8aee65069a313d889642553ee7e31dfcbfd6f6c775d962260168b84e325abd860553c1963750f)
(br 85
(pk 8 20 0x1ebbd7e8a47bbc7b5e6bb46b7a04bf5f6c4b70eecfb8d7ac7ecd458abc68fec0b6ea6ea3d6b9aafe99fcfb6b9388f5153226b6c77afedfdce9320e43903cd4fbec4f71454f1f62dfbbefb729d3cb74b2d9e87a64ef7b350970a3d8f13efc4fbf8b7b5f513c34b7b12c51e278a478c8b9375e1c42fd92cd5127b751916cb7d2b1eb56f2062debf372f3395ffda9d73b2d3c25a7889aac53a4e0f6d8c9aadddf1e40a3c5c7e9e8f681e9fae3558b9dae1727c5e3)
(br 102
(pk 5 20 0x2fa58a1a16f1e9171e83ee7352bf3b1dc3440efd7f2bc0f7dc9e5ce9e417fdb297f6e31)
(br 46
(br 201
(pk 8 25 0x3edce8119274c7c4e774f275f670db3db4e74e190a009ae506a73bebf08ca73da9ee9ce67b54fae27869ed8f1a89ccb1cf975695ee32bf29db3a5eedd296ce677d7f07313b2d6f32cdcfb4b61a1cd3a78559e7e13b4e87ed193d7eceded5bc85cb5fcf7f762b6142e3f7b768f5f57e53a15eddba8b95cfa4230033ad735c8e1b5a0c0bd3b11a81edb791921c4bed7e356bad93a9fd2c0c45d56242529d37d275ecd398ade9218357f755ac7eb10bf9bda731934184d6b3bb0d4c7e2cfe56df6b79ed0e0d37d1f0abfef215deb104677c9f0f)
(pk 9 26 0x3d21c8443f99aba8790e4e56b9fec38e13dfce9321e8c9084e8a797113bcc7b4d625a73588b7ac45afbb885b0e6fc2db3d8961fae2431953a6bdd022bd287275ec3f19ea42f9b839bec1a44938b87a60613537f80bca5756963c87ad84f3d37c86be84e2eb16bf7179ba9718f13cc8465f5de4dbfdf8b67b6c4eff211c871c67038ca1df6d9fdd53c74a789d75e6b74c4d89b79450ebea3e2781e538793aced0f417bdb1e6777eb11dce9877b50f53976f7618341cc544e3469e1c8351ee72954e8358839a040b6393b745d66197925833f93f04617d9bd29eb627a9e2489f6b2cf61f67e447b1e1e90efbe97b59668c1708d0c42a9c5d6b65a0d6c653706d79de33b1defeeb0e4def339d6b9d3cb88179718f3d936744f3474d7ebeac533f8ea5c4afc2f8ad6b34613ee287fb0ab39fb4fbb113c0f3d97fbf2e22c7a5a33a7bdf60d138b94485b73a2ed0f068abfc72e729405f1e7e93af329ff47e53d33a6de43c7c28979d971be99da3e8790f7f13c0f33bbf589d2fb0a991393c5d6623c7b71346b7bdc4e439965ad8231eb63268feca726dc53cb14dc7b66eb836be273))
(pk 7 23 0x7dd38b95ac3ff7c395f35d5933bd935adbb447ec48508c9aef885cbb372bd666596fecd44ecaf208edebfafa5c74a0119f9ec87e55a0d1381199172e2b7bf0ffe9b89df5f9674cb89c21fddea73be0feb7e065281aaf8afebf18efaf530bafc0d8938485cb4f)))))))
(br 172
(pk 8 25 0x189760d7850e9d029c2157fbf7319714989ce72ec055e31bc2f3860de7c2a976c3b100b3c0a2bc641a3c4c9e24c5d80837e3355393eaa432ce324fc3d060058c0bce73939cf62ca47869eee7c330cb44a18ca502ad9527b8c025b9f391c955ddcee2c0c8705139670e40462498d98fd81aa84a5c47e5a1cdb8736215f68aaf73513bc93d6e12815a3618d180d47add773ee3ce2e30ec32ed6deedf33d719d39d4a26e1cabeb6c31396612ae2314e92652f18aa26ee5318bda8bd9ccae4c2c32ae5dac4aa075390c4e59c727db85cecf15ff1633e318fd714ff3abccf7d8fd3e5a63e67b9cc6cac3f739c02ee73dd02802276b)
(br 82
(pk 8 29 0x13e6cde7f7fb5fd3ecf25ba50cd53a03d3e4b5fed84fe209d3d2627e504a3b0457774f71b9fb3927d6c4d445bc9e994d7426a2ca1da6e0e43d9f4f5189e9d0c29ea36cc7a3948d0ead21f90e7f4f2277d4b7e10d36c7203d2b779bef1694966a372ea6ae9fb8f13c4e790513fec9bd7974d4a76c7b6208fd9a57f694876e544a7627e7b069ef8771a88e079ee918eb99edee394e985c61286a7c3b913b5b74f7a158a3dfb306fc6ff8799e3b03fa39e1d966c37f9dfc6a508a8ba79c014b1ddc6fbad3661dbee995fe22581df6e74f01c9fb7a3d067b56b9d97a90fb1b7)
(br 62
(br 212
(pk 8 23 0x2bc44f50fb6175bda53a49c17633eee81cd261a74d2ba8f320b82feeb79ee4e87946d4174b7e85dfd9bcb79428d7944d44beefd28c972e4b92e87fbb7c9719515b1d9f67389d9586c649aea7d7f28c63222ee742737bf49a727dff80aee1973946f75af3ce91987a799e5bfdd2e8f1305de7ad6ba394d168fc05f33187f0fdbe7fd11469598d86bb45d6c4b0cea37f87b2b12e9d6f3489c51b7d3c4f85e91f9)
(pk 9 31 0x227498ed99f1e7dff98f9f73eb584de40a08cd24b0f455ed8318e5fe64ed24c6b3de74ef68ca21a9e779f69e445bedc8cefd99e6329679b48ee7e43cef259dc8d654d3e44f1582f25631fd93851fb3d198f19ff6f79d8642a4efba89dd3c861bfd8ce37beec32d5230988823348d29d11ff0dcfdc7865ec327f9d8b8fd88939fe6a3ff3ba268c47c87f388ef43c0a38b4acf5fc2a964ed14f13889b948db31f9ec18d3f3dace6e3f53c72ba3f3b89de5627b47b7c3193bc8fc6411b5f749a40e3a79adb259ed63860ed6c2a9f5b25896673b21a17923fb970b9ce5125e7b66958890dee0708b51232ab8abcd4373b89fec579505c9dec4b279461dcb9f6d192e270d00ac6df3ca889cfcb9b801cf409da0d21bc8c6d41f19e7b74cf1b81a395d9c3b45ea273a5afed74b81c7eb1784d66fdb123cf2bce417f084a2737ffccf168c47238814d27b2589c1f0686b1737cd40df3ebc26d2c78129574f355fc966fabd7472cf0689e44371bc4f133d96e3d62b58fc95bfcad4f5b351148fc8b69e0b915ae5e7c37c0a48c0ff7098c75e32279889ffacf3dc3463caa2f08fc17f387ed))
(br 118
(pk 7 22 0x3afb3fd9e9be7b3aa8cea48feca32b3ecfcfb6cf0e5b75f3789f775fa748b9a4e93205fcdd233df90d9cf723b701f3bc8e987a74dba99b6ed39b966bf85cb708c3408da8a7231ce943d4b20c1184a137569496f37ebdab711af011f51f8defd4acdf5178ae8e93d0f76601f47ecd9cd279326a176f9372326a794b21fa95fe6e21fe44c5d0ac1ec8c76d29f74cfbb77bb)
(pk 9 33 0x274fa1feecf4d36ddbccee3919c37011dbc5aaf375789c31dbc81bcde9c339e87a79d362568ecfbef1b31acc8b896cfca0e5fe4b56ae3ee0637dc268ca34f6cd4562d213e9cde568989e08c1a4b221e94ed27bb57a1eba568b6de4dd62f36cc866a2208ed8fbb13d031392fa67371a408d2edcb79a41efdbddaddb3812a8a0fcdd9447c215b6f0bfb9e7f09bcd0bd7476a73737c961d8ceca22695bbbdee1c872d9eedd0dae439973ac7fb789eedd59411b66207d23dfbc4481f99b3fbb45e637e86ba241a572e19111d822a32ed275132d80f6f4c4bdb28995ba9d8807b74b0ce94ca190cdbde1f7069e8aff676bb4ac31c8f61a63532791848fecbb3efbc2079e44736ebfb5cc6c3738cb2bf54c3b29b4823def619a253f3729d894f4aea270b9f874bfd4602f43d45179377b50ac864b1edb9738bad87685eb7bbd9da98efb73bdec3b5be4643ba5a83bef76f0bbca5738bbaab56d6f3d02d51c398d3e1e85c8196abbd6e02f2be52b9d17a7f9))))))))))
(br 175
(br 63
(br 121
(pk 8 26 0x218368b1e799e6862e11498ce7722d9b4a03caa95ade499bf962ad31e1579107d62b7bd844e484237443ca3c242c7a19be7fa58ce1d5d3a86cde428b26ce5b35188621ac48954df5bd75966844ed08838eead3aeb81c8422ea3607ced3ad310e29548b361be5646ddfb2985c1f754d88bed14256a26bed0d36073f00eaf6b89d8ed3ba0d3a3383e175c50ff66aca3ece66c341702fef98fade0d3ba9b4a0bacc7f35ebc87cec173d41a3d572f04a1648a6ae28aab3d7168d2c7ff7d9f9be652a7dae9e9abcc590d35c1b2f4f)
(br 141
(pk 9 31 0x21911d44aeceef5587e47b2c7e8607f203cf3746aaa5daf35cd7281d428153f0eba721a87e3ab1d370edd8dbb28d6f6b8abb8f2d79c59a3534209fa35379c96ea4297a781d170fd3d95d5164297cac6a4f13ee8944f23c0e97aded7418c71ca68a83e43389dc343b0ecb7383a6f83aad164f18954851ab982e4f3889f341dcec2363ade1fce92a03e44867746954e4116ff989fd55eca97fd9f64f21a463d28cd2f34d2e80e3acb6b93d7eb7bce9ba84c7297b2b033ccd7e993d2f9b173077034d799f75e34b5095e4f68f0a355e726d2c65ba894f2bc73dfb52a87b4387167d673894a20a2a73a78e887d4b7cbc432583e722ec0a3928de64b2787f7545a5e2b2b1b3ab2bec9e64d736bbec1f2591299b76f7c59b1581f9a7bed43faf2aa5621f99e69a1a26f9b03165469bcf0e422a336439dc741d555783bae0ee3d2b10c2526ea695f51dd7e840fa78872f01c1d919a26e39f206c779c388441de595474078c7034e41d7b28d35bc1f21a3dae7e18e0d07cb337d2339f2ccbbf530d90c07c8bcc54aa4febf621bcc0fcd3ceece129e69a1a20a781a638bf0d2a3dfbb38e83be70a965734781dae0f8ce4258f3d12fce4f3038dddb7)
(br 101
(pk 8 23 0x23cc69a3a6747ab56251afc8ffbcf1eda5b590c23638451ed2be9f7363ee2c6c5ae2c5c8b4f23c86511b8d22d4628ef9408af9dd72128dad6d702964c0c820d5347ab53a8d21dd12c2eddf9c2e03ce7b58e2cf3da2ab486264bc6ed46f3f511f1168fdd1bb23dcfaf83aeec76a8b5cba3f89e178735c894ed97516315a9dafdd42e0513b5b959cf5623eb49ea21b0bafc4515265b13eb5ce9631866e36ed163d451a4f4ad742f9e03888151a3b59e9b3e97f9)
(br 146
(pk 6 11 0x11ff6bf45d75326d0e96b1d948afb0bbaa563658e8f0dbb8b30ba9a6a3d08452b46a140e6fa3c961cfddb)
(br 156
(pk 8 24 0x64d3ef277d14f0292c3fea03f4889070eaf48c6cfbc4d0779fbc54b34f25ba41d8975cb1e974c2cf4d6be51ba445628375651543df90c25c3ab4227ee721d557d48d56bf7b0175c6bc3a9c796e03a780f24c239e8f37c3a25d7db1be79a5a8963e520c1c55420543b5c4faf21cd8b6449e431b1afafaf61b65a3cd9e28b34d7984a2a5cd268b1763a790526a12e7ae591097576cf095ae7beb236ed161db62ef9c15af4393c41f94b2ea2afd4c0aea39431667e12975461524dd36c1de739e2cc572b)
(br 86
(pk 8 23 0x2d795aeea0cf46bc1f111df9ce74b5692b73871d2f4d11432bcaf5db72dfbd71d951f10c768e4eeb9afaef44aad17a53ec479dacb0a7a2888db936bdaee775b106c4545be39e8a3c7acba6096454c4b774738523e95b5d627e7507efc1b6597656fb1f8f57f141b1722bbc113f47f501ee895d8e2e58f5e6ba1973753bf3f908e79eefb74e8f556b15f4df4d0ba2c7686858dd2e75e06dfba5afa5e1373db85c3d8f25baa1)
(pk 8 19 0xe95b1110e898d14227670fe2cb71a4e3f9856c564fcbcb7ef9161bbf231c0d396780eb206a1ba8c7360f87671e9775de66b838c7b653b29df9a8c3997917ce73b5ed72b2562af93cee8f44aede882eeafb6963c9b25bcb9c4546d9751622a21a26e561c722ee85df68d739d244d78a597533e89f8d7529f70a7dbfca96e2c26832dfbe8d11b9cf9c069cbaa5a28b33f63839654be56228d25bdf257368662b2ed158e95a2d3d36ea97bcc5d1ca6cfc881f39c1fb1c22a3752bf205ddd7471c7717677b72a428ac796e2a8b478691625a56f245d8e58e7e931861e8d2edce271c96fb9d46bb945ebcfb65d58e95a189e07d7b981fdda2432e243519b18f8c7eacc71f6721a33ed8896e6d8cb7b13fd1a2e31bbe3c959ea2a1)))))))
(br 56
(br 172
(pk 9 24 0x4d8f363d327ede13faf8e21829e7c46ce57d5a89218ec2af65943a1e52bc59e75634f6be393490cf7b30e46cd993a1b221c73190fbde12114d8da83774dde2a8a431e138fde407f1259089e8fa643455f46af6d7e9d80a0fe1c4e57bc21d956942aef148ad49b8510bad306b6620ac5db0a8756a1fb33cc14df4e86c3789e28b33853a52bc5e5a48ad43f429e3c54c67167d9a7bc27b219e414d459f399445cef1219370d9ec076a4e0353fcd62451c7a7625a347b439266b169d679dc7213797889667367f69219c2af6ce3ee84e29c58366f5cd9e95b1836848df08a55909a7c1b3909d4e6c139c8284ffe16cecb8d4cf0d45bfc7e47b66ad7847e7b4491f74548fb5f4b9a91217bc355da1d5e2e46c8f6944ee97fc5650b9b78bb4e6c453f5bd36a6274ffb4ac72864b6aed9a2da5372891c2d27d907c4df0380e2629fd92db3f0bbc42ca5cc884cd53e6fcb9e26903a5c8b3f749beef4f4387e42cf79aeb280bd5a6fa25de4329968ec16c5efb1b1a8fc69231e2e81e997139650eca73e4349ccdca3cdf0dbbfcdb)
(br 212
(pk 9 30 0x4f095c2a0c6291dd65a6c7a434799ce28ec444fb6355b37ce71d91eeb2b047c70ed0c43b371aa58d434cb315bcbb5232da3e753f0cad6147a3fd290ad2cd90a632960bc1ddb9eb2dee134a783b18c5217674c3d70a9d79a71c7edae4c69b1c8369a1c8fabd156e534ffb1e5adf47af39a9bed456ca3d339bd6a2b43c3fa7806f548c8f871d71da5ce6d7d66e69795b8c4971e2a7934bc5352379b5f21ba4bb6e2dfae59dc72fb3187a0d259de3c8f3b93f4a7aceb6f1627e5852983b8f6a5b92d966a637da266ccb1edf4af29573fbeceed28a5b71e9eb294aaff43dd2b37694ee6a318f14b7d4d8ac537f3bc9be37bcc9b8e44485d9a46697890d968f3ec9e8f3d3b9e3a06ff1523e21699a74a27ba40ed5d4ec84f1e3cc76b10eff534f4d1c98d06cb7529c7909fe55363b1a4444ecd98f53cc41fc56fa7ad9cd5ebe875068718ad61dc5272e6d29547e9b5b5345f09179773d163943d7d4d9a98c3522a6692726c196f3a21a3e13c5972fab65bfb3c32e5f6dc3bb1)
(br 102
(pk 8 24 0x17d0d8fed702bed2e8d29cc0dd7bc75309bbdbd76e26f2e4fa6bb9137d707f15c5a4deb8741a971557c1ffcd8962f7c8bd054d361e2bc7f1d86371cf5a680bc9ba2f4bbdbb5c75343c62ef88920dc7d8c5881a57458e59f4ec4dc74af2a4b3be78e3b4d89e0caf87682b5bdeb4d98dd287e734b8a9a5d75c75f4b1313b92e0bc18fad7d78e9e65f08317dca6bbef5a1e6e5edd8e4b5ca0ac0af0a99375282edbf8f9cd96774dae381573f8743635fc718fac9e528abc30e0af8e93debf2fb02a6daeb8eaf29573f8a95f45631784f41d4392ca50893babc2d7d7d530d9c7a3bd7158f)
(br 106
(pk 0 0 0x0)
(br 192
(pk 8 23 0x275fe338ab5c8bc566e47c1b6b1e1ec27ad779a911ec129dc9156a191ee14ac1a47ecfec357b1d9967e0de357b8ff23dabd2c433d86d3e634d58bbd5a26116915ad4376c117b5bca0437b85589aa71f0984a9f36725a15a56528dcd9b301c1a9b2cb3d2f6beff7990c1d8fc96433bb215dedf2956397509110c4cf1fc4af25f52155e42715ab5e2eab129426d7317b4accb42bd61eee896d9c288522b7f7d781fdecc48578eeffb1ec4c1d42c5e1efc7b1294df6e21eee4d99a47a9b4178c4de0e65b5287b69ccd4773de7762972bd61c2b6eaf76207eb2952cd989974d6b53c8f2146d94fb272e7fad23e2f2160bc96313482bc2cdacdcb18563f23fe1)
(pk 8 27 0x428379d5f515afaef0178825d915ba71f38ac3f801469c5657313ba2f0280d8fb8e15dc242906bc851b1aae89962840110a83357d673211c41ce1e069aa68aff3a6c1cc3f90a9467bb94a38bdf7dac4e485f08eb6e112be379eec4d44ed5d3674ac4c4a6ef83f8d5e2f4a7718fd8f6bb4b645b5856f20f7a5851b02bd308c7bec1cfa4f4b12146e747b47a596e9d47c7bbe9365db747bec7bde34a39854e8e2be92c36ef68c45e96a640d6f0d8ae0e6534d173ce7dc3d3c311529db3c7ff0fe7090bc2394e96f7d1ebbcef92d351e1b7da1ed7410353575945758883fe5b8dbc8fd2b139aad840c6c83f65d354f3475feb))))))
(br 77
(br 121
(pk 7 21 0x31a6e4ca8768d3915c1f4f097e7d412d3f2cbca684598e4fc32cbde69ffe35d46f34321fc221baabc9a9eb5b5d1a0dff8c7fb01a891f9bd34724f1d726fba0dc1bc231c1cf5b29e66ff101dae79dd8f0a8540effea9a4307cd797adea67725e878a92d3c398932ced56f911eeb931afbe42525b509e1b7db5ca8a6721bf341a5e79a5fe439421c9467e1cf84ad079b)
(br 141
(pk 9 30 0xb95ca305c07a2d73da3d75d4fc07fb4492d940d27cb8e3b3bb5d06f0871c819f974a31fd594d20ebd887ea1f3fe247715d737658760fb5fc9e52c88cb4f25ba9555e775d7beff6518e251472b0ebbc9fd2b6aecb5d5307c968d694638771e753d34a8a6bc55ecabf430861a4b1efc80f00fcb07a3a03cdd84d7ebeb28c705ce545e2b1d6f5df31ae43c75e2a6cedeb55adeef6581c1f0efcebe7997a5c11154bcae1d181a5bcbc4fb3bc3b228d4bc550caf27c8a6e2ecd6cc2a86a3ae7daae3c722ef98aeaa32645dc775d070887472433c73380eee2a9584546556ba3c070f997af9ec2251c1838e967e10562fb531c73035164cb159513f2bb897d3036bc3cbba510e5e8b2464b07c8687cd137cd2f11f10c53562be867bf3bbd80e6386db8ab03c794612aeadecabf4b93d2f6a2195fe615b735f9747bc95e0e154f097740ed7e680fe20ce96d4518c70bbede25d9dcd55eca251b)
(pk 9 31 0xeb9e9222bd8e6343ac56f7c9eba8b79a884d1a03cb80e36038ec6dda3cf218e8b9584d2ecad701e435d114685d7bf2b7ad1a434b3f984934181c457672008694cf6ee54c7c0d7884de66b5f0ee732f1aff95d754bd641504e5677517947c73b65b4df083ddb876441dadcabcc1b9f6b93e75b71303a5e04c776c9b27a7562877531adb5cf61a512b8871a1c40d390e4743b278865746a2c939a0ec9f12e1c22b33910e728b12737344fb7a5643a8ba976544fb65bf0b5c38c69f8874ea3476a5e9af6e06d747a8bc425917890edc1fa75568d25bba8d30755487510f81c43a5f50ee75cae0e926772198c7ee075e1fdb32c570ed3fc8137f3d5456536d65a0a9c83ea2110779a5ed75b787fc006d85d36eaaf430a2d9db43ff2c814af58e7101cdd9452603caa2debed62c9f83611b774975ae9d9e11308adbb92e3bdb9c92e390d2ad2f25eda1deb4f0e544a37506a35fe135bd2fa61c935ecb63b8f4225e229b83a221b4adae97c7a3574fbb61304d358196e891e9a1a0dcb94e6c03f291e9d2589497a7b5)))
(br 70
(br 96
(br 115
(pk 9 25 0xd4bbe13be394b88bbf35fb1f92cf125a788519fd6f0b8427d1339a0becd486f3cec852149b965934bfc746987bcb1219c28485d998ec5ddc2a7c62590c7c2776790ac62b9e112a5e19c26e758c69eb2a1672590ae17764125fe13d6c0f818867706b3d08ee41bb3105e1217ade60d4bd170f30d588798d7e2d09a150de4d24b51652ae6d2f2318cc2f5b6691b2a5df6f35fb2db39e3a4775fe958fcd5d725d4b4f8c67275cb28b4a34ac629b8b0ddecc3102b0c5e3df96e9b06a2cb2cf2ef5c954d74a3b9f327c4c3f26fe1ab49cd93659df528856aef512166cf41311696414f84cd66cd9de22599de179b5f0e538ef3a25db76cc6af179fd88633a8b2bc758b272e19ccbe5d26cfcd45e29e25682a27e7847e5a26cd2e5bf19d2ed9bede63d04da8723f5d4b3b47f9860ac9328e7a1e0d4d4bc6218b19d21cd96d98f4821342b30971a1f96993423b)
(pk 7 20 0x39d0a8b3f748a3634d0afe69e0e436c451bccf44fef1c27b28d963b035ce590ecc7561e876ab73c50fc1a8673d16be459f6b312dce79953bd59572312f2c0d65ba90ec44b8a2aaad963b3d7af6e6a155d7565bbd568a78bb8f4b23383e6a4d5515b753e3391bde9acb13f393687e4b165bbc57558eeb3979ae18c9c760d77946144bab09d3c278a6997))
(br 195
(pk 8 28 0x9e290e7dd7b2fcdb33d84c96d7cb32a936d46bce35cb36be45d1bca7df89cef2692bc877bf145b72deb49b4523e49966cf1e9a9ecb1ba390d229fad8bea18b345b735458ef8c50f428dad84c8fcb87e25dae558a4e0d3db2d746f5b0990eb6377e25c6deb2edbbecf3379a47a3f7978affbc63308b605fce2b9a5969b3dab5b343bc48b6e708fc7a3b18f264eeb94e3eeed4f8766bb52134a5e708e4bf354b39fbc6b2e0d56adc13e53f6cc07fb271fcc8743fc4652732b55bb66fb78c68f583bbcf3ce8d4b9eb6a79d98ce07fcce12352de27ddb8355a1bc3b3fba12eedb4f)
(br 115
(pk 5 19 0x7884d7e97bfb1e8871c76a563f25a2d0fb365887f6211d8f4278eee92fd21dbe5367db5)
(br 217
(pk 8 30 0x1bc0e3e53732e37b4af125aea1e29a5fe35f090a6caf053c3963d03939e4fd4426d9bbcbb57563ba4d20f8c7039ae673a5ceb278f2f32c54178c4ebf76656a4e5d1949cae3b47fe4ba3f4bfbc0ef9c1a7499e886f4b09e6c378ffc4693c7cb2e25f1cfcc420a9e7b0ce97b9dfe9190d36cf3da5ddeb16bea2f3fb09eaa432ffc2772610d6c61e1d09e5763e2a13bb85752bd6870aae67acf689597f92f2f0284ebc59bd7afa4f4b13d71fbc6c33ac5741ccd2ca4b2bd3c26e70f7964f1d99d87714b312d14857d0ec9eef97b7)
(pk 9 27 0x1c8fd7426f0b2c862b57484eedeb1eb6a674f1acb854fc3ff13c5d47af090f6666e7b1b337a5c4ec8631cd4f6f1fb3c8ce598f41f65bc2ea7b4ad2f44e73d6ea690706efc3b2cc9e3d3cb67788fe29056a317e36977dabc62d7068e596f1511febe197ca5cae12ab486f118b5c1aa3e6039e6f610ecf29a4962ce89f679cba4c0fe85f6866ccd9bb9c974ba66e7e5d6cfc8ba6f0cdf2d952e69748a5ef17766fbad7ad3cf18b6e5b9f64b6521ecc7ef0975e439795d0ec7fb358bdafd14875cc6c1b3af9d7cb9b52ea8cf2d9951c71aac556f7c93659672f0fe15ce33a5c935f98c8fbfc84638bb19b989d6fa1539794f7d9ec86f10ed0615dcbce9e1da365f87c63f2f10692e7228d64337433d8bb6a7d92e115bc8e4670ac6a7abccdc1fc70fb073d89fb37890ccdd5a450df317e3f8e5e2af0dbeed62f7d965e6ccb318a14f63922f97be97ac4d4d238e4e9b174f3f33e434dbdf784266a42273cc96f121834e41debe219792f8b05)))))
(br 115
(pk 7 22 0x3c72ce7f10d17dfac4e9f5996d9c1d33b5c3519c5ab30ed2c0f839e394efd66a07f2fee9b576587407bcd2bfb1c887bc422621ca53ba42b462d50ede4cdcfb3efd71e58f5a8908aeeccf1d3cfb1b)
(br 117
(pk 8 23 0x57a5ba57e1d65074bb46b5c54678de33aebc47bff468ac78b2d7a7d40ecded76be33bdf0e8c39e25d37fc5076695c3cdafa598c720ffbeef12fa594469545d7eef6bea52175ded7e1765963c527ebc1c360558e17455db5f11f498576312c2303eba6701ffd9425b2ae83d3ea9b9ae852c71727e2f22fa603f5659b10d1596d4cb10a59b5f8f5d58e2acede7d6b4d727c672ccaeef08bbab42b8d95594d472075fdf42fc9c2bcad45de8bc896a0e054f3df1c41dac57653d765bd62967c0a7beb19abe975d45ab102951dc74d7d7c1dc79deaa589156723e709e9f4795cef2f)
(pk 9 32 0xf083e44370e1bd664998c1a9f21351ee46694486fcb58ecedde11085226f8f16671676af788860a0881e1c1d7758ee76766b44af2a0dfb651a8e98f37a7c85639a512ad3bb2a56ef133a9adf80a1d658ae2a4b4f015ece15c8bcc9e6aca4b4ae6cfb788479d5a2b89e54aaca0d9a063839bdde03d6386f47f8e33913946aa306c144ff3328993645d6e895a1b9de2ad151d8f37ea74aefade2b376be08c54fbcb778c43b0bd31dc23d4ea1f28c1a1bc4d7487662be1bdf69f4ad75f726070a529d45d7d0acffd4affad12a6afd7299745dfe8b438a8b407bed71c62d757888761cf8c50860f86fe74d0159d4750acb8f10fec79a8dcf740e3b5b303f1607efcea5d80ee74d07cdeff4f0853dce03c698e73f88a31e256281c36beba41f390e29ad41707dd20d5f9a93de24d2783cd80e1b4ad7d154d74b2cf5b2da9ede29b5fe502d39188768d8f45963ae9b12ffcee6acb4cfb3ef3989ed753073215ecc7d4d2893ee29ae542e3ffeddd7d23f2c4fba78729f76a64f9b2b5264b5785db1b50ae91b5d5e2d0eafa7dd6a2f9a673422c74f4d47a99c912721de384e2e9b5f4eea69f58ae72f)))))))
(br 182
(br 63
(br 143
(pk 8 32 0xb9ced322cf5f9f8b27242cd6b8abdd021bd0c37c1887afa5611cafd2c70fac56f2992cb758f7e1d29a180f44078729ad75bcaabf37295ae607439fcd89f1f91f315f96d758bcdec59883ef2ccf6a6b8bdf4eb29dedd9e2cd6e51df86f9b738ee7233dd26c9fcf49a5d39113daad0b8a531bc79dd9ae76b8759e7b8b289ef36e7679ed16391b89b214ac1f20d367a691622cf55abcfd756211b701e8913b36749167a8a256e53ef6bdf916df7bdb041a7368a5ffbbdf58a8b3d127b1738cd5f3d6cf68a8b6a7b89a723f9b4eac5e67b35f8a6a4e35088e6bd7f0b90516453d138deab8f)
(br 153
(pk 8 29 0x6f57a9dc654e31bc3792c6c19b95b75d3ff2871cdadc2e57dc2a37d79e56e15b1eb474918f7705cb36501ebd625dc189d2be65c4fc2bc6114b26f5f650afe8e38bfdc6f7732915945544eba15af1dd46323894e77cf0fe340a19ba10e9c7067f8fc0f59288ab911c51a557987c3f10671f532ec467c0ab0379c5e85214fdee8f22f32ad21c7e4457c3f5543ab45df61db74794b4786c6f7481783e515915ddf6ba45ca6502f67642efa71818aaea56ad2169c65032c634070bbc9e38da151eb71efec424423de3f3ecde29d57bb5f341503d318ac4e3238837870afe875e653a8c1f8b14cfd2b08db8ce03ca622958dc227a8908c7857dc3629a594622b0d90379a3c07a25963ff20974de6c7d638cdd13fe53a24d8382b4ee8cdb)
(br 173
(pk 7 24 0x3ede151227349937189f6baab841c3dbf786c8724cb7cd25c589e27a4d06d18cf7577a9aec29370e8b9f69a822b66ce9e14d70a29e135c9f77e42897367c64e7de151870cd42150c62c27f09cf34437086f4b2ea4c22f79f598fbe78d09c7866ae9367eb4b9add743aeb4e4fa6e2fe6a1935088d4b3b950d6ec5c5e2a93d16c3ab)
(br 178
(pk 8 20 0xcf4583765017cd116631a3f6ec396e8a27fb384879f00fd208d6e85eb60e620c4a7ce9fb2062b9c8b7f0b9f9151a709168d89236de0238711a7696126e3694bbb593d71738a71ffb4d5fc560de1dce0df2805ebb43e68bb3beea529375b0e8c59ea72ab768d2c481c961327bccdda1d73a7d0ed18e33fda377a27b46ede708cd23d2cd18ee9b86dd9f9f7367f938118e7fbe94f8b33cd1e4c4f2e8476f0a2a165054eb88e236ecbb3ba7ddf181a4c8ab22e6acfe315a9cbeb39a12fa3f87f3e82208dbb303376fb669456aa7032c9c21fd4a3be2ca0b464fa9d139964bb46ad84dfe6ed2a9df3cff3bbdd3e22e066246a9d9da6e5c54e9f85af)
(br 203
(br 59
(pk 7 18 0x19ff65217bac5020e9110563ce2a2164c4c870ff3cd43282f713affc21f90c193e360fe7dce2b74ff46a7556ba226a8557c787e8f5d4d88974abb93e5d4326c2e7e1d210ff3dee1f917089e776d30ddb)
(br 189
(pk 7 23 0xa6b68761b2aade11bcf6f737cd4b69607177cea71753c5cf30393d5679d6b9d6cc9e6b9b0cab90a0d359ebaab15fd1ffe64e2590736bc439f84cbfcd588aa19f6f0ae9024e434785d731ae4933fc4e7ecf2b70c43af55bb8f785a0575cf6b)
(br 46
(pk 8 22 0x74cd295ef993e31fe9f85159d38fda4df33fded0e8ef9f44adb596bab2b6c40cdfdb71a710cff3f8a428d9625c48f393b0a2a556760fa1d564f79ff8ce1537976151d2c4e19f212c5e5935b2289e785c8a88f3d3b0550c264f7b88ada6d78b181217b4262b061dffdd43a21bfc5581a0cb1f310d344ca735cb26e72c6d8439ab1d5c3ba1a8ae33a1dd3c65e53ecf110ea0c4f171dec556b658f3957867e67677db545cbc56ab41d687e181ffbb8ff7755976f7dee95a7a0cd55eb61ff384c85a32aca6e71ff97523e1d5ef70ddaed3994e606ab5ccaa8334635c97e2658e0e27c09e72b5b38c74c327cf99674a6a785d1e83ad0fd093e562f)
(pk 9 24 0x1fa6ac6173c26b611ba6a67f850253838ffcf553c8e8cf9bee30338fcdd4c303dac7861c89549a824df758abcd67c0eab5dde6a6f72726a127ca8444fb1c25c3c2b284c858f7363a2b5f7710b224ec32f7c33f49e21c2c1c9f958eb3e6f33ee80f0211b65b1dd917b8e823feb14519757bb0c9c3f2fe6a127ca9e5149e03ce06448295ab54eb16521a6f8de571652a9e7f5e13f73c079be37aebb84b223a37c4d6cb69f42117f952c4b79fce43c1d3b93983aff678ee269f27c895a549de74190567fc0b84ff1b1dc2b021343205ddff349ea765d80f0e8aa7cf71ee7a5621ab4544c5df3a0c8a9a077a5df3f06ed633fa562d199e77558fdcf3a5894f5f0d8adb0c3430ea7d6c559ec0d06b1af02f081d7e9da9c822a550adb2c6bfcc7b92aae6b590f3e13e196383887028599e3a5d0ea7e56137bad934bb3e7721fcd6d02ff13bc2678b876b4549a862f22b))))
(br 208
(pk 8 22 0x5d1337c4e49a759d843fe3f8ab712eade58cace3c99c33e039f93f0b27c8962878504c3f9fcf0ab87fc6fd210de0eb1ffd75dc13bb88a17df0e1cf439051a1fdef90ac4ee85dad0601dde2c1fbba0d16cf5d7be9c756db67bed86415171bfd6227c5a3d4ed91e44e123fc2f71acf96cfc9f0fddc1ccf74bfcdf13a39bc8cbc23f61ae2f343086ad1f8389d6d3f1b022178c853a28d4f93652088ac52871b15d96cbb5514ab1c33c25daff5667306c81e91bf26e35adef94a838de7)
(pk 9 32 0x5292c4f12cca3c456e69c256a4c32414790b34e143927f614aefa6e5d115b194d9fc5bc96c4ce33bd88ef94aa35590d5e9d46870dc46f13ac56abab5f602f5fcc0c937e8a8772bc6a721ef72f7d8fa56d7d6b5cc7d9501cfd0e95ae71607fa75689643c335f4e27d6ac4a97345a0acafbdb0a3c34e8f30320917a3e2c6dd90f8196f42cfc87ab54e1fc6f5cf5f0b787c299b8ee11378549d6b5cc66e9589f1674d683e81cd329dc4e2de0f142eea039142c8ac8ba760ef1e55465780f7327bf3f8cdd0e778d0ab8c96d7de5364f1fbbb562b5cdd41f138c889738d19bad763877a76ffc9a075d7e7f19ba0dafae646dad6d5401e6dfaee1df726e186ddbdd6f3cbf2d62ea6bafb28d1ad7cad9b1fba96b579104c74adcf269504dacf815b61347955665c66a7c369d2de4c82f09ed1a2aeb69af7d7d1545d891bde3bf7fe7)))))))
(br 77
(br 114
(pk 9 27 0xa910759917ed2192cb2b5b5d865a4289873fe20cea7d74f31c9af16d7e561caec6873ee214b56f0232af39a0fcb52b0c79d68c1fc4b8558aac556f6954e046b7b57794d8ef3a9e158f22ceff621f99f7d455c3a03c2aa9ee070ee189fafc66be7d83ae9df7ba3e896f0e856adaeba84221f96a7c9f959560d74f18abe3a216a2d3eff43c5719d2b71fd84669e3a3c8fd33ede2b1e3f502bb12577455dbd0ebad74208dc7c375d6bdfbd83991657dd279968f4e8e4adef0a915ae93f6b45917ffb5c8822b2279c5e3b699953f1a27a9838d723af8ef58ed75bc9fde3e3bafb88bba49cc8cd1debeba62f4d9b26ae89f0d228d2183981ba515c87ad09dfbb5cf70f084f3a60e64b220722eea6d46751ed2d4cef89fdee9a70f1c4efbdae44a61c79b655bc8bba45d38a34b32fc4e94ff52ffccef6963c23fd07eeec9ac5f68d458847758fc6a7ff08a5a0c1d1327c9f07ba7f8b33eaa2597505af8af34ea64d3ca9971e5fbaa9b672c70a9dd9138c75a579a3cefb7ae8562c6387329b39eb974cb9a7721bdab7baa2ccbd2b26133eec8bbbde27eae115d20a2e98a34b18e15e34d5ddf065feb94e3c233ab2d1eef7daeaad06f66f5b)
(br 186
(pk 8 29 0xaf06f2c976395b3502a8da731371b47a58b88ba3deeba1cc77a6ea5c726fb5f8c4a637976a8ad94cb78e963135107dc0dfdc1aa67a27a3e6777ebe87e9a6afb170e4ff8126e65d33a6b7c84f3fa23cc08754486d96c87fb3c8b8e63d664d5b358d1a90f3459eaf7b580ba0a9d96da30fe2aa2b1890f45667b46fdc88f2a4f237a56cd1a143606bbd581759bed6c376213c0bc17877579479761b02f26e2b89de51e57c02f40cbb1c81402eab5c28bb55081c2ba93d021fd2c9f6a23d0327868b5c2904aa0102d3b177567f834aaab2a1c8e81a77b113e34fb28a7db07f4d5b43c64f8ef5a43a6ea240b52a8c486ea42ba0baacee9b1e27db13)
(br 210
(br 42
(pk 7 22 0xff0d8ff175bfc9373457c2429f3f5367ec306d8e53cb117c49eb398de157958938a36a53f729e762aa2f43e049bbad70fc46bc2274c5e65aadf770f5bd1a1546d6994a7f75196f1b21f571471661bbd0bc73faeb2d3e3945eeed3eec35a53cd6b57072e81c076af2f711894f17e46d82e9abab689358f)
(br 58
(pk 7 17 0x11e9a44af0ae55ff9138ed1bc59fd937eed5cf126957985d94f789099561ffdd910de54e42e338f426ea8d7bf1847d2d97c8462ce32ba7887a04852b03bec5ca30990f27ff0a844553fe50b5bdab8f57481271bdef621eaeac55e42bf4ddb)
(br 218
(pk 8 25 0x1de553de633bdc86f1351122e6a39f23d75139966acaa3f6224fc7b74391b2244f277f90de2ab3530c6d6265cdbc85e162ea7df84e0560c7514f0ddb1e7eedec7da7a9e98c33f355b0984e4ff713fca6c36ab2bded63ab91a7bd7187568bc731e0fe2d5606cf8b3391d734f0b0a916b33791e26157913e04f7eeb113b28f3026713d0b1b2fe9fd72c7a88dfb6bbbffcab5884cd79f9b13f0c4f5fdbe9)
(pk 9 26 0x1353d5e06de44e0e53f36be77fb9f76ca6a321ffe7da6d6ec451a1d2d7db790f71c5e26d624b1b6bbc706bd8729b57ada9da2c377fa1de101583749cfedd54d627a3cd3d0e3d6badafaf0bbefcf0bbdf62717268e517bac79e671dec3707c4e4f13fc46f0395bee77d32694686a22cc9f7e5bd7e7b0dc382e1bb12c42ed4ff02b05c592ec0ed2981a6ab5eeabcaa6879e5ab0d0fe12ac2e4fea44db166878f0fc72817fafc87cd8b21d1e8b654d89d6deefffbe917f362722fcb78e0bb725da65eae439eb5c3bb1ddfdd8ff2d7d779df4e171ea1781fe776ffb3ee7371dda5877cbd5d5a06df81b569e659969f6cb7ac486364381591a9a6af77943c370b9fb361f9882e53b5515d158bc367dd5855352c51a19f7fe7dd8823f6436ba8db08946b1357bad86c49355617538f2ad3651ef78e677f63d0bafceaf32ed1bd947a277bb570d6bbd8ba6a4ef701590df6a72af99fdf76ef089f8f7e47a1efeec5cfbb75f71f))))
(br 222
(pk 9 30 0x186adfd4ac6f5bd056d2a9d3cf658ae93a2c1bbc4f1d0d45d5fa5190a9e8bcdc8d887e4fbb65bf09967b1fc78f736421d579107dafade435d13a0dd46f58a8ada2c670d063a2d7f82b3be3d78462cba67da993d6eac27c1586d1796f8b035b9784f66ceabbf06c7e359b0ffc93c4f27533cf845ca64f57eb8ae1453c9a472c8d8f7555ac40d1711ab1fd47caf40d16b613d1e1ad4e309c5e9cfb27c2f1129f7d06cc317479b90895c8f0d7b13c4f17d711cdfc76949f4c2cf39ac42e8b0d89edcaadae313bf7e1e9e5eda55b5fa6dfef7536ceaf8274f1fa9de3ab57d21a17bec6709b4a79fbb5d6cbb4f24f3c7dd7eb67a31c9b8b05c9e8f843fbb78730d597ecba5dcb089f8d6de789aa596fa62589ab53cf344d9cf2818d6d962fb7b459167b351efed4c731fb5c94c728d2e8da8babfc26b5ac4af06c9dfe5526ee35361a89ab2b5d364f3deb7ec9b162794e69efc8b7a8a79f8e3fb0e67849f6f571dd622af08fde2ba8b2062c66e98b7a7cd0b9d537e60aa787304c8ba7af8a37b8d7caec4836f77909efc7af0bf50bcd9cba7ead6ae40d4c1cc1c27fea99a997ee1b2227db1345c6cf4d6e3c23)
(br 258
(pk 9 25 0xb11aa7bf594d19356dfa13652792e25169b1eff68b353ed3732c3457850347ea21b5b7fac487178d7c95fe24289f45634c3f7d86de6f7415f50eebaa69e435b78bcd6211827533506bca6d6dae42f4f25c2dbcfb0e65bc96a60e757ab864e2f3678bc46166937512161c1787592ae59c9b88ae2d1baad656c5946d90a8b8f05c45fe669abdd448fa68b79bbc77b13e9c852169dfd8c9c286eda79a4dc6c49a69bb54e2e4b3a2faf06c9e1743cb69b9a35bdf77e29c6c5da1c7e2ea68b5f55a0db13df45d59714693ec38bd0f5594ec4627bae3448df7c7fbb8e4937bf161dfc345aec5133b0c3b6b0b3de8f4595b3e26af833fb90ef2444f8b78431276be073c2d284c056071bdefe619cf427fb3ca7c7f6227db22e3c2b561cc3c27e8b0390e851b9b06daa1e37a348bd0a878f1e62e1d40b3987b4c96b897f567987a44863f7883eea8b4f9a81d9695c28d63c376cdd7f2037e45d375e27e9fb86f217ee3f4fc720fa2c8ba9a917adfe449b768747a3bb1b0c49c3d0bc4a78376c23e9)
(pk 9 32 0x234d5ddeef34f0dba916264b1adad0e83049cd8522d0e067f26e87d39dd7f5f85df1bdde161908153e00ff90b0e8bcb8ebe37acc0d337703171ad498b4816068b13e1e65bf82d59aae059a5343afdf68f3ed667247dac2dcd0e63e2f28c6f26f4e6daa3370feb245916b305e1d3722d7143e9e0ac8b381cd7087876acd2ce133b856cff03855addf14f056360bc693e6237689a1187f162b9dd4ea30afb5f90faf4687fd71e7fc28a7f19c9ffe63fe6fdc427a45bc3efbc49bbf3ffa9a8f3a681514588fd9e17d93896c98ee2e59d1627871e1ffb64f898af97f931b3c916376b3fc38eaf4f84d0f5fcd56b8d68fa4ff1a3787c9ab4a3d3d9349d756f1bc9b07d440e173a7a9ec8bd6b9153264159f8f5e67b65b0d06317df869ad8ff15e94f9aa9d346def6244adbdc86ea3bcda0d62af2dc396fc92daf9efe67d8ddc7cab166f2339e5bbc9be29e85844de1bc6e45f9468d0c0e5ff513d93273bcf56cf767343fd90e3b8bd7995ec178f55f4854e9f237aeadd8873))))))
(br 84
(br 164
(pk 8 24 0x1feaba0857fb676221cbec9345eb2853fe3c43efaead91e5bfee047dc0c19023a15d4e8f419150e9b968baee422d9d1ed832a9f3fc853e1b84d6defa3c543b2b0ae39cf3c82622218aeb267c58f779d264d459270424ff7ef6b13d6d1e1a1045c2b163c42640bc56e499fc377b93c42826ceefa6c6e7ecfbb791e5ab65f7bcf729d3c5f49c89cc2bfe6574d4859142b27a6c8ff3148abe868cb4f7df7e7678e17083e393a5576b62d1b08855c34170dd2d8190cb5c86ff7e14fb21645142e42bab62ba0e1c478fd2a81a78a430691e44f1db933b9b1deebddde1b5b10b0731978ba6facb3729f17cd22becfbf705e6de57d21c6c9b4dc2b3eb60db1)
(br 180
(pk 8 26 0x18d3bdbb0c5263920ada3515b3990fe129ca761fdd8b95b3e53d9b82e3b6690e157b5399eda653904234e82e81530dc7695f26ce44d1b53fb0684e55c0e02b44a9dd5179461bbc989f73e15f207f622b3740a2436a36c174d33d23cbeee7f4d8d398ca16895d0ddf94e1706c51059ced8e22d4efbee73ed76f145e7dbe7f512d9c9ec397397665456217edd2414eac9f6b6933c2787ec5c7b93f52dcf8411d7ec0411a2a56e71a9656d5739a76fc3bb2fd99e7df39dd169f24d4ed47236c306f8e0a9901da917c4a72257c077b229cba86c2b36311acfafc1b7d)
(br 228
(pk 9 30 0x34773944b4a40ded22e7beec0ebfa1c621ae9518f26ec33542bbdee2be23d2c8aaacb789abb5606cac35f48fe06ef29cfc91e1efc2d334689e94392ed8446c5f66caba0574d445ee0e6cb136541ac340a19371974ed9d20d31bf114ea8b1eb320608cc9c4915ab2bdc0f8da6d0addf4e040e9c3a43278a154dde225cacbfc342ae9a84ddea2f745ba56cc82771e1b29cd8cafaef457b2e2d5ded44adbbcd1afd94d6b43ba183b860ec51ec8571fe261839d29a64076ce19f1cff164ceca9b181cd0c83a89e48a98c9f985653458f215969d2c2a19c751ef7ea65ad21d1575e24d915fc675145bab3c344dcd3dc1da8b86b1217208725f90b89f70d3c7baef15f64c85d462873be7bba732629fc57d241227eedddab9fcfbbef42b3a656107dc35e3845eec2314f121cc799384b5fc9c6f209542b188883629d237d11952c0d8967bbc6befab86bd2855d798ad6ad89b5a3f66b035fa8876dd26fbe68c4b8a568733be9cbb96047b90b55bcb4f)
(br 212
(br 59
(pk 7 17 0x2a40ff83733fa89ee23cffd393b6cff755b8f0a99a756e588c792664dc2d5c2d5b7bc24dcd9d7f0e1ca7c325403e3c316769bb3e299e8f082bb18cef38fd8f7bb3d7ea76b0278f87830a8e62cb65d270b90dd514078f0d)
(br 85
(pk 8 21 0x9b7ba24a7e10add22ecfe168b84faf8e727fb0e31e157393fa81be6278e6d9d43271499d403e3c88462c20db353fe3c650e5af3cb7446f0dfd5ee64d75d53c26f0f062d274083486870bba4d46f11537baea751f34277f9aa05ce0d208b49fe2fbb4a6b7a282fee5d4f13fa93f8351e409bcdd81af70e4ddb57258880f4ea2daffe86453a7adfee9b478824f02a74a8544628a7d2fb7b8c93edc73)
(pk 9 28 0x268ee54bb3a2fa735ccb38ee77d179d97fba4e9660435f6a76d9fe95b9c1a8b74d110b35ff8617306205dd15063968c5da9ccc373dac9acf459edb8fa9c5cba49addad5cef94a7dcea7c71bc74f277ed4e8b53ad3c7f0807775393af70d5b390e5163ca65f49bceb571910fed1e6ed708b69ec36afcef25509e6e2ba9716aa25c61c9fccbfbb09913ee7b8e4c8398bab8c0dc21ca1da33dc34f6db2d917ee0c8b9e12e2914363c68d7ebeafe4cfe2ab6133be56937376f84aff484ec9bdac0d4ac9e6a51b66aea731353dd7dbb2251e966bf7e0378e8ac25a7df45d9dc3a2a2e217a61c873bdae740d7d8e439e956b9e2ed39a0641117d42e9d7d84f36b980f8645899d20f9b39082ff644f3949e7e916f302f0814c99e1a5389f9c45d327a3ed88f8a118541ad68b2deae47f528990996da332fc94e6c8a851bd3c1cad73a7741b39a2c937854e4ea2ddf3479d9e48b2747df467f3bcc72131523e6a220730fed068b1740c1afd81cff3282a2e723fa487831a8cc584f3611b6738cbf4eeba49a7ce1214dad84f02a2054f13ca247c9959ef211b69b1a383207fc64e98bd7cf215329b27835ce4fbec65fe8727dbd5c328f61937b5915d3b)))
(br 196
(br 59
(pk 6 25 0x7392c37d41a0fbf43744b2c731ed5dde68c4b4f7890e2a37dd12ceee79d1264fcf13fdca76ce76a7f89d1bc9cf8f7dd73fc273ae99)
(pk 9 26 0x5d8c9f6bb3cd29dbe326e196e89c76b0345773c581ab71e73a689eeeb6362ed16e778457a9aea5037df419ed3dabb7bf4e09bdc359d4df2ef2e6f86193b5ef834fb25a2ed9eda71dc7bed6684ec0f1622b69e2edafbcd869f7380a9bbf4fbb7896f6b63671bdf06adc791ccfb7bb52691357ef4e6efd4fbc244bc8b844ed3bd124fa2459c9abd31e2bfb41585b3472387c2784ddb4e57d4c397fb46303fde92d68b787a836f1dec57c11959fce91b15f0d917ddc780a5da1c24d81cd007fc9aee26e5427db0d2d7d49bcf3b69cc8f52a061ec0f4d0efb7380a360d3dbae758f3cdbd4e7be8f8923cc8d53a1b1afd80fe5abb99fc89479a84602cd81bfb379d28f65bcdf74cf69506a067d94c9d0e1b3a5dcd586ca4e3fe5e1419e124e9c4f8dff68f537841a7dbbb0c8f8311e362fe391efb324567499ed53e3929ce94a7db46a710ffd0e2ae376c2738cae40d96f2a724d861325957014ca7d6d3e9d86c541aef3eedb29a84ede2227b72f725bf4d5d96d7a67db6713fa46cefb17294f096bfbea7484fb7eae64fb3ed3cd399d23268c8652aebec9b6e5d5aea757ce3037df355b7ec481ab6cb8f04edc89ffa8f195ac87eb3a37))
(pk 7 19 0x9a6ba0a16cb79b9c518ae6f7fbdc1cd7e77d90b3977f481bfe910defd1cb462ae1a7ed3b19309b9c5771fb8e937149af2398b26b9c46e88407219a8702934840e7279b9ffc771d181b2ae2338746f73c5935ce410e8b7ec9c9f458a3f2f6814624fe0d1df01e6939e3e6224df71057eee7fb810ca6bcaea8db))))))
(br 108
(br 165
(pk 7 16 0x627e810fd2d34599c99d951753603f398e61d0f046eab74b74a89b944bce14baf1fbc16afedd590b2989c6ecb517573fd90a74c096674ffbbd6e8aab07077e88390515359cc0727535fb2ba8a9bc4d4b6542d96ef53190dff465322753517dae2ad10377c84c5aab06b5)
(pk 9 32 0xb7fe651dee31a2ba9d643a055d213f4e45a9f7031380e1b9cc9f27e37cc8db99029f06872efee455d94ec49c691b3e821c79cffcff08d148d9f676ef86c09c27cec1d2b351961a8df75b9eff612714bb45b4e5fd699da5876a8dbce70e8786a5ccdeca594126ffd4eb6f7af0ddb1a5d8def771bfc3fe90cdb81cffad2bda313ffdc8350f0df78dda412a3be8903f67dd33ef570fddf5ba7c877f84671f521f29446cd57614c99e7ed12c344bf15a34e951a1e5c5bb477f5716f9315dabace2dfdded3b8fdab92d7545e70e258dabd173c3ddaa1532b67de62a8567bfc7781133399ae8213c53fda32ecc986727e33fd6685642950d83427ce78e5332cf1fb533b595743b7cc43ced25db96eeedefc29e38ed8a2b915e37d469ee59ad976b9d5a8753412fb7e3c4e946dff8e08d9dbb3dda0bd711e3a34b3415cf3b3a6fa79d790b79c522bcdd2819de676498dc1bc61dfb89afc6f37781797e5f73b77cd8039c8dd0e40eb45340c37853a6df398e973c28dcd0fc9f3a79c5a8e62a8915c0aad8d06a1ea72cd0affab))
(br 164
(pk 8 24 0x723632ef65937068fdfaca1317406f9a8e5aaee3e8174820e774e3f3dd8ae7774a07ec431b0476e40b4628ba7ec118cbbcf7e206feda820f5b74b033fd9a8dbc4ee4b652706eb98af9b5f323799ddb9a92cbb49f5181cee79b5f068ad9b91a19ff351bd4426b5a1e19f7cb20d23567346cfa2b0c89cc40dff689f1d7d1b0360fd50acf7d7d26a0cd8fffd15ab8a3465f5f62b1437625bdb)
(br 172
(pk 8 24 0x3fca1cbb8376ed22e1ad9a9c22da08b586f3385fff6676313ba1e7bb653769c22d3effcfbea20cdd31276e35fe9b750da291ce165994afb918ae8b50a6ed59c550a954b31a1b71a1421a098a9c4ce93bbcc45e93b8dc4bba715a15a33ecee5bbdba9aa16d673a7d74eef7038e54eea3274a9fecfb715802fd4f8d96d7eb2537d8c86fc73c277358b6235052d869757e19d95a607fb193df8a1ca8c2b7318815afbcce175099265bff0e4346f358b)
(pk 8 36 0xf26a42b8a8bc23f039e63778aeb99fd0e531fcdba88706c5fbb7e9dda9deeb3023b66e43270f48ce6f089d7d676b89c2f7bff1c3fef1ae2719d292f570aa657d676ba825fe588b7792dd27bb198543a2db86ed43dbbd96ef68d84d45e94819df3468749cd6b3bc28ce56f4905141cc415f4a28cee73551bf3a41cc82a68b0f29adf5c0e787f628fdbdde5970acfb7b8c51f4696e68cf6ea4ffb96e72cb449b903976bdbb42b1921d6e37a6c43d1fa6a2536a34787f629fdb2a15938f09ecc5126e50be419fb19cfc706a6f4a3979346878a164ca9a257455f6b69a189c915a3569f7ee0d29cd8d4f3fb15039d3365ba2137ba6a1c6427758b73fdf83314eec3069ab9dd40e7bbe8f0915575b3d98bdbb3ee141bcfa69d4fb9fb1cf8eb71bb1)))))))
(br 189
(br 70
(br 106
(br 172
(pk 7 19 0x14cff39b65b3377b86c0a2ae7016b4e320a2c061484d980405e775c718937319a34553f089eb6af26ef1c365b435f5b3568ca9418904e55efb13733778ac0e436e2dc0be39acf1cf6f39dd12855698c1cdc36b8ee9b112655c05e7090a156c030f1f673ab3fa09264b1c84a637b4aaf761)
(br 222
(pk 8 25 0x35fed6c368556b9cc60d9098c55cf0ad2f21590acd3d8863a7429ae40a9f0179845122c4dfa14c618a2d39f76e78e360cb0abbb1154bcb2054d2124c62826e571f264b384855b510fe59188232597ebb121ae2ae39e3a8d697462934fae7f35ffc29c6f26d742614f056c44f13f3e157e9f25984e46ba79754efb4d154bcc22be4de2b77c4da729d9caea7cdcb8cc6275301787f6761b3be613849e8f8b161f8edaaff2a9dce12c4e4b26069790ae38c3b115d718f2677c62cecc2810292d37)
(br 232
(pk 8 26 0x6d23753ceee7b9c627745984af35c525edf6b8a35e0a0da5b6648d1f146bd74e4f6f15326df938e06d8c1d9e57a9472bf37dae0578ab5b3534f13cd61e5f8639a65f367bbc1197667f5c99efd03d8ed5d3c376d2519189e7220a6d790f6bff9913ce735787dd1e647c13986ca56b8de57637e89e5a4991386af2be5e15390c6b3c2bfc9c0dd7984c995e64d6b647fec63028aeeaad43de231999f32b3c861dad91f25ab49f6e23e91985d5cead27b2a98b6c69fbf289df2b3fb8d6e6930babc54e9cbf39f7)
(pk 9 32 0x1ae51785d37fee2ffde25b3349eec67bb84f377cb1878d1f7946d94a5b1d9c0dec6365bf4be2814f6d98c76ae85685e47c8545decf35cde697d8e50ccaf75ba73096e1574ff7034e39befb32fbb667b355daf28ab517f729df4bd3eb8ee06051c912e13bb07de6ead9bbb538e6fbc55afd515b34bbd5e8553a78c9e51c454572edaeba9f1c814c2cf45bbd0a9643de16d529c57618d723936726e592fec4bff0a7c3985714bf02f3d9c2326129c37ea513ee3ab48a67315cbfe725a7a5e391dfd7104cdcd22143e9cce6c2fb48cbf1a85baec34bd16e74fa8ae9b98a51e922b490f20a7c4c1ff572fce6c7818c7b32fcbff7ef17e6b56a1ee725828b1edc294420bbea702c55acc75e64288835a43ee272da18e6fcd28a70370bbcb1e73c7eed5394a1ca786b4b3098c435b1d96e16996cff798762b89dd407a231ac4ef977818a51d8e46be12e8e73cb15da77749f73868714cadf23e51ef25becf63645655121a9896efafac9876616bbc566e50ae777ab5f647ceeb64fb7))))
(br 42
(br 108
(pk 8 24 0x97ae8769925ffa439ebfc8f865083e651fa693b0f72c85aedfadcba2cefff34ca66a97f521c846c1f87e572a1677795d029be3d35531683b79d2f028f4d7bb511938f2ba5d3276add11afc377317f343285747eb21099139c90f3fcaf1558a5a633a257e311df6ae90fc9d9767c259bf746d5e42e5e139cb2ceae12ed6a8c6bdd7786d3e77a59161e43f2ccb6a4d22d3b6637396e977f385aa3f4e3b2633740a2374df9de8523e8abf43e24f2ef75ad0fcc2af5fd5839d53e2bbbc32729aa6cb1ac4fb94ca774f10fa9c67039be5d8758ead3c7a46512f6db)
(pk 9 38 0x990d6ddda1f2ce277e595d50adaa46f337d4e692a8ae5dad6ccb6ea9606bf09c2d72c37eda11d69cf9b9448ba436a670386a03bcc3b43184a5cbf26e51203e9f15f24b55b4af3ba8721658a2c50d128b7f8ab2b4a3a99c61358ed27f56aedf9cf4c9687217b81c9c5d2c7c2eaab48c8b7eca776b6354fe07f3e23929cbb15967e45558de871da8566cef16cc0e0ef2d7d25887d6dc0389c9feb14d4b11e89c8fb4b2f0f5747f4cebee39fd2daddd2f77981de2a748d0e3d21637de1a9be3f1d9dc685ba4c637bc40ff94474ccbea276fd7981ca7ee74b496cf4eb71c3fff4389d121b8510c4b8b5e3f47ff842a7e390c6249c02b19fc40e1adfbd6284f639e3566522e16d44fc2c4c42de158e4b6af17c8e76a1aca8d7c2b7793bb48d7f75eeb6857799))
(br 58
(pk 9 29 0x1af2379acdd0ac37eeceda544a29e21b453d1faad77ecd2fd0eed78ac356bc28923e076ccdff2ca534b1bd0b74bc629b391f1dacf294df6cc263f3492dfacaf71ed782ba19bef11daab1fa2cd25192dd2fd09b2bdd7e37224af45fb6525c178bffb7b0860778b3ca309c7f943dfb01ec74480f8714076906f5656f4b664529511bc472b1cd2baabbf792584c437b32229e3753fe5866f9a55a4b6ccf6af1d867bc6ce1b87ea7a61db66ef34a1dae38d6d9a46ab779be32a5246d2534b56db8a543d930df0e1b29b9fdc153fbf2be04bfe910fe3d39d62863bf19dfa42397d8f5efb0d0e8564b79273f4f1eb5a0fde6afbc6345892241da2df7e38f4362737c89271fab15fccf761587098d2961fbc86efcf316e8bf2fcaf934592d5aa726dd157b427358fd35c3c27af3c785e15e1d56b1dd2373e234f7994f1934f7b4a7b15c725a1ca52c7c25f8f50c4fb721c76891957db)
(br 74
(pk 8 26 0xcaab3ba1d5ec33ccc8c25d14a7e61ab0fdfaf766afd4ef8910bf15d6315be3a27dcf1fb2e9e27ee78119da950fa6536af966594ead7d13b1c86f6390b328dd12640ed8cc2276fbbbf39fa8a9fa2332c2cdca25638c70c9ebeed5ed5c96f24bc1dfa429d723239f1ee80e696fd5ef77f8dc73f5fb0fe997d2fad5f9c0abf1ce594f0c9d3c873afe9fb74dc8abbaf63df9b8f6c3fb14a70d32acf1ee987e6ef7ef3c7271fec9e66dc384efab2ed0e6fd0bd0f4f79b903f6ad21b5d4e8721fc71ea25e1578cdb)
(br 266
(br 114
(pk 7 20 0x29c73dd03bd997143dcffe8e7bb023d8dc58c539eed8e25d353dd7b5c0d0f58a142537deead21cd1dd5e725d2950aa67e5f55e1cfeb0ccad94d5fde9a68ebcb29f43c0e6ce2a4265d8a9b9d932c6d9635a3deb9762fd9e26f8d2846f57b5d0f2594a25d8e32ef03a79d4fbaf216993d0f04b56f7a7a94137381436878e55f7452c5ab)
(br 108
(pk 8 39 0x659efc5e74f8bb3b8d58d02056786f9f51891cf1201c306355c82b1c9330379ae90814aaa7408d793128deb5adc4a2c2ee4cf615baa89a437115961c76ae1bad6a28be71bdd4d2fb3030733b7766fa17bc4c5ae5173c3d71c20b721d98d4a2969887f3d59575e658c9fb52d0f7d86ea2eaa625d5bc5ab9a5c220a2aacc6879a54ca5bf16e7dfee74d1c5968103bda8aa74489cfc5280aab19dc0c8fbc90fe753bdd4c8442a527cfde216aeae82156bb1283e2b678df55a886eaf7894aa6a76334f7902294de32cb5f89cf1e9cab979abde1c2d1da2979c7a697d81d0218df8def34d7b85b4e53fb4ef53d8e1ddd3cb2ec4a28cce39ee8a7fa5f4e3f65b0ff443b5534489d83ba75b25bbd566d72625286bbf5c7ad)
(br 120
(pk 8 29 0xe1b9dd5e87559ddbccdf655f88716cd42d3fdbcafcaf528cee2aff3980a27572ab29d095eab95e72864b12c0ac8adc896d9cfbcb15ec6bf1adabb2876f2cb25b843db4ed41f2a9dd5e2acaf25292cf45dfb7baac0ea2351d92d96cb127bbcc0eca9c75181269a8e59ef70dd4487ba553bb292fc2346bf6900fb545fda8b2c9639b62460545ad6392d9aeaf0abf5c728cee4b28d5b2876f269ef1d65ffa0ec7a5dabaca4b65b4abf7b)
(pk 8 29 0x5da43aaf5718c7687a9e294c3bf1cd2b66af963547c35c4b4a55b57321ce8953c556baad98d8947bc452777df96ca3de9c7568fc4ee10c435f3a71c544fee391622b7c758b5da577eae56b1a1fdc436ae7091f0dddffe53158b1eed50aa777c48fc32271fb0dae8a70a1f7e7ba2c6b19ab2d9c8dea3f63c939f64ffe8b35bc75c426cb78b3c8f9c23f5b3da20d8815ae6e4e16ae63f722d11aa8bcd63adc2aacff1d86a2a891fb4b1426ab385ee6f28f510da4fb392da047e37f792c9d9faf0aadaeb8e358ce319e9ddb4cdf3aa58a38534a1c0e47ddef756a4606b27337e738ec72139fb2d6f29141dbfa077d90e96453d3542ae9375accaaceed44e10ed02ef1bc26cb5baf087275ad44a7af45a98fdaff6c309946f24b657b))))
(br 108
(pk 8 28 0x96bf02b5d0aaf1c0efc3768567a7cf5a8d7ec07ea874e394e5722c2f2ffa4bf453f3dfc453c503fe26a6f0f6f3c2d5ef7457984f946baecf81067a70dabd9497fa53bec720707d7e89a265ab14f14b8e35dfc3c1a93bf62489fbcb3deb407b614f946bf6ad43c9643120774f0fde1bb1646f3c4ad3aad0ea243f2d9e28fa91f11fbf2167e4585e19dc483f7b57027379a9da8b51fb1a99cbf6592d44b2ef776558edad2fc7fe60f41ff481b7740cc535afc32d5eeb68563f21c9c513b5abfcd1a398abf4934f8d687a1ee39fa5721ddf329bc251c8ff3b2feb4bf4b19d9fd784ebf0542946ad96a5)
(pk 8 33 0x2b62633205739dc9644d79381c4d8b6a79c084f63977c44b393ffc9e73c19cc81d9ffa3c3e72c039afa8fff3565584aca9a77579bc37a7c7715de7b5b2ac47d0ad49aff5ad9e391545fd896cf21f50af988bd52cfecb53a68ae506ffbef2164b811e41d38e776f0afee9eceab45b2a8cf30d685f0db7e93efb1c8ae2a9c77e90c0ef37b1b3ede1408aba5aef6bf47542c8ff3b51daba0fb2c967862bc5e56d9689e158e21715e3e5a5228ed45968577afd5e03f55b131ad69e5d487273f0c28587707d0c9d7eeae9fb0eed742d864e51ba545de893d7e90be2ca676bf7b6d81b16b2bfcd933ba1939afda15afdfaa29c706fbc4ffe2ca35b70e355b74babf59544a5cb1856c36a2f1ab79f7)))))))
(br 84
(br 115
(pk 7 26 0x3a54fdd0d11a161b227a5968b2190fd81f4590d8b506e2f7988794adf15787631899dfe4fbba4b51205d285ef6b4a4b7dafd3ca6ef367f5f9be431515d5eb156a1eeb48e45def7fbcda5372bfac411b290ded34bc57e641b9181baec0a98733a54f668f)
(br 113
(pk 9 28 0x7b06b3f896f76540ec342b45916a37b39e3f48b8e40becd3cc3891effb459473a2c358392663176a3d93f3b2249e0bbdbcd46e90b21bc5351ebbde271dee4f87f370d45d94cb0b517b383e8f5d217d24f0dcbb75fb35cef4f4d351d91e4dfbf082f12055fd627b784c65182f0ef1f742c4ff372583e43b51cb3b458c75d2ee57547938fd749e6d26a9e7bb677b38d9a78dde2437909badf97eca135191887d74464dcb212876787ccd7cec0e5f87c96ca095aed445c2d4ef9c597f9afceb1de2af4392c72424e65115a1807fd7845c7df8ebfac724ccaab814d55e392192c857d4fb3dec873295fa8d4796ad745f3916a3786e8f3271ee252369566ebe85c8586e07ff2bec71769e1383739bf09faae625f183709c0335165d84af17b398ff428ce595f6bb9e3293f84ac5)
(br 118
(pk 8 24 0xf7645f1f3d71d93f245bf86ba722c8c0e8921d080aee9d327ce96568ba28b52cf30a9a15efecf12fc44b9d73914c44bf67217a75cf1748db2cf221eb907d43778b2c840539271f3c2bbfe048acff671da5d073a8990be977d79d5cf444542a5d33a9075e391bd17ecf2793cf8bd9c26e937c577da9eba8b2f0c637380f151184ea6a304d4d3ebf8b27b22d335ae29a636786b42ce3b2fccdf0dd443e45211398c26f0bbc2103bca59bc36a2a625f482f7f18ddd871788b4e271fcf3d3e6365b666b899161590a8ba5ce79d6a254d863b)
(br 117
(pk 8 27 0x3b1ba92c85f850314e79f2bcdda2ceee78a51a2348c620fa25b33dafc9fd96e91f5122e586cba657518c6d9620dde70769673c092f87679968b3ef76a26bdc2bbc08af289f9c7bf3439beb9975e26bf850e8b4d2a2c98f0c30d47ed4d67a1da8862bb2c432a8173cbc6a69f726a5fd2658a3e7ef33d767c2a64f28a3ba1466ef9cca759fcd7ff514b1726a7d2f0d7af5a7b914ceca43ae839a40ae71a5a8573797fd25cff3e5ace7bb5a2cf1231d17793f9675ff4f)
(pk 9 26 0x1d5960fabc7df5449968732e25aa71c9602b19e2a7787f14f09efc6b0b3abd938ecb73a2401fbe703afa1b9469783ee943a15ac76a73a71fa8d296215abd8d9b31d53cfbadf709e24871dafa7e89c96377846f42cf7ae06daa16f7c550e2bbf55a1b92c2e0dcfb8c937856b15a17fb27810d479c46f140abfdd863dde503fdafebea19f62781dd4fb395690c672722546ef07cd42e19c8677352af968322455abab72bc244a17a7cee19ec777827323efb78437b513f2d9fce4f92d5af09ac39cef7742b7df6a432ffa5fe378e5b315a63c436a74e39edde0d9ed86f30735fbab5d5e86890dd02859cf7597ee461bb0d908a92c2edacd0b4c74fafc865fbadd48de1531306f51bc50ef0b0dfe2bba9ecf1438a0c6d5de21b85dd4effd8d90876498e5e15d1a83bf5b334ba54c76d1)))))
(br 123
(pk 8 21 0x812158e37a1591281a25731a5e44a13f668acb94f2c0fdb0dc4bfc42b38e9ef25afa81f7eb529d940416f8bcc376558a1de4364f75273c26325e6a050e4d1bb2d6c97a251012882994a9fbfef231817aadc016ba1ad2fc1f2dd84d34711bb57becd4255b44cf8ad1dd0e1fc545a4ba795c2b8dc1b93b2fc5127b390f670da1d6247e467b3a6dc27a60de53197eab58adeda8fd86ef37943)
(br 115
(pk 6 22 0xa2978a9553458f9484b42d3b5e60fcb86e07c76515fc0b2d3e8f0868a79462c8120689090cfcefba28d6e260db53fd7ef0a3de27721f9)
(br 163
(pk 7 28 0x23de2eac9a69a596ef42cf14f589dd16076183e42ff1c95663ca79ad0dc0bf927aad95aa5c5782f0e25f8523533558aac0eadf20fb2c37213acbbfc4b4f13ce49c153c287e596ef40a1631d2e4990b0c371c83f38e357ffd843e2cec3fb5ded5fa1cf6f345bca3c1f3ae58e9a68b3dbcc6eefb718c7242e321b3b45a3dde0fbf52eab58a7c4f073b86efb89)
(br 101
(pk 4 8 0xced5befab668157eab4f84a4b)
(br 203
(pk 6 18 0xffea392793837fe51c35ad1eb713f2c2dea5d3f06feb3fe65d133b85761cd42c0ba3d62f08fd0bdfab1d6eebe7e4271c9e6ca543fff07cffd740a3c13c0bb93fe4d7c307)
(br 227
(pk 7 25 0x1bc0b342735e897657de60110a7dba5c4e78dd0ba230d84e1bf32181cd4625f851e7221bcc4fd41beeadde2d751053aa8b2bbc9fc0efd1ff92a7721dc716c322d87ef9e5d436075161ad67707ca273fe154d1330d3457458150b2d)
(pk 9 25 0x2b8579f45a1dd4a255ae09fa698570fb0cbaaa876ba685de2546742c3751214b0ae50e6b41ccbb0c85d51e860e63cfcf1754581fc9354de7fca2975d3b4ea264587284eeea2d0a284ee817579b2a2d34fc1dfe0519c26c32e8acf938e85bed45decb5d13b095d469bf258d87e0778a8ab42a36c33b8b426ffab0173f752af7d3ebf0a8d8ce1316a8c8b1f94645cd7f9dd8399a5e6890ba8f94f0866a0f26ab578ae8771b5ca3167ef579a1e05099504e7c077883ef37be133b814de1fa8a597516133bb0c96caa33cd0ceab1fc89eebfe79511c90dd40a4b28cb6dc7d8d8f33f13a7a883f3b5457d0084aef0e67edc5ab583f5e55d3ee30089d38fab5ae15ca59c27d13f5ac1f408384f863f6e8b503167dabe3ca3fe1bde6b716bfd860f86f071b83f2ab745a3cb3ad612bfc5aa33ccb8bcc1d95445bd49f268ac5bc40acbe6c564ba880f5a039f9e396b587e1f0ac2c965bf989e4e798b89e4b1b0a84f9624b78f0e5464d4faad6ea205f2155bbfc1f5c4eec3432b47e9f07d16b590c0551f55bb)))))))))
(br 84
(br 196
(br 118
(pk 9 33 0x3a445fe2048c2d0bdde7b206cf18ed7c35fe3df9bbc5ab8ce51169efa5e10d89de919dfee7069381a37fb0a90eeea30ce2637d5e831760866f16ad6af23d25793a56f0fd906a30dc26b30350b1cb4ab5a6bfc6721bcdece1b5d0de460d8c72066fa16f3719cf6bad7ce7169ec671da8ba2112062d077986e1f3c7692bc231e122ff2ebfc9caaf110cde3721a3386f963bb5f51fd00d7b51788e7f2b566550dfed4ed2a737295fa65f9bb5ca30474c28da5afbfd35ce78e81a8a5867ebbedefa0d0fed738ce43ff93e6f749e3e6e21d2d660d659ed8b32e4625a0d932951663738d9ff5e4381d96591579c4c6bf3d101bd2cb531bead9d275ec2bb9ffc3733c6d5e440eda2962969a9c552b81398d9eec8622b74bcdd96af33ffd7f04657a9f62c705b9f03ef976397f8aae6e8660652a166f845459e8b446d2bdaee339974d3e0ed9e371da247d3ae630392d2b5fd76d81757f93fcd98bc389df1dd2f6784ed0970ed274abc230cf23778f61f0dc4b07ca3ba21c5c377fbc2ef1da919ee88f296e97ea5659a8c488be93dfdad99)
(br 108
(br 62
(br 212
(pk 7 26 0x76a03db327fa49658e675ad36771718e1635b7888e46f79876fd076ebfc5ff573dd34728b3df2d4fe7ddac54fb7387493771f6057a57ebfc9cfb73b3c935fc5a9f7e8772cba07a21a31bb25a2da82f2b7e9cf45fe9b5d27f2fc9fa28eeb281c45fea2df5b)
(pk 9 30 0x104ee47dcb3d5f9a3549856bd3a40c03dddafd85ab54ed56f2d67abd4e635fc272b06cde7da7e6dfe116f86f2af309a4efd1b2ded6e92b13afe77408deff155d04f9c445c1b7daea0627f9d77c8dfd99752c35ae990de7bb55bc26baf222ff075bf69c0cf31a96bf4cb22376ff3bbec4fed3dcef6f5b08addd709fe4d1901df6e76a7ba69165881bed571c317bfd6fda49ad7227e5685bdf0edece3789c962a77798c607f2ef24c656dfe228b518a703f3b0c54cb1d99ebb08ae056d16ff1bdde2249837897ecf6a8cdfca1109bfd9ecb4d9f774935b77d10cee339103f6fd13b2d3e9a71805e4f8957f25a9cc0c7684c6f9a4d6f86fcd6327434338b5e4964e53c58d5fbdeefdcf6a20bec6f2a35499447707397985a1395c559e49a7c72bf81dfe37957206139a8dbf4fdeb93f689d73360ea889bcc274b226587103a2defb551863a2fbb64f963a5a6bae4df06c4c273939d8c37b46cf09c765bf27989cc99ecb51840d2ff4fb6b773b))
(pk 8 26 0x5681fdd353ed4af9d729be7e9cfe85ed9bfd4444339be0717268e417f2d22b5a87c9f1c8dc5afa8cbcd4597ec75e74e38345715111bde603d639bea22cf67743bf6f1ab48de0d115280781b60b55a8d8c6353ccd591a9c30ad169c74ac932e9c888d7ec12adfd2ff27f1dde05aa0ebcbadbfc742f3c7690b4ae4b0bb6928c5aa95f9ba7372de9a39fc231a8b5576ff4e67a0574f7378544a0d04b6cd1902ee7deb98cf7206d72599d99fd1a5749c79ba9584efa89d9408d2df619a2b668edfb30e16784a2cee3e37ba98de7666bab82e7e96a042d1d27e74f70534bfd4e2a1d8ba673cf77728dbad870d9fdd9ab29c3f6357bb28cf76f9b33577a6f5739fcad9f6e71b13ed59656b79a41afbe761b15c72b6fb92cc4ea5cb))
(br 104
(br 120
(pk 8 25 0x7b80fced7c37798ae2a773cf0cf7e16d4df10fcdaf88a6c37150cee715c9cee678d68bfc5b87123dfdf4e8e5162aff6be3b5e65dbde1bc4f231aabc55c645cacf770e20da8de015881c546bce44bb8af89fb97787bb58926e44d7b4a93990348f3b36743eae16a47e130d3e2ba88e516379ddfe9d1da44ebe07150b5441e7712ff4e95faf367247cfe6e1bc33e1e5912222d1079dab9be85a2c7681deca277baa1ae9abc72ded9c076bef35ade395c7b959ce37110ae15e1c3761adeaf7513a567bbcb0f96b79b4a5dcb57b0cb1773c77bb2c46ecf0159b38c73ad9fdd4c287ca22502cf21e9d34d9de6e5bd0c376af1798d48a46397fb28aecbb677a6c673c21f42cd9cf761765b9cafb819abadf8640dd4785dcf76cf36722b626a1b56521c86f66590563129de9)
(br 121
(pk 8 24 0x38ce4e97dd910e55439f37074ce43ffa2422b6a93990b919ffae1db5ec31e3baa1602be97fb9c78f486a4e63a7ac8cf1c33a66c0db104b86e931d1181c1ab1d27348dafa16338ca6c0531ac5ce8668d4ede2a0a9d418ceb1dddaf32ab9c9bb4a4feff6b9be9b61c496240b0e68cef0bfd0639534d88bae596287659027bf34052d30c4dedeb1e739fa8946ae456bb3817a4e6d43c7e7a76d743a469af331b0c721f035122d57a0d96e722596d99ed0723351df735c6a7b44918b)
(pk 8 34 0x1fd366e9b3bf57219eed639eda5659dc676a74ebe0d2de1f0ee818381d3bb567a7f00799858ed225be74dadb300fcaea07b22bf1d6f32d9bab2c1ff35378fba2c4421881cf588772da840f3c129c6588967cee6afae4d40e79036b3f874e93a6b5625b768940da80d712b143986deef6ad7d0b37d36b1c55a565c4627c8afc7dce911ff0b7cd1610d96b7a6ce7fa6392df74a7b329e5b64dadeeaf6713626db66b5a16cb78ae9b3bc237a2cc7231ef86af3dd5e4562a85807e518d0b5db5805879b3c3ed32bdd9ce128ed6956b6a30c4acaaf5af66784b5c0a33f8341f37d75d5b3918dea623445bd237849fdd445e217f73dd66f6ae9a8656f7bb458dea66cf2730d9d1259b67f69464671cbbed8d502b1ddecbb7a1db329cdb2bc291ba8de37)))
(br 120
(pk 7 26 0x95bc61d749bf6b9dde7bb11087964ad3f88adaac7778e53e2b8a88ba624af539ab7c433574c5e359399c0c5779a56af4fae9b3bda6a22f19b294aff37038863578e3789d39b9eed66e5daf103fb728d9e1c6a51bc29f3671cbbdd2077b1706ab2447cf129f1cae3bc41f4380fcdd1ceccbea4b5b)
(pk 9 33 0x961a5df3ead69405642c1d954ed72581f5be90dda85721b5c96a701598dd33632e6c864b3913ef08e4ca7e69931b9d163783545abcdfe4d8124c7209f8624a57ebbcef79a16c3cb65115337c19d0acdc93f8b57c712bca2098fa4931bd5e4b2573e327b8a763e76b12218629d71f3bfc9345a6b2abf2c45bbe9a4bd5c2cebdf722b8577753391a7bfc8b8d421640f9d17835b551bbd4dfa2ea207f279cd8ed116762bea777b4ab1b7743036ce409901e9d5b0e27cc62d28c3243f09effa19ba61abc1c32f303a5986327725a8b9cb37bb3f48732f08463fec722a62e15f2c87ef268dc1a0fb3b5b65d987725bf6bdda54db52ee5dbc27c87f7dafbcc35a4ce79a15fdc7bb33963ffa566f95e4dce539bf930c1c1d9e7e6c1ddbe4fe22058915d369cdfc206f9ba994a2e0f80ad6f77b3b517b3c7658b33db2c77ebc33c3f965569e7575349cc599e61d969fcd7b780ac6b74a60fd44feba070f7ee7b839e1b1de6e1c5868e637976812a814ee499e1cb15c542b3a15939b8cbb16784f0e19b919dceba5992e69ee7258971e7459a3fff24d1c8d37699e45a6cebc5756c38b9ae7b4394ce50b5bc056250dcf1c63a7d443b578e39325d75cec9d23)))))
(br 118
(br 59
(pk 7 17 0x1bd0cce2e1b379ad5e218681a455b0e138464bcc82617690cec261835eb8b985ef8ca0517abffc45d76190bbc5a691d84baf21912b364c6f5684a0d3bce9d49679ff0ecf6ef65d3097753ae907c1aff3908db)
(pk 9 24 0x6ae81dafa165df095586d737287f1c54d7817986d15748a62b375c710bc886fd92baf229904486bbef3bc441a4dc627d88abc36a779189ad7d5fc968bdec958c8ecfbb608ad9becb6952b74acd86bf92c4bf2d7784fb453dafeef3594aa34cba0f9022ef5c3abfafa78f750cfb85834df3c71bc1cfb6e4649cd70993eff075110c880e32ff09a890d7d115fca84391d7e921daeaf1d3ff5f0d64b67b2cb3e71e64434ff5796797f512c5147c59d3ea271c9e65e11ffb226909c34a6fb37d2f1bb40db1948cb4eb910bfc559e9deaef409e607bad29af81c46bcea118b356c8c0dcb3c71d87b3914bfab0d02a6f36586de43aef4310e250b12c35bdcac234422078cfe8867b510ae9590c40c75035e0ee7310dd371d1792f3cf9b5f3481d4d2c3da5bf5273ba4bfee4af11348de3bf4bf54c262504f8195e35f33939a46f7840ea623144b0d7e3971e2eb9afa5eff6784cdc8b7cdce9418c57f64d9cd71d17b81bc2ad44915e5cead42d179bfece118a233ae6bf999e3a07099bf860573d2c0eb8e33b9d3a47cc63c747ebc59ff80bc87978562f79b823ea21bcdd50b10c4edf117cee94c4eee4fe2181e11890d17))
(br 120
(pk 9 27 0x54d66b364b1d65038c40571795742d7d53abdde173c9877e8597d4b28c01f3b4be6dabbe2474c48af965f5df23329aba53e397781c4457f1c2193712ca42f1d4e2a4b35abd7d77dbc6578ee92ac36764b359581d9b578de25fe9ee89e67b2245ca34fdd2e9ac084e327e12fddf35b2d2f1eca81f22e92c67dde0725b3b48f9c4384fc29f5d45e206540e58e56ae6353abfa89b94e8741994af9ccf6f083e0b43b0f5e0510d9771cb1633092b667f1dfb9fcafb3751584317311ac2b7790e7714fe3945ad89630235bac309bc3828a903948777cf6a9ebcd61e1874acd62a61654ee765bc3a5fb567ba5022a429f137634e93b71cc2c33becef9cc35111754ad02ba21b9cb1f75c742c45a9ce43ca2466b65a1c3e5886b613c7416779cc1dec7c70b8c70e3182a6f93fb0ee2ff9c84e1c9cd0e8b454e7ff19dc4e78ee48957c826b39d8c57c5502412b9854e0e79b9315208b59cc572bea789f687bb2d5874e94e5bcb56e38358c70f6f69517839a17b5777bf54a64caf9843a2ae727ffd9e9d4397ea5cb2562bf135e9e04a95bec577390c0f7e338e9fb0876b7ecf58dbd7f538399ac6b5ef318e88e49f22ca91b2c9e3573f7db)
(br 117
(br 108
(pk 7 20 0xc620cacd7ad4db2cad2cfd4fdbf5126dd2fd44e4bb6bd7208d6ced0ad4ed6b75515d56a05fecf0e95cba9317407ad7031519fd408de959aa71f77680f7564cba2f3e01e7d4ebaf30e9a946a228c5cbf9c9e79e4be040aad4b2576c5d4f8efb181786aaba8cba5d40c3b1867c9b0af3b268e8ee9f2a65f7840e6aea7604bb6d2fe7)
(pk 9 23 0x1e1656aba9ab7e3afe6fb6615dec7b22430b379bb56cd8c629b0756b319dc553486270af6cd72588cd96f11ba5ad7f785750b518864b34ba457154e89c479cea5ffc32f2d69799efc56b53c3944fe9acb2b4eb66b69b15f2c6378574f374eb3b25a2f1adaeca310edab660e3bad8aea7659cb9e9cac4edafbcd0289185ec5445fb0b10be7518f64e0389caf9a49937c237b3da82772bcb2560f9c9350c0f84e862b362050bc1f435378563bf4cfe7448c851f3b5ba19139a90d3644acc5999c42b85839e1ea79e7845e6695bc0f7485aea1cba4f5e6b8ec9f13df4bfae877ce9714b6bbde15072556b42dddde5518f0c93703257e14f82b5e57d8b3cae2c59f124365e503b35a85720b8d946062a239e7727c14899d21a9d2c8a29fdb127b7c2873264ddb92bcae44a1912f08ae9ff5c2725946fd58e131935ba653c2a3319a8cecb61ad69a1d0acfb5c8ab12cd3f2f77f389f97803c9f9deebad7de65db590ce7ef8117))
(br 113
(pk 9 28 0x13bfbd22e3f7fd2d3609fb382e930eca301deea76a0ba6a122811f4b1917c274ebe4d79bddcf9e7e84d0c08fbc13b78f761f225236bef1c6b5e4305fbc5de18811721bbc3a2a5db8d19fc8ad9e57f99143ef67fb05725bd9d6f8a6a9d74b3daf8d7defc0709bc3d4f3ba1d3ae1d03c262aaf42cffb5a464ebda6c96bf5da27988626d7d8697bfd2b5174bdddf94f74adece8abf07c813189bfdf6cf6529e6c6bde7b380ffd04a132a515f8ec3489dd22affcd2f4f0e70ecd3cca96b55ce7155f83e86ff1ee17ee21c524c9ae3424dfd10e51938be1757b3ae9382eff4bd5e05e2febddb37844b7b09c550b0705d0c43a77784bbfb7937a4affb1e657280ab3915ecef75f9fb73758e5528c55570679b740529538fb3c847bfd03abc4eaaa1d5e5777a9c2b74b381e03d13905bc456d50ed9a46bffb77a6d7f42de62bee1321a8db)
(br 115
(pk 8 29 0x2182bff686690159b928d7f27ff76cc6ed3e85a234492d027d8a3cb44627f4ea6ac43e07208ddabcaf1ae1c25fb37207d0fde74dffdccb08c37712697b3b533dde2607c8691b5f42cb7f7a999cfb4df9877f719dbe1140a231adaf8aea72bfbc85b379b3c0f29e513fbbe886cea295d3295b357a9cfb5bd0b6501ed981c9695f8e8948d0e725fade5ff665333bcd955eb132c761674d7fa7778b555a8940a8dd3bd02fb4f)
(br 96
(pk 7 32 0x9b75c94a12b2a15b66a74fe5b76135ad5a43f7167ddaf309c1bd5ce5fcbc43338860e6b834892bcb196b79a5bf277b3bf5456b09b3dd57f35e7c677852f6a1a656f3776a17b4a6fb39a9c866308cbf21c5e1cdd3fe292dde1728c3b)
(br 93
(pk 4 11 0x1f691afd0613619df467f7840a7b65)
(br 135
(pk 5 21 0xf90876d2805b373a7c45d57e9e6b81e85ad6077e90cf691bc281)
(pk 9 36 0x740f92b272ae33ac703f9ff6f671b9fd6a97bfc72d7c277b3ade03f286f2a518cabf26ef6725cd83994d5be00ffb7b3afc1f351ac5259beef65912fd9635ff4d5c7417076a65f8e02b05ec76cc1d2aff658e671c8d76a1f37c57ca52a4de50ec2ae1da740798c6b638afb97f156cd9794cbfd450a81ce5fe4e58eb7f78d7f71f64e0fd8e6fbd9cd401e251d4d06ab496453ccf1bcd79f0ebfc4ec42a34bcfd2a0f8881d17a936f7069364f75659119d6f07c4b7b778ffd7ca13a6dbfe67d9ed5e054dbfc728af33507c58eff6bc4dfb2dece4ead4bd341a4b75c8b489f6f1fc2339ef94276f9372b778394f19dfe52a7562d74bd86f0bbcf7fa174fc2c7ff3a69abf5862d3dd0a7d9e1db59eef3085dc022d4ad6398fdc3a03d6b4e8146773a5e2764e7396f0ea6da543fb85e6b3dece03b11fbb9c1d1737fd9463efddd2ad5ac96f677994ad9b0d2f7f8387645fd65229103beeaf7fade8a1dbf48fad603f2c77391eeb3f50753f81fef433ec65a18c57f0b94abeb5f04e64fe519be07268431159dffb0e80f28de17730337d9455fe52afabf817dd0b2724dfaef4fc09e38cbce222a6f873e69eea77219add))))))))))
(br 172
(pk 8 22 0x528b1e35b5d2ddbfc7209404afb58df3e5b8b004572ddc3d061f6bb8b0ec0d80b1803efa1c4bf2552189cb2b596bfd269d2c9c259c72276553abd06f7c1a2b9545ac7c5d834263f138de874e96ecb2f098fb8ddc09c3a74233e49bec0255107ca2c4e37ae834720a4fbff0c6316ec73dcd8bdf43c4eb5a0c1a01035dd945bee2ae8b25926119f28f90ab8af167e1371883fe63588ab926fbcaaf12e9efbb645ad965ef876b14e984c6e3830fc6f430ef1e4e7df841a0fd3dd7227cf8253daa89bc387f944dddc4f4b86d6e439ae62c20f4a8f189359022bb128ab16772b93af7d0e57c87a775e3bf84f33ca5d6f5eca5293a57257167b869ddc7067b5ee270da5c3b4fd89c95)
(br 192
(br 108
(pk 8 23 0x4f3fee8b5c535c2b62a0731a1797f18e9ca72d4eb489f632cd868b3f035dc3480ae9c74e95d5bdf76385b903984c685f0f0eec15faf3715c3a3f073fe598d6c370f4eba7bc070940a8586e6dbb110ff2d953a633ddaa567bbfb21e708d34f6ed7204f7755d51458b5021a2724cefafe7e9dc3a72f25c4e13f16745a889de58dae3de1ebf8b47259c0eff3bb0d16573bedecc5bdde7753bbb28dae11e9348752cf2f13673455956cd7573f5e24ff50b90fff1516656f370ec0afb35ad)
(pk 9 34 0x19c6f7f9b3a0c26fd6cd44fbb716e0a44d990bedc26caa22af774bf6cdc7b59bb33f96f2b3c73f0779bf71e1bdfeba4ffb888fc7b815ed3e1beeb2db9b3bf4f719d95fe9f15fc2f37047def2195edeefb42dd3def1046f0cd8f6d451110da9de38f60aeacaf1b79cdc43c61c158db288fd87bef65169b94e6efd78f6e6ce830472735684782dba59de2d65b829361bfbef3dd9ababd9e3b671f6eeecdc776b36556ce8778dbdbc4f7f08236aef1cd19b928d747e3789dd5faf24b5bd76837d783ecac32ce1d5ad3aad1fa0d16228f3bdab1823df0ad7f6b807fdc55342570345b5c81b5706a4e6a23f11653dadfecd9cd55af2b372ed4dd88364b6923df637b660de5bbc4e0597bb33f91bc77636ef06fecf3966b938af49e5a88be0bc7e40d10dd96ba270db493aad6bb0cd40e132b4892e6c6957a1ebaef3513b66119e5f6111bdf6a27ead13e5170ea3b6e3b3dd023f4db28751613794acd5743b5134db))
(br 212
(br 52
(pk 8 22 0x5bf5017ec5a6340bc26a319de991e26ff0ac59f64ecaafb8a2dfe9f20b8c9657b1a17996982ea305da81d23f2537948c7e27077a8ec02dbb0de130b8c0e8b318b53eca179716b13b1b8d869d784eefff726a9ade3b5ab8ceca919852ef72bc9c27d2a2dff0f3c9a6fe0c7e67d0f32c742ecaa2bafb07f1b8c98e94a2d7ba1ef24e43e04bfffb0c638b3fc72ee34b29e73ef2fd26c59fa44a76f09c3bb36189a3a658b7718c76ff3f276dc0d036dc4e2a3489c1f35750ba5e9cb285825a2f2d9a24153c22a26921a5d74d4964bdbbfd1ef0db)
(pk 8 27 0x659fc3c5dd57472279b3bcdd0befef7d16e11a7c283150159df1abbdf2cf70542f6541fdad96fb747a4e65da74bcd167bdb29bee6c9606f50b9eef7653f373c394d57f1dda7e9474cd2ddfef75b00a7d04d277cd1d789e04dddd947960a1d5c4afbfdc202b3be93994a5c576ab6741f8b8e14f2ed694efa56f75b35785f7449d1d89e9a3b90c0e0fa6dfa6aaf5bc97e462394e96451113f1c8b5e103aeac74acd5fa3ad5ce9b65d273ca8828ba4eb62d1d95f232de390ddfa6a077843b4fb2fdcf31f120d2d45d5e79052262c3b13f4a9f42f757d9b3f73eedeb6a68f61b1944a203c8fdc9ebfae90c4f4b533676e1797))
(br 222
(br 52
(pk 8 25 0x359a0d2a81deed2b28574f3080a5af0a2caf83b4e2de2ec42d15c049a9d02c09451600b5b6539573be57caa3f5d12e6dfc2cc0bb80ef5cb18760142555d3c12a6ce9353b9320c4f1d3f12cbb130e6fe31a778c53cd774080a778b3ce525c3677755d008744eeb94d64ec4773b957c1ce5f0ad951e67517ae7d98d62fd3be1d168fde109e18fda285bab8c4e396cc7e69695e596b6bf92c56b48b93d5ffe64ccbbf83e4d0d355c4449ec973a1b9af1b0c5bf99b9d75b17f1bd28b5e11762b8356b1cd883a395ac020bceb5d3735c82208a828b6bcd993758b0962b64f1cabce1168044f5782b663b2d93c26f235229195b4cb78634d7b183b1bdc607ff9f)
(pk 8 32 0xa6176eccf7f6111765351eff64e3babc82bfa9cc2ff6ba2d2732ed58f90d72e898cea7b7db29aa9cc6362bf2c36636ba9d94d470d308c45e5b66b7b620bd974dae273dd8235b9aadb4a3b34afb534eabcf6178f187ee58db3db28d9d2c1b2e5fc2babe9d7d9dd3de728db2cc64739d7f8ce4df1ad608ccb8106d0c6f35c9c375d1706fecfb85e8f3cb57e9e689f723164f317d281b517f8b839a53d86e697965fb9e4d29b856b628c446b6ba8ad92d236ae85e5daf79725c9722431d8bb967183adbc9fb449d519444c22d4a25aff3ef5c2aee51c326e54f89))
(br 232
(pk 9 26 0x2cd786fd753308478da509a8a0c9f8118fdf074e49a5a13a36f35e0a068735eeaa2f0fb94d2e3b25edb281a5db6134d258162dfe5318fed0687e1944860d3492cf68f5d111ca2d3a050ebb90f3ec152e694de49a8ba95ec68b7fad80a3b1a72950561e410d92c0dd78360a25a7ce96e3b784c2009378cb2f0ab545a8f7c7456d8b582a944d2ba50a968b670816760c050685b07162d8347402f7cb3ad6378b435c5904b2f72b883fe578ae4d050ac59aa75df2c0de4fa95b94e95f51531cfed9a7882e13dad9abc28fbf82ac6394d0dc975b226e72a69efb3fb8dfe4dc671bc811d3725bb7fd85ab7e947bf3433fbb50f7f73e11d98369777dd1f8f7fb2727c0aff65459dc3abf86e5da8566e523114db49f6239657a584c22039fa445a691b38e1eb1c07518ce25f9946561fe504d46d8b7df2e5d9b12c9c22d4cbee51c34f1453fc8fb1b4fbc208c96137ebc9a46f0ded43b8f89)
(pk 8 27 0x2dc777d28929b1e940d6ce65b7947665bc2b349132e31bdfef2dd2e3a41adc148b3dfef4fbd99476075fff61319ebcd2a58973dcfbcb292dfea21da2f5c8790fe063fb115dd49e8f208b4233e4fcd3ee62c34fb2789d6e133c23a8b770342bdbae21313bc86d16f7f5f14434728bf33819f7363ee28c59dd3e6913bc86c2ba787c1745a8c09a79a5b1611ef02f213514593ed9f6fb95b47b51842e960a93c5b34026abf86f771c54487c5b8c14074abdfe3385354565284ce3779d06dc0c822bae35e4e8553c7e4e95cb5ca0c7607cb1e063babd3eb59270fffcb07d8dadec5ef93d712c94b96012b4143b16a0d4595ae63c3)))))))))))))),
(br 140
(br 118
(br 102
(pk 8 24 0xea9a8cce1153b90e9aa1fe4afea8c375f1ba95e933095e54442a6f5ec19d557a2c7038387ba57a6aeaffa712b073522c0ac2e967bc554f2cf0770cd23795e5466eae31d6e715f6c2f0b540e90b0e0c66eb1cfebd27d5e0b5c726e7ac982eed6f26cd7bac7a0501685236308619959b3b4a79c3146d474959d6aa054582b82f2f6b528b7f81475e7d7e7601e462d561c38514295babda5dbcc1988220a3ac1630957fd3ee7153fd08d2c3e8ada9676c9a1c62a7f08f306311eb9d0e9f45814c26b)
(pk 8 28 0x3107cd93d10ca8f6bb7eb575131844aef7d3e599e3d781611cb183ae0ed78a337a1ed9469b2b331a7c0b9d01cce6b92337a493aafff35d0844431175b574d26ea74f9769b908b48f6697bb695de4d8732ff4cb4929fcdc0750d96920b06f497995b50d486d9a71c6a8f72337c0f449c722119a2a113d7fb9faa73808afaceaf4863b6bfcbaacf4d3499647c41bd3be48476a886be55e0fa8bdbaa7e99c78fd74a1bd259e75a69a6e81d6a8343d1a42d731abc87ff97a540e873cdcbdcbef3ffaab1ce995b4af332e46bb6c1edd539dd8399b3ba56d86692db54d7fbbc6a92ea991d3e55eb9a6b9d3e2a0545bcdb31eb2c24baa6fea91adbfcd28708c0750dfef08ed16a7c5f58eea9189))
(br 108
(pk 9 38 0x35a2c7aa51892d0ad96b8161d2be2275c740e9a7af7c541dceda518b266bc2a3582e73bb7f94a87d388502c3af159dcd3b8195f43ebc8ad9db3063175716f3342cf8673b7b3b53816b3744c51fca70e66bf4a5c42f8a44eba4a9915b3295137e41089af4595e875c6cc875efdb26bf39741469625247b8299a980bff4fada2f546127e2875b2c9afda4d9795aca73385ed6d561839afa3f2be3d172a2b45364164164c3abf44a9d66453c8449c7eb63312bf78eeae314efdf2c121473513c47eb79e27249a4f225114d2edac5fecdae2d15515d03b047e4902d4fd479fd8a3a01d3f124971baafd16f4855296b2fd13ae44d787414336ae69456aa6c664f2c336ae199264b42dbc1cdd242c37fb2d15b5442eed34333f04b71f0e9243f816af34866611f9a325b2db35facddfef1c77e1e497b76f6a94cf57c87d3a7e1c78e495f5b540e05c494abf750af5d31fb45779892940b1fcafa98232161cf1f2c59b0a9c6b9d)
(br 106
(pk 8 47 0x42eb1552bfd4516050eb9db2879dd8b96734178c593589ee28ccaf892be41b0913ed096438ad41b20e843a3302b3c67518b865d552088674436cdc89d335794af37be8eb0cc4eb8ebcec20ebe29b90596cb7128f88919e2df88a65069d6b93fb573d91f5b9b19ef30515c55ae5134b5c756c3336ca2f947648f9ed064bf09aeea9a42bd791008c176c5f5ff783f835a962a49d534939126f1af7e61c5a645351bde19f)
(br 102
(pk 9 29 0x32a9bcc66ba60c3d9e111d20d4407ff46baebd0e1f66cff0f9869279e790f85a24af618eae8cc33b0577aa678a908c7c219b5739826a73ff8286243d0b090f02cd4878e8c55ea7e932192c54ab5c58867c0d51d65323788bcd4db2b5bc7632bd1a0573bcd163f22c7447a91a609f92c6f2be04541aa0bba3addf532bf3c61e7029863133102a56cc580ebad402cb183d973a0bded53538ab1808d5e57dd5898e0d0e1f9ac57d3dd9cdda8e643fb433e19773c75d3748c695b51d004ffc324d75edda8ac6289438d6cf150eabe7c5ce1e355d2e72954eb37318ae3325a1c6222358af87c86305a9c0a2e5a964cc2318aa0b2480b67924c2220545a9475d3994b9b1417bc20fb8612a16fd5d156530d5f6b2bf6452c093ed90f84534ae058797ad460ff9aa9c2b5f9d85bcfdd51ac119c5742e907c0ac9bc202eca7cc4ff15cb20531a698fa9caa2a8b29ebdd231856016c6c9bc7676a72ac48420b4b15e62b3741792e1c1e3c3cd5835e590c50bc249528f54d3e0564d0e61359b25d6182908169f784c666408c66a90bcd349326917b4c2c119b8d4d9f065f)
(pk 9 39 0x1060d9f2c86d7aa5bf0bfc0a8b4f8074cd1f0819f560fdc83227fec906af9d5a720c1182c830e63dceba66cc345a9cfc01dabda4e602b77ad8fce16cdd240c454fe4076dd35ad160579ba08c1c48d5e6ede3dfc71579ba40b046a7d515d82f19b1d5f76a87b66b7b0c05d7b2889e6a76de6e9194ee8f7eabac231275765163f79d704307ee0579193abae73cea2c7e3ddd44df86bfbabd0f014448237a1e548523531fcdaeb0dced96546a2ceb796cd3a893493916a52d81595b35d0eff0aecda7c576cc44f2f669a602a89942b73a9c9624e2cb64b7394a8b796b9f83fa64e3dfaa8b5b331c28b53295b31f89de4f6ff7597f3a836128bdd7eb59a41192b116a348b7231777e3a05756983a35f374b67e08a9f55741f3ac9d94b75e517399007a7219b0594de39d5a2bf3aa44a5793d6cc3312c66b9a92db334adbfc91e18cd06225f04bf0bcdce12950f30a9d16d7f26bc8d7594cac6eaafcef83ad73f3669b78e6b4484eb0ccbe757fc9d9f02d5e2bd8d3e4df87dcf78719ea193549)))))
(br 119
(br 102
(br 178
(br 159
(pk 7 21 0x10abd0f4d1c5828d2be611512e9c059352c1c2a9c71c729c42a54dc159b1626d3c48a53cdebd6487ec91233e13cd6b3293885e7d544cf2226f82097649a388389638f186a87cd93ad82b26553a6b3d868b2caad267e44852a4ae65da9d1aaf45a6c62e16c985341444995e87b2b03b64af4dc1f7181474debf669258226f0e3f118f)
(br 165
(pk 8 22 0xa72a15a2776329465f47f41950466640a4c01d2cae8757c3fa25e3a3c9c61e916bfd9c726d263bbaf3519a1e05539a26eb38d7c440e331fcef926a6cfb889b071373beb8ee36768715d1254d4670e3e59d444d2bb659fafa3cdd89207054570779a1e9b359b2b04534ae4dcf3f558325455c3382dd32d14d971b1c5dd2bbe678959999dd209cfa9459e67f53f2e9560b1228c3b54d2c7a32bf5f5d2d7de675a6fc8663cd5)
(pk 9 29 0x5df261478b48dbd5398d862a5ccc432b107de4c6b5a989fcc2b360a4261f180f5c582ca2c95dfa0fc3f2765c44af2d5d365a33825daa67b031091f86876d519da95d4dc679684aaa329452f05732b83f0ad395f19b9460c0b43a23cf29c3e4dcaa8f309aa46b3c1465c127ab3040a61c68fc7119c3c028b49da39b8f433f3701eca448d31f1aaca222ab8b07642ce1aa65e68f0d5b5884e2d98d0e2d92b82bddc13cb06398145951c31823fca4e60910d5f6974ba6a90976233f4cdd5e602b415b64a31e20accd4e36ec62b115caa670abdac62b1753f164885433d92a8b45728895123f2cf7323f04b982e7d78bd5d53ed5473cf798fa389762d58a3db21d79574456272ec1f16bc5b27e3334ab595c0e7eaec8cb5909143c2bad69b859fd2d6bd26ef3ca2aace8583e6ad98d0adcc0b5e82f43a9cd)))
(br 146
(pk 6 16 0xc662a6552135538d51102d2b258a87d32c38cf2a2d60d394e1f3070c2ac161d8a3c2a3558cd487d9ab4d17b862a95b3d4ec12cbf497fe33)
(br 174
(pk 7 18 0x182d9172cec311c82c79afb583ee364cc2833f4f3b2bb33ccd4c6119883cf4735ac4e422ce5c12f58f8f6f907c3305b215891ab561f994d464c7d836b4adb2f307d066119976a7343f9f3b6ec2d366d75e6cc19e3b3d096b8f32e19b3d5e4cb4d3e57)
(br 190
(pk 8 24 0x78f5e3370e38d51116bc9df0b48d2ef64fcf1d26e33063cd9390cdcaa6b16168abb22a8f2135a632c59644459873095ed54c6a8e459c179a160fcd64c1d7b2a775e426660d391702011d7ae66bb25951408d6e31691a8472ced867125d1655b6463b54662ac090b0f3c6cb3c54a57031d69ad95f846388b425468aebb0fe22a23321879162c952949b42ea22f26ce0a992bcf539edc33d)
(pk 9 27 0xb584a8d7f93742a62ba9c720521c3ddaaf9e2758a3422bdab5630dc3821ab16679b56ac8457609500baf10989c302559b55027e229a559518386ab05857420d82c3c43f28bd3f2aa89645a8d294870d354e05458a92c15dc225d384a3f16a8a9b3a4653e94532584691e734b1f5feb5ba983751abd534b8a80bd8643f1dbc6ceb782c2af756015a6ec228e1c7b8e5f3eac1f3ad9d8c4bb61814b5ca68ae10e7d78e1f15b399df2c6051e6a4c2128c5620547952c62fda2c688fcb781d2d16354453456158a54fabd7a47cd6a2c416af08b3c7205422ae7353a6b659516212a7b0fa9a621f4cf59c33315ec3b12a8daaa6388b51aa5879627a55b0314b826a55a6e85661a6a2ccc3d35d953abe1abda049b954af8c3cf608e4c249468140561909879ec1332e69f02c39869b85721ff016af02a1e1ea507542b24ddb551aa64952857878b28d4dca6ad4b2643e1c0a8566b186c26064dcd4aa2d2ed0205b58af1261f869a3919d3b3b15e850ad82ff15d4e813126c59459e8121ffe12a2c0ae958a3ca8f6c31cfebe90f66eb79b3954afb3b18ec8fe89)))))
(br 118
(pk 7 25 0x12451e062b8fcc6cec66f683e07ead0eafd70b41f3c7054fe7b04b35ebfde6a2220702823af2bda422f3755ce847c57d77a9847a6dc39b629915b29aae15b504ddadada555a7de6ff02d6dabbc291b67126cc6903bfc880f146f6815ac6fc2b4ada55378823449e88beaff7ebd9cd291bbdd2b63d3532c3)
(br 120
(pk 7 26 0x256af55bc5facaf0ba4c25bd6e96225ad8d576b2143ce15887f7b40a40cf760f94af3719afab7ba4eb78afdec896a1d67b22f11aa85aad737981c5575d2b7f914e7034b7b7fb5779ba4c6eab66b360b5abc56f0c15ed62a9d4083e42637512c1441dac22c6589c82323410ae9b8c73ab793af633af33cb5cd71984728160b660b1d52eadfec35b97)
(br 109
(pk 7 21 0x3cb2b06e8fc4e5fa5ebbbde14f908c78645b533ccfd7b679863cfc315e307f17fa6c9c86a81cdec354734e15f34e8119efc22ccdf1cb1887eec184d502b05fe87eb9c3aba5c39785a4cf5392b8b7f8b6d8ffb7c66ce19864e6b563cf3d118a53913b8d822ada5e11395354d2183a607)
(br 198
(pk 6 23 0x1ccbbc36f29bdb2a9d547ae97f98ceb0865cc6a77847fae796a0f756f22d43de39aeba9c883e32cbe18728b2ecc6b17f8aee907cd595a4394bba6d97688168719)
(br 174
(pk 6 26 0xa72e423353d35adef8b5825d80f7e90f56531f6cad9d4fc339f07ccb86059865735e2419dadd6bc1fdb395119)
(br 114
(pk 9 30 0x2ad956d835633110fc6675a275c7b75dc225c0b265acd2389651a759c2f111a707e0c89af26a1046af64f1fa9af0f2affc0a9f0afa9d9e2a77c934d2bc8893ab834f8cdd30e6553ada0d9da1ed775531fc0cf5e2db550f7fa7c0af1532949ba1efc490fe98ae87bfd3e0574abd7e819fa977761b352b4b75ed74abc96709dd9b39eede6e894bdbc4d77a1ed9679955e85f1247d3b74252acabca927764487dd255a5994e4cad743ce10fec9ba508973e57aafcddc0c4d837b5d2320f81d74efb5d3f0e2108a246743ebb053a313c7bea1e9f6c9e3a3eef79bb81998395f52cf769a77c66ef79b9aebb4ab9f3843f8729a77c84d7337f8867fc7075dd5bd2eeff1ebcba834ba7e054a13f86e21abd774bc54dfe528a3874fdf8ca53ddab7188babd74d4090957fe22eefb4ab2591fa6bf2f7a53e0fbc4fdecfd2d8ebbb062f60c0aeaafa72570234f8976fc199a7f5765ca77765b40dd255d32aedeb31a433e265d8285e2af3061fc859f08df41ffc5a5756ba1e34bac4940d7e0b1ed7f99c3)
(pk 8 36 0x12e20de6aceb3be3321ea1fc0aff4fb0dd2bf14cfd451633d7210281d3e53ff539e7eedc603dfa9d23e419e8f0d3ceceb3f524a6d5d24aeffab0dec61c1bfddee96907c01c72ab60966992d86bf1fc190bfd454e69caaf12eab5381c562c72f37fb2db43816890d277825919a80eeb79c4ae7f3dbfe0f9dd8823347d4dd32e34ce395e35a6e41a061a44eebfb482e97fcba58f4d7491fa9cba33ea53b6bf439119))))))))
(br 175
(br 77
(br 134
(pk 8 21 0xea0b1e9f4d886269a11354d09db619e4fde679ca0081e27ff8d5085d89dd00ed7c960e3f5537e5639648ff35d1f9a534923a309d5f31626c7346ae84a2a5931f24ac4450eea90a3d4ed06724d8029ea62799de67f910050846689f1aba02a7da521b2c448562724ee561a0d176e4d8156222b6eac3357fcb83e338e5d247da97892c86bd65f28d55ae9252e632ac0ad586ff27)
(br 174
(pk 7 21 0x55877cc46eaea4e3aa66060ef0301cae79ab65510e635341b1ddf537aec890ae3ac7c3946bcd3426f2ca228629d9e49c5a756db2a346f18aed2e9ab5b841d115ad6cfc4f448890d34264490cde10d768bcb24f38562314ad36a32e26e01b66ce3c273f19d793e270e477c25b38184a2b8df5e75925b31fa3ce119afd4de1d709c268fc3)
(br 198
(pk 8 26 0x834ac97e59405ffa2c264f93e98f5e6131d4d61a2cf6ca667fa10bb6bf4d2b393ab2bfe5c259cb48e18563cfca194e886fba27fc81d2b6a0cfaa444dea944d486eed7aff21156eec1f9703804afaedb28f84bf7532c9b777d555a7481ba57506d5cb6d24326d5f1aa6bd867b36186f1c92d1633973cba8d57995c9a44ea81419ce3ecc07ab2142b25aea78d819f662ce6a78f4f62778506219b61af5afad9d6227e0de3aab1ee563f459d52af106af5ba9a393aa2651430d95f146094ded9c758722b6c38f)
(br 190
(pk 8 23 0xab158f65787aa685b2e57cea9c8570f9d457550afe442447e754ccf36cb6ab4d21cacd833f29ad40eb5b58c459a68d6d96ca8671e63e91b3b55888e45db031fa1e2c311535d726e1a3dd482b221dbb818aef101d8f8d5153ce6a4635ca2c4ded209bcdb0eaf796d0db8de442a43757b3aa37939d53dcd9e4f41189108ae364996c2348c378952b4da2c4e4b19cb9457a08c4eea9b3faf)
(pk 9 30 0x8b25e741d22ed76e21ff5329a58e4a68619912dee912baf62569f13ceaef5274960709aecd8d486ffb62b8f763ddb8d5d55990e823df9b8eac3afa7b77b84875bbac275c3d51113e0ac7ecb1a4b361bbcd9edc5721d05a5f1c44f552470cb97404d374bc4a68c67571caf93e495c77b6a47e59abd93cec43f56de2ce984f0543c667b1b394d3bea76429f00a156c1bdfef7da91cce894c0cff3f58b26878cc575bd8641578178ba977b1cfe43351393c338dad84c921cfed24dc2b1ecfd864b0e7f598eaa6e2ccfc96d9c3fb7df93e4bdb26decd9c57751fadf2316b2252326ecb2ca17aaff9d43b0c89af77a2f2be0b1fc1aa4ef3561983b6d75362b89c7ea7c0cf27933d9837cb8ccf60515dd47ea61bf0879de9bde4eb90cef513aeb886be544571d07303af6ab133cf895659d3054de1321877c2015acd00a66ab15c0ff0fae3f22077c84c541deaf08c416354ade6bd785ae491ea36d9e67537ad8fc5709cfb0c3daf1c8663f8b8f)))))
(br 63
(br 114
(pk 9 29 0x39039253fe5569f4d6783e41f98e4afca4dee909d483af4d20d2cde1d61ab44c568e642691bc1f3f115570641a6bfcb3af61c78958fcc563b392c5504f36c41581483af65bd90ad911ec0f92c8a290adb281f5f20c2ddfcadd5457f84a62b751048b5f0fe4b05914230657dd023cb755f4834b756f455c193ea7320ba92c0b5a0c0cc4bb2c8d52bed6ea53b335cc4aebca8735643e4c84f36cf387061fdfe05f7c8a055f86f83e72b4ad8aeaa7c57f5c0b3623c164ad5ec98ac54d83a0eea05214f8e557d20cebceb43862b0edaf4735cc82bd5f4848976fc223f9755b56c33ccda7dfe05ef113ae9e4565b819aeaf90483c37f9977ead27a7e98f6f1d9d8877bcb3bb02cb30bb2af5624d9ce13c7ea5fd303f914b1c336438e1eab49d7292bb62bf561114e775d54eb4d5cff075365a883ff556b4f32685e411cb5c6259839d)
(br 108
(pk 8 21 0xbfcf6313aebbca7307324904b787f560c6e876fcb7ebb2c37b31b3ce83df3120824e661d07c958db3d66eb612f54eaa6d402ccda41feccd471e70d9daa262974d4c230b4abe09dfeef532af66c269228fe308957e2fccc7eab630d24e02d8674f219ebae981816421b0943bd5b58e165ad92575e3904e73ab2b1fc48d26aaf8afc38c7ae776ea43c07ab6becc9acb1757066214cc0b02f77b264d70b5d3ac2894b3bdd4388749269657988a2d36ea6c070edb6794cab3f4bad)
(br 109
(pk 7 20 0x4f0eef6bb0d355eba0720d86360e41dfed7c96129467e0388a9b506a674c447a12822d47556ff56abedd18b1b56867e484c6a63112f0c259c894d5d44bf095b56ff00ed9ebcef516bae8377e0a1ccf8274b028cdaeaf5f9a9101c3687d5)
(br 115
(pk 6 21 0x2b7cd8a1ee70dd89474269a8d14ec62c8b73988718758ed477c5952fee642bd558828331d795ffe3f)
(br 125
(pk 6 24 0x1af1f2b8a3d11689da519ff5e3ac1c85638af6cd9647c97e53ea37a9d256bd4934a6916ebbc4e3784e25eb911e3c3af6fc355af4c0f965ce229d1bec4b5af48627651b5f214dc365)
(br 134
(pk 7 26 0xa1d157480e7698666076a498e445b345f553e41eae61b19049667aa9af89d7a63ea39dd6bd046bad2b66d4aad962a918f63fc83a8fa691ffe23d17c89c0e4361f99a41d155bdd57486539a46fb91abaf033d80f96416cd7e4b11a653ca49)
(pk 9 33 0x25867e7532be896ab9a7c54ef2767552b355e60ead7abc0ceb18dcf1257ce9d9b2c6c05a4c1df088685340e871c93258c738a1c1c7b5aad3e0e393aa89ba1a86d731aa2af3f2a2cf6590d4cea8748c0e8921dd55926394d784852b7b0bef540b02a7dd57ed46a9e86735bd1958d24d201c367072bf4cbd29abe73f92b7764ae243392d9ef60eecccce31d36a318779c3da19c2b5b3c6b744ba6ab24ceedd57dd4f93cff9a59535e18a277aa4ec1ae86f63175efa8e4369a495334912241b11ea8bb5d61bdf02a3556f345b28abfe2908e535e11e50d34b20701fdf6308eccd24927146560168607c2d503f96cfe49a6b9e5629d128f547abedac75a115686b7a99763b546e9461abd628ea893891f79a5607ee924d9c931c90546f49cddd5d242ea9110fea9bdde20c63ce8b67b2687a7d4ccfab199d5cb5f55ef7fed744bbd961b1e9254d0a834ea6bcd82e924cc6c987431f9af5d1bc724522d79103562a6bcd0e56551478641459395e579998d3e4eb528de7074de43c583a18f3b1f39eace7113db5d162506773a9f924b3ca3959e6f455bdf51176b9ad459bf54b7924f7ae21d7947b38f)))))))
(br 56
(br 146
(pk 7 31 0x5b3946b050e33bbc62caea04f0f9bff4faac8a6f01c4c0a75b66229518982d5e1e055f5179df26ecf738ae318a6b9980b7482834eaad0dde6bf89a4d77b2a83911ead33cf0cffb6757671e22cd8d9d549)
(br 174
(pk 7 25 0x9e279a49cc7d156275871d143f8f7c73857aef415a46fbb09ddebd1c702d56ca03b2a78b39d2bc75af7083abb739c7c82b7668796ce4e0586e6c7092b4f3f22d684adc2414e8cdcebd4f3bb4521a6cd55a91d30ccd4eb02d3e2b9e79c3f9a653e87436f332cd84d63861abad5691bbd0a6e4f3b356c78274fd7)
(br 190
(pk 8 21 0x25709043f8e4796cc4e3a9b259c212c393439236cb101e1e4de76a1a8eadd954c2aab60c7f516cfcefa6a3d6e4cfe42bdc89d543542b66552beb35b117794e6665b857795d8cd96d63101d62221fbcf3a6bbc46c398aaca658b5b63c99a5818ac1d7677263ead258b4ac596c4cfecb5ad5a8bce155f54ee45d99805f6257cce70e31058a7321f0e228edad6c2515d7176b75ac6259a6f0c0947ecbe493376b66692177a688a183f78a9d611798f0afd5694eaf50dfe2756f48f1f8de49894d2c52d6ea976e0df0e42f647938d9cf627799b181b50ae489668b099abab6c6cd6657cf6b102c6c37862bb0da14ddac14d33af)
(br 186
(pk 8 25 0x2dffe445d5f2cf2dfc73502d82ff21098e4afc395b34b7ca78fae3c915bb2bfed8d7227e114932d6caa3d099ab2b48f7656f8e08d233aa4bf25bb48398f4d59427363ad974c01fa623d516b850e02f346daa82b0b415d40b1f926acad166d43522f20a05bad7a9f48c547a42f5871de45245c71d4d46b05756b550bb9fcf1aaed58e5e6112ce983a434d3481c9207566e7a62ab71cdb2d9540a87ff8b27554faa56e7130743fbc71518a9afbaf1e449121fc6f598d8f1051663a415f8ea6ab4f)
(pk 9 37 0x619c286e715c9b8cc0abebc52b0e7f758f481afae9708d5b3ae3e79bece3c96081c7c3bd8d9c2317d8ff1c8b6f02302f08f05a680bca7331028ab6ab2b664b249ee24274fd70e1d77f8166c8f6cfcbbcbb5612bad7fabc164bb6016f1de27b57c5919172cd219b5cb77bb11e6fae876ae919ed6c622adaab7bcbc757a6d126965ac5570aa61b13de4224e6a0f4864f6548d6dc29b5beb9aeb74b23fc470bbea6756becc33cb3df541984a5399249b9ec3baef28bd4d237fbc716e0b48c9b8b6c53e050666219d8815737f9a49282b4f93757c38ebcb077bd0a3f88a38e8f5b97221cf6b6f13548d871ef1d7d58a259619cf8e1af0da9bbd5682438c18f5d13a6c9e0bb5d70f5aef3ffdf5ac165f6c4d7412d6d5e20fe0a7b530ce6f15d1982e3c82b64f5357d2307ff1cd9d5c3cb3)))))
(br 70
(br 146
(pk 8 36 0x14a26a0710faaf4aa3503bc7878aef20b6643bdc79a40f9ea6bc46b2ebf3aa5baad74bc3cb22bb043a5565a1c828519bbc966ba1c37d5b35ebc4d23d039a938a30dcd8c2d706daa1ec43347e790e7243d9d8a9d6853d81d9ebd6ba1c87cde521f3e28e18c53e758ab5d8c071ec6d246b82a1e9f24d743a5534a6ac57e6a6324b2baa971300fc3cb2c9955de6924a567b24d9ffe4b1eafc07ca8519b66bd20ae98cfc358f6bd31ad584dc3ffdce337891ac6394f862b6b8163a756e8c2631b3ac1551634925eb47e55b547db)
(br 174
(pk 8 22 0x17a972d6b13bcd7cb5ceb8931a3e47a697559454a29e73ddb601783e378f2b6d53e378aa4636eecb1ab78854eff3b317637b5fa89e7e58cd9e4b79e6ed4734d84c92694d751f90d6275d68c3f26a976ba2adaae99b317665b65a6cf0d36309994d09378265751bceb3f26d4c8714c3d730e6a5dc22253582a64af661b01e5f0d62ad4d8a8e4a7d46f2703633b58abc4eed62ead98febc8aad8f)
(br 178
(pk 8 32 0x4a0b618b534823326e26f9db293d9e4bb8fbc56d36ea973bb38ac188fe2d53bb36773f555ea64915cbf57b3b02f0868f899181d6cc16c2797556ef60c584b71fd161c308179b3879eceadfa98be9df18aea1d853c91ed557a2dc73aa9a4f57a2815fe7b48c3660b48ca73af00baf8f5d0166643829dd912f6615fa2cc4355732bbc709d757a437f8fc8fa69fe3f4f029248aeb753bb25ed976dcbea29b3c78668f7b82f00f148675adc9205755e39238fd5ccec33bfa6e1)
(pk 9 33 0x13443de40bdb39c56a60ee5ddd3217fa5c0b4d70814361e2b1fdd6589e0b21b08b39704fab779d61b156100bf3b7723875721e3f8725f0f6603e0b1f938937fc3d0e63e315a7c251c9640ae13769661b2e487bfedc386dd234db8f9ff1201605e8a759a90c5df5095df02306c1b058d98ea7b0d6b14e60ab6c2a6495ba6998c29b8c202ad8a93724d5a1c368ba905ae102d6c4f331c49ba251534c48703a0b331fc5981602cd19ed505cb08b302db3a1d6e9ab8fb486ce078aef65ada99dd92512b78f14cef92c93384ead58e47fe5860cdac78f52e558d8c49bbd86629ecc05e6cd6b1bd7a9a057396602f094553c337b0fe3849e279b26e18672e43c87bd8d99d9c2d48787f8f0e6d96cc49bb0a2504772ff0073b4f89f87df4612e46163e2ec151e8a0299dff8a9dca095402e770ef6ef26199fef25db9c3921db256661fe19e5a89c0a1b1976796756461982c599e9d65b19816d98c5ff2e658acd014e14dc59873d8d63d84058feb744b270a06cd5ecb307179ad429d62761aac360b534517362af))))
(br 84
(pk 9 27 0x1157e0e2a9e75757274197fa565846c4fbbbd08829ec3f430992b21d32484fe213dd04ec6cb895118da9d65104a6beaf8398ab818d5940e4bd5cee5d561b5e996205eff248c29f6c57de12993cfc0a75f51fe9f5a78e890153e338d56d56780ae165138de8b7ff549d57d5e3875cf1dd60cad2782c35feecf1d0f068b389852b3c73dffa7c33058a754cf13f571bfc76563194fbb076a219391f7f8af8a6f4afdf1c275ad31b29152b6a3866c446cf6cad3557c6ab73a45d72283ef74fc9d40aff1129fe52365a1c27b1d689e457a48f5de13da0ceb24eccea3ea1cde222d8a8b3dbc751a69263880b75afa4d1d15c5443cfd70de0fdd1e57b12227baf01f959ee892b5ebcc0f8657b0fc402d0e2be6201796abc7d72ab2659b2d5bd20c75e74271151384622e3c8deceb44f55de456bd310d5ebd21b6638f)
(pk 9 29 0x7910cc7ae8a895f7c83bc5decaa29a4b3cbaad44d4f8501c071c7b1cff154dad09f13745b76d26bab69896921862f27bfd064934a6abe4544839bbc72bad28d579872d9de24b75a5c351c90c71d7e038e7c8d5d6ca354912e994cafa7bc443539a4dbb6ca625a7c931c65cd517c2619aa746baef62b49d9e053da89090c92f0f501f8ad710ebd6cfc3cd319c856380f78487d47e8934a892577662248bfd44b775e24e92dd56932fa93cd78a4d79ad2bc9dff6ce1fbce18bb0657cf61fd0aff58c5e4fd30e12cfaaad2b6eb81a2829179fe9dadab08306be955d4f6a6d7d9db87b6a3507dae5782911aa192469b6390980f91a2c31eeac02b5eabccefa6f1224f2d9dd534aac432a0e64978aec52eb5c0b23175ae137846ce3f75c520924f6ad6cc73a50ebf324aacaf227b22dbff9ae8a490fea2b59bae7f10da58531b3cd53e756ad5ecb35e9f58f))))))
(br 91
(br 210
(br 172
(pk 8 26 0x29c6f1100af6ef1c817ee1534b12c6ea434191b4c32a12af3755327b0c0b53db96d6e6a85ba119deffc5b9c89ec605bc3e444fbbc95f6cc656e9d1ef2e6af73ec6f7351ac0a833081627a4d0f1aa394f80b2e0e4146abc7cc37f844f73f929fa8647235f2ca221ba9decb6861372590dd2ef5c743e7439a7b725e9b67d53a84a1b8d52b93849343c0b7f8147242490e4c605909853ca55d27184c6221aaf67e2486fe7719ff2b24ceaf95d21bc54c72ef01de36c757c9d6dcc86625861bc8fb58f)
(br 167
(pk 7 28 0x134f24d0f2958d63bc4852e79eccb65298dcecb01eb1adf73cd1f4ea3534adff13ca924b7d31bc1b8aac76cd7e03dc644f2798de2a232ef656f55d2b54de4af90ea508bdadaedb8fc3784de50f3098e3c873dd3c4ff2d28d5850f78a6a34358fba5793cdeb13cd36cc11cb529ee02cdf2f0239)
(pk 9 27 0x4b90e24a94c3ad1ac6261a5fc25bb0ec4a7232c5e1f68d624720a0d60ab3186ab9d92365c29e143e9c0966a497b4382e193d4e6cd33468b5ce61534381c92fb9eabcdc7e3aa1e7570adcd415a5538f0cd3402d98d6a605e5f6fcaf9369d7165d710a599638399d5ecd5091e1189d9db2d7ef0886256b531274e5d867ae7b65d0f052acea0c6513d768e6528a502fbb8f0cc3851bd3a7b60d74bfa6223914f0d080ae730e5d3a4910e57e86e3f5b1c4bf8d1bc450f9a429aaea61c8d1e2d631370dae332a8b41606fcbc4a113a347ecb1df6bb75b1909f1ab7f27987831a1f71fb2d6d6f6f32fa9d5703792ad886331391a521ebff89e31cbbc496ef1caeba8cadc3fb2c148361d39070e57cced06396b92ed575ec7b52d78bb35c8465e4335a61274e5e109e8528d4f12f2c60c75c649c331e3d90f5050147565c9ea721fbb2de2a621b74394aca0586524c2075d41bcdacf0d8ad95)))
(br 203
(br 172
(pk 9 33 0xcf097da9d3098e15a9439846b2a59ceb0622153e9e7868d22fc1329119ca35714edc701e133cdac33fe219df5bf76792b46aa7e94b58c7e5ae625ac33733ce5b8675d86679aa7e2b5b311ff306dd0ee71fbc29d4bcf8b5ade23b116b8bd6e971c84a9ff727de5864346b3c250cf3db2dbfdee6941bc9076e5bbd9761ad6f159e4467e61ada186b3d9544a5becd4a2df9cdf1f53a32ea2cec673a79545506279aa1f4c6612ddb8c0259c7eb1390d57084c3eadf04357c21a88e7ba4162df556e6fe1847fe9ce71cbcb294a4b305a574c163569abdd7e5fc56cdaf93944867bb163b491248ceea9beb5bf49592fc92bea32dbcfc9fd99edb73cb5d3ef0a5d06611cc539c9e98333a56f78f7e1534567ad64e939e493b72d6ab89f1260a109bf84277e4675b915275cef61306e9d53913d15d4d69cf28679e70503fe9d7351f4a3d5778e5fa9f7f87d5bf92dee8b54c39b604b4e0c42f53d7354f26bf5327b3a9bfc48fad1046395d34adca76c8fb0cd7da3da99ae94a626098b8f87d31d72bec374ae287431c9ac58f)
(br 167
(pk 7 19 0x21099671aa9b3a19b10d5ff3aba5bb7198904be5144295c78a5e065bad7398ce77e8b40a4273abf070c754c20ab74557a349640f3b66c16788bac39863e84c6b4d43b03183ee1379738a8de79811cac59e226625ac461b663752e993f)
(br 164
(pk 9 30 0x8d2ac10989d3514c69704c140bc89b12c7324f09a0b43708879e5b817660c957b1efaa11e58de6435bb2d2eff259ef0caf80acf676f6a1d622aba9d7f888cba93e9c2a21f709bfc9a2a354460d9e6a41dd5bd144ef36b449ac7bf5e642e891e4405ecaf74b91f6dd475db93c13c54d67683755b479e8863dea99e97ba228889e9d6deeea972a08ff9155b5ba5e25d41c79358abebaa5dd56949e7f839edc3109eeff23e0e6e4f76b70eb438f0f46b149a9e119e443cfba0beb913c4ebcf559d91f5bc33971121adadd0712eaba3ae3dbe4ac4dc6ac4b0d6c9e6fa5d06af859bc7adc66bec54bf9b9d547993aadf663db6ef747ba8cbd875f93de5c66467544207f693d2f5ccb2de2a6ac5828702b3cf711795cd0c95e948a4e696d8c80b65a0d2cf622fecb963fea5)
(pk 8 25 0x4b3a137f0957877384c921f70c4b4999e3549334cfba61a975ccfb591eb30c5e14ea1276b45b90baa9bc9848613b468d668d52ecff03c2653d38f5f90f743580f438c426a638aea37c24390a9bceeb88566ad7090fde390e109bc89fee5c74de73cdf5f3cde99e5354d2f9460d13cfdc26ca07bbf0dd56204bae6a8b58c53b449aa059df43b05c6cf18d4a627852c7dd7569d527adcb356a5c96529264202898173a1f4b443ce4e9c9af6b64c668358b2ad95))))
(br 196
(br 172
(pk 9 28 0x3cbdc8f6eb8b40b7fa159aeafa0caa9d3fd84fa1f80a9ba993857f9cb329db79a746ecbb5116a3472c163e3dc8b40ae3499fe016a4bb24c0a875b618e59ea34e5b2a30edd4c2bedf4f2aa7463d7539cf06259513c9d4a7f90a7d1a1f4b59e60b1f10bfd6727ee2e10153e42ba4953478a89b5f9c65a52ccb7b61bd712ee9d864927bcd4dfa1347308a399846301188672b0cb4df10952a8a685265327baa4e2b54ea5ff3c2e79704dffd0bbd5ae72cc5de090e549df0954f0d394daf8cb0865570538dd5ee55d2ef2606b66cc04e125ceaa793b6e64f6f84c3630aa967c4a13cb42da75310dbae8b7a7a24f6975bf392653b5cfc9d608294f0e24ffed600fe7a89da2407bbcd2395d24adb28059d1cb8ceaa9dcfe463cf2b52ce731b08730b4f10de72e25bd8fc28f564608d6ccfa6557180f1cbbcd2498f3c899aa1072397439854e7552f6c9227569d53257cd47eb7b1)
(pk 9 31 0x13c811d675af1e4f5b89f122253f0c19ebe79e132d3d1e91b4ac9b81b3d863f8874254277da85875a6bb0d23a72dec44f52851c34f2113b1cbbcc22721bcdd75e222d9baa3ceb23156305304164e0bf22a431135edda507fef3aa7221e77047e4e992bebad996ef65bc780ba72de0c32a51129e4208d1e52b189e4d339e65a1faa475e3f5096fa282b694af8675cd2e92594a6782d6e448fe95bfd0e613d96f9691a0ed61e5eee3d5a7b2b5079643b48d62412f8a2f02d947af713a46ff755898d86eb0c62a9e21b70e52c118df9195fe2758463dc627e789e64eab543ac5cf6c07f87784c652b4a0a5be5a244e274150ecb4f3ab233260b1fada49ae40a7b0d956e992b12dcf129ac9bc5747e335bcf6d7c5b9d216a358f277aa990eff188e41f5b30aebcde5a55365d69767b16ccbb3abe10b0aae3fc2684bb5cd9e5bb1f5358202f26dd9cafb9c559316b66023d93a9ea513f0c00894bb1f582cf4d40d78231fe13c8c9ab1cf93ab13da0a7b75d0628b9d82cfd716a0c66cab14f866bc8902a78a5b7c330de6314d5bada0d667f953dfa96e865b9232cd9d9675102fddfecf30dacb644a47ee3482cf6435bab5d61cd397))
(br 172
(pk 8 22 0x3e865c2612959e394324caa30cf93e7e0b50c971213c4f6a9822ac60982818b84c6dabae61295de9d5b2dd3750ca74c652ad9f9a93c333e4e9847e96250b47f624fa3c133116862a53183745446632ed1f864fe0a5c3eeccb105023478d62d4ba8b0d699f068fadd2e4b7549ec378ad9c7119079e53b133c6f6193b11fa7635fcc39087e30dba22135d8ed62dfbc6e26e599dea5ff13d4cc25bb787f14617b0fe59fd5a79f092f63946105e7)
(pk 9 35 0xaad61aa478b46aa6adc64666ae7312ece9e19722a75249d4fd70cacc9a816b8096fde152728b545ca5bb5d4bae255c7d5b0fe014b3fb8ce7514264e3998fbabcdfab98bb5365754be08de9d1aa7928db211fe7802262d19e65e5c0cc7dde558c4f00e592e4f0589ee72113d85e132cb966b1793cc547bab3c059d3a98817fe3916289f244db9aba89c64b1ff2c4cc7261e786aac53713d0a5cf242799ff6f152e8633de6289c64c6f13f0252183753cb1c78852e9647a68289e19dbfd3c0ab16784a428f21c4f5408dd63f2be52a0db32de5cf6ea30d9e6ec554e58c481d7677fbaad685e7b23dd6a251b72253d2f140f9fe9e458f74ada0bc656e976ccf7e6e454bc8c4b82d2f5ebc5d429a2102aa84ae738f0cd56c9d1c5b301274840bcf229f84bfdeaf0802c65d608df2e212bffcc902af43816529855a632a399f)))))
(br 189
(br 70
(br 178
(pk 9 30 0xd5352ae9a69566a8737a24eb22d56708cd0e2b92628313505cf22b184e9aff6ccdf3d81f0cab05adc79d51627258fdb31edc63c14c40e012ae77c84934d3ac8b0f24816b8ae8cce78b448ae6313b2589afca7d52291516cf313848a70a9d857ceacea0e11757053548f21fc2a70d5cf0fddf24ffc12eae289d0238dc455f398d9ed48f539c2550998fa1c7140db02cf13516b3de6b78655916cf8a57f210c7ee92282c26bacf1c213f10179beb71e6a412946f6cd23259edd5af0fd1523438167913f5492afca3fe2856bc4105b0cd405f9533087ef3ab3fc7f0ff3cf2ab299fabd8cc3738abfd0f7484c6f5d678578b359a1fabcd5085dfd3b6738cc153c42e77fa2b050f3fefc6f18c4c2bc5b3c0fd5938e43a279829ee5c493c5652a3c53bc7f73dd2c30fe8791e5712e2e29be873bb25f666561abcf76f6189eeac34b16bd62b8e331eedc26fbc5d492759dd87cff154a57ecde6e85ee90fe0bb7)
(br 145
(pk 7 25 0xfe7fa99fa7baa7b6a52ec32ec6a8a86d84aaa758917356e33678273305108febc2cd5bcd62cf150fef2a75b82c19d799ebb608157e135310c0f8661f907f13f88274f453f63186c6a651bc955fed9905128b37d6e7b8f)
(pk 9 30 0xe739ffc0386d2e4f2a9ab8d8422c1ee67e16db29a3fc230a3f9c12b9d6d8c2ed34f3521b8cd2491ad2e7b569e6286d0ea56796ce4b1296deacd498c9f528e5fe14cb34535e752816f093743b0b059e3194b624ff98b38b156c2ad31c3c41550fec980a945cbc24130805949e00a11687f02c2d132abcc47a1e094ffc53ab39c36c72e7fcf8fff3534bfe89fc63ca51955e24e55ab6df0c798a875bbc463f339edd38263783efd1649c725d8d6a71fa3d74aacb5ba2dfe87cd21e6a82ced8c252a786e7b56d5bfd9e8a5543adc0b0fe8b13a3d93538830f2a5b2dcd5cd0a4d0153b1fa3d6ef25d8d513d2e6118e2a9d62ce6857bee35de73cf3c9f879879655754386f05a2ccc870aa958642cf2c8c50a45976c3330ccc2b306f8a0b8113756b9caa8f5b89e66b1353cf854e274d31828e102cba62067f015a1641346beba92e4e4be18b942bbc816189dd6135e637a18db3b631d6d497b63d0c4c69e21ea8863c8a0a7baf)))
(br 84
(pk 9 33 0x23d063f22c54392dc607ff37d169a1b90e7e4dba43f8a748716e53f6fc47ff8dd82dd219a3aeef351bccf033fe8febd821abfeb98a78aca4320ba52378a883b66875f8e25d11feaff1fbdeb9fb16ef35f278457198aa75628377b3f9c155aff40e831c8d5029abbd8c26c5bff5c86633fc7285056ccdf0155e6f2bc1c25eb8168541955b35f9bee903a495fe26a4e0f651a3c56289c829d74d79d68bbcd49237afdce84f24537b3c8f816429afd7f925169d6551810547e994d05c53084cc73e2c7cd3407ca4926e784cf227e751c308151b2c723b5e6b14e82b0d4e2cb1b2baa0d6b1ab5e2c6b44f27e4ea7ffc8699d533ebc8652afc1f5d79b28e5c609cf903164956a3de22affb637c51d7259fa7ec3af30bc75fb9d0e6acb2747f3e3f75e2cf29f67a2e04af61bfd4ed21918fcd69ae320a4fabcde29cd19c2c9a1cd40b14059d038166901584376c6cb01cc6846f8c60f864e3190db4f)
(pk 8 24 0x8157a0c7215ab18d0cbb155aead0dd02af2728c7873354e87352ea6a5e2ca20135798d54fb2ed8fd22cc72e4b1b5f92535e2baab43816d626cb85b470c1fcb175eaa7d346f13bf54d5a354f60715d4ffe5ad74aba6b626355092d4e53dadd40a21b179b8c6f214b4e38781c354562d4c8356d58d797ff2b4867ca3867ddaeb2a3d4e9f45dbb706adbba496cabf7889d356cb7a67e02cc663e378a9a9260118e2702bfc86815b3ce7fc9562a271c8cc3f93f0215ff27c0a6a8562c89af04f56c615a706e68a20aaf5586ab19e6e28b2ecdb580e4b4f90a1ead5bbc70c6cd38e094578955987aa21631f92f5ca74b886057563db4f)))
(br 84
(br 196
(br 118
(pk 8 21 0x9d7579c1d2d2ecb208ce7339ab899aee7050ceea9aa7bf6a75820567bcdda578ba4b3a7d415c6f11448e9533c54b2a237a6ad6750fbdf3aacc0b659981187055c407a75efad68965966058ae2bfe277a83a45fe02f7036cc0b0ee464f77d506c1d709a9d34d208d135e0d56b83be20700e3b0e53b58059ab5e57ebe03c588bfc1479dbc7d7b79ae75477cca608caf51bfc8f212a6ce88cf848d7109d9bc634e9d5374f55696622429f79bb1893020168942f48fbd3e8b578d2df6940e95db)
(br 164
(pk 8 26 0x79154f8759e42f1193486ef7117986ad722c4a9f678d5152053fcbcd2b21ea8b58a90c4bcc45c0d06f1193d98863186c7e5ab6635ba1bbc4f1cc865ec14f71137c0ef15d188aa71c845779bacf24f872e9fa4622475aecf58e9a4269b62113adff90c19df540ac1f3ae8318994c9d6ff15210dc7eb5bcdcafb66b7f520f2c017ae1d7035b15217ff54d2709ed3a8713e9a3ac367814f22741b1bfc546ce84eab496ee90c7fed79bb2cafcd8c6a5)
(br 108
(pk 8 27 0x3986d43a0abb12c608cafa04eab8433615398635f3ae02c1581615af1d5c67f1d746f9d15c5a617be059cf86cacf1f80b812ebab3fe43384e0a4b65f309c8fb46335c15b32be69569840bd286a822b357cb4ac30dc0b0388d10759e9a35b2641076749b0dc9222baad9f18913a52a0ea564b046d2a743740b5ed882bc330c154a30f571156b4a3f5b2a8cca567b5c0b4203b3e0759d84dce2bed2958caff8ef372481182ca713b05ce529875fa9ae2b8e76302ace02f33e8805f3a61a941d3f2be70964960e98c3345de593301423b58e16ae693abaf0e2d93a650b0d9eb5adea7ff14ad5c45d249046ea94f13161cfe61cb)
(br 159
(pk 6 19 0x879b0afe167888a90dcead3ade594a553a2d6ccf7930b0c8657c9b926528fc0b5bd724a056b)
(br 99
(pk 7 22 0x3aaeabaf8ef3748c22ba3e46b96812134b28a23a0fae80f25bcd6394b6c5bea92cd252bac59035a436cca66cde603d63a05dfe52344bd83a7e3cc39d542436cd96ad409396d4de62a35812121baa46d9b2cd2eb32d256b)
(br 90
(pk 3 4 0x2db5a21375)
(br 145
(pk 2 2 0x12cc68b)
(br 88
(pk 7 23 0x1a504be5aa9a71c335a2af3ea90daf8ae03b0fe7a9ae3ca98deb23a396be4e190f8c691aebad10cc5b293f81c4e13b3380f679a595a8ed4d0dca3216be2bbcc8691e19132b1f89f319087562d40b21bcc54a56be9194c23b62db5cb)
(pk 9 29 0x529d563e53e3915210ebe5efe3b190315a6953accc3d2d9830f5778414e739ccd062aec6a20e83f930e980b967bcd3573b4df45b5066630542f348c1a9e395de11bd4c5ad5fca890a56d2b2c77a8fd531bc76bbd340790a56f109bdc74d9d12812a793c8e9084d02a633f81cf80bc72ca5370902333a35538b1ad6bcc56df547ba0512338e9022767fca8b5014ed4acf742f353650c9ed89657990de6e52a4786f678e7e00fc315c0b538d54e8d6c7008aa1c7140b66329a9580a84a716691cb28de4e3d88370a6bdd4c759e2df68e1676a73eb6692236ce3c7f6b6ddf5443f54231c2d198386e91abf85d270a46c63677547e43b78bb506826765b4ad8d94e11ed6958e9ba4f687a7357367cb20d5f0a69deafb4863f784afb2d9da9cead8923636543b080aa53aa88cd3ef2f082c5380bdc0caf8c786528156608cf6b119f9b833cf8b9b0ebefe38c56237b2b4aa63386716d99eec9d8900a66e9d646b78fd6c0b087054d9aae6b68160b9c0e358953ea80f8624c67163ff2755232464ee71fa256c8932fb929c16e9218a778426b9967aac173f56cd8ca5d7)))))))))
(br 108
(pk 7 31 0x1c0dd5b88c29b80f4d5c7db369571d5a5995f2b416391d659053a2a4ed7bdbb2bfbdfe77829df933be1c550289beb81603a0bbeb2d0ad0f5ec3ceca72b4154a10b6a710cdc3be3b66a777a690859972ce60a77b5c0a54a2b64f4ac6679ae0a2d60909aea30b7a80b0e2155008cac654f33e18fcd680b02cb1020ad765ce9140b6b33cfc9fff3112b70a9d9eff2be6b)
(br 159
(pk 6 20 0x102738ca3e6bc24b1524c0e5882e28de3d92d2b24bf40e2a266fb28354156212a240f44337faea6ef4f8fc9ff7)
(br 118
(pk 7 22 0x19f140af79e19e2427ae87af4182685ce3924895f5a21391348269a8164cde75a64ecf9e38662984f30abaaf675a16d99bfe47207dfa03d5e692222d79ed82d5c6f5324ae388a1867531bcd27581e8867678de3d9964d340ab58dfa228e999ed72375de3a057ebae75bbde6e6738ac66784e6734b2d6b78426a7862bcb343a98d7d59689569a502c3e90848db)
(pk 9 35 0x10c8a812ecaaaf1c8b40b1ac8f8ebcf656769d5880b3e4edd1aa67a7ed80a1ab1e1d339e0fc80e7e2258a9a17514ceaf3ac50e753791f1aaf7678831afabe1029635e67abc897ec6e93cf0d6fcbbcc9971c0a779986bb13bdd6aff2e33d94c4abf147153407b51d07559fe6355931d0ae6b67603c0be55e9d18b2908dfef2a60b9de635445ee011561904a502d3a4ee7daca6057f08d417c724d5e0599e67828ce43578ae1c416a2b3c7ce6815312d26c38a579899ec3294df738a81640f54cce716b660567816c633d8c6703afdd2fd5cd63a040a9590d0bbe8338390e076080a45a80fd49340aea99bed9bacea0580f1115d3a95b2ba50b7e9f8a69d67b5b7e75c9215e08d5f3466ee71aa2ab5fb3811f84a37599e1f1c4f082a230cf0b258977e30fcf557408c9c3f7aaba3a03de67ea58a9c886f30210ce5a4f1dd5ee29ce05679a55e9ad48f80ad777bc707c6744651b8de7dd6c057badd11d5af73bab3de174bbdb379515f9aa07293428d87173cea9c916e9af7eb6ef23e9d354910bdd4455de2764528ebd753ef35b017a8999)))))
(br 172
(pk 8 30 0x1cd7050053d6caaa7098c63a5d96ae89c43e320963815dda591261ce30f82563184fa0ebd67f2990965fa55351fa1ec49d70847665c4b43fba019f04cc76b043ef3e011390f0c2c8dfaf0678ac50e07009c92b8b2b431f4f4badbaaa6772559d275c2b58afb0a2cad30d89d530eb80b4ffe27cd9b184d0e2516d8ec56b0e45743add383a5a539d51282825611d722509c793ef26329595fea7ad176f09954b0629d84a58b2a750553295d5e61d16a7cc6a76ba0c54efff03cd9d78cf76bf880a4d8b5e295cf8e4c7e46b8b65e88f7a7949f3f0ab5dc716077c89937747098c754ad38d9e497ffb65b492b49deaa2492a2309384de4ad3f45ae8573922dff4e0e8e4ca55ae2d09b1a794d167544e3cd5)
(br 169
(pk 9 26 0x14e2a1660a8f04627017cb0b3b2be875796c43366aea3784de4af8ccbb831e6c55e61058d52e1993a0d9348caf88a9c7efb9676c3a61c0c66860d937915cbb5395f4f805865516816dc4d2aa9d9dc81cb2af61a9c456cafa24cd3d1629899aa6d716a445c69a8b2c4de3515c9d2e01736dd87ae2ec2ac099805624d1c82273c65883908067dae2ad7ba93f0e2efdf3276b14c86d7798bb391038719ab426cb9af28105154ae579ca9bab3b12bda5d8954ec936760a17712b31ed850e35a3cf35a7724de35b15c9a0211f091e614d835ac2bd889a73932a7484c1ba259cb3579d6e3449d5cb43bdf4d0094ce4098e7bb50e79ad4f24ada5cd59d29cebe4145766aad6669d154f13d1e972d29c4c4afc84ed9e5a8236d2e6b34538d9a8d6247e6f0bb2bac40a379675c13c363)
(pk 9 29 0x35c221c9ca0edca92fc0c0241189a952837233aa0b381b1ad9a9d518fdd3c8110c8d10729eb747e942beb96b2944c433783619fdc6fea3d80b0096655d3607eaff906b7278170e86bd4c30ce98659330ddd4547e817f88a3d6c6b16abc712ec47342027e9bceb74498707d35e4733e3df0dfe5915c55ed56a0d02a72ce43138e402b5b5ec41fa3d6eff71ada6ebc585445ee27808b327dac3725c6fba31f509fd57872c1b4313eb4756bf81845eed41ba70d50c796b872ec568ce4daf19a71f2aee32bffcaa2d436e79bdec4424f752ed62ff479a9396e8fd7275ee3af5c54ff2756e760dfc73e16b1383e491ab3af15d6cd4ead4f16aded721ac4a52cc09028f7548fc8aa1ca1c4e5d80f2afbbfc0df8e975bfbd746bce9aa88d3e2aabcc655e61345bca9e6c59a250ef08ce389ec371acf9677f8d77fcda050b3ac041f09ad64326d462d24adc6ab27bd1c305)))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.result
