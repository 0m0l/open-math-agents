import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3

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

private def cellTable : Nat := 0x400302001db00018800799e478cf2bc50002d3c2f04000b8efbbc799dd800581dc76e0014d000f4800781d875e00045000258008b400006002190010d3a2e81d273ce9b9d0011239ae61d472e001f4729c93aae41d671e00076719c5800369c470cecb84769c18002dc001bcdfb7d000aa8005f1bc6ecdeb74701b98005a40022cdbb6d00074800461b46ccdab65000608001340007a001d86b9ad35ed64000e8d5b5500047352d44000f4d3b4c6c1a58002f4001260006f00033800101a067e001be6799d342ce1a266cd1b3469199362cc1b865e0010f0005a32aca4002fe0019f000d2322c819263cc9b1d0004d8003398c62e001a7000f980009c0042e000206198530ec218860e0002f0000c302c01825fe000285f97d8006d97c5ee00057000fc2f2bc17a5dcc4aed0004b2eaba400268b9ae46297131ab84001ce000e5000cc2dab616e5ae000c3000b22d2b416a59e001cf000382cab2400398b1ac5000532c2b040028cafabd00050800194003c60002d001048007f95855cacaac569558001415454cadaa4571518006f40021a001d1000e280005c00020a5a95000048000194851ca4a8d001108007b94450ca2a8453141800119404fe001d24f93d29a9e14e4eca7a74541392ba9c1664dcb7a6c659358002940031099a65000b98002cc0017497a5c4c12d2629640030a000c84a9298003ec001320007c4992524e9212848c95a45000a48005b12047e000f7000e5800074003da00013000002328c4004288ba2c469152368a4003bc89a24471118006711043e0019a4390d23a8611e42e0011f000b88006b10841c84a0d000af20a8210a40c90a050006a80064c000be00025001031fa7e4003ec7d9f5000f58000540041e000223d8f51ee7a0f83ce001fa3c8f11f2780fe3be0007e3b8ed1fe761003ae000b1000651d2740ea39e00069000f2800180e438c729c5000ea800758e037c709bd0008d1ba6e4000720002b0001b1b26c0da35e001fd0002c1aa6a0d634e00082348d1800288d033e000c4338cd1b6660e632e000c7000351926440007e001c2318c58007c0c430e00073000e3800188c02fc6097c308bd800688bc2ec63975000a51725c4001c6000f22d8b580034c00304599642d0b116e580ca2bc8095c4d0ad80048c00362000fc2a8a98004f0a829c5594d000ba800568a428c5294500036800278a027e001102789d8006bc003404d9350003c80014c00422002290000d12a4a09624e00200248918000d09023c4b91d000e011a4609822c4c914270898004dc0010e00132218858006288420c4390422081142404002de00177000440fa3e07e1ee0013e1e8798005ac0017c3b8ec1e07580065c002f0398e50009c8003e0701bc388dd000a18005486c1ac368d41d0690fe34400322001b5000198008106418e0004e188618007206017c328bd0002a8006e05c16c2e8b4198598005985815e000b9000480aa2a400152000cc148510a62805613e0008d000c309a26400214258950004e8003c04811e000af0004a08a2204610c24884138418006ac0000a0022b0011107a1e4004381d8740f839800808380de0003a0d835800830340ce001dc0c831800124000860001f001098000382c0ae0000d000050521402a09c1684d0010504a1202e08c178440c02107e10400116001ba0781d03e0e40031a00124068190360c4001a200081000d902a0a01604e0015c0481102e0840031e000ee0380d80065400350058140300980055c002800380c0200501e0204000c338042b001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x200000010000300000800000000000000000000000000, 0x10042169421c04210000000000000000000000000000) ∧
    ClosedState 279 (0x80000000010000300000800000000000000000000000000, 0x210042169421c04210000000000000000000000000000) ∧
    ClosedState 279 (0x1000000000010004300000800000000000000000000000000, 0x80210042169421c04210000000000000000000000000000) :=
⟨(br 114
(br 126
(br 109
(br 135
(br 159
(pk 8 19 0x7389c04ae7b199a3c9bfa69b2cb856fae8795d736355467ef2678f26c6cdd55cfbe698199e4e877dc48df3c9953d8f2467ccaa8f893a6e546689718e36f8ea2a23775b2e02315448d89887074dde5934d58de6b4d510872b8cc10f12139e46f0ce25bf76798e63c89f6990100ac97f426b9146cde173e49cc97f3d3317b07b4389e3a8a8bc2f2c8f7ec0df39bfe650f927d8871b2ed72ba372d11336662663cc46dccbac4e261d40332bf3faa8f46bc798bcc27df07)
(pk 8 29 0x67fdb96d8bcb22714fbf4617c6cd2aab996e2c02ae22df0afded9ecc3b983c8872b4fb3a9f666650bc39ef9f6ae6d8dd624c8100df88f583dcc80a3310b3320daa22150bda2788843bacdafe6f8f4d1e78a85a03884df1539746f508738d7eb70ad3fd863cad76227a6f9078f67c107a2303f623cf1d466bb5511329fd1fe60c55d7e67efa088542f68988395a8dd62e137c35da5a7f478b7f5c8ce37a80cdf2af323626eb1af37f6022334bb3eefcfbdf198ea8f10836a109a6e499e50fae64c26f373949fcb7879438189ec6807804a8e2b9856095dbe77d09d0e8aafc9a3a656d9c8c4f68d808894e5532bf3f97e2629f928c72b84eef9bf730c754995d88ab8585d6ede08a689c807738eacf1e9d5baa8cc2e16eb89))
(br 140
(pk 8 26 0x37b7d4e893905b996e0a44f43ea1238c43c8c61e89d18cd554e7b09c8fceb9a2831dcdbf3d4b22a0f0df166effb5aa73d90746fb18c8b6e2a6f2318b0c6f4c4c310bde11d54f51e65569ea67d0bdaf34b48d0f5442623a65e61b22565fc067e444fad5d2b4224701a6d776c278a63a9c8c57acf55311c16896b938100b9c264c9546dae7b4f2008accfd9ce7a1ec9e33cf0c51839908e70dd89defb016f63c3ded82b7ab1739b2e3a6b3f34f6fa360d994dea101590793f3f23c5601e4671829ec046663913ed1296f9b5)
(pk 9 29 0xde04a65123abec4ef39a81c356f4b40862e5c147aeb40e2c37a9e64ae2d974637808f5d6bf050b41591ec7f7be0a7b513bbc79318ccab8a31bc099657beaf67a0f050b7abad03a0bd8066b543a9b764c8c40305eaeb7da999cd9eff918ea81ca6442ca33ad4e9c5246c1b5da9534d4b264c12879ca26de4fc7ab88f68c40f3550824b2293d5bdb637a34d139a44c96a84d4eaeb1eb1c6f0ea6b43a652dc9112dea51a8987631949123c2134f18dbf1f5c5e6991d5dedeb9a084f6dd707cd592ba47df82445a8296bbd429906c9f8438f408467404474a6a548d9a88a0f18f710bafc147a10e6901df26e16f6d38599b03f391c22a37139e135faa2470a887c736f46d43b6ddeff96532c70de4fc979bec121f67b5d34556e168931d516f46d32345af91be944e997738f5d7be648a851f6744e1e56283dced731d342c148cd5128aaa043a86be9f787c45ad7c9120426bf3d3df31cd767cf21d7ec116f2a45bb2edfcf531cd5ae8e7a7acc7872a57c8caefce5d1a6ed6858f5d6275cd556e0b4e4784ce49fb3cccb70b648a87353a26079b)))
(br 115
(br 95
(pk 5 14 0x1ca30141e9a37852fc7d3b2ba1e37b553907c0e82df)
(br 158
(pk 6 19 0x6a11f705a8b54cb3fdc75dc3cbe5de13c091b5469cf753a9e34b3e08bc544e85c5f146bbe00d459f349b366c9b34e7767a2bfedf47)
(br 163
(pk 6 17 0xb1d72ae8343c0963877247701eb9aecf75c0709e7336407468a04ef88e0e1d4bcdf8947903a9cfe89d9)
(pk 9 28 0x3575877d703436df0f6c6b53b750791e27b1cd2a704eda81a242408d5c9ae5e538bbaed56ede285adf9ee2e35f8936942c2f0ac4e6f0b75a1ee17b95df152afc2f710df3204ebb945edf6c8502bac02754912996c99e0963b5d069da1e6d1385c5f1470b5011cc5478bc2c146b123aa70bb7e6ddeae3ae172b53a6e7b52c4e22568de048b0f4482b6c037ea57585d07b7c9ada030b178ec0fb6c44bbf8f3720fd5078c7b73497faeeb0baea878ae236c7279774e878efaec929e643ffd8cc6811dc87e7e2df71afeb148a2c27b3c634cb5c2ed47715c4f63851d709ed78a63412bb2cd45ae275faec1dff06ca731172e215d82426f9367a64e8a7b1bb2830ed3869e573fdee74e7ae2547258b58d8781f3affaed4e21176f31685691010b75a364fddecf27b25ec6319cb8bcec53cd44f5b847ddb235775d8596380bcd5cd9a704b5c87e487fcc87ffa6378de53d6f07bddaec9210368799eb28af4de67a733f2613cd54e3b9d7a6c94caed44c5a2788cee5a31d145172e53e684f6c84dde70b529ea55f8a7cc951a70b5b9b27753a957e69296ea5dc1e0fcd09ed9f50b29c9f9a6dd5b03a3))))
(br 106
(br 95
(pk 8 23 0x6fe58bd3b17fa9bb825769b2ffd809fb7b69ccb164dd932d657e53d293b5d5180e9eefa9a978417fd91b502402eb0b52919c9afdab94e53dc26af935c53b2bc0e8913b678eafb351d0ef2c446b03c3c77173ec53e6d54d44576e12bb7c46bfc47968264dc4473b1a9d4d44fb87d964f60615926a77f87644019d6947dac9399754f4e3c67325f6d70204812b37e50ec9171ac49f689d96f)
(br 165
(pk 8 22 0x7de5a6ccfc32935dbcd49daf95c1646c6f15c5fddc417ea335d4becb1f7973b1d61b46e789ff10b4f3514e1bb9f69da1e02335f94b1e6b921dcea2858f416a5039155e416be6be59a9ae7f903998af8622bb9bcd597f687ac9f66f2397cd7647dbbbd503a5a8ee153ca4a68a5faf8ff326b7351987aa547e4a769b727d84887c6c125915b4e77550f53b0121e5e5c5caecc9b1a3a6f2bfd8723d290b1fec68efda9e2b8b83199556e2666cc78fba71996727dc5f7a9933bdbd1442175c5eeb76ccd)
(pk 8 28 0xd596eb0ebacae8283ca4d975394ceb0ac772c4df1a8f41e87bfee56a7117f32dc6bb3bc1253470bc9c0596876aa532385fd6bb4d813aefc7f1700b2c5dd529be37abc858c1a9b838439c6f53d5b42ca782503b0dee2ff2f6cae3751e017c685baf50b6fa7911748ed129daee69eea759451366ffd876332bf79f604a7b2453cea5929fdcc97f00cec40f431b0ee5336ddeb02b851e5f351bf6d03bdd3bbf116e809a91cfeb12f2360244df89724d26aaef81b1d59202093d30bf6c675dfb471365f4753ffc4223ac935bf622ac1d6234d3b0562ff534aed6ea60bf7d03b2614b475881571df640a2f35448f23bbf85c96c3c1a70f2ed1e29f6a46c81253dc41b326c68bea59e172bfd8ea52738d8a61e1576ef114ed12331d35f73d)))
(br 103
(br 135
(pk 8 20 0x63e7974d4243e9d8bbf65084a792cbb83b77e40913479f3321d259bc55992efd9be74097141e28aea6f723ef2ce475490f23c770fe5dd12ca57616822e00812eea71543c289ee55d888d37a8e9e844acb5332e227eb70ccff155dcc884165dee31b11bb893c8db261fe5dccc785507b1a0904f7741e78e3aadd1b4cb0cff9d94e5bcee1f713fe64e375e51e47a96347764c8f2143c99a7049331b4ec9693d8e38cc76b412a746c9f971279932e31e5389f8d152f270fcf0cc7f867cadb2a3e9a3d764c951323ccb2deb1b0f13273bf633d8c74a763aece404a73d37fda3)
(pk 9 27 0x1a8ff91b59478144ea59fe544ea545d2210de585c27f97f653c6d86b9412fb56318d76aacb2364f14f64cc76f5d47f67add763bea3f8c74ec12cf46d6e5449e8f028b98baf231eec9e2757db51a56f868cfb50bff0499279d8134efb61d50572e8ca7b7c3b015daeab71a458de741f758c5ff50b3d7e3a89d0385a96085dea4c9f604997737825a8de2cc784e1e541e4d76ba8d216baaaa7e37abcbd4d4621761a34150c50a2d222cba5fddeb9b7c2c461b11e185d428a8936a0775a3827902890edbd4aeb1577508dfdef4c47ff0db6f77c8753857ec2a141d03be0a7b789e8c66eb2887fa5a38d71a3ad1c26cf7fdf134a241a1d94c0e0f95a289ed4e0b04dae42070216ee8a00858344567e2589cfe17545dd76b1456905c6c8b6e29317a9c8591fea8a36bb41eb7053fb3d4d16091593059931d7a9ca2908921cff1d50f46d438797ca253271a5aef7d91d76d5ff14fd33d))
(br 97
(br 135
(pk 8 30 0xfb6d9e834ca315d9fc23fbeb3cff95be171f7ea275792341e9931cad43c0d719e87ce52f0f4257ebb50869e8cebbf0876cb5c2eff9e33c2bec66e483e7635dad468799f43a3c06835630e6dfba87a230902df8b1befb3d74aea2f3fbe20343ee615a14065f5087c626543cda7f550277cc736d77cad94ece42e8f278ee44d7069ec733b3ace6fc3eaaa1cfe8f02234c9dc1ae52f9956eb9b7db62f2ffec4e16310bb787753c1a690b015d4bedf5cc4f4da778d087e784e81fec7f83c50f32be4dbecf51809a40901162fb6551c69b5be8f09a87bc1ccbe879f73b07d4f4f135f1688dbc09df09b64a99e8789eab044b7ac6ba3c4e41f32d9cf0b14431b16fd9ae3ebb20f9daa255bf4604913ae088c268f1c44b0f80db2ef0bf3b172a5f8bff627f9cb)
(br 89
(pk 6 33 0xa8b89a7d541f2d634b2e56ac4712f6b92db7188b23e7b18f7496c3c1655182fe4dba505df8079d3be3b84aec2fba88ce9df048f258545f2d5e723d01)
(br 96
(pk 8 34 0xeefb04bbc1b55bd3fad300f509ec6225ae6ba8ea0e5a1e4b6e82f7cda1f5d94f1e853c5e7a3f888a7c6d18ff9e9fc257623161edd368c9cd1aee5a383d4b7d6fc0d32f3f89dea3a8396697782ae63100f72ebb0b29e878a2df3687d7e736e416ba90e66c774dd58c5e8cda2743c2d6ede0b170a7a39bc74cfef93556fb1a82bb1c79609af11b7187c7da347049b409df3d5c82dbc8f991c62e82bf0ed0fe9)
(pk 8 35 0x7747368c5cbbe5ca1da6d8d8327aa949c97c7a1dc7abf74b5fe38cd1ca4b2ee5349d72e9b391dd7c2e83d755546020f5dd4c146cb2d1d758f0175f012fff8e6d43c121db7cd2bf5d807ba4bf8f6f2fedc04bfe8e175bbadbe3ac68297d96af6c8f4ee33fa97704df1623cb283f2503809ddbe532a2f09b01a141dd24f6badc55ed31dff47f7807320b5d45c5b22a6388503ed937329a5ea53c1ae5d7571aed1a088e042eb99765f069c6b73d3687aa40b15cb293ad4c2e3b9ed79777e7c848bb17a36f2eddeeb5283ecb2a37a388e070b9b46f52743d40e692ff5bafc1282f529903a94aaecda52e423cb1506d755cc3ebb1d39295bd420bbf2070217412076d8ea3827a47201df918bc542d4a17758db4738d039e876b79bfb))))
(br 89
(pk 4 10 0x41a0f5d9c617529dd55152d4d)
(br 158
(pk 6 30 0x379b9eba08364fd71545dcbfc21cc98eb6462bb11f71998e53450ee336faafdf7bda3fbef3c3b3dc5833fbbf43d0689)
(br 94
(pk 9 28 0x154bb47f6cf5d5eeee5fee93be2bd3ca5a1dea822317118511df888f73a04220262d93dd6458fbafc45c8cf46e309997067f02afed40afdadc2cd110b87c3fb55d110b87ce9f68e1d7a4f705cab2d4874f343845f65e5291dbe523ae443ca810b2d42b8d310aa6ca781b0fce60ed1b0bb654a31d1dd2836f9649e1afbbd73d14bb41e35da7b3f2c5e53c779e24f3d792fd3772ce66bdc4db3270f228b03bae7f9f6c73bcbd76e5d57dcbf351feb89cbbd9cd542dcbc183e83116a3c4e59cc75de7fd8efb679977135fdc279ee757d8c777116aa2597a79feaf201853cff3a9935471967ecc987b39950a827d0f921df717888d56507b216506d735fd34cb57fcf4f3c777a6d93a367da54c51974f50e2a36c9c45dc2a1503e99b63e13f48eed747225fc2b0f10f2bb35e0bc55188d516cd0ea51d136f07d4a2f2ecd6d)
(pk 9 29 0x11b2d761f7ca646334fba0bbd7ea537902238a1188f6dde5fe53775d58e09fbb97df268c3b8d0ea9e22d62d6f3de24f733063f7bb82a657ee4b98ecc3658cc582e0711848ee048349a76eaec3ae5061639330247652c9188ff11d4ccfcb0d7fb3d86e6de78c6651d01889cf5a9406bc545d93c59725d8885e8e23bf88ef6f4ca44e5919c2e63e79ae9b04aed2d2efb98d2f0bfd8d435ddc9e695c42e8d9aff675b64fde9ef898eaa175e085f2e6fc27c19ae65a6e7ae25341951dcfeaa520a7d811b7f6e41299c909e13c044e16ee3fa0f5880c042e999b1517a0ca739b7ef84b7ad04d73cda0350e02f9648bc55148e83879ee057789d750babd077c3b44a1e293a57c18a906d764279a8aa9633c2cb447bf4cbaea2775bbc052bee522f132ab0db26f7c9cfb4f70c6aa16174cbbd0f1cb79a4b281d1a243b50afc1275)))))))))
(br 135
(br 165
(br 146
(br 109
(pk 8 32 0x53a3d924f06d4eac6a8a37ae96ae20927e7f39719179664ff658d2b841f6ea4057e6512e2444b249e598c93f5d7b2ddf5b65718c9f8657265de532808345864c793dec6196c9fe449b287a65caf24fd711d27b1ac953b21fcc0b6cdbbe53e027b4b6bccf3d8c2cc8164b8749f12576354fd807065359309806356dbbdb20be780cfe25c4c8d97913765c99799e55f834ded32743dccab9980dc7803073284cfe80e5772ebf9900da608c78090913e6479169aec9b333c64fa33d9f8e0bb3ca9ae2c038c9c3cb8d38a92ebb2e67e19f42d4958c3e22bf6795e4c9b789723c7b32d9265fd03b24449e6fd0fe5c64c785c5e72fad798241b67a0719af269e5b2993fc4958d66c919beb5c26326ba642f1aa799e32732034db0ccf8946c4443e6512ae59abcafc14d6b564d5)
(br 106
(pk 7 19 0x17e1774b3c9dc0ea702f3cbb974f3d4782d1b0d8f1c241eba45d1e0943d64e919be9df24e912564a8b73c74d618bb6da27f1ef94e56f151de2131211d93246441f4e9da24320ac92f0b9dfa72fc2b4dcacb57c4be4c7f91f0f047ea1ebfc922566cf4b58b4643d3ef7a7cfef931feb17b76487e347234cae72fc2c6aea83d2e31a2e1ee4d39b2e15985af99399c97d96a728a9)
(br 103
(pk 7 19 0x64ca57105d8ec6825f47f8a99f0f30c1a2c9722497d105e7641e64b3130994eedcc9a9c1cfa76ee32250f2667672c6834c9f2e177931517191ee5171d2797932078984f0dc6c72c48eb0d6e9d8975fea743caa122a3ffd8c5d35fac5ec451e579207aea2153933ca7d1627e2e38cf4cc5fe278a6253b19)
(br 101
(pk 5 16 0x6bf2ccba554fe1bd39c67b13c5e38c5dc20b3fd5e191d)
(br 97
(pk 8 22 0x43c403a1f9eb8b24403cc83ebe4b8d1688078d84c71eb4cf171ed678bb6d558b5b2ee33e3cef5d47d2d1136cf427944770f9ee77f260fa7758cef43c2e22c953c41fbcee8dd446d93cf1d1b29e9f15550ad63678a60e46c4ce431d4bf8e4f43d5d59e6f0b4f8bdf83700d962cfee581c72e9772dbbfecfb34f8362cc15859ef2bba64c9cf6427849939fc4e58d0a4a79cb6c69ab182dbb8cd70d6b41f13f2cc5b5472f2e54cb9dfd)
(pk 8 24 0x726b8caa43fce92e0d4c8590794e7af8e7ea36394a7ea6bd4d5e7e4b9ca5f25dcb80d03a6d86699071f148b53c279c41918c44d5f4f61665aa7fc1a2e6b8eec71525c262f1590b0685c29aecb4c85aea0af4c325fe7dac641f12c909874ba8dc4f648f61e7a7a36e31cb75d4be2e7f0f2b10c809a907ef09a0711d90a7f2e6c84dae64dd2b387887fd0b9df3ccf63ae243de390f9970b353aeaf24ddc8eb6c2fd8c14caa88ce7b4f9cb9114575386f275e1c9edeae94d6cf2e17167e992e14fa7ae7c853ef487fcfbd4a1deedc3fcbc3afa324f21e16cb83c172a05e0f1a6893889b98e9a597aa9e29e5f1a7c7395d4711d72efa7d33f97e53eed865172f3e89fc2de33c4f72e7718d92a5cad32220a2a6b53217fa13179ecfad6ac7817af3b))))))
(br 111
(pk 8 29 0x3e37529df16598e14abf1dca72e0acb1d31c9e72eba8dcf8e53a68baea13f941a28ae81807842df3e9c2eba9ed7e1957aaa071629c5c4eef3280aa9ed74fe0bbc7f302354c68b96e7b4e7f70864bc2727cff32227741ed9264bc2e0bf9aabec2dbcbf1538cbf538ff46d542ca788d998ecf13c37989c7535dddcba7d75ec61c8fbd9c6a897ec931fa4679ec6d325f8c9bc04ca22392dc4bf7b1a160bbf3d328e48b6d97663dadd3e2106cb28dbcdd223a225de63a726f32900e3a9c77121e1dd774b21d32eeb62d38cad326b8a651b799287a0bb1c8dcfec8c718f9754175b95abf7d9cb9e994bf023b910c63eab4e59afc44ad64b45b21e9b2ada731dfc0bd98ff0c98ed96789a9)
(br 116
(pk 8 24 0x23c2cfb2559aab64c73b8118f23d622b660d6c8c6f663b16a69caed3e6b92b977daab78223e4c89d8fe1378e9994467cfb7e96964ab9eb333dc8e721c0893fe385a5c23cb99fd67f23cf40d81baab71927c9772e1959888de237e8d8f58e1be7d7e9bb2dea55e10b75aedcb8f4ff8b40dee9ed626575aa9fc8ffa77021e8bc9659ea5bfee5cfe1fd9521e3c7ba4eefa6f02ddfec5366d940e3d36dfc662a9d8088dc7864553b01bff3)
(br 160
(pk 5 18 0xcb5cfeeb5d53c8c678ee9550328f332219bd994e4743e81c331dbf29)
(br 106
(pk 8 37 0x11e9d8cac9e506d1e9e28d95abc9bd39f2caed66ba2ed909dd242f97c72c7fee5c71c5e657c79a09cbe7927f6c17a589dd8f7954f644b1cb0c845f418edfa43c994d5752b54b08b6d4bbafb0c89e10e7b6cbd5869b06be4a7b97779745c588f224b2ddc8e8ffdb9e9d22781c06ef73e81d963ded9c8edf99255890c8c66f3b912cb22b332cc5b3f4e7d888656627ab845c9b6cbbf2e9976f766c879377f9be24e9b2b2eefd2e379ef11dc87045c89f971243a7dddf1cf54832bf3fe447a2f14da61796503a767be97f)
(pk 8 37 0x72bebad960fd713f94f13067d8ea896393f9eefcbf0644edc7b09e2d2fe9c7d37dfeb93eb78f0e2e1279540deabf9c9ddf54b32b45d6a48f3fed6978a5abaeb2774a0e252f59ffe36aa4938e274eefd32f4db2fb06c32338e3f7978be3be8e9e8f52c1ade45105ae517a6bad77970b0257daad6962caf4c31ab5b2551f9f52dff75acc4b72eba0d5da68b8cb161381c7f3d2ea1d7e9ca7b0a244eeae2aabc7bedae4789c4574bbaebf26625b23dfd8fc719627f5f88b251269ea7aa8f4df484f91e55fcb41f93c1df2dca444e1b83503a3c3f163d8baf2d889c4b2b5366506a961f7fc4442bb5d171c65391128ff7da3cbc728bc8afcf41f888c9987f6db7a7c3eba3fdf41a3ab73bb45d628995ca18c5c2c4e3de7))))))
(br 159
(br 109
(pk 9 24 0x1109e3cb36c8cb1ea17da649217d513843a5a0defdf211479cafc0c6c13cf1fc644b844aa657f0b1bbac656d248794b5f6f92a93a0bbc21ceb328e9c8791c9bed0532d7023277dff24a5ad77cbec3d27af2ae786c1cd32eb305c4b3c17990997faec6cd8e67f0872b84d0f7d84624bc416864017f138795d865eddecf368a2991eec57e287bf798baa8da5e16de32b7ab17fc440c9fe563d93649e6f8b0340ae64dd9221c01cd900c01ea20b5634b9ec0e7924b636478a5c13de9f2eb9920672cf1d098ce6066413c73df12eae664c8c910e96ecb5ce395cf61359899335633d9245ed7191567b6e8422196ba5a34ce387970bbc145e7b0bc0b3dc60b2deb19ece6fc6f8dcdf0217916e5178992f2ffa09e85e10fad26566e32fc4c191e8337efe06fbe2f0bb1f90970e671d1edb222f0960499ef1931e4beb91fed3fa8426f4281e033ddf91bb135d7f3c9bed9778a9e8a78c83cac5ae5de1144e56effa085612cf42e479108bf806a91e147f0b8986c37c4a1ed715e64e159b5d2eaa0ba6609662611969e4e0e1e883bbc7ab10d0adff7c85df135d956e83ca718a1f956eae59b5c7bb65f899ff2a7295dcfd31)
(br 125
(pk 5 26 0x26eba7106cc9825552d0b5cdb2546249ef967314426c5a53c21cf1c55f26cf3131be67233)
(br 101
(pk 7 32 0x327b64c9836e965873f36ba651b31c21cae3ff7d51058b808b7728967a6523c0fd00644ca4a2b8ac037de1044f44a2f36cb41a6188f7e96e06cbdf23d068909a65d23ab3ccbae5693cb1c2b709fc64ebfb18cdb108eae12b8dfe834b4262f0b85d51b4dff331c2b7d9fd76e1a10880d7eeb013ba369635d8c656b958585c2bba8aee4e3)
(pk 9 36 0x154ae590b64b9cdefa9ae5025df2a19e62de81cc70b75d9c3d763e6a9b42eba1a4b8572ab6d9b6592997d8945ee326e75d5748342c5ec6cb42581bdfc3d03ac41a16121bc94aada71a360afa778b9e0c53c64e4312b9e8ae2bd5c321e166d29e2b006a88ab198e4d6f25ce30561d780b5587f1064fef93d95a2dcc444cacb634c9baeabecaa22bab68f9df05db0655df4aae30ca3741173e4749c386cf7c04fe576db251b2b49681cba9ca742f747f3db9624ad6f2db5d679dc4e9a1e5f271c4b47aeab17c57ede65fd1d5f68d8298f5e31c7f41aa8a2babeaecae4503afe5a6f90754da288295df140e638485e2b04a0656b3d1b7dae9fc398567a3ff39c92e164f04fc0dcef88357933f8c653992e718567532173b18dfa7d27aeabb658325eef759c2fe637e2cf1b49c8fbf3edb95e4a63472b2d751582d98945cfa2cfb04ba829b423f44ebfdf0dbb6b74ed58d9e3ab8445f44e0aba820263b0dd6cb879d6bf4117fda073e9e93b0377f9ca118d6f4dc5427306f0ae9f1c5604ab47bcf4c99e26fb03722132541a0a071e9dd7))))
(br 155
(pk 8 22 0x538bc34158509b97b88a2ba8067df9cdbe28304ef35d43f6e4a1e6bae7d3894bacda764fbf8b82e4ddd48936db46d755cc44750ad9e2f0982815fc2ede41d780d0be353b1745e9c261f3faec9705a1586eda41a6c172f85094a21bf580a392fb89c647ebbbc0d0b4261940e068f832dab9971837c729c6e00f28c15d0b81a251b3cdc66b664cfbb33cc483aedb19e625e188989f037f20bcd92228da25de750280c5ebb037d6da1785c2f034785628a5cf33f8bc4407d4378945c5ff6410ca5e190a9f0111c31bebc7e07e25689788887b75f1dae5d6fdf3f9b48226159d)
(br 154
(pk 9 28 0xaf044e29f5a21311a67cbafe7b1a55aa174b24ca37c9488ad161af50bdb2fb1fcf9c618d88967775ae27589c1c73c7e7fc62a469253f8d2279f14912f9eba40d38c3fb314eb382a111153f8c4bfae11c91863f109fc54a13888ba6fc220fe7c5e7f75d51623f07e4a2edcb75512df10cfc5e6932a7c56ea1eae956fd1eb30953e4f188b7030e63f3fea797e2ca76bb7eea79e1966254fafcd8519a7631b957601b6662eb14df8bfa713a0f4c87d420da25b22216d71ae3e337993e2a14f60372e16ffafd4b31108debfbb34831b75dc127fac923f00dd7541c5ca539b8593989616e56224bbfeeb069bdf119dbbcccabf5ddd2e84e3882a873cec43c963e9be21bb3c2977384663bf9910d316e7bafb6c95b6e057e7ff02887386fc58dbafc0627690c6967fd76ecb7068f97fd62962d6ed696576037fd07e5088cf3e7bf40dc16ba532debfe0303f377f412e8512ecc35dfecc56161d4ff547fb88c65d6572a7c9ba64ca7f47b94650a052597f744576543faeeefc46342b2445f40b543458df85e77bbd633cb)
(br 158
(br 169
(pk 8 26 0xe60c47f6e5761a0c59b287a0ebdea06c17c5ff5d5f89e719fce5ad385cb974afb982f97ffaa256a7c4b17941c2d62de88978b48694b99035fd7e17895b74de7fedf00f545cac2c070482511736d869bd69035fd7e28cdc38fe4c71af1110bc4795f98863438f939f50f625ffc86cbcdd7c8dd4472b0d369ff888679f17c698dfcb4401f9e319e4cfe70797f094becf3f8c666dcbf2ea5c0fcc57e04de57f3e5768897f37fcb10f271b49329e6a27f1a73dca910458ac67f98357e7f9b1c40d3fedb09cc3393a961c2dfd6894795cc420d9a2e3a08652d6cdd3640a37e6d705e789731112f)
(pk 8 27 0x106333972c46e5e2a8843a7c39b64726b306fc377943e2f157b9349760de604ebbb67866599a439a7601ed713df11c5ada741df81ae51600dcb842e64e13a6da7d0386ee5dae25bfe271d5797fd614b4bb82eea64e43e0370db8e5e3c1de0f53e6b14f2d959a0c169104f223ac91525c1a9de88ba1a0681b1e283d3b0f27aeb109666f31652ce206eb4a59d14b34cceff8593c9ac5b3321d6c6018381a44022b0e8cdbf061d12d077e5f8eb938c06f096e70868b084ce96341e0b4174b589c62270c1c3bc345a0eb34cb7c176fb65d72eb45e28db253ca64b2190182d12c6734a96b76dac5c9e9df91b1170ffc3389672a594e634f095c9bb260dc89dc539e3427a5cea931))
(br 164
(pk 9 36 0x3e2c93280a6c18f7ec3fb09d7684bebfdf5d9ed1bcf4199405a2894c84c0231ca36665e487bbf57b9576c909928270a2caf7f522f89542f3f0b33ebd373e0133e7d5a0dc14a5ff0baa578be4ad14ec884e55220dc67944294aeefc2e9c1febd4acce8baa44f46cee021ba7dca3a0dc885ab9be77332ff9c7f552ad78fc1fafdb4553343d066957834370ace304d5caf16022787e6d1d68aec647f2927d7cdae4aa190561801d6ebb72b3bb97068eb9cae6d04dc87f044c8501728674e2794f419f6be161f8eb9d5f0383f13ea42b1d5d26965a07a7010694ee4ca6ba5a10813327d0386cee07e02de53e0def8cac2b06b168ea0939221f699b11facf9441023227e52b772d50ba477d426932aeaaae5db07ea1397b4d2aa1d7a672a15d0fc8b9432da5f95192bf027dc6c3281ebc6d0c845ce8fd)
(pk 9 36 0xbf1fcebd9c23f8420bc231ac5ecbc469973f92e61687cce67115ea9bff1ce14b988d91d52310f8aa9d7c6f07cc7cfc37efdef970a536160c3d96ff7f4dd756f5d5572e728f221eaf69b8e2b1329cb972b575730edf93f6f065fc5492ba92e83af17c620d8241b7c5f856ba90c59463288643b4ef856e15cdae53cd75cd126500f0ac9e3880d757dbe46e1edea72ba95e0efb7cf28ae116b9fc2b188c69906b398555dbd62baae92e8283772fc44eeef145ad72e319a41aaabaac412654fa6ede5750f53a0895f7e657a0e072fc9d3b198a4258fba88c836596ca65420b4e406691c9aeaef52d6615f29bd40e744234aea5de14162d6c95d4e28b5a12f667b0d04a36838df0d6f2c9a48fe1d75d48f9f2cd5d4e12ddc19b1097f223c96ca0cec966d70cb1682664d727c6474ce58a7e4cc0fca14e4fd7830c987fbee5ce323d4f2a036cc55c9890474d2df270649ff989f19799df6679e483679c0e6513e88a5b44c4cae561f41e1e41503aeae115aa5d22209d13a0ce38cc5140ed6842a53eef555d58dffd0288979de274faeafc63728b)))))))
(br 171
(br 134
(pk 8 33 0x53cbb2fce8e2f968fd08fce83fbcc75c4f30d1dccd54fa3f2f9e654e53906be57e6a146a7391c060b42eb1987efe099889c470514462e55d87f4a7d1f1e8375987e0fca97e688df9a64ee0d3fa943eef15cb1cfd63d0fde69b3e2bbcce4322a73abfe8347dbd95ecc3f6ca6813a5f6af0986406b31b19e8ab5c138787c476d6c9d7ce738fd6e01cd26b5c29ae33fa06aedecfb3e02bb9e655f72c5967aefb04b9d0f2cb87e4fcbaae1d87df24fb95b8ae037672f0a96192844cd7cf3cd9253cea50eba15de6b93806fc57d16c85fd619fc7aa45d0ed9b50b06a6eeb1ea0f5c55e02aa31152f8cd9652a983)
(br 158
(pk 9 32 0x6785c03cd20b0062e7f7fe9cc4510362a1e59719975ff0f835def972b5a16b98735f808fc4bbbdff5bab83e56a0dc82b0955c2d73e105b7facd1456c9a4cf1df38675d2b5ff5cc29bd07e7fc2c56ef0a92a3db241fcc17620bbf38cdf4de0c16146fdd7fdae5e4d7f3173aec4ed4ff9afde8e4d02fdf4f86e06bf1387c341515f6475f025d5c75de28ae604560ac3e5e0fafb7ccfd10bc05a469172e7ff33cd3ceb700dd83f2c43fc2e75d8b5206a0cb3ba9636f4ad2e97967ff0bf95965c2f3885e1454425d7d8295ec50783f1734b95d602270fa9d3f54d915dc20fc27aa3ad700e9caef907158e1baa43845fea4fe05b3be49ebc9072ff8a6fa01c132aea77987e057ecf0d22a49c707853c21f2489e1fb3d7e3a8ad764c3324b0f5a211d7c978afcd98f1444e5d18f281baec6bfe4764e62bb4f0b4457f314d380c552e07e3e60eae1f028ab2e2e95c09ffac1594dd8399c23f72b70ba27770f865be3b819be54ce7f00f5c33a4aacf8283e478a7efa9db3dee5c06693bcabac044eaa159d8d2148ebb2f53)
(br 166
(pk 8 29 0x1be3494c56030fc4216f6248983fc35df58e2f90fbbd4a659d1d6552e75a380784d424b53115c3e31ac4f6af55885ff06aed86ba1f91c5c65aec4e6e5d861d835d61929e3355709ac1862da06966779c175258badf2691c5ce140fd26dc5372758e86c67beb2866e32b77f83e363a15cdff7789dc72cd374fae69635b8cac6603cb7ab3a6bceb692ed3f4a5d0a5d885cd39d6418adcaca659a90b6596215de270f86744758a46fa2688b0b8183a15aeaecb2e32b29b975cc1769a76889ddeff829c43da85c9c741c2d963885c7271c2c710bdbbbc4e1f7fc32030b40bf21d0ee8f08d1e15db5a8e15c56d4ba03057df726a32b3adc77b1ceb483850ef08a4a2831c43af30ea9950eebac47b1b812dc00c5f7a7432ef68be41483726a6275b46afd)
(br 163
(pk 3 2 0x5f0674bb6d)
(br 102
(pk 8 23 0x14fdf0a9295d078bd4b39026531da25f1be5f15666a456d18e9201874269ffa0186937e5c2b29cce337f79455d8a22f9a4f8fc7990713abcfa293ec727eea1f52cb89d00f09f4bce56e2be59fda2a64f9758aa4f335f30ffbc1fa9ccf3a5ae6ba9067487fb53b2dc3a049b4b39fa6bffcef544b141d4283709b4766e9dc50679aaaba8c679c59f0bd06b3719377d15570aa68f39bf566aa2f15d4970a0f792687efe019e6d72c8aa43fabbebdacf5331394312a695bbe821d0738d74fe1d87f34e4f6522f7585)
(br 198
(br 179
(pk 5 26 0x1d94c633e52337caec4269faef6b5cbbfe1f2f995754b4522ab9aa3c15c27f)
(pk 9 30 0x1757787ee5d32830b739b5c214e7df2a40ad4d061f925cecb179dea49f1f0a67f844973d9b2628ba1fb2c5b25732b43e03344d9f10834040ce57cd2c16d45d97668819937507057cbd6f91c5960dc2e696ff6656139ae90734a71f8bd7602389ae6601a9f2b00929a265f6aa935563cbbc33e4d1f10bfeef26b552fe9060d0a4d7f03c85631a0fde33b97509169652c7c195b5ba85f5433e48aefbc2357f0369a14a659a901bab598340652e5c6677bbacfcb33fc59f31bc7e55e80e55c1c3feea3625c123f0c9f7da612ee99959978fa63bbcc8b44cb519d4b4fb84634edd29a1baea83450b29c93241fcd06df4a494de909c2c9555387fb2108f81312788a79f7580c5542bb2ed36bc76c36fb947da733057712ad8e75868c6055f2acbc3365d52eda9566ada0b8a4d4ca3c66d967858ebfb1b18cae8ab89aaa8fc26fd75e9f52294d368e2c90f89ecc06e7cb72ac1caec30538abcb25b98cb7e5292840d66d906a2bfe6a21312dc1e4314da16c908a4bc2f284da15a6ecb01cd2b81b310b41d39ec158c514c65f03652cc7944d31c79f4adbb1429a15a96571561c1c0f13da0c63128595f5aadd17))
(br 164
(pk 0 0 0x0)
(br 141
(pk 7 25 0xa63d147d07145ad6f80c748ffad95d514a67cca6fbfa848f12e33885d2596b9ff94319647f995424b9511e971fece6478e6a174a7cca7f41ea4c441ced2c084c2753a969224fb472a7c1a653fb2c630fcc56effe49c25e0fb905)
(br 190
(pk 9 27 0x2c674faaaac9283a513f026577965c033a196280b649f32b6549386203741f953e6961253ede5cf14e21c5375d2cba97ad0e868bc38865418e82dfa2f2ad6a2837b70eaf8622cf9de41b3436cf8087e491500d2c5ea52cbe1916ec6d7f05a68563a0b9f45179ec9f0b4aebb3f8372cba8ad32cecd61aedf64de29764a5d4bd3e491beaf2ea2bcb178ff06b975294f6787654ba85b3d16ac41a68aabcda53d9ebba78f05ab8778425ecd49779c41f3431252b925563f1bd0cadd2ba82d001cceb32cd4b84c466cbb70ac0fd4f578af53c3f1de254078719c5cac4e60c54f4bb43c5dfe74f629e0f3daeae713b1694b2c2b09cc03e6e29d770f16f37670816d0f2eff81f8e950ed2dff19675ffbad6adc2ca75dabc4e3b9a67842ba9ec4eba9bb16a9edeacdeadcbc3aa5290ac06ff96e3f69fa0572e7ea8b9de0fd5e04dab883475c270a92f95d563304e94578abb3db9)
(pk 9 30 0x19455bd5d41af92badd74d2aa16133daecfe8a318bc27cb0a233bebd35787eaae15d310cb34675d9ecfb8b4b1167d06a4fa277caab9cad3d836656a329fc28fb3755be4634a014d529a5557665051f49da8377f19c8438f7a65cf9974b3d98e6a4d6d1a62935cefe5d5da927c4262a53e86e2752ec93e8a273f86e45312f0c6a8b831b5455d32aa82a94272f5d9eca7fe3842a1899d5eab3481cf916e865029ad4036672f75396a95ebb96ff80d0c4cad5638bcc6e33b3dcb806ab9a70b792b5cb8e94a6dd45397baf78d484f6384555477e949ed6eba8a6bb527394d4aa543f4d318dffa5213a5906baa2a967b138d5df0c2a7527d34673db854b57b697501a96fe139fc280b4eff5342b1d4ad0513957d21e5866a210c7fe07f753efe7b52c5d3a338679f01b0c1a7b52dffde93e6327eaa28b9741f8d71f93fd0b8c6a7599ff9c2078eca7011899428cdcef96f94a297c1c01c788d53456e82b9))))))))))
(br 180
(br 134
(pk 8 27 0x1fd7eaafb53865b43f051363f026da1fb679c7ff339fa5547a19474f814a8ae331e87ea779811368f562254f359a4d2691e9d1804133d8ad3af87a7d268c443dd321ed5aed95a9447b24dba8626304ee935b4f31ea6464b7573679c0cbcd7d4c91dae6d7d95dceb7653eb6cca0aa535ff8d5ec581672465f1e8acd14f89709a865546706634977da32bd380789d75051fe968e84c1287b84557e19fd17e69a8be8e157b2ac8d0f5d509c664d2d1fe1315cf0ce5996b75d18d754f82a95767f0fc317fc55a7cb011ddc84c322ff98062473750fd768ccb5708dcf3a9)
(br 158
(br 145
(pk 8 28 0x837da96cf3937c8331895891b94897299805cfc237e69511fcc476fab9c23172ed226f943138b520efcdfb706f54158954eab562243435df2cc9e8937edc6683ea94e3f0ec0d9a18869e7cc8628c19edc32bbae4ec666dcd8336e6c23cc76db186201eb74db7ceff1a7e77e7081ae1349df65074af9161a8cfd74bc5ff3152d4e8d07990fa2068adbe2700f6f5369abb5ccd2e73905d8a7c8e5e1795ce4992baabfe01e3179a7c5fca6febadc9972ab1530c4ba6db0480c34aefb296e5aa59058734dedcaad2a541dff6f94d7602bf4f8ea9)
(pk 8 33 0x2b365f22cb2e2741e167078abf7fd7326ec5cb81a0612e347ff791ad892e83aace3f30f989a46f98cd2fedc0b5d32f13acd07338966ca0f6cbf72bb4f883a581006634e0fde68a1f0ace8928372a6d62b71d5df0883ee9a386231c0bde514e42a97315d8fd354e772f9ca9b470c60c05195483bbafc128787e83cc992eb8b9726fc233a963519150f9a4e479c5ab128e409c274e353ab9bee57f22b64e4b2ee56df5f1c98807dd6f4e5b989639a580d4a45aa6cedbe57e45552fafedc72d27f2ce0cf37188dc3072dd569c34c3447ff384ea7d76a4079838d3ff15fece4fe4601e9b6b8dfe5a722a9c3c9fded235f17cbc3c9c79c617ec8ae2b811fa388d49ca54abb7531148f07350b23e7))
(br 166
(br 146
(pk 8 29 0xa4395971f5c553e63b3ca7c1ca5551a790377c7b9b00f344b3143f26e468a320fc8347f469b76f071d1a28cd6374cb7018638ba21970fdad161bdc2694dac8a94df15d406b77f1f5cd088adfff20dc2f91295df55406a16fe59370e69f3f96512d69a49750b1a1f8c6e1150191e18e21ed1915cb2eac4b9f4924b8c661b795ffe2ddf2ab09c1df46304bd8f9b379bdba27cd44ab01d087bff8fc130195284ae09478cc3f2331c059e2b370347a7a28aae6d0fdc800ef8a3cdf4dc6e1fa6dfc8f20dfc47bd95edcf8ef96efacb06a6ea81a0655163315eac28b920c514dc51fdb5646196e54fecf0b45c5a4cbdba2639e6be1f8cb5)
(pk 9 38 0x387d31a85acf2078595bcfc74f83b44d7937b698589ee4c449ae8835ce1faac7b37c2d144c76f351994aa6419d4d8c6323c1c4185a74f0cad3738807a790afd8d4241443fa315c8fb6f1b8dfae0505fb36f79a3d3689230fe2e19f2462ee9b5abb1560c55e6555f18b4091cd3f4663226e72bab85be84fb23aea1f41d54be319a42df213e0c8f6a4d8fdceab71cf9355092e5f06a0dce59718d5638ffcfa1622bfefb7b5da266d4e4b9179c54665f23b72e9a2a25f6b9361aeca171d48e5ce521b8cc1687913a3d7671dff15350b1308ee75c43f8a7c8b552f8a252b753beca60afada34576de63ae24735c58c62a5246332f942974529e5881e1bdbef6b21329cdf96379a8a253c06721301831c2e38a253cad0484d1c839e4d1396d32cb36d238a015231cde2352a7150179f38473553b5ad12f92e8309a26879b1726da28b7af30fcf657012329197f0a8dfa5cb2f84b066d0aa996e51349c8e59638b5aa10a3dcd88d4906923df39e7e32065bc9b1f95c665332d197dd24b94b9cdb144945ab9f))
(br 163
(pk 0 0 0x0)
(br 146
(br 102
(pk 9 23 0x680d751bc760233658df03f45d7ea33f9be1446ae6f9d1bdf5f2ffb7923b3394a12f1559809fc0d0ab9d51a9cba33dadc14ffc23485a90f7f49bbe3350936ae7c3a41c5053da5eda4f92d2f1f8c99b5426a7b2655c5466ef84db20b524d96906121f951494511684bee9a22f5b8aa0cbe16249f45a0c6e41b28bf960dde7342f521cb2c736badd4877982a6ef9d29a74813a68a0cda52d96bacc3f17c51abcc03be74c519d6443e64c74ecaf300e068eb840d0a41c50739a5feab659f5485e3f0eb6d0883d7119520ce9ae14e58a41e187fcd1ed34be3d789741fa0ce56bfd3eacb52f2734a46f8a1aac82a5b68b47bf374e637804fe8b428f5b8cd3b79ef41cdf6ac837d00cd5fe19be82e58b39e2ec5059f0d63d8788ff544abba9ba251906524926e9a6a5e29ba570991f147f98fed164c74c94916cc8ded2a33ebf0737c5247d20aa1709c3f4fe448760d1c4fe2ae53e33558ca5745178d76fdf198ab526e8afabaa8ae252da35cb228de14514fae2027f15239a152485947f433c55c414037b189e9d8248e685f3c8a5c602d9f32296609f30131db26a3fb1)
(br 94
(br 222
(pk 8 25 0x2cacfa7f665ed46528a6567c250da90e67a079b62cfd524cec82b3fbe6f89996336fc18f736659ec71c7e28df860f8e56e8cbc5a6de6de5bf8ab9672fd6f9c9b4510fd362f0a0c63f153f8e82b6da48a1c43725dcadb7d551eedd1807ffc37cc913be83052919aa94ce58a389170c1f8bfe6c970d9fcd2d6811180997ca336f8e253b2d16acaec33f828add41faa2997d11ac9579edb2ea5e1442cd067361a6fd3994184c3c9bfa9e41c3d3b15c3f43cda27aea7f09a5cc5baef68e41b9e4d56df1562d59316c501369e09b7ea2d7ba596cb98e067ca04268ac32c8b3567186cdf4579aa828aacdb6833dbb8b23ded9781b9b1bcfed1681e24b837a5ffb5)
(pk 8 28 0x134145764aeb77085b2ce5ae3a6f10afff8a7d13c6f395b86f1fe17cb954bff619b3e60bcf5d465d0f231964eee979807be2a5b84742df28ae56baea6f16a23558b36748730c3600aca96836f2987efa289b4a7b3c7c839a2b9cef8d7cb523d85a15e52af0cc335dc74d16679f678bd336b7c3f6f5a88ca5861b0e518ff75ff8713d31bd96ab2bb7d65c78a6c86f4a0a11934ceb28aa59f09defb8e4bb0c26b9313c1bbb74c1bd35c77d11b5ba6ffa960d9c85a282978d4aab746389cb790503e549b01a1ce50639306d67b2232f0acd1669fba61fc55e23956e3892e79b51af08e80cd20a6ccd52c3ee3a6e357b0d7feab6b9bc5d34a0f2bc4a672cbdb))
(br 54
(pk 7 21 0x1073922bb8f84c59bfea88fe59c22cb36a0fa9cd5d2fb3461fa62bf0b5a9a754e529d9aa31d74a69bcda570b0631f8ab2678cb9be295c7454a54efa2b83f59b7a322d5865ccf160a5142d18fb3f2c6b346da3a56f114aad4ea8a766d2f859dda7966592f9fceea5d114e25448bd665f460fc50b0cb9aec8f3f07f17fed16cacfcccf9f05)
(pk 9 28 0x2a29e3883c5050791c45e5e21fa3f320e52df17897d30bea241c056b43320ff5e238b0cd5c652d426318e87a847f2f25f641b25e3891c5248fcda332b9fceecb7d4d538f89274d90351685569a7183cc1c6307fd8bcc1e765569b2c6e13631d3f9c811189914fef6b3068638ade2339c966f3c694915b43e450b7c84387cff753ecd3630cfc461f2ccd506e8b6285172b90deaa8f1a379a94b7d55f20329bf96e0fc5ba8dedf9bff07c2ccb6f39a711a9d8d3a145a7f1d3637ca6b789c719de6de867f4871141b622a86b5156b4712cb9cbe5bd6f23a6c6bc49b81fb38aaba10d48c2ca564288b6215434598ae16b6c46658dd471ba62cd583f3474e4081283664bc518931415429a83228105a28664a3e3ffe6124ca9de7a235151347c5e890573be13f4c460a5938e7b688eaccbc76fa45717852a7ba7d2832adece9df0fc47b274a846355c536cf8546c6fed13a2da11bc087edba5))))
(br 178
(pk 9 30 0x4be9599944a9b963adeb7c1f4d8a6922db9977532ffe1fbcc9aaae5d7341966bb14ff81a9a656f56edf12e0e3e659d6f1bcae2ae1e707f560ffd2ad66f96d1187ec36a37dd21f328ced18a2cdf3d85834e5e685031a0db2c383bee2997b74a0cb8573cfec5bcbeb355c5023ccdab980b6c73dbdff7d7394c8b560fe581f8a2c14bc26ffe9428c55d8596f9f2297916c46f17d53ceac9b742fcb08aa2d5cc74f1976fbeb1a2f7c9362f6c9abe8fcf6de8aa97ec3a3e3b9bd1536fa0a021f098ea99326a5303ede778a830981fc512c71538a213159a331eeac233327d4d069a8b960ea9a94bafd02419aa7d35ad2355e198d1af9ef329e5761b9d1a903f8a46532f83c789f4de29ed4b708aae934082d0976055d6d05acb3d9256e09cfb972ff058e3bda319ae665d534576159bebee5cf3ba919bc8b107be16f679848a21f25aa79d2cbcf3a63cdf2506c262cab99319906136d8a3cdf43f6f5bc8cd4744df31d09552f812919)
(pk 8 29 0xdf2aaa63aec633492e131d2e2c6e59de94836d739ec5e5265a994b571e225edd22507e03ca44b25c92573ba0dce5f4b59647dd536281fc5018482966e1fa6cb228952bc7b9c6613368bca5ad2fb2dc214cf538cf53b66e28329cb5d3fad326f552c6e112d3213455d22a5cf796d944a0c54e153d371e4522abb85f7e615ba962f31994d153756365bdf6ab3baf8a7f383fc34d4613731a314cf66d01aea5f708eaddbc6d9ae40bf74bc156eaa7f33e65188dec8f25be42631d5cbbdf11a902cd418cd561751e78cca506bb5cdbd6f9efe935c8c9149a7f19a1)))))))
(br 198
(br 72
(br 159
(pk 9 34 0x2122c97fdf21fa86871ba6576728a1e450f06621af33d87961add767cbf92efb1295c3f3935c4f8b7e0d86fbf7cb6f9c22e39be4e097af34316506e31634550672254cbec0dfccd8de654c9edfacb67bcdf63fc1e4421b6f2271775a3cbf7d084357263a7a3dcabb06c2ae3862b355db0aef524397e33f2b447d67213becd128dfd74d7d20c9e0c99919f5ece488defaeb9b2fc1ab75db2c2a4ae52ac54d9cfc90f79b7dca7b199b534f90afe7d570f7f41b3938fce13932fb71c5c4ddb739cb794d8de2c79e91f55c3cb44befb4d895d68f3d39c3df381c19f59ae279ac91104845bc55f27d467d723d2dea8660bd54d23cb3ecd9359699453dbf8f33691089effe8d817e9f66573285cff9e993f2624182eaa6607771bdf536ba8f67fe51451ee7110fc066fdda68589dd681c0865ff9b573390c80dc2a1749edb60c8cadf6f749bd8f39067e7a1582b3d8fc8be4328fcdf146deb1bc08df6de71bdce7b74b6c8ce556f97f2f)
(br 155
(pk 8 24 0x3ecf8426f0d2ac7f6e2c1fd793e446d1f05dcc0d15cb07f038da2b0da2887e839c6c30f24911eb1c43fcb9711b5d6d917321b4de25d733cda2afb0faec7e5f5c4fb5ede5962e1ae2c0628ae21f0dd5f6e993d0dbf10fcbc2f7f1f1d76fabc4b06059be2e693955dba0731c977a87d1299418f4bf363fa32ea4fbe57532b6c145851035085615598f45c16c910acc447c6f464f82fd3698cbff369fc650f9798801efbd341d3b1798be83408ba91b7c5)
(br 143
(pk 8 31 0xaf4fbb8c6657a82aec4e5f2a978a4276c9953b0c98f553f9eaf25cfaf617a9bec6553ab9f47c2f2a3967c5e2fbdcc96e4bc0e0fa49f4abb6d9328cc141ad6be4ad643bd45834c66f50d34b8b4f94aeefcbf8a8c87a9d7318807aeabf708aa0705ab132457729462f7f2ef7cfa53063ba7caf460695298ad52157d10e8a57c184a5e1541abd56462f2addc9c3dfd7dbfeaf4fa49ae23b781cbf7feb09ca1d7e1b80c3e4fc57e9f4667d6b4ae8f2a8dae2032b57e533e4fa496e71facbf832a8a97aec53d593ff4caeb1994aedec7d9f5b9105c517)
(br 134
(pk 5 12 0x1d6b9f5fd2dcf53e1ed54d8b7380bd4feab)
(br 139
(pk 8 28 0xd6e1f8eaaf396a824333ed16f2217c95d863197c9f0157ae98e9ec318efcfe20efc2a632fc5c17572933f94e56be1ef96ea2bb28a7ec4198b87e85a33681547ae652bb7c14dfe55d56ea600cdc243a24d2f536be45347763fdcc7c9243ca58d3653c71bf1394d77b6189f4fedfcf2f042af0f865bc8bc879188757b087ff750bd9425dcc469f3193ff25cd75328105c7e7f11b7de7e289b43e52e77d9251e9f037df738fde659ab8bb5700f38b44239bcf15cbe32598b84246bb4f8656ef367d7df97573acc57650fc3e9b0164a0c62678a0c4f6892bbcc2d90e56843bedff0fbeb9c7b2736efc2b36020d72e8c31df5cd76b7250887cad22a908e799e8a62fb27c7edb33cbc14e5faf8eb9adc2b5e6d14ef845948a920d22a9b9)
(br 141
(pk 6 23 0x35c8e7d7559b84b727550bcf57ec680bd43f6f88d4b7e7c62e17fccaaa8f3687e3a856f96d95c5113afdf492029b0a5391)
(br 111
(pk 5 19 0xa43ea72b5f69f0680d75456b518ea9db6c5e2516aa18dfa1edf14810b8a9b5569b)
(pk 9 33 0xfa0ceeb46dcbabc7581dfbfedbfa4ff093c63c4e188f82e15ad7cdbaec47fd2f035c2d11c5cbb6dca9b18c1576eb53b1a83dad13a3062d6aedd76ebf571996eda3e89edc636daecda2f53bed3e0ae11569ab5cdbc9c701aea1710bfe2a834db94ca33b5a568954edb051193bac578ccdee48373e759edbdbf3497e42196bc06626d9966e72d52de3cebffbe43214cb1be2e56332dfe554510f27738ee56b43165467fc7c539a7ac9c559f2ffa4d9957e2594b0df22718da376189a55414ca1701b68b0620fa91798e57dcd0715b62a0bea1ecbf522f16d6aeaa72b44a0afa044645bf3285c714dd8d6d80c54153e6d7de7069838f6ed6a6ff51a0dead916330f8c62f3ed51c5869b06534fe8b9f6ecfb3e236d85579b405ca44298afe14b7fe87cfef8ee54c88e2ae29b6f25597b6d5e333e98b92ddad05d7e1f70b4462bb0adaab7119527efc9f4b85a7438dcc4bf10e6dfc869a485421fac338f85467763cd3f6ebf57aab5a9bf09bde52fc45a4bf188cc312547b860c5fd1543ff53eeb2f0971422a73eaeefc310a837591cd8082fff1e62fd4bf727f3d))))))))
(br 63
(br 192
(pk 9 27 0xbf313ef597cda13cd3fb9c3181ccb52353fb787c3d2f3ad4c73dfb2c329d8cad55e9b147caae285e7a57f59943d1f1f507a855672e72b8cfacebb381cfe06c2cc51b3d394d5d4aee737b2c14a5d62b45c2c127b31cdfaf155987c89befb4ec66fa06db4627b9929dce53b2ee73a2844591ff48b7e45eb3ed784e3d0fc0e5f8f5487a1435fa2fcb1a83f2fd69f4d4a85ebe6342c17f19a7d4d9b3ea9a5c758758ad6f98b7cbbf2ccc4cb3336936bc05efcd31617ff6dcfe5f98a07295536b2c731443996a623efc32722a56b6cae221717beb797e4a0bd90c41bdf888efb237cc4585f14726307ee311e5ef63ad038b3e989b2b9a2af96c9c63198f5ed57f97ebb5389dce1f17a077d054d110b9cbac6a7a8f3e99818fca074db36d2fc444e3d46c4aa77d09fd2ebaf17ede0a727f139d2da2575a071e8c88defa3c15ce7283c3efa7d3d5385dd62a9dbb949d6a7cb83)
(br 84
(pk 8 23 0xc58e1b9a25da97c9b330f85948c7cb26fa62acffd40e50f7e50e9a7a77fa68c8be9a6d3f8f57ef93a5a903937e8dce575dd3268c9439a978be5fe2ca75a0f67cdfa1f6463a8773acddc5ffb1b49a62570fdce722f52cf681c6d0cf58f43d332905dbcce3a7ed3b2877daba6cd57f148a1d5bc6fbf3e865b554ee451b5dd57ec4a6f9e832fe7d8cf663c5d628f55416aebf4ec9b290afa3aefda8670395dbe81da8bc7ae90c87cf6bf1be2a9ca41da2cd7a897035aa6a6c8b4be729a85064587a648fcde521fd93b9881)
(br 204
(pk 8 27 0x4fb446f23fe94f41cf11382fa1eb3e9dc3f33344653446faebc29affb1f69f1c9d3a595b85354b0877c87c5e83545070c9e73603f419313d35d36259597a071994abd062595988657ca16586232279a1177b2dcfa8d94b2d755e5f9f0ca0d038c4ad6dd5089345d5152c4e2f6d028de0462271ebed4c57a0eea9a9b73aa2029f689d366c93904864623d0fe29f40b0ca6fd3d3ed78ccbe0bdd44e2ff59f7b6207eb57b68def64fd52b94c6f0ca369ae75502048322dce723d0fe29d3)
(br 216
(pk 9 30 0xdc8df3ba55678e73aff326c90da6903d362a06ebd4250abc75eb5446d50fa206c2474a07bed98b347fa7064f8bfead34c73783ac1c51797ca46f0a75e5b44646a3d73c7858c36b3f1529e9971fed16fa244f6489404a1ecd510ef56c9379b30112aa3d20ed1f0f0374872ac4b9894d0765805bca1e0f0eac9bda450da7cdfe70759ff300cd0c4bc6a9a028bd274e8fa65995e1b6389b66122bc5b5c3f12be4d51e6f544eb021dfea7e6ba44bdf9c8f939b8a05bba909cdf9fcb14c0e451ea05bd4cbb3da9d34c77b47fb449740ea8ba566dbf62cfd3297d1d4da78e53c12cb738cc4a3d3ba3e0c9f05ed4664514f33d7c9ceee1ea940e352722a9ecdbfc15fb3ec7b9db2524f93f35961f454d80b9c02d46a3f3efa4fae52e4d7d1926895f53b65ef83243dbfb2fad73c73db1b2f0f43d52e9618c4e4c6ef9e65e6b9532e3cd68b81b05fdaf39e29b2120b155777134f4fb47b539450fc458faf1af49351464772f1f6d4085e18812501b25207b4455e3862528a81cdf9d8ea8f7d94f64251b7447529f5aff0ff34d4669dbeba514626d075fa7f18a29bf3b1937f44d9e73bc19d3)
(br 228
(br 48
(pk 7 20 0x57883cf342d6bfea0e521fbac645e35049df4419571b2b47cf2098d88d9b5d62f6890aa27b22d6d809c3c5a3ed11e7bf67da85d250d78a903c5c5f57949ce3610e194eda25451b7db47a7d315eee192ba769b0fdf61b23d3eba313d85c5e0dbec948f7d85e1b1debc5503bc705c9dc512b6cd4192f1ec79d9)
(pk 9 35 0x1a5669fdb6f3f5d9c87ecd517c87919a0387fb3838316f0152cfe9d92e4f1f31995e2966f1caffb1bf64fb77738d6071af58163c5537c501188ccbedb25d06a47a766eb0fa7c443ca03a85f68f6d16ff3bc55320d353e0922eca76fb0fe5817fb5b9c8c5b69a223a4c59681d5e1102e5395d7c87c847d8111eb40702ed7a8d08ba69e3513dfa2fce783b6cfed9b3043d79b212770fa039e3aa27266ca3c4210eba3d18bcd3b1c99e3903cbcb7fa7de6798c7a43e2f1997c945f5f8f5e9bad5e254f808245e3210f4bbed038f49e35a1c625d7b0fa967f0f5ad57107e9357da07024f13cf65f6aaa59ff6c7d8bd4f6ff25d8e759fd153e1f1e97e0ca764bed0f2b9dd073b0ce8812577b53e2f1fe4f21b8bfcc7a59e485f1e258d88f8dbd337f44c99d942126cb9a3d246d5c9723cd6cfec8e76f95d928fb7fd0e39e36c963807ecd90bbb864455ccd6dff5e1b))
(pk 8 24 0xcb4ba24e30b881e212bf66361e4014d4bb9c3678e3a86d9ae77d6fe3401d950e21c0db64248f37f64be78e546b3647b2c626d4edf43c9e3bda3aa36ba3d29e0720710e5da18327c5fed415d6a1e904384be9d12687e3d00dd36fd87ae44b83dd925364eaba949bcda78ea89c94d962afae968979039b46d8f2929a9c72de1b3789ce53eeb1ea0750a9c756b9420dfd29a294d780def849b60db679cf34fb7c12a8ba51b4f222298aeb7de58df6bd7bee90e29f2ce6763957364fb53739577))))))
(br 45
(br 159
(pk 9 28 0x4b98fd3260cc71b79c74c839b1969a6dd1559c97e8cdb7f1d30586c838a077bec732cde2e3791d79f4ccb75591d52ae6caa9b2ffe5c2ab199f2db72a87e9bee3899831e4ae63d27995dce3fc31b36cb8abf536833d07e5737952fc455ea895c54231eb3679ecbf8388c4f29b41a3ffe7232d15bfd3bf06c450ddd3cd92cad11e4aa38fd2fe32d343ffe8f34231d06633ca65926568bd352c1f86cbff350aecdfcb2bb9d1e5d88a65fc3aabc974d8cd9eab234c836f30fd1f143320febd86273913d1b89b1fecd0e05f9b9caf038599193b78c5ce05cff9ad69bff46d037ff2206e84e464c62fe63447f7d60b18abc42a898e71a6471c7a0cfe8a7a4cbee59e6d781c310f7eabb65dcaf0fc66df68b9caeaa213ba793f9f4ae777386cdff3297d28f11207bb7d9428f0b7ddf89c1f9a37fd604256c8634b2ac79b3bee707eda6b5946f559c98c1fbcee9760e0fe847b3694b8f545d2ab189c994638a199b60c18929c9ed75e6feeb1be4b9ddd6bb6886ce355a76331509725d2e747812f)
(br 143
(pk 8 34 0x1f75d58c6664eacc76ca64697997be4d909058c82ca82d24de0bfd9546ff12d370b3daedf23317a918e4b8cd5c9f1f0679f1293a960c7cf7a4f8b79f4ba97741f0d1e65efe0e3d2526925c6663df93ff1c777d248bb5ba3fb6cd7a0c0ee7cff35732ea235314cf451150aac121964b65ad5ccfe9d9ec6397afd7515531141aaa22172edfcdc66530bdf3ebec2b634ae5210a35cc5e9903b2232b898e29268bfcd3281c8d7e1912dd0bdfc2983d4cb8bec32253fa6d78aa0c5314418061ac9cd3e7b453faea112f31aa4a62b370bdfeb)
(br 175
(pk 8 24 0x43d7541edb2ebf669552aa31d4ad1378a4bb69731bf378ade459d91721c41f3494db349e4cb98a7fc77db21dbd5b89f9ab9a5c9f6d43dca33d68628a6dab1cea4deaf559253e45197daec06d6a0c196d75df9735581cb75709b9a6e5110377a4fd53d759b44b9caedd766fbf19e7aeb01b481b54d2996b40dbf3d7597e243aec8fb725c3f369e4c5bbad4e1d9a63bcf99f7e6f5dd7812dbae9a6aa65087acbf9b8bdad460f463376b576de9b5d2275faddd6320870d33c9ffcb7234dafd755576317b0857e188cc19f1c72b1ddce688de64eea9b5af57f44bbe395)
(pk 8 36 0x39e17289e2f6f4601e81cdad693e5d839a41dcc97137ea076f5ca693fafd55c27a135dd4ed118ee9a5bd5fa6d5e7f23eb07aa79185cd2aaa4723c98ce8355729a628cc575302f3515c356042a78b8379f1f8beb45e57312bfe653cc882ede5682556ba0fc325e1f57cd27dc8eb73be38a299033d2af84df7f0de2f7e27d7e2e19739cbdb94e120edf146bfd709a73129ca9dce8a2f4645aa0cee9758648d3b739cfd4c9fcda63ab8cd0388df5aefb12b5a5795d85c6ff523a4bd4edc4ddb948c57e8a15ae6aa3329b855683349148a2edf7511915be836b5545ee729237295c7d576953c9719b653b12aad750215adedb1c4ae01ed6aedbd738df6eba4d7f1bdcbe38f4df02eb2adf94d064baad0395))))
(br 90
(br 62
(br 123
(pk 6 17 0x1102cd369c9e7d6027f3eb53e9e94e5bdd4629b5523351e8f1c7575f5e462c93c757aef9aa299fa5d5b5862e53b5e0723d967d6d2f3eaaab9f6b99f7078a7d4553)
(pk 9 26 0x3285379b492b9b9dff0fa0752df29f27c8398b9d03815b86d0b83576c3161b8bc04ba62b72fcd025fc6a44116ae409527d53175f32b843b457602e77a9b4d452e4feb731aa617d63ac5c666ab711299fc05f22f2fba46ae4377184e2dfcc8a7c6a2e0bcd14aa859aaedbc571082fe622c314e5fd241c0988cf570933cdefb2ddca9c129dbea9862fe79f3a303fee939942e5657ff1ac78d696eb5ccda7f3920e8f010b36b7d42b9bee7e29f63cc59f7adfa719c8085e1fff417df354787df6a886e999a67afa0717df548a628973531ce55cb7e73f9d6a63529093d1122ea72e2315cf5cffa96fa845cf2cd4a6466f38dff19c92729a3dfb1c6f5012900c070fb7cfeeb1fea153cf114c51d646f1d14df071abfe492325ca42e631f6752910e058f4d329a073924a694ee30f87a8cdf227d0235f50598cfeeb5082e9b070c42f1423f2d93f48c05ea726f2fa93a6555d18ccabb6f84f9665bac5cfb34a72229720bb78c43d533f97537c505beb508a4e787d94f79a251a9d9af))
(br 92
(pk 6 21 0x13ea40556a8a337b2d4b18bfe7f418bd34522e3245c727a993f8bd074e7985d323aaac129daa314a8f39a94e440927)
(br 78
(pk 6 25 0xa4f4caa5808b6fa697d966f37aa6179e9350f43d75b93a62fa9c547a39eb3daac2d34d6e9d6b7fa6c0e32d49be287303ffc78e522e4fa4fd9fc4462e7)
(br 42
(pk 9 32 0x2dc2eba8880825668f1be1f168f4d3ac7be64d839d64407e9f51935c934bc7d167b52c442e026d5cd49fc62231388a3c045efaa62e98b79c50a4f405e67f18975533940eae7da2b6563fc3e22d50e570b2b396f2ba67da6cf95af96d8bcfe748130e3c27f68c5bcc6f38a54e09ebfed712b91be43e33a6472f5be55104b1a574187c44ff038c72cb37d9ca65068f0b179b5142e3d578c5a9d23d03f96556f73824a733a4ea70afaad66445991384f55e037caed9657396a350bdf0c629948adb29ce9665851187b098a4e116d088f5f43d5687e68279a36b9455e265f58b3e975fd94b7a7859b4f6bb1789c451eeb4cba4ca3a8b8631e99542314d2f12b98d227f7c82506997387cdb03ffedd5eb7fa87738e98eaaa57299e3acfd5146de617134bcaa9c9ac791eeb3d7b5698defef93ee070f21796d08f3c22d421cf1d1b5443c9b46740e3d0b98a2832e22ca478885a28f9068a0922cd0b8f3516f5935b5ed17938beaf18bcc3e8a651d5f618bfbda4d45277587b0384eda0f4c45ffe2be0747888121)
(pk 8 28 0x1b5969a6d57925c54393eb3a72c9c92d123e648b74ce6c33a84f1e274dc7d3cf4ff6995c75d3136bcaa548d862b6e2573dbacbe45532917147962bcb2cdb5605b9cf96675e5a693e8d776c46e429cf1cbf076fb1afa23529a2a7b9f390b5da8442ffa963e30e7c3fe691685d9f2991b7aacd408d4aa2cfbaeffbada25705b4919ca64be8a11af9a3f4d2a8a0e71bfe0aa404f39af53d059dcc3e9917f4af9a354dc69f55c7b290235aa14dcf2e07fb)))))
(br 192
(pk 8 31 0xff793db2c7b27149ea073f8d4bd4e5305ba7ac0ba9c147bf535145ee705e6ca645724da9facca9709d5e1f25d7e5fbc75c41218be89ce5d64a8794f46cbf3daeccaa58289c38c50ba9dd6723d40f3ca76452f8f5039b4ea36f38df9209f67e982fb22f22c794b2e0c831fdbc8ddca161e4e385c0de9068b2bb94f6cf293a45cd9706cfa32d938e62188f863144bcd9977637f394d34e47f81c1fa5903f582e1f73949e9945998aea1614f99062f8b15619487d77668ae70eb1e3d29df99e0f9e8b9361b02e81f9225f647f81c1e5954ba1cd9149e9549d767b0c94cbd18a67cdfaec1534de696eb329c8f4a7e749)
(br 120
(pk 7 17 0xb0bb7a2f3e5973e570bd1e2c76f065f2c2ccbaf41c51bdf74e7dba669bd5398ed685c36de16e90dd96db0fbe95c65fa62e835683e42228bd2cca5394c17fa2f39419e95e4679908abd4e57131d068a10e58bc33d61e9f436bfe7)
(br 96
(pk 9 25 0x3a53e4f8c57ecb351e82b34bf188f457fd8c67fe9f72c9ade3700c4ff49d3d6371ea361f89eaab3f4c59f4e5df46e2e3a4eb1bfd3a4aaa9f47e1729a6cc71e8870847c50fae7d4ecfeeb05fd8255e1f0c98ec994c364d0c67e0e07d36ba726d299ed0f6f70aa89e5bc7e578a0ddd617520b9167d3b7d0b3d948ff09e7a8d89c1b90bac4070d8842c9455d25e1798efbd917ed91b8df75d6fa4552722f0bcf4179cd68f45e0305e6b64febabd4e53e4fe597dce0bb794ca4a1d1e2f4d57c5697d3175ae99576727f40e3d3edd2f1c9dcfa0e153efd8b9f6872870da3cc74523d4e53359b1a85e6b6483e242c7aeb5d89d74e37d29b1a9dae21b3c705c4ec9833d26386f193a9d255b25e40718cc738cf6f52ba9c3e0959bed96d95227e2afc0dbc722f4f3a3)
(pk 9 28 0x748a665bd9b4123145479cabc7a0dcf915fcd774909d25e8320eaf024d1193fbacda74c65d350773a96eb5d38e17154dacfda281ecc3ace9d7acc943a79241caf1980e78e68af8daeb3cc947abf4559abfecf4da26b9d35443117453cf9c19b33ee6c09a1cecb9e68f57a76fb0d89ffb8d8312146c03efa637e52f3fb3834d9062ee74d759b2e71d4b5d06c7ad128781c75b44650385cf6c99f9e206d51236423a62a5e5e43265373c782432bf0f4a92ec9037a2b33c73d8f1c33f606d491e6d8300cb7f8c9fd1e5217e93ec83cff593ed10c9785483da2251d4bcc9a0c12fb25ca7077a2b88955146fa42f5f1079faf59fa60bd43c7843a280eb37db5228327a3e7593ff68f7c8f4f6748b8a47c9b8ae7064bc2f6a7989c624f8b9c8f43e5f27dbca66ae72be2fa60cc19d3de823af1ec5e7d4b37a4e1d5ce53d5eba1f94c54ec10ed4f346cbc2f3d14a993edb179abf95f039bd094de74d7379995752079f6d9fd3b31d9))))))))
(br 207
(br 72
(br 174
(br 143
(pk 8 24 0x1ab84517289faefb7fae3d93d713bf5be20a28b977c8e692feecfe23c197d5e1f0e89e693447aa7f2f0945e6a663ba91a98e2a4b8eb6cad0fa1e17fd6b9ae8f315f8670667b657c47af23cb753e62f81bafc1add8d7983ee1523da498de555b32cc146252f4d1e2a1906f9e26598eea55d1883bb16f7ea119cad3630ab5d9e7719cc4cbf53471c29567c3b71106b7bf2faa9dd49349ccf2f17)
(br 139
(pk 8 26 0xfe06bda326cb73fdbfda82e687c628dbefa3d8b88dfc3f06f8623af1fcfadf310fcd17cfe1a8db6311f2e4d3fdcc3511ab658cae33ae6a10fd537cdfc5abab796d801dec627ae65fe1328be239f72e6946caef35cd6edf0fb93d3cfe737e1b1bfafdae9b1fe687d54ca8e2f9fc08715bae61f0b72e0238f7e9f7d46eec160866d76158f79ed435b3f35c43e159f291a8fce42b9c4d51862570bb7c3fcb80698f49cdf83fb98e43f6fa383e7f2323d52fc0c78d6dc4f3172aa97c243b975f918d594bf96a8415463e3a8548c3acd9f1cb86b7f849f56936ec098fa7dc97e8e6fb5cdf2a890fd548e3a9780fa6355d96ebb508cedb3fa36e7539dd12172f394fb685e6d27)
(pk 9 30 0xbc660bdec4eb31f8e9189404b698863e673c3ce781c313d9943f4b475d67f5db9d5cab360fc09556ebf1eaec054256a1e6513bac3f496ae5cd20f8bdc9543755eb36db46d2f07e54c5b0386b84629b20d767a718064f1c43d33003f8994ad1d3c710d466f80da5755b8eb4b1869c681caef8aea188b7317b46bb13c7a7236be25e178fcbabe201e5695ea86336d4bf5d8f462a4eb3917948137cefd0f40acc4fed68f4420b4dfd12d54b7a11fd5a276a0bba948fe04d29f0a6d8c6aad6a9d7532856695bbac74e576490fa7ebc638c56e02bf5f7a8656d8cce7e9bef883f96979715f8c83f1f3e22c83d24044912d535c4a0959b9de73653aabd30b5d4046772efa8c5d555730c97acde6255f2a9b57f038f55e8e26d756d87d7105fc4c4dfc6b975d86373138339886bac049b7f57919753a569f4270388d1c53bf9b614044e1681d5e3f19eb71ff3cd)))
(br 216
(br 166
(pk 8 27 0x45189fc754ebb0107f2cc9bccae521fa7dce45176f983d70104a7d54df5fe31634e3296d87e456a13f2c8ede2eda9c80a0dea330b6da9dce4731c3c89dad018ebad2449ab3e4f4356f20c1710b6c1af95fcb0fca88f0388ae110b6c1a7f6f55aa9b5e6a74780ce475ad2f82b2ca54ecc3f2995a8da071d1c5079b7961e53e0dcf5ad32fe542691382eecbb288d5bc03aa1f0111c1a331d29b90f548741f8f8bfd)
(pk 8 31 0xeb159e9ad6a873bbe44b25d069b73809d64a56807e87d19277b179cb24770b65895a22a9b1799756d695acf50be8348f72e75b80668f819659dc4b7c9385063155655b6a9de62aaf2fb9c8a79989b587349ae4fab70a7d0f8af154c9a57cb15c1ffd65f5cf9148b7533c06694badfc0f996567c7dcb3780cae6531579b4a41f94c50aafb9cba8e3fd578c6568b0839886e56859ed5515f67f8fc90292c839aff4fe9b0188575051d66895d62e27e694c9fcb0649cfe03759d194ab0995c7d1c1638eca41cbc3f2b5f27b1fc96093901579b5d6a16a3f8173e3e2f3518ed88e7f738831bcd0c40867f613b57994c0e037aa1f13d3617b90119fd7abe4be9a1b194c2e3e623a558a13b52394e3954d5dfc4781c05908fa93d))
(br 204
(pk 8 32 0x1078a4eab73b9588c34bb2585ae99c77c9c85c16bacd1d3d920b4d3d6b4ad0f5342fe81f8ae734858e2e5d342e084ae059e625571c1772ef8aec66167246f3258636997c195307ebc17c92b474f6540e478f6dc81e849a313a0a23d951c1fdb09dec12bd9971efb0fccb7d5379b3c83af1ef7c74fae4aacf1df53e899f6dc021f552f11e62cb5b8b9f43e332fabce433565b9cabc74510c92c17e703a9c58d7387e3a2f342f3d39e070b0bcab1f20f1e1f859c71eb24762cf8271f6d079249c70642d6989d423a13418bc51394d450be0ee79f1e9b42edbeb)
(br 210
(br 166
(pk 8 38 0x13eab9683d0f46cf1c7136c9e6dcf85d9efb31dcbb7aede6bab0c064ba31a8b2b977be1f8ccbb520ad2449b733ca79ccb81c7a86812af5847060249153a353d32eac23cb470cc8eda0b9a84f0c518ccad34aaa7f2c6a065b93862a4db01e79c0e0b9d28479064d2abd675dd8f6d118d58dfce3d36c068e14f0d55189ec59d607e861d98c403d9661c7c18f5ea3aab7dbcc3f2383f068e91d56f51eaec3e1e5d69200a4ab94c5)
(pk 9 25 0x3a07e28eb5afefb04246d6a8b4f66d65be939aa03bd3ce399212caa8c3efe3b89c5e9b18c505c8cbc8420637dfca8316513bd8af563d8b0feee763c1f568d44ff21fe2d0816574d0fe29a48c54a43efa2f1907c28b29887c977aaacaee74d0b1d7d87e1d3fa78ae63306f7c17163c3137be87c643798a9025395f6c465d668088d1404f6de16065360e4b00bb87e18e48ea6599b9d56189b76e7b46d9e3355709b625a3fa3e9151aee3df2db5e2328645e46f7f73b6cf65e23d963a46faacadd2a113a07954bc97d5e2e456d9f00df403e66d3ff5817bf8fb94f6f4f38e12c574b2c741fb375a3831f8e388961e4d501dcbbe5155404aa4e9f3f9e87aaa50f59e6d4623a18a355809731f87a8e53bf8be134ce588c62ba808f548d56e2a9b72e46b88e8087f9e07))
(pk 7 38 0xf4c80e06dbb16a360d2f2f8bd7e4a66fe4becbff31c816f15eac0681259f23f37c0407f472ad6f23795c7dca72d088425b29438f237b636d8f6135f9a56e6a28b6c15f49c74dfeb2acf45e298ebac7afa53caf4e37a2a38f6271e9a8b832f39a139ec2e4757baf2cbfe7)))))
(br 63
(br 156
(br 92
(pk 7 19 0x16de72db1e863be9f1d0fbec8e538662e07298de260b4b862778a06f363a0a1f23b9c5c3d525d9bf2c220dcf4471f2be7d969927c6cb8e8b9c91c7ab365c787bf257bb98b44c314b46faf0b23fda0b86c16754d9dca7990f624af090e91d75634ee0daa8f50f47bcf5a6f89d0e10f2bbe043918b2db1bd82c154fd)
(br 82
(pk 7 23 0x2fda731bfd19cc727c557f1e53ce553196ab9f1dbb2f996f637b505238e59f023bc52edb73672a6d14d5c82ea4477d166fa2becd067fa03e67fa6c736af31c47d12f94a29e9b40216579050fdb663abd7632f2a7ca53607)
(br 62
(pk 7 30 0x7d1ee34fed6a25be639b1bbb9d361d3021f0f6363bd095ff278e3fc779687a21c1731c0535c64b4243dc91df4425e3eac011f991aa660718f3e648f514eed75d5d2319c63e9e849e387ba25d65a915eac5d3d45329fc06bc3d11312ed5e2e79aab9c94129de3e64cb2bdac0f01c264f8a281c7ae40f7e94d13ca9b0f9562ee91d417f314f455e4dc52eabe69ce265307)
(pk 9 26 0x39cbf1172829ec121f80aace7e8c5361f40e9a0f95e2847353d98ecb4cc0eaf2694a2ae810b803698f87932c9c024b0e91efc65df9b647ed083b07e6dcefa8f162dfe44b381c6a6231a283c8be4934aa2cd4a5151e7a0f8e540f09fd3ee5881e4e6d73a6abd03cf85b9e4f9cdb6ae5210f91f7e479d239c8f533f463086bcfa21c23ef9c8123c27349b1410e5abd48fa3e220abaaed14043dbf328b04b5fe495c6659fd0ed1259c78e33d618ea1ef393c2138ef95f87d03b9c27b923a65968af6299132b6cf62738e65df99221c3ee9558f6e7e8e79c188f214fbf273c0e37c6f349b8a4d9cb94e3b7940e5d3223a6fa3ba44e9a74c529026f94a64f41f6f9d2a52d5c47544a6a2d7c1c2a721f8372371edeaa6d1eaaca78cd146f27abc4ba6dceba8b9d24795cb3d85cf87527e364db34d831b310e14e42757caa9bcbe314d9953e87b7d1281e87083efeb4d68b53a2cb49a3140e8d9ed144fa1f3f4c71c167a4701453f84c2e7d1e8f8c41b87c8ee5db0f7e5039c88f27ef940e42f69f77))))
(br 216
(br 102
(pk 7 19 0x1991474d43c4eaf41afd668a1513cb35f3ee68891c5ede3140e5f85b68da5dc19d2eaa43f0f754bbbab7509e79675d78ea68740afce422da0e81470087ed723a6555bfe8c9a2a7d566f57)
(br 92
(pk 8 27 0x23c5506a4397d36e74d12fe610bd846e98ff0541ca6131c87eba3d2f0be85f66fcf93f142ff927c9c9f81c471fefb73a2bb8c926d2eaa332984fe8fa8e037514cff178447e113fb507fec02179ef99e7ce81ccb37a907cfb3d8b2d1347c7abaa1eb8aa8cc8f3fa9e5f7db9ca44ecb00a985e8e0fd0f8a29e673df6386303cc84edf23dbe71c886334022c28aacf82c7c3379bed34bca4a62909c9628e503abcfe8e11d78bda83b6cfe1f299e9d3)
(br 82
(pk 8 27 0x1beeb7292e31a0e7b6d9956e3a6a0f8ba6ce48e23dbe282c4b34af521514e3f2c4fa66297816bf2be291ce63cbfc909dbc5f257afc854265afd3f074b5d24ba6d36dfe3967dd62f09c13142e74c02bf129485a6d7c3946fe9ec2e4bf985e728d337d4d4b41c3e7185fe93f5453f55b9a202475ce68338b25bbf5e17b52ac50f26a49f5f3d29d1e1717b693e79810ed2d6357174a6d6eaa6bb687ebb1e95d34a607)
(br 62
(pk 8 29 0x75477a896842df2ab0342a7c3f286bc9a4b07c093664a18a7391d5cd6895f4420fd8e131702f163c0cc8add4b3c98d3049c98d55bb8790132abc637cb523d5e28b4880b8e0ba28087c8f22d4f8944b271e6336fa24e3fa8db9cfe799794bd4a6c93d2366bc7a2575569b326a10fc378dcf131cee1d7249f130ea4b0481f9a6ab6a339a87f304a3613459691413969dc62f4d2e4b5f5e388f0279978c4be1e494f347d788f3cc5cea1125453a6290f4cfa24f85e648f31ca6474d41ef4d1b17a2b4426c94b7db01c55fd352385653cd798fe4a72c6c17e927c7ed11a91e5a23fc9f44c2bbe8bb0da2969c8f93e9b8a7591c3f7ca3ebc25df63d34443e453d02e71b4bbe61f894998f328263e65cf8a7752f1d796a60e1f7955deaaf55bcd966a1fa688607)
(br 52
(pk 9 29 0x66023e80a285dd3d068d943a648e8df2e25d667f8df3e38e4e1fe264c99df84adb258ea509f223a5c83fb4e6a6f738049475c93794cda136dd98ff2fc9c664b7e894ae207c6dce2f7a7b0c75278f9138ffbfd10277e2aeb4d391d45fed0a78ce64dae731a2112d07be89e914366019912d58eb50dff98d414f1b8a98be6cd56333917aa94c3e17c58f0d489c77c87d553e277591c3a9994ded36bcd323f02de7f4aeaabf19aadc2e73923dab25145e3a94bd472a67a108041b9c7fa5f1fef69b2f6ff0842e8a277ccd00c073a47d2d41a7c4b46ebcdf6b8431b1ea5a993a60091177edf84f9f327398bc45131f0cdcf1e4b55c472f9aa2a6c2ee74f8bd352e4b49473e4bc723ceaab2a27db31d6bc13e917d671b23c2e4b48a6d5fe64f8eaf975a2a6d3405062f156f9d325ab3014522a93d2cf44bf0fc9a54d51b37d5c5f95fea9ee77c9857a46a975582f7d02473307d7f2d03f2f8a11c0b9d356edb3d0a84a5e9b43d7cdb3307)
(pk 7 21 0x8e238c47c1f028aeb009d07c67e272bcda3a311395f6c5fb3830985d3e8f14c84fdf11f9c54e75735bf5b77e0b88808c45ee908c1d14ae5f99b51f42f7e69e836b89e8925cdf55af8cc626d57fa78e91336af1193ad3e949c8e228df92eaf1d319db6d746d0717b97cc5f198676d5787e52f381c459f5dafc9bdb258c77c88b25e675))))))
(br 204
(pk 8 21 0x36d03f585e8e4f2e3b254b0f2ba1712c3e31324621f03421c7a10a018f1e88f9e4caeb5d64a7c4b8a50a99140414532f391d79b6dd623a288e8aa600f52b7579e9f668053ebe015581c2f6dfb1148f353e16129795ff64cc0e5d54c250bb7a1e128fc55bba07189b55c4bf383db70bfac266fcd29e161d6a82ccd5e6d07975a385ea64d5d555740fd0d81f4709c0a6adcfa7aaa37c51562374da1f9782c1c5be28572cfb367c1d9aaa1f9b4a4becb68a298855df36fd5719)
(br 174
(br 228
(pk 8 29 0x2f1359f594204db7a7e678e37a6b2ebcdb313e3d2c52fe07d43e9b6315e3264dffa7812b36d11c03f5dc2fecc6e9a56bafe397e0ebb0b056cd55767f0200d2cad216732cc94b3f33d378e5f85ff4fccda7f31e5a798497ea1132867c132f2a2ee1fc8746dfe3f96ff3107f1e35af73a36f336cf656b8e770f97c7b9f0a12fb7f851a9fc75f51c7b25d91ec2c053e01a110a9623809fc423e68978421f509b4f3e71893cdd46ddf773a62ccc404218d9ecbe7dbf07e3217a9738d8c94da2b5b6a1f309fa2150cd784f179e9fd12b9d01e3e789f4621735509bc79a37f4db1e27b9ca55c9a53cb76a1995cdb3c4ad39c5e310fabf7ca75f72e5b9291e57aa1b)
(pk 8 24 0x9d42fa25aebcca42e086eb8e36c6cca167b6d91fe982eaf1ea699506168f9f096f4e0391b2515dbfa21ab6abc240940f0ccbcaf179755d02b70fd547a578b9ff6437cb1b794fb2dca3a293d3117cca56badd2a137de997efc3e9f1a979ae6a662f8107f5e75ba455ce1f0140e2f7f36821fa7d9a9b4fb5cfa07ccfaa42a659284b069a53cf3091bd8e799d40ada2f292cdbe3f3d3d92b8c813bf7dbf6594a0774ab2b0ec7a195a98fa60dccc31773adfc83b6943bd3f328417e75e06ebf3f89825d680ea11eabc2c04a503cdf3bb9cdac71b42cff3e3bb9d36cb6bb241ba3613fa4b948ea099286c8391c137f2f8ea6d2f07a621efd0fdce59f9862263a804bcffb232f2d))
(br 210
(br 84
(pk 8 21 0x4754764f4259f52d544eeb7a7ba40d9674303943a07f4c25a99ec471e8c8322f6d36dad1f09534d629ea318a94d963118f3e5f0b4537df8d42c745e0e98cf87c4e4f9e91ca6558a7d3320f4e4d3e9885c8eca41d7e474578e74b687aeee78f05cd4aada8a1974a071ebafec2a52eb1d4d1a92efe4f9787c839cfd67a25df4de6bb24fa28e9fdec7b2981c72dcca78d77cfb34975395c660c8b5d5ea7daabf26d7e4ba1f1416be525d5c2745770a99881)
(pk 9 28 0x456185a7c548ed94d0b93fea0d5517884f9bb27f6c034b297d66c9e936029a3d178969f40efe5f976d56e47207e719bea6d348d9e8bca17d12add347ca1a5b6c3deb2963d1723654464ded19f9e212cd91eba5fc3dc90ca070f86cf940e7f1e9494c196f239a9369678e4fb694b1bd35fd969f453107657b6fe9b766d6832fe53f39cec72f8d408263e53bf0f4d8d3e70afc084c16aed6e319f7038e3dd45e43d56b6c6213aebb9f68a5319bcd96e9098c43640ebf7f15a7f57ec83c92c6d3ec9c81e0e21453f91d9481dd74b15a5f8175b954b32a07179bf341b5591e8465cbf009c714be9efd87a620fec9f55a3a87bf27dd0808e9ab7923a6d9b6dd6af46df7e98fb759ea7894f739e3a84621b32a966c92c31332fdb425bf87a7f189b596eb2fe2cfbd3cafe9136bc7f03e62cde9df899342679eca0ca6073ecfa1e84ef9fcdad71d4a46637899bec7239ae3f3cf6427ae2ae7d4d1bc08943f2b9b50394f79d98cf45b2d))
(pk 9 32 0xc9891d74c32e41efc19a59fccadb2b53ea882481e8d8bc57ea5997ec197213b8211fd9968a66fa3936d5ce9a55fa296c6d109b2d2f29a2948125a36465e9c75f2570c988d9fa53067f3d1b2838ebb2b7a6a5b6cee47545f71e2588ade5b6f4f06c8e3aa3d3556b7f8bdca9b11ddfede38de57057d065abac8e38f7e262367a1eecb844b1704c96c194c0e2fc7a1974f9a789681c3d1f207bccdf0cb97cb51e78e179e23ebad368a71dce02fb0c42632529b2d3b8bc4b0f85e847d817b07e6a4db1c74fb4e3aa1e8dacc6de7064a6546aee2fb65ce9705c3df9f4c4757066038337efb228c4fe275f91c776f07fe99079e8626fdf9514cc629beec8d534da639bd76326c836fb5f9b4669773c79927f4523b9dd62f650657e1f45a109d7e7253dd6d9558cdce5fb51c85229eb5a4d92ebe9a7f23915f48e2f5339516846b8c8d63d75394bc6f8a0a52f52f8f42c83cd31024d3695cad3d949ddb28db9e07990fe72b163a4718dd6c95f8d8c08e9e7d6500ef21eab465d424f92c477b25b03a78be43e19af))))))
(br 54
(br 156
(pk 8 27 0xcb3ec2529379b6038c48d5471d94591c74fe12c527b14529f81cee4b3fa2a6c97155d3c21d43a5a4904b79207a7940ef1c9fbf09fa5b64512c06f60aeca28c53610e496f2e9648962e3ec5949ed1e8a25b25d2de2287d9130f86f2f89596379505f0c47b66d73826e4db9a3631b855fc8e3e0b4f61ef5c75738d7ab0995a0a7b5d1d5c59647173f88f15871e157385cf67f4d925f7ca38e07dc736a039b2e5f18de7e0b5bd175c9875ecc7689cdf874fa6270383e31051d52453d838133de597cfad5927724817cb5bb6cd5f271d56ba620a7f40e9b7382fb2988b3923e6831eea5f18ce543abc7c1f25799b534fe0bc7c5207658e9c87905139fd36496f2e912f942bc53d21)
(br 216
(br 102
(pk 5 19 0x2fd355e2aa5b797edafa7f05cf8c7532bc7d039ae3f2298a3c6f2f094f41345573ea9)
(br 92
(pk 6 18 0xfa3d038e84a7a138993e3f7d87a27fa45530bf3de6e7ba273da3df26541c631d5d5ea6f65a0752cfe2f5247)
(pk 9 33 0xfe7c49b492e754432e4b8255e25d360f6cc7529a2afcde6d12b9c1f86f5cae1ee89f54913f2612abfa436c628baede445a3fcbf4fecc754f94f2973a24555e258960cb30917fa629f5cc994894f1dce6d2b94f20ea271ae2e90a8ec3f0492e265f84c4e64c54a65f35cf475365cf1ca7a874f8bd2d5c4b3368bd711544e7949123f2bb9c12e940f35be646caee763b50ddf2656daedd27b139b55e2a3a1feae7cc77a9c8594826de3e8b9e94cf54fba4e55e3d8a1edf82e8e17a7f9c13b341c787a06c5d15d247df91c12b317f1e3d299093e4b06ebf0327ebd345f830d73dfb4384dd7739eba524536387d35cf8f6d9ec5426e92f80e352039e9c8eb2df264792ca6eb4d2387c5d8f83a2957510983ea5ce96825dc09f668d9079f79fa6db27e697e8ea593fd64fbfabc29b373a0cf724523920e3e6af1c8ea5b6dd6290ba2df8de53e6295f1b73f5e7c99e9b4164553d6eab1dda99ec98ef960be492e6d79afc8a9b5fcb44fbbaf97e1f2a0c71668cf1fa9d275c9f4d2917895e66d05351d36face413d3f61ed3e3d5da6d37ee07)))
(br 186
(pk 8 26 0x64fa264746c253d25aa503afca587cfe6a57311f632e538995c16a45ebfb7f84f297591d14a62f0fd03afcae17c6c32807738fa32776d04d7e528a6384f193bcf1032e471b8bd17cc9692dfb78e15a7a3139658e9954b7c9fc8e9a9f75a287ebc78f1e75bd8f84c63729aaa995963a81c8e7f7581b188f62afdce7d0b52188c9ec55b2268fb9c325e2287c7a526a475febaafd84e4fcd43dce2a9681b21351d54b049fd66eb40ebf78f9e18b65c2f3407679d31977daabad4b3c72f1085953c5e994b32bd36c8dcad3d84c7b1f12c7bbf648b8be1d31e89c65dd67f5fa2a7892d6f368af23252e783)
(br 210
(pk 9 33 0x7d658ea29c7552f147bd306b2503c18efc97e32f30fcf32a9b211ffadce25a691c2e3d3ba960d901d5a7b1c77583d383f964894ae1f85dd681c5f13799e390b6dcefbbf12c5f988c8f421d1b7f91e3dd91fcbc1941c9afed905a0cbeda3680eeb9f17e4247451e8f87ddb1d501d3efb1546cad5db9d5f7e258627af323a68e8b485ce776cb794d3631f0f279b29b7d6a5817e64e59aa94b648e81c3f2bbcdfc77296b8f4eccef06da5fb2d4c3d2f07b0655274d8bceec9189943d138fc5968de759efe82c8da9dcc71ee3c1975280e2f4512ceb5697fce450da6d3412e7dfc8e1efec5db229453d04d03d2c258f5f42d157e620bd19abad4b3fed93e1317a28642ee723bd44b0bc9d943849c84fb7e3d12cad52c8e1ec0e171f1d6b746316d9fc179f23a0705c8f34d7e51e8779b146bb7cd8cafa9f23dfdd64727c647a5e3ad1afceea4f33d3bfe783e797e6f2b8aec7599ddad0989656a685eca59b85062a130f29a63ba59e77329882f6d4b3edf5d7925fd39f62e0d8ca3e29a38192752cd5061fa9df2af1794d32b25b6176b484270fa294cf4f3e749)
(pk 6 25 0xaf8a2a031d4fba5ca131c72707c85ad538b309beb2dbc896210fa7dbe0d348e1f77ef62e14e7d5a13ed8366b42683578c5954b2ffacfa313d07b14bcf3e7)))))
(br 92
(pk 7 18 0x1f519fc7260dc5d4a993d35658ff40e06c4d14167d5d7ca96b73d450b94d96a43d17a07471ec2e9931cd3c4f03626f4f41b24d5147f92c7de4b789717b3de6fa3fcde63b251b2246d9e52f3e7)
(br 82
(pk 8 29 0xa4623ebdbf3453d2854a7ae6abaf199f45cf94e215f07eecaf3a7b1ec1f02a59948ea603faf5e9f0ec618fab8ec559bcc3287f2c2d49754a1fdb07d154a197599bc44280ef352c048b072906f24a57211e788ea65eeb1d37c998ea8a366c62f233a7c4fbe23a994f6e29cf24d1bacd1ea51f27e64d8aeba79449a4a6ab355b8e3d10111d5fa52956668d8ff59cc9f4abbe63bd45347572a8a7cf7aacd328d91de9fbe2e05c5b8454dfaabb5baad34e5ea893501af37d7cdf8a6f5735507e29c6535ba93d00517ba3a52e3be51576db52df4e54ada293d858a4083e7a7a7db99754174b195bdeb27db607009ab2d35be2f455d1385c23c0eba27afa1)
(br 62
(br 222
(pk 8 29 0x5ea70511944a73a7de523d5e336a5336aa8922f57a3a295e6ddf37b9c69017d479128dbeae7d0f51a939c4d7f8569a46ac6474db0cc989c971d01aeafa6f32d49c6a72acccbee774cc8ab9981cf9396846c6c7a79010531b327271932e5e1315d48af864d579aef971968ae526de911cf503b9d56c70fe9f574d1fe9c4ec36894b9df4da3e1e391d143cabfccf3968e983fd27d5279d59a8f1f9cf36d4c8af31321d5ff427c517996a5ce4733ee267e199fbf1e478087a8e8a9a6d37899fa6d6ae71137f4478fe6d3c1711d19b51556258d3e0f1e9d43569f03eb9e696b4478e923a8bcaf8a6c623523cd25bc4b9254e5e43a99c3df4f759bfce13c9)
(br 212
(pk 8 24 0x119482653962f29a29516fbccc4d46fb53901455ccc73fb79b5f536c87c682809f5bf345e8a67a7885d7129e572b690e723795cbc9360225bf83700d7989755e3e7ad446af554457c07463aa2956fe73131e292294d5ce556058fb69ea1471dbc23f42afa4d35e2395b50519c8c964795e71c5c4b2baa213368243ee3ba83ef33ff384649570115fa4438df637cdce572a9ca931a5ef53f94c92a88252d453d0eaa884fdf1887f24ba3d579fd34626d550f9aaa25781c6cac4ba334c7a18ce95c5e6355f9e6bb68a443bd426aadf37ee20876354f08c5d44fb2d2a2133fb3dd66d4b4f1d0394b5c2427f962f24bd555515c59ccae137194871d43ef3c9a7)
(pk 9 29 0xdf9f3518cfe71abe3c7552cda470985c35d10b8ea494b426e90a2e4b755466d2ec622c329c4ff566786e968ff29329b4bc882e21c0f23e8cbecaeebd3c4b11ff489f6961b808e79df27f2323bacae69e532ea9179e95114bad554e69ea895c665f33ee9b4c69480aa25e634ea637cc535e054f95c5c03564421c3cd089f0ddbcc072bc96230b299bee21e8487a2356f911699e33f010f43aef2134517be6e8e9391355750994ae6bb509b4ca44751431d2808cf33a94da3a938793e76f94a2f01299b43ca2b908737a568248f38cf58d0870f5ca6723d9422da2f54463ba5df90e3ba53098c44b73ba4da55468fa585e6982dcaab05a1e4262f139185c8f12d9480e3d02b9a28ebe67c5d9f363c95e21573e115695615421bb7a475295df26b8485fd66592c2b2b46a5c9cc03c8f71579fceb0ff13178c77323ca70cbaa55cc4e53293f9e843c071f6038bc26b8a9f242b949e38ff1e6d31be669ee91ab1c113d56c071c987b2d1bd35148e2f256fa8c647974f5146319f97443879fd29659b5752bba4f1e03c4aa247ccbe43d3f826bd93be3ae388e5ce28f862ba69e7f55368d3e6416733e72d0976dfea887e07)))
(pk 9 23 0xf84e339e995d653a0fe9e13bc73d9fce9314fb7be93f0991c12a891efe3308549e9ebe3102dbea884a55129f4eab25c5efa57c791b31e9118d8cc576474f80ab9136847fa9f1e875469a8335118b81c01c0f321fc3eda40ee79c8f229e9c7748bc9ecfe3123647e7abd2d1395e672214c0f43e65d3d543633129f5a1d7cc894d14211f2384c5e5ce9215cbe6d57948dbce45e671d142e7f8e3a68aefa7a53379fce4f68a133cc83fd3e07194048a3e6201b69d22e1d40eaf2bb9d15f217a12bcff08a079fa507a17f69507351792f9fc83989ed14851e13e59bc33a907db48e3fc7bbe80eaaf33f9b1aa237898a0f06160ae53d9ab9c217d6f14497f4f478aee77d0b1e82f08751c463e10811fe1d05017d526d220dd54a54ea1c3e034198e8d9fc62260893858ea28797c9ec5e462108f81f230711b284fd6195f21f2133b6c8e3fdc704396faf3557587cbe8a7b3f8bede6d14bf4f329fc3e6299678ff17b3)))))))
(br 216
(br 63
(br 102
(pk 8 31 0x472285add4b5db7b2c4474fefb7981a3b34146f9f1bc45563338d4b3fb7905310a84f7e12c1aac669daa91c08f503934623aacc544f41ef9f316e505d541d51509c699099ed06fb08c7abcdabf010f52d4704a05bef3052fd1c896d65add55bfe84462319fcca1f40e6d13d71015d5ea729f239bd5c7218cb417d63f3e8c4e4becb4552129e7349ade227f0957c5fab20f45333aca72c6f8cc89bcad7d7da29ed1c316d2f)
(br 92
(pk 9 27 0x31013fb6d42e705a3c5311ff695f6deec039fd3b07f167cbe22c7d58fa8b1f967d9afa1fa36330994a960ee56275baa805ece7ba016cf94b795d83cc03aec396f18a3d961297aee287f9c262e759b6d551b52ad35da10c74b1cf3efe1639e2ffc7c07e6216654512dcadcebb55528e3fcc7b50060d1e7d37c6eab4a011faac9f4d363160b6cac2997ca4df9302c3f04d2b6cca311285fa53a7d59829b1fc4b2774b1bd814bdff2f5d7fc635d475556594f19997f456b90ceac18b246ee72585f2d0ab78e3d79be3ffccf3776a014b4db9a1b8364e3537c7e37d28989b4e3953b7895ce1ffa78e54c88cba75d43d546665d29ab9de61fc0e14d0652aefd65a6abc2c0fdfcbc2f29d589fc0e45768a8e4d0dfee5478856314d0105aec763bf5ea2f05999caac16be472ad4c5d1fe023c856a5b84143ea8a1efb555294f990094e545e3f450096f4ed112f39fc53fd0fbe5ff13a96253f8ea2a91f1ce4ca6073d)
(br 72
(pk 9 31 0x6f9884b3f8087cf629e07d1ea792c6bbec9312a3e955d49b6b7eaa8d80237cd2abe18bce0737cbf3173a37145e3fa9368cce5455d403dea0a9f5ba99142df5e9e81d34ca2f4fe58a6fa1f0b739dd34ca028e0dbac3da38f69bfa19f280414c46f0111b886fbf5b8c4e8de5ec7c0a3ddf97e7c9b2fae25e3dafc5ea67d37a926e68c5b663106c12de5345e333bc57211010575be4668f11e44bca46f9f1b4de024735fa11c6efa28b5c1b8bb5a758b5519936d4141bb9e2949f52e0bb6df8054d038fc18bbbccd5d61bf7c2d55962aa89b47525d3b758db4e8791c471f221f9494c1f8a7494ca7ec9f0bbafe8a53607af13e658f13abc3e5f01453e8fc1f6d07e6c7d1f9a530bd1dd635759c91bcb1ca9aea6d23a2dfa07ab1b7545bfee5dc222556a0b9b39755bf3cd734dbe5ffd74c808bc0d05cd98fd0c5c65b8f823f60cab720945863e6fb57cd0176ff57e7fea8c5079caac3eb88099937d4749b17a384abf13a7c2cef1405315f03f7272a3bd55ebf11d5c9f8af35307d3efe23c0e08a9dbcbe6dc1fbb053f8e9c683a0dff29a93d)
(br 62
(pk 9 32 0x7757aea2b7923eec9f1f9965e0b025f2de6dce73b923c054cfb343bc53ed58ae05ce3fe971f8ab9fbb2eaa601723e3840896e5671c5ebb13b575865578fa395e9d95df69b35a7405d60a6a5323848f1c1bc6c46e3d2d534f91ebb759997c9685ddc1fcd91ec6f38c6ef94858107d574a04d8f9209cd0a40d791b0923c57bbae8b4f15c4a7ae9e64de9a5ae944b7d0f2ac243f2bc3f44e48951b739c95ea407cc25c25562fd122128aa376f95e2ef8ee146c74d4339b4dd959a679917c9bf072e9787c042f73f4be47bd379a961798f32ff988a50bfa6c6b9abc2e5f55473ec8ee715d2f147cc55da9fd4116f8b1785c3719a64749b074513be43ef52fcf88e8ba21e4d0752c4eaab9835f2bb0faddd16bd4be9f5313f32fe18adcbe23a9a94fe6aaf19b8c5d13856aa0aa5c070fa0f2bc98efb010b9fdf2ff9c6838eb9ca6a4f47d53a95c8c56ef565aacd5343f79abe07)
(br 52
(br 222
(br 105
(pk 6 19 0x23d51277be62024f47fd55453694a76f6d99bfce3a91b18cd875153a646c4f1994f6fabde9e9db265a37bd515973e634bc2a8fe94d1d36ffd1)
(pk 9 27 0x9f7c88f9f0f34a472fe6cc91f75a6ba4df4f813a73f9311f3fed23ce9804f4a48f2f06a627a27c4c8a6b9ded0fafcda528a7d12bccbc3d1fe116818d8e517811109f48a5157ff72d02eebfa02533d91d344514a6bcbf1d7c9ce7a4da988e5e528f67dd64d87e9f8a4b668b737feb49a54b32695cb0ad797e2557aeae77d0bd1ca5ad4d020f79c555cafe90aba4f6152f6895eac7d0ba28f5b2e2f4d7d8eae7799b4669dba55e3a6993a745aaff1b64b6e5341e25c95d58d116afc47b31bf66d4a1d5c752fc9a7bf60ed43b255e4a1fe4cc97d95ca4f6897c9f9ba4535e14f244e0af31a9ebad7e5f2879a2f2a26eccaffb45f68042ee917a7cae44b7fba533a268b0c4ac6b5c75648bcbfa74b466178edceaf27819e4cb4e323699451f88b5a20f92b5cae8907ecc3b7b5d22618a7c9f2f02be955f948711afd1739e293e3ad7c7dd3c02e2a62d63c457e019f0f8751cbe1559a367bcb3ee6986e407917a1c04f47d3d969f457a41fc52fdb4a747f387a1ed3997f62f952371e479d5a2e90ea44bcfae7455297))
(br 192
(pk 7 24 0x1ae4e8f1aa69e829563d0f428b872fd3d4706fd68ee5d755c43e99635ea7b04da9497c471623cd8c42e18d58de9b46d32fb09c50ef49179c279497c26bab2c2face73dbf07d3455b62505d78ea83391e9102b36ab4d2973a9c52be7a1efb426e90f4c433558ea44f9832f)
(pk 9 24 0x969ea96db25af329aea71fd35379b49fa5329ed965d4f8f47bba89f7b724fdcc3d270e65bb77e5f8f578907f486f9f39452f97f966d32b7957fc9367cf9cd2fc7a2e09fe6174cba4da5355be4bc3e2cc74c7ce70c40d28748aeb6c3a9b3122e7451d5ed13be5a85557d25d37250f3473e6010aeb04de65e08e4a367b6ce5a37927fb11687b3f9198294d4adb7d06a5fb30bf94519e5ba41f7d3572ab3e8e952ac5cdbeb0e943b964a3604b35598df8affa37fe9e4c14e15ba5ae394b8a01524505d14f263e29c97c857d4e325a5e0bf994cf4bf0ddd21fd12112c598b9ed4b75826c9ba3d94c8e6a8a317245598a6620413343cff7f89e226d18aeb449650ee9096f975ae8c6658d46de63a80beda264d9dd3c4e689be05ce9d943cc8cd1b79bebecb3db32e7cb3130376f7d0b95bf14b4382bbe5319932be9b35a277e50ebc4df223abccc693c5ed1f4f02e3e29f3af25ad1528c44e69e896f22ae729e9f7a7ba4b3136f8cdf59cd3b12c19dfe110beb41711b30c665f2615af7c8440bec5e3fa1)))
(br 105
(pk 7 32 0xc934f27a076dba684c993f39b30483b8da24a78ccc76f94967ce3a659bc767306e637e5d22f18a7d03e88632d151b6bc72d9abfe8afba796743a5a45a57813f27529cf45f579b4a5ce53df266cb8bd2df69d33b40f)
(br 174
(pk 6 19 0x11cfa288fa9474d5d6e53ecf9353fe61b1bfa0775a7d563a8dca153664715054d357a7b794ed756ba7df4ad027497a078f4ee8f)
(br 82
(pk 8 27 0xdf360271c7fec7bd5964bab2b2f17ca5a5f529f404976b4beb77ab2c8f8a37a98395736a19f27d1557d238e14f2f15b6022c17658500b51dd1c4747bd5753842c09b566d6aac17961d17293511ca6b37c995e5757a9aba596ab2ba3ca4be6d8a6f91d96c7bf177ea7c042fac4b6fc47537b4ee6a5fc79b4a5c8e55601537c9785eb70d95b7e9d6652a6cf262d07951528dcb99788ea617c1cf8f1b37c5ee7e88f54aae314fd427b51c69f0fbd48e2e4b4a714f3d12a94e2e8938dea8b5e4fa2be41a1f051e4d48a49f72be7a7983da50550bd47437a70bc5601995d5072bd1cbe6f2dc3e2e8a392cebfa4db34014dd388f566a6cba5ae91e93eda1f95ca53607)
(pk 8 26 0x5e2139b7481b9c9ba7e5344b4ec3dafb33c728757237ce2382ff42d14deaa11c76ccf1e6c7df263a6749d4bf353c70575be4c752a81c1f0979b0de7931c7d3f44bcda1cc72918fce25d9616fa12738d9cb03cc83fcbf074f27f5ce3da1c4bb1cba7aba7766af40ef4f4d1d474ded6cb88d89b2481c26afe99691b9f09e49cbfe3f8552d74c94735758083f1459efa36fa0aa72faaca71722815d40255977e6d14b3259b6f3914620cefc6ee74ec75578545fd409b7915ab2d56db2706e572ccd596312f98e9946cda5725efc6de713e887501e51b462271997dd60233abc3e9f81c37f3bea9a10479b350141c976bdf8ea8da071eb9d35ca5f8b0bf988d9ea763a87a4f108c6ba8ce7f017b53e132f40f)))))))))
(br 72
(br 158
(pk 8 29 0x5883c3e5e12c524a39732585d662997c9214abb74d5782c03a705312b4748a16475708e3ee5050b4d2b409eb7e0b8c566d47098a6afc8fe6016ad4e7c0f3149c16df00cae6a4baac4f05a0f56dc17a881aff98844d66c27ec8630625c2e6dd387c4f7e2ac5ddeb9ab452d01a7c677cb6c3e02b988afd363104fe61f017dcd5db8c53c057732799d0882c71911701538ea0f332edc954d7161f9b6d4bc16cf7fdf1c513b8088978bcdca2f41a388ed720eae17dba9fd29de656a1e9f47aa87e8aab26d1dfd038384847c4414af349397dad3edf8b7fcfe3a530ba9)
(br 166
(pk 9 31 0xb1d3d7560dc8bfe2708e5a870c87c58c5c23a69fa8312c7101392fbe5ce0d3bed77b73be85ce5eed2d1442652831397c15ff0b556db2dbc0b865bdd60341fa83f189cbeaabfe2707fd6036d82eac66f94904b1775dd44d9887bf94d9bc45f6568a86aece74dbf9f72d5466758fc311701bf5b41f8cdca076a125754f94bda5a4ba49cc65628a6c26d6bd596a6075bc2692fa39bb0e8f6fb766947b5a0dc0c970eeba646f289f60cbe396d3e72f6cf91f0836f9b7f14c4929fe87c971f9bf06cb144dae38921fb0c4b4d8b35a6dab32c5c72cb36848061f9cbd412170b3ff383f81d1c01e6f8cf9b1d47fb9c4e3f7c700f1edc8e7a5bc97198d2a6015f14fa8e58652d131058c82c6ff92f895ce8e17d557106b786f5f191d25dea53c67067a91eac6a7216da6fe5c5)
(br 174
(pk 8 26 0x7e6d552b94b5a334ed1e16124550627578b4ff5806974daecaa1909a0c5e37fa7cdae5dc2313d325fd1fc085fcb0a7de71b5c95e5f1d79854c5761c72c4eeb40e1c4bc0668e502720aaf385ed4cbfd47eb98cdd69db5a5fe4b85f4e2539437f317ea8df06494495cf3cb32c5892658baf739710fd363a01e16cb9a14dc8963895d12b338e3aaf6d40e0a2e7ea381babd075beb9be66eb1c4aee7035d62b38d761f8f4cc5ad50b1a87b3c665f23b9dbe6d3a2dc96faeb9b35cf31fcd5508315b79e736fe7d720181365127b36bd3c72631aead707e269d91eeed164ba4544a738197c625e4d057e81e590703b5)
(pk 8 27 0x201ab4b412af398a7f09c03561fabda2031533d1edec9179c8e41abb19aafd3f8f84e6d7fce45e7f9a008fd082baccb2b9166be44b0fccb531550e455502523449fe8034d270a1bd27fe048f9c8bcfe320fb795d1e778a7f5d506a725c53f507cad4ed7325cb2e1b8973413c3f8a9b564d6d1562cde5e2f86549342bea149a0f8b3694cf6aabb6b5ca57478cee15d7e84bc54de70ea29495f2c021f73a3c3c87e8d9fca402becf19abcda535db907e73d73e22abd8d150ab5cf621189d22d585bfe3e55c78388f89641ebcf6448fc67f48aa41529c7e7f2c8f65a68523c0dd62e178c427aa6d393f91e4b6a0f83f7f74896f307edeaf36bad1c6a272fabcda53758511fdb1739aa1ceedb7caa996fe1f26cf8093e6213b532fce07))))
(br 92
(pk 5 13 0x8d94d39ec52a64cb79ca8e3269cbc7f8893d17f99a8e6284c53cdefaf315e7)
(br 62
(pk 9 28 0x4f13d47f3a8b94bacf1c5edf0f809c7fa4902e44587ca60ba39fc4bcd4508b6d79e7a29daa24794b1c4bab88f319907478e3f5e2f4d7580fd95e529a2f7202e59f7ad54e4fe53d4202479fcbceb5312eae990fe44c4c77d87c6d8b56658c53213c5297fc246afbce14be8bc62137b75d1418948bc05075ecbbeb0fa5e7be6fb1cae997dcb401838bdce651d05b2ce5ad1d68a0e7f1f5091d4bf2111e6477ded4ec1196d38ea173447b2e08d3d4412e77d87f247d1894ccb0faebd59eaab997c169cda5707c63146d9ac3ab6f94b9ce54a36bccbe3a79e594faca1099f29c35df31299ca74f30b470f229ab89c2f02c1d3e11170f8757db4f5441d3f30f272d67aa23a9fdf37c8f0793f8d05d5cab0b9901097270ac5ed7016c6478bd32f3719be2f23d383c9751dc95ea7011d0dce34fa9532473cd3e2e6fd3f85328c5033f3c9a7c14be7185d48a79cf41a7ae63a3194f4488f29a4daf53f95dd2bbeb1e8091d566a9b4d3cf9e07)
(pk 8 25 0xbeba592ab115bdf454ae96b1a530508b43ef4f0b033e72a395f34e4032f52b6dd6b7aa2d9cc5793368fd05954494e53570ce1f5d32b5f2db7fe9455478394e745597b911e2976a722a5d4853fae32afd4e514d4af875e6ac789ed759b529669e82f158f6faa2bb6f2db5ccbe534d23d57154a4775e582fbdaad394c0e37c04bc2e271638eea0e1b85d5e69395d4d557f4df4711ce3aa23a988ef6cb3782d5ea473ed36de38d7a7cc52cfa074d6dfb)))))
(br 234
(br 202
(pk 6 26 0x133d68e7f5282bfe6acb32e0d34cf1311c7ca6072bf2452fb7273beec903af107f6c6a4752df2030712ca6ba8a3fcba61f17)
(pk 9 37 0x3da3f4a8d07198a97de60fd9aadf2af3505179389656b7cdaa59fc2fff02ea1c5e5f25e2136f2db9e4e5141225909ff09703dd239b20501dd62798a174ec15eadb4d5593603f4d4fa5e7f0af56a67d473d2071fcf4de83cf83e6b43e4ed1010845fa4e523d5714be379aa6b2c06bcf64705e47de9e0a6a472bbeb3fda2981c1f5d4553566af053d9c91df4d575be8f2b9bc4e8b4a2f0be9647abd4aba7b171eae11dba1baccf5af2f8bd96cf4b54a72477b54de60dc4eda3df5fd84d559e9f5aae6e5d14f6ba8582eafff010f5fccaba2587b5137ba4da9f47988a5f48e6f38e1304ae69e2db19dce81d5e8f6f94cfb230b91f14af3db787bba68aeb4d012f14c03979407298963d4f13fb9e7de631c90fe378ddf2545198a291c2dcefb2b4a4af27096043a49c7bff1f1731fcb1f1c74c576472b7e82e276537c7a27db23db41eaadcefa6f09792dbba65e2271fe03b2df73e3688efe0a3d41e07298031b1e936021774d348a1d3d1cf91f01c8b5e37e4974c2dceab5d5077a8bc8e2fb97b1167c5cdbf3009091e179effc8f65080f07453dcf8dee15d42eb99ed4e4b22ffc03e6db3127e073699c6da9ba5ffeb59))
(br 174
(pk 9 32 0xae236a18e5b9d51199b5ea35fa72536f9961d03471fc5c7f0aa50d45d6ef509a077d0c72dbeeb73a94844647118baa8d77cdb5e0b884a4f48f79abd7536994fe1f2395a36a3db681ce5ec6da15dd581fb73f9bdeaa15cd4b34a17294810042e3ab7b9e7c46c72ff1ee924b455132d4c623aa852d2f9e4fa6a35dbc56f99fc668d3b369974e234b85eaf44cd22431f3293d0bc2f468e29e715edee7091bcd4e55c79fd36302c1ce48cd5750119abd4eeb2b48e7f5cdca57298c60b9abccaedb56544a11098e83f49c9fc2e2f249ca28a944e52f1c57d1739a78986c5bbd69cff869c7521d0399354426893cc9c7fbd3dcfb29afa709d635554f19b7c03d755cdad5b9c92e1cd12f52bfc76f22767a85b67d656b41554512b446fe72df1feecaf9ad44d5d4a82fc28db5a0ab77a82fca132b9c995739f26bd69c05d63f8ea6bac66af470aed21cdea758f6268eb7531e67d3157aed3ef5232395a2e7a81cc6a9d1ee52be58ab4e156f1cef94ea6539a9e978156e239f395cc047a4ba90a7cdbefbce57acc5e52176d59)
(pk 9 32 0xde762dd7fe03348bd564e9a2f2d695ab9be8f6a60fdb91d760fbf84e1431a960a47653975a070a607a16d817708eaa2babeb2d03a34552cc4310bc573140ebbff87d063326d78ebd4498a533fe8e5bf39fca4f43d020fcf8c907dbcd2733ecb056f280e2132a969a2ae2ae67b271573eb99eca6a595f147d2a0427b307dc8fa0514971e3d85dbcffdb6472ddea3335d4d1453470c6bdce527a4f8f60723c4eda4d36d4fac9a4706c71558bcde530552c4e170112e84ce1380a37952c06211d319e7fe273ce6dd679ed9fda27a13f4896c93daed5126cfe8ecb50a073ef387b3e7790ba8577ff6f285b405a86f65c788c7ce4211eb507cf9213118d3d3a5d87d9465021ebf8279e5ec0a36fff6c1f1bd18b9969b3e4f85f24541f0f69f64e114a9df396c6acc54e5ca7b35fb3fe8e3695c7b474d2981c653d3e7cfe021e46a2e27a1a5))))))))))
(br 126
(br 116
(br 133
(br 96
(pk 8 27 0xe72db5cfe5d8f977426733a64deecb9a4b7bf2bc9c9f7ee5f9cf145ca797654f77b02b65f5fb18abd677719d64473c58205f2d0f831179f6465097966f26e2dff508c44428ee8adf3d20d39054cdb40e53ccaba7d9d3952c626389db247bb9ee7a31f9cab0640e548f1152dea16b62e263fb86f55fbc3a0c55ce091edfb3961c45756facfb538c6c35d47abb456b56e8798e2e0c7dcc3b78dfce2261c36f51be9c7e5d47bfa3)
(pk 9 35 0xbb32c8a75b58b2311eb9bd1701775417750b5e941787f60b7f775f69931df9c5b7f111be0c7da30a1c7f672836fb9cfea75d953ac8d4cbb07dd6275d0ba3c66bb1c28cb88b7c9a4627b0f8a7cba50aa2fad4acac68df742eee0b6b07e0719ce7edbe0b890ec4706e73fa876c61a32f9e84cbb25936bb0cbaa3772ff607854ee39f588d65421f189c84f5cd1b279df31c39aecb2879e993ed5443d8230eeecb5d96ee21eec9b6666f8cfd8587e89738251ea59fc47dc77379d714632ff5885b7a8f29a07021394ca13e39a49cf672a72dbfe6552ca16b6f5d3ec7cfb2a01c3045beed75025fdb2f6adc6f176d914f5963ec9d7596f701111d422277ba285fa56e7f2a2b26daee48d777e72eb90a9e87e8c7283066baec5bafed9cb03824f7c33f8f42207ac837d97c0694e8cb23118b29e6595c3fec75fdeb8547ea506c52edb78882e9d421eebe17f64e3afdc8d054e04cb638ccffa94fe27018f1974e337ba369e2b15637fc39ae27b2caed42221fa3d938723d2d52849ee031223e72ec50b8547683bf))
(br 139
(br 109
(pk 8 21 0xc95946a123a2a6b5d87894a0438d26e25bfb3ef0e09b7d74fc62bb2dc4fd18c7dc44a629e8e138b3fa68f7b7df11e85173c7d951cc53d8e61e222df196e22ffb5cfe47452defe3cdf1bf936e6fe7806c48c59d7239fda8df67eb889fd763517151d49e68730e1729e1b23c9ccfa10c54a277c96f6cc38493cc6cc9638732c9d311c7581eaa533db9c1b7b44f0b453578d1ecf89)
(br 115
(pk 7 19 0x1711fedb1389e090a856163456c89ec38733a53c5ff4e231d3a6762a13f1a4dd90ec518e2ab63bc78b93b35a88e1db46db246a896f2415e45c9ebac904a365b6cc4a9e6a2787628ef8704afc3e8f44875a89ac77eb3d53f53bda2305c2b5c4545164aa235c7b544cec175c4f206cef3cc75387333e244655af0f)
(br 100
(pk 8 24 0x3a462a71d429a8a6a158ea4ef5cbbf6036d4e38ea2847678df9423bd3e7875fb6c8b8b8fd94eee72f9233294efe7ddd3ac97b617d3b5bb970fa6a3c898906f5aa6ba35f6597e71394d0b35e2aec448797cd715a7e11d95ccbbb709febb511d53ddfcbb5fd0dd4e924bdd76473dc77bb15453a4fc9dae6655d9c8e9af1456f9235fe759fdf6a14518a997e6d91a97ff32adcb7ba9a191dc894c8ed9509a99e621405fb851c463390ac375097f9a43e9d8ea24e58ea2aec8ed630e69e61d3f74cecbab4cea3b8c7790668730e1b23d4b2c6e6531d508ebf647df81)
(pk 9 29 0x13fe0215d2474508c8b6d74377c8ceffa957f8702ba48ea8903d7178c9bc3ce7e25d159a4f29a15f4dfc5288f3fd34edf6ba89cee191f0eb58d62a34c04c870a9a47164d0111c649977f11ca280e6b0b138abeeecab6e1d052fceff10e988b95b96f3576056b74fb8f1e1c6a55f6f729ec8bb6a06f0b65f6271a6319d7c87943c5101a8463ee7bb4962279a1f1d261ce99fd1efb3a568273a751442713e1e189fcd6764fc083b35b67f0f8b97643c4feb4785cd67f27e7228df934ff4a09e743b35f67f0fafdd79609e69a4fb027f7aa1ebf034fef5f713c29710513df21faa03415969a2287b3c027527ebbb889e2c32cf4daafd76a8a36d9b88680c18cb3bb64be893a024fc14d5ae168fbe33ce97c3a67af49f6be72a7e7267b2828636d9440206939ed4b115fcdc72ad126a28cd61d201de367a380aeefe7add80797516b71f68c83df8aae6f1aea63addbf9636ca201e319cae6568e99e2eb75d977be6b23b2c462c27bfeb03450ebe2ae5ca7aa2bf0b46639fc12f19af1f4a0eaa256aea9d8a93f31d0f239cb2cfe8cb21d62d393fadf3c477677894de3d93a5be7783a7))))
(br 115
(pk 8 28 0x8f343ec3896353b1fe5feee743f5c5be2ab775876c38776402ba8b23c2763a4ff729eee1d51cd22a834623c1051dc35bba0398fee5d60e6dc6c23873a724b2113fc5dd70ac7f8e91b28efbc881d6dbe4e1fe27d9365d3511dc7574088f2140e596c849ae4641ba8e3b83659448b91e3f6a2d85fda25ad4d6a124828a965be1d9a42f7e5c45b657594f0544a1e695f8f5439ea745)
(br 89
(pk 4 11 0x53dc4c5aaa865ae5f2cb25f7be0945)
(br 109
(pk 8 28 0x8f0ae69d12cf60a5b72b5db6b9815fd9ad19e7a3c4f661e3c3987b12d46485024d3db5b4244a7e81c755f9b6b8b51dc900c7afc4e097fc325a82fdbd77cb2319fc552a0913bfe650b72e53d188f23c9331670e353c99761b2cfd54316a3aa13487b3412bf3d9fdd60518b2aef3c440db3fc664b7c454218e78368d8ea092c89ce98fb6b13ee12c04151c7d98afd358e23808aa985347a7)
(br 91
(pk 7 22 0x1f188ee2c051d123a834d6bf5d13ae2025d5967ce1c8e7f5db5390af58ee147f9a13cfe3aaac3c1f3faed358e1d4fe16f8a082834ab7e10e8785ff573c046a740d3fcdf736cd636b63501ad4660352baf2cbfcc987c126923eb857ec3b)
(pk 9 28 0x197d665b5afc44fe69418147540ed9448a82c274605a7f572cbea13f84e7105fc61e6c8f82b1f7d6148c5ce4155516f705b53acff3905cc40a69bf451aaf87cd6aff05a33fa8434cb3fbaccc6a8a04233a9a9fd759abb1d2edea01e9bb84d504be63829a47d9dc77bb3a8a8249124cf2cd9162485ae9fcd20b54aa18efc27bf8fe14d2ff87781c8a309e658b41b5f1a5d43a9d23550b35028e08f3c042c613cea386e8ab15d18aea7282b713aec554c0eb3d735d43ab6090ea9b1aee63afd2d14fc3a851c4eb89651e8df21f528aa1669bbae61733efcbe5d7d9dcd6eb0ba851c777f1f1d1ae2b7bb2fc078330b2f89e8dec67f238078536c9fe341775cb17c53f55b9a542310f4d231fb721962e0919c147aeb1704eb1d8a55d51c740861c9ecf4752876697ca0729eeb0b5c41a3d0135ce35e4dec6c5a697b5ea035c46234d81e6394f72ebab39a305553983073ea8e923b95a7)))))))
(br 109
(br 96
(br 134
(pk 7 29 0xbc6c12bf369efde473f9ac9a623ab76d93b85ea18bbcca46142ae4f64deb3aea83146eba70b35c997462b36728ea7ea59ad7e27e9bbb3c6d7556353426879934702bbd6e188b41c310d5feceb157a63abb0376daead8a85bfe8c18a353c46e3a0f3d80ab73724440ba3c48a74601ee143d8d2b9f62d9277a3a0f41508a8882aa9e83e3b0aa9)
(br 178
(br 84
(pk 8 28 0x2cd4f263a17b21e6835cba3c5ff5ccc5c618f2a5a6a623d0dc0a5eb987dde3b6e20e351d71835ca620dc130cc6f55d937ad7e41d189a62324de726e71a0ae62580bbc9e816ddca78ce859371318cd6a31b1ddafdd61e8cbd7dc23f7508eabf7a8f4da822faa4d9a8586e3887d76baaa8f0cafc64d1badecf51ee8d6e3a823d5098a916e31b9574d763aeb7fdce16f5d6a869c0cf59ff3a8f6f2388c45ea750afdbc53f58f474373683c978c6690faedac652876f8a1eade3d4953)
(pk 9 25 0x1bd241b1bc6d18b6c44d66a3c26eb8d87c8dc526b5cd3cd6f71a7ef979e6d7099a79a8370f3dc5e8f73949abc6141f17a30642f8f06c7911bf75b05f1fde7b8bcc39a6a0dda788b65a6734d1515c53c53c5c55ba6915a8eb79375b38d04173c94f4db5e282d6c5ef630535b352d02883366e556e0b9b1a0a5a136a1acd3790aef26e182cbcaea5a3c6b363193f7194b50e7a624d35f50e8aa68dfea461d9ace31e85dd88e9cf61ed1a91b734d49a746b36bf26de33d0f5acba5e4d9ed18d29a34d748cb3d64d82fa817cb8cc9f9c65935b7d735fa0adcc62cfdad088eecb74d8cd0f188c6e50b50aed04b74e3e3863e5d19736ade7585c8eafbfdb795de9a9649157385b5aef5bb7c442eeb6d8ebdcb17a9b19b2e4cbeb8dab2436a01b49ea6af76b3794d5085e447554a4f76a7a7c7555dadd07969f2e691c47bcd3abf3594b8cbf50e24f5bdc48aedf2caddea77c153))
(br 101
(pk 7 27 0x4d977710c5ee9b5dccb9931d18cef135a84864fc2e82aaf7f618850d6e22f5630298cc8f7b8b6bc618e34bb1d553f8c558cc982b3d27ef1b1a0b924f26d8a3dcc413cc5aeb8656a556d6dbecc398a65e249b3f9248c719784c8813d4ffb4705872fefca83c189e9ec5eeb5636b8182a31ffd50474dac6d3864c63f6a653a9)
(br 211
(br 46
(pk 7 20 0x9a78d6e19ca826aea14d3ce2b79ac9a2c2f3d39de6f50b2d94b68aedf154d9b1b4442a082b04de51a98f4d7426ae8e0ada4e4713fa8779a84eb651945cde4f47df5ad9750f3297bbc29e664c7bba8c7ab94d683d75465e561ed1a0dd934037f75b79d64d9e8bf7)
(br 57
(pk 7 26 0x4dc2c8c3ebb18cf7356e72f18e82a17311d3dc1739348a2536577abac228e17f9afc53aa29f4e326a417c1e39470195d1279ad925ce44cddde4dca8554d34bfb70e88ac40603c57316f)
(br 35
(pk 7 27 0x9a41ee51588c2b6f291bca94c168e82a71189bad5f8ce6301a6e211e9ad423c985a0fb94ee31f171a9c8c69b84a53775995ca160b6b112b94c8e149afec952d421882a967a52ee8ff7e33994d61909932e337a6e34b97ad1e6f9c6b89fc3ef6302cde6fb8e94c291e8529c1450a91ab936248f070ffeeeb3df1a090b4111df94c6f471784fa13de9c476b7b)
(pk 9 28 0x10755f70c4562f473713dde63349e6ab84147dc7ae47b988bf5dca1418cd1613cc635fa8e86235cde29eeda268ade6eb1d36f2b08c47bc81b57dd4815cd7b8624d05157a707de49a63799b608ef9aeb0b8963a820ba9650d69bca0ff7990a8f7a876892bae6e56bf551d719ee233be6cdbd934bf9bbb26f9c2339178c3a33d5da64d6a111bffb85876df411da739d348892a61161d1c3251d2499462ac3b79098a26fbf9d6121172f7290e7fbf1cd0942b62fd19794c574de2874477e4743c3b4ca6eb7a72eafcaeb734a9d428a5ce96f732fd9142febb11d67f4d89ea15688cd1198825ffdf67b1d4d01aea846711e97dede50e3fe8ee99351ebf0c82474a4398f7088aec673dc0d35bc2c69f549fdd174ffee374117625e60a574708ed3e8482da2353059e7371450917587958bfe8ad686e7f7b82a0858e5eb3fd51d6df345c52018e8e3da68ab150b794c3722c10b2dfdc23345e79f7b488cc3851a54a2a082eaaec8ef5299e7de5d2f3d11ca6d675))))
(br 222
(pk 9 27 0x46f546d365744b7d6e72aa6b3693cf5a847a44b7d5406e5178df372ba384c2f0a4dc4f055b988541609ceef5207a75cdba4ddb9b358eb9a2e7ac52911d52ac1238a1d17bc47ddbf1a57e462e34f4fc17590642f32338d3cbb87eb6f1bd334247a365e7526d58c35a14750f8ecd992b1a3b8c0347bc6eb4115d1d128a2f537d8d25f8529235d05d06a82b1d377a84536e01e25b9ceb9a6bc56f1b46dd7329ad7313d54dffb6732de0dc465379f68a8d044f57118dfeb77a847a2f19ae55630abf2bae22a3a4ddbc2f8a79b6b9e6c237f3936b9cdf0bcd179dfe2feb19c0ffbc11c76b7b132fee2a35b289e5755290f87605f51d7188dd63d17925eaa629828fe37cd358f4e35cd54a631b5d17d51cff1ce8c33bbc62a1dbc05b70190c2b1d9a6b269bc9e02efb9f5a230f77cdea4ef09b5aa135b791a42f08d24ddbdcf7e3dab8f64dde4da6f2a5c2e74dd71827395e28f72b85718de64c4f2d8bc147aa64d8905d1d00e02db94f397a91c53c8e9bbddbcac6a6fba7)
(br 233
(pk 9 29 0x7fc37f7b0ea1e3d4877c99e767e5b26da79b61b9245e5b22779e7369a491e8bd876496e84db30e6db786eb3f649effe8950fa637a323f9b793cdc86e6d2906ea6b10ed09ead515345b7f26ca4f469f12421afe6de327fddea135c886c2269eeb50903d6233acfd1edf44836098d871c8ae9b6dee2dbf977147a1e88c6c5c64b52394d32e31ab59ee0a9aeb36a651e091127e17d09486514d647ba02fbef1b5c69900e72b264678c59b536577a852385e508c68e23e605259365c5369a83dd65fce4dc5746166a0b91b4f1fc2532ebb1a80c3e176e9a29fce316f0262d49eb4e538551a9d6309e62b79ac7aba531dbeceb232952db60b93738ee2bb24b21c3eef26efa2bd4f73a2f2e3cedb35b28ca7105915cc0a22eff171f74501e17b632ddc628b85ced4f705ed412c8715326697785b7c7f571e855ccd7f378d15ce9b362bca39b67a67105f7df60fdb82d4ae62973c5325ff35dbfb6f70ec57ccfb6f11ec64076fec97dffdb62f79844ce0d8980911df4d4c85c3b7db9ca5143f42de2387f2a8d4cff)
(br 82
(pk 0 0 0x0)
(br 182
(pk 5 15 0x17a24556e6a318ea0b27cc26096d4c4da52f745)
(br 212
(pk 8 21 0x8cbb3ae69a987470bba8a75d89fc895b6f2fc47cfc3708b5c9bd60934f6f9ae8e5d8a7f0f3db6f3545f3f2872ffcfdc7f1bcd8121b8476e842246a679f88aedee82a1527b94cf42323fa94c5371962da4d962de829a472b98c46bf7b1bfdda4473538d147b54824616a132a96de52b738cda8204cd3ff9f9343ebf17ef81269ed4f3f5339ca4a6262d98847e672a132a6dea9aa587c7a162f1bf9d55046254ae4da6859ec921f32aa91c5e5318c4d63)
(pk 8 22 0x3f86ed48e445d228c9b1125845fca657348ceba669ef23f967fae1db25334231a09c3147fb13cca1c247515078c69906efc4723410b08cd2da2bdc5c0dbcc131b1245ea1dea7a508bdee52e3059f3224d8dd622f5ddb01261fcc64dadb1d30becfcb6f4c2e828d9a7ac19c16b7b6fbc27bcc6a6fa16484c6206f7cdf0a189be647f237428961cbc0ae30241ba7290f45fe403a3a98628c9b234d298bcfec92ba36b22316668e8f50426f538c622f2a04bcc2f1e5b9d6a76f0b4d0c601e5747ffacdbdf9d62e9a0a524d2238e673ac6e58fb8bc0d965fc5953174c8b4f03729ac91c2e8da790918780fbc8d29a6d052917d088e9e7bc34ffd36220b86cf447051794ca5c6750bcd7bf04a25320884b4f20f130f812622352f719f3f))))))))))
(br 106
(br 159
(pk 8 29 0x8955178cb929e48efb43c895b6bdc444fb96d873307a8dfbd9f912326fb0e890cbbdd604c39de331e30f920929eb13f9932871abbc95c42c664c1253d54c9997193fb2a1ccfb190aeb8321ccb8b4fef3256f1e556bd9f8551ebb3dc49928911238656d1b6f228b37104a362233479e4c22648444eb26b453f992a7b7aa99204df8f1ec64aa53ccd1b6191c39864dee1e2f1e4cb674c7393ce1d77be44fd91c448d0f3267badb5c0d3c3c4979251b0d85b0876f1323c0b1b7a2ae664c451b3a1edbe3c403c8e1cd862f9b3edae278bcc994f2d8734d8ccb78915f53dc23cef6864c99aeb63d5d8bd67ef4f43d5474d363a84c9b8f6d)
(br 166
(pk 8 29 0x16efb0e47bf68d1b3263c7376199d7b5543a4402d605173ffb9f68e41e471909c5e53be05fde0b5c0b2f8ae7229a5ef123ee5aef5b9ca9dae822747bfe83d71117c80851f7052c99373c0e46c76708bd768a22190a8ed9cd12a62efee6d761e5ce72eb0123d19d4b6135388f9bac67d8c93787888e2f232d84d3f0e80801c65652aa532a27f37054e9fcd6dff705c0476273ac59c3143a5345890d68e8aeffa113f05af89424b6dfc98704becb60ec2def0e884fedb50e195dbc65796732d8bdee2aef0b3582e8af7150b35c9398554bd6dc89a56f)
(br 141
(pk 4 7 0x30ec91cc3d2a6df58bdea89)
(br 173
(pk 7 23 0x30e01895b4db0e01f7fb04f89b89873322564f7132247ff7df538fb02542edbc891aea87d46b0119be5ea9aba47927d9e973248ec236f17177f134a6c168d34ddf1ce4d3980dad231ef588c4e8fb71ee8d1edf1eb9c6b73e4a911e94f7821bd379591e28de61cb7343b6d)
(pk 9 31 0x32417fda49499255ce0cb6fdcf782db15232d9a40c147a69cdad4106d079b503833ee03350f3ec327d9ffdc24c98da3c52eda087bde5519c39af148a15eb1306b5dfb47139fd4aeb36948128cef0a23c126e68ef16aa6f40e9a6535aecfe8dfb85cf761c4c53a0704fc6fb94934a935876ffb0f4c3a3aecce23a9dacfbd7db3261c9c1e61e3fc61ded76f471e806075511e36b73f8dfd67ac541e2ae73694bde24b89ee3204eb96d12a58a84c7249619f3872d949936b8cc26df1b6df92590c82c8f122a3d1ac47b7ee82178257669348e4df71711c2f4bf644b69de9b29eeb0b8f4c9a9d1b5c4b2db81c43804fb40e8e0a52bbcb9815baabdc150794b4e6d11dbcc9f8cfe44ef84c4dfb2a4d593c60a192b56e3d39eb291de6bf1913075dbd50f2c84e288b878fce612d4b7a9fd1e596485db6eb0540ea7413694b9c7622269bcb2bb326c36b8735c592190ed1224a39b6d639526dab57314b2735c529e0fd9fc7529c5c451fed)))))
(br 102
(br 135
(pk 8 28 0x1326b9d302aa64cef47f61d3093f932ae47a9e7d9989b74ea3267aeb15c3198ef804ef8759934f1efece9b7919c3702684dfaa5634941ce30c56da812b2479bff6590cc92aaeb327e334f6cb871bdb32eb34f365cb2ca1d47463395baa918ccad34f78ded83cd71acb44c1dd7bf07b324c9895c573556329ef19c6128786c6aaa3a1f479ecd253c13da8cca798bac9f9b2e69efb0c4f57e171200c789e18d4554d970cfc644d0824a7a6427875d846f50dd735d27e011c5f26d048eabab9f284c695ff59d77613db9d225c8bc02ef9a0e993cdffb43d871439d3365e3c6d2bc4afc89719ae8ca8d896da8e35d8b6f013d65dbf2b4aed6ae6b13f8c47a47a24da3d0ac06aa87964aea159f8c412d42c630c68cf50a18debe30991)
(br 140
(pk 8 24 0x17e159cacfcfea14ca963da856e996b1ecd7d63a6b11a8e9add4265ba7b51e353a96c8a0f2ebd30d9f6473d1bc8e4fd73024c86b7b6a0246b141f01c159ad4b759a83631cf404327af74ba456283c07816159ed876ab7348c67222891e98816466535c8aa9321b50b57a9cbc61d9a5078517ea7a98ba03f683cb6b103e2b27a3cd3c8f52cc4d959e9c9f68e09a3efcfb892fdf621d6ef58a0f604c3910b58b52cbacd3c7506799267bdd6b711ba3d0fcd)
(pk 9 39 0x35d1a0f0e6724fcc48682472693d15621f7aa96eb358f427dd9078b5f8a1c63deb9888e85a1fe99b4a631d49de47dd0fa788e9ab188b0d76f51eafcd5f24fca605422985d9ff438dfae81d342cd5e3fb3f89976397639975bd6e0141235240f34f527073c38ae2cfb6a752e29e6a231c70e43eb9ca84fef185988a1f0f3c49fad84503b0e46694d3529eb3f7a664c621b14f56313c24169ab76f2311d8c729ac8bf13bbd356cd4620113d67ea1d86d75d8560a315c4c9a689cd7ec5b169e2a894f049665a18b5d056ef575afc8e53368f4cc279b4d2f4ca79ed5514045b3ed1e570b643dd509a789dbc8aa46f53269a5bd7a6ff95dde8f3111ccca884c4838aed86f50fafdf15ba847a533682dd1182d0f574d23ab1aa21fe0de734f135ce86fa1efc15ed61d8d5b3efc60118998a7bed9328769e09996f86b8914f5fe18aefaf2d6adc80732683c3a8c45964349d5f8ed8641fae3d2ec448498cd11d358e61dbe3d7098eb7827da308fbe3d530893ade534511fec4e238acc98591ab84f19abfdf18858ff238e4c095930fad058acc9918cda86a6f4d23b1c755d836f688896a8ad90785492875f8d97d713)))
(br 100
(br 99
(pk 8 20 0x4d11dd677b1da7b1a34f3fe81f1e77916829fd927ba24a45c17c388e9fa9c5e77ae950be644f22ea1db1894fee8c462b010e6b9a84b71c55535ca2a1cc285815488ce90c1714a18221a8405bc40e7239bd5b6ba8793f450544a3871455da988edb13bdaf926519bc279a532f038e37dcd7468a4713f1cc556e6f299154839c1114ea71a0adca5763161c9f89f955fe150a8e62cfffb)
(br 87
(pk 7 19 0xe74d18b6dee22570d3e6d514798862fe05ce39b709fb635962624e279271081386cfe7169eda18a18579311700b9d5a12c2b01c96a0ac044e9f80bdd93ca1e7473545baf63509a7bac3a8bab193f39e3615b6c8e1c675b990d55bc456f22fdbdc1e4c581521553)
(pk 9 32 0x35c1cd0382a6a29afd91e7462a894f03c35e9dce5231c0ff6327e7bc6cfe1fe7541e727b82bd8c2b2300cdc0b039bdff73a9c3aa4a65420713015bffec923a6248ebee22d27e83cfb3fe79103d386c15ffcf12191e6a0a4fd8d0e616667b70e2291c730c4e36ae763e49f64e31fbcfbce67dab8e7538089c6204cdaef1889e8753a0b1d92d60bd7e673c39a58e0a22d649930b8c4b8bfab185fea16f7635caef1d0d94877b4a8a618f0ff6907d0a07b5c26fbf788dbc2e6b7abad7326e467438fdc290548062935ec678fb61add7c0f38d36ec5fadd75424e02b99ca29bcbc820a6dcd8d9ee8a9a2c1e4156db8c9d6ff5d856f537b51aa18554c8e3246befae9a0a77891c2c8ade3c7c6981ea5878baf25335d8d1632ff3fc5564ca1db2b8794c8f9cfec7dbdee20ff9cd5123dc5ec669ef56ac91aeba0f2e2fba7293305323fd8628a6f3c77585db60a53e5027ef768da0f2ee86e20587bda06dfc1893b1c3c7fb2ed144c66a898e7f207c79f78d1c68abb23ffc04d03ee2fb0e6f6a0f2e21b103eb19cb5119a9579914247098399a9afef1e6baed486675299fc708e6c729f0e4ff24ae4f)))
(br 120
(pk 0 0 0x0)
(br 98
(br 99
(pk 7 29 0x31d36d77d8f735eb9cae61f5288b4d67f391cdde81c6253295bb1cf79a35a9e7d8b236a58079c91c2dee3a0b9cd065a01ce5b36f70b43fecfe53d079ee74f1d06e9e4140391b1d8f0bd3621c43fec53af870f6df97b264d1d8832d4da7e779d63b34bf0aaa8253114d95)
(pk 9 33 0xa51d539c67b41c2bc57f18bd5b62aef03357139936b94f06d4eabeebf287b8a360dafd75ff155743c8653d87326f8b5d76de7bb5d6e628c57eb1bc6f3aaa6538cf6a772a94e5b6ef1518b5914bc5ffb8c42915d62c2bc5a105f14153af6c3e3a53c63ee8c87aecb7d74cba9d4a2adff682179713d3f7049ee6f87973e73918bf943938623ff5c35afdd65fe53c17dc5ff615fdca798efb13b9c03d5463de7b4c0f19ebb9cc764c2f167b70e550b61cbb6f18950622fa8aeafc55b6f5394615436a37a5aa67da6d14e4c70f8244b3d9ad7474ae5353a38d41d1076a4f9b6f8aaddbc6b428d9be8d8871fe9d0483deef8a927e350a0535ccc54f73fcd5044fc5937f28bf623d189f03813c734540e9961c9f8eb7d58c6736e7054725a6f3545050ea961e94a60552885ff0ac3e6f5394cfe08746639200baef543fec9c3e2e3f7deeb0c5fc270da0f36b0e15ce6e74d98e35db3ac4e8af52398e15b9cbc6a37fde491b10e73ef83e7f2788cd04f09fecbd0483c2d4e2231bbeedb60a1d7f29177f654a63b))
(br 82
(pk 9 32 0x9c1418ccb7cae6f1fe53d67e82c95f9caa8cdbf32879931b0c4d29aaa3a5227bd567fad35b377b48ddc53c9af4e8f123c6243117a1c18eb50414d231b2535ae3a6aa6f5da9ea277a257edb0fa96726b5da793da9cbfc6b025fee1d592316ba241d378c5aedf53cc84fed0eb7e18c488c1e5a8b93272143fd92899a378ff8a09a1cbb44c0e4482b5c8cc364c719199318cf7710fafd3c97cd84d021dbf0ba29bdff2982f038c7254aef5d3c5ed9726990f17c61af790dc7515629a2726c5e81ea75285c1281d126cbac8c98d80a075500989e3011f1be24026f55ef2697853cde9b5ba32fdaaa8586304f6336dc6146f6d89d6eef7b919785ef70b18ea6f5bb7cef3782a9e8932736646f7bd38dea6541fec99b7c474cb20af19ed4ee5d4a3270395e4ae1cca689470bdae2a0eaa78e6aa820b1a9a9c87fb8cf0e4d14cbcde3b)
(br 182
(pk 7 32 0x3a0fea7cdbe58d43dee2a62b15db5e644f1bcea7a60a1b89ed3cbbced42bfa68e0f6db5bfc66de4e7ee76be9fef13db87047356368743c675389e739d4e3297bdd17b0e3a63182d21d0435f4ca1cecb80e488f7e531a91c47e72670ebb0b7ac501bb7d0e1f2c40adc6a8aae6cba0afca60a2f7fc9c0216bf521d0414fe47f199219ea33c987738ec2a5737a2d282f2759)
(pk 9 38 0x1b2ef4d32339b7e1c9940f228f2f71759fae63e24f270efc9321d39e57f7441c5c6e0e8b9d4c3bd352a967f1136a244ed427bc6891d5e99ab2424a50f9885475074624f5f89dbc8637438cccd8621408028a47895285c7bcdb398664f3dea2350f20b5767ac509e72fe1ddb0b4d7c4a647890fa7882fa652fb44dcf1bf0870e08b7d31dd0e37ccb7a9eb734aa89edf9b2870aa588c7dea5281d047f531a9766dcfc2b8d1c674c6a27bdaa5aebd43e3a681d8d46d8e50feedb1be291d4a6cb805ee423aa1e4d8485df27cac9930ed5c9909ca1c7d05154a475726c9e5684f7e4ced8273145f93db3446cef8cd744cf21d943e49a79e309192f69d05e73e42e0f93ac8f7a1cea04e820a47a1d3c876ae69e9a091d4790e86e53188eaf4f0fff132625e00245a2f83fa627a9d4873c731d0f6b91402df4dbc6a11a2abafcd5516f6d9931d6660e472e9acd1af75fff73d32f43d87a1ca1c45312f1da939943bfe474caa281d7ea769e26cebe328761e791039d5143e3109ef)))))))))
(br 121
(br 102
(br 155
(pk 8 27 0x7acb2f84c3e77a2889b4043ef6884346afe53d06cfb891deaf1aea2a3b8278ff61cb2eed6ea84fe5f7ca28b6056e2741e3d0f9b4d33b0d687df287798df3bcf33c3440e0913c2a2aa202289b48e3d3530e93de35131b4bfed16c2677990bab62b09b0e0d7784f0a43fda223d3117ca1cc4750f8b7039b4312786275c0e9977239d2b3f1abbe877991dbfef5c5d72d147ad967bc61d32a53c4f5fe43cef22d30e2be9a76f53f8d445ecfba88d1682b756916c28447c8e8c09f5ddc5b2a0acea211b5fce4270d9ae47658ab79039e87a27311de62156f5dbcc92271e810075d75391e96c8e6ddf0a8084dad1a6f51891cfecb16da8f489d)
(br 120
(pk 8 26 0x1a875543731014522b5c557301a84f60a6aaa022b056443e4711d4c6b238889c5542020ad23572bf1f69db16aa98a30120d8893f29e5be6ec4535d704f0e475517fc3c7dc3d199f0613b8cd7ac6f185409d77733c9e7b426f1ba5bea78d41a2ff5e0f418aaa94e246913f354675e590f8a095d9d271bb84f7f3b09c7447de5b6f82afc3a47f654427e5bc298244f5d75bb80a1e72a5c1452389dbc99d726fb3dbd312c6fa888e4f4106d6246e90529bcfc041d056a6d6adcd437ba471beecaad23547d613fb4158aa0c8c66e941357235a29a91d4225df9d44102f90addecf5c4458741d0f29ef545449a93b46833d)
(br 105
(pk 7 32 0x20777ef1e9c98d4c4d2bf7b40413aed9291bca835e98ff36856a804cc0351112b7872cae253c5f41e5271ae227b661e41e26199df1a778097135092ffdf0e91c5bcb5c58d415d9ddbe2a3e04fbcb8efe78deeb3faec7af53487d7e7269e275457540e092394a3)
(pk 9 36 0x5469afd9eef17d5a2dbbfeea1538c346562fc517c566e36372363f5385eb768c8a672edadbdbe3d40e0c4aa1e5551113ba643acec9f8f43afeaa5d5c22b6e70eb42afb53cf4d5cef3fafc756b44e3d719ca313b87857cc4e5711d53dc0e6b13b6f2b8d3708577613e241535affbf5cefdf0c4cda8eff22ac80c628d422ff788ea8cdaed6916dcae7f1ea0783c2cdf8a7913597fd62715b75553fa076bb48033a274dd4b77994ef8a3e1ae28844e2a237222cf7aae6df3fafc7a5752350c6dce46cbebbacd2df0a1bd87bb0f82b685bef36336a2bac79aeaef76aabf2ec8dbde9829ecbfe9111e8cd1c1f655c6e946ac69d9acfebaae2b76fb5d123d2ba98d24529ef053bd1c66535f8f556081f3bbcc2aba77455b13b79322b039161e2f9a8a834f6621557198f52b543b9a9d1bd3b2baeaeaf5552bbe153541e143bc58250aec03c4e1d18dd6139eb5c06c3c10520f895cc69ba94f5317c316a81c7a1edf89de641eee2f8f94f3d7c63327643dabd3054dca78cc9e5755462254d326abb61c6adeba4ca35519a38109c153aaa098afbcbbb888078a5db48ee3e532ff3d60f3cc151c0b7445d633cb))))
(br 158
(pk 9 31 0x1b69a22a598b0e3aaa235288d77ce5ff45779acad5550a091c9dde138b8a256a9670852e22b00f5cd876f84e6d9fc5d731fdff3a0a56b7e69f7f223112f2689cfee1052bd0992664d52dc9351c47aa3577c526c130e1d5f1131cbfc124743de34495c668a0aaada111788f35de5741bbd906d417a9ca6b5c9e1cc6d83109a7a2b0e83d0f156f9d06ae247ce0bd7542ffecae6837b57ebb2b9b69c82d97a93b2f18add76f1a99349adae505415bb9de343dc25744834549241998bcc7390cc929a8e23a98825f5447ef2dd34e44b73a320729d385f173c569128e04385dd9e5740e220189048a69217e1d1cef23d55b955a8048e3933f89c51235c5de6a25825d6b711c8cd276ef26fdb25c2c6ae25905207a76c9aa24aa541a5fe1d7c2f8be6809261e4d1705cd747e745f3143ced719a9dbefb2c87378d12831505299f6d6afa9)
(br 165
(br 139
(pk 9 28 0x9d9b2e143c87fd9e7f26c691cb64917caa641df8a96eb113faed7e260a09e0d5fa726449cfbfc3f8249eb88eae1348abbb245e651d7649d8ec93994873287884d548e83dc26cc3c878bd3bfb13b5f32bad078735fbee640a92b22c8b277fdd4cabb11ee2a1dc2b16a72a7cf0fe52dab635397ddebf7dcdc539d5791dc39f8c2a08b54e7feff131aec857cddef18fbf18af0a9e6970965ca7310b7929955d54e64e64f36d7cf8f2c629ea58b4fe2f1958a2b883b69a9d711797c6bd69dae9949d869a4ad17c2a940def297243a9dbff29b66a0d718bab53f836694e6a87a6cdc0c9d8db7f7587c4ec924ae80c5ec3a657e130e66a5b61e20ad8fd48a3a9caec1af50e6bf539242635cf1cad58b4b6bf4538c06f1aa25272477a9ddde26cdc60c9916fcc755d16f0e0a2a277a6ef0209d9e3a602830e7eaf630492507a64ad5fbbc774d53c26c7)
(pk 9 26 0x757f0fad995de3bb55bbd3cfb9913bac22553b1cbac754e639a43f9e31ce3f4c221734bd44e3a997641a0e7970bafbd5748e3a5ddb0e3afd29b22acf758e89cb6ca6d919a1d326680a9dca63c194380cb2497a8e363ab1ae27741bc631c9e222d8bfb33b0a2fe151318d551fee9e9fdb8764c94ca07943c6c9dfb4a1d242643c2671a76725b2a6ca0c662a3a9f93234e6e31d3927e3927a7602aed4c4313f87941ef927e023bf98046a35992f834c4e4c762d1a9d4f4f475b36533ce35133952433c386c4d9db85e3419c91d71538ceec2b48e5b34edaddcbaeab13bc29de4ea8a96eb55708099e44e9bf2f11cdb5f0f824622a53dcadde7a9d72add7e5bb1a2a72310aaff2ef0e2fda6188fbd54eaa33ba9ebcee12bffc26ed5517fc3e3ab777bc69d98e1331798ca9f9fc317202f55db9e283ef27363b3de33faecb8ab9f6543ab9df6f32ba9e8a02e50f5226e75cb8731958bce575c2f553))
(br 95
(pk 9 28 0x3db7941aeaecefa70adc21dbf2daddea022ea838d0b1a0c3980f3a6b115daddeabf29e02e300df2a54d2fdc6775d0ad3767addb2dee704f7406f97dbccb687b16b79010620631b5a28aeaf56f2555700f2dc6559b8aae3823fdf9761580cd6028965916a1bce8c574fff10129f80274c0dd2fb7a95df10d37c6ea0a6f593492bb29e021a3a72d74bc1880b581c310a5b9ff5b1a899adf674f59f65e77310875388bac2e021597ded349adc2d6addeae50a46cf6cd3bf39360afcf4c18a9fbfec5ff3113ccb74235833b85bc6b58d5645f3a8df5f3b964d3c2fd253a24ee49eb16cfb993a7963530f34cb4d224ef7d6eef0e98bafc3f9e1afbc2ee94dc06fb3f88bda831ab7df68787f3c7f131b1868f32df4f5875e6054a0c7ecd3c753e307b3ccbdf4185006125f359f73249529dde99650674dbf5c023bc1a139aea1f3af579b3d74172c03d6a45f889d4d6ca94d45e81d76e144a0b91744b7ab9774adce5042fbf01eb1be92d6aebfeb77ab2df6721b9d3cfe48376e10f8d7ded953)
(br 179
(pk 8 24 0x1b77d6c0a253b00f3804cc45f17db51b60f0f8c95b7387941a39716917f8cd24141d6d7a9bf43cd224278ea75bcbf0d26a0cdaa74ecc70524874c4fe13dbc81ccdc6239add8c6c52d8280a90e111cea757fde1f10888d6edd6690753ade45820a78d43aedbeb731deb3481c34109d7197623c0e8306b0e826645738c445b60a53d06a4f3112b771056de991dc62664552f4cb204895b8c5265a06971455f449c6f52ff23978f50487c7575054ef5a6f70be4a7856bb53)
(pk 9 32 0x266ae57fc746f6905d954ed950ea177be435650aa526bf892443e0ae0afc173efacd281db2ff814e252f29737f61d4e224d1f5fe58690fb85cbafd039b5ce75126ab8bd51c7f248efdeffa9c69224ec343e6279baea94aeb526f8eabf4c87c09ae02a6a8b57aae2719ed4ecf2bbe233551885c1a1f1bd245bbf17cbce7d91a9122c120dceab0393738c2ea89ed4ef8b6cfe1f06888eafdb396659ad2f412b9b7ac75a09a8ac29039df968a8e09eef9d91d0558c398c4509b5ded5f14145056f24756364bb8b7320ad7f9afbe6fcddb250f0f419bea7937f1874d8e0af397ae1cc34df3da3c5ed6c8bcd76af8a7627b9d069933dfcb6f367323873b8cd1f23adc503a0f2ff4c9dc3a881e4f3b9d20dce8a63906e731c75279bc260dbb2e1d5c673b7d3f3659743810f03b7d14debf0fbe5ed77a653b1d4cf6dd71af961f0b95ddedb09e424fc23a079d5e9be524ef4d1de0dff31103f7d533fec4fc1f77c38e5d247577b654e81dcfe612225c217539adbefb2d82b7b2d481a6b62b6f81a6b6bb1587d1685e99c66b2b8cd5504a48e04cb1d23b856e5b0091e0a9dd))))))
(br 120
(br 139
(br 102
(br 106
(pk 8 24 0x1f68a71ab1876cf3b80cb653c034627faeaadf0ce146ab98d7ea4683c06718d37a78366bad8ef59bef1a383934fc4fd4f6b9abbfc0657890e33523d2028188f43845abe4247189e1381cd35c12b75505ab14d13a284f4b7b7bc8f123a85f22a59f92dedbf024eb7d95a6b77dd3b9d77e0f3427dd2c4e0435ef93f5d41d77c9fbb95a3a671ac57323aab3995d7e3bfd9ae3b3efdab3f20f0959)
(br 80
(pk 0 0 0x0)
(br 82
(pk 8 26 0x6faec4f0187d348dd222d38e312ec5604f7d510a43eea5fad9d3fbc413f584ed4757e8ad65df78a1c74e3b94e4375d33a84caef5f87d7266b09cae9a65395f87ce38aa842d5d8109def938ff79f951d767bd3179a2d35cd7f72eb76037284e2d345e2a4600e0537ce8591a291c3a534523f2aec5e75ad87ce5c4ed635ffc2abb78c06e51789fe9d2c4dc9c14629db5c061f7a627fb4ba1238d510edaedf13d357e09f914bdf2dbb874d14e382809ca6918b613c2aeaf97789ee89fbb89fbaefc1d935d7be9972dcf65c75ef2b22da381406e4c2780d0ba5e7e75)
(pk 8 30 0x26095453b138a9d67596a43ac4159e5c7a5066a443ed752cbbde5d0988741df26b56304fd774809385e13bf4ec0501a138ef936f26b75a90e1f1adf91ca1c0212c702443cf3be4ec6bd087de9e6b5f92d35a87276784f7d148cdf4704d661e048a7e79acb21da762b67e12d6c6ad7098885b3de7e015b1442b150529876aa41c5233d3639d25e621124f12cd2bc9af65cbfd5df260d2355178ea1dbc6b8b1a63857a887c5e3aa796c54e9d77737cb25b35ddd7e6b9d477a1c77ba22d59fbc6137b4d7cf0ecff1740bae7506c26595458d2378cdf6399e2706fa4023e055baa91cc745230f9c8bdff7a6f1896cf7b413de50dd40b4277e65964bfd7e27635ae9970f919c6772a4491c0475157e83c15e35d4e3233a44fd787b4f))))
(br 165
(pk 9 27 0x5384716f536353dc264ca71741e3fd328aaa090351beff3c732b03ca7a9e877b454050974eee3a903d64774fcb8cb40228a0f2b42e1f0560bf6aa3b94f591d49fcc89eae53e345fac8ae8a3a6e977a363af7f80c3c3b8ad3b3f243bb3e9cad1d4d299ab2d540c635ddde3aafc77fb67b2f5ccf2e3f6475458743c87d38ae1112c8e83e875958b2474d8d62d6b8eaef2a2ee53b4f74b1cff89cd2a72a2c6a9ddc57fb559d8d97f182cd515e3552cb2c560cbb2c40977ac0b6fc42130f8efb66d84dd2ef6382aa6061714d1cbad52aa2859aa9e0d6c7725a0ec1e55f67185aadc5ed7b9afe330e4f09e8e7229e2a1723bd69cb88b8a9eebcbdd2d298965fecf2bcaa8a7b263940feff56313d5cc6a7e1501b5cd398484f27eb8bc68a57391c4a645ab3b29613f58105c172e22a9db0fb60669ccd3dee4eefce4caa501c9f3)
(br 95
(pk 8 22 0x6fbbb57fc765c126ffa61f1dc5c87acacfc3fc5977571c61d85ca7858efd8754c6a57021be26d43e1777828d5dce369e37ceebaf58085d382e75e46be9ef87602bb7d9c6158ecd1d794edb6f4f7d4e1f779adcf4a37c09f735ed64b0ea50b8769c122bfa6538d906726b1d0b80df85d665fec6ad66f8146c44a10ad4cfb27e6aa1c445c5355bf5b0698e8c7d65b50803bbf62ddaf795a1dee810d475ff2cefa249c6a2f75addac0adf288a78ec6fb51139e116e693a9aeff7fc5c026b4a5b8edf9def8ea7055dbe5375300c420b54d7cbf3)
(br 115
(pk 6 14 0x1d019c8ad0bcd44a9c09137c43bd6a50b35c298d5b05dde16575f89cd6c6c521e5741e723b)
(br 53
(pk 6 17 0xb2ae896b96d2d027250679f8c091cad96676299cdd98d63812f31311cbd0f1b612798258df3eb352a20903747349cceb04f493b0ede36c62bfa6a57c84c4ff663664471da7)
(br 207
(pk 7 19 0x6f9be149a8e4fc5503cb18aecd77def859ad426fa3dd3ad54ba14d7e62ef5dd71a396ebbc09e74a27e06bcc257509aec2b2d82bd76a06df8ee3aadccabb5720e2731d0f2b84d0714db19dea8309fca9c2bcb436d1d148a43361dc1eb17c715cc62ddd40a1a8337e9dc96e8a64df2df539a40bea0353)
(pk 9 39 0x3a9b68ea51ebbe26bb9cbd364aa2b8f580b84d515553b46df6530b9f68e969f681e3d93b2571f3418d68073ceb1dd2e8db659d7cc80752e2d11db743a1e545bc9cb2caa8e535bc6932e23990ed46b726cb50e34179437dede30ed0f46d34e5511145c691cbcbadd943aec2f776bcc872b57c71a394765a1e348ed069f8df770ec4f1efcd7ee560329aed4bf2056342e9c1db7d649a53d2aea266f96c530ebf37b22d2c2e5b110c6855135d4c8f745bf92c8bab71b4c9ae9dbc6df239e77129f2e3426bb43cff2282b4753ab90729eebe57e1f189376ce9d636fcc1644b9f7b971c4f3210dcf3a1c2b2bdb50f9fda3665032694ec4d7ac63cc44e5cb818533f0e39a50c73a89ed777454c9ff13294c43aabaec3e3ba7e50a876b93f43df604ff87d15e7f26b8aef73ec4870b3ab0e16567ddd82ed8c57ac650eee1d68457638243c19061da25f69f943de203fd81396647bf5aedb683137cdd09)))))))
(br 115
(pk 7 23 0xe533cf51aeaf88c7cb8e230c2c357577afdf1b732aec5c4f5a88d4ee5732ea23b73a6b978c5a8dd6166b14f3a0a2b08950a2d79a1cba3f707cebd4a79aec744b7c3da7118b634b63184d349e16daa9d9e131d2ca0c54e5360a29147647)
(br 106
(pk 9 32 0xce15aed6ea6ef359ee08d6ba9b015df5bda20f5bbc25422bdfb6c4b110cdaa95ea04aaa6ec3971babf6dbbca79be669b5dbc68e5d23bac5827cb351dc67e4333ed5ccb9da30ee23966a462a9b0317488aa09a42b46c8e68758882baa7b238cf1a09dabef7ca1ba8eeae34f61e379602b885119342a0955aa2995071ca1beb7c9134a2701beb7c8d715ae2a6dd294b04e13aa14d08a390b7e1e5d23a711b8211abfc738c3b448d36b88ef583d6e7a1718b0f3b94d963bcd0e4db61374bcfd92fb5fa96553d4707a8ec6c6cdbf68ef5f8769da09ea0f0b4471e8ee16148dae9df583d479b155d65bb529852a29863365daaec6a7a20f3d4735da4199a65df11c6b169dd39785e23a30ec2b047404457544add14d4aee4aa55ba2bbb8efbed71995428b84ecf54b35035ccd2a1139adc21717b358f537df326f187b4e2387bd4282c88db3dbf08810451dd5767a88e9dc90fcb4132c2e660cc05a9d2e2772e3f67dac8d5c8173d0a6fc3c5fe325c625960b449cb8d045933570a9de8dbe09010bd5f7)
(br 103
(br 179
(pk 6 20 0x4c388c703dd6a572efb5b98e9d99829f7cbb2737c77b1add18d6e6353a53d04e58a7b8f8f7332ff348347512a14df08e3196f87647)
(br 135
(pk 8 27 0xa79b0f6e2025c732651ddad0f0afd87a04ba267a93c69ccad1df9415a9fd4771dfef84eb7d898087143c9e46d953b46bb056748793b278cdbf751195abb553daea961f6da1ea104994d6fb5d5dff22c9f68c04eb1335aec59f64ca3bf1b650f8d4605eb1550aecd6b618becc7509a5542d7ef932aecd631fac0aeeb9b16b7c1a336e8d859a732b57572a1e3889eb99d7be3309f3b37c15f29d2a9c6c70e2f4e643a13f92eaa1bb0ab582b0a1596304f5cc8dcd87f999c6729c73ca58c171bffa5dd0f3d1198edf06856aa32d41905c327a3b1206355c2baaecc60d538f46704027d638da9388f6c717cd575e4515d88d54588f84ba2e38d719970567471855d4824f2648e7625ac733cb)
(br 143
(pk 8 27 0x1d6054750903de9a1e993d88e50e165972e28e8f128759db7287d3b4616ca68c3b4fc0b9d5d2123ba654b52bad18885d4272a7f7143ce5821f4ece5df0ecd65938cff04e28b73c428e5a06315bbe2d04474d69fa8710899f655eb04bbc7113f1d575198b5ddbe13b1cc5a4fc88ea08c72c8ce6b6a237182eea7a63bf58ece96faea8e14dbfca14645309cb204bd84663f6238d87eabaf216f4d753ec7675c13af7c9b8b82c74a54638eacf5443b1dc361d43b094b542f4dbe27e266b2cb16a249e14d184e616158760b8a29dd4163a5bb)
(pk 9 37 0x2e84aeab734ac5f2ef52cca8a1f6344ea43bfe6b3fe7fbb8478a3b849976affac4f4b6f4d8e1e8b7b4311da1e41ca6477b41b8d90564299abb9ac148ec30b448efda5a416f93bba93b1598e6f9eadd0f448a63b351a645f535a80722913e9b7c582b1e9c68a1db2623813156e755f8a6146423965dcd6ff87c4ef90b18d4a1d903de9ac5755fa5afbdb36cd202b5ba2e058d7147505ff7daeaeee934bd30126fb67b538e31dd42db1d5d51c637cafd4d2d991a91458891c47453d055886a3375058bb6c093aaff3d761e9a9a967b8222f50b05b67a65abd3539898c726baafd4a0a175d9502b2e8ddd2aa3229d1d4b3d1a6fd622a0af56daecb6275bf58324d954cb94c4f5382a5aa1c4fd1d7edb5dbad4a2611b3d995b62ab706ba5dd0f36fec770a1e998a7bd8e649f84f31d6c239ef4c2a26d4352581299a43289cc47a3a9ba9c3eb1f57fdad07aeeba8ebb75a3))))
(pk 9 26 0x8d127c88fb638c89f60447650ab5afc6df2b2eea4d7d8c9afd23491d37d63d3c2b2636238aae28374d5043e31620fbb2c2cd6643ab1d14db2e23347534ef1abb13f2a23a32314c8aa36db2ee484e7c731e93aefc1118adee9a7b2d769dafc7532ee91700a9865b1c651c27be298d77dc9d63df734814f7df5a06dac0b732b58d113dc5e784cc6dd4ebbf08d75f772118f7dc267739ef27ebb0adbf0870f8e51c55cf6f9e8eed75d7ecbcd7820f4f547cf09bed4cfb2995072adfdd7577bb93f4ca65cc73dd6ce51aacec23aeaa61d85671bd426769c4fc53a298a34494f4129ee9af7529c8fe23fc5b6593c8254152968d4ebf01455b7580d74b23fea9966a264b4e5eb18c9fb0c754d0eb8d02957094ee50305beb462c2a1c4c57350a0aeb963fc32556bf704cb26b41634bc7419066e269ebf053dc085db68db254e0c9561d323fc262fdf16d1cb73d0ee1e09)))))
(br 115
(br 95
(pk 7 35 0x9a0d3d6cbc125941e44f61599e3b29e771d29053f85eaa45307b16a65b2ac69d9aa31a91b86ec2f23f6317140ebf2bb6558d3b462f0b1f1a948be1e16f36d45d4e35d58cb2edb77a6518095cee00d1aca85b265358078bc87f595e512f639f63528766a9e0bd385aed3711f7ea5b721eb8b642c454e1464de4da8ffdba1ea761db2892ee656dbc6540e5080b58235df)
(br 158
(pk 8 20 0xe8749ec3057720a694a1edb051d85bbc8e1d0ec882bf70ee25a69c97fb6c4ec39143d92ef23a30751e9c050369d76f891dc48e1add919d01a3a0a6941f7122ef089a5486952278a0ac173b34691de7914ad6dbbdee6a82c9538291c3cb5cbc36c5351dcff1d0b018d3c128e2753829fc8e6c04229b34bd42ee16f91bcf2b8c3e7876d7412ba76d96d5b9df1481c294bdccf4633dae6b22f56a0d5b587b88051b1a5fe9b297792d570ec6a3686c726ef13f5c27b253602890ed3bf527843bbcd23b2e57634af24fc3b1d30b885ff4ee072276423cb5b2c6c6cc9056b77f3)
(br 165
(br 134
(pk 6 20 0x18db4d4ac6b1d323fd1b1385c3fc4ca78d60c030f2bca9c1d5dc24bab10bb658d3480b03d4e9d94fc91aa763aa9ca7ac8c95b4cdf869c68b2ee13e9ca7ce6d9005a94c1c78a79ae4ff3)
(pk 9 26 0xba8236e72e4f0bb259e8789b88db8a2270ba1e7b651fc0804ca1305edd8d0494f643f5fb90f8a6909dfc7f71de6e130509f90e4ed36135d47797048631134db8eecf0ff14e7a36a5a0f27a765b36c453bb7348a44d5c5b016a2bf98af15c9747f090dc5b774784c2e13f1689daf4e4780275dc095734a6c77a7018aec70ea529dcc87ff713ba764294ec9ec0f5634da280f3cd7d4088faa21770a9ecf0b43e0d348789e4caa2a79dc054b1a49c53c89ffba35d4fc69eabab97dc6345e9ce13bf5cb6a75d53990f6af7cf52c1a96b25516ba9c29f51131b6d79de07981ecf9906eba138789d8f9d30f5451e9910ec93202b66bb24c0f2bcefcdfca713fd8c353894fc5a0e66b061fe365e0f79fac54a2206e43aeca732d85df2276506a2ea5113f93b83c9eef29ee5e681267b2427c7bcd1b2c9fea71dc5713a8a65065d67670e345449fec65c4a23dc9e9979e2d2db907b1179fc75694e6c8741d62ba2733cc764393f6b8854e8333d645ccf992778d09ea25beb0c72ead49e67aa30f21f8b487a7e15c9ec941ee59d93b544586afe3527c19512a2bad5dfae395b5bb8ade47))
(br 74
(pk 8 26 0x36a3918f776c8ad6e6cfc4bb40e130d9b31b31c9a1ae5c77f92ee9c17164d40e8f9b19f34287f81de683dae8326e7b6d1ede7bc81cd6fc3a3b036ff9dd87eb014503abfbb82bfe098ff3cfcbbd32f37a6e5dd60231cfe72eeff5fe78286dbcdb3f8d489af038d4e24c8eaf353b3cdfded93ac7484cf77cd88f439d63b7e1d75f29b2473547e188ff1224764791edebf02060560685ba81df12cb6415eb8e80fb8778aef3485b7d05ee059b82f1ed92c80a9209de38c50179885b66aeb6f88b9e319dd4eb8a65b2da0e9c9a38cf5d3b88b6add051e5d8a207f591f03bdccf523b8183ca74180a07292e2de9f84ddda0dfae9b65ff117baecb834743b3782a687975b0e7711d376dca26132a628088b6d04b79ad97c5be44a39abfb9)
(pk 8 32 0x4d1dc3b8704f15b1c40ec3bbcda1e67e07a65a9710a3d8da8efee6f29e1cd92a898e997b75c419a3b26cee378ecae990209fae63a0f0fb85cb94f0b2b8763581c658237815fbfed98f365489e7790ec9fb64e19b29cc1d8b1d292bbd628df4e26d8b5b2f32bbe281cda820d1d6a6f26428df4e23dd9fc44634d1d15aeabf70b21cf32f4edcbbe3b7deab70b64715a96b70f2037c75d5bed4d20d6ea0341e3b0397136cbd1cba9b28e3a8db7dcb80d6e895fa6a65d26b52badb4dff39b106ee045f80dac10d4e4c3c8c61a4dd38d29aa56f005a9079df715c8ee17a8afee778b0cc9afd068db7c53e6b25750b2d00976dea43b11b53cba1cdbcadd8e83384766af544827365d2f14ff3239b62b9)))))
(br 111
(br 106
(br 165
(br 215
(pk 6 21 0x30e96312c55cbb796b89fce3111de9c83ce87765de05709372a7188b90ea319943de5162ad3ceceb1d0bba89de59782b0f6a09cd)
(br 160
(pk 5 11 0x72e1b9379fc743d5d472076a7bc3cca7df5a293b2f)
(br 237
(pk 8 28 0x1d2ba5b0bb7b5c7aef236a78d7279c9afcc0f6a2764fc384f164efe4cd72cabc8f193c2a1e3b9973b2dd38efd71d57e8f143cd71a13c27eb85d0f5fa91cacee31858757b15e54f61ccba72783d278c907d761fd84f2bc86535360a52c69c6d72ddc430e9b7be2dfb1329dc281c2e272a6b8bcfea7292db0c75634323f93674afb465b168ea7f052785ede5246caec8a437951e82afd6ea7d73530e7798d3afb7774bda4f14ff63a89e19b8aab0c289f117659ab856e163d9d9b6ef7c4141755b706bd84efb5f9fc75deb64ecfe2f7b1b1acb2eb07a69a6658591dae6a2f878d717a3cd94ef7379b65ecb4d29e7f4db0f640c16d1b776c93cb898b4af22b4ef631cbd97f9619fb1b655ec6d943cea25896d3ba730b20795e4f6539546c4b29e155938c323afb687)
(pk 8 19 0x27bb853fedf7e3065c669faeb75f8f18bd1e6c83cb2579478bd8ca834d7f68142baf0f618458db89f65d75c1a718ebbd543a8e229b131d2de83aea3a34daeef1eade76061e84f6b92d9d896fd94e5996b70b8f5713a7b86aa8192d5c592c3ad99277c68ee2f1e8e8e231834b62aa1ce5c74e0885c7bd39e9fd969a4761b1a9b03d902296ba5af3b4d030996c9dc3c9f95e4eec6845712a3ba3b5))))
(pk 9 32 0x1668ba03be1add64a3602237e377c0ef5c68ee69bda136c82b8934a3a768a4d31b711782bd778d3b6f31b4ecb18d73ee6fb1aa74d9edd77b869f62c3a997bf550f1dca71d5e317a0b977a6dae87b8cf752165aa762152b6534b6babed7e0af275df72b84b2bf7dfb198d7b4b283d75cb2b1ac88bf5b71bd43a71b90bc59345d04d787a9c3a3acb2f91d35d752fc5c215afd8d349ac454f966bc0e38ea82d498d38c14a7dcc96fcd9511c36b94e5ad5527f8c2d12b8b0ed92cba5629d8a82ce96d87b7cc386b55add25e26c0e4e1aeeef6bfe69552ca77038a9105b7efc3a87a76aae32fdde2f2e7344ecaa96c3c57e476a6f87409ac8877af217f711582addea3191c59ae3a965c617d56f22447d78a075ebdf1d735bc45b2593ac2becdfc6aae587db78105f7279523278c9b83b5a34cd2f9f1965129bc0e4fc2c6b8b25871ebf78d17afd0444896a09fde0f2efdb553527e4def21720f7e4d3a2203be35137df23cd010a6fcec9a2f29fb2634a8db7778c2c61736ae20d415fb2455b2aac6a76e309bae3f67f46ca786455cadf178db22217dcdf06bc6a447a72ac53d))
(br 158
(pk 6 24 0x67460b3711edbac2e01948e9c89f4e7b817b1a6fec8b5507bd5be4717a766f91c75b48a6d778e91e0afc16d4270eeccd0331da7d911a9453546e64530f)
(br 100
(br 102
(pk 8 26 0x35cb9b5fc6bffb77ab1a0d5135e2445bfb89ec73243d711bcaa658d419d265a8a4dee30f1c3cd673f6c6a0afc7587352799618e2b1c63ec8638ea65d9cd4b5543e8775a939ba730dc45aa134f143d47a53253be4c8fb029e3ae71afc4488d8f038293c0b967f6fb65d22f470c991464f59f9b4d5175d1c3bbe1d72d122f37d3f1375c2c6e30eb548a27a90b14b7b398163470f89d1596f706b1691859bc9fa24a7ecd7830889c9ff4aa237ccbb823f1fdbbcd5b235893ed8e820bdf224defb1d31e6804c78a326fb9931)
(pk 9 35 0x143fcd9b4758720fbe5d4d36cbd5f68337903f5a0f0f2161f473ac084f2f11e29be0a4e37d382785f73bd8d6ca96eb115f884fe6484f3efc78d758c77f2fe3634d360759fa64c6f4cd815e34e97ee31fc7cc68141a398d83c2640f1223d3a0803716f2e227ef8753f11cbc64c3d58e2b4ccdaa27188e5ea580d67ed69adf2238109a6b504f969a98948de5315c9ff32c1a778af2665326ef3d8e69c85fdb39bdaaa014d3a1be9ee27fc40fbf719d6bf1d6b21ed4ff9adbe207f4913ecd7645ffbcd951ae16ba463b5ceab727eaab884d0f36c1b0bb57b43ba961b547bce5c4e315d503c2c6b32351d50f0a1d5bc3ff0e11ce94a1eb89c699a7027bab1c263a31f1ac90b9a88f870b29c289faa21711139994edfb23da6b925443e64de83016b8847513d14c761ce548718f3c81b2f0bdf8543a72a5de77e5afd1554522d8d18d2a1534d465f79a9c46a72fafec65f8c574034b758545dbc81c27526f3a84e310939b8406bf1c95634176f14edfde25b4f322feeae12798d151678ca4ffdb32d7e03109b703b94051c81ca57563fda3))
(pk 9 37 0x46186e5b68dec689ef7a85a966b410ce29fcf7173dc2764e65beac6335c512776c95a81ded8719c4f52c47515cd750b35a09518af630ef15717fcc71c9aea46f6a076ca973c8ee2af6306d4be93f8c88d878788a0c8a770b8abace4c9a1edb0141d75da9de2d9291d192c8d7ad4abf1168169a2f12c64b21f3fafd4aeb10e44e730eb96da363a4550664daa95d672db46e7600a6a6e32ef72aa8a9930b5c5b7f6c961c2e3999df6f1549e8e1eeef3a7227846553caa227ae828644b5cd4b5d72cd67f079156fae63a7dab4fe27f5881d18b1152828a7dcd239a84f7719a0d363d97898270e8cbac196bfd84c54465dca77d1b528ff0bb69c60e596312ce1d4b758cc453227467dfb987db3f84387bd4519ff65be823efbcdec90b0d3ba310f94afb418731edfbc96c8264e32c4e873ee3628aaa309da79ed23107efdc2cdedf9974950a907dae30defb46f73fb7c9e2a98727a32f12d41e26fb0807130e44e8734b5d32ebc3b7dd2168e0c7de761514fd8b8261ff64d961cbc68b4a8f5e47fc5a4eef264b5485c38dbca53f41e8dbe23eba0baddc776488caa082858bd338d01a7))))
(br 106
(pk 8 31 0x18a50ff7351d1a48fed7e65f755759fc7dfbc0e13eec3b1e5630909f3b29eef43d5cfb0ac0e15919fc740683c4f4785d7561db33623350225af4dde7f5d4630ddd278e3a8968f574709da35d50835367775e794f21ed454399787717ae683d04b202b88250f47d7104f58d0104c53dc5e4789155aef82a142d3b02ebb7e681fff6df13888eadd05125217cf1966a76f9456d08fecd48e6d61dbe2f454d4ed12e4470111368ea769a4788b64e30a40fae891c28d5c5c6a856035d474c1b1fe69ee906828aa3daed961c5e9a9d91bb834c8e5f142aaa07577171548c8476faaab8d312df2bb04a6ebab5c063addc06c69523395b94b3d36a631a14a63b)
(br 155
(pk 4 12 0x31bbe3a5b850f89e6c7a15bdd0f34864c7)
(br 141
(pk 6 21 0x245e5d771513be5540652895daea02bfcc9afd3b14f2a9970fb3c744f6bb0e8a83d76baa6e89190247a3a8c6d72b7)
(br 140
(pk 1 0 0x45)
(br 91
(pk 3 6 0x124f6ba3be43b15)
(br 95
(pk 7 24 0x723d759d6e30b7b82f71013971a6cbfca782e729b9b6a398a2727ca9719ee042c299efbe1065719d8248dc3d9656158623bfb91570ec879d303eecaa83ec61f165c72b522bdb99f57dc3bdc4285bf2eae9db8c2ff57c68564cb8180a46dd60357dcd29b02b91d41dd4553116e6287aea02ae27e3e17758b5d862326ae87fb1887b8e074618e0f)
(pk 9 35 0x1873c6eb0fbb778dcaf93ba4871d0f9933139113280859ebaa4ffdcfe3bc5460b8247c481edc451557ca3d74f6ebc9c65fe27bac5a6c2e4d80a64321201ba84d98dc7643df71541a2dd792ff4b6760cc3c6a18fddf6e5d0787d750b9d634bc9831d4a960d1e8963a1bffa6f263977b29c0f2649cbc9cec710113381e0d5db1b1e062e387a0fbafb8327adf7f630ad5314e56a799f3622a76eef635d4bfc568c010f4c51ed4331216e8dc3eee55c3d1d03077461de6dde288d372eab7113c0406194b42b3141eeb34b1abab5d04312e22078baa9dc9fa6cd29635d5c6cb2b7b1a793adef3d5c771cc4f03de9317599445378d1b26943edc1a279958d5cd7e995d636023eee3f26ca1f1e4c8c99fae0335d1ea7fb9f67bcb7c63c6836e7b29e1665110177aeae56b70e19e53f68f015cc3253fdc5727b0ee43b0a471744db51fd1d0785c9b3a5dab9ef90118e53c8e32559d94ab96f12554da778d1c70f6bbc603230ee072ea2ecdc79cb0e2bc574a1e270ed04327da96d1fc621983)))))))))))))
(br 134
(br 156
(br 143
(pk 7 31 0x430975f3bc7c69eda3648bf74464f19834ffdb99efeb993f7e223abb4152159a3b848411f435450f048877664a1b302a86e17b2355ab2e87ebc2a2e156b166ee3355ae9183f4eaf1fe1885c3e9dafd3e5f77ef49f77c3de310e0c18358ef7a08569d9a86462604cbe64c7be957cd4729d353b5d5f177948b11c47169f7784f832ae6c78525426f357)
(br 133
(pk 5 12 0x551e96fc21fbfed907fed752eab43de50c7698cb5ee7)
(br 155
(pk 8 25 0x57cd128c7525c7bc9410ed3b78cda3d048b3664f21f06df60dc9eee43f3c77c6936a71d0ec1a3d17d1e89f6131f8133a598d33925d3b145e64659ccb567ae20d2f8f4827c44ca80a263f433c6b9a0835122a9d8766a0ab753d5932d1739187fb227cf4122a1f144432e89a30ed366cd58ef8d345574e3573d9bc6898320a6506772cb5ab709c79560c7bdfff3099f18f29e6a9b73818fbdb2ffaeeaee64d94f37f8e26e6f665dba82bcb8fd6e0fc265ff186d0d73c11615218587ef3af)
(pk 9 26 0x15de7747aead730c15ae878a8b0191abc2643c2e70b5bbc8d93da28f345ec2c16ee32c128724f1c16e11101af21f322bca277a8f3867cd8d31bfd710ecc747ab82a080bbd7518dad09abc8ea8457e82330680c033ae967bec1412aa8f39cf5b41711955f0e5b48c2e0c462eddc4b2b59e0dbcd1b2fabc8c44ebec3797712d198862c9cca87a31212ea359d7201dc4a88ee2e663685e0808d7550c6b10cd657aa9ac588f64436c6b9ae2ee47e78d7de01c33682eae358fc5985bbbd9ad723440cc91b0b13395d58894663b653b0b2d3112d7d2baf4d0f6f4c754427c7b242ebc47323fcbf3510ceb0d76729d95c2ecc3b9d4c84d4e576b85aff1ae26ba177312d4601eb9a9da2c92ba3c2ee23cd1f78f48f05c53fd3c91f8ee0fc4dde3d7987d2d57c1e70f1c1575547e05b5fc66a9e7ccf6b885c3d235f0b0567da6aa9b8dfeee07e3997dd253d71359970b19e383cd1c93c7b25587e6667d3866cf570fbf1b3cda0daa225b1abaa76b07e091d397b6c8ccaeabde0bef4c70eeaf321ad763a83f859ccd4da62d72571307a4f1b377e79b47))))
(br 102
(br 98
(pk 6 30 0x1370bfdf062a3313d76d43e239a3522d96497f8240ac3c45ab3cbeb24ddebc659c141eeb225a275ebbb993710a8551fd9f614faae15d12f6aeaaabb77825716bbba3a185bdc3f)
(br 133
(pk 6 23 0xee392a64e686f347f789c44bb756b9770c3daf550f465c35a6a587c4e79dd57b2c58bef321bf99fea0e56d7d122fbb9d32feaed187e570141)
(br 105
(pk 8 30 0xbb7d6aeb0f9936d4ed9e63803eecb4d0489d0d754ec9f9b47fb65ab3d66995598eb63ba7cb2ab1529e1587dc272f7f89f4cd710ec75fdaa218b18d51a0f09fa7d3439b2cb3d767334f1d41253ccf2a18c49664f0aec8bfd6867d83cc75c43b2aeabde1e0a8439a9127513db286b3199dd3b13d45864d10f5f2184b63592437be7beaa935f49eb621af126bd853dc35c355824a791abdb22ad187a0f4edf596bb198b0b3d1051994f1577b3d71432f80abd07bdc2cf436d58b662338f)
(br 84
(pk 8 25 0x77fa75dd5def4d81e0a23a309cda0a5743da98ed11dca8f4fa0446fa1dba98eb88287c1f029f157f0aa86d474d29f21e8d04c4435c73cc98552b80aeda91c29eae742b06a1a7c31cb5c47fb3d0f7b19ed70c6191df73ca79ddae2c32d717af2ad9dcfbd736805c6238b3dbd35f008ee87345f17f5cd3c05e9acd515d97f94f1d3dbefb986f73d8eabb41e9f1ea694f7d30db63c3bfd33)
(pk 9 30 0x62af15e44056ef52edaa1bbb2479bbceab62dc3cfac718b45ac17711a868d4767580c1e11c07eb263519fba7cfa8c02b368889e8d6143a551647862182feae21d9510c2c3ebb779f5ec75ee2ff8787657a35d4172c4ec5bdd7cc3218fcfa17c58bbde1650b3ebd6df51d753d5f4290f057f4aa7c0a01faf8a3c21d756b44f27ebb7a8c653c663a9f77fb8f70a05163a7f0faed7577a7f2c6b474629f5b1583c17d42754741e39311df50f1d7caeda93f368e9b45517bbd97616dde6ad67432b515857ec660d1ec07acfada64850ee83d73e96a1823f6cc43cc518ba83caf74780a7d07ae687aedf4f417daaec7a2c8e0b774f9ecdb8623218fcbb0b1d31e8c5d61dbe20d72a761f4f919b45f2a21e5d5eb82191c3e3a683c7fbd834b279c3cb3fa04d44a898886b33a79e78b2c98eeda2fcb487ad8db1fae461d87ef757cd)))))
(br 96
(br 180
(pk 9 34 0x15344be2a4d460a63907cae123a19d2fb6d08e0c69475b11d7426154198e158351213435cc3eb734a7dac462c230a624185834143b04df90f3d27ea86243c2fb8babb394ca38bf343b31df609a718e4bcd8b69f1eaba3c29e8e16f7016aa53d13f68f9b469f41151e977b21d8fc2b91d56645d3879ad6e8f6357459d2ee4ccd8760b2793cc19ee7f1d5da7d067b4d9df5c573d0c61e91eb8c47e0b74b6e191270adc3f435fa0cd5540fe6951e918c5eff4a7238473f819a96cbc41681362276dafdcace66b435d2b85a3f2c78cba9b5fba7e65d3326db417d796734c90c7b1f1ad9575474106825735b8a8b69b72aa35bec3b31d7e143ba3bf89c57310a9e8d51a7c47962e9b53fae21c1350507f9cc826272461dcd118d428d5362daea71ea7c3f55e50d50c8c3b551e94f16f2d1e9b41e310c48e9e0eac3c64b9890f78de99c6db1d6b98e4ba65ec6beba709cafc4e6c6ba3a4bb2e0f539fd063bc78ff7d01b72cb7dad8d8de982a1a35da087ea135a9)
(br 174
(pk 9 28 0x1644325a2686b2b357b0d567b1669e1e3fc43d64585ff0f13a366a0ab321eb36210d1f088755360b5720db42a4b8fc0dd67368e276b323fa7bd320f6989c168dfe7b7fc9fb11d06c479b2b9b57e3e0a8b20dff79837ed5b07e4313564583f627b4f962b73c459963afe673f4fa0d922c8993e6ff1882b58bef30b2626b5f8b5d8f4c972b4deaa4d72302d6f2c74f665a909a7c16d6591eb6455a3aa6585ad37aaeaab4fb1bc23ad6e8443553585b50f6839a3e9b1670cab0b570066bd7552b955863c71edd6cabd962c6b7f6f4559b37f9ae3e132191a39565f2388f36daee0fc23ada6f5c262a5f05d5198e9568c469b062de190686419e9b4163fc128798e8941acd76c31cad87ebf53e30139a9f5f9180cc71d34b84ae23b7358d69a8e7c55467965b81396bfc8335722b8fa188e2c0b471e91b2d07e31894fd)
(br 186
(br 135
(pk 6 20 0x1af5bbbe28f5b95cb70ab6bf0fb2c27463587e2d8efad50e7b0a1f176c8f4473623a74d236a1c050b775b5f154593ba717dadf4743f50a6db29f46fccb313)
(br 171
(pk 7 22 0x1f5aaea270fa0f2d8a86d43830520c1459067b0b4faad572c3178e41af9afe6b76c95f2dca2a33350ed55073d8eafd75284868ffa7d0b1f1e3ab91c01eb8dd9f47e2e16686374b4c90518ad97e64fa9aaa472ce3c5921d94f326577992e161f886544c170f8e38f1fe6d6c87e83d1b79b44ae3d2d97d485705295bc3)
(pk 9 30 0xd74da0c835b1fed9025f4633252036376c8b8be26098f9b221218a2a5b94d61085a30b68c5cfe0fbcc2ee53d5085babeb08429570c9abe13bea93db9762ba828773995f711997d6995c2d86aa31150c7e88e3e2e9b279210db4283df60c830f91dfc9b3e0509f56a741e838ea5ab3b4d716351c86b11541adce41796479a85fe9e73ed623883f5dad626d3cfe8d62e1f4fbd80afa2e1f4daacae9f358591d5fb2598982ea48f101c5c368c80ecb0b1a0f36ad352c8e1f4d5588face4175f109fd1b61a6d769f3da0c27bd17d36eb279fa5a73554a474173d0f86bae8db2132adb7feee1e8e3358d539ac66ce653cbbaf41eaa9b0fa39361e0b9d26e64269f418834fadcea1935e6be3126b9150ef5f96659acbf0fc5a6426ba8c4e4b62a8921fd07e990c7ea696ebb17460e56c2ebea42ec58c44e9f150fd42b787e3)))
(br 163
(pk 0 0 0x0)
(br 198
(pk 9 34 0xb3e8718269fa821db1a8d9a4f6b8bcd6e21eb68b6cbe062ab4e7b0eeae7f2caf2a5541198253e8f13d4e1603f705def6606adf0cda61ab8ebcb0b523dc62af0a2a5231bd47e7d7f05c65abfada20dface6b897dea528602fbb93dc2d04da43290dd54be7a65bdd7141b0c2f761f46e271675858b6628f4faedf55e2e14e2fee56bad77eaa58b7539618c19eefe3ad4beb932734355a31489dea173da3cfb7541391f06e1f55a0c8e6c106065b06acc371ed739beba1b647a721daac53af8b5b96f3606a6df43b0ac9b1fa854b7daea59a3dec4e72da0b310b7075e5585be887046d1f84f5e6510cab1c6dc2e9c166b60da66b8bcbd887b6f716cc5751ecab15af8b8063d598c4372d8597c6d9b5c5f66453db88615568f0c6bc510fd36d747343d8b152de68c4ab6d3910c8cf4030beb0591d79fc17bb7b8b73f9ec5bfbaf0189d423d0eda2aa73f4878550cbef4c0a977ba3e642645829fcccc70edf4e571570b62d56eb1e9ecaebb47a870ec570cc30b78732279b4bf362795b10eccffb26bc2da218c3c3fd7c8fc37a6d94dc1b5)
(pk 8 31 0x831ab5adce462275f94ffa2a3d4cbcc2ebb05e69b4267481b09eb329b54b2dbed66bb39579aea73d09f564ddb2aa31c899addde343137c60dde3fa0b0f15ab7230c57eb8fda1e26ef42eb25c5b5557c9a3e3555ab87d593ba3390b87c7aa4eb0abd62719715632e0ddfaed37c62cab1bfd3475ed2378e6c1335859490d547e5f86bab160a3f8a9ad0aec710989cfae42757cd39576fa2e4d1f1350cf43f822eda8d45e181fa35a677634b6a1579ed061f138e94f965bbac3eb4d762c75bb89c63f4171e2dcd4120cf4619888ce27b018343e6b72bad053576cb7d151721e3bfd6a30c2a9c635d4e3b5a1f5db9475f596130b3957f7))))))
(br 90
(br 186
(br 92
(pk 8 25 0x2305fd07523b4cad01be7ff8b968b7dfd3d4282aa3111658f46e2fa7c2dec2f8bb68e7172bc7aa1554b5de5ff36a3e8bcd95e27eaf173977a7c55ac09680e568e679f78bcb7a7bb45a8e23abcff8b9b5b19e68dab8bf5102dce524fd11045c9acb05d191c84caf952c17db0d6bd97ca57bd847176b14956f52d114fbbda28621a088664d7f38c4e74fc665394e862a3d4ed7d3706419ac6b5ef365a37569908d7c46866d13)
(br 62
(pk 9 32 0x26557ca5f13df4863aaf05117bbcd4b75b2c77fa84447555589fd0415d75639554d856ffa3c4f5385ad8c685bfe993947b5e73cc9b5082f3fd4b4b3c30588fe6be12cc475adfe96ed416bc577398c56fa9f4d5515095d56ef6be58d42c17ddac6b9f0e7951eb88c5eee761abc42f346105a95d4e0ab1231683d3e3aef7bbea0eff86ea8a84f43d1f69ef325c146306ae6891d5b95ae17a9cbe43e9f2d9afcebb36bbc215f119e95d5147b458616a43d4fbe886698635cca4ffeb9ce7ce6472b447f6935bd73b68fbbd3a87512e4f04aa88ea7d39f5ac448cfc4b8c6751d1c99e3cf12cc4383b348c2cbcd79f66d3b0eaae73a189e4ea29e31b2ccbae635078e6163166750414a596fa9aeb53b1abb3fbc731b9cc53d7dc4b38955f329d960aeb26d9d09243b0ca42caefabb39f87cf1c623321a0ffc634059ae74327ef36a83d554e1f5b948e37982fd0b5d58631449cf664105739fc635394bd5075091d753d4b736b5de8a6243a5e40b36bc4761cd8fe47ab18d4b8255d6ce759fb8b61acda3a68f4ad4eca57c3a7a0e5f7b54393f232b475198f566ab29ec3992acdafa569ad42432f8cdd75117)
(br 42
(br 212
(pk 8 25 0x6b4ed753fa0baca7815aaa22d999768621fd05a3188247d6b35af46cd131adb7baaf9bd8e7a1231339c86ae05dd55e57552b54906d1290b09abc12da2bdaca7a960946c8d062a2d652a5a6cce3c338f81456d788e2ca7cb269d4b746179db09ea733bdca890de9ebe2d8eaa895f1bfa23c675736c320a91921daa28f232794f6da6f9c4b8678df98862dd5b2d5c7b6d9b414d4e7e569a7a3c74c3e09ff8b8ad55365d05ca22d2382e7505fe8adaf3ec19365f6a1d7fef6b241279cb551293d)
(pk 9 33 0x7d2ec2b6bfebbd36c32f82ed56cafe754457c079695ea5966355c31d10988ed7faf70dd438ad6b0ce757c8d3e6d7874db4a736c6c3d09269aa0f658891c21c726eb1e94f46def3c4832da69acb443ef10e64afab20e6d8618eb62da5c754ed7c1d2798db893f61d4421b5554d97df2bb2bd1d4e1f7bb2d323d330be2e6d619acfa757cbd82e094ca36ae738097f6ba189906e5052f91cf6ab1fcd64bada6426f765e88bbeb1ebe5a2ef2f90d4d08454277c1c78e7f02b69eaf30d07d5eb95f124df595d73395c4a78d7ce8ef717d362ecb550d7ae89fa23c6c75fd52296d00e68f7ccc31ad78c619cda653ea8c7919426d3dabd865f559cf36f91b4595af19f7dca4ebcb3ac2c2a967da75541e1e769a952c80fd6b3f4ca30d60dee83d96f35d91bf95e6d9a34f799e86a7f18e35b6f729037db46fa091e95a2e16c145c747a52cb5710c4c223e7d4d73b0c8de71fff))
(pk 8 25 0x15a79f79f1fa0b8511facfb6ef939fbef9bbd71155b9cbd51263b24feeb4c8975f588c66ceb73a93bd96fa61ab9d1ee7c69e17f709b7b2da5a220dd8d83bd4635521f9a640ab74d95d32969e399859cdf9aedf5f2ef4b5321d9455110cc469e263d7cf445b4ca0d5109adcf62abe557caec2ebda853ecd2d2b9e6eb3a98d5b284753cd423ab503428b66a74c4783caf171790573b16fe2efd72cc5beb41eef8315fcea4b379a7dde57cb17c86d8c478f23ea22dcc95159b9c4c33636e34876b))))
(br 174
(pk 8 31 0x17c50ad8c5b27b46c284d6d1b054fa6badff1895dd2d963412bb2e2a1884c54ffa209eb809ec02316b1ad0756862304808c5f69c16d7e362c35ab20d0db416dad591bdc47754d188ebea9c273617da25909a37a85828765ac682573598ccf66d552b80bea90461bbfbacd6c5a0a0d6b8ab95bd43293d88f645b024f19a0244d66d936c6f9c356d2c95dbd293d14b9dff3d94f5995f0c6d817dc8d4e74e58bf34f71665a7c7d6ce950a39aedb7c9bd82cb71b0756d4815b6bc012d30dd1cf615937bb0518adc015b5db78b5a7c471655b9e0f658d7dc47721ad6ffe2a5bb974646d3baa39658e4c5732ba7d48d57675bdb688eeb7fc74d4f45b1890d07cd1699b4f7ce71bdd963da3a69185fdf3)
(br 76
(pk 0 0 0x0)
(br 192
(pk 8 30 0x5baf8521b7959edaec3ea59acaefa2dd7faceb10d1f3886f7aa9b3cf0c72f7b9846be6677baeacaa462c033e8bbbc52e609ee7473ae6abf39a23d91c85d54710dc12c30292d561f7b39d363cf73fa09e9f65246284d6c123eb29ee710896bb39287dca1a59a42cd7f47b659d7094354756d87cfa7a9b5e17c7c2e8f70aa859ed4b35a6caef77d57b0cc49aef17e095c74feaf296d1e6237f5b0bbdc5f9b47b0c4b9cf3883430573b69ce4643bb3ccf421b5829febdbc8effb0bbd8f35beb26c9bf920fbc26af0191d539c6b2bfd85c8d54595e32f5b9ce4ab429b1e8662e358b23034c7eb5)
(pk 8 27 0x264d741cd4326c7957e69b3ce9c2c8f3685abb0c41b5e7008ab5c4f4d8cfe8165dcdb64665932a0d5aa87cfee536cff8d470b6879613c86c30913c8e50e84f1c3e9a167b198c5b226521e9e17fecc571deb970cba97d3edaa6a0c2c8e2fa7ea8166c5bab16f0c439e213c31338f29c13b4d1efe3ff39f7b261ae99c9aa691cffe68c2b82b7bd741ec8747a252d4120f1cc751fcc2fa39984d7318adc5419a3856135c47447c6a19568fa77383a87f48fcb294fb58a5bcad32bae63a824db54d4f86e83a65f486833d)))))
(br 94
(pk 6 23 0x186e94d96d5cc5e358a9c7a0e6a774a0b1a83334f956048c0afb239185cd668a7ac9487ef765a76fa27bcdceaf)
(br 180
(pk 8 32 0xbf7d9ec626d34f5d3c4d75426b4f91c74723f91d18c4556df431156a1d956663fca78f694f6b829e9fd84efff4932f716aa7345ae5b7dcd25a1347134abd9ad0ce95c45c7953b4fbea0d1a1ef1a9d3c88e688eda233a53cbfd75ae1de34837d7b8591d567d86226168c3b1199ec87d728663a9c373d89d96169f5d10cabdd5cfa1d5b0ec4357199ac8e838b15f29e1bb7bf6042304d1cd404f659430902afb2eb70dd7efaaa53e589ba5a2c694f5d8251a910da26b3491c9db2b6465462a52021df39a2ab3c736ac4ae53d3cbe809f662094d5d6cb9c362b88ebe139b0e5ac8d55061cdeef1adc2c627b152929e890ed74af863d)
(br 82
(pk 0 0 0x0)
(br 135
(pk 6 21 0x3a7cc3f0b9fd7f1213155578d06823353846f322be79cd95f86227ccbfa21191010ba6a6c661fa08e9a943ce9db0de6ffad8455f6211fa57)
(pk 9 32 0x69eb6eb4f8c418e8acc742d98b5a7c1b16e84bc8e985e764eb57a85b32d3a454ce7cebaa119ce43f4d898b6af3a86221ad843311355fa09886314f86e50d7b653b1ccd3c134f11169e3a367f188ecbe8839a906f7a39c4c50ab575b6313f827bd5b1bfcf4fa45bb4c0de89cfc5bffdf95ed94ec088e4310e687ecb32ebc431320fe9f66fc64ddb21fa7ca417f496bc6d9130ec053b331ff094fbaec464af948f44eb37394e0d4ab8e0dfe8e9f6cce573f22455cf9cce43f20fc6231f051339c13e9d936431b346d07b5d8d0fdcae71e93ce96b07d492e9da192d09618e926ef4c5429e41b739ac8e1fbc6356c84d7ac4319f20db45bc1ce346f55982497055546c4c6672e51eabda2d94fac43f61a9c471e82b2cd5ff2267df45a6c26da89b2d34761a91e6e0a3ad626d1d35f263d3953a793c76594b5cbeaf0efc7e62fcfe351df9815939c7fdf4d3c4c4d968abac2fe992d9e4d686c68f48c7d43688587d35bd5085c624609b339c36689341cdabea1aa9e38c4661664af9481b46b6009435b4716e69f44c3b199b4a42d063d65f8cc93c68da2d70ecda57ab2ac09e79b1ad34da5d93bac7a1fb1087d73e2b57e52460b864b53ee7d999)))))))))
(br 146
(br 102
(br 120
(br 121
(pk 8 25 0xcb3e48df5caa58e88c2cddff5d3eef9a42bbd558d72887e0fcecd0ef35bf3e235fe7d14dacf43d4d7c97f94d960789a53e3726eb33b824e9a5810b23bfb49c129e437348120421a89f69dafc3764b7f44e135a584f746bbbaeb3e6bb58776a7b14096f487957489e5b44c196e5d6696f7efa453d729f5ac1429d5ab87a8347624519ce825bcbcfd148d4b1f65745be0ad43da30acf9a515e60ad6ace69a2d72b80eea3d9357ea7b90eed16a7126aff1665ffaf9672816b95ab28d453cb334e68e2babe9bc9a1427354605f3f0ed2c46cabf9bae6659ca4ef44d26b0fe2a0c56ac3bb7daa6e546256674d2c09565452c6d54b15418d77c05e67bde27946b9914e827348a2c60afbe3)
(br 104
(pk 7 27 0x5bd317f79e98fdf2604887df0ac4b5facfc593fde315225dcc72a26bd2ba9519d877aa2834ece42793ba898eb243c761fb7a245909df4f178c8dec6a1fef2718883f537b59e09fbe028287aa22a9d88a6ade2a74d126b8280bbae27194ded78c8fecd7c9)
(br 139
(br 155
(pk 7 21 0x2fd144b13dd9b0ddea15d4061fbed14d716357fcf38b4b31a0bdf457d9ae3f5d49cfafb159ae6bc578dea742f77a330c767c6afa28abde66b8dc2d06041ddf2a45643a84e30f2226f8b155b)
(pk 9 26 0x15da446742d3b5532f959f14aae90b18a21ff99aec327ef57b9a56f7537a46b161bdd75651d3aff43bc5ba384678a4619dede7e2885851ba8d7f40966fb1a476289f8b09b3e964ede6cf329c95c9f859133c2d6e52fcc29ed04b38eb88df8c98a1e4d6b659afd1306231d2a3ddae893bb8506f518cca722a1afdc03de9c896532ff2c9d02f90b72b6582869a29aff4142707059c988ef81fadf5cf62a570277c5733858ae26231bd3b14266b0b050ee7874cfca1fe45073e116787e5e6f9ad66388245119d757c995f65bd74ec0d0f3be728b06ef906d2ca1cdf13c3fd7556bf737ca8d720e741a090b5cdd3ee2a047beb808d35cce335d6e3f0ecd72a15aa91cdc1f9d22f0c068b798ce158795d454236e46cf18cbcf9011bfc1a7b49659bf09f062304aea961715a9cb8a9182b2ce4aa6b35e55cd6e35167eecb5c414a8bba0f9455ff2c9cbf9f974e4c3b72b6f2abbe52cbcb7c34f86f93f31d90f43a0f95862f2c9be6778c53d5e4d26b8a22d2fdabfef))
(br 109
(pk 8 25 0xcf31cac038e998fae4d0a337c542303e875735f7cb71d8e48b057e9f82cb36fc11161cf4d759a85ad201c66638757e2588db82be858fc66bc4824f75de3637e94f27eb995ded43df67231a0b0e9f02a35fb0c1ef5cd671aecb903c7ac3521d1e2461674ce555876a6fcd59ffb85e258b7af7bfb350bcc6b4b19cb3cf6f8d5eff65e139873d876025e2270b5bc9c6a1634c3fdae261db2e33167ae1b2d84e50ebbeea252dee2f8918745f696d8e7da299c2731c6718e4f0918e02b88285fed0bf3f3dc7b7a612b356367ae22fdfef)
(br 106
(pk 8 36 0x1be15710adaa65c6b6ec6a0f349c8c62138dea1b8d40d5638c27fd359a828967b18ca5f28b0e77cccf6ac5bd1631bff7dc13a875eea11035ad50347a5c794b26b023dc44b603ca9f9be7dc3ca967e6b00e964fc544b7b4df22743d19dde5e26852db8555cb3e4f20b7190f3182c0816969f8235c8815ac7504bfce34f9045858c9f9ae66ab960a8bd67e72d47adf11bf0f5f54cf693f17b3d55de5b0484e1c67ae5659116fb79fa30582dedc23a46159b2e73f1e96c1a62c2b23e566fd52c9ed9b8d267193f3f09cd64b1a54e291445e5270c7de3a279b8b50f6a8d4887bee1135b97e81ec1f7c282c73e28719fa4b28c532abf0157)
(pk 8 23 0x7b82b1d6af55beb8d4fafb1db0c543a6bbeae2d85dd4fa16f88182b0a6b9a8d4582c2a0f2b8761317869aeaf6f2ffae888e84c83719ef2c15f7c5506036b89ed4e5bd58dc53e39f8b18d4f1587bcac1d9d13c8af3dec627ef6403971c3572ff15eea2f1130f67eb8a78b3716fb490f838a1cbeb5c15be82209eb535fdc542d04fecf77d61c4f1d258befc0afa6b8b159a21efb61d6663b0ccf13f27f4ab96e1453c4c1595228ff40382f5c062dfd0593faf418bd187adf45396ea45cb057d019ca98142c8a6ffd38cdf531651986f63516cf6580587eeae228b4105384a67af7659ab3ee4c8b67e05e628ff0b417da2b81794d67b4118ca6f1d2c6a54b7356796ca6bab2c8c2c6b178d3e4453c4c6b062faa33))))))
(br 123
(br 145
(pk 8 26 0x5572b5116f5125d77b973572068e47f7ef334932ae3906cdc5fb5d73f99ded122788a308ae97a85f63ddf9ace11f88cd7e614f997690d39b9548d5c03c4f6e112357b3d32fb47afcbfd07960b3ae030d6ca0d3b6b455a2aa06a6e06f7c7876279ad966d2bb9458e7c65f88807aaadc2d4b3bc9c138be51931f8b777b5ac467396cf9a846afe7a1ac879932bf2ba53b2ff13cb32f721d9c306b157aa94de6d70207ee5615aead5510b5529c107f434615b5a1b80789d37396ea1d89e2223832672d047b1fbccb72f3585cf90415bfb2d12b70567a722a0bfb23c08f6839f578d77b11f33a4d43df365acc3433835cb965c42289cbe27f52c3f351ea1cd)
(pk 8 26 0xe54d160d6bb54f855467227955fda88a247a0d4302eab59560c6ba6b57a9c9a4d6ba9fc86da21aadf97e5e35c51430f4397a93c43ba97ca2162bbd4bfeaa657ed7462b8ab0f16b9afc09ae1a3b9f642d16ba68ecd735c5b68bf55438320d3574bf0213dde3c5f1439466d3310c6988eeaa62c5aa0f349ca25e312c8b35733eded4f6078cd6e23aa696780dad0b478d4882cf4bc64dac22ae270ef4d8ab14dce577b52ff3959ee1dbd0235bf15e7c4497a98fc4dc063f36834d635a1a1fcd5515178b39bc18aea67304570cc1a6b0b5cd3741e5fe318fdbd78cee35f51511a19a41705750d4befc3da307fde16d7b711c188dca7f84ef35cff35c2468fcb))
(br 121
(br 155
(pk 8 23 0x5d35c1a6bfdb5af57fd7538a760adaa96057ae05b566ff856b9aea6bfc4df6a6bdd0574b1f3ae04b68371c0d13cd5c632cd4cab7d70acb6144ffd2ebbd66f8e5f7a84e6ffeb9bed4b672e277b6289e77bfeba25ae696332835cbaeaf56d3a0543dbeb30142be9fb27ca9eb4b27d7f9ae4f0141962b7152ff7c4d7e9de1bb7a83896399f3a7dddd11dfa21467cca139ac41aba749a6834602eb97f9c602b986ada0275e3232130e3f119afdeb17ab5a032eb3e0aa5ae80a0cba74fffd2d87efe0e394562d41adf4ec5d4e87e2772e159654bfaf19182911a855bee5d74ea761591bcdf61f906513d)
(pk 9 33 0x1de26e6615855c69dae2720a8ef1879c42b89a1ee313c3f394ccb19da30d639ad80177e5154edf7ae5884c4537390ff7c7b1aca98c63519cae2f518cfa040af94e61ee13eb5fda43ea867bf0626518566e7419ec4ee9912d752c425bb9396d5132c538d0f67375e4ae27899e18300f53c7332e4cba01c2a833bb46b196e3faddc754599d6d05615be449ca8a0b87b89067759aeaaafb6f8f4cc71aab7c088c7e41a2b5caf20a9db7cd671c540971ad871689fc6601e3d010667173f414f473257303fed3b6f827ae278f7875c4662fbebec121ff3c5dc996f8cd7161cee5f36933edac619918559ef6a77ef5e30682a64e7ca5bfcf51404fe8d48268ad22953385f73e15419142ac3fd89e9d8349f1389efb5d7a9947127e74ef1f84f833befd1854e979cfeb97eff995f6ba1f909323eed36ff7a76bf57a0c42b627c1b06531d0fc42351344807add7edf6bfd20cd34b1df14efbf6b2fc29ae6fb51a80f5cd75294f869ef6f9d1a98d141a1d9d8512daf8b2f7e23147d409e372b169cadc14a4477e0d1ac1b5c8b780cfe88b5aba6b1446baae17f2adb99515a8d73e3ba97a94c2db53a77b48d79fde9a21a4185cb))
(br 116
(pk 9 37 0x726d7744e02e5ac3a9fb74adcd55406f93d8bc9a4e42c02dff53bdf1a98c77cb2edd45dfacb1a674e518c2d379f06ffa060e1ee78f63df69beb2f18a6083eb585353ba0e31aea27339bccaf90b3db684e9f37ef40b6a33d1fbeabee15803d49a4635d50f6f5e36594ffe1c6d6fcaa5d1603148a0a0f7ec05b1ff4f7cf32a6e02bf5238e2d18120a4ce6a7a6fffceef93289616031e7b1ae96ba833c7cf8c3a98a7c5bc4528b4235456d23efc6e1caa47bb7b52c9ca08e4d96350b3ddf14dd5731f6a6fcfb7761ccff69738b62351e94b6d5fc183a6f3bb5a37f87f8acba8509ec4e5836acf29b2cd2469f29220b5d113fe37619ed142b2314668b15b8b391d0e9cbea90eefa08229e2d4e428e483d881008ce351c633f2cba3de30b5d0aa89ef9e41c8b5861938b3ec0c511a790bcd88ce0a41919f229c85e7e5070260d3e0b270342990ff5422a6b4b6fc8b356c3bbdc0d72b0c896c4e0f27a33b537cea1e6f83669a43d8b1ec52285cf8de35168c8a1d1146a48a0b297da31edf86a7a19ce9186ef68257e350504afd0f299c63a468fd70cf3e9bf4c38e981f3)
(br 145
(pk 0 0 0x0)
(br 101
(pk 4 13 0x82163a7f17b3c7a6d44a0c4f0565a9)
(br 113
(br 139
(pk 8 29 0x2cec5acc62cb6e51a8340aea57678d7bcab7e1d5f72e011d389deb1b73bc74d6de5375b99c14ff7201cee5f6acf419a619d7fa0f348569f0bcda9f2cf3cb327bccee3a67a92cdde2f9e4ff82d3eeec6a1ff64f8fcbaae3befde33b9debe2f5d4fa3d4b5b07efb3eddea7bcd06042ba76ee5fa8c50e952c4b66b9ab794dcf65227550d0a7b85828a2b75d7c4ae3887e3a2715220af762a984e1da289e02fc4636d0bc6bee3f0a28a5bba93b02b99ae8a2b1b4ecd)
(pk 9 31 0x6a969797f8258df341e02de9a464eccb22cc3f1fe8cd6022711f9a93686b0e6fb6a2f41ec69a4bfc1714056c150e3aaa7ae60d456a692ff5716fc60538c55ad1a6bc98d16baf2691442b41e5b08a96bbb82c16b68a15949dc9e0b452fd495eea17aeb3e153a350340d2bb529165f979c2339e8b6173e034585010595820999e4e3116cad8b29e2a1d98e893b965ed4ec746553067db3ee9e9ad06167b7fc2f8541a1eac6b99acb7d6f79940ad17f35b545f25a9623220b9d9ad9f3cc2c096e5885a3cb22a63b7a96377854199335df834c4ee11f95c7f853cc98ffcd0616d4f32333c297cee7103f5fdba3d9eef258da85611aa2bec9ed069f4ec9e3e5cb80dff138965b003a58d9ea444477e7f0acda6513c06ea2bafca788858bcf6babbd2c6d207eba57de43d16026b8207e6ae187a0ae6baba5ae12d49b4f635f13c6a2d07ca3f932fbaa9f509ec09f333d7d4b110134a0cd69d85ae6baafd04da6315c8c5b326a4da83413bee7b8bc77ebbe3b974cb3c2d04121b8d6284f63bc63f17505d7158fb1fdc42fa245f499f06771507e3b19e3f466bcec766802a43f53))
(br 133
(pk 8 30 0x2ddc29f2d8cace4a67fb9b95ad5633260d973ffefbc2bcd065fbbc9ecf7fc4463384a67575658ba4f35cc741e996375fdd126561c2c07ec4b111ee74f43a427f0ee75ee2731d24f719ef7e78cefa1cb2026531dad4488b57e211e9fce334ce12f09da2403e784f7d9c9957e213f8bc2fcc0bfb1cb2c81e65798580db2f67dfa61e80a67168e1fbf3f3cfa4d1cf1129981f517b19c6543afb546e22fc75cb2c158d7a85c18cab74f888e9fc3bf6b68cf7379ee74457565ef87a33aa2f6b659ea5a7d751d38d378235c2ccaef61d0f109ac7a19ceae60e6775b6fae3f62de78bc7997dfc5)
(pk 9 30 0x3d80a728b395b5a87331cf3035fa6eb765a7d040420fe22ddedf23119bae7dbdea21a856fdc4273ef5dde6fd454b359367d0571059102c2df9348c0ad8d48dc60b7d9a851e9aa844b32aea966b3f9de222bf20f9a0f7d3e1c9bbb8596779dd6c5b027da306d6baeb88d331d3e02831aade34df36fb966d170b8c340a5f8f5d755f8856646df2c8f5a30f0bfda9d8079dc0df516778c51aa6a28ef9ada7472df53175d73589dff5632a3deb9afd9cc449b9e544b6d414fef5ef265d4a6ef116d3f043979afe664a1e991c4f30d5cca62079d4dd9cd12c3becb7710e4d3253544f69d89ccf228c5b5f9ac19d253d13efda09a0c3989d8b405e329e9dbec77ef2bf196d435f79ddebc28f17bbd9ed77cdc8a9a1440dd44f2a5fdad9edcf17745b2e5d48f17bf796ea2709ece874d5c26b23ae0153b303a8e0f635ed4d29e3849e25946273581a059766131d78d377b8ab39c3c2c6b894dc60ac59eb90f2f0189df29f460a16b71eae4d69f05833d6693c588f6f6aa3dea59377dee38bcc475cd72f26dc43475c58eae2e30977e6b6d6f)))))))))
(br 90
(br 120
(br 182
(pk 9 29 0x52d5e379054b3bae12ee827abc529abd9f66aa82318cea59c786545ea544840802dfca05aa5b0d96af0b03006ecf84b52dc8bc02529d2a7df73ddf54b29851c8ea09df1744f50b53a080dad70b2df6ac3a44afdb2e857dcaeb7599a4d8c07d6e0f1fb04cbab7fd4b02bd8c6f532d9e83cf845075bbdd370b57beb782c43145c056da58c0b5e23f575f26352e19fb8bfce85bfb36058201e206ba2c4dd9b6307756f514f3189bfb32e635ec6af7186359d51f40dc8b8ef950289615059b7df66aae9558e889c70963752e6e06d5604df5d2e8b77fc8e16c60d0c7547608542b57dc1e5cbd55cd141c372bc894a0f119c2c60b1977fce1020dcbc70ebfb96633a0e7b38e3ab72b8b95eb67fc44373637b80fd7a84f4d858c74f1dff2b8ab8c5e26f95ef3bc38836cdcadea3a29e555eab75bc8aef391114879b9d26eabf50da96e9b6b801eb7718b010fd83be26ff7780c2da8170c272b82dab6315d65c1c42856faef5baaf29f409ee74576901e22f725394e2cae590fa642b13a0f3901ab15c6be7ea70aa883f0b503c415f78ec53ea9813d4e38ab94de36b8eadc2ed8c6b55ee6785823902b5433d)
(br 72
(br 82
(pk 5 20 0x2e8cba7153593d282a89b1867213537902c350e2a6dd28bd0732a7d87)
(br 158
(pk 8 32 0x1545c4eae3ad55141ee5dae03479ffe03ba5b61b8e8bfd3fe2b348d7d5567282b12e33405f21f77a64df3ef2a080a69446d89d4af9de8e9e1f0115fbcd2c9164ca98276aef0ad043a78b25c76288d843856ae097aa64d3d5115c091e366110bf48fa2ed14c80a6b8c82a6c91a81e34572682fee19da94c9c5e4defcac40428b7faff918978f12dd5dca03010faaaad92f51f42d4aac6a8c6c1b08774cec17de4cb91d4120a9d38e17288ead66a71dffa94156235115aed57329a25f56e71708288b54a4e1bbe4048a3eef26ae25715df0ff38c24fae5a2a8a189bf40a2dbe69390acedc2897aa0956a6f745352f)
(pk 9 30 0x59b94155e430861980aba27bd1b0cbb7d66af0cfc74fe9048961729f6cf4fa504395657db1fe7b80e295b63a78251455ff1f4d050168908338f896178394e57654f94a9f01c90ffc38db0bbe44225b1a7b50ed1b16f9cacc549705011d52a0e0d9953ec3f99a854fa72b0da29e55c74f098e94c3a27b79f72cfa5e8c9dcd2768659ef81a9737c74f1fe1213f83d785ee40f62e65de897e9e163ba6de543d983633aa82a2ec940719d8628b795538efbff5cc5ef932cda7aa2f304fff90c75ad19d35517d393280d63519ca6be4de63475cff6faa2f6aa39288f6373ccaf7317c1dd22bba5736f43fdb19d3c6ff9e1c7db30b836e979b0e2154678b5136fa1f0b6f118ce5f260aa88e9ee979a9c42c382decce467ed5b1d28d1272ccae9d92e3a436f87bfa1bb945ed43fe9ec39d2f93ffa94f932a52b9798d6bf6c61c5c5e1b94d9616df4d58bccf6b98288b4de26552cf91)))
(br 62
(pk 9 27 0x17532deff46ade2ef932a7ddea555b1a1ba2809666a09176a57b31d30b7c8299482267a7d2b253f1663ff62b92ec97de2d1b2eaf7de79e3ba4579e2114562d7482b1a0d354d5446750ef9328074b5b1b183fae048413ce9ba40415628621cc859c50aff67225aabea9c144b90ca7ccb7898752c6f1f4f17b13552ad168b45bbd52c2ca1f5ae92220e3ad6856289caaba53e45b1819fefbc79044d45d17fe0e914f8aeb6e162d53bbd55f48627ca3783f140534e37ca7c8c062b8b14e64821437d991c1d578611ba69c975ccf70aa5a0a29abedde5e109ff352e4e0eba6b717397c99504f1c179f17bbd4a0277a96178be614e29ec9b3ba5b8f9674b19d3b2cceabd9e2e4f21f1d19df2e5578f2f9333ca790cbc045448f495e74c83e1c83f9bbc5b9ca96e5fa70ab825ed3844382e8639374bbc370fa0abc77fe52c6bff7793f41e021f348d8e0adce17217141ff0705993d)
(br 214
(pk 0 0 0x0)
(br 82
(pk 7 26 0x7d7c7298ce431d24e7b68edadd4a6b72ce99946df02e3f045d49fe4b172109d52cab0b9d3663adf07dc9a2bc432e30c7ffea564abc2bd58e865c42734b8a13b289faa26f52967b6d1ba0fcf89f538f843c90559bcd87578ff171395dbf0736d8734d49aaf1d39565655aa315bc88e644283a7d7408e946b36da0e1e3f4d7806747b0a2a9f4d5d3564b8e2f)
(pk 9 28 0x98d817574d352cfefb422d3c04d6a19518a468aa59a8280a7eab01be4676889c87d211d3979d250e765f7c43af20ed970de2aedf53812436cae36a4e62b94c8dd38bc8d8a7838b99363721c094fcb35bb3cd2db7a8bdaedf223a55edffe9e0bb3c4384e74cc69bc6a253c1f5aa88bd01d3c421d4b27eaf67a0be51483c7d4bed0c878d9934127eb7fb3fd3da79e81f1bfdf423ee02a8a7ede03e7be9eb7f8d8c5d754b2f220e2ee95986ea54517927e27fed689e39950407cc1f41cca02cf689e38f26189f89ffd6b5bec36d95c83dd67aade3539c8bc8bbc77abc535e69ad4316e8a2f729ca325c30f0779bda2e44e5a70f87fb266908efbc635a466806aae121b8c6af7f52e3de3a7a38c630870bc1ff8d753d990ce4b32f68aa227eae260973d7a457c368eb4462644d8c3ca0a280ad80a6ff0dcbb4e3fe02dbfdff6f1d6913d9ff4dc447c1736ffe5b5382b21dbc210b8f21ee1c26599fe59aad788fb4f0422748fd282e7d23052219752df2db4dc2dee8a1e54a655d32db44bc437f307c0a7f2679))))))
(br 121
(br 174
(pk 8 26 0xb746f36bb7fea36891645c0b8ef99e97ca41d46de558cfc6b5b94b7cdfb623ba4f94e8ca6d69ad575e2379dd43a0d89d1b109b56c6b4d364e8987b9a72badcc09cd6b8f406aadf709487ca66fa507a77d4d9027ed2a7db30876d3b5baad5e5b0fe59be130bab8970a108722627b1a4b8569d8cfeb5dff79a688c122c9ea7955ae8b89a2e14786bc28b46a26d365ae33ba56c896b82e3dfa1b1b6d16bfddf2ab5b5)
(pk 9 35 0x5e3cf6d928a727b5d5556ebaa88e95d1b445ba3358a170dd3b6b4afc225b972bdad0afd46b55f2b99576c060a0d6bb7d4b015175cdea74e451af6db5da27fcbe6948bea67a648bc4eb62c4deaf395d51b7daed1fa692284b0dcf8f625bf81b02558b6d42e3d19c5e7df334b584cd120c2e7a4d9f5cd372bb2c68a335e6a9669419cc5016d9ac7c1e96668e90d4d1cb58be28281a1457d54b6baaadad2b810e4f4b66f155d5c2116939e88f9145e834cbaeab28c3a2dd8b52acd6e10f549edf54874f9bc6b6a2d810553aeacbba07db6aa6f7d3da6445a6941ad3839626f19722b588dfc19735b85079f11852643ad6d453966df69566f16daa7dbeba8087d5152c12cb890e91aab5a9a692cffcd9057fcd44fbc325ee6a0cd21772b84a66b07e29a24d9f23456d82b78d63d05014525dad1d6dd797554fb461efb44b016a6faaab907be9e6528e2423291f39ba9929f2cd5ed7968d8ae153a6cfd3513a5))
(br 123
(br 145
(pk 9 34 0x1e372eff86567178f7a69068b7d7153f9d346e3d5472f1e6ff27e5705da68cd69bae655829b36c7617a991e5ba353c72e533f2fbcb711e5a09c8bc554bb12aa3c27ec4b1338671bb6cae69b7144588bf29933da32ab58765bc13f82fbce7ccb72ac11af2ce54baf034ba3b12d367b0962c455f3409e16f3ef649e644fe8c3b41a64d60ee0e88c9460bf3d92ddb4f32978758bd8d32596c8ceaf6359eef544da6b5ca2cabf6367db04b2e027ff1b16223e6aa53d061183adc6bef2cb9e71b578d6169941ba496c68463ecc709119ddeb10ad4b0b75e4e37b1bed1eaa1a0e21b579c2d6fb0b72b7b1ac46bcf26ea83532e7b6cdd1e6e12784f79a9e16aa8c8235b95b8358b53b2367abb51196f4e1601e6785a9672690939b85b6838a9105d8a65c53e7ab9b427e88d69aedd371adfdbd728569ad16d9a5f6ef3901ab76b161133f98e9f3d911e44a5b7a2d06e519ca66b271a9ac99a71ac59b5b374f30baf3d23c72d62f4181)
(pk 8 31 0x35d502cf5543e55278e283c3eec73c858b53b1a6a20b22ce59e892791bec97d18a26e2cc9cb94f4fc108e65154d5cdbcb3be68e545169972e2f6b89e53914f5b754fec90fabd969bff05f34d62f944778bcb0311b95a6e33b54153ab9ed86d73f8ab24d2db418bc3e9f6b42b65a699e06e5d5e2e0f864e28d76c4ece34ff799310896b179b6533a2d68d5fc077df17a4555d92cbba80d169d8ab44ef7f5d53235021f349c82e0a7f8477f2885b6994782ffeba7b0fa0a7da27f17a0daee94d6d19e0b8ae1c1753dd28d9b42b10b655105e8b5aae83dae690fa7d962f41a691))
(br 116
(br 156
(pk 8 25 0x961f7e6d573413492ed61f1e814d67c1a3d04ae9ad541386816b5ae9966e4b6dc5814760ee09c82c71cb2a9ed1d95fa6fed86b41fa74faa60fae9942e6b85dbd186f6a446b02479f132be5ff16389bc8c5137f0e68f894c3ede46b992e3a3d8a02fd34e22f93077a77d927d3fd3b6cc182c35997ec12ea63419cb7305cfb0c16de4f9527c96db0961404fa25a24be10ed941bfebaf68cedb453d111acea9)
(br 160
(pk 4 3 0x74d925e5ac2c781b3d)
(br 174
(pk 7 23 0x390da93da3385659e216f4633282add1b0c9f8b88c58cfd99f05f5a67a6e34baffc17549fdf0eb5874f4da1d0ff5b36b7d1effedae6258c7b8d15019ad2c7f116df789cb753dc14061710b0c57bfc17cac6d108dce567137c7637cbe2c69aeb2c715cc544f5bb7987349a7435fc5be510e56f5cc5a0e1df71bca22b01adeb76fd52a89e8cff9be17ad10c7b5)
(br 186
(pk 8 28 0xaad68f41c9e4d3087363fa3a467b17036356b6f46dff0ca2e463ee3c29b19ecb7ffb0cbe4fd3c93be40b0a3a4fc8d0563ee3ed9c18d683b223d19cfc55b6230a20c79cfc9fb65a7a366c68312dff7c85a90b7822ede5ad5c98c67b7b835ff6f896f9390b1f05db54b015b2566833cf202fd069197c2b08741c751b4f2f529172974e530fa089b937fa740d0a0bf8e4672ffcd14b8dbdb061671e4237137f76b1f45a69abdc3e832978713ad336ec9e81ad9b78b1eae69a838a5b8d4156e522e0d392eb14d8db637a2dc705e96f91d30fdc6b076c9147d060b397b9b19bc3ef95a6db6ca34d5b1ac35fb8d7f5ed6f569be54873da91ab796c3ea5825372450ff6b7054d27eb14f225b64da099f)
(pk 8 31 0x52d482435155b879fad941c5c2735de82c843e531f49d194b8a05fa417a59c96c3ede3d8faf716d60b4bb6c6bbc9a43e7da90e552c69c87de37a97d04ea29e9be8b063df848f1f01aea6a833eb7aa91459ec3d3382519cad05ea72babe4de7b0b450fb682cdf4fff2db5fa31a367b39618a9b5e6537b948ce697cd8a3cdf8a3536b7a5b6f2a7827d838ea0db6a5b243e05d8a36509c7bffb0c76696623353daea1683ff1ab7824ffd2d34da5b0b8dca79f)))))
(br 111
(br 133
(pk 8 29 0xe12da7d6d742e1f4b84d1a088e2966a1e228a90e13fbc234a1d6b1932a599adde1f74a65f26289b551f68a54ba0d385bef7fd4aa7d90454eef463a1f35b91072c843aebbc131f06cd6745141453682cb46dc69e6ef144da63a082bda8a52b5e8987731cef9dee90205a0f9a2bdc3edf3d007bcef16968f5ad25c4f5cdeeff80366b67beda9d9662d2eb24ba7ae90f465c6f890bd13a70d32ea761c1b799b7ff46232eb92ba020aa71d1ea0d29ee2e0b99fd87a6b25ce4d26574a0ddef694c74173fe77ed9e82fd2193ef1f1094873382d94db1ea9c9cefd109ddfe62c54ff6f361c9709fc9a30f4df4a5283617cb1f617f73494c58cf7820bb46287a8b4b29c2ef5634ca0d391d5ccd6393d529122ef86fdd3d59b682eb35bcf)
(pk 9 30 0x1ae16037791e3f677b1c39bd504239e33036e9c8d79639531a914166b0a6a64d8dcf0db17ae5b4caa3de822de583545d7fb3bcd58764b2d173c34350f6681a6d14c99d09ee4fb2a1153df12dd76be66910aa245a26b6377d053e2a02158067596719e7ee332982f14168d645982dac34cf77e9422018889fe6799ea08ebdd9699ff822b6175dd934429e7adb2c7c354d4561d4aff9659f662604e6966268be7a5a221d130d3cb00dcbde8c2f77aeb040d65e341f67d28663ae4d72a1d6b03e8c1707c5cd3588f65ca7282679d199e94a462f531ad4a53034e1a844cf0dd9a7c0421592cfecb37194e54ba0b03ff9ed1a86dffef1661bf909efb6582b580677ae7085dee9acf7fc9f4d2274cf1f0eb9229c82a98459e591a9873adb175d2c4e982913b2992cc4cfe59d442a3ed135c42b6679677592a88ea76a7fb01529e6fb2a2b69959f7a36f))
(br 155
(pk 5 14 0x2c83c769b1d1ea3dbc125b7b19368f9976a4d944091cc0b93fdc16b31580712d91523)
(br 139
(pk 7 21 0x38d074519c0b4aa59dfa23d92cb7f21715c2cef41daa944b52cfef70b8a8cf37117db2d01a0ad56e062dc7b6cc35a95c5e4711376b36690ac894c033a159f16c6b8f5881179544fe3fca63a096fa7e3d629e4d70273d6c27dc51b1a9ace346c77fe265aca814d54aa8fd91e0283ac44e25b3c6b27e899f2dba01451f)
(pk 9 33 0x5c165d0439eb3e6da883cdeb4fffc936f9a5348175507b9592e26eccc72bc900eba92e83c9e9d83629751f136d5f6b8f79ee04162b4f9711afbc109e744db3c83fcc14d2579aaebc856baa768ce10b2306aff26c17557575e4742b7da765fe54e9208b91ee913fcf3dcfe28a6c5c8076a29e04cf23ebc88c7326c9e1eaaf9b8c226a3fdf23a9f77a088cd54b7cbbd3e7fb1014547bec27b5ad85415aa46b10f9a27a4df5e57932dd7fa9e3a095d42b2dbddb333d2f77b4f6e51fea896d1e8d9b6b75725c1b7fcca579490e0f76d93349cbdd4bac53582e08d74b19e8d699b6c98b88e7c53c8316442dc53a32a2a0e1f068ce691d2ec10212c8c4b1b6d043c9e89d5497329aee83c869ed4b3dc081bf900b3d541a8373419b6cf06d48706aa2028d97976ea9f3488c89733589e4bb972c8aa0aead68b72bbc28a7b5a31bbc75b68dbcc51550b8882d2a91933bc34c061da6e7b6aba2c5fe12221f4795d0782da53e13e0c77b53a9b1529df006e80def6ca360315479e85f9e9f53))))))))
(br 78
(br 120
(br 135
(br 220
(pk 7 26 0x561fc1c34cea71453672db09850b12e6acf210598c1796056f36f7a0b53bdae63d9d5d5662d8f8b63d098c69b9ed3ca32763c7f304bcfc6719b7d66af021ecd04c8cb10b43d1720ed77e0165)
(pk 9 27 0x84fb170f80be47fbeafc9e47db9bf3945cbaf968b6cf60e1115af0860874173d32be6e98f6213e6c4377a8c601bf6b028e56b1e9c9944205f2165f8b81b0402746f028fd667c9eba5e65d02d40dbe57519f575b6175ffddbfc6b16c5f2cd12d87c5b8f83e7a1b397c9ec5bdb3e6fd3e3dd0a0381fad82ab7becf748f40a13a765b5805e9e017b10be566dea7d5e7d1f65fdb631bc445622d86cba33be60e9932809ec263fcdba14fcd2e8f57eb305d2cbff9658ea0bd48cca0f41fb56b5facc882f3e52e6e1c3ef9ef8cb664edf69d1b4f87a3e5988c26b8b9505369c7412f919d01d426b57a7db19b7f602d1590ba8d96f69a82a69cb6c371d2c67c17bfcf07e9f5f87dbedb2c8b1784cfdacdf230b9bc85f27b1137cf65e23aa71737dec55b6b1229e42d05f653aca847253dbdf9f73c22b3f1aefa859efb2107b4e3e5fcc9f696110f69c7fa0b7c4ffeb2ccc5f9efc8974ec27b52f1cb8bb6e6d9845f60d9c8347415621183b9574c4208489ea0a84179176b4f9bf4b2790dfe42f0bcdf31bc0a17a7394c825344c598fd7e599e88f95d207d3))
(br 171
(pk 7 20 0xbab86c466aa0ad69cbf4754a7d3953b5a0a3ad62ecd3d2999e54f901bf1e605a2dac7affaeabad46af6e796d4e2ae5d716e28d2e48afaba12338d664f3df52c2ff3d7d728aa9c5c1510ea62e714c6459f034d475be8a72f9050132a9631a7df60bfd9a3f29638d57cce380d752acf8d615a21f5dcb)
(br 72
(pk 8 32 0x4dd0c7a7fb61e3d8baa23b668f17fcfbbd0ebed796712638747643c29f663331d57f69cbb2f0641c48f4510fb85550f1fe83cc9ac445a0d94f2bcd9876a89674eb3f5c49e74e73027cdcd29f3287d62ff8ab7821d982ac4885fe808d4f5f27fe9d5eb8ef80a6a0da2d987c042422fa74fb47a091ee95142635b01cbc45cd7ba64ddad4235fc8438de425f9a80322f672090f4ebe422269a651a8b35a2fffcc37ef85c120d808f4af2b145538bc6a2e763d359ff9a792fcbc46266f6bc1317f9f9e9d44ca9f01fb3d3d4e6711b7d951bc677a23398d5adaef5f3450f85e2e9f1eafd628f13d3f6a7787)
(pk 8 26 0x1edafcaacd9e8355a28bd4e0a3ae57a83ededb65a7e0e6536c65d4b0e9aaa8f6143e00fbf7a9c9e62ee5ca627e658a6d8b06ebf32b79674b0ed3b59ad358a56b163a0aa5a69087985ad63790afc2ce0e6b35fcd3f748bc79c1cfff4d351b1ec7fa9701c1ffa79d2f4f0e3ccaa198ed15392d049ac4c8845f4a68a6a4fc7f89fd99e87aeb5180afcb6aa8a5630ff53dbc8bc26b05c7a4038bd9ccc741a761fa69bc054e5b5d7e9f679fc87bf4fa8c33f533e64ac6ffbed381fc1f56d13ead88dbcfad62cbabd30b2a7d5b9f6f637ffdf221328a7b5a96454cb44d6a79f22a98282ed13d20d3efb358f414a82e113d4fbee6fb51213fbab5a0a159adb2319be900e834c8577cb6d1cbb105ccb9fa1))))
(br 156
(br 171
(pk 6 22 0x5a0c3f7f72edf2f103f1f2ac9cdae0fc59c705d782e16df12d5728e78483331ad42839dfa0187e69070f810594f6587ed901520b41c514af828fe0a528a4d1f3d)
(br 207
(pk 9 25 0x1f9a85db60ab0e32818a6bc7d185428e855fc8f9f30e09cd129e394858854391059e914fe47b64f68d3fd20b9fc361d396b05d1e1f3dba4a5b2af0b034e139ab0b72adc433ad61af5c3e3d0dfd08abce38365788953f97c21cfa7b01c7f41e4493d14a71db5a53b1c06db05a31d07c6bf3225d0a80ed91e97e6c15df0ba0eaf50bec16729a68c550b64fe223e5790c45946c91479d23c082dacf39f10d346a2eac7b2522e50150b6c3d956b0eb920ef913089a61e86c66b30088767b6433d7826ca1a8bab0373ff422128f32516d61f05af93e2e12fa7b642736b21be285c3f0b0ec03dca0a7dc7aaca601520b25dacd6e582efbdb0f4e83e67b79105a690c9f39ab2af2cd7af264f4cb53f7c61e8b72aba8285c2c862ce1dcad6995187a74a7218971f9f058fc177330e1f919fc2edb5090da9ac1f0a85b58d7643f26afa8414082ca19adbab089cad59672cf8f7aea139409b6141fba816dca612a90fc6f72709d0ecd11f3e74a9c34a6021fd58af37f282a84f6130fca53217111ea9db7b3f4026ac5adf544f1c7f278cdb68d806cc22143e6bc529d18e94d320b5f3ce6b666c73)
(pk 8 22 0x26911e98f4a88ae68a3e80e09c188c3fb227ca87e7b20eae3c5d47e841b0a42643350bacde63a0a0f911ec1d420fecfd0e4fe531f26aacf4cbff65a1cd095bc462d4ed91f5094d7305351a911d07dfc4792ae6ba9fcd6ac9aa76f859494cf48f9f0a67b5bb647cd9223aa1053f83f3e1113fab20f53fe9965f21e5f6a101bfe6c91825320355888f5b6b31f9b01b1e3a339ede66a72590b0235858197f3ab41a9d66527d0bcb14af894cf9b07d5e8f39729560e280071f5d3dff12a320e8af357b941686e9b419ffba7fc84a3adb6354eb379abe5a7c9b77429342cf421c6b1bd37f471c597c753409b22532d3f1cbf5ac4fe2888e8d92acb6b66a9c6ba1051ad976e2df2d2e0fc1fb78e82cd8f37b1ad2ea1ff91534f4dffe3)))
(br 174
(br 135
(pk 7 24 0x6b8567b0b6a1e8fc47b53fcdfbaa768794883bdf9d78e6fcdfcb3487d3ee5caf37ae9b0e130fff32d9af58d1e279838fc9d84c363db50ff80e479995fb28c5f2bdbe694b0ada96db3c228a0f019bc5e837487d5426a75fb39a7c7abab7d366c2cdf8cdca6537a68353e3d35b651e72b5177d)
(br 99
(pk 8 30 0x53bcdca2c427f6b42b96233882f8d359966320e371d5f83e7f635ad328e23bcb9bd0bdd4b4946f832d87e09e4afa4b9ad6e5f678ecd8bf3e3308f2d6e3317a6c3f5d6acabf50e5e14ddad5ba3433e9e8a5b2e4cb2dbe90cde1f9ad4c3d4b4267b0f85e15e62fb796c3fd0cd19f3647e23ab2ea15aac03df54b0bff87a5d5190cd20c2c5fadce4749721a38796c4f4f8cd8d0fc839a6baf)
(br 207
(br 63
(pk 7 22 0x36dbd1b94344f25ca4636b56f07a725156f92e5b06db20aba90f2cfb3e239b7a9cb97dc88ce9f4f446661eb66acfa1f25c42f32d9ad0d971d96f87b36233a4dcf82f561ed7cd0673d37b58e11b90c3f3ef997521a30965ad12d9ac3da3af16cff3e8b10ccc8f35e6d59e635c799c161706e4a34d6e6f1562d3c729e0ffcd57360998e12c7b44665b6f97b5)
(br 54
(pk 8 24 0x46ac68f3d8feb51ad0c2f724a0b37df8268f3fdcb9ad0b41db243539a6acaf24f44b39b9762d538aa0f1fe53e6c4396901c43e61ab5a2a5e128b7a851d2860fe6c6f0a2f71caa35175e4d801ce9562f2c6967a11b7a905e0d6f25c7aac6ab4d8eaf8a4d6ab4182afcd2af219c2426b45f2c462f9955ed9cb7a9c87e234355b3d362f0b1f17d566b5cc155f3e2183e5c76494d71fb168b2f1c259b0e99654f07a4bf53c472eb3bd4b4256ca96d117ba44c9ff304b074d8873c1f67b0e136caf9075e0fa58de6d70dcd)
(pk 9 33 0x1fb52d90d3669179bc3db59948fe88f2c3e19cf81f836f4c86fc214b1b2de6af9a38e5e21f33a5a8ce45e5aa0e5eba84cc6e78277e3aa7290a51e5aa215df1f70e73580732da4ac62c12b56fcd08c2dbe9af3250a034d66525e5c466601bcba1e16d946335f0a86e1790309b0e8f1710de63789785c3747a0788fdf219fcca96bccff02d6eaa8c2e12b51ab599f6212b28ccd973f85ebe71d2d79d9827e1c2416523fd36bc6a339fd34e4f409a36434667ec82466af7a935c858f83d25095184f6a378f9c709cd8be3a179f5923d872953ba41271c3e3cfe9c729e8daa8cd18deed854f83e6b55055f886bc6a7a2249427b538e9f1ecd84ba27f0a8997fa9623c5e1325207a795d1d1e9c706d3e176899cb64b825165aa316669a4c38505cbcac683df935f4ff0268d4ed94d1f1a99a7cb64ba18d6171faafa73)))
(br 198
(pk 9 32 0x3fe2fd0fd3d6ff54548753b7d74f59f85d66f3f018f43e35ff92bd35905f0e9f5582f0d35f597ab2c7d3d7fc6f1e5c8d4b1637c5a68f806fae53e61c81e0db66ac231f71c7b6cd931e9f4c6c139e4fb647e61dd26f29179e7e1f33efd561f92e4a0fa1cf12d302f1725d90f9c70fd3edf4f15f9fe1bd19a8258d6f8f42e1faad3ea8cd8cc6cace0d966a7b54856788519a6b4f9377cbf1f8f6bc0973df555515a6171fe71d368946234319a7dbe095e21f495872fa311d78577c47365630a1f9caacd6018b937ea2c86f346b9f30e7be65b32c25ac6e10acf3aaa711a937e6ca619ed596798b25fa5a66b3cc3f6ba26fad9063523ac6de3eb5334f87b462a6b5fa6c7a156a23535441766d16c98753c171f8cd355f56157b5a21f0fd0d7f93474d7bceb194c4796160a5212d387bbe236c9982f2426b6f56c2132e78b64de2438669aa1c2e0a2f4f8f4334359279d11ad2faad18f425d97a97ebabd5366572a76d6aac59ad73e5c254f99c434f96c594fe1d67f473)
(pk 8 28 0x7a6d98f3d30de4f0b5d4154e0d5c764942583d512bf7c6f92af83e81e0b23525787c7e3651a7c3f35207898bc43e86bf03f2125bfff310dbe520f9786c134fa3c5c12c7e89075f89eb6129e6d42e35b33660d511eaacb633cd8dec0f46896597ca414ac644993fa83ecccf2a4a1302bef98b3e1a1d4ea8837df11b9771c12a39a0917c2c17c2839a9e82c1aff974c4c5c7fc37f3968cc4613094bd074ed7e17bccbe9a6ae47f8f49ba2393305fa343a18fa2c46de71ca61ecd54427361e9347fbcd1d78252fa2535512ccff1995e861717c4c09d14da36f9d31e3e5a6af9f59)))))
(br 96
(br 198
(pk 8 23 0x5219cf42d044dfd6a57fd937bd26d94af659bc3f4b7983dafe5cfe4dcd0b85e469b0f9cfc3d79746decb25c47071fc8075639a6f8287c17350752cf45b875d345d5e6f2699ce54b7d8373d0f9cfc25da8f518d7072087be30bf4942dd7999cabf7a88cf1928b290bdbd04c3e58ce9ccb358a1ea989b9b3e23b34d12829ab1a3d3262e534f9356d141985822d3538b829156d497e9a8a3d4fc1c403a69a94c2e17be230b7ba7c97055d4a672cb6fa099335e135d8d25d3e5b68ae22a35eccb767f0f05fcdf60807b327a1efbf1af81a6f45884e5b6e502ff594e5835d46cbb662f1949465d3bfa9665b59f46b16bf413d1fc2cf3aafb25c669b29ccf327b529a29346a64c2feb644bcd93e10fe37b1a9ca63fab)
(pk 8 22 0x2c9fc2e8c464bbd5a6392f9e9e3cb3c7341d3d19732a966b07e12a5cbf1435e1d06ded790f6a094abe57f49a6aab1f9cabcbe523d6f9349b96723da73ea9c130e177d52c6bfb0f4bc3e453fcf8dfcb9f41f82fe91d58ebd4141fb782f971982d49172fc63db34f1a937b2cd5bebe35877f43f0b1d659cfd4e4a17a938e5f52cb71f4502e28287ea73d22d796c0ffd2d8eabe68679f82054d268b82e8d1b7d96c5eba8de463e1eb51073d9b4ffbdd))
(pk 8 25 0x2516ff1ffa235fb48b56834b5871aad8ccb1fa8610f457c4313344f44d9f8f23e7881f294bbebda9daae874d456da96b33515773022f7d397176ffd8befa1b284143f351361c6be983f3d7fdb26cb7d5678e8dacc946a537ab2c7515be526f5a616116cfb64c9a696c163c7300a3f538cd66c69bcb73746c5b2f8e6256fcd852be3a007201c0bcbb6c2e337d17d1bfe1fb6536cb479b68fab3ecf43d2f928c70df8cd93565a5a8a2f3c7098f4df19af9b21fa7683cc98bd16ad3e535996c139a2f8ee8c1)))))
(br 106
(br 120
(br 174
(pk 9 31 0x339edbede84cc39664dcaa68255e25bd8f42709ccadf6bca4dc84d6a7cca21f5395c87a9a1e90abc8c586e37a6d887b838a8f658d640dac6dfe0dc2c14172374909ca7c09c1ab7699f94e038963a7219fa0eb27a0b85d284216843ca0b131fe6bac8ec8cae3353b0edf7aaace53e9a16bf37b5e0b42a4210876269da2489e97b35a1b52fd306705bd9944215cdcb13d34a7c74a6d606baf376d82896cf01ba42da2df04fd578a9379a21b483b46e7c7b0b2b8368d3b1beb387037139610735173db95b617bd05cfbae22d4b4f1d1b6dba54e8d3b3da741bdf43b6fd9aad124d3d0fc17094b5d3bd37ee29d92edb37f9348f3cb11d57df9a4d7ff0268da22a8906c3b0378705ed9c9b63ae53d1edd709d2815ac0dcf8df7fe3394166ae1aa74ec74f3d3dbd463048d79596598578d754f84c5c358995118544d3ea75c4d7ed09d8bc1d12f1da2db0584efc6f1fed17d6b54e1305e90f6696613c5b2dad7a824b8855d4743d692e9f7e1ba7c3b353bdff7)
(br 198
(pk 8 28 0xe914f827b53d4b0362de7e5b0bb85546fba90d3b02c756aeaf6f869ab77b7fa628a66f8bf51e7fdee4fbee3a7dc38e0ba4caf901bd507299bd733977a96d167b585005d7fa9f456b45caef968ae7963a62bd37fc4e71a9cf63de89af873e8bacd1831aab2b8b877d29db7de34492eb3277c94ccaa5bbf6c0a82547d1709c1b46a1152f35aeff0fcb73445d59563b4edbec39edb322a9bd44b94df2067febc8ae471fb88ca6545e0b86d04fb02a1bf09c17db68a24f6df346288d072f5081b02654f8acd3dc02d6a582ead3412ef1c2e56f9ac5ffe4d1ac5ac9c20bea5582d2ef58a679c7046fc1533d)
(br 158
(pk 7 30 0xff8b8b8497174d1fea11d44fffdc1d9a339a8764f3cbe405a219e9613f5cc3a9f7c83d5a2a94df187df9e46752fbcf77d59aac7bc1f3da2d60cf0755bc625a29ff37cfbef3cafc5e45c3b34df45ef290ef4defa2b23517e2e5377a5a2f89de9deffb0fd399bf042dd209)
(br 214
(pk 6 24 0x9fc1e2fb5d39a25bec3965ee272ab7fb0e0efe5b6df45bf1aecfc407deb0edf5d3acad4241d9483dd3c36fdcb3de8edf9951443ff3dcd7d223d1048ce9a4d85a7de30b1b7e94b33fd4b)
(br 74
(pk 0 0 0x0)
(br 184
(pk 4 11 0x53ee6cb14555ad6dbdc14d42e7b)
(br 62
(pk 6 28 0x3fe9beb8bc2e570e3e3084bcbdc6b7bfcb7a17f78e49f91996765fdc98168bc43ff0844de7e0bc6c0359f68082f3e7fee99ffe505cce35d9fb792cfe846b5e2e9)
(pk 9 36 0x359ed726270377fc6b174d010b4f6710378a420b97b9574dbc870aea6f8bed3bc376a0a9a46029f3db0e5971c0baab86b2b098ff5c99ca5adf50e6577be587a5057acfedac4e3a7b79f6a68f65e108996dbe8967a369f35da9afe9bd4d7cb2ac84d3c45d796a9ccf25d7e2638fff4ece45eb8a6fb44fe36897285ac39ed5f8091a7ccaf9779c88ad75639fa9be38380bdfc1c8cbfffb795bfc1a723a9f20ff25c7bdd16ae4cca214d7280fb82e2f39305c7d9f75fed396b1791f4a84ff85fcfc7bb3f20e14ef1ae213138ff65a6fd903dee216791b1dc1fda2cba46ea1277d399f7be89d102e7ca35094efd3726fde0a7b108ef0af97fe0e1500dad28f61e44239a57bbe57e0bf8d1b61de9e5323a43995376c7a7f2590b411d6d86eba60ba08effc56568c9d12df20e7ffede36fa25eee90dc6b07d3c0543bd3fe7b9be1dbfe2ff4c5481e5b67a5a1e60ec3a791382fb6826dbfe2c0b686e9e1ed1517fa6271c9b537879745aba6161976f40b55eba61973db7a375c9bcfd8778c6bff230bd3726f5e2e7d3dbbd391d0529ed85edb61d12df36c5dbd3da374fbeabc77dc177c89e080b5e40ff44045e42dee27153586ee94b587599944282a11fe35edaf12ac1f9fe67))))))))
(br 156
(pk 9 24 0xb21ed462d1b3fb6dca6a9ffb5609dc75656db78c842a0ba2d5a7707598dbab3a75c594fb8ea1f0e09ead1409ed1286c748b12f647f1f8a70cb3af2246ccb47d8ec9f89073d9ab09837b30fc87f49e7d3d7136cab256885d66c68b35e1fa0a5cab8f619875f099f87ed94fe79a28f35d3b61db28f43de9e1f8ddb6171d37d950ce9e41b9297c3f9b33c1ffd39acf8d5cecdadce5050790d0f0b9a4e353a7d54aa43cb78c9f524dccb824378dcace31bd067d4e7217394e3b971c53b59ad32583b216d956fe413bf4f8e3a9f7b3c6cb5305b84df17dad62c901c6ab23935bfd3c59e3727fd306e203abe6fb2db19fa4db2704ebec312b7886547cfc1cab37a375789c360ce291bc1e5a6d812b3de850147b9a17372125a9f73f0362b872d303787f187b3a02d16d4a626e5439e90e7569d87eb327f0e3bf4329efeb95cb859c9cfed36b2201828d63a22558a46d464e0a68fad6ef11163bcd62d863a8a83a93d)
(br 160
(pk 0 0 0x0)
(br 96
(br 174
(pk 8 23 0x2267dadff6cf49f556278dfb5be9d93b4b82e12b31ae5a0a9afdaabc33ec7966b16192e3f059c73d0f425ff9af0e019adb2be5982f2d69b623d25c26df9b269ad1342a2c9dc70cfc67e90dcd612d63158fa66c4d96c1c166b23fa39f8f4655fc388e7d649b2cc128da268704a2d361f9517f0e74b0f565591cf956407fb34e5c33f7b557ff9e205f2cc3cd299bc14974dafcbe13295989c2509e68bea65be330c425f5b)
(br 198
(pk 9 28 0x1e97e8d14d414db83467e5d0f4ec2717f746ac613b537a6c6d93cd1ed0fc3646e92f0c6d65630cfeedf6d9acd4f4ac6ef8a4d98d9aef0d7ee9bcb847ee6f4101a93681b1fab18d4bc6b8a74ef80bee9adf3dd91185fdf3e0b81b12d15362f19cb24e2a6b164f558db70729e19347bf44b9c6e420fd23ef65a688f976d935fce5d96a49b4b05cf84ff0e9a328ddd2db17119cfc2e8382bd534f4cb354fdf88cfebab6ce51b4d32a0ebf72e156f19c2b053e358b9bd3cffbcf4bc4d108b207896521711a697939284d25cb6df0b939506c4f1a2d4ed8709cb76615de41392e56e29b1e87aa6a726a9ca5c67ba6896536347a47cb8b6e57c02434cab7358b1360fd25cc38366b61cf82d756c8a2a177a96e171b1a3bd4b6cbe22e9cc39ac7e4ff282d4f54fa0b9a7a7f1a87a2f7e17ff5cfce3b944edb0dce489652eb3e7f1c7def18a2b36ca6a31ae0d6d9ca1b173f93f7e5ba36cb1a6b965305a966d5d554431425accd4febf3dbbcb0e3d22d2db63509233ea5ca6a79bab)
(pk 8 21 0x1c72284b6e9fbf3f91e168dc676d915f68409fb6c8d5c2328ceb3fa536b1078f271a9189cbfa119db6bea5847ee537d55843a2acd4b6c9fcf423db0bc6f34232a1309eafeb5bf6cb6fbc8b3cae4c6714c9672a5810ff5ac5e7d9a172e9e7a11f7934e628f44b19deacb0bc1c536d9ad36339878f1e9ca687a5e3a151eaff8c2a2fe0ff534a635452f9ec11189c7a0bcd30d4e3d25e3cd6fbefff)))
(pk 7 25 0x73f1db51ba0ed178d8719a9db21709da95d6671d3536134678c292d093908467359fdff4dde338e7a7b4c3b5d7119c4a18f66519dbd198fb128c133e4d0e96ca31eb8e9ac38959ccaa6c27ef84ec3a6c1cde8cfc3702cad6307fe1e7c4ba6c4fe336af97e6d0bb0e233ab9a695c27f8c66fa6bee350b918519af69b5e327cff563af)))))
(br 94
(br 96
(br 124
(pk 8 20 0xa4a5cb0b5b8754869b54ccdca57ffa3e8b357a9eafc9bc507c466883cb32cb59bc186df49563e477a37937fa097dcd8448ac3f8ffe6347bbe5b87caec31eafd1536085bfd3ec486b2cfd6a524de687dbe450514bc52c688cbccb823a0a096fafd0637b7e28d11b8b26d5cffb52e99bd1d456facd4e72db5a6b27a059e82da96615be1fda9c828e87d0f53c1a0e9f2b94afc6cbc56bef)
(br 123
(pk 7 22 0x59361b1cdf7b505c5299368c38ca7deae4c83f274b8af753bcafd22bac936090482a53595e0fa726e582b05e9e0dd25929e9a72d125d4b10cdc445e33bfe1ea33f84e9b5d54eb3f18b2ae3da53e6ed49bdf97541837e97fdec62f5f94e082c6438dc1bacb50cf3482bffb4f8b2168cde4cade965061bba43e7f70fb4b7658ce834d83f7fd)
(pk 9 28 0x132698b1ba6b7c5e0b277aa0ce30ba295eef7d39450bdd3ffe3bffe216f415b6174f92e3397929dfc1758ca69ba0846f79b2b8eadcbf72ac67f7d5d53415eacb0ba0c1c0f77ebd58d32ef4fa6b6c47077fc78ed95a9419ed8a6f54b1705c7b04ef7f68dd0bc2e440f437ae0efb95ede823f5637dbeb6c9bd69fc9b9a5d17f195e0fc1f9fdc622f9361d55d2c6a1efb6f96dee31b2daa0d074f94c9b8a176b2c8f7462a8a66ebafb95c7a3c9a0ce335fb180ba0fd8fdcd63d38c28a56446fedf1df079f27eb196e4405e5c0d225ef6e83465bae6dea3c4aef75d274f8b269d028587e8f17fc757e596f3de090f7491bedbe13f7a095c275b6a5d19e294f0c6a779f459495d4fee23419adf53e0a170b78f5a7a6fe2879b83aeaf529987cb11412c99829b0e4beb8f5fffa7d8386b0fa7fe9bfc6bfa769943eb41f4622db618c386fc6832cb44feefa5)))
(br 135
(pk 6 17 0x35154114a37c8b3992353c0b460ac33935c5666b6353683d32ed93da9e1312f4e3f0560c6674dbebaaf)
(br 156
(pk 9 34 0x2649b91b2b565225d56a705658b0f4464ba335e7d645978e5fe46e872ac1e03569927d482ca83474e40299532ad07156a11a5ccdb3f44dc2e83fea1e3353c2ade538d7163e0bfb3415ab19949563329ff609a2a1c7a33048ab2620f32096f5de33b88f69932513c975994c6602a88f646d2e6b2994f1ecca9db3e3029f3233efab41521c43c2eac7467e30faa687eb888cd65b235b64f42cbed5bd37fd35f63a0a6f0b94edae38732c4aaa25ce9d70e602ef4ecc98e9de23308acaa2199a65d9f78fe8054ce5d4f1d83fc762a89df0fb9a7f3dbf52e213effd123d6f4d7023c997fa78a09ed1dbc6a43b647e3c6894678d123d18f5db652720bcb2988828e9376a55c15c48216cb109a9c6db1da283b9b5e290970969c831b7a79570f1b8ff1d30529ccf1cf661ee9e52b213d4f07c8859fa72220a174565998b2091eef9f764a7bb0602ca8aba1e553445ab1a15356f578830a3a82a49a156a64c151223be552788e0f37e294c1bc3)
(br 116
(pk 0 0 0x0)
(br 84
(br 186
(pk 9 28 0x2b98ea7bc65fe3fede5e353dc664cd7b898d29fbe573787d756353e9ae31f68d4b6405f631dfe9a36d5714d9b43c8bbe0ff051b4dd6eba8f5155d4c820e71b6f9acd56cf630a96da84ea6b378d931bd34ee18d6f6c1e7795ce5717fc466aba85dff4fa2a6e187ffb5b2454d35df29a0f09bd99cc02fef1a7c8cc9a2a3c5341b46df75137e0d4ec3814c99ace5ff5a69720bbc8dcda876d8d48d4e542acb5bb64d42cd7f48d92c02df3d59b0e4a1acdbbcf19bf8735b4164b80c2e9f0541e463a35fa352541b7d51539f47329299f72cb3d711dd5ea6fb90f6096ccc6b08d4ff4d1b3e8e129f28fc0a0f1adec462e26e3d576bc526ebad53ef8c2a0bfd820d63f1cd04545a1e29bd37a9f506374e29e468aef9a25c668a5a68c2d7512b0c3b07f3607e3d3f8e66b576354e879f5b42b1b1fe68560987f191682bc178c3f1ea2c6c47876c9361b1e3b68cd0f388d4e535ea358b19a2c1904a633cbab)
(pk 8 27 0x1042bbea6a7d14043eb7348f66c114f6b76ab4c3fc58fe6c27e9964a62bc120d4803867b7b53e0a1c72f2d5357e46de618acaf21c637c80d6ed57e534141a7dad4f659c81ffb4d6da2309d047602c3ba4636ba65d0506d53e0fd18c876b8d3fe3583a7c8eaa9e7281cde3b5c7f15753a5b48a833db1b346b7d95e1e15de3d38d62d9756378d638c3984fd318cc9b525d06878d4de024e534d454cb948f5d3b237a2772ebf3db7a2a69a94d97be1ac08bc4e07ad48d07967d31c4e66d66b4dd2997384512283f35b51c43b31e6c26ae7d0a8241fed7553b7ca4a6cb330a4a8f4264b8ae8c46cb71accbfa7559e3a25ed25))
(pk 7 27 0x1aa363fd0f3677d74f236546b751d5f9a4a494dff500dc84ce383a8cfae536b7d6e5ede2337f8c12b578ce4e97d019cbc6df36559f0489b944748c269b29edf9a5308dbdf4661d8e94cf19bfc7c38e24d63301877960b3c68f0e17))))))
(br 98
(br 174
(pk 9 30 0x74a9c6f17edecb5b8ebe87db28c473587b32cc734f8ff3e87e9419bea325b4af1b9167969a166f136cce34ba7d651e2ce613f59cf0e6be1d94ea6aafaf19aca831c3673e38d878fe8be751a95ea52cd12828567d0c23037fb6621cd3a4588ee9e1571c14c9b0e72b26392e4dc943b0973c438d8bda867951a97beac877be25d4e35c4e737e4b98fedf73dafaf1849eeae07e9534fa57de89b92efa9de304bde6cb659887e35392e570ed87688ab7c1aa1d9b7d357e2be8b5c46a509fa306cd609fa0d4cab3665feb9afdea78eb88266e43ee9cb3995dbcb34b886572a1677fdc2ba35fa5a537a8ea69c9ad75a22a9f41ae34e6b9e32b87f4f10cff6785bb54d31ecd06ffafc6f3ac38ff13f0968ae26b93f4182ae241e1d0cb35330eae1553c9a034b9e3813eb85c3eff9aecf3dee1dfb42265a10bdabf449ff3d87d12bf069c94c67bd2bd992d7ff7c6ff70ed87592fdafe9825a2cfe912e6b5b49167e329e878aa7cc71afa69ab8bfed96f825cf4b8d4765b21a9dee3f)
(br 166
(pk 8 38 0xf69f2f68301cdcf9a70fae9ba745152d1ad9813eb2517082c1f7a4b032fbd5ba7df25e4571e47b6b11f8d42228377bff0b6f9142b371b88e7915c8d3ef5139bdd3987c3cb7a1976fa85ff0b4b69278e6c42090fcfe1cc4a1c8a8b3319a20b44f6e72894335c941a2f095fc0ddf10c243b0cc251bbe9b5f627cf6a157d9b2929f7906fa5910bc62195cb09653d323acf74893ed109fc13ee15d26081541a1858a62b3fbcda6f5396c4b6faf845219bd2a3a156b78d0407ed4917)
(br 214
(pk 7 19 0xb087dcf737f89d244aba672f79bb44f4caa96248fe1b7d128cf3e15c1fdd398ad64c9242974dff76a124ba8fdad119d153e371aa2bff698d514869f233dbbd1cc24fbf49ff1bd14dadf7d2f86f218fa28b9fc14d60e1bad3590ecd)
(br 230
(pk 8 27 0x24a94cf0fc9233c503ff6cfbdc2724bbdf227050ad714341fb5b28a7b5121ff336624fa89336295bd17c6599ac13dbd2163be95366abe0aa0a7d069ba5167ed49591243fcf0283f37ad30dd06fad40c1ffbb58d66a35cf1bd7c0aa4f6d394b431240e5a4cbfe823aba6f95cd42ba96566339edcf9a10e959e4935e467090be52d9f69bd74f6e7bea3641cd8d5c993fc579b0fc4fd0cfe33a3)
(br 238
(pk 7 21 0x2494bef043ef0578e0ef62a838ced112b3eebdc9b3bd0d9e825337876f18fd3e248862b58d6e4169f9ab4cb312dfa1f4510a7ce4252ac392d0fe6c3fd7c2539cf24b45ae94ba1239590af493c81b8a3714ad8c0969437ae9f4c8ff77842fe2a8368a3)
(br 182
(pk 8 26 0x759f3649d76a6929bd449cb1edfcde20fed0a353f925875c996c168ced782d126e1b8ea6cb65427b4cd79f17494cf539ff82925b4f8ce2e4d8e604ed5243f7a8922efab4d3e8612a7c14fe0fffeef68f8c24a28ddff7ca7c398cfd2457224acd369f0a79bfb45cfeb4d64cf27d0d4ebe3da159f25218377f19857c6592f8164bde0e255f4e9d30665a9875c89907fed539284ab70fc372a576b93ea608e9394fdde0ff5d053f1441c3720f6737395d77b452482f189dbe52431af2d74a7c97250dd28543ff7)
(pk 8 29 0x341f6b5afa437cae95450366717cbc427f2ccf6bdd12b33fa64beba8c129a33ae9a843fd13bd9ed73fc1d42034d91b64421d9bedd0637c495c9a54a5e935e575ea09e8d072c944da5137255d56effbbd968c1696446be33bd5ee19e0905246e09317be9622a0df4850574be9a0b532ffb645ea58b03fccf7a320e28069223f702492b27fc84e9a2249089fadf2cf69d1b56e9bf19a3de1f915ed68cd748993a54e12f19493ee68965c168a8b0bc670fdb3049c12744546705b077481b412fb7a5979fb85fc5ef76ccf88c3890d9e8397f5c5f2f329fc9b9519f749482467f3db9e3f10524fe339af2b22195e7dd23ea0e422a65069fc1b35e57426f074d919efda166bcba412a19fa517)))))))
(br 120
(br 166
(pk 8 23 0x1555a24afa2df01113a2d6e9e968585f662f2b3f7fc33e798ad680c04f6f52cc582f67cf2d4d12a4f3e3991a843ef9d903c4f03e56cd2d5c4d1f1bfe1d8583e2bfff3cfff9fa9fda1bcffb5559afdbb67d3795cd59e67bffbd5d3c5c3539156f23aa16f6b2b68c11ab7dff0b13b6c74d61720ecffa7b5af26f9fe41c0b7bee0fbe56c2a1db3d1282596dd78d27d6f4568a6e195fc82eea0b9c406f505fdc6f0a68bddec168b562ae2b92ac04a956a60bc1b1)
(br 182
(pk 8 25 0x2cc3886ede08bc1dcf3f4f62e74fc9cbd4b174dccef6f6d9cb9d05e0e37a98142e749d2bfc63acadea8390cf6d4e93e9a8c6a8a963a3f57fb8b159c127029a8cea7594f9d29955bdda2af5d3ce4d507154b57409a2afa51ca6f451795c54b766969a88a6b72774675c48a86ba7964b10077fbd05e31a953bd6287a2297154c9db7fdc1dd79072cd29fe21a65629f2cc4f8a175c43b2cd4c6aa7a5a05af029deb168b6d3ea5163af5416594d07cf20a9532a5b45f22af54f9be9c3d8fd4fefed)
(pk 9 30 0x3786ecc2313cc9d3579e13bc7109d24f1503f0deb967b6396522dd15cd71f8146d5e37880664468a4eb60b6050797e88ca5be8ba702c08533dd277ba75aa19a2d85cf8215593adc543f29d4b18dcb74462757297966dbecd2ccff78cb223578bca0ede474f1087fed29714decf8b9f535ece53be2885b6138b99575e34f8aa1846db1729be4432d88621ab2ac7f15f4cb578ab5a338bcbd41b019d107d12d92e2a7b3fc1fb9119078a3380e64570babdf2a5b2cb7ee13a96cb4fbbda222d8aba6456087fb44099e6bfd5280dd2c59613d5e8db69f1618c677b9bd5ea581a2ebafaf90b1539ff94a5b598ab6d4b4fd08f82ed13d8ab6df27b421ac9bd96f910b3d18d1f6bfe4f6b40682af2dae99383c874fef2dd17a534838143c87fa45c8bf20beda86c4f6b2c06a5bdccb173a728b71409a33e6abae38410db10568a6b6ce5f23a59c54b4d54bbe09e283fb3412f26435a4ced8cbadcd3ef41c6310b7a33a69951a96ba6387de3413be2b7cf7622ec14d5d3c14423a2e3873e7c436fac976953c9aaf1)))
(br 156
(pk 9 33 0x5596e1827233b6d360b46df779de82a430f3ce7db1425e0fa2022326c541016d94f48ef454d85abfdbb2237b169d58cedb0e68939153e8f242573287ca79edf24bb6fda68a92f9bc86c31bd4cf699eeffac34f9d2d329a9c2ea119f0e30f3cbfb25a6279ab065fda1f8423b06fd6dd793e1b15e1371729f6c13919cd5a2e506a249bda67b50db7f4ef7d3b070ef9fcf03f9bb59b08587145957816b025378c76e65069c8a2090c7aedbf6a64a6ef4d6fa29ed3602196a515f7dadf5085e8ef4ab07c2cb746d91d4106c358ee79c8737caea7b5985db78705cd93714173417da03e32bcef1f74679156db0dad36f1b5e47b5a9a3960a1edf193e87a22cd7fd2bdb60adf453d859af23a6ef78f0e27ebd86165777bc6973a408175efb2d1323dfb4997b494d792bf0e8a1f6b1aecc6b0372668a30b255716f5043b2325d875e29a9b06cff06ba25365beb5a6d8705c67cf19ed64fe58585c16f96a9a095ae28291fb412cf85c75cadf2950a28280a6d7dd1a80b73c580674e472a64d9ac51745d79078206cd3d)
(br 96
(br 198
(pk 9 23 0x17e16f52a9b6d46da341161f1ed9b8a4df7c6a8b7e2de594c5fa71a9293915ef0703605536beba59271672e4a18c7ce48d3e83cd09d14bebf32a087e6b3952b706b6cbeff8a89706d988e9d375d35938074b328d699c8e7c9f255f8b86f1460a53453bdcfcf4a70f4970e1ab2d7fbda2361fdd3e5909e69360e13951ed78b60ba3354c94f3ec682bbde312964f73505298966c99573326aea350a08d5944205cd437ca2dc86fce4e95f954d30e1f3d2fc8e0e050f9ae975e35f786982dc7327b5bebf3282d77a641b239f6880b019a61ea950f789c473e4f93eca275d170f442d603c53e3e550ec6621824d1eb2c8cdf07252bd4c12e55964be3fa13cc59b4d38c594ba9c9b96f19af046b85f0ee92526b69542dac16557e11c5530f56e2bcf87a2f6ed6a64ca9f658a28ce42377885cafca4fc105d4f5987a6b0b53a6c7e0a8bf8c7b45d047b071ab68250fc5e682e3dbf29fdab)
(pk 9 26 0x3582dd1dfb2d4b356f3eeb4eb2b137edde8bd345f8a74ad3173c76ff07c94170b01a68bce6083e8a3d7d3debd69a683c8b8ce7b76c66359c9288cbe0e13a6aeae9450f609bcd57e16b4cd653c303f4d29e0c1c972987a32e6d455995cd42c96da612837a5bdab2e9e9a4e67e5dbfee15aaa9672e2cd6ba9bc4f2b73d6acb14c12b2b0fd4e034152d66ba9b597562acf42fe8294b13aea9a5b8a1c51643c4b745e950a7c17dd32acf5cbbfe55b597d420d9bc46a60e7da6f8adb838de74163bf4257d823e3dad76b699566f5ff8a6f4bc6a7ade48ba255a28fdff78ef20a797fdbd27151f2338d4ecb1c9afe8d6741bc7f0c0fc14538817538f97b954b0d8285e39592fd6a2330c5fdc339ca713307dbd9f1066aacfa158b07ed483d5c2f26eef35b6c5928d4cc338dfef9b8a413bc5a914f74d0719d182d35f5366b36f8c460b97a6a0ec3859adb66a2f99befb9edd))
(pk 9 30 0x8607ed63261b5b118f9b335145f2194eb897219ad361f87ecc2b5641efc5e06f0c9e5627a50e1f35fb41fed60dbc72795fa994f30c545e1e93beef852be1f81f954320ebf5b2ad4c21df97bdcb13a6ad4e78f59595629fd3865fdf89d753c706a65d6616d4be0a3a1f659bc4352a707d4d051453f0defed0876283cd05ea787e7a5387ec3dfd13daa73d836db1d4f82a6cbef74d6d17dde21b599317bc682021e31fadae2879bcae894ec3b598bcd641532ff3694f6fe187b56412acf4a8c98a97ca54e5fea1c4e43d90be976f90ca44ecb4fac43fca9187c942a17b525d14d1469f3647cc9957342e23689eccaf9378a039383696fb425c8c87b21f4f80aacde26c66d6ba6bd3d62b306fe86d78c366f2994f55accbedf1ecddd116acbe29d6d56faf6b7c869b00ec895595ae682a14d1f2becb8b624daac4ad6452d82b5adb298eb2d06e84762bc4a1de86b542cbd135a2dfa6ccaf95d12b6d34678385ed30a85543836d433f508e87d34efc36d8bd4b13a0e8a170d50fdbff))))))))))
(br 154
(br 106
(br 120
(br 135
(pk 8 27 0x1edbd1fec38cf07b12fc373e72ed605166f21ed44205ff89d4b1540ee8ba8eec8395c885f05f4aa2b96e927c2480ede8cefb52c4ecbb3023079f06cd61e44effaeb9710ba4965d2c8bc449f69cc2f0daec4eeff74a0cd0fb6e665b8fc2b4d974b7574629edce2117085732e5ba6fe273c3c6fb9eeb7925cb2cf52db616a77d35f28e5466f85dbac4d61589cb70a5bb8d4b67f2e3510e3fee3bb26d3b119a53aeefcbf05f50581a15a409edf7b3e34c13d)
(br 139
(pk 8 21 0x552949f758eb5bedff27d9755dcffdb803c7e0366b775b908bfc4b8a75dfae832e1d6b75a943b149bbf26d1842b7deaef8ceb115d8d21ddb85a6a7c8ccb7daa32ead284be5c2f4fa18d629145edb0ddbd115dbf9b88a036b1c9a79578d592471afaca73a35d79378a4fdd3ceb6f6fc9babac95f3c459e93ac249e2b3551c9858c755effdddf0b3e9916fdd257e588e96456b7fc4e5f912dd7e21eb36d7fe341e57eb539c606c85e35da25c25f8b21b2cebaf41d54448feaea2e967adff44b7aa59ed1b555c59e572ec51ad5a22bf4fcf1b1)
(br 143
(pk 8 20 0x5d18d76f54f99dff0c60a9fb12aedc174ab36bbb9eecc69aad3eff96f349f552ae55d8435e13dd238698b222ad66445e15a7d4b452ad895e54aa067b13777bb0713706dff5d225d36eabbef45d6b0554bed2dc4e47770375eba44e58a06f7a4b1ed2c8248a96336ba7cb19e257e735d7dc6cd7088b089efeb6fc635a9bd52b55efabb6baea3a7b01c1069897f4861ddad3e3b3c49bab8c3a1bfe0d224769)
(pk 9 30 0x1146bbf73828059bc687ebf6a00ff69ffb10637713a36e5d14f6d33f4f65ca2d5d4ffb4cd04731b5a7640f4d53ef93616378d7ee946d4e2745230fd710afb7ecbabab6c840f4776fdbacabc867fefca2d52aea3626e7a1b26fd87a6a9abfde94f74c0dbecbcd30deef9eabc9bd552afd7517c1ded14ff18d4d222e75d8b2039af63a1df5c061faad55762bd3c138ca71dcf4eb6f83d34f39bec34ee98e5deffcb11972acdd4a0ecee14596237fe1ca77b0d6ee5e67383b84553d6a2dddc80e2cad2205adcd338eecce6abf6869aefc612eeae703d59b75796fad78c039baecd668e9ca9abb2badcbfdec101eae83c1a53d1215b9406695dbfef1b84b76b0d734cef6e9b133f26de4c2c6df3d26add7659348872c4d7e9e1788916378cf6a8168d3b04f48ab04877d7ed2dd7534d6bbaf0f50c58ddba8d6f63aa5738d2aa74bdc12dc14aeaaa5238390fd))))
(br 156
(pk 8 26 0x55166ba2cf6de86ed4e3048aa7d070fc06db187df7391f56b28d9579e432afda2557b65f73e12b502da607f3f766fabddcce64fd7a7889556e5c7719c5884d2bab35a6d7f461e7c4a5f7fc4ebab4dbd5d9aadd568c7f4722b688e748d9f5ac1ab8aa97c8e8b04462eadefa2b1e9ba91cec35db5a3197c74d2ba94cf8a77a82b4c4575ff050b3523df8235e0d2ab0475075fd7957c625a7d07a259ec920987ab5641df29c94bf8d8d61625ba6f1e310b7b5647eb1a2afe8d664912561de3379dcab5e1092cab1e12eb99fbe4fa92a4dd875fcb)
(br 96
(br 174
(pk 8 23 0xabfa3da572c2c7a37cd203beb2c06b35588edd866acb1395b01d4b0db97052dcf57f620976e35cb0abd9fd748ee76b2ac653ffd0b598f576d311a927db41bc8fa53e3d5906d961ed58e7e4ac32936ef45fe2ff55e1ffe15077e9e9fc43aa5dcb35c0d55fa6d239feacbb71291bcfffd4673a6d99553efbbec377203957febf359fd712961ad327db56c16fabb1d21856b30fc8e21cd09ede4659af8f4da53e3)
(br 198
(pk 9 26 0x1b53e39dbe294918bacffb9ff0a455dbf4122b497262a6a83549f15b14d50592bf5d2f154bcd29f3682b58caba23aabf1967c94b735031bc82373b84e6b3d92ec95fa365e3bab829a6ccc3454134ae80cd625eb1eed27a13d384fdb9adcb9287b55762092b48d6f632dd3b9bd7ff446eaa9f2cba61f5d7115b14ae0a17928eea42bce6a178fc2a46c7e6b20eb9dfe8896f7d179349518f50c35bb8fb97877fc4ea586bcfe1d940d3970fd665c6cc3ed8972518d6ed682bed0713a96eb7a94f3280f12cd1ffcb3282da64dce6bf14f96b672a33e952a9e954636a4d8a2d83b9adac3ab04e61dd0a05714bd7eb33490f165d6f2e2df556a15718567c650b38e345ade5cb914f5d2a59ed3e2721bacf76f355fa31b68c7a5c50c4654d736acc2b7d4e83349f55758f514c39a1630523ab5f)
(pk 8 29 0xc9839bff665afc8d34e52f1d5f03dfb5f8d8a4da5b0dc3c8ce7b23bdd96ebaa0f6ac789b077a641efcc623cfe8aacacf7573da69b48e5b80eca350bc2aab9729fe81de5d58fa15ca1fb9e095c0afe61b68f4748e8abb6b32c6baa651d451ac591d35ce09230df647a60633b0ce395d7e6d6f3c63deb0bfa7f23a2aec3d46e932efc3b18c3f3e8f77ace69a3597b7c3d12c8d7eb4d7d7137c2db5ce0950d4886bf739187ede368e1ab3d2937c785fcb293f80d146bfabb0fd1e553d73c12682b293d37e1883967f18cca690dd76e93501858966f04acc3adf8f5f43d469befff)))
(br 90
(br 186
(br 182
(pk 6 15 0x107b37b8a9867a0b1ef39f65e73a92779637a18bb159d3dce76f7da9d96163a8271a6fe8741515d63d3fd78475f2cd42b3f83c423ff72a09efe96c8e8ac3ab)
(pk 9 36 0x2f31e1d38d84396c9bbdc972faac8b62f1df63acf218e09092cada67eb936f47f875344e6d3ab85123523b135ce4cf7b45ae50873c716d95c716ff236658dd87912f14ad12e5e1d5ae2f5c7acfe16ec74cfc3a63522475da29fc970870f2eb4ecae56ae2e7e4483b348e7fdea9e10becad2f21cfdc77de1d74cb314e1bddbeb8b0e719bd179ab0e957e8bcb0f5f1e41196e390bec218a4db691bdc5eeb699f95a670d8eb3dd716f9ef7bf680e22ba65c9b9f821b133a0a3f244d634547fb24be4373bda3a96d962f6dc1ffe6593722523ac317ad35a2d153d8793f8da5e51b5d36dbffb27baccf7558ffd5fd0d966f74ec4fde8443ad5c7987393036e315df7ecfb4e03412763abe6d9afa93ce182c65fd90d7ed53ec8eaad92fc6ca72f1b3f5ea8da091d1571430fba73561db3f446bce76da93d0b31d25d718f23ec5a67e47fd0e7ee3a3644b63a6c39e9ead0871d59242fde2b9302255ef5c739f90d3661dbd87aef70ea8f26cf4467913f319ea7262f2634e9948bc2235e6c5e38ba67bff0bd6c36558b14d909794dd01c74c7fb7bb73c410bbfc36035788cce117f75a2a0e1f53b3a6b31d2132badbd7fc753f9e38ff46db77264b))
(pk 8 27 0x2dd0dee64f39ea7cbeaf30ea1cad6f143acb65ec1eba6dc73f9e4675527186af217ef18f13eb2d95d9fe90e3da8f6f687cb0b27ada19c7b9e82f9c3d034dbda23e8761d184e8619cff05a6526d7db96e6dd90ed2cb71b95a50e4daf7f0d9ce3a00fe3bf87a9f432f874f75e2f8f55ad6599ae1d834aebaa36b31ff6eaf2f9fcad5a67b3536b0c8c8f566d8b3b716629ed18ce825881ae986ada36a691f9c2faa2bc52aa18454ea4f4b35d30ea7a55db53b1a59158f05f3df7239bd9601a1a2b588cd6694dbed1eaa033dd36bb4d3d0b53a0fd1b79ccb70d8ecf4843d43728e275f2e6b354161cc9b5cce73482feb4fe8cb1e9a73c46326fa8d6f61ee695db41714168f470c99a671a0e8d8757ff))
(pk 8 23 0x11a7cae3a85aedf40a16cb23b9732eaafc945f9a2fbf9d25f21aabd47f8e91d4e8f27c76527a7d7b8291d7e7f6f4de3f017dc2adebb4787e9b8d3e84acc1a9d4f92f6e4ddfc7ff721f39965fb7a9ebce76d08d7d879b13e1b4d098a9ee7a7f3689cbe4789fe6cba361dbda8f59f8d3e15a791d975999c5e52438ad0ae1d6480fbd4d3ebf8676f127cf56998735899faea40f6f57ebab346d0773f1879f65aed69918d7dde31990c81e3fd744a8d89815cf9fc246b328f7fe521c81ebf4f2b65504b9732b95ff27dff3d52cad32c75ca9b8f6eb7abf3f9bc4361e82aacd64737827963a423d37f03674f32884b6e95a637c9)))))
(br 94
(br 156
(pk 8 29 0x15eba650f8343f5bb2df6ffb65bde355a36df11358cc14e716826f5960ed9e53c55e3af05350289e035d326e90fdfca7e732dcf078af9f44a643b352c95fbd6f2bc9f82109a60d0b0195d7415dcbaadd18217f5d6bb6d076caec779f78ccc55cf9fc88e99bbc635c3c6c774101a0ed944afc3f4cb24b2695d35051102a080dff7fe8834ee732a363188919a9d1bdfa830665a38355bb6507af6f2bf7a6b78c3f411d8a4165b3d74e78a574193efe0a3af1a91a9179d053e1faac545e5ad5f888e829191f0c0bc36d)
(br 174
(pk 8 40 0x238472f5da7d34ffb78eb2ca5f4147b01c633572a967b619fc3e1dae2f680ca4de8323d527cab7f839342df4fb56e93cda67df4c7f65ae994ad3d83bd5ab2f0ac8ed75c474a42fb4c16dabb6b0f53e6f72bd323a3cf1a8e627c28d6d6919791cccd69aa695a3afa330e63f2ac476d9b1fd76462aba7b198ea6cffa6fc77e0fcee421307a7f77df3e99eefce2acab3d0fc4f9e526f10a6dce9b622389aee1b72e16aa10a3287b4dbc997e30495a7b1169ad6240f6f4cbf4ca53e67855f8f4db5e73fb867b21bd363f4d2359bdde3019dc7a3bc4cd966d4ed1b59)
(br 72
(pk 7 25 0x2241a167b139ac8df40bddd143f542f6d53955fc452f9f22a39194f346d53b39c196e6b7d7d92e87a289ccb960ff6bd88247b87cf1b6646a7fcbc6705e7ab73d95c4e1f773f8b4cbc7ec9236583ff63615e9f9dee7bdc4ffb79b4fea74541d6e890b5d6acca0959b0eb89ec8c3e6f7b9ac06fb36df15)
(br 96
(pk 8 33 0x1fdbc3ebb5f8f49ba91bfe874c65d69a082d79ce41c361dfb551e94d389ab725fed599637a2c372dae99186d1474feca350f8c6bf554191828e8f5070c32cd6d0ee2cd5ce32fd6b15ff455fd9f6bf2d157e6ae936ebaccfa7ab8c0718c9f2f26bcd0b7afad2acea2d865f6cfbbb418d5187c9b8629fe8fccb7d521ef388a9ae739efe03a0cf6de37a6b6caf8a37e19cea56e15b3e9ad7cb83822d65cf8db7265e1cb968333b6d4b3517994f6571e9f47eb32973a29b586d7625530c28e75bcfbe3b21dcbae98f51be8df359633f71f4bfcf5143ee736bda31a6aec83865d6f26819348ebb453f915bd863f03fc3f187daa825e6d455db9dacb74d72b6d767b450f5fcda0fd1c2f46bf01bdab89bda4e7051df0d9446f552369767a9befff)
(pk 9 35 0xda2a2722cda9c66ab237d29e08dea433cb03f855d506691cae6909bbb3555bf0715e28243e6f6d5d8a80a835e470f82455bebb41a766b964d3a4f28c0a472f4f87fc28595c2eeda964bba4ad9b72aed1c3eda9f23451d6f9e996d6048e99ac06fb152bba5569f1e9182a0e18de9f2365a902d6eba8b1550d5c6cadf363af2f12bdad32538b0fe5aec0d9a3a133f8229ebe0e1d36f2bbfe834dddfaee2d82da399a1e53c3fabc91f4de9b85b6dff3588b414aed91ea6c6f7f5391d0592bfbbce162148eca463a8272d518db60c61b6dcd95d32ee5791c7c61ddc3631b8eb887d3b2b8e918a88b5b63da4387e57b58dafaab07207935969b5d91aaae21f0fc7ac3fd873f215d5660d87d5ecb15418eaec8df43f8db0cb736ac48dbd6f7a6d926ffebf1320db7c5739b63abf7391a28f5484eeb27daf7)))))
(br 90
(br 120
(br 139
(pk 8 20 0x3a6a71d5d278efb2a8876e7bcf10d4f3ef7a3dac88658dd8a21b5844d654ba6b12ecc1d8342b3e53c35cde291d28b29f10c2f5922cf8d98d236f9bd3a6bcf98e4f81a8447ff6191d54d63f74f6451f359d7712b5353e6a47269114e8e7447a132ea9626b87882c0deb4f8ea86dcaab7f19d3bd3a6a56be3b976f47110b6cd7a5239d2440d46aa3a8aa7ce9f4f590362393c75d87d27a7a7e36fac39a7bda509fe2ff3593f67ef9d3af)
(pk 9 29 0xebdb25bd019f4ae0d1782bd72afb8cbaa2d9103026e23a6595cf08c6cf746258aecf238f84453fb9a91d9653bed99eeb775d2658187ccb3a9f29eaccca737a0bbaf73e85cf235cf4fbd45eab331d4d3de09551cf4aa2f2ba60312c712b542f518deb2ca36b30bb11d18c3e9a3fcaa7a53a372e4dba0fbd889aa7ebc2208dbfd05412dd0414453e576d9b675779665adcc65656fb4fb976f504d64e1d2a2badc15a40adb4f99fd63daa2dc3e23f5ec1ed5471f1b719a08f554f6d5add6b8a76db5d8963a1f44a8713d74a79ecd4448e2a9a0a3d4fd796e9a8c53c569d0c578a9ad746b1bfecc63258e0e5a7cf6ba80d23e5896d7618f94f0b6482919674f4a15c216bcb0faad7635ebcf647693fe12469b1ec503453d12743b5c4548d4af518d3e4745e7))
(br 158
(pk 8 28 0x50a9e2adf4f965b2030cea9fdff3ac7489f9eaa3fb56c8cfe8e82a9d0ccf693afd44334f3a097c828e16221eb97e699335f7dc2162f8535d1f3ccf330ec74f5238cd1e866e50fa8861a1e57675ca06dba762fedb84432f39dc2470ac5ed42cd7239a85ba695511c1ab7053f9373a83aad4e694f9133c8effb9c3b550f2213fa7c2ca58353e7f2299d96d158fe8779d5c0d5dbed4ef880dca71a6be8cfdc9a0bf770884d55576693dd5e67d5db95dce3a47461b73d3ee7109acfe3aba5f8a3ed1ae201e830adbe2135b9cd20d52db61f19aec863a6795e2a7d55f4454a6c1386e1587d76df7391aac2d373cd48e57c3)
(br 116
(pk 9 37 0x36d3c505628a6abaa691a365b15a6de5aa8b1561acec486ba6a1353a4d6ecfa4b6c91cfe8a838567d348cde37b6cb27f1fcf0b30b1d8e7ef88ad6dbe727909163f7bd3a5b60a4635ae87fea7d499ed9a1c5bef567fe9e359f764e8ad659180b5dcbba8768390d35ce05456f4661db0ed554d752454675aeab6c4ba6bb2f7d9cd343e65b49bdc26b8b2690997765d258cad4cfaad97491fd1750442a1558bc97c1e231bd4de416a4741cd28ae71c43ed65d35556f4ca0a47860f91b0d766f3a7d4d7f0d8a11072c121d17ad863aa03a686cd99f1d2c76cff9ec3c574de9e27e427d339b280ef4f4d1d3fae98ce4b41c6e0ec135016d6ab0574dee71ac6b6f9f1adfc83663fb5fa4f858eacd756f496550fa382918a4d5cf169405dd4286e3abb21856690fb973daa842fe6b07ca6953b234fb9c6f5d2093a0daaadc0dbf8587541e7c9f8fe8e5d684aa3b965b9fdad4a73a36ad6f221d5d2f6884fed925df6db290b410537ad5143e476d)
(br 96
(br 123
(pk 7 22 0x7d3eb4f4f89635b16730ac635a6410d505ac078969f2ad882780f0ab4f2cfa2354c7154199325f2d926b870bdfccb179a7ad33da09a8a9fc349f8a9a11678e5a1a36838966a5b915d406f49a858a94ffaba4fc07acc997fbd72b2b11471351436b334f04b6c4b23b6935f4f6472cbed144b467fc9ffaba93f0b2353b6cfe333596c8e3e451fdc6aec3)
(pk 9 29 0x2cdf63abe4132c2fb33f8b1f7259c647166b6d57cad1d1af6734ae695d86cb14d3fb642459afbffb63789a7c9a7fdbc8e3e417d87ca934e56f7b835b6094faedd663567ee71db6e95527e9daf9ec45710f859d6de53cf9a825776230ece294e662fd28a55d185e23b2ecc4b32fdccb2a6952a287c745bbb4f9eeaed6fa118fb25f53e9a7f2e9bca55274ba6f0d0fa3f751233c1c826f7db13a6e21ff1bee7d292a1d2329225d0f8e9748b6f39357602cd4541739ad1f37beca5b6ebba6907c0ceb1710da0c666d156ddd55290fd88441b2f37c541b0ddbd19c6683a2becaf3e27f2d04db4a2e396d65b8a84fcb352b8cfe80d8ffff5d8eaa74076c8495d926b34f368bc6653d200f6488dba72d3e127f348aaaad30a97975ac66fa1d1f0b7751b36ba5a78d3d4b8c059a3a56331d4e27ac5712c68717b7be8d3daa343))
(pk 8 25 0x3fe2f81fab7dffa7db6fe509d3c67088d4363adb73b688adb621aafa307b2f4873571b794975f75f5c47564a76577d1ff9c221261b25ce78f21e206dee2f4609f8d6b8bd6271a1886aab8a6d21e246c32938e90e379f48ade892b82a1bdc5e9b9e206ce3332290eac0d9ced46b56992e9d995c75b6090fb6dd0be1b3ac6d37bddf5b62f1d6ebc74fb27ec0bee9e3a2ba4b7ffa08ea6d6cacfe0958843bdb3c9edfb2eed8969f8d8b8f3b7cbe4b8b23feccda2e2555c21ac807ff5c592f68ffe9044fa3a86c3ac8e9ef68ff455d52a304841fbbe16c250c661d37bdd7c5f4b886ae456d3eb586c6a5704cd8985f46ca1dc63aa76fa90f139fadbecf63fcae73b68447f07f1b747f8bd0cf717cd9eed63fe636ec6ec4473215d1ac8134ac315d9)))))
(br 174
(pk 8 32 0x29447f4be1bedeaafa2ff432a2786f7d4db5d7653d3eaa551a364725d4e218fff4974d876097195d64436fa367f8aa929a7f6796d87b319efaf4c4e46570b238cd54b64b9bc363fde9e9b0339f3ffd352de48fc5ff3a93d3c2f10d24e9cf6ccdc490d8de81e4876330b1fe25e58fa2fdea95966b61db25fba0f88cbc9419cc15650ca8a6cc1b2bb9c423fc121fa7c7f5b52951ba1da6c4a21a484b0743c3afd4abaa0397c726a7207a8710aa2738f92e78e21b79329ad54fe22d3c7054fac95ca9969a25b306c5f218ff2f11eca6cd733e1e5734f59a9d364b98e3f2d9ce2153acc2ad69267b64241f949254f9bfb49a43c4e8911fd051be3644a3a18588e6637d284b9665a905e8d7d37e337cb30a9f46ce329e53a30497e4af1a244e6a571985e92e7f7)
(pk 8 24 0x1ee21b9c8efccaeb61d76228ff8c2cd0e3f32d34942a8ffddac1f87e083f2f118824361caacc7cbf0930fe32fc7e167b79cda73b58a494431561c12b33c74dd1b12a9fe8865f235a6ffb644a5e150aa1a08579ceb0f8295eccc97fdf63b2ed946c24f1bdc7e2526f54f1b28be65e1c1b31daf3ee88a3e47739b4545f6b9b1579d0536168d9cf871faea41255d35d5996e77e97cf1a0b682874de8e61c75a9f5484dc95874c964df3e575dbc60d290ed66ba12fd0bcb0b2de9af2834330e251bcae483f9b09065c7390c12e5c2ccaba6babfede5d485763e255d5b8e9a91d1d281dbf0be6e274fa1aec41e7e9535146495df33f2c9e36623335d0bd6659f597e553413ee33d9655ac0306743745ea7158210f2a8646829acb7b82a6c66fbe349)))))
(br 158
(br 106
(br 140
(br 120
(pk 7 17 0x22aa9551ffe35a581bd120ea5cdc6923b8caa21db36c589c5bc1ce36b4f9d6fa0b774d9acd2aa9f5fa2b9ca76229714e9bf2fc589dff3d3de86447aa9fef3fe83864ee234ddd11db82cce19e2a7fc65cc25ecc7e3bd3a65c1fb4bd53b2de1e6dd0b9dbe0ccfaffdc5571b7a694fc1)
(pk 9 26 0x2850d0d07ef0175b1a696f907520aba0ae1a856ee41afbc4eeb7fd770404d28953b8c8c29eb9bbfedbe9d9b48e899a20fde807344eb988d1d54051483c16f9ad7c77c19f11fd48a1a7def513d3b6ca9cd6471623f70291da878c9e8f367fe3c475dfaee4d37b74dae1358869a5f8287aa8ce2c45a0a915b14825f6afa9b3e2aa72fbd7d2347344d1b8f3986431dce7174c378762274de894ce7fa75a3aaa9d7f8bbd6b37d5fa7dced1d9586bfc5757c89537d7a9d6d1469bf1835b168aa9a7befac7e07ee7d13457fdc73f6cb6d68b5bd366d350e968eafb28b441f442d59b0e55fff7955a241c3605a4e7b8d5f66ccee930f69a3680e6dec9e3c93e90bacfa6a9aab62552982455fbd5d69f10b48d6847ba0ad37ab25428db78ac77a4a410421b7fec4eea439ff552726dde671de3f6b3ffbd2c744c879f53b24bf6f53e27258fcf3bc39bdc9da2495ea6b4fa080d357e6d758a5c5aa43daa85765335d551cbac37b9e347026f88e04ccf7550a0106d871f935bec358ae82d05296a5d68f1a6c6bd53eee77fd19))
(br 133
(pk 9 27 0x384deaa9288b0edbfa155f167940cfd67bb8b29eec3f0ac23ce1f6e8b529ff646f5cb6d7e38ea87ebb7df1955bdf90897882d12d92db7cb64deae8657ee54a37fcf8b7225bb8e114dcfebfd15552aef0cb7097e9ddff5da95a434bb82d7cb2a57fcb1a10fc4eaab778c72ba8d0757afc4b144f24bbb8ad2e9ef555ff460bfa838ef4a17d37164bf09fc737e9f5d82dcea5b6dff5c5c22ad3de4fa0e0931ae7d177895767304e72dc8aea9512f19643271894a7372b5388d7d7674e5cbefa349dedd370586845c652e0e2dd7fc634fc8e574c4e3bddd111cfa85550428822a8786587c37b192e2b462d56377ba64c3393cfd8c8979f3ff7ebe3bc6c77af2dcfe44223f385f653c2c698a252f3dcb98dd12b987255784acf3a725fc9f1fafd199e41e599fedf77e708d3803222bcbb8efa259198675e3b8c8c989e1ccaeb36cb94a7a1e7725c5afd4ff46884edb44aea3cf4152fbfdc16fbd52cfebf455dabd8746a172f9553867d0c0a8c8548fbda2330ecefdf0e60ce48bf4e23c350889b42b0fd5ebb7d725753)
(br 161
(pk 7 28 0x26db44e15a9683907695f9fc6d72bff93669a36c95d0c925e37797cdf025d26ef95d497fcb352cd3de19e0bc62fbd4c98e6d736aedce168e14a193fa6db5dd751b7d8082eac4a5f78dde2c62380a08fc7773ec919f6e19f43c864fd5)
(br 175
(br 145
(pk 9 24 0x114dcba34c07adce39a50789213973ef036c66db658db82134da432065c69b91294449415078bbc66e5647775cd95b97c678d62b72deac32f99f3bd6ec0f5cc8e0313dec64929e0328dcaedd4aab5f94abb36fb34c1977792889ab9f3bde33b85bbd1c6ab0cadcee29e698ccd2da069a4edbacd6a867ee5d2977a690cd7935cabb36a5a330ec1a255f8b35592f926c4aaa55dd0cf5f4a648fc9f08bbae9b95f6afb12ec83edc64ab3e43f9b57bddaca52eace6c3f7b8870ef4e38e6fbc7336d4a23b26f445cbb791a44a68f596e45779e2719a6d6984b9258adefc71fc71df69b7911a5589123aec974f2f9648439ac4bb8c59d7043cddde5bbb8424e7c7a54936db4554934d786708bb81e2b4df26b139b57e325589477efd90ab53868cd3653f5d5f3e126dc9fa54dafd56f76f4dae5e0fe9)
(pk 8 24 0x134be6bbee6c054eaa39db26b6d26cbfbebf34800386fba6cf7770ab353bc6ab9e0cf01cd95bfb913957ddd7119b9d54e55bfc731d34d6db6505699add28e3b9ce8ed9a539c4f2eebe697b82d7c9ba41ccd77722219684db1139acd2daaa3b915394a8e2a02f9592fc9b6ab7c92bdeedea0f43c8eb8aab3d7eb74f87e254d15011915a2509cdf271be20076196406f552d9e5ddb5f9766c1a8c9b57adc8d24cfef))
(br 155
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 182
(br 141
(pk 7 21 0x112224aeee1926ea907223960e9b0224933f7fc7783b6c8a85552d67a6c33e326fb28e6937c479bfa97e54f57caa9a5ae2362089dd4a195f9ca3a9db2d6af868b8eba8e6f81856e95f90d128f150fdb239fa03de139d215b25fe1fbc683dea69b7124af04abbb)
(pk 9 35 0x1361fa6c92cf1c50f6192f74d4e17f749377e6b5b41e6dc1ff383cfc429c3ca33f71abd7e4e1158dabf5d7fc3f529dc45bee4e1bb00cebbd664378cd2aad72251d5629d1c2c61f8769b6bb4555ff11d64924dc0e621dc865aea7110aba170abc6656be3bb8ee05a25d225d43295b438f37595f9fc3f4708db874bb473fad367809bfc02a768b3c47dcb735dd2a75baacdc0879bd28088977dd24b4defff0788e12eb97708568f153fcd80ae6bf0ca9dee0f15bf788ed21dc73579ce3b0cb7d4e2510c4b9e1d77808b18ff57b275b5c0879b1ad501b9daedf7c9254e0f177bdc06c46a68bdc74daafe9539248ebf2d39bbec3c8d24ea57c9af3668dd330f7452a4b5f6cf9251b7363fb4f7844084edbaa5b832d6c4392259528e79bcd8d204671ce8846dc4e6d5faa8eeaa035fbe0767739312a2432354dcdb4dd1ce7e44bb547fb108db96f4e0e91f71ce0e10c229bd958e64913a9d55a23c98a9a5efe3fa0fcd50700f0ad1eeb6baedde695523c1))
(pk 7 24 0x15e8ef70cc2ae46dcdd1cd7e8f8ed576444703c571068cdde234a3ac44daef6a0b6e5386764a439fe7dea825f550ad3388c1c32b9b659ece69db5a8e1e4bfcaefa1a60e92bb1a6b17a9de553e6bc1530648eb11125))))))))
(br 102
(br 136
(pk 8 31 0x6bfd17c59a5ea1e4fedeac501ce5047752c3aaacc2b29a1e8a0b5b88a0f29852396e159c82759bedaa76de9c965c1af1a0adeec3e5f433e87d7ecf61d129da85f7563bab8af778f10c2464c7e419ee2f0c3ebbd98e8599d3383451270ec2b4787e099a5597cbc20da36635fa868f2b8285907566b3eb1c1faa61f0ca4fa52d14d35f730e64169aab2f05b3ca44ebf219a8ffb0ef94d390abff72ccbc743e535f133f5be8f67acca57168a082535ee431fdd)
(br 133
(pk 8 35 0x4a02f5f464aa15cd3c6e82f8a8339cf2263c5b92b95373ba96bb4791e47dc5f05f58f2f9e7738c547578d07fb88845a18ff6235ecf2519e0f24b76cdca1412c511aa008523a88395f46744ffb9ee2ff7d98e825055515fc35feee6f911010795df79f012ff326acadd23a7a65bd41824b2b16792a96aa7bbf9eeee1f2e97b95de3a72bbdf0639eebf3c8a8aff76f44f3738c2aa2d105a897796e2c1abb1d2cba2aadf82cdff75708907dc7e00c522bba3c757e7271aa2aa1f9fd062266348d2348e30aee5448fe1035e83c7f22b3167efe3f0b2bf3da259beea863fbdf95fe89f0adfae68f0fdf5c95d4c3be0dd55053fa25768343)
(pk 9 35 0x2df0b02ef5b9c82a85a26958a1e229e219fb816bc0fd14cd18a18a239ee92aa091cf81433f723830084874a92966a788dfc2bc2a09295ed5541715873fc794c49296533507ff65e09748aa0c4e7f57d585d53828a72fb5c42c8c44d55cab6fbb8d94f87ee106cb2270ad7159bed6ec39de08891bd50c03418be680901d68ccc99a59e46ef5d85bec4a7f4799e7fab4d41abd1cba2c91d0cfeef10f7a5734524638fcd202008c77792ac5f7759eaa492c999de6b270b177b7a37015d7d82d439a21cf849019bac6fc1f64aef1baed50e62c04d5178bfa642cd716f567e3c4e3ec87a37e06ee91ebf638bfd5c99178fc6b1ccaa06ac7f21f8c050959b7a5e26b1111e6613913524836721774aebf29fee18eb24978daeb119acc86df531d200fb30ad0c556e0a27551be86e96a692ecd7d95556ae21a4bdc5e990b7735dbe490fbfe3382d74867a11386e19edc356b3bb1cdf47a1ebf231d5b9dd77ee00fbef53e21b5c757eaa6a4783077340253da4aa2ebfe85e77150e646d743c2d34d4552b8ac4f15ee0a7f41abf0c0292eb918cc7554d78a6a4729b0e775f)))
(br 90
(br 120
(pk 9 30 0xae7c76b5ccd3dff351d3d6e35aeb6341cd3cd51b6f5551c53a38dc33b74f8d7ea55ffef801d9aa98de19e4e56e0a0d9c70433c71ace955ce41b4ca9addea6fb5e937ec446dbd53ab78c275c5193c8239e55e954b77b6de358ae98ff6f210dd14ab2d1049d972943699162386a53df2ee083ff7f7af68a61b14fa419ef4d62d62ae8dbc62c63945eb9bf3472fd01a76e94d232ca6482fa1b9ac155fdc598ffa51c5f1068764617ce1ced6239d20b1eff391bc671cf3f5ea2a5944810fd691653ef444d46bab5e4ec9bb7c7934ec29fca6f9d5089ff5f17fd768eaa0d5b9df565886c2b15738ae2b04fa53cd75ce534c6bf53942918766a7d0c10d4fe95a55a34ed3e0305157a94f55666b053cf53a1aaa38e54741ee1234d834a6bab7332de08fa662c4729a0ef94fdef7352f052d5e0e0fdd19bd57307d65e3475b9c8b30474d5ff0b5521c5)
(br 116
(pk 9 33 0x11c0d72b78c04b22860e6ea7fd58a686e4db71a624028ca72aaa5553d59357dea75c1069fb5570bac4b52cf6e794ab253f8db3f48ee7161bde529c9d4b67b0c9e44e1a6bcfaedea829a2dce031e6ba3da8df16277fcd2a14f911bf422797c050415913e85853efc40ae3143f4ccdf9a47ee7591ce475740cff6eac5c22759896db52d6f42738505c78f7eb02826db52f88bd5ace78a00a9515543ee16b448a86eb15baec5bb5a3d1b6d82d5a0a7cdaa629ccef6965c16b85b62fe9f6aa25626b52c5d528b34e782e7dd64dc0954299e72be6d9fedf36a848f8a5545509a5bebb6dbac1406e60e7041f3a3e8a91b92faaa27fe1b234ee971b70974cb9a7ae0e4e795c59fbe25f9cd75d6d0a75810976f3d60b5c2258cedb7b5b21e4d2b3e55d8bf3e34adce96e2cde80a6ebb7c9bea32e869ffe3c75e7a3e0fb8b23a44861167a9a9)
(br 104
(br 156
(pk 6 22 0x158ecdf46c7ce0a59d74ec27d7db47f824b24f38db2b896650ebc188e7b4e835ac9b571b6a876464f91a98d53f14462d1e235cd48b752dfc3)
(br 186
(pk 8 30 0x7fd59ad42a5bad710fb1bf68a9db0c4e8f6f8e80d55512b82b002675717a76a6bb3ee038ad3a13ecb3c54d6eb2fa0c16083bfecaed9015552d4c5478292e22a8aac581ff3caffd95e5ed5c512c941e568a8ea0938d661f2ba91d113fa3d51f74d8e1395c5ae16d91544bdd4b794dc45ad25d3b6d914ea65ea7f3dc2f38dfe70521b50295b34d726e28eb94be468e26f38e85f13ecdee15fd829ce35df0d8bea4df533ed66db354d979062990d123a47419fc124fd939d5c0b560b8f6d)
(pk 9 26 0x17f5ee532933e29cf421fc5fd2b3f138cea8b7fbdead9353be0d67ea8a03a78ef4cf8a15020a5722a90ef8aa5be03ce8655bddf429e789c14e7522f01435443fc078f0fe5150eccf25086edb0fb9c0df4b6acc33cbc3fd4a2532e69ef2f27be0ab37ba642ccf8f01fb0bc8f73b6bdcef53635673638c9a3addff6a4866a4dcbf3c7db3d487c3745532799e212dfc970114d985e8ebe7d053955413bd0c75ea6a1602b328b443e72f8a6a4c6aadea8f4180ace29f7dc4ed60fb82df45cf3fd8aa22f978e9aa691c6fe7a9aad67860da37e7479adbd1ff649bcb8ff6e73f2ae6592ec7534d70d5c48dca86572adae2c6baa23a691add510b7b9aa6c053c5be5e0ebee8947965731d23550b52c303381bde97d595c04dadf2961a982f139a8ebd252f74485af8fe6d36e8471b5d991)))
(br 156
(pk 6 24 0x7d4d3eb519bed1f9e1d88ea6ef552337e6cd2b717e9c399ae6fb59b4fb06b887646efe733e2a64a47d845b73c5b7a2faa9c9ac108d545a853b778e9368edb394d35c3)
(br 135
(pk 6 29 0x2766ddb5089cda36b6ee8e31b87d4b5d8e3a76fa930da42b5c4ba74126ae70291bf95c7d9a5ce7f0ac292e2b60f36aed4e3a1f822fcd1749735a9d3ba134fd39e3f3c05362233)
(br 133
(pk 7 22 0xb15572b41d7305af89c05429f8aff888bbca721f0e57db2ef0e653cff1879effb5c4f6ca7edd7657738cf17151846bea14180a7ce82ea277b3d42eb0b5553b650797e0904be9fdf1980fb851825716f95c03d4282e51512aa861ad552b57c868d05ce14b15d110b6d7d)
(pk 9 34 0x1a33eb7b5c2225e2589cd21f4f856aa238b05668547e7887f67f358cf34a3bd5043ebb017daea9a6c08aaa9d768e47cd26c114ec5511551fed74bc9a2c6b9ae861683c66d93faae7c1d5b9c41af9d2a94c2fa7ef14ea7320bfae0a832ff9aa75c43b19aab94d67f26d3eba82a6024d0555160dd07ce09b4763458d6eb9a082bed2d27ea8b6825711fe1d8cd54fe5327bbf7c29a390dbeae0ab5647cf4d7d96fff0b4dae978e9fcae8c0b4d52d6e035b77c4b13ae23a19ddb9c4315a3f3c5faa462fcda64d767d588efe5735bbda85372b7011d23a68777c2f09c11535563413d23f93ee48f1e572deecc9d5b94d2b3538d7ce419d15d6fbe9b9e36bc6a72bb9c7fdf9b046ad54538db7c730348f4d9feadde2ac8ae8563adf4db589b355dbed43560dcea39a414054ee7037975c8314f53327320ed5483e9c58d667f414bb13496574df68f6d15eacd67f1b67c8ce716de49b272ceae7ae8670201ef2f8865f1437d32ae8e8afb6c8aadc8ce506ffaad34d406160a5fc3)))))))
(br 156
(pk 7 23 0x462a0a9e576229f166a474dd3412e49edef1d3377db5256fcde872c864fefbdb2832ac24173e34f8c0d9a3727ce5eaed30e1568b291561db2c9049ac88e44a34d3ed97fd6983774f6a7d74d5bee913b2456bfe8af46d07b0e22ba2a52dffa3f1b5bdc32a9ac8e8aa61bd72399a42cd48fce4fc1)
(br 96
(pk 9 28 0x2ac53979b4a5f55f5421779285fce58e4869e1bb9defff4138e8dac5bcdd309dac670741514fe46724755813e34120b6cbcafc977ffc53b169162ff8dc4e5309dacab33a294eda7f9b06e7fd1ef395b9189d3505eee50b2b84e0a8daa918fcde6c4f7df162176568a41522361b97d38d5045e8a4a4da9f241394eafd4aac39a6bcef26f7ab10bda85a6bddbe52255789f6c0dded7a616f76fac7bd15ea7d5229e970552d92276da939e8fd9b6534c8bd4b7a68aef139fc09fdffef1b0e2f0b2ff6c9e507bcf7f509d65a42129a0949fcdaafa73fe27ba61a49dacdbd1b4c61ed94c8e78eac5212b1129fd35ceaf220ae5138cd5672eff559b3c68e3a0b9a7f2babc4ae72377bec6712a366cbaaa9656bc7362135f0e8357b9dff7bfd4126c17deffa0f7a7bb7a3e589b77caaa46d2277e8a2dd0fbfb365fd5a0c7586af738db34fe82467d2f1b628bbf4ff542f41455305b482d5669729fd06f54d22279f)
(pk 7 25 0x1fc4a2755ae8fe0fc0cd76d68f5635faac51b6fade6cdadf4b1b5a2a0a46b70129e2cef138948c55bed5ffbb324c906db8661cd01f9112ac94d43bed925e19a9167dc29ef3585a0dee2f36c11562f2935997d7bac44f20db4fb8db45377e64858fd99badbe70d73273a97b5ff7a9a506aa2f68824db144fecbfe6baf))))))
(br 106
(br 166
(br 120
(pk 9 27 0x68ac53ed182331394f5bb9c6f0a68964b1d7fa0daebd63ded9b61bfa9f7da3941a5075bd188eac55acc32ffaaa6cdf6f5d7a837d6d4ffb6df25368a0a38dfe3059474db9356baabd53ed11caccf6f54fbffed0d39b6c75ff75acbc60b574376f1529e0898fb7fc32477b09f787bdb111d416a09afb80e7fd672602ef41c3225cdc75a2b3f5914fda3ee8c12cc4cb3f18de9b9506bf463eb78c9bb7b85ea83a95dfae02b7cfbddac3ec1b803dbc94dd64d64efda34f8dd2af0cfd344de8ef54f9a26f0bd634c17b936267598dde462a2c9b0e22bf58f6a3e8abc75bcb1344756f396bb0f1b346a83ade0628def8bd5bd0fd74d4215db1bd362a16f95b833edf1b44e53e41ba0dc9c6a14a64fa31ac1c53b11622d0f8a3edc8ea1fb3cfbb30cbcfd8702d27ef163b603f72f)
(br 156
(pk 8 28 0x4dbebe46435d554510fc05563934444041d23be35cdf3bc60938c11728623288341dd79d357f4347ec49bea797f5c2c7d35dbf0d58e2de9cae2c389426df1d1cc15782c28e79db6319a4bebab0c8e7c6bb851c2d75413518c8eec9b9374fb5c09f3fa6a17b00cf2af1ca243b12b0d76476b0d73e1693e4def44405cf2d04566d313cb5f788d7c47cdf3cef4dc6e61adc589b01fe36f0285a910c109d558a7ab6b61c662c8ec511afc7f48c6f61de35baf8bea59ccf1954a91c94faab2935da62fef9872318cfb55e311af2dd762c9f5bc1cb)
(br 102
(pk 8 24 0x57805d69f2bb5c3f009aeef39508e27fabfa1b3e951d61b7d96e0f1ac05964a2da383a812f037255d9c8e8253eaf46017b1ac018f7597e1986d753013f4548c357b397a814307e8216debfe593495ce486221cc8f713fe02ef12997878a6b88f2cdf2f2384bde2223f75f0bcd71e2f6f96444d64a55f182ffe55c384bde20fb1b7f82f46abee7b88ab46b01276d72f7be1854050ceb010490fec7097a38430275b5b7c5eb62d8b65e96b7d12f1bdd58c7e1501359393e6b01391d78fe8fbd761d128f6faa9872783ad8cec2b863a23f72c514b371af6f0947f41e2a21944c30b2fabf0e34e776449781b61c7e1d27461d86f47f6df35a0bea9)
(br 96
(br 186
(pk 7 26 0x9b73a1e4bbfe0a7342fb06b6c5e9b1df16ddff20fe3148570b7bdfe39d68e80c12a378f2c17f7bedbcb53bdac2f9b8aafb39379a9ac6af680397a7faccb8229557da853e82df41cd7ee14a31497b7cd683cb8ef6f472c447d8cd88887e34153bdfe9f416cbd7ab)
(pk 9 30 0x9cbabfab75d87ef6ae2db1d3797c4a7d2a65adb0c6b5300cd6eb133ac4755f8dd2f52b97d1eb79b1ac26fe3ecdef9877d524137bf5a9562fa38a7d2935a2f387b05fd460b536021173c6ad757a9a8de86252f956252fe59f70ec3eb6d9f5fccb7ddf7383cbe9f72d481dfd73aa8e304466a6f7265ad99682ab7d21834e4aedb0fca54c27c962f2576f0dc71326432fab1b1a4b94c9f9dffd229469baac53876596e2d8967e0fca6728a1b508bfd4201a7f8d136bfda9d3041c49c00e82e5c0dfd41c8c0df8db7662a5e5b8c6db1d5d8588f52756f9ad3e72fbee231bc6f460fe6c9723c55d80ca65b1bcbc2f12d0bec525f11c5adcb6d66b4a9f615041792b442bff7db520e353afb8ba6de6affa09bca382d37fdca61221948bcd635dacd93612695553fd0deeff8a6a4e7dab22a0e53099f65efaa14135cff781b9c7facb04ce8ab6d7609aed372cf2cdeffd1e9d8575d8714b94609937155d5ad3518d62bb7af3bffd63e9aac95dea0a5337b2cbe25df0572cb1fa2c09c6e162cfd7494f7a72c3cd89bfa520a16ab47f8c5365ad91))
(pk 8 20 0xfeeb4f2b10fa1357916387278dc366f8a9fc0c0ddc2d165aedbfcc390c1c40fb4c2bc8994bdaba7bc6b1f4cafff96e026d35bf58b478f6fa7d274bfe7fe5a7d5b0cfdee0350ed9ce71a0e6978c14470b50eb7749aa6e1a7cff4a65215cb148a5fc2a2d182aaf01a85ff7f7a85fb82ffb8dea5752388ead3df6c6e1d83f19f937bef53a297b8a51b959324755e28aac63052329aebc6bb39021c7e900465c9beb3a6dc5e4b4ffebb925bbfe61cc638821093af77a6e9ba79f465a6cbee3859584ced0e1925f78cea33575fb4eb2326f96c3a8434532365dc9942168a1ce9132c7e827ff23ac94aade37f04cb4dcfdcacc051effb0e2f21656b178dd6b222d57aad7542733c84312c91795bbdca5e30b38e8cd4e97f7589d5672af50edbd91)))))
(br 174
(br 133
(pk 8 28 0x3b96ca6bab30fd373967856bb7393e533d8c615801c66e5c42cb13bfecf4dce83a06749c8e5fd756fc2a59f15bbc6a737b5d137527c395bf3c1eae4f993cf0f15c9c7faa386dc3a69be261c9489aa74895744e3a79e57cb1375bb91f93ee91a6539ca034dc9f7b3affdb83f53dcb875aa5dbb094ad53b272cc944b977f1ec06ff89d544a7a7d3b61de0f5557f72dccbdb555d168ccb44952d84a267b22484ae64d394f0fdcb92e5346bb1c71ebadf04acceb0e64bb927c766bbbbc606c67e8a6cbf51973e435794d861faedce65b7acd69a6f4a043b6be2fcf93ff412b30c88ebc46cab9b972baea1f90c4786e711b4a842c1af53585)
(br 175
(pk 9 38 0x9426e1959c9abea865d734fbd7e3801c4ebb72f594b34557debb32beea319f7c63596756ac9b893f5e3358c6e52baadd06fcb9cb99801b6ccade4e3c0747887e96dff3bbc6e76cb0d5e19d1e03ab5d708c66bb73e20426b0dc199f06fd57db819d6ad85e54e63582db983f19dbcb6c07bd0ac6b332bffe56f5b653716da833cbaad89769f75813e8d695b26bb4c019abe5d528babc75655a49edb3f4fa3229ed406af2f8cdca6b010a0accaaf0039adad5cd5556e5c6631a951c3e237b70fdcb9abc69bb9cbeaf72ad361a6c634664e7bd24b94ad2bd57a9ed74f18e6131e361d192865d22afeeb94e61251bd7e3807736f84b5e538dedbf589556e97a998664912a3956f1aeadf2bbe89594b7d908edfe27d6b5d95e1a25de30a1281b895870cfcfa325724a301abc136edf3595f73156cbd4f7625b8349c53d5cf9f4767c4ab6d8a8ed76695e10ef69461eeda796239d7f4fb662e3d6bfc39832699bc3f1ad7865c6bce55f8c38fd6ee0325e2b1ebdeb9750e8f19dcab70cbabd4b3d8365e5746f6ae9415b2ffb68650e6db64a306a6ed9118c84c12b30557b975ccdadf5c42b0fdce9b2fb0d766b01f7)
(br 182
(br 159
(pk 7 17 0x7be4bea6cf1c2712fa136482fbbf8a5fab7723b8fff6cc7f7dd70defe1bd8fbb6c06df2af5d8d3e9537ebdcab12fe58fe38e04677c4269b8ea85ec65b6f84ba148e38a96aa7b0e4dc90c052471cad32ca2b77c427d63dea98c6cfb8a243658997e1fa1f81a1fd8baeecba389ec3f19aace56e9b018291c55adf5)
(pk 9 29 0x27c67e38563b3726ee4fe4378fe8e56c72b7e5c15da63bb9f855a7fecdc6e55d6871db9cb5a838c62a9f4926fc2bb728eb29bda0eaa31b64b62ae14fb497cab2b894553d95aa16b8366e2bf433f08eeba9f3a0ecdd7c3a7f3ba19d769876ed5f964ffaa96f71ee6f8fd5eb33a37cdd549bdd3ecf9d28631876ecb4d4c72f7e53dd7c9b12b975caf2b43f4dfd443eb17639f8cbb56044da76db387e95d4c53388531ccee37f6ceff4fbae576c9f4641f89dd384f1a9b973c2557ac804c63eb5d9ed93a319c84c9bf4a19f56c5db3e71377a856eb0dddde3490087b38db2e1b32d31cdd20ff5d563df8fe8375f61b94b3f89bc9b31d29f489709d2fb6c53a57fda46faa2bbc6e7385ecbe32b7aa6e31bf9e355a24df72696341bf3abc32da36cf6a16cfd299fcb6aa37f894beaf10ed3cb470030dcd3f6dce5ce5f29b95cbaec2b32c1bb959a4b65759b9750dbabce4a6dedb18c9ff5017bb854b55b139c6f02537abdc924b1cf85))
(br 98
(pk 9 30 0xdf44b5a5f5995d1e2525c2a3b2ea7dd69a2591a24be27acdb23750e7380646d97a8dce48edf2aa4b9cab6c748eb3529c71092415076c8e518552d35392d3d9f6892e34d06ec91ffd0d6f3fd9f12449e90fd4c6f13acc970dd357c9aeb3f9d29ad92ba8773f394f925ea092fbfe1b118e92e25dbe8e6a87f28497d479652c7ac8af2b62386e73bf88d973ef53eb91a732ebf48fac69cdd63a72256a1efeb842b4b182d34aeae561c371d1c74713bd421c1c2abe3304e59cfd673d08184315469f3ed292ebb7287e65b573bd4e537ad06e64aefd399a0b237facb39cb2b365d2b663c0e7f56c0d88459f5b7cfae5348cf69395a1d837c3ac8dfca68d5164aaea4cdcb74fa94864fc8c1d8511a9a6d1e64a9494e4cf61c7e0aa181b890ed9261c1b253243b9f478288f37f7c63e96e8c55251edf0fd35e36c8757c7b2f85125f67c44b39a497df6a92d25f7)
(br 91
(pk 9 27 0xa8d6e9fcbe0315da5bcac5b65a68eb7551fd3732addeabb9b5d4deeb54a01724d9ab69c33e0152851bcb1aa03052387306e5b9cb33f87f6adebab2db6e72fa6d54d29ff70c3049ded302e713e0428ccfb96166d33ddc76aff8d49c13b0caf353acf4799f365f0ecfb786f9f2502569dd5ce013fb2d6e2bf668cb00fecfb97728cc9bb8ede937116b953633273f84e42ff8e3da64fbbf59370ecd658ee45afae724a3832d0e3270a03cfa95d6c367a849a4374239ffea3d750727f2ce472779af710abf6deca51247dc950864fede564191cf7a6f4961c67c9f12e3c3a4fef555ce6b5e7484e92120d3fa5f0d99e4d23fd352ec36318fc196d1ab2dd29f61c19255d3cdb4fa68eaee496e1b2ea38b7eb4d9b3f8a80c66de4cab4c4e7f590fd34aed906e94cb5f268963c9fc332c6f9b5e4d23f38e3aa8cac71508c6e575abd74fe5f0c813adb4c92e35e1f8e97cdafa6487647e71ce6e1dc3f65ef432495328425194f89f4ddba6fd5d4b721708fe049a06e5af96fceaa6d29d884f09c04e8aae2e110871aa57ed83aae9d1f9b4af369bd1904b974d7f1aab975bb1ff9c3abe0c8e8afd26cf8df37ee37)
(pk 8 23 0x2c5438599bf4637297c644ab9a84420b4ad528b3372c24fd6521e010cfd0ffaca1d3b7d1cc086873fa85a25f354dcb739d32cb71c774b5a1d9237815082d52a6cfa0334e9ebde96ea1050ad36e70fc05370e43c7ffbe3007e91bd4ad05531f5bc0335ea5377194f69ceb22cf49dcea6c6326ceefe4dfac89f1a399e06ebe2d346e39d286c311f3ac91e421ab2d1a48fa8c563bae73601d28423fd56ba5357f59f68474b7ae6ab0cfe6ed8ee9b74b681fb7aac0cb9edc869bf432e2ca7e9b3e857a63784333fd01829dcbf420eccc37fa74aaf1bc6f198f065f4095683d4c7da16d9f))))))
(br 102
(br 164
(pk 8 28 0x6b0bd4d754d0d7750433fd2b8927575234d74cdc7d32b37f85fbd2eafa2c1d5d5c78a29ba44305d7450b231789475750590fe80b370b5f14ee24dd75bc6f7d5d4a7317b7950ef794deb3cf1973417d57b8e1f838faf3c50c4171f3cce659bd24777d9f417f6ab71c4fca3bb7a38e925ef66f53779faac8ce5348a5f862982dec375cd74fb56ba919c8bc71caf06ec03775dd7056f93f2c905bef88343b2d950b5d9c91abd341d94c15341a463329ec94487378d150fab618bc65dd43acecb9a9af8aefa122b4b27b25278b7d945955e787e3789ac5fed0aea7710a26badd5abadf2b8941a0191f9f89c0eedfe856bcf93490fc21fd536f3e918554c5e4961fd3b1)
(pk 8 24 0x6f47ebadc94b61fa317dcaec3b5e12a1bdc5e28896f8e3890dae8ce60e7bbfae67b45e092dc29cbe40b6223bb4dc677409531bf7c236f1bc4b50d7fd0bc4b05562f9622fbd9fd76ba4af76f412573be595e7d7bb6556431392b5859863b824c3c7b7bbc33c10fcfe46f18bc1bf0e3c125b015cdf63adf2ba0cdcf63251a4aea6f535f2c771df2ccac38ce093dbd4fe820286097e9eeff1296405875f0595eae2816094275c716f478f6161faad8637dd21ae66fc5b1413f88d15051efa3adf0ef2c1ffbcd00aad07709c8960a169a466f836fb41cb2f933bfc6e8905013af34059233b7943e1c25b59ddee2f49))
(br 182
(pk 8 27 0x57d683b94e65557d62f2daede7e75aed5b9683b9dc217b9db4cb5224a0ede3a1fef69dfbc15ade92041631b15dd5ecb8f0b600c538269e2755abcf6fabd2d7396edfd6ef1bc9615cb47b87e850fd2b5ed860252ef7205b95377a9ca0b0d87eb50a9cd259712c632fb85546741d745e4a0ecc9432b955ad5cccb9665806e143d07b1a0243d7ab3b9258776330ec3f6fa1e53cc9b65f69d94ca4976b57344d784abe007fd2b87fce1569033b8e25cdcb2e745b2c60b56e19eecfa656776b4632ae59372af2f9584aa5862cba74026f348c65f6fb0c656e43447e03c663894aac92af7cb0c1abb0b5c4b7650cf54d25f18c25cb834a31b56f56b4eb72e7709962ca4496f1de0eef0a5df7)
(br 70
(pk 8 28 0x59407ab8f04ab2b7bbadf6a137ceb0c796fbd756558682dbccbdf5c554d7537b9fdca37a317957b39e5210eac5e53293795c6fb8b7d738a2adb67f6b465c5119d74d1e52e56cbac282f65e79f7d60bf4c47b255d094b8c6ff9b132cde0a826d7d539c6037b8b137e79794b7e0e0bcdfeb7dcf144a51ea509aadc86fe59bea6252d84a2dc24f11ec9536ce672e540761d4ff4cf46ab620b47d2b648f83bdcd92f0984bc7a92a7dbed78b32d01)
(br 92
(pk 6 25 0xc9b9d5e0b3a605e8d85e8f099e4b5d8fd0f25d377c8730b454e4060a0e7355e67acb0e0922efbe4c4adb3d80d8a5a13)
(br 94
(pk 8 29 0x1c87e2a46fc64d3be6c9773b2de37b83f2f1ed0d9285ee4e33d94a2ca4e6139e22a95be2f3fce30b771f4e5c28391975530dd5956a5c90066d1b9ce9b1faad96f694e6c3becd5c50474bc44b70b9c55966bcebbdca6723394b071c336cb37895cf14140ff0e891573b0deefa8c8aab0b157d6fbb9f46f65be829ce7bdc7474f24c9132942ce5f50562f1b2c824af752b2558deb204df7daf)
(pk 9 28 0x37c2fe918eabc97a540710f2d766fa99ed2e86d48a43767c1c39deaed076f865cce78e130b632f141650bd8365d8a4b8e88796508522a32960e78e139b86f8a53efb442cf1c273447ee078fdfa233c1d420b4f6161f8ab7d1b61d67edb1282481ef4d01c0794627d136bd3ded048960b54206c3f179195cde0fd4d7628b2f61bca6bb1458c7f257c99a27227299dc577cdfdb016b9c36537bbe4cf647e98f6173d5f62689a2d77a79e4519d960afac3bdc0652e1116adf43982be40652169c8ee8afaab61d1be4c361be284b7c164a19d655edbfb1bd6f7bb453b3b8360c6338aedeaf29c50cec397b7cfbdb3d8f1d646dcd0aa1b113a48abfb1bddd873d8bc4aa17d2c8103f491ec4d9df7cb719e28be0dc1cf1c8a7be6db7a78a48c3c5f183f24a28aabc6624bb8b1a3ceab19e489576e5054139b7450aaf8f68c03237d728a9ef2c1ffdabc2af3d1724064b8a2d695db6a6b23ee4fb4508fce5b47b1cd86392fb11ed484c490eacc07eb))))))))
(br 166
(br 98
(br 120
(pk 8 31 0x7d0e5368ef69a8455f7ab741fe86e270529c592de7595d679660d8235235dd70f6ef76e944717e89662372a6ff8e5ac7d53cb322b72cf9d75a2d77a9d1a2e536df3fc7239466a166bef0bfc62194dae82aa2f0b190bcaa7cab1419151765e6a8ad11f64dddb5c777db6fff5873f216e5f03ce326e549bd391519be6b78e145374fd2acbc6e72da0c225c8bdd66b0e9509e2ac89fe1e2f188b427f518e156e8620d761f6d8ae320dba542b773b7e6f9e21dd6f1a858e26385e35856f1ca36d88ab1be5f46a665dcf9ff7d6fd38d59ea7956080cdf5b33f9c4da3359df7)
(br 121
(pk 9 31 0x2cc46de0e567e89c4a2edbc0307dcfd2b8360a44121fae9763e6ea38c88ebe691f5c87ffa3ade6afb2913a3027fd0abac75bc8f392d37f8c7246199f2ce2ef4394664a3aec66cb5d13adc14bc2b872d9f6fa0a7d2f3eab8243f3ef8c547206f933e9bfc0ab278e0c1cc658735cc81d7d593eb51982b2c0b777a197196f186ef573a0cd2639136a3a2a940fdbe7d87cf06eba0f9a34a2a0d5d11c360fdbd76aab7fa5223a9829aeaad4fe1129c6ef5139fc6388b7a30d76f2f94dbeb75d4512a69cce76380cb6f541cf8fa31b84156ebb22272f3e919ad769f1bda8c9ed7db7c3f61cd44b4f95cb61ce2cdcf1865d673a9528294c1fcb0fc3fb78e9062abbf553bed6e474610ec3996b7ff1a3f574ba8e73b50c7541fff96c5e0d05129485ea70415cb3f8fe8e8ab8918e2fa5b5d9ed879add3989dd28f15d8ca853ea8a0f0fc121cc6b5b3efd95c465254fba514ee229f8cd73ecaa0f3ccfdfd113343ce17c8e9e4d2e5962a0a825e528d7ed6f95dff7d96c06e105387e87fa387e397b51ba58e41b44728c1fb511ea89d7161d14d1e70e6291cbcf6cf2b2659c8b68e2f5bb9c9983a7ef)
(br 124
(pk 8 31 0x19b537fbc06a72f25d87049c8ea08a7ef4773a7d362a44a335bfea5b75d91c3b6f4513488a3caea746c2d12273bc25ff4f919e3bc66fa9e94df648bf0e4ba793fe0d9ac33325293f2c52cb447e34f17fc2bbea135865bc55a71d0534a6cde878245445d61f86bdf0b0fd04d70fcde5743daa64148c64c98d9323e4cbc7f77b46a0d0fee5dd7eec387d3e833bcbdb629f1d50ae33eb78c57461f1d0189f3665aaa6e29eed277864d683d11a9e3cb2256345e71b672192f2ba385e5d3517f5c12091ccbef2368d36e70fce694eff3a4d60cc70c97477dc23f2620fe3473c74adf6fcf)
(br 115
(pk 8 27 0xe847cf1f8d1ef1dfa2a75cb4bb4e52466911e6ceb6f20e5d1f8e8e606c89e9a0accf6aff15509ac8cfee921063dd236d8e9af3fdc41cf2317a3611f77ca6724d4d3bb1cdbfd5d5ea53c3e0fd1c9bc18f89c5737aadd06749b853ea326e72de415757af2e162337a906fde9f0cf9b9117939dfee6d417ca656437e78feda5246db3deb1be416444fff0e403d6e6b6f1d14e462a749f3dbb6e536ba7b4b2cf6f1be3c9b911ccb4cf10ae61f151bfd11b3cd69f833e5a8593ea459e8828c6ba94859a86effa85afdf4a3bee9423f1bfdff7c9bc59468dc5)
(pk 9 35 0x165066f70bfeba916dbe512331398ec381666ec96f60e331391cb0e627ff6997a9c93753906df4a9f463dca519aee82b77ac2cd4b4f064de659efb472942befbe3dcde8c55f69f193de096e2c37dd4f859add6535b2cca7477c9c842f908b979f82d4fadda28c2c22a69908ada09788c7ffed4a165deb38d4888c72f23ab194c668264c4ff18db17ae9cef42da82dee1f4f964fea56d19ede70fd37ca8e16f0ba508ab82adc6be7b51bee267bc6970f775f68f0ac4e168d9bcd63a67b553b7fdcf778db4595f1b5bea736178a57c6ff74a3d874196e284faeae5c0ae518e54ca72f2db7d7dff509acae16fa82368bd1c2f9e4cb178c8e212cb67b69ca4aefacb7f33eec5f1786eb76f2462abb3d859adf44ef76595c16b51a8483f298a8fef)))))
(br 170
(pk 9 34 0x13dbd0cc3a3894367876cb6f052dc194f1998e68887fc5ad61d6eba98e0346be37b5a3c72235f2f05ede2bea3a05fb12aba8e8c68ab75d98e8d8713d1e2f06b7d4886df5314fb9e7f5e57fd0bf15123329993128bc6ffa04cb3f82b847129ec3be9c8aacb82f8a2cae1ef1cb298cd145eaf05fd393e3ee12abf58025355291c41ae1b118e0804863f3ac5eef01154494f2b9187e5316ca6e4abee3a83861f762332def45302692c57c2cd629c507e4a573aead5846de9bbc66b1a2df1576020a80a1b7d7c5ec30be1406f53e50d763aaa2794d6cc35747852be2c2f1f8cc530565d596e47f41dbadf59704c3f70de0a06bcaa45d10e42814117bbd9e4b743a0b6182ca7e882b2f1beea898af5391aca65731d9e15de3378c1d02c383663aabe5e7e163357fb9a2af4617d58560a0c6f3462829c896eb5595d0c778591a2bec2d5b49)
(br 178
(pk 8 21 0x106f75597f2c1a7ba5a4a57fd21bc6de8284b96530932c23f5325978f790b613f7d61be0df5f2f62ae59edef438f7ff32dee574665add05f54847b7b45f61f9495d6ef6aec59be5b0916cb28de36f241d5018a232ac53687e5f0db0786f701ef00ef44715da24aef6c56f057aaacd445e375837f741087bcfd490374929beb45e7e8f4c80c4b1290d560a5f34f5a6cb1d416b)
(br 186
(br 50
(pk 8 30 0x1cbe9bc44421ada3766d6a36ef4fb04cbb10f93c524a6357a813e2abee39162e5f4141af8eab06530ddee8c7d1ccde6d35a0a6e747b80be3807876e5757aa84aecf550fdbe6d1994df5041a9b9adff1d521adadb8584ddde68fcb798eb119aad865f2cfda12c7c19a29261c09932d94ca62bde8576164fdbd58be2ef0fca40d5b850e6cd18c95b92c52788ecb364aff3bf3d1221ebe8a10eb8a243bf68b325d107353d871bd9ef7410ef0df611ab02a9be976da2fb7d15eeb6492f)
(pk 9 28 0x425597aec4cc57583997a0932142fb7de40e65e96a0c551f726417b2adf4865fef19b5eab7292f8fad6094cbb470b20e2b585e1c978bfe29ec639839d44fbe3ba645d70bedc128117fef10e5bd1c25ddf78bba1b3150afac66ab1bfebe46f39de4f65f14f44af61811a2d62ca4728c6f347791ad1fbc6b3adbca64723249698aaac8da2bfcfa7305bd1ac58d6a6e4c5b17fae28af031ff600be843895ecc38ddde78d1cd49bdb9185883f957b0e00755c537db472a4242ec097d06ef7b0b20e29b472a45e49b1042bb15437daea220ab710facebab78c2c8caf8f2b948124a5597cbf2c679ad5f966f5bd04b6492f9d1d60947e78094625de5f26fb50119be9d796419d36976b7478cca46b96463a175fee3ddf40be5bc9d64261c09837d78ca66d06cb6b32b87e0ebe320ec41b431afbdf2de12979f62f491bdf6af5c4ae522b81c31f2de09559de063c45c30d78646573dda6df29075eb837d35eac09cb3aded47cc87e2afacbc35f586c7dfba2a4b1c0269eb16f8362f12af81252167b0266ecf1169245e4679))
(pk 9 35 0xb7cb45237b51e2d987dea88bfee29555d957d08ded86df350b2fe8ef23afa2bd231bd32ff5c43b06adc8cb8fd874ebaacfebb4368c50510d5d1e659291459564f2ad4f142dee4fa3f095482fdca620cfe47de537bb470c1bb688ce8233f86c4a831b8ecbadfeb4c0def243395c4f60dcfe4504b2b3f7dd784812fa53384b63a79a785be5bc74097d72040ff79348c66f2adb5be5e20d962be28cb7dbb6f5518c6e7d0d22dc98fef63490915de822afb6e57b2c5849060713db7a846e41f7bc652538a82c3bdc5409b7ba63d9d20c89ed5fff8ffe598715eeaf1d411786bd5f797d1dac01055d4777d04543a6f454310eccdf5737fdc018aa14105d70b1a23f2f2da48de1a8df9762c33fbdcdfb705b4f026646fff956b1128a7ffbb0de84d8bfebb7b80bd8dcf18f68333f2c633961aeb6237ffc6f0dd066dbb0244bef42b93059b2b0b7b491564336d8b2c6f498a08613f4deaf3697c4a04fbb0d6604e1c31c24daaf45012fb7d6c9269f3c9ee57550ac3f051080b0ed1218943635e5a27da16b0376b392feb)))))
(br 155
(pk 8 36 0x1f4be8a2a021f33ac59eba22f1b1a1cd0671a1ef89740999d06bad974bbce9c6eb37fe3960fc53ac63392faefd99edfb89f5bd38d06df779442ee5bbf5d14e318ce5fd0c10f5f2d6e1465a1ad9f63c5f46068fd410177a1be3ae83634e3397b45478296eac4f0ec21db8fc3f9af3c5bc83f6be893c7e3aebc6f687bec1f9451e1da0a24c753c5f1d6f4a7a3d745141f716c2b3d828094f13c0b06920eebc68fd16778a89d1a68613d255e221619c951e2a1d48ce389e7bc4e41a3a1f0e897e487e79624e1d159bf1ef622ebad87624bbfcfc2f65cabc6f92519d74bbde06a49cbcfcb68f578776e0ec509858fc3275cee9d874737d89ef1a18b1d7df4796c510fc3b4485fd6f15ede5f411dc3)
(br 160
(pk 8 25 0x95144b18c3f11522f13c17c5332d94f4ec861866758c52c6ea719494f0ec3f6f14abdcaac0ffee09fce12575dd1c4a7305a0a57b972b0e9bdaad767ba9e5b2be087e339050cdf22890345d21ba75f95c2fb2cbaea721d87edff455fd37ab821916f454ddf68f2d95c3f61aeabb057ec17aae6253a226295c8ab6f3f13bd4e556830b5cd546682a105490a9370eb053b349aca55627bc686c30fcab3e9bc861f27e9bdd572c43e318bcdf53f5a23dac875eb9906ea219f1ceaf9375d444c98a95e75ad0fe24ba95dfc695d5568a2a7ff553)
(br 165
(pk 9 28 0x529ee104506debef3caa834308a9e638cfeb5c92c3578f1a1af84c39fa19644412af61cc713cee7b29b5c4eaafa2eabe6f225588bc74b172faf6a8aeca643fb448ffeaa4b744aea697a9ec66f7618faeea63c11cf5c486ae77826d7634a47de12a9d92b7a7f31d06295b1ee3c2f17fbd74f658a2495ae5fe1cd06f19deac63494cca64914cc757cb027eeb88731d12b5ca48639fa3f0e153962521c5114bfcf625b11d4b46732e7706cb5d965cf62774e6339edde98fde2d93b1d43113d27507f95fb31c732e916bc257b09b24c79e221a0cb79e7dac9ca8a639ec135259f19372caeaa6709930f27975de7b57964efe9c380deea95c4c74489fad8fb535e4ee0c264cbdbb8be3db658d74a24a55497dc1ecef08cad5ef8ea7889134c8877581e27912a794dee43ebdae5b65fd224b2f77a94f09a482624bdc757d56374a673d5ce5450949e0fe1ca671d765b688abe95dde594c94f41c79de5931da2b16f4a4b6d72bbddf47e67907252f6f)
(br 161
(pk 8 31 0xdf41b794f696bb7c5ff06775d1ee2576563b88749ef19c21a44a9e65db9aeef5d5e35f2efd50c689d6bc10ec833337d4c1382b34b7a0aaa0f326baf5495716d070c27aad59dee17f2acdf1e1bd86aeb98eb8449433e6dc667f326f5558fcba94f19ae65b748b33cde9d96cee7f29b7cc3e92f978fb772d97c9befbd55682b9d781cebc895f5d89e78d4dbeb120858a6335c5516f99357fda3c8fbb23f0c164f7732cdeae3b90c34ebfa458d7e1cfe2f0fd481599313d76aa837a85e2d568795cbe4357cdca433c10cfc67f25)
(pk 8 32 0x9bb7bddcadf24ac4be16051590dcaba5fe5b79f97dbc45076b573163f42683252482eacd21f75c944493eef50d18ce45086dd893712e2ae2afd1d96e3f15f0c3b806df430adbcd2fb41c7dfdba96c3f13a6e577aa0d733a08dd9984afb249bc635db0ce4bc9b86bfd9284d7de7e772496e589ec56df55097bd430a97143572e9ae87f45b3ea19d16c87562ecdc765517c94cf2c3a40fe94f5c57558858343b19994432798e19a497c5ec320efa4a5df709e3f0ad7c1162060a81c17a8f64b4dce45bfd7aa6e56b79730a0ea1af99e35d0d96f6ba49ab04c7e5d411df7d6c1fbe97b0c6b29ef5af53))))))))))))),
(br 134
(br 153
(br 121
(pk 9 29 0xbee3326df0dcf66b0e6eff349da82e561115832b824b87344872bedb0223ab00f0d08d7dad0acd2df0e6e541aa1935f72aff3943de2d96b5f2c96da254ebe8d4a15b5c399a548ee4cad998ff7e0ac15813188c0304e9d623822347266aedc46471d0155069ca27e8fe233adb449a5cbea11fd47b7582953e3371dbdfee5606e747bbf0158a965b39db0672ba21528837158cac2276828e9caf4d7ccfd9cc5feb88bbc65615d12ff12e2b00944bf77ac54b238dc67395f02ae694323b98ecf6c910552dd60c03f783eed463635280f0e64bac5375d77fabc44656a73287cbbd6879d7f1d4b3adc8e4ce05db2fc3efb6cbbc71faa1e8cab5aa41cc1cc8ca92e76b6edc1574df88ffeb108f58457a5feb41429236e235f17a697a897bf7d8ce5964b65da758c84645ae370a48d2816964708810da7b5d2a0ac923a9405c90cd35cd67b395d55088108aaa6e4741fa35be9ca5cbd08cd1afe4001d04bd7632b1f799965c75688a8569a0aabdfe0299f99867deec6f94cb8cac1536dc9ad225f95b5)
(br 116
(br 133
(pk 7 28 0x13b0b0422383d3f207995739da8767343c1a638ee3b82165395551ac282dfeddea1531b5db6e510f10b5af99a337241358cf46b6eb0b9fdbebe19f6e54d2f92f555d66b6bb6cfeb397d76368bbf2dc2d7375ba5076cbd4bb0d27eac61db5db6e525c667f89)
(pk 9 34 0xa2fae9a77ce30e3f7f8aacd57331ce429bfd6b7410175e56c5f83c5f778a7636c585e80baccf16b7aeab4139879efcac0b056dd1675bd0e8dd620b2283aec67394163bb6aab395b37fac83fca9504b381ccfc0273f7ccfc04ed53ec59fefcde34498e9d8a205e566fdf9931e3be7300a5d9e661dc3af885c2a76fb166b4175afcd2aada029be2d5672b7f8953ccf73ccccd4bb0877a809ec063cc0c1d70d3aa19b97cef805de2718b70f0baacda1a2ff5c567a804bd43c2b5b470e97c6562a71d4b1080bac2b6e72aa0d23a30ecd014968dcbf9a82c0f59c0cefb64128dbda3a6f689150bf98ec465d6f8b625cb77421358259e2ef8ed946df63fb7fecbbb82f81e7dac816ac46675dafc54588fac047267bec5afce32cd9c46bb4705b49cadf41c6734ae6aa0df54d0ee9c35bbfec474fe35c6bcb2d0ec3746d66091ae3d4e9a4b9e3acf74b3ef4de8f3b3817b1efae74cb3ac86b0cade49ee6b1d35338fe0a7271a0acc543b5538e83d6eb39ed4f9e1ac14cc7458dbd23536ceaa86ea5be5342bff9185425ddde69ba9eebadbd0edd2f92c8bfd))
(br 123
(pk 8 30 0x266ec6b0dc67328c576727f78cb2fb47ac575deb3876dbb3cc9ae623aface319972cda24aaef2a798105c8e8c5fe18a33d808e639456b59fd90e0077c747bb581e72d59ccbb6e83c76a31fc08f35f2af18b71208f4df8ee2f367989b728c04fea50038c66ae56116d0b18e429dd86e31acee31e3576829d8b031afae7e60beeec5ad49b02bf162f9560782d192e0dd739478efe31b5ad755068d3eeccc5b17c099e8c6bb733c40f5b331ddde0200774b9592b3db45735d9fc115bbf0cd6ebf77f8506f4a1cb8ca8562c0a0c5c6d706a317a7)
(br 114
(pk 9 28 0x7d4d9ee9b759ec04d4661da09c9127698dfb77df0bee432f75d1cc17d8de5dfe90d75f5bb5410ed545fee4a9757e12d6407348c9b08bbc05649b722b4ea764ec366fec9ae327c5dc3bf601dd82aed2315a093b6b9da6626c777c32fb5bcd2dc06b99a4d5f172aed34f6338ea0aefd16154d8ed46258e90ff71ea07343343c748c59361db9025be46728ebd1dcf3232adfacc12ba6c63381bbe115d7cf29f604062f40400ee427ee1511eb8b35df5ee665d977ea38167f773a0ebe91c1579367b39badcace77c8d735bcd0ee9c3e3fd1b876724d2897a15b95ea5f412cdf444c9be4e467410ac59b68e3267727e3aeb7498e7687c42db52afcfe71a366fe34cc095991e9c0dd937791d4e969aefa1dbbc36bfba77fd8bdf7c70faa2b31d5ea1deb9aefec873bc4bfd042b37ddafa6bf5add4e71b959c952ceab682cebfa33326aaef689d639b5c15b6bf06bd46311bd406ef26e2d74ee0b35ca7a8f5bfb37ca95dee519c4819ff58cdc976320b5f3fa9)
(br 102
(pk 8 31 0xed5f17a17f60918a78843aef5c5f1155463b4ea76b67b015f671afb6566095d8e88e6bad9f66a9daf964bfcf6d91576955a4045f890732ccd0aa261e44fbf98fbef3efadeed15d9fc05345507b39a763acc84c5b1da5d354df31afc91d92897580eb97fb95aab3987c033b00fbef99246ff92b50a646bfb5886e15be5f1c3e89115279c79e615925fe71acfd5474ed234c8abdff6a15f08d7c561f758be8e691de2e68f313c85235b7d9ed7cd21f30d1d3687049de26bb0bad6e54d019aad91fbaccbd47e7876337d)
(br 156
(pk 7 20 0x1ee55461f7c8773a7798adc67618b466b9186876a82db466be3b6ec5df98111a39f13d828088b9591ced1d1442abd9a234cb7d0f64a24df9684d34d95e8f36faf859519876e482121da8def663ba096e14fea4f78f)
(br 111
(br 95
(pk 7 22 0x111934fae3ed6e6cbfc3e33a7629d0f466b114ec631675b8c467d82cd836fc3ac369fd44d856d2fc09ae6b858267bcd7e9dd526e2434db271afc3bd934c857233a367f7a85d4e31bad48289ee9ca716d900fd97b340d0461f369961aab51de073537f15e4c9bd66a5fe5d2681a6c34eb3381a6a174deff539aecfc926c0a098d7275f2b6c9df54779929df)
(pk 9 28 0x1a87fb8151b943f8d19ced44875c6b71d2f43b754b46ef02b58ce63608b14feeaf23cdef750f4ec670b9fe0b022422d1b19d4b466b969ff2f40bdff60b7fc5b821587cc77f1dc637a8ccc772835b435ada9fac0ad447547786bac1d4586e758663b9417361f673df119956e33b7c754ec5b0b82f505b505856d605637dc0c5b1ddac656318ff759956e8e0216c4c21f367b4668b677809af2bac1a0a838e8cf35758eac445b6d687e6c2d5405ac72c3d185b16e302998140d466ba708ae8736fec82c663af64d98d87b7cdf5fe05163d137cc71987cdf593ba64daa7130cd4e71a5a6384cd5be8961a6af5c8c98c9f7a9c6650fae2db59fc2eeb417a80c1a31afd482636d188cea5a474d31a7f7225e9c720477a3bf08effe38038d6a6b97a06b668ef816b6a53bf9))
(pk 7 23 0x25cd75bdf4d876aa02f938c8cbd0168dda9b896f9353950c6c7695770ac7bc66d60781daf71a7991d81e2a6b1226db6646ba25f82b03de331dd68906a091c2b0ed54e325c16548f3cf3f7))))))))
(br 159
(br 165
(br 121
(pk 8 30 0xc464ed67a76f52fa95b6b2992da957eba0aaafb13b65f17a95e4510b30f7c669a24f0a3b6155576884e55b818c98eeedbb21f127d33130104fac4ccd52b6c125b3baeb944afadf5560c02bf61f8b497264cd5e5293f94c9aec2ae341adc2b55c826f32d97fb644b7d9f7decf7588ed3d32278ada76323ee24e35525dcb084ac9c32b73b9b6bb22bf778098b5c8051c3b6ece5eb54bf4180aabbe1e145b62ff284d54c21132ac9df4a21013927e62bd)
(pk 9 30 0x6db08ed13cbd6135dda275f3e83721c69f636cb4581e2ab67df8e3bc9f6eb3aad863b66c12e2c39b16bb733f2dfac4dbad06b6c3aa3b6fc0c79584b7af7209fb0bad54fb6e55729bb03d6e65c55af6b83536333080c261755dd87225cef5e93d3b6badd32fa7680adacec30dc2e8e57b1b3417a165fe837b5ff0b89d7ebe05ba77b94ddf56c5ff8ec5a05b7758b7556658d591d6787a9406454c445ea77037e3af8cd5ede8e2275fb856e3649e7680b44d27743feae97a61d530c16ec72a1e2ad161aa98fb90f75898bee45eb1a897da944bbba65d3b3b5aebf43c13fa1bb0d1c0aaf7aaab0d6e5e91d0f26efd745c87cdf32ce46c21f344c4e4b9c93cc43b8eee42e4f029ce48356e64c3c1cf0c110a2e7e3a5d7a3911057a80b0c5ee07bff5e0f51bb641a27315d85c4ce62418eb6d913bdddea52796eb2f362d324b3b8c265b895996e319db084e68d2cc94b06391669e7))
(br 125
(pk 9 27 0x7db3c44c202dddb40dcf13ddebf7b9cebd15ccf09c3143af703c5b857d35d85de06af581fe77416e93d84cc28344a657ec5a8d8af9f7616d1381e73c3c5feed321ef2616fa5415189db75066d2cb2441e1a64dac92ff9b8ae3b2ea3bed5016e8ab03c453218bba6f8d325661da25e6660456c8eaaebc6a2532132cb3d86b9a1efb5f0ed0edae17e661885346209389b18965f39ee6278cc2782dfee8158e83b389ebd5d6798eef5f9ad32c0f0681b6e798ecfbc32eb3e1e31ea9e63102738ef557687a39ce77fd25d861dbcccf879ac5e81220352e6673be38b0ccbdc69ce54fae72388ebd09a64c7546ce830b631f1a8ebee45b5d059ff0b5cc79b5af855bbacaa8e8d9c8c5dc59878efa219a1f922dae8cedb2eefd86b105976ed74b590f59189deda72552721fd630b5d1f3c0a0dc2b77c18592e41b69e7ae61016891c88878bb38442eb12e851dbde16d7278f6ccbec2e1ac1a2eee43d557f9ed96ba477309157ab)
(br 181
(br 145
(pk 7 25 0xf95db6da28daeabc1201ef31dc32ef58a0cec2d8e6ed1de86833272359bfc616d13bf3b381c5dd0da2725b3089974431959cf8ace4f43da261df13f5d984b3b3be5a27f395fe1ec9bb5fc581e87bdce427359ca86ff398316dde332ca0b44eec7167df4184c76309fd32831e5d17)
(pk 9 30 0x17a71989ec6767334f34834be6fc147aac3baf70c6601e61156273feee1709ec4264dd7a3bfcb45de46ca8edc35bbb0ef5eb45675997cda133d876824b264fbcf6eb4319b8c8e6131d0f6f8c876bbb7deabf47b0d5e0a2d90d1e7699bacd255e898f0619ab1864ed7798e878992a6217348ac2ffeff31858d38dc9063acee72c3418ee1775b3dda132be36b646d5c5bef68dd832da115f2ff59d564f20c762f532df4195666629db79138ce18fbc451b6f97a3375862e47715ce620c9cd77611ddd6299db4317bf61996557e64197aa5779ac9e16dca0cd6be36d6c625fe721a2f506a58f1c60cbac12bd7da36f313c66ae1da5b71aac1cca84f832cbcf0c0a8df7de989d561957a36159c633759e6bd41d9c0918a36de5e6e96f97f8bd992f965b6a559d8437d5eceaf0ac7f984b23b02ba2bc32eb46d8b4f78a6eba31834c9ef8cd1e5b15fbe14e339154181b0e6c2265ebc1a0ac95d10b6da22a5fe99391d82f5c6cf57c3f7))
(br 101
(pk 9 30 0xbd1439fdae723189f56ba030c8df5dbec1a64d1b6518c97af02b08b17aed238ee86de9625ed081b2ef2443cf059e6b309efaac865a6fe0b69e59d0bb9e6ed23912ed622b8696262ba1962d59c8e2b034fb5b2af5d7676867bc3db6cd6a516a15d1caac2b5d97a38864c3de275f91cba86769678dfc8763bb052b4c69c46b4700c562db08a8d7956b6864c97712161db90c2ae6cbb4345b0b52a84aed9779653244d9cc3be6fa94d6614cd98d7af1902138d74310f7ddc3bf4f79dfe2cbb158ee1ab3a3ced8304faf18da1e2ac6c870b2f469aa21717ab68f2bd965e818b6c2159cfb956b3b7d8e0369bae9dc6e3bdda643c859fd04cadb2f90179d9bfeef185760b1869da3201fc46b1b66b2b489c5f10b7c844eefe3b88f58fe2b185941a5d970450dd20d1cc9f80859c6fb3b49741317630c366f38d8cf6d7989cc3883439856470edc83996d0ed731a32fb27f671bdef8f2ceef1846504b6770a6382b7c5f2c91c442470c828eed60ced6625886e4e13bac080367db3affe7faffa27e769573c4035e9de8e99395f)
(br 103
(pk 5 24 0x28379df14b5de090172ae672194c9cec215ab0ace70bb69ef9e13077be5eb0c865b0b)
(br 77
(br 197
(pk 9 37 0x121dd61e562c93b1be40d32eefdf12d74b671aa25403c62b98ef010a853dacfd514edf61f7cac456dbe64dda01acbdabe3279ae7760900c323131eccb117d045aecfe2d850ad2be2f68732caeace11589f2b6badb5e2f9deb3aecba44177c2f346ff987b426695d23e66fada79544bfce35f2eebd7a0b7342d045bef31c3b2cefb0962772f5745bef8f1b55e2b088aace044aaff9ae60916de6c22dd9861dfba2cc7c3cf34b85d5f5b83394dfc0ff70ee839dabb2ce1421f7c16e5c0f0895578ee2e0211eb2ee2d099ecbaef7ffa0b0ef5fbe61e2060c80d00e5fe3b5e61237cb7f65da48db8c67adf492e0b87aea0def864edd68312db65b053585c6fd0df8ee6b18964038db03c8a3c1b9debc053abe86b770e6fb74970acbb044b7f2ce4b898eedf59f247a8f60644ce153598e8357a2592a8912af5b1fe1d63c8d899c2af00f7c4ad0b896c0f4bbdabd17a17799b5121dacc262ac0f46c6db3b7da2fa5e48d80e64771ad86bf4d0277ee81222b299efe721e0bbba65d81e4bae683ab)
(br 213
(pk 8 28 0x2851b0cdd9bf7e5ffa9cba23bb58c5626f96c6f769b9dcbf0b5ca6b3d8b69a6983276315589dc168e9e4acd67b6914e6510a2313db9400ed3d2c6e116db50f239100cf6838e988e7fa1588121b4d7292b3589d7e6118b0fbc5fcd5f1d66b256b1032d8b1ff29459ec16b646efc23d6c5b766b3f86503a137f44539cb1801cd1474d43c75cd4372bd4625ff8e0ed758597ebcd386e13692e28a1e472197735eb730363100dec03c513585c036161b94b61530b9d930ef762885cfe0bac9ced6f31dc9e01ee54792e5b130790799b663b9aebc01a196da4259df358d6d9a5ea6b5f26dcce55cc58504cafe713bac551bf726b2c560bab)
(pk 8 26 0x1958baff5ef51f577ce45dfe0e2637a9fd0767033bf3431c3c7d35bdd766372b823df7fac25b767131bdfe87851cfe61736beda2135d1882f35929941b3dde197be2d3cd67cb0dbcef75795f1ec22bd75512ca679f0d56ab01886ef95984972ee0cbe1b48f5bd4d2ba863b40f1310877773059eb7e23345df797cee768c42e5ee34e98f1733697f342c2732b40cffce1357c432ae70331dea545a4fe21e25dae7f1c77afe67e62dbc98bbac704827f3bcffce8e0c3debafe0649e31979343222cbbd37471f1c9f6700cc767c18c6a1f28fef95d98e030878c1186bc822eccffe887876c217ee2b)))
(pk 8 30 0x324f73afe9fc46bda3be2a4b967833cc5cdf59c08c725fbc36eff481b8659e640dc3c26110aaf087df393c741bfe6d7caa2ef0b3a5df7d7fdb278e8336aa32d1afa575927b324b2ee04d9c74caf63a361891bc92eece72ef0a8d22a9f92eee39638982ada3defcc95e324277d06138f01a3164ba58d4d152ca85f113df4ca6b7717e702609ef93f62d036f1d1e2785db2afe718f06fb67865843ba363fcc2eb1343d92831b5e72d5fa6461b368806bcaf172be3c32fb67b1a2b18f563b)))))))
(br 165
(br 133
(br 155
(pk 8 23 0x739eaf8ebf0c6ce4f3cd948d950ca9cd22e9d462bb5f996bc5da9716f2e18cdc9da9c5e4c721fa21893c75b71ea7ac1e19310c636262caecb718a1e63a65ae9e312d13da54d25bf2e15c5a0f89b398673cd113cb3b2eb4312ca95de6f7e3b08e92de8aecc99a34e4b9a4212953b9695a71ee4cc45e41977a96a54ac71efd9e67c6dd65c9dd3d40cbf832a4ecd1a7d68976db5a0db0862e14cb6c71879a2c704e427287864ea3cc732fcbcb5b6e1932a6931dea268633df110a1abd58d062798e31c4c27dd8ea3bebb247aa1b4887ad2decebd)
(br 119
(pk 7 18 0x1672f98b3d0482757e6bd2a9d544fcc7b717cdbcf27fbdce4ba9716845afd65a6e73a8454acfbb3244ba87cf59d76e973a65c8429967aec5bef3a4ea59528426286117d6bafd3b7da3de6ef412f9045b72bbcf0e2b2a559d9309fbec5f3ab677b93c69da0aacf9e311bb19)
(br 185
(pk 2 1 0xabbc1)
(br 183
(pk 4 7 0x19463ce738b0fa7c32757c866955)
(br 121
(pk 6 23 0x2741a1eeb5f8ce7bc4cf4b9cbb8cca1c7c62788b9087b95fcb4ad1cdd38d9e4cc1b2401c879c9d1061f6ebe0755e84d6ecf0e372ee39878fb77c6bad7d8e6369cd19d9a512e7)
(pk 9 25 0x415fe88770df602b38b84e8d15298afc2f6e9f03f6fce83e5616fcad75bdc3eb3cc37885ad907c386e744a5c165b3a38afa942eeb2f57eb3b9c3e32b17ede6e1f6ddc216bf1398835b05cf8662f8a25b2ff97ab6d741baf790e562edcb62fdd75b5d7e27211aebf4e2fa3630d7eeafc425eabd6773a24ea2f83e1673f097c639d473c1ff6ddae10a0fd670b6353a243134ce1832213aff6c2e88be262fa078db953e3b0c1d5b2429706c32d11d61937cf5b2e9563463c3c5ecc8efcf6d8eb24bd4fb0fed7c271c5f65d0746cc741be3b454b75b0c459441d7444aacc698e37e2fd9cbf0be71dede2af1c6557e5eb3c17e62f1a59f152cc316ca43feacf6e1d1c4515face1ef15f59cc5a34ee407c2f5d3b448d353b6cebe884558b5cec0f6906f5cdd0876baf99512b7528cf651d39578895e46741c733729cc71709b3125db717ecef8e62fa29d7a638aa950f44acd1f0618cf913cfca01feb1131c718c722135b09d62b71e5f259ea243e0c419d5633ebf1c74ee57d3b18d5))))))
(br 135
(pk 9 34 0x2d839eb8e3312c8b2f4ca0233843aaacd4a2cc58cae88c3cfb64a65c04b20359b3caa7dea2db0fc60871f1f371ceceed16c85b61b94be2d56bc0c5d30f176705baf6c97a9b3bb45ea2d675daa85c9e2fb08ccb39361c75dcb92f9e30d560797a7717a8dcc91e38b4d73320fa520f4ec398b62c5b77006f8aa885c6388b93b5eb957c71acd67fb0bd10e1719d554b760bd995543ece5ddf8c53ea546ca8be04af42e879672a4f999f74a16153101d9071e78b8ce4eece3a87313bcf6121e2c662f4c337e6d1a72642bf6044b39254f1c129b01bce9d75b2193bab199319accc9611319e5eab18e8cd84c9867aee5778a8642ca79dbec269918d0ab67725c0b5baf8f30cb6d772f12224cc4fe0f3bb03c83f5cd7a73259e30d9df1c3277539775c9ee5cf89c4388b844ea0259d1b991e361aa2a30a9c4da283f43b93d5e04fba64cee0f5daf4aff88bd968efe641f67236264ed330f2ec2fb229cc2e138914e7a20b0ba762c8bcc7b0d0f1fe46e656664ad887aef25f1e0881fb2364c744d713eff1e7125b2f43ba94c6e871bb8b8bd8f2244c17a24481237338b48d97a09688bdb38062699a7e7)
(br 145
(pk 7 23 0x19e0d7785fcd751e2739538e96fd672ed22caf830998e0a8df9c7219b28e2f8eeb6f4c74180f29679920a1a7c5ba1a38e41cee823b68632b1c21af0c842d2748123c4fd74cb9e2c910e331c8ed838a7f670c80989bd19d74b2ef192b5b93f32a2447bc3101af8eaf016d92b3285f291dd63a6669d76139532e3898d72108dc2e30d7875639f1b73cf6d6743c6ff688ad5)
(br 175
(pk 0 0 0x0)
(br 163
(pk 8 26 0x1b6ed738e6e88826958e66ce7b3abc2357941683e371cdf9767ca5689dd4b59dded9256bb35041fbb04d4e3ed347d7f5ca710d1227ad33c44843447c429a269fb77a8e56e64dd7d87dae06efd7607d7e1bef556cf3b19935d04d294b5d5fbed9e4277d5348715dc12fdcf6729409de2fb99b088854b1987d1eef36c756cb5d779e1308befccaab202a5f1b08b7862ea870eb6e4fd54bb869b9dcd221415d9e6056d35671984c6463ace5798f74de869b91159c3b7421efc5f76895850ea4338e19ef056235586309a6ed043bdc8eafa0bb8d9433b57e8f77bce945fb0a656734a6e76a0f38426f4bc5c95a6572aedde3b70c638cdb895b6d74d26da1fa8469659c440af47c9c76d9d32b0de63317ab21dbb6c97484bb4b296083f55ea9f17)
(pk 8 24 0x7d85c7ff3c1701b97ba31c8862af4ed869ce5dd2c2d71c7e6968884d06bebb1517d78bb400701db8be830e2b6bb5d5bf78b6321869c7dd389d2832f32bcc4e439af5a21da3b4bd5b70857c768add67367aa6e29f5c2619688972abeb7598ff7db84bdb3875195863c830c56f1a43d926387317aee894ed4a4ecefbf3117a5431af5da0cbf2fedd9413d116eb3af4629d8a261227a85cc2d10dd79339090ef634dcef385153a94a57788a76d91c5cb82672959d27579af877848358873f509c841f7720c641910dd044abecc483769de31b70e9bf2ff50e2f1b1cf0ffa5778657419a8b08061f3bfcbb031a2d5e4cc5a4ff892d6d92f43aeb243b47f3ce442d69de276daeb3dc2727516e0cd932a658ebd43))))))
(br 145
(br 154
(pk 5 26 0x2bebce84d1b0ec126faff798cd62035db3c5556096281e25994c2992ad39642df29a9b)
(br 192
(pk 6 27 0x19623ae0b477af14945cee3adc1590995545609c9e73471fdc22f3a74d85d192263829655e9959c191f612c4eeb74104acf7611161de5eb0f21bbe44eef)
(br 174
(pk 9 31 0x2930ae9788a231864777bd77c5c700edd761d309d43b425d6b2dc2b2120aed52ed661f3bc49673616dfc7f7759c61bb4fb935c977c7679df12b74dc676f5b2864dc36825e23fbb18cdf1c5b6d1acea2f171d1b53b44e9122730b30c9d6bf8886e43a2b1de6cf3368cc3273670b232ba1cc3eb98feb999b7cb9973f8e8607e36210ca9fe21c4c983d1b5387cdfe2e73ee46fb673ced5bb25878acf3636fc6d234a6ce7bd847767824771941e59cc76d3b4f8b09769cb3f381336f68e4dc06584cdc874c437f393a1d907b2a7083d94ed1b53ac586a9af73050e28dc108e32617b10f44d15d9cb5cdfe744b6ece4de6c08f3aadf5d8321406b7415d27c32b399fb81dc16b94809670a542562a19b3885f172e130696c836ea7085c8b0622895a895ce7c2cc23398e8da9c4f0adce1666ea4d71dc29ae546233dd14db96716ff9ff319cc76c965063b3ccb161b32ecd81a5fe158110cd69888576b7721b2f679d087ee99495b442b62d05ab98853628add1cba59d43ae2a9bf5cd)
(pk 8 32 0x5d358d133aecca8d8c5ee74feb74dc76bc5405a2b75d84c3b7c9d6062b3af9e0943ca0a0edd38be20d28548324e0db74041562f98354b70c7767c33ac46e678b393080a66fafd6ba61baeadc52425dd50f6bae384c373a011927fe49f589d4bb59ae8ea28adc65615a38a429ce54022a0ab14184d74e279e89963a4f04e54f671cebb3ff5b95b658aecf967651516eab454e272ceb13c746c09742858c4e4c3329a32e3cc67c0672b7526913ccaf89dc8f35766389c864fda2e53f9675b995767f30a9ccc23aec14cd674d022d808ac6d5b8647630fb82b823e33e4ac4e7b5b91de63135b95a2027f41e71481af7d72a688b20eaf793e35e6dd395c89c23dd0a332ebf975dd12164c8115559b))))
(br 143
(br 156
(pk 8 25 0xb30657fecce9df7e6c914fcd268eccf8233559a52b33595d546701209147967f3539fd121d951dc55662c2ab4d7eef3d8849a861f5cd628f06acee80d9a13036089f9aa42a2c3b0776e334b84f3ba7604ecd0c9700f3c0fcd5fdd0ec66168f830566876333b4975ccd67f0260874591cae15f347aaaf42919be26b12d7573b3008b1bf6675de9f23aab09f2bbee20b28087d6e14ddace2df105df906864199ae8ca4dc88cebaf88c56ee394e025ea3df6312934ed906717282c04a83a10dd9105819a01678599e75f15d7f1be743bf700d526a3d78aa54064ba0df1199ee02742b34a57c820b9f01ab)
(br 135
(pk 7 29 0xb6097da65069ad13a33bfeeb0ebae0ac5732bde61a4df88190283543b0eb3ebbdf00f7904a8f5b397ab98a835ae82ffbbd9e1d837c5d61d852cc5cd20bdd00b7463f8976abe467113497f856ef5d81b34091d80c674e00b0a7c2eb3157982f74d31e09904e8cd32ef57)
(br 174
(pk 8 28 0x3e25b03161f068843b3fe75b6d11c415543aceeb9adca55d5198765216db6892f3ebb05feb64197c730b19538cc86ab2093c1bdf87655abd2ee909e3a97c32ab46c2c673cdb3bd772bd663fbba0aa866ce218eeb7de6fbcd646f8cab810ea1d9a43eef53bda4367a6e9da7caef894869d52a0d68e0a7b3092e52163b3e0fc1dd1dc7713430cfc043edf799ae97036b60d6cb4475607a77665e973219dc64cf0c464baee25d7ac0f19584adc9ba9ccfdf5b866ce2196d7c4b97c2ca4750f97a65758c69d96c67012a59ceffbf01068ceb7bb025ea4f3857e7b67bdaef43cbd2c864761bf7ea125d0f2eab5c25b527b0b3b54e5f9d17a370f973431dc4f02eb23d7cd)
(pk 8 35 0x1655758cb3c59fac0c8f3e339e5b30a0f0492e25e0c1b31d1e15a70c5dd12055f5b8bf5367394d64acf64bafd1c2b0b41550a95464088e4f0ec67de3bccd76eb132eeb3481aa1b856f882c36ac470b5541d9832163a89cfeb75d9ad7e47af1d62ed86a8ccf613358bb5b47824127b3c5b16f8876529a672ce16c6409d087de3110addcadb7caed4e57139fc3e335526a90c458effc5d8597f3c5c0699576db52cd62719cfe159a4f8a3a3d4fae2efbd48cc3b066a9dff232aed4e3110b956edb138ce3352cfeabff26d9cef1f0b1d7a8b6175e0beb5e82970b644f2b48e87a19da158764db38cc62b73fa09adcbde4b95de61f27ea9d6751e4d6159abd5616f50bdd))))
(br 155
(br 156
(pk 9 23 0x17e615b97479bd8ec16850764f0e4b7a74dc76d71ff5b8efe6ec0a065fb69ae4dc2a9df272af01165f00d0bae9ba180d7b2f105a8f53bdd6e28812c201af473763902e70b112ff780bd735f9c51c6a856eb99ae125f57cf9668e10f3d3b1d5d22782ddf76abce1831b7e39ff6fb086dacbe2ba0dbc6d932be585c9b6bd1dfe8e2cc9efb57efb5cd3120eac2e70dcd2ba769c757e73284e1d72b4c49bae80c756cbecbd57bc672338b059ce19d0ecf4461f70eaaf0b3b54e569c768af9d1061da1e59478b3ce1437e7c650a16341a242d6ff17b9c81a9c708502d01e3dcfbe3adc7631622f73919d1e1a0ed7f9f1c0abca97e309d58ae6b7b768afdf1c3731d4e315cde318c670ebc3746fd98a2568a910f97506d6836b3b84a2d0abb87cc75b8c57311ef0a9df7475e3163ec9704adcb254c33e21bbd7a0eb3e0abb852ece8594e61b9847398447c4b9893ec7af20f10d92b341ace0d5d0a9f6b483ebc2de35cc511d0309e59c3b5fbe163887df1308aadc9bdcc9bb1dde1c4af2ad16dcfc4a9)
(br 174
(pk 9 24 0xd759833be34f5dbda195edb3032d3c2add736732b66e8679be25275061523b3723adc560ce88ef0b5cd07aebe16c280a76a72f9517c5f0a2d815b97f868a432b74ec4f4197a5f8a89e832f41a9defd9c1895b371d8c3360af582619611da619f6c973b707c6e1d9b09cc5f8fb3cbd79d9cde8bcbfe3397bc23dab46fbd9856e9b0a1b6c2433ade5d64ac42b75cc431ba39d61bafc8e0a6395a9b5f1845dd07537bc2d16c95a47050eada7d3b2cc86ef74df591af372a5983f74c4bfefe717a28a242f44e6f88bd3a1d9bf385861bf522f51cf344e079ce538b53e59d4e30a90bba6497a6df3bd81abfb7167e7a20ca6c43e5be6be290c988c25e94a199e21df96dff6c864625e85bbfc7559cbe0255c8c21525d1b41a9c14c7649670e766770ca93b4bfe7034bf52a73a9e6a717aa46e3aca829da615cd0f431dcbd5b284ea5b7a7ad30f95a5f1792cbd318c2b389947b9db64c24bcf94e5e83bb9812fc5e812faeae98c4e19f2187cca745fa90bcdd97af1b5a5f6f8b258cbd47af)
(pk 9 33 0xba7798a6e17065edcef8e21afac4a14d81a865f2e8de5dc6537d77b85ce20241aa170a6d741cd4816f39c36726d788bdf72f8be87b3dee8f1bc86ad8cad7663ace0e6a4da1d8c9765f1c4a3de38e2eb70a0680c586ba1b7debdee75b84d1277af948587c0537a2064e2d17b8ce5ebfe72bb270e6e936a706f4243013dcfb50bdc275c3484fcbfe39bb2ff7b46fc5fdd211c82ebb1397c05876c6c807a2bf02988dfe06965a54e2702aee6ea4bc49f2897ef602bb92b0f89d7e87a9e0cbfb7433e3672eccabd2263fbce71d9be2c67831818a25b0fb84cb7e7b257de190b7c75d2f51fea3388601fa811f1296d92b607add7e1463ff46c10fd8cbd144ca2cb3df70f10b6c2c7f10e6cb2b3bfd49738cef7ad396cbbdfe7c8b0b806046702ffd7ca9ea0b85b31843e3af3e0b4bd21a24be655b9c81aed1c06a9df1eef597e2b0bf74e8755daf)))
(br 133
(pk 0 0 0x0)
(br 163
(br 156
(pk 7 23 0x2ecb999ae97614af96bbeff9806ce2793772cf00c7845b461a71dcadf8e5799986afc68970939d0c59bb9844364dce82097c576cf5730edcdf21dd1caf9d3256704a5b5425ccd1e13679a5747c03deab)
(br 174
(pk 9 29 0x5519caa5ddf1a6556120e067caad257db8c9fc46b0ca765733167b32fc4c6c9d57a78c24099f00dbe773b5b2da6b30d5e6c019a4375d5bb5ad689198566b812aa6d843e64eaccf4f9a5b25f448653b651be8798ebe1d7c659c7316c075a46d7a1317a9b573cc7b9f46edc15b3c0cc93307efd12e4694f9ad364d8643f9e7b65a7c6dc196574a24663b1b906465cc984fbc971ac19ef35f0c4bf28d76e6535da428bd7c486b30e64ba25043e41159cf3827a76d92ba9cd764a6e4eceadb9f0ce2566c33c79e41e7397dab657ac8b367f357b45b68dacd75ca53f3adcda5713ed6574306f670077f0caf6f4066d5bb953ecf0b4ba122b93ed6d9e9770ec7ca5502e77c4c9b6dc883ce021fd6d859e0b47c6d5d00d7907e71dfe282338ee59febb4b4477b39ce039204e7807c61d3d90f967617b39c04aeb3a6e3310ddcd3009aceee7158724ad0575ac6be76786eb3b0d661f5b8252e225e6a725c087be70957b6c6bbad967af4c93b5a2f692eb315a2f6eb58eb596178e6c3bf3a2469df1c8fb6432cf133a391c406e53979c975b85773)
(pk 8 30 0x67018320cb4ace5080c0967de8e78da6eaf5f85cd7660ce8832be75731d6b69bd500998ef3e27c3a8b8ce7466ab741dba6119cbdcf2e9eeac3b89fce654dcc71995e04becf4fae697008506585bf3e69efb6898ef6afc3e25be4d65e85db5d5bb8b69bb90ccce892ec0c26308ce13090cece5539ba3cd05f632308be4b6ec656c5b091dfa56700eaf5c7b1856da4a1e70bc4f742508ac9586ee73581032b5f31a16eadc6319c73f11c9b3743e3361132ed19b45af5655807d51c8d756335fdd9f609026ec4c3c6ff74bae4aebf00da4c699adc3eaabd9b1c867761caf95cd2bb9b4bf789b26cc3aede81acd5e0c6322b0f871b9994421867cf6b99a4043e2157d55d19dd6dbf5)))
(pk 8 18 0x21ed717ba594c82ebd26f7c1705f3c2232997dafbbcd75d01bec03bf11b382dd6176faed6e0330c13ad863b02e82023b7c56711e70ee2eabff0b39beb0baa80c3b7382e712bb445f2bea01ad2b381066ed79e62f5560cd2fb25cae16eb395bbe2cf7fd74e81a6b85eebe50f4b5f62fb7ceb44695d62d4160791f92d141b5f9c394785d8416d539c0c17c30257a0eca8ee165f2f41a09156c9ce9767aabeebc026957a5)))))))))
(br 146
(br 165
(br 102
(br 174
(br 100
(pk 7 18 0xef2b092631d7a27f3b17ade492b84fad14d348d37bb427f6eba72e5c58ed41c9374b5cae092a4ecc33e67313f642a52e53c6c2860b578a6e4f0c610293cc9b2469b648246926ed3b9786f3532a697aed67321b974f8de74bb4bc4e13b3d49668924db2769d149561af82f5bb0fd)
(pk 9 31 0xa452869ff297cbd23475cba7c14062f5bd67ecf79aceaf7ba0956b8342ce0e63b95fba53400734c66d7108bf72cf4edae5759c42824de6a917c42d7347ddca159b8e7a44357357b1bc575a0acec2be6336ba0b3e7c83d7a19edf66432ba765e86944526ad7c3096838f39d90cc70ef48ef122cf9fae8e3f7a9268507ff9b55fb3c41d655c894d276b461d0c57776786fd72bd9967671335d86bd3cccf8556276638cd56433df9785842f548aeeed161c83d8466af558a5be3c2fb91998505863786adc58403f09dc87afa094cb3834be9312669b1a5e9c31e15c9ea45fe5c2fa96119b0c53ab0b2f1eebd24c6628abc69ace132f82ae9e50a2de9a9daad0de6d1d913f30f84a635d7598bc778f6b53e3a83c5eb5c26de2bc1386ac2f614d7682fb38a9bce42f68bbd2466395e97f2c6af23cd2b35be78df3b61a096ed46f7682cdbb9f8ceaf234a4aed6a7dca613ba18a7575464cb73c6c2468b21a13e8718458736c83999b1685fae30a98f165bd32eba29b9335c4cd73a394924c61432e4d67ef631fed6b1a9da0b03c5e1652cf59ca9ae0d4ed1229616cb0e7762d1d78cc949036ac86d69cf9fd))
(br 160
(pk 8 23 0x1ef057e1677b0cca57179df7e2bc120a9868d53f15cab446f19df1c0b3db45d22a6f70d88befcad7c9082c93299f67b0a27be4e1bbca3097d042e28f9573b48b7ee5aa2ec792c7e7f4ba5e8932d8c31ed9e57d688ae5b2f926cc8f33bcd3732b9af77964bd195bc934c8bdd24532e18cd565d02bfb76af80abe1635c357aad0f309fe194e55decc38bcb4ccab657b322bbd5466af559c8bf66492655efc093098667379c97d56491517f98bfa22e86fd4acd119c9216747224b03cc0fd69849f89eae39aa30fd6b8775f7993f0b6f68939ca72c5068ef3b194abe8e8857e6893f6143)
(br 166
(pk 8 28 0x12daa082532615449316270a4ac89eaf01a874b5126161d0cc38dcf6fbbfe3e3355414932f80d055e54deb45e34b4750f4d61dff0d3fbb359c2f15f33ce3c6af779b441225aa22bbde19375c4904f445e5727e709535ece55f33875a768563c2ffb22d7b78ae2c4d2ab9b137a932744375989893145e524fdee2924b9411150ea9342aac66af109a22f611c8b1a89682590dd12b4c129922d594d511090d5c4915d04bc6663abc3487836ce2acbe3c1547c3caefb70997fe1c44282f70b1517e6aaca8b0eb8be1097859c949bdf6af5590c9b670bcaf99446b8530cc5b5e2c17ad30d7cc35735dbc5e2f82cbf8653992181254c38f5b)
(br 170
(pk 9 26 0x2e4c6fc2991265f0ea18c213fac3259c3cac2ca6ead3d8f7f5569a49a0d9c3d8a8793dfebcc96aa6519f9f7a439f964f757b3b7ad121a67e46f4c7413d95d5fc2cf558cce18f17fd88ff90b4fa5d525684cde7da182d178ae432fb79258ab7d25bda6ee979b908f09bc6498bfeee8712795c666f3ed0d3416ba5caf332b3c28a4f3ff33ea297b2ea5128f4edb2e7fe613d03cc709d9c4ee0e2cacb3a7e29d12ebea58fec67d9e6479d9d1534eeca184bd9e6f61cee8aae2b951ca659eb382d199da6f5f269c80d6f7d39e51fe4acaef937980d0c7bf09ed370c7d2f01a0aab0dad1997dae43abef19e479de260e597452274556f92722bebe4c9fbd4062a22798e8937afa680c4b4ed4bcd6767b0cae29827d826bc8b57ca573b4d2aa5f2c9c7056735d372b4531de34ed07a6b0e4fc9da9610f9a8fdabdf5325955896893b466b38c39fae678ad4ec1bb3b64cfab3bb0ec92acdec9297df4d32332fb44bec43ee7bcc52bfca034517795370dd155112df4aef36798ede9a8f17e08a70cf3faf30cbd6c2f4529a6985ae618bdde14094dcd7b3a7929b78c36987725bcdf67f813744fea2455b689ad154349)
(br 178
(pk 8 35 0x11263a6549da0e39a3aa5a334a543ae95d12d68d5a2b15f1c642657a9441a8a22b537997944cbbcf2354fd0c70a9d7087f6a68f0775783861bce5489cce51cbcd66be8ff7303ca4a6726984f619a8cc9343ced396cc49abd442ea91d38ebef54109835669a8f3b4af0786f2af513cc747bdd05ad34d50a22c6bcd611b2c3354d64c6a774ec9304a1834fb618b05b482deeae1a50d7a108ede5354ecaec2b61ae1ac269098c3a252d97fc75de0995fa0b6f53475aeff84133a97a638835e6caf914ac5078a71c1774655e90ebc1543d5ecf13d5466f3e54522e8b0dae1672abd58a1d05f62a1cd54670a8989361a0c5576b827f44b2b7d5b143fd24d84f6b5cef16c27656f932595a79348af9826a1ca6ab04a1893d149)
(br 198
(pk 8 25 0x1d23b19ee7f8ad9db27706757ab155c2725690c9fed10caea1d07c49a268bb8873374b32b857218cd64e533b1bd22dfa78461650b10c0da907958e1f9e15eceab410b6b97a5f61984e930a2a183535da59f8e8735599da8790fe517c9ed7018c0f455f4d357b0a8b10d263b9998e37a4a091243610aab97a3b73c5f234c22f956bd589329c3fb1f66a04e1f940b079c9afc256a68a1fdf0cc3bb8ca04a92a248f6726d959bda5fe63d966c20341179bd514cb446a8979a1a761850ee4ca7e82ca89a90cbd1dac250f8627e45bca64390d556e8232b309265eb3c2d229a9c47708d76b03d12befa50e860331e64c356812544ff7d79955b)
(br 206
(pk 8 28 0x7f8a801df4c276adcb77183514579d993199c7598bd2face5e35d714e88d717d985eae59d94662bbb5a2491950cb337fd1149fa1cb18593c9a2a861331ced550506a6925a948bc2c49d9c52c272d99d39e96887f466d7592ce092f9ca7bd9d3f35ca8c98cf0dd9c2df6d9599781287e6295b858351609c22f350aa1d58be82162bb505db8bf153557866b8c3ca1fea4c3492f42c24ddad71ff325d824ca182ca4abead85e3ee7a2574d4fbd2c2996c956ac617b64399eab4cb655c27e88e3c3379caab44a763a6d961f9887a0f2fd69c33454cf55bebedb2bac5a2b871856cd14d6078ab0d67a8986bd8f)
(pk 8 22 0x1140ae3795f228b5ad161a29ee3c568c2288ab933cd361a2a912449d9d56c3574d04f6f15d24c2c34b1aac43e0e1fe8f3b993153d95c7161af1529bc261bed7a19c6bb0cc9f7865ead9f3546b7cc0d6f6bbeaacf37b15d57d29a1dc6790eab8ae176b1a654d4531cd5a24cdd3caebac232a2aea7e130c256c7aa994549361dc98de2c145bd7ce930bead986f730b85745461e50b2f9bc714d52351ac7af46e6883455e896fa4e99a19f8d14c96e8701fd9f503c72dd01b5a9f97a2f12d94bd5077db8414de5de56b4a8d6fd91aab7219fcc3936543))))))))
(br 192
(br 156
(pk 9 28 0x195aeb4c7141cd505d228761aac7dae33aa9ecd4a71416b5d05f22e9905a571c4ab86431280d69abec48f292b90dcee92f51467416102f6e6c6af3da0eb4dcac67412a71dc23b197ac32561ff1e2c784cad15f2e5c3fde05a7292b7c7650f8cee11c555bc1dc8495ade2be4d2f8a9c511501be92c2c49653099859592431c5ee83a097a338bdaa71dc20b859bc4b3d90caba75a2b467003a038795a671c06f8926f741dc25b92ee895871256d691a1e5dfedef291ebd50e6f4a280e77da6e17c8ad05427313e511abd39e28a2f3838ba655074070f263ad35792bb13eb089f85a2f4f9e5651cb8b2583f55c8ad397097a391f12c6710aecd0e63f6c8f23c723f8d30d62ee6345d5e39133841fe56f107ce3fd4115fd2c26b51eab4578c4a16175d3490e33a5a73f3941c1bf30851e2ad6b6c96ef39594db5e938108b3d92b1dd5b1ee93dcd33eb8e32ed93f12bfb30ebd619d)
(br 154
(br 190
(pk 5 18 0x2f575cb86e2b421829a9712e95974e2f7397d454e31de6e4ddf892c27b53b791155)
(br 174
(pk 8 22 0x1ca33f33cbc2fde5ca92d76b42ce782f89e68d07149fa15ab055dd48a746bdc71355fb71672f17a33fd91944b250cc0070abb40077b7c4d6d5b642f25b70d60e2f5d5a6de4ade5c3948be65c9f9b18cef8b5a417633db84a735f85e45ac935d7f74c6a0077d46c2c8d292bd26b56772867e46cbc2c7691697a9b24ad33278647b0e3b5ae31fe8bd56d684edd84b132925ca7b5ed1e27194bd057eba569096e2f29dcefa6f17949857724d26cda664cad15a711970d2b0672a8f0cfc5feeea1c4e656c801c38b7894612f3b49b94d38a45ec3801d8e12e194ebed6cd)
(pk 8 25 0x16ef8e151bb7a2f6a84a422f70d7416baf3f31c674dc4314d7de4652f76c2dd7a0309dd6f233f17b04b156832f2eb507d4f6f3fb15591a331080d327bfc821f0efb3244d367b7aad30862df9e6a72cf62773d978007b76196f373080dea79c57299ebd2b4427b5a6de5245e801d6258d5249cacbdea776f22f485cadb8387c924592b61c93f31fed94c9dcbd35a54dbba8ac3178c27125882f7b74dbe26b54ef88844f38c5a29ecd6fa80fa4292adb9a738bd496b45e6df9897f93539e6be9b68aa4db2f69ccfb332894264e7c990f8738ca1fcfc6161eb4ad2c9b6ab7e59fa4f6456d9d3cbea8397609cad372c9eddcb3979cf34e76d939ae9ae53289cc22f138f)))
(br 174
(br 145
(pk 7 23 0x27897b20b5bcf2e17bd926535531c9facde6479cbd5800e2c46a0a1eab252ac2d05a7f6e3302dcbbdc01ceeab0951a1582d31f5c003979443e0b16e9dc1ece6890fa3ecedb520bdae4fedc511fe6519a4904de743a5ba947b6df1c4acf72e289cf3956860b35a63edb3d7267c4bcb78f33d673bc0652b124cefb3aeb6cbcb3cb496f9b8c866d8bc8676924069f96ef61f61)
(br 73
(pk 8 30 0x76a512f3ccaabc1444d0c2f70f4813e57683fdbdecefe5c59b7af8274e15e73247c8d0934959dcfee1bdcb5a57579248639aac388bdefae0f7e6bee5c59c2649790d7e569082f13d66e779945c271ce55f24926431c76cb3126348fbdc8634de626e150e46b6cea08cf17bc646a76ab58b935aa3d8ad17863d90dca729ca71f779fb2400e821646db8d721944138bd1b1353acdb276b3dce252482d0495108e63d6e3adb57b0e687fadfee52f93f04df17212c7816f48e6ce4dc330fb640383ee12cf58ce9ee5f0b34c72f7a3c9c403bd341b75204f0e15eeec8e5f1b6713827b7aae79362c3b056ebd)
(pk 9 32 0x250e65710b0ced0a6a94e6e514f2e5307d0c4fcbce57b9bd7ced0ac11ceb58799f9cbceb72dc5ed46639ab04ff6f33f23cbd92e52f84d8447f2e2c139a7c74d24b0c00e8f73816c129a6e5e8a216614daadcbb79d7328a482af1f094bd560fd9c73ce9b6b439fa3e0eca0caf9c5e8ddb8b7e115b642fc69c2ed2ce2f55ab80c72e504cbd0c838e1e5573879ce413437980d242fb92189f9ecca757ae149bda254ede33498ed6a6c8d1994cbec69da4eda95a032193f39dc9a670b64ca493d91ae56693b4a66aab01e19628385f6e7697a3555ef3546f1d1dabe1dc36b8d3559a994ef2f0b49d8e2132f4ef2f1ceb41693f5f9ef55ae55cd9a856b138e510a4725e9b24c51e11d09a8713c70a9d705af76b42f65385cf8621af9db34bf17a56578572f78d92af6b94c7895ceb3798fbc57fb6292fb253b167f86f2f3e2e35580c25c694c9db08e69dce2b51a150e25f2f522991aed2af0c12ecacdb27b972f82d9a0bcb2e5ec775532be2a730ab19f13d9960ee5c2c8d003db9f13db9c52e384336057ae64c669b2b9ef1e114e8715ad3987119735cd33e3ed9ef867682d3a3957924deef46caeb396725558779cd734c73f288f78676a6dbc859847e0f)))
(br 208
(pk 6 19 0x15c863dbcff84b38552b72256de5d32197c26f6925bc86ebd2cf2d0cace2f8b7a1e52c683a9d2dba6136f24a6f3ca59d1e3e588e52b0dd072f4e3a080d3f1cda62f4a70c0947c51ed8f65)
(br 166
(pk 7 21 0x70876f0be56e6a32f7898f92a3e82270961f1605aa4c20fc51a9a63dc7dbced4d8aa6e1687ac506f673a28aad63c2378b05fca0917bc164ada98425b842d94528a16699c36fae0ab2adea816fb2e9a2a030dc4ae76a1ac5e1c30d3034ccac794b4165349fb59c33f7c86e73f084fd86a8ffdb)
(br 78
(pk 0 0 0x0)
(br 178
(pk 9 28 0xa78f0b448de33befc7e5e1099f99d90e3e166a7b5c9973c828a161a7fb5de5a7db4c2e4f963c6757beb5a3a72b9ba7293f611c7db156522573c7984999b43df269e52d7d24d66aff9071d03f3cbcf699eeede21da257390d1b5989ef93048732cfb51fb2729f2e38a87fbc71c8397f984a7239454c86c5ef35a6dbb13e9e6faaa6f1af397c86692917a6eee4ceca7929a5a4b6bd627f87767c7985ad26f86e5ce5b64784a5a7d2f7c81fcf1dcbc16f0ad33cec407e3f3fd31df6496393ba48168d6ed8855514c74121a6be556b3b11b69a8a5273fb12990cc701cc8ef1e6a4799c8f2591e4582b17dbdaf4d648f557d7d8598492d23ba3c6704b3d67f5e4cda604b47fb5cb8273df49fa2abc7f9261cd05f224aca5a58957f52d34a0a2bb8eaa8cfe64572f7f4889348e4573dde47dd35f6ba41f826132bcc5e26218a799378977554577b73c53e7a4abca76d95d84f3f9e430cd92486d95794a9d4c299feaf155d82098cf1f5927fcebd)
(pk 8 26 0x29cc8633da8cc51745a7638f19f1ff6354939454d42d0518f4d5d3c4a037dba2d3b186cee1c82dfa59ca20d8e406824a195d5b11c7728a2de8e202d24f4bda4875c9be5ea6539437c274865763391bfdf14d09f0b976f28a58b55d338e3c8d8c4ae5594d4579fd9ceffb1490e6f374c724f048180777fb923492c870b4de479553877a3963a08a1dc2130b5eadeb794d8f0ac372ce959c772b618f91eb38cf1f127970a295b912b71c7334e5e11ceb4fbf9058dc7cd8b5067f542f65194e436de643843e1f680485a1f997c90d249f97c7f8544c1f16bd))))))))
(br 92
(br 126
(br 154
(pk 6 15 0xe7db4bc792ed49f87567a74c87548e74fe7635270e7fcf74e91979f3ccffb14b4eb39a8e9af865a567bed6774e18cacf33c6e692b41167f3a67a54a335709357bec4e25b9f82d5b)
(br 156
(pk 6 14 0x9ce7ec386e019af7b6db6524396bbced31d047c1fc91ac792dc330cc7396b5051eae0f89cd24fdde2a6a499dd5109b0f9c411f53b0cef67)
(pk 9 29 0x1f0981a41c303f2d2a055bc7c89a9381f2b8707dc723c6e37afb1a68a4e70d8b95699cae3865dcb86e3340741cca10ec3a56379cb944f4c90c27596b53f1ca6987ded4106ae4c1327e4587ba2f88a0b0e1b886d46b342b9e71c6a1a9d944226b54e12ce437a8597c85f65e144e5f9ced3da33e114e9c28c7a03aabd8ba5335431ca2ffba1c998785a6c99c319f3216ae748af869b0904fc2aa445dfba77380b587f16438f9cf1e47aa87ece59c4c1475a8ac3554ffbce925a092b3789f2d001c32eb239c88dc1bdd309762525bd39d35501c80f67e74909d25e6f2e5fb41c1bbbd67efb7b0d26bd252a741ca6b3b25551b17bedcfc1fe46e9944bc7801b539221e4a8a566f29538a6f6b132a0e695d648bdf68fde9dee7cf39586c87219651e3ead17c9f813ef47f9d3d0f34a36652b43ec3943f49147b9cfb2a06becb2e135def64ad82ff49110acec946c126f46e6561c278f1d3321c7cde8be0e80e4073fc4b1acc901dc7095ef47907dec15b0f1382501c883e7f843a362b6d306eca7b12c1f83ac8b2e2f59c12aafb2ec386e6538f6247dddb)))
(br 174
(pk 8 29 0x73e79ec662caf8ff3966ce3ae9e9f0cfcee575590c17af6196c171973977a2dcb47733cd47706c4e331c5f1650270cd23b9096c5d74ff33cd921fdb1dd9ec90ef2d1ce78b687f98ad253943ea8be8aa09f6dd64af79bd8544b74c593677218439e5b80e1d3ce7cf0babccf9b5995c7556a1c867b0b42567b24e25785c245b43f0fa461c6c4f19abd56a1c74d3e1561eb4b6f938f1dd3cb3d3e657a61f151dcff47d9c8979be9aacfde2dbcd0f1d7b59efa571aa19cbce2541130959e3a6ef619dccff32facfa2094ff67aa216db58ae89dd2b309c4caaee53cb474c13f877a33e9c2d1d24a8609a3d86ab09ddcd49712b3fbc3be3ecee978d92ab4b4ee12a1fd16459b3b3c5cc347ab833f3242e9b61aa2c389edfe8f5b2f)
(br 198
(pk 8 25 0x3ed7d04c7448849746caeab21b9f442e3bd787f9f79e1257a7e252c9dddf44e393b0ef74d84f34725421175b95a37a534b3e05e2e1986439912b79bd8f3c32197c571dd0c5ff37394ca74567de33d34a7bc97a4d69647f85d5443b65595a80e4ac3c965bd10aa27b6d85c4e5e355b2cde9b3ece2990cad5bfcd2ab6f442ba61b9d67e9b5597c09528de782e4b0eeba25a254fb4f79930c94b253ae95a1710d9c212d979f262952b3cab17bd01c2c35e51721987f63b9655a2727f7a179096fcc3659c7ac5688342d566aee7b156d8bc094a52b3c2f3e2132abd66db1bc08d533672e809282e5e5bc9)
(br 90
(pk 6 18 0x27b86ecf2892c80887563bfdabb9edb61c1b0b976bc0f2a7efb39756c61cc996f944d923e2f)
(pk 9 29 0x7904376ce4ccf825f64acad2aadd65c17e5600768a682ead12b72e11f61ca70a8ba29caae7cb3cb41f0264885055e02c3ad34075d2b5873c955560a969c80ed93e1683e8f99a52948d9489ef938f0bac8527b45c1b709c84a2c7c16be4c3ca673c2e8fcfabdb64c81394948f5907396836cf2def45f1290cb6e75a61ba7cb2b384f1c2e47cd4599e40f28f04d0e6a4361e6417944547fb55602968369ac3a6cb6434ac1fc3083f68ff695ef114b3a9ef6df9841c95d338ec36f2256f13bc3712b79cf0cb9336994a042e64cfa03884578fbbe3cde8eedf486c7921f2c86e82de8d7bcb62627f246f7086e0a16729f4112b56a038793dbc62aab10b7ab361a36178f2f0e7f4a4ac26b7fa5a591bc664a5cf1bc4e9e0fe1cb60b43ca7dbca03865d698e51fef02d0dd4a4cb0e3cd499c91860ae17da66947327c4e0e22592575390d569682d4cd296c4a0907d33673273ca9de0af78f96de7bd0a47c2e1e4b6f50bdb6503fde41e3c12160723f324acd54bf6210bdd1c7b4dce7485d64b62f4b4778f898b4fa7cc9c1670c9fab8f0fa6c664324c9f97c4a2f4b426cf2d85c2ccf893a505393deed9c17db23dd24e4b)))))
(br 82
(br 222
(br 126
(pk 8 22 0xc332539bc4df24d772e811c9a3c13c7d78057cba8b86724eaa4ad04e3884756e9af961cb2e8f619742a93da132f9855ed409cc9c826d47266110a193277ad32642f2b4cfd5504746f1478e9e520b4b16528b4bc5e7e569c43e1bc7947135308e4d041a5976b95e49c275d2f3be90e215b228aecf138a41ab725dee612bef4ad3d8e391a9a146fab7419856a2e0a74ef73527292da038791ed272906ef4e39bdba430514bdbe76c2164b0e56be4f665350f94f5e64c7b0c2eb1a5)
(br 166
(pk 8 24 0x33c5b19abf785d140be7d58933fcc35f0bd0c8a0468b5f914c86f6456f2c4edf30992fef353790cbe3fc05f27b5a6597985e790bd15e6a8cb4432f898c392af05eb221c544b3cc7f4c4f6480a9f452d0aa7967d9abca7d71c8bd8429eadec5e27f33456c43267254e68b78c71f2cfbde335e79235ee61130aaacd4c20d27ed77a895bd966de8a3a5b0eab8b9678692390b95edea4ab21)
(br 94
(pk 8 25 0x1ca0be1e7b2581e6b6bc993fc13aed7b5b4a5da1d12f1f2a287feb80b26ac3e2bf7a027b77aa94d4a8b90e33f9494af296e9095e9967ed98d2bd8d1854e79927fa24f7993df0c999bc5a457d2de884c9b12fa2b21c3edcf1295a6f353d97987392a0957695ee55e1be89cb26557c6c997b974f2557999325bb25e33da16a65df4a8a131984ab2571786b4a82abc30d70ce9a6c64dd61f90ff16c17fa45c33dbdd35a26f1075aa414ab9bba4f9787facbb8e53dd2abca426151713bdd865b61d362f309c73bc69e81f9e67fa956ee67)
(br 204
(pk 7 33 0xc332b395b95e5562ac3828737cb5d155ea532ad379d88e4dbc894a426170797c924e64ec39247f8e8ff28cb3c9ec53b62db2409de17772654e0d6b94a098416bd474156ff5a64af44c921179c7)
(pk 9 27 0x20a917f442e2799eae77b082ff4c736f0e61ead3637bd5862a4fd56f74915649d1432cc92a732b0e174fbe59eee3dc4cfd3fa37425e95b69f329ec3c90c16d799e5238c9352d0e96a7cdf9e777c92407323dcc3663fedfe59d44e5ba6a1380ce4d5ef309814b1572c45b67dd60784cba9fb5a697a9aabd54e2c38e8b1c32730ccf826f35a52ad54263a0a6a5693f5de52c566af1385a2e3da4909b0c5c14cacf4b4845e1b1246f58cc8103cdd1744d24e388416855a2836224b094a528b8f9a39e1245d9e1e416d98a71f7b05c3e58aded8a737cf8e91a5dfaf73505cb7b601fa94e61824fcd875ef5ca74129e7eacb16d92b59b28978aaf0959245505d16a2bcfce384ccb3e1e569abd2d3df99f5e6af559328af604539ed06c52d21bcda21e4cacf0177174c2db172f3dcb30aaf3797414e3bcdea5bdb17be82d39345b669eee6153924f99441cf8adb3d89c398ba8a823fa2fa026a35c7ca5869a7b10bd3db60a3fcd41b171dee56da2f7f80e65364db27cc262f25)))))
(br 242
(br 126
(pk 7 22 0x9e44e2deb8e313b787905a092bc4ea421cad029c8120ab9eaf90982c78af1767aa8d370ac432e1e5bd71c6a7c926ee1875ec7cdd3b421cf6b17c404e4a82e38e1e416f7fa6e59011f04fbd3bb792bb0c26a72927e13e7a5a530487d942a862f14cd472661c7a2a6866e4be53b799ea413430a94ec25f219c610e5792b56c099e7bc657789c436a8fa5)
(pk 9 35 0x779da10e130f24fc573c33ae9f322168a5a7ba4dd013d8ba71039ddc31fe33d86f1dd769edea5d61a9b03cd712f1f562675cad09b9f94ac37b85ae9e134de5a6b908af12294ce9f9ae9ba485777414dced7abbca99e6112e89deb29e40ba0b8cba61579242decaf525b13f4320bb472de3a2ffab8416e48f8670082f4a2777bd4959c8ce4fcde4a94a420cafbfc2c2e8276bd724430f2254ccf224cdc7daf252924b6efb4ce1399f1dff74d757c7bbda267e1ef43b89925395ae2ef50b291de24c2d1ba5d131dd64d6e4c7a6e96a7927e4971c3454d81e5b2fbe52d19a254e2127ed759faa202af099cfc7c330ce79b4c490912b2acf1285d3fd21fe47d5b249ff94f277cb49927618843ecfbf086b6c355a9d84ae5b27f5c9f9a9bc2ce5874d9a2b7e54519b973b468f9b0eacd130e657c164b9e72b47e4e116fbd94d10274a6476e79653e9227ce33ea941ef2a2afa49976a7f8932ca7d51af1a3de2a9f7b16c7b15c589f44a8a932a7d9ec3abc2ad1299977084c34caddd0a49fe790de74a12b3c0fb78e8906646725792708f64fdab5d8624855454e7795dbc7b10a199ea6fec42d9484cf65712bccd796f2e938ec39944e2e9f47bbc9f772f))
(br 232
(br 126
(pk 7 16 0x321d86af2495590f8649ab938a682a4ded7943b0a65d22f7263dc5d14a6526a9f83b45d6d32be37a4ecf592e8a49cae536f0b75e494dd3c964ca6112e76926577ba6cc209cf29d382ecf5d2b443865b164969a3ee811ab269434ada18754aaf7b)
(br 198
(pk 9 28 0x4c9093a29c82d01a2e672b4cac3be4cf267e5d29d377c8bfa84eed5f8a861cc81a2e4ede4168841256adfa40beb7757e2117c91dc2ebf33ebde657adbd3d872b4caf9db3d881e995d3099f04c727e0333ebcae1e56982d292b4f6f99f045e90b29516afc12569df3f4427e12fa30856ac5cbeaf17e64ee67b78cf74ef4caafb33d84ea5f24f89d14f69927ec37cacf47da5d148f29f3ed5a6a29ec2719c2fe62fabd94ba59d7ad3f9132a70cc357a52654a0d84fe657328ceaf0bb6d7e7f8613785a28cfbd1cfd4be4ad3dad32baccafc910b0e6509efd869b04b6d32b227c073252a2add49840dad964cac3b6d7e86456dafcc26579810af99f3a20b586db67986fcaba77c4eefa303d649c05bedaf05e941227e9cde210d8ce0b4510b0dca0919d94d1048111e33e175b186b29f3fc6f6db793ddd164c2a6729ed0c651db7e823380a24a6617d395149c6fba434fd24729ee9574e53616db3280b0e9925)
(pk 8 23 0x1b627256127bfc2eab33d85c74d87927f0e3c177c8cd5a7c9382e4261dec9fdd169dfb287b4cb8e3fd872db0c86d127eb932499ceff5f2fc207bb569be995e3f6b446a7f9933eaf048ce779b894176d89ccab21e371d05377b926d1997c9964169dc09e91799408928f6191e05d272cf986f627a50f4f00d2dd2fc7932e49f3ed50ec317975c73d9767c4af4d876f22735e433f49de790cf065d862e3389c054b75e7e654dc4fd2416afd2b35e49b90a8712b2f12ba4ee1b)))
(br 252
(br 94
(pk 7 22 0x7799d342deade8bd271c70b74e40571f6cad4f8c2f1a6f21ddeab6b533745bc33bcbd3eb4da24f9fe134ac4acc0f5ebd8af6daf42e095a633b284edb0539328ce045eac8ed4fbbd439dc262501a52d3bf)
(br 198
(pk 9 34 0x1ea9f195deb3287abe5619dc2faacc2c395ca73c5c6a6129a25da431dd4eab61acc9f779c52449212a29902184e2a898732f69ca6c7faadc61c69fcf218857694c39dded24d78490909fd7cf357a8bf999eaf2502f2ad34494dcacb2fde6f4daac865979925bd528a8ce61a90ce611c6dc29f2b91339e7779cfaa219ca494299faf1349c5467528b80d49210d7940f499e77a90b10dc655d9a6933ea027d612b4a2d14d2744aa59fa654ad95a6c5105a38e2e9a77271ea4f665680425ad053933dc6523fc4bb62cf454a17017b0c20b49db55154f95655a4ad31705c557c16b255e18ff1af7937443885b782deb145b24b6c089a141e76cde421856dd26f3da92a8d78927255d3bd9a28667b6d4df9b60a0b9256e0b5ea824239fb295a0200c056cca0b4de52439933d77bca753126a25784a94f6bd)
(pk 8 25 0x3bc56d285ebe3de59732884f6f8e696d8874a174ac2f52b145f4ad3b1903d74d22112b6c2fbc83b42d4ac74ee176d885c70d35eadce35d2b7bc42a50d3b35f94b5e7b79b44b24912b9f8ef0d32887d4ba053e16695b46943c994531ad58cefc4afd4ef03578e40a0a6e691089d742edb3bda62f46a9939429c81697f7ae9745d3e250d866ba6ddfb95a2f4f5280b45eed9c99337be82b174ac175e274b8d4a4e13afcbc44cfdf4ad0b2b490eb931e4769784aefd75c736d75dcbf7b17a053e25de89267)))
(pk 9 33 0x3da38e928f076e78670d6d9156ec4cf777cad33da55965bc97885be39cfde99a84ce387ded2f7a524752d2c43e4d2196cb2ef909af5ca1afa9db14cf3a4145532c43e671edcf5a7122f437bd02d16c4ed35e5e996ce3ba2d05bd2b30499312e78f93bb2e25f68bceef94b5698e9267905c929e43a7af6e8cf19eec79388f7b57a0af517ab2ca5d7b3a4bd5595de6d13a4ce25478104e13b5e47c15eac5c16882cbc21a64e3392b036d33502d1e4e93b40957f29b621a6af5e96e5eed8bd7b051a5d274af6792b04c78130da3eed28b1aa0f8ba3c5e615a61bcea0dd1dabd0ea92c50c02141293cdd1701292e85308b2949e6e94f6c0219c7c26aa2f2f5361730b8c490f8e97aaf7b26ac4a56f0b82f6c8661059b915b61ff52c5c7c91c653d5b970d35230998a466169b7ea0b78c8d01a0aa8abb41714b21fbf)))))
(br 72
(br 222
(br 156
(pk 9 33 0x61eadcf1e5e23a72a4380aa8664a2710b0c9f8a49589c8d4ce89ae9f2579e33872f4e61bb0e3da261fc9e3843b3deddb13ec35519c431e1b3e44f199265f108959e3393f599edb62e9e54382e2640f249a2aa478a724a8cc46855f256b9719872be34007827c7d7264ae9e44a74ce9cc9d86a1c0bed9a66baac367a6134fc8d836c355843a078861709aa2c3498c38fef0063ecc13326cd247c1f9684b5e1def8b0894f7f514a4de34c2bce01d1052b90cbe4998eb32482e52c94acc940f35e649fc34f2a1c1b579fe1a47d2d5e855c7fd3daaa9cde5479d14698d70cae9e42672a1c149f926432f9679259e783ed72bed826920fd7855564997d4390d3ccc8c9135eb283488b4a6cf79cf8a2309a6468cdb662d1572769cf14f97b8f1f2ae3723f0e4fc9326428e843acd2d0ba872497a4b13e2ec919d511fe64e8924bd01579ecca12d9b6dde99b1)
(br 126
(pk 6 20 0x7386131ca49497ccf24c93ce4e33c7c95d38cb670dc21b107ce5edf20fab461c563e09861faa4c80a1828ee49db0845c65af)
(br 114
(br 190
(pk 7 24 0x9f173dbbcb2e217082e72665673327ed3448a65b602a1fd3128279f4e4cee78e69e778eb94cd713451284f456f5500ed8cd9f1ec31afed479dd862573a8768a929c2a61558cd9cded8f6351b3b4afb31876d765d43895a24ff240b94bb98481e6bcdb9c977c986c986cc3266fc267a69f8967719c45438266f6350467112adb30c085c1b57)
(br 166
(pk 7 20 0x468dd3ff20265778f31726fd5de0d397b0f37b1778ef3f2766989f17aa09e78879eccf0d3dbe625d75527ed69c95ca23bf5d5628e7215231a5664174ecff0140de187aa2aaa71094e888a52e715ef10aac788785c3)
(pk 9 30 0x15a3bfa79c717a645bfc3699f903701c04671dd945549cc5680da66485d2b0afa6d1b110b6d667b0dc71c278cc9fb72997b977c7451ce95896fac94491bca80e38c715689befab598ad35f85bca2bd8caee385e7de9f72be3fc9c20a4fa07c13bdc85f863aaa2120f1f3de4b9ecbdca20b282687cfb97fa72d9884746b8629aa370bf6c54d7178f4b47795cf7629224f2bd30dc72640f06b9757b3c959bc5e9e2e67cb44a24d98d8cf4df4c75546dcead3bb244c13d127c9f31f9534e56ea44febadce43759896526cb984159f30f2c79cb86344f36a6f2b82625a7e2a7292c3294786ef67a66b7e3438ee1e9ef639306c55cfdd16beb3e3d04bc73f235e667369e6167949c2ee82aaf3f2f1745a1b8369a6c69f3a78fae17bdb02e326469a592336d9c72f153d92b8f24a871dd12aa2f2b9122b1e23cbea224ab4365e3dda25f4f57895a90f2d338671f1d77b05ddcc24fc0d9f4d3929619050f7c51b7a6e9ccbc12c076e9fe56257b701c2ff34fe17d43d548f40f394369a618efcaa4e49f87fe891e2609951e9e95b79521c3768bd343cf65fde25630cf8d978f50e80ec310b6c54f6772483895e3c243867efa47fc4fb6e70bd90f824ac263dbb88dc7896f894cbe4ad491f4e9697b291)))
(br 120
(pk 9 30 0x27b7be3bbd8b57ef74d3e845bcbc67136d8b3498b827ce7cc53c71fe8d8fb4e6659bdfc613f179d8554e13d1344a60d570b3222eef32b5d4e9a0daadf2434529c7dce5390cf1c4ddc24c5c7d607adce4d46f499173d989d93d2b03e4fd11f5bc7f92b19db61f68aad4cf7330bc9fb4569aa87c229304f255633b6d150cf4ca69e5149589fa0fb350eab6347fab8d72cc4cad0c0391ef1dc0bd94e7695d4388655b60de1c25a29662efaf4dde2761cae0dd88ee1117af0c9a7b34ed8755a247fbc6b157b44b3576116e9f09efbae72f7395847b75e0f1da613fc3fcef43aa89f8ff57187440bb564b5de319d2d448732a45140417b11a2c0ff6b1a76bc6335393756533263c52d1c9843a244f0e6ba79a7a7950e8ac383609e468cc9f8bbe3814a25355815bd15a3af7e18722b4dec24c8b095c4b5880edf985581efaa73bac4f1d1b99)
(br 198
(pk 6 28 0x13fca389daf4c54e3afd173fcc5eaac384aca3b8955a215a61299c7262ff27455ea88ff7cb6cf60299)
(br 106
(pk 8 26 0x4486730f92fa541776a871992d212b9ca61cce6495109847fa4c21b315ce506e2466a73b493ef2bd2d4dbe4c83ce6afa3935521bb9922a157195d36aa218f17c4a5750e897798493d1223de270cef32df8f1c41ec22a2526afaa89fbe32d39d1a4536ab0ae196e17bf64e78374b76df22feb92619fbc683cd23bc49c8848b2477ebfd3ea0f61556f261c5cef1bb21cef39d56f525f5d7e3a1b84388586d14ac12f6ef5d7296f21755b21d698963a67384c3b6f97b0130e28893b43b4aa7f9d4eb339dca3385c36499ed433d92d19f0e38c8554ef613257e4355d12212d671ef913)
(pk 9 27 0x14e59a933dddf26a8b0c7f99e4a1dd6989669ede2f4c958bdec1f3b8bcbec3d103f438ee5e6a866499f66af171dd9f2d107e7cd81bef0366aae70b53b45e1f378340ddafd4310d4b3c436117d2e06e0f25a610accbd3886ae9b3dacf21837ce265ca984be773b724e764966be2e1f16fb3544c994d55e3199262fa24ed430bf24c9a72b9931b4ddf899e9e04ea67f4ea1caef69cef6a43b1a0dabcee3fc4b87225f83fed997c808e314cfae9cf3d56a89f664cf53a76ae172f1876c768f99f34d3cab53afcae8a990baacd957a24129c330fdc74e732250979f87178fc84a04261abe8a25e6f2254a642eee14ec25ee5292b5aef761c2f7b099df242282bf01450b9879e131df25f2c39e38ffe7224ee563c6b89e26a1cd223feb0b0c5e6f4513b73915387d499ec324d5c14b0f8d92e724cff13986e708e78ff539265364a2b2afc61992fa5a67d58cf8d928ef5ef99f)))))))
(br 232
(br 145
(pk 8 24 0x3d9a23089e944204b294fbd1c7613794cf84393ec3b2be4422e06eef6679bd90c9f25b14c806a0d8a6ef898406258363bbddf167a6794cb3e1621b380bf2273bb0e73f2ce378f0cb672f3a5f2993da3d67338674909c09921761da26c6719ec374ca3f6c7bc56ef8b446bbba366bf99e62c5139059782e2f390b6f4911bd1526dc789374c1229d26cfc720dcf3a73057a7cc2f8f25035f1ce4a6f88be7ce923cbce44ac599419fa49ec338e562c92f3d9295a17ed88d773e2733e43deea6ce2244f8f61c8df394c939cc34df1f183863f277aa1c9facc92499933b14926c3b9ce53f9ea714e8f2ff899f74cb30911267818ff09cc6ff13893007326d6bc7bd2dd4a3672095d3d10bda39cc8fb398ec259a191)
(br 154
(pk 8 21 0x7ca6d8953d329b17c9b1b0fe6b4d333e21f946d98cd32e5d564f9e7f27b2ac3836091d1b9672f19c3b70e33f37a78ffb14cacdf24fda6de8e88594c9a52c53e39f99c75f20dbc6b3273253e491786e69e71c58cface49e90cfddc256b112a64cbbd0df6cf8aac5ecf13884676d9957f1e67a3d874cace49126c57a4d0e93b2aad1a55c7bb72dda91e672dc569573e793ec209f3e8733c970d0b3a07e78963fcf8bd9794e1edaa6951253f06b0e9f0ae78ae5e5efb43d9d5bace33679670d17df8745e17b095c772a47a7cef675fb28b4fcd356759928f6d6a3c37126ce254d328bc673b9091)
(br 73
(pk 8 27 0xaae3b3b9c4a7b2f90de647cd289e7872254842d8c8a287bb388723d8734c79801c8b7a6a259b1bcfc69a489225b0e896786e49ab48b3e24ace8f0b7685723c235236ac29b17082b6c5e17f223ece0429179b7e7ec3aa91708d308736de6ed5a667b29255ef972aad14ce249a2939930ce9b39678f0dc7f8439edb643649255ef94caf461c7ac49597a339a8293f042d540694479179abd32a52940a7df24908727)
(pk 8 26 0xad1dd6715d5a3df990da22b548948be556256b1a53cd1e08733be49cd689d629631c56ef6b794f86ecf2b427e523642f94c84f146abd2c5943fd3f4b54559d8eb9df274d2886d4bdc9145a2b56217d53fdcacf5a62346eaf55a65f22f524ca2585ed914bd2ce7fa3c9586e04b11fe237e148de4fc2e32cd84618f7b4ed1dc585f87228a2ba4be48f74d284e21dea1d3c22b3bdaad15b625b8dc33f6f210ef63848ba4942959a9d6e76b3c2cc2289127e2f457ce48972af3cde771441b2b9625e59e2845484b3229c914be2696494d56c3a5044ea4cf856bd8936718ec2ab538ce169912d63b619f1e4960791298d3538a2af7ca9532c95e8bd3876c0afc5233987bf08ed845edf25f8113845dc5799395b39916c5248b4a32b6d7b560f))))
(br 212
(br 174
(br 53
(pk 8 25 0x33c58bb1f4fd4d96fcbb95962f3b7e919de309a3dcb8b839998ed9a5bbe8e9eee299682e4e05cf89de912c27302fcaedd2b05ed8de3d8b8295c866a614d2f42d2439dc01c1ba3db6164fc66777d6b4a21dfcce7e3392b4b44b13afd1edb70b287c4469475fa4a1dae373b8e7fc25721868c25bb550e2712dee165228b4e825b63098e8f3b8dc27921de3d126e182c434d71cd6fd4d948a4eb84c239fbe2f647f8c71c5ccadb568fb6e612923586969bcfb9bd046fd689cadaa11b6eaf20868bd5794fb8ef12298f035a4478999cb7f88c3b60360be22c615ba98264de3dbc8fc31944aaf29f3c1a29c330cd23dce617b91a17363e61949049554536e128bbe90ccf6110d7a25640f4174e612dd39b6e3cf61743c6596bd3b38f8dbbe8e9e7635d3598ccd238801c4e5bbdb632f)
(pk 8 24 0x3473f57fb867b736335184afb67bc3c5274c71dd3b9a4d6dbcc5136ce27b93b6f5b94c51349a984f6b1c4bf4bd09f1e79d78069d3ecdb6af33075b6d8dbd47be4c2eee39f8349265048d23e9a2d3497758ab5ec5a71e69e5d04933a0d3bb9dcb90cbe4ad6e1d822f97b0c76372ee563a0d21b9dca8d1ec2f6c257d728bf0f13cf6e564361b6da85ea633dbcae6a435e83e6999238b0d9e9bba42b0692b035a55e531b1b51276cd779a0f7d9683f62ad3e94cfa14865f72b95f08154ec919d6735c5d5e4990c435eb3e69358461aaed))
(pk 8 25 0x2e5e9490d6624ef41b04b449ddc5893997cc32a0f0519c0abc26f6e48957e174db0c32df9568aa95a9afa71c5f621f07d24bf178964ac3fb63a7706c265e9b1d9c5e89e3cb38b168b6effcfc1f70a3d56ac8b04f73307c4c3b6c5b6033db7ae57afc83e677d2cc0fd9c4b1e10e13416500bb8dc8a0f83edbb12ab9f896e1099c71789efcee03fbddb5e84a672c45e0a25a3c670dd94d8df4adcf1dcb713a58c8b042cb2e55f88347c3392c76cd09f6c5e9d1c712d775e9788ce6c76995a06782e8b47d43925b63a275a63b92cf6af4b4d5af3652bc4e4acad10e70aa85fc99e7768821c3e4e4ac776505c6e3bad3799ed27492b5f213ed97b620fbcc2e25bd91562656d8d2bd6b9ec742c09922585a5))
(br 140
(pk 8 26 0x9e679511c6e18f43c0aed55b3a57de5388712b7b0d52bde8b2e92c912cef9f2189ccfbf017d0d4faa85c0d4acfbc2277287d618f5f9dce4a6e1653979a7bcd9de33b79061e30a4c775f0ff12d7ef630c6c363b39cb8ff3dafe3d1b24c54b3e7b0edea6d5c3567f0a6e1857d1492694cde893298587431eced2adf8f7926a4b85c0dfa24ced494d82ae79427526515c93294b5ca8d86d9e13e3c4c8954cadea0b8486f50877c89d7a689e992b390874c03a36cf0cb9cfc4b328ce7bb399ebd1bc72422860268dfb0e38e74e893d8812c7b8d9c266aa45ca8a4167cfc7926e9cc11cfbf5d3df247cc8470e77e88cbbd4f221b3f243be66cf62021725)
(br 113
(pk 7 16 0xa8bcced14c1e7bab93e140a0449273a664493b96729e13fc52b3a3ced225bbbc5967bf2c4457a293de1e5451fce3d80a957a43dda531da2b558f89241fe62f5674fe7afc43914ee5ea0f6344456357522555a0d5)
(br 95
(pk 8 24 0x3a405b28faddda6a47f0b7a3b7e9d2ad0e6991da04768cad57a2f4a2385daef9a5f89346c8a3c655e8bd568b82ea464a248ba4c94997c09abd9c7f96992a36117d79aabe422e7445fd9ebc8dabde617773a664133ba92fc09670b8ee463c3a7867ef8b24ad5ebd8bd4787d9e9a82b124d563d99df132421db19f4e9e6049aa5df4a350870b2958a2556f8b5a72bf1d74939510b80a6dcab391eca5e8bd276b7d4651bb7a3389471dbc8f8e7c9cf325955e443be611270872cebf9695a5ffc809a2a72b85894a5e7de64ace7f87f896642191291fe79eb8e8e6d31c93a645107c5962ad2ceca11173bfe405dc59fcc4b1e79852171f054dc9a51aace59c0be4c9cf13af5c63b97e47bdd9c174958a95f108bbd4962bf994b4b3d59bdcf9f)
(br 104
(pk 8 29 0x17d672b801c4d32f1ac5129f7b4ecd3ce9c6b971eeac493fc4af30f63a785a0f22f1a25563da493ff225c93bd3e113fcbe4377162a7729b192b2fb7a2509f48ce4324ab4778f08bbf3c4fc7d297e4e52ac40825910ffb3b241bd297d9e2579f9dee7eb11d3dd16845dede495b3c69bcfd7e57e12193ead010225344a7dec9eb397d9eee272ffe47c5d3efce93fc4ac047c1f9f729bdc939e3cabcf55f504d92091172e73bb8d459124e5f3a7cce7435583f4a252768955c7907a5c64d45842dc8f391e4a09a3c00e530d0891af3f2cb8960638ead0e72695e674da61127326c5ad7c8618f6bcf9df569909ef347bb94e9da25e699b396e87f4a5588114859c2277ee3)
(br 77
(pk 9 26 0x6712ced08af14d4b194858a233ef7aa2c79d2e7b1089d379bd7d088bac46984658dcac9f15be2e5d3628d396ec9a508938082599ce5f254a8ab17a8096fde9f1447ce94558828961752b27e4493247c439f27c4896fde9f0fdf9cb8884b16bf144b38b8089ce18a3aa525156b3fd3da29de267d9908f39c2faee33c88b91e2de10e3d929de23620d322117bc92ce45efbf0997b3bd46e7758b9712c2ff253a64d5e69277d29c2bf027793962223e1a538b1b74fb7a13a56f8e7b72ff49f6f21fce478b84e7def58a947c10eb13da923dd21f250747f243392625dec8877d4ef110f7de2b5dc56e4aadeb1e47cc9ce74f08724cc73fc0e993d56c5b1e559998e7684392426b12f926af12d4794651d4f813e759d1b1c71e6123f0e444939c8b52fc46c4b111251943eb17993843844123bd9c618f09e79627b2563a8f6f55a59c4a04e1397e94bccf8f48e3db8c20d276f2265a8dd34ab299f27c95ab499250941ffd3e76273a9efce10ddca4ac7c0d8bde2c67d04148f05098ffef1384b1fa538895b8415bd3b54a2885c4e6a138874794acf58ab5f23db8ebd)
(pk 6 20 0x67d394ca749aa2635dcd5544bab91b8794e559b96871af3263b59209a4cccfaa4fb320bf1a24c3a64974519b25128674a6494e90baaa7d12c9f3)))))))))
(br 62
(br 222
(br 140
(pk 8 23 0x1677789359dde0b444de8b8cf9e3fc86a8b0e678d6e43b5b66925f6793fe6de26f4676c67c9e1c3c82e3fd517d2729ca44c2ba4a1bb9f4671d343d2d6f5f276b0eef1fea893e2e4a7a788acc27cf3630f29da6ced43d1b308e4de6c3ad826cf7789d874ac820bd9c4f32022f894973b4ae49a9c258852d05096921b8e4fccef99219df871fef9266a25b01bf13e5993cab9909ec2c3ef1143c4ac0f31a1ecb91e24f3b1a65cfaf1c25c3d8708d9bd4efc87cf2d86717087f785cb621cfbf09825b0f9e217c85fcccf8d80c78cf653e8b69b43d4872fe78977a5d49195bc363baee588f24305fcc370896d62672c55a3bfc8276701c91e9f78971855cdeef276795abd)
(br 113
(pk 7 23 0x126ed174eddd8d43c9746d2d39e94bd1aa4bc6365f3c8f096aef30517a9aaa8070e7ee27e2f7df945eacc17f378d9fae2ccefee9a53d684b75beed752a09514d4bb9d7e57a7e5e87d49ee3bd9d2d0e6d744a3cc992ec6bc69a47e7afe64cf1dc5ccf99354b492b62d967f752a24934ed34d4bd3b57c299a4aab)
(br 77
(br 221
(pk 8 25 0x6f167e5d3e1f32a6cbe3313aacc39e76b9c6796d49ce0af31739e769b1a7d9c527f9de3fe3c6f45c9faddf2657797da92590eab771291e59c93e705a51bcb67799124b66f29643bdacf59d7a13c77a97dcca27578898f9e4fc745697af96f2cf3b128f7bab937ca6afc4aa483d4d574e2da95f34f5f93f354d924de24844df664f2f46f9955846bcf32da082d2f5ed55dc998e024eecea8904c29909317cf4ec9dd9c5f0a6380aae9c9d89f93d90ebfe712e4827b7b255146d2d528ebddf2624e097a99237673cf3d1e251304cd56e2644e09678f588f73b72605ece4913868270d38de30f94be4cac24792876bc490b9dd13562dcf79f02d3af18be43fd)
(pk 8 29 0x11e9b9a4ad39f82d709a984958cecf3297e093b96ace2fe7be26f352cf5eab287613e85c340d638b61f33a6c179a8f22f908852ec509d8b91643a2995242720beace3f4a450b92bd4b3828122aacc2f5329abe5e64ac14248fcf99e19ceace1cc97309667f924f36789875da16ecda8955644b38119329c7cd4c2e725625270e83e49d9cd5e60b4a13ea63ab3a24667dab235ee13d782c7897265c9cc9fe5c9f2e4ddee4695a77f8eb714c4c463f9427e4273f61c3c95a4ad6ef9544caa533e7d041764f98e4c046702a4bbccf99128cfef4fd9ec465679e6c28a8fbf04e8228b86e93f0f256bdaf932a955ec384c05deb3a6427cf351fe0abd))
(pk 8 23 0x16744bdd5e9691eaf773df3cf75b2342dcc8e6879246a5c9bb4399727324ba1ebd2258719cefe643ce13fd5628b66b6e8933e2e59d2635a2f920dc3a6705d240def4fadcca4422298f25325323e5392ef698e893b47facc468579a294ea4c964c4a2da18b70f5f15bbc8cf37256373495a52f889eaf12b34be2af12cad650ca71612219c9c275e8ef145ed280c41ba6579aa89ec441a5f90e89e6c6545023dc335f279daaa468921d030e8cc5dbc09b785f5a09e263fccaef634ce1d1cc1f990a5de3621985cb3b2af4f715c4ade043317aded41319c2e774c8097ac3e2d17a17af092de570deafceb72fc52ce9f0f8897a526ab7610ad1b8e97c6b920fc54cac404d6af4c337ca9f99e6145bf))))
(br 180
(pk 0 0 0x0)
(br 212
(br 166
(pk 7 23 0x2b1913631a6e1c97a8cd56022f8973e1ee14f14b4865712c6996cbc83d25632b1e78bc23cbb8467e61d76974fa882659ad8b8363ac64466f5709daab01748f8e3c32c5149c9b1e096b632ef9)
(br 183
(pk 5 21 0x12c675574bbb3d67ef4c95813e762568baee3e2f44c5efca5a1b8947592651dece49)
(br 53
(pk 9 30 0x748b9c3e6f559a8a216e15898461cf0f2007479861fa57c833ddc2c8a5a656484c06de2e104ffd3c899c13f67b788e991aab1d0b31d43c90e3e407f92b47c86ede23d3c5c7d863aa1e94e9649e647d307c7933d92035595a1f07e952b05c7db82582339740d5e00767a8747e2d2dc15c2aa28985f21f9b0747dc24adf2b167a3c9c77299a618d6dc4f13faf5289df29a0331d7a126ee5e8685e9384e670cf74c87f94d17a75d213b8433d28f82e6a9b85c791e132595109c5cbd5f03a3eb17779b3cbd4fca52519e4f3607e96ce16de65e22ee96f2131292b0a1375f73c1379aaac6c6c2c331ce70d3cebcb3f72875b0c39e674791e4a47cd04c679b23ae2f4082fe3068737b9264685c263a7a797b4eec935a32f0a6ede2378d8ae9624b12606bb93f11693a6c69e22d129dab123d78a78b973b89633dbbd333ce9975b19109fcc1384c4fddf3c398e985cade91940d270cfcad0dc2506af14d01bce5a0886a69bcd4ad5baf427f9012f)
(pk 9 27 0x8d0d3edb94a6a2844eaa8bc6870924bbbb2b0594a2a68e8f8cab72cbb84673512c7179a6aaae986c4d3095a4822c9b7f8452b08ad9b2b652ea6a28eaaa48958f9a659fd3c7d34c37f4c5c770f2bd2c42cc5c438cee11f07c9627e1425fca68e8e73b9a6ca3b8106fe6132f694558fc780e9ecf292d91770b08701aaa1ed724cd3798097af947978e8b4a510e19f89631d7a2f7746ded08984864ac932f44c0909e7894f68942e969b1b7a23e65d8f271924bdd2f5e66b44fd3f2fc13ae94b536c5a2dfeef6e27ec224916834f6af5348879227d304fce9ea8a5a10e57116bb9385b4fd03c27eee2497a269af3a5044d3d4af33cedfe114915c7dddd28db25e9d0e08d0f1e0f813dac9252e90456bb910f21f09bd312809af1f672ce1d3cb6b322257c89de68f4b404bdda3b824af4496c53f35592ef197cf396895da41524ac22aa25ec469be43e8952ae80c150f634a59f6725abdc3))))
(pk 9 28 0x4cfc4ac8a8718e69bd324a2b0e2ac748bb422168792afe4b1a529443877d46f6ed799e7737a45ce4fc9c52f53a42e75568a63cf8944ad74099e64ad97a72e91c97a4e437987555e62f49c1e4eda5b93249743cd9cb12f532042f832e09f3b159d1b2b4b1e91fe4901cf975665721bcc3c9cb792f17c8967689c8902196abe43ca282ea5162739b10ce74069f4fc4ad920233ae9b790dc4e256b32b9dc05cac4ef970897775a27ec49794236e89c3a44043719db185b55acced2babcab992b590eb38797cdd29594f692b5a6b46e61cee6711018f2e89c44ed0f2aa8ac6a1ef4d1b1073c2df266c6d695a0357be404cab3f99e6af4ac7757af4175297a27019978c5d1733c8a298e6527ced274c8092b3635b3cc949f35b744e0b91012ad28ff294963f0cf3148f349171d4c86e5f1ffae4336301bf19f925396d2b5273035dda4c774b5c978f7199f1b05af4d8724800e67db80c7f90c92c3b63385da24b27da44b3cc9668f72e3fc4b74df8b3b2f9867196c7d44ac438920971f9ec959c372573e4face3fc867696d1e339247900dcf33afc864e47fc84ac937092469ace3fc8af400ec4b1c392b2196d1f3ead012f))))
(br 52
(br 212
(pk 9 27 0x162f74d1d41cb18a969973dbd179edf2a884cc736cd79559a82d12aa225a5a4e4b4256984681a3b041357913cd8f3c175e2cf3c54be2752921c1319e2b951382af1a63ea8824738f87d373de6d8c511a60fd796ee8b475c721fad07d5ead2dea8ccded47241b8cb96e728c3b7ad2dc4d053475240924b1c6b4c924cc7b7068ea6a49aeded0ef62ce26c92f221bddae721b5d04060931d92bd1ad2f73c6791bf324bc26b4c32ef98f7d0f9d3dbe2ab13bd42c1fb7034cac1f9a47da624d90e4fcde5f5c9b25698a2bd2dda83a7b0b248fadc3abd351780f95965c7b0a24c51a7edaabe56374099adc974a0a49a98edb0189c09e4b9db6f90dc06bbed32afcf38f5797a252f9e6971717a49021487c88735d450b91ebd23f5d8622d08e8995510f264848438bdf2969e6cf7b51e037c996ce0274c5e82cde1359cbd1f2cfb647dd07d24be7b85e78975980d2607e6e4b07d1a17f842efa74ab53becb86eb933289dcac16965d9e4fcaf04ba14cf0fd888f27f3a5)
(br 156
(pk 8 24 0xb309bdb3ef723474e4a1c8dbbca7189f135d2a5d2e8ddc713374ca0a823a04ba72d9dec7b81db0e76d325eef63d0f27d04f6db43dbd248e8b93f36ce5153e5e91fae391331c34c0871822dd5a0071a6f890795965c1a5e9edb62e2f42f76e3c9b9841aa78264afd0e0147897bc7c67b262a255d36fda432fabcbd798bd969249c2af37b97ae7559270c8f1967c4ef312ae85cde8f97c924fc9667bcd32ef13896c3b1)
(br 126
(pk 6 22 0xb8a265550fa371ef6cc8ccc7739df9e7380e49246cba4c279699e67f7e1c8f3bd2ed70161cb3f39485d924fd0f24d2d249fe47b2587af2657c43d5d8764b3d1b738991b43)
(br 78
(pk 8 24 0x4b407e4f774c29b17adfebf61cad738e9bcdbd0d79fb105dece4d555f4a71f0edd0f25681a04bbca9210e649479d9ebc718e71f57cf854e3dfb0e1e73c4c87ececf4f8dc0f81db07c8b7e431784d94d724d048663893a703e2616a7601952eae98945c72ab5840bdd3a78a60383f667987c2e393c399e82af1b81f1310e7d942fd9b0e80eb934f9c705a1bace96d0e59b0ee52f10df6cba74c12ef4bca77993f19801c49b4cf8d9d5e3a6b937b226f45e112506f67158f)
(pk 9 28 0x30fd551858705513c720f1cc824f265b674de64cc6d124cfb55e2a33fbcf62a6bee46c7912920ba4c89554fd3ca5a20b0abdce8795ab933ce248dafd264bbd3c4a5296aa22f22093536789dde926974e61b9ad25265aa2574c380c86726a6546c6f2522469160bdcc39da82c27b567ce46e3c4c50ef709cc8c2252f15c8bcd86d16d8aabd3b3fc2a282b4d726cfef7988898e9abc4abe3dbf2b7fbbec44c8ed2cf5cd79941098bd3b618af7888271b1d38f3bd1a5f3bd26178d9cb449b3cd3e90e25d9e2e113ce5a4b3bd514901347d9abc7d3b27ef346c5edb12c8f9ff68b3efb10de26e71267625d66ae253b4992a332ccd7992f9492e8dbcc1f29d11db569c6570b0cef2a171b18f2d1cf0a9df9f1f7e544ab35c977b5f43e8f235565fb3ef46c24c6dedba7844e9867331367)))))
(br 126
(pk 6 18 0x45df5a5f3524ca8818db27af39facfc0275a9273f177b4355be908d9caf1869bd3ad5d34f2973b656f541cd39e6bb3cd49301a0e26c91943f4a256299381)
(br 178
(pk 7 23 0x20e59d89a2af09acd2d0ba0fe6b4d741a33a0abcc778c9f9ad9b719b1955f5da7b45c6f3a74a93a584d71abb4d8d555fca2d993bf1c774f236b33b4d3d0f545b624adfe4ba25a25ff6aff6561790ca66910ceab59826610877aaacab62c87cf5a673f1d325674a4afc24b34b412ba838cd1e2d692b09d297e599125)
(br 166
(pk 8 20 0x378af8ba730a29489ff395caaa712bb306ed8ece6b4d8c94551b84c2d1451f33843771f3d51017c8b394f2db32195d86148dc5e7489fd3910995dcf9e08d50bf84b2e13f3162de282d704809292d09d45cfc5527e168a76994f6c3b38cb96757a362e2561dac2af3c70b45cf4b50709865df264f49b1ad859ce1820f13b43e639b7ad3631dcf7c84cf658c1d511e459e9d072bbc6331296ed3)
(pk 9 27 0x2947d2d6b44a71c958041290db6a70ba51f5783eee5b2960ef3196dff9241da7906ce6dfb4417a78244a772d8f8bad31dcb70bb631e75e17c95a65a6ca72bb4b769e1c56995a6c7053605e09d394b70bb633cd944ace99c2f0bcb53fe90e67b287ab5798e0bb30bfde9ca72b556af4ac17a20bad8ef699d3864d610bcd1e94302ddcd24329985a24baad9eae326ccb6b4caf67e1d2268712d30a7e33b357b0da3e7ad0a893df263a7e9e33a6d2d59cb63e16cad3c7c90f85b163a724bca73da2ab0523e59f4e7865da23394f74cc75785d5177344b68664ba6d3325ed7ccf17b5c67579487d6617859b8fa7d3de792175a67b252213f4902f1b6b817d69df2456a0f0432e6db973c4933a5a2f966d8c7c7baf221b18fd281749c8707c9567eb1ba7083e6506825512d9ecc75bfc6f14959c74bc424b9c932f83f75673492bf4f17c107cce46f24880c46c7ee9eb3f12ba43992f4ff33ced31302e957479)))))))))))
(br 159
(br 141
(br 145
(pk 7 25 0xd613f3612481b1a6f5ffb317884323596439b789374f3b12224f28f322fb4ddcb360bc0d94775b1ff379840c731ee55d4ddf25bef26c7246a8d74b049b7d76d93833030ecc717c123d05b6041ccd68dba52d64864937c445fc0cbdae9ada27f00f4b1aa806e5f29b807de11272dcdfe996fa3c449f287301432dc0643069c96cd9e5af)
(pk 9 27 0xbdb1ef0c97d144b17c0442e5ba6f219edea0545a5bfeb71d8f6cf36b0e34a01273bc5616fbefc0ae5090ea50689c2b25ebc2ef7adacd6eaf0cbd554d33936488864510da56423deaf5d3910cd22798e2ce34ed5b8501784e4f3bf455d4b8bfefc871677e22ba0ad1572fcd2370d6d235bb1b6c09aefb10ea2de08b7cd35fe4537951222b321c46a864dd8cbd3925c69d084fd66aed737b87040c85286097a22b61059379f8a2aa40f62db31a672218ac80710c4464ae4b89a497e1addd046fa1af592aa15b7abf47987de0c75e97f8736f49777adb09769408ee77ada3eccef5f1c75fd9c4b397f126201c3ff2b70bec2b67b0ed2e516ee9dd5c2db4d537d9301993e6348d245cadb3267632b56e34c069277c526e5d5b588aff22785601e8a5eadc2ff576115f1a038220fcae925e63f81454b51e64c07671df144f7297a963019dab72b8506b56acd5de6fb4b51e034b8b664d7ce4bc30d5c49ad80abd6488a4dd3fb3cbeb3aa2f3096bab747974b6feb137aaa445719b08c20413b38b6abe63593bec493796dff59d92e18b6623ecec9bf399b))
(br 125
(br 123
(pk 7 22 0x1b6557fbcad16173bac4c719d754b162ef168f41c675d0bb582d864e179640d798b70a5b72615c5cc9af92144768bd9cdba10c359ddb7f55f4093fbe7726aa63ae649478668d67913cc087f838ced8fcf3d926c6fd0971b544230f1865a67cc86bf3c93cc5db2b3afc06f9bfefa2c7fc0d9146c4216d938eeeda1985d1b6491b469b4c29b926b3dd7f)
(br 179
(pk 7 29 0x358fe8d4d0ac7117bfbfe3df7aea8495893b13cd84d601ff42379cd634c929930ed9f7e46b3323f940923751571fd3f0469146fe9515dcedafb15c577f59d747f2f32bfef9aaa58bd273e8cc3343d1a1595db62a2c5b5f0fac9614d779172807be25f2f42c9e10fe51714db0b24c673589c084483d63138cd673f85f7355bf)
(br 175
(pk 7 18 0x87b68cc0f10b1be3bb5f10ac9b8b412c0f3e4effba7685164b3937c6c7afcbd35887ac4ed44d98778612d7e72af4d7dfe5d7b0d3618a2cd1a87af90f0dac376dd26f3a58c660a577c44f71973077669a7293c129636078a2f8be3fd0cc34f9052a59ae81)
(br 186
(pk 8 24 0x35dce4d7cae6c693f2750be98d7d0ec66cf46dfc7f6102449911303cb5928c38f309f5ac13323bfd833af6c4be1104a49cefa2577a85628b671b63fab4d62f3d98533f4bd16fd4763aa11e57b807bed628b92003bbfdf2b17a97dde545e910b19ecf1c12b384f9c2e25096ddea8da3cda3377becbe9945468095b02455866f3fbbb643b7b5925f7d0573c944913124bd3084e5a64b6359c116b67a37ce116d097c69fddee73ba288d0961876f5098959f1e099dcda2791a331ac4abe33daec41361132d6f6f784b11b387f88ace8da8495b25246ff7b305d86224fc8f6b6d8bc70dba3ca97c4a670a02a657a47d9d625f12b64bfc4e4981)
(pk 9 31 0x10f0bc2ac5ef6ec359c92777c4bc9f4876897daaa8a364b98b428cadae007728fede4234b35bfe4d35f78cc23f1c0b732680f15fe252c3b193c9277349b6ed224def5e4c67f45b9fc88ac0ac5e3322b134e6ef7c76198e76b280bdfca08793fe9b573228d8cdca63b30475c9f846f26db09124aa549c33ca913f97a05b9f3cdc19a6857c4630ad90ef8e9908d5139557373bebf97ac0fc680ac8a6b9cbd9ba34be164567f234daf513a365b18c2abe25b2adb35867e73f9ce5ed730ae69a31863c32dd351ae5233705baca65d37e9ce8d220ace25b3bbd54b139a65563a64e75ea4c6b749ed62ff8bc3764acf14c959d34bd24cca2702bf068ef59eaa2a96f54c9dcef6b1ac557a969f7b6c2e93669946dbd74ac4775f0ad9cda6492851843fafdde2f19acd9df71e1547848c20459d9f9c49338b3d577f8ce994ddce777affc25453596d1a3fbbd14da46bed4b7a8ce6b2d9dd26358efde4e2d9fc2edb52c4b04b7a8f58b25670dc677fc044e2bf42a0524f9c972f89e332b8244e8abdf9)))))
(br 101
(br 123
(pk 6 15 0xe50d6da0903d7e2c562e2cfeba6b1108b697ab8bf7088856ae27b985e569a617d56b8091a03)
(br 140
(pk 6 19 0x3d984642fcc4477ba64d9cf38a3588b3c26fe09865937e15eceb34999ff637ecefb5d6d378b3be8cbfe3392e774537c78a8ab95526bd33d6c221ff6747bcc94b32ccb35fede255f)
(br 176
(pk 7 18 0x7d30bfe30d2b3c4556ccaafae4729741089dabe2dbeaa8351a00d59b8de7df34988f2f40d9c31b75ff3d933f3f4949932e25aec69da99327f558dea0a865f7fc2cbd59c64df4ec975cc2b3913c19facf2d97a57f7)
(br 77
(pk 8 22 0x1d8c3259f798567ea51670e5f2f4c71059327a3c43159b45b326de498939e01fb0068a010b5eef2f4265f02f7c2b490878805bebfc15a1bb894c6834052e06a0afd730b1fb8c20d016d991e2131921871651a65993fdb37a93221e4490cfc9961dd78c2044ddad63ca1c423371aee92df959c371ac1bca128121f780606f29b187611db2cf744234c14582c9c5ccc76f8280ce3042262d0d15fd)
(pk 9 27 0x30bdc6497599dcb63dc1594973b417f6bcae59d5f7417f208abd6524497d359385b0d5780c6bfafb722bddc921b8342b649bc15df148a7724b85f20a5925dee5724c32bd02be4f98a8631a2ce4c725d7c329c5dfe0d0dc4e159cae810325b0b422ce49fd2522835fdf88c6ba27126286e139f280d057e2dabd6f7df6201ddc4a6f0d357397e95efb2fafd3b3b592fbd792d32bc87e437c50e6e39be7f8b6e31dc6410b5e34591658c0a0435a49f2e5fa5e89d0406bf389040630fd45015fe24ceefa57158ed055d7c95fcad14ae97096fd6baa64bedf2b38e57bfca6f2b927ee11729f8710e24fccae119d67fa35fc41a5d22172f48f248dc49c39f56c24389ffb8444ffeacefb47a642e5e87952dea067a957defc997d12d3752c042e2b028d7f405675d2f48d01bbfdee15fc97e15b9089e7f49c4927e6d2bbed1e61052f4beb3bfe2c5e8bd21806590ad255e8f2f912e810b8d74b08df847d4187e97a443cbe405c89c0d2481a6f7daf0c68d08dd7c9c816b59f1c561157057fc59eefb5687db)))))
(br 93
(br 145
(pk 8 27 0x1741d70cacab9db28f77fb44936b7c4d9db0c71bdba9621e2eaa8f0c833f17f1b4ff321f305ad6e51084fe04d73f864d601abd75a5877d9dd4b0f2b77c80bd83fb5aa98d97de36569916f425cddf6a17c84e6b152db6cb13c560ac8d38c1598cfeb9871eff044c7deb12dcff5418cee713fb5a64055efb9971ce44ca2aa58ceeff235f2ef0180a64e357847e334aa39e6e25ae9370da3c3250896ce59f6419af23e64d6969c483a695f6e6b6884e634c01c28ab0e3ce65696be46baf778d6929970119532e442b34d99927022fe2bceaa6d7d9542ad65d222580ddfe15824949bf10ca3c4ce73f865f6b36d809ac31efa3dc86bb98b)
(pk 9 28 0x42c580acebf55df13c16632bb44777f2cc07a477ef15dcadc2b43cde15fbc2ca9bf146f8291f15439c633f5c5ece2a6f89bdc973dbed0f9ac386b223244cd614632a8145d5d730691aef4c9c8598b4574ff7d1450b937c2b5413e619d1016de7dd09648d6f92fe677d70273575780c4f8292550adb6deac50497157b8880cd6697784c051e3440db22a2c8ada7f272a9de142edf648ae2c945710a1e249388bbc7f819578384d92a53fa3cb3cd33fddaec202fe68ff70b1baf2ef011bd930293cf32a9a4d8a34c8a2c3b97f661915f305a4a0a3fec319292f8611f745c3774a96ef339a0e4fdeeef13f17222bc2d28140986697c986057e176b0d3722736c723b98c8ddf77f8562c248681a2e033e45a6f04df47b0ecf6100c4c06be4b39dc1a821b90a69c9c42b8a46c43ecfcc267723f7c8f3bb7ebf5c87844d2ef145f135a085234e42c2b2a54454af7735c54c2ef226cdd61c4ac4d9eda24c6b79d9bfeef23cee27ef9670f1e71e699659e146944e11568c201a8b91afe26d2dcabff38aedb3b80b0e22256b9fc54d0f1aac3ab))
(br 77
(br 197
(br 123
(pk 6 16 0x22b7fa49becec63b628ed5f5d7aa859e9d9c6fb3b98579372a87ea2b5859fa6f5dd328d8eec72cdd8c87e7a7615a3dfc778249096fc97)
(br 186
(pk 8 22 0x2df24ee0bd9c7f4b88410e262f6845efb40db6f3b3c73bf84fe8a1fa322de19cea149046ddbd5e19fbfde379125d7c35b7fea3d5e09508bdceb125395b798a6f95ff49330e4a41d7338962003fb79c17cf0951a06cbd4b9f47747f39bced267e5f05dcf34099445fbc84a5b37bcfc22f8bcb1176d178bd8e3bbc0c28ee1961acc265b248c2da6f02af98625012497a7197fc3d15caf5fb)
(br 200
(pk 8 24 0x1be5f7bb4532e6fef70994f3c324cda03df7fceb104e0bd43277979fc9b1e2cb7a046df71be3c4d14b838f7fdb3819b1a58c2592fb59bdaf12665450523ece5f41a52fc510bbebd4d6a594afe192de48b66147896642dbcd1e15f55ef552c9710b9c4a173280a94ce35becf64b85ace8f58bb94b579f4b36676304d3bdf2fe36f510a48141249a3d8615a942ea5a2885ea2d865fd5ebd)
(pk 9 27 0x2c8f1636f9e79e2d8bdc2be4b910d62f33f37c2c710ae1e5989a847bd79a53429077985616fe12cd683c51ee14086d0a773b19a42b637bc1677e6801c2b2ff25c2dbd73df9be44e36f44270c79e7deb2116d6d9954b7d96d8d0df226138dc9a842e0277bfb9c2fe8e572b388438cecf64ac4bd03c5bd38d14637aa5a635be449b7ec373a4cfa4a3dc964905a50b3cef765b7a76343d4b04163ce1fdfe7eb930ac51bf19cef73bd44a1e495812fc84de778505884ad3b197a3392b12c01c50f78967f8b6e76f876f7f2b30a0e6f3bc2bd4cf3b77a5ed88007bfdb2c45c16ef056b05afdecdb35ac42eee0ba51cf04d6ef667efb4b8d7f41bf28e3d2c04ab3bec0f24d072ce5e0ce1c9dbbfd2f586af3dbce62d158f1e091e47fd09dd3dca25b3b5b0b277b58b0ca95076344abe2cfcf1feabdca252facc152e41dbeaf0ca49103))))
(br 205
(pk 9 30 0xf78a4b444e51ef61e28278b6e1446e77f29da73b695a3ba3ced2d8b8a9f1778ec6ad22691bce7225e73b08bd709b48391b980bddb56498af88e7eb6e515395562bcadce4b9ca452c6615cc5bdc33ae85cc216b117f377bac5073092e776497a21c7093bb5f1115ce68f916037fd7534bef12dbe3ae69b926b71956e441621c9746803222741d43b60de45c54dc86ed1102eedb765b6c9730d2cb9a6810c64b8bd9afe1b40c8a612fd635d975cc491398736349bd591a7f65c13bcbd52dca019155806ed4530b85f6177b8089cd3175c759cee7782633af11939e6e5d365dc99ee49ba400e4b4d6db2495995621c4ca4dc92196480376307898b5793997378656c72f2625abb7186e65e4d26430edb76cafe386311b6e512085a2ac1946db92b2b431b2926371243d6336ace0074cb92b54cfced10f108d18edcd308db712aac935cf33f10f194dcc2ccfcee0b5675cc1917a349311b7668c930c3f6c88bc9b0927ca7789cee1725c95ac4438c2e5256b103f415159434780d5e8df5)
(pk 8 36 0x2c415236fc144f7de7390db488794d0358b84ad7fc4692cbd83db88400e0e452b20e2e3bc9722d677b4a9637cd256be39ecd6176340ddcef0072de949aeff52fd349dee4dc03651606e444e6bdb02dce227630f2db0365adebcb74d77b784eb7b9b94178c87913779fac4674ac42b99ddb7342e0e2bf0074b1b9cee0c97ae6d66dd283cd7b0c2c25a6e49218d6715cdb7ca358185058ec607562f48d00bd2779a1635937e3c9a9705c9e26e8d13ad85e85c639bb488d6b12e370c638a962792eb72f02fb88773166ac18c962c6be77f)))
(br 181
(br 161
(pk 3 4 0xe42b490565ec3)
(br 61
(pk 8 24 0x1fc1404e263bd5be5761db661ead84ee6d92d31afece1c4b3aacca9bfd5885eee275f96dbe0a57b73bd74ee8635e8c2035e2bfe9f7cd74de5759cbdcb049b09c5f26fbcf2d67e6f2bfb87997a765ea096e5a925d36f9db8611558236e935b93ffad16d80afcc72ceae7be597f963568224d7a0aee9c4b3c316704fb96fa2ba32b14439aacbfd879b96e80732d933eb0e5b2ff1387ffb5641493ecdcbd5d24d86bf31c3c74979dcbfc3761cb649201c265eabc04656610bcc66b5d4b1aaf9580422bf7b9784cbd2d9dd2d75e55e3b19fc9f82d1780abfeb9)
(pk 9 25 0x2a21952b50a6eff9c75d6d8d2d65e3ec1cb26e6bb77b96c2aa8aeb797fdde9259dec6b58939d27d9b815abbd5deffa6e3197b7c6d9785774ba6981ad26dbcffdcb6154922778d6feba041524d5d7a3459e9332c96fcae807d996332e2b8e61ffe61e01f51fcaf56c21dc92178ac8bfeb12565e96c23ee1e5f202e43e85673372b913498403d325e9b7748d7aaac05f2862d8a96e5e9d8fe636584204b1db26ed665b4845c9beb3984dfeef50bcb3fc86df8264dd0f3183504f9c0f572f138dab3df85428aed21acd27f2f1a6174b1add6cc37cc6c250df90b2b4b1a0ea547b2c69b6c4e3b48dd054d287e18718965fb82f3fafd926b5d0bece9365810ec65e0231d58fe22e45d0a900ee5687e197434ee5b572ff049cb39a5abd1932db3d4aab6116ebc2bc3ceef767357aacedc696659e369631acc611ba5ea3c4af51aebd96de16e557a05135faad755edb391cb59850cb391157fc12b3255d4ed96656d956fe4788b68c647b081bf647893256f0656c22114dc8d6b4cbe574674308b91ad1e0461af1c9ad1e4e35c1fae3)))
(pk 0 0 0x0)))))))
(br 153
(br 166
(pk 9 34 0x9a32f30a84bf70199d8a92c3b19ef934f5f6946ce41f3cf90eca41aeff7c442b125a3ecec91702fe5a5f67ba6a9df3ff0aa5d54f9c333f0e115b3fe2286551f129bd02ca9da254d25cd8424db243b2a8f77ff3967639acab0415b3a9c86e706a6c66639acb1f90abe43ed23b5f2e7648ccd30ae7aaa0b0d2483a6b7daeac6089260f6e769ce34c14d0b3a738eb8cd70e8b7bfc4e576272b4d2f90d6e7ff935c1bbf8c9b4e60bf961dcedb47b5a432c7d45f2a6b41520b290b87c936b8ac737cfcb7492b1fb8760800fce1d93797127e7fe34526a8d6f725c4a4341330e38b10c59b934ed4d8ab9c86fb555b96cb3a4a27bc7c73bff979b0ad736b4176ea737d49ee935632ddda050b7d9753a7676b5d7c31a0ff11242ccd04d74d8690c20e4b9a7bdee9b98c42f50cb8630b5625b3e22c16ef0a41decb1db9a0636c8bd554227416f60bd69ee3c907cf5cc1a8a6b167f76505a2d882da432a99a148caafc8d704dfc336cb6c3167cf9c7cfb9ff198b0342a6b0cf9e721a4d78be150b80df10ad127b0ad3bbd510f92e4d9adb6dc9b8a253bd0dcad86538682e6baa33ab)
(br 123
(pk 7 29 0x1e7374f2f932b9456f631777aa27b72b137177788a6b77b958b1519feda2da4de1b6cfafe498eda729c4532e49b1a4977cec973a4941aa5219c9c6337c4178c134b0dda2a4344b95b672333fd5)
(br 161
(pk 8 23 0x20a966b2dfbd12691a63492d5e9b5286959c5cf6b735b4442741712cda5b74b3a50b7754a6677f9ac4a7b0b4e563372d78bad6a5739ce3b35cbc69c3c2567a95ce73a5da27b090cb66c312d4ab2e52a3cd23592dce0b4b2e0959c4a2f52248963226ee86469b79293d8974b190fb3df65de659478243b2cecee724a6d86893482d2cbf78b05bbcef52199a3bd9eaf19a6c5be3a0eff8a77941ee719d129b975cb4ae4f54355)
(br 169
(br 135
(pk 9 31 0xcf29cd1eeff738a737dccfe6e3de43965dad03c47bb7552f4e87b359d634bd72eb9b8c2f4ed9c059df32ae67ee7ce6037c875ce9bb91c6d74b18a2d6bbfdcb80d735bbe5621d9a54aa5fda9c2f4e9ece73d97a667e928380d7358b5b790ba9fe2ef1b66844fa87addce1d80df2d6a558bbc2e1d6d47b975cd4e970f6fb3a1dcfe566792edf2cee7fa52d79bebd12efab635b6c45ad73bbccfd13485a0d3fa5115e3ae3864e492d101a97ecfb145ef104c84f9170796dd5178686ff2fb2487ad9cbe78efcfdf049a4cfb3a3e6c479aed659dfc95db8d72c66bb29af4b2ce2e6fd631134bbc878ab2667b5e6864d7d2e344d659ceffb7b54cfdc76c95fb6634bf58c6b7195e422f17dfc4bb9018683b60795f8b79c7d8359378cb6e7d68e6aa91af6724bbd325b358757a8f0c87fabfece7a50ebb8a9f7f2b7c3)
(pk 9 30 0xb633dac7295a9cfe19114790ce312aaf7b0c3b70cbc3b73936ef7c897d492d71d1cfd15e87fd24db8ca7b59df44ae777892e7e2df7abecbf29fd75861aee8d6be5b3292b3a0e9c712d671792b61dd1ff97144b2e56b49222b1db0eb8c06f90647266bb730322b1eaf691a4f617249ac0f12efa99445deb17c80c542735cc761caf6dfcad195a58c16b7932bbc4406f958ae6d6f7fa095f6e000ed7756e77fb926e2e33dadfc9204af419eb52c6b7225cce57cab7329c92cef30c4bf7f23b40cba2fb5adc927274df699b2dc6bb5af9c98df18e61e7f17fbc775e8ef5b59b1a097d41e71a3d2e57928665e2dbe8e60ca94fa4473def538cbd0eca973e734a91621b33f07b3acf227f4b1ebbe42d7317488b9c78b9b088580f0466e966505f79362594438ebd3d868be6564d88bbc5134bbfc16be263a9c1ad1295ef5a5cc3980c55078ec0d05ddb7089794afb59dde6b9285b5a8796e3b08d7b9d4cd))
(pk 9 36 0x15b38959e493f857fd824d769fd731443f4af896e1a1534cdf259f56c49332ea90a6dc540dca5d19978a4ffea0de24092d674d1ba7f7fc3f4a41719b4b65d0b92e6552db6e562f251456222b980ca42b160af068b8441a32bbb6ef8ef534c1209935e8f127673a13980d73198a22f3d87febd5caf894cdc6989602eba75ff0fd29b4b6db52c44a4b7158d3018b0c63afe892dc975c2cff45cd21671735927ebb41b5459da22dc8d2a5209c8b5e8167574972d954bf0c6b478a93f6b9fcbd61fba6c9bbe995ad1371c7f53b05c3efec368c1449ec4b37e6b940eecc586bba8381e1ca4fdc82719efb69a167b287e552ebdea740652b9a6f9c52db924ca6b29fd586160b45ed2c0ec4a9b8bbe98c0d330cf57e4095f6721372a0b5a17a50b05b597a74ed1a62887cda037c96c5e0bddaf941c675897ad687c5633cbd4a6d7c2c842caa12aff9fd742bdfed6aab955e6b44a180d23de19)))))
(br 156
(br 161
(pk 9 26 0x51f73705cb398c14599321894c3663bcf966271bda2d64f8f97a434902827d9814ecdc674fcd03f6659836ee8f19c3b8b4fb5b0e0a1dc7c9cbd258630bb84f934ca414258b068e8e2f8e33f284bc10b19c4a27a7f9c6f8b09f662ba48ce296f8e97cc34bcd3444af25de86648127cd116d62aa1e1c6b1080a6b2cd973261325e3c37aba4cd1611288f3585c6744b841762a47493e7ba1de6ed121ed17090dd8c1669aa94cc22cbf38766b913e9a0f8632b52e2c9bc112e699f75139f0e2f9c5488fc370b0e61af504e9c89ba245b2c59b9f28c60a1719d75c28789486973792672e5a08e21daa21a10cde1a2f4ea49cac04a959c510bb3d8d37b7c4ac3aa2d7169b8a79d3f07754492cee50bb7c5895513337ca8c7866d7254ec4f35c761d7212e1b9d5409c2273b51e3a34d96a62961af1da4fa183b57ab)
(br 169
(br 145
(pk 8 24 0x9974e4925ddbc9009752b25285b283672c5f3de5996f75ca72210d9de6b9842df77467e8b93e45c671a5776e3c47cf8ce7b2cec5b649258745cf5ee8597273456cf9de5417b24d5bb3cc233298ceb25b8e9289221db279d106910257ae25c7dd0439f62534135da42899c61db2ce06bc7bc9b139f94cb2e121d2c6b4dce16f8963deb3a095e55b2a10cee56ba0a567c4966923c844594f73bbcdb209748a9ce25b923dde4a82a17f)
(pk 9 23 0x174b10bd9a495d860cf748ba468868e20655726880df6d96bc78bb9e72c6b879c163df39cfbe74c31a79d7a0b95ca8e41abe0e8b7d834e7611555af08b9d057377be2b16078349faf08db8fff2339628f5cc2c17259a2442774113b2d2bd7a13c0de793f5ec2a40ed5a15a45ee75665cc72ad1c73a2cb98680d738ed84610682d3957926e700398e349d5bae7c21573abd0f47b7df6bd034a244672b8b786e9c32c696994e12598d0319e5424229f32bbdec01a1b485434cbd116b465ebcbb73385be8ff71be21b357b08afcf26ed22234c670b4b98fb09578aab4584b77be4a2a66b946615d251efb3bb254c7d88762a5d2aa550b42fa922ef2f45bd7ba486493264f2a9fdc826e77b17e64f32de3c441a47fd87786291dd7d54525794fb15b9e19fc4f8869a4ba7fb98b15a9ae526fc4baa4049faa33256f))
(br 141
(pk 6 35 0xbad252e547be9d1cd9c4eaaaf619fd62ab30be43eef3a4d68dac53719b0e969267b19357e61db648f891c5c9bc8f997da9d67296ffd5793f3bb2ced2b8ad5f619a492d79f)
(br 123
(pk 7 22 0x607641ecb82b9873389ed4e616db94635d6b5b9ec80ec20d387946b214b4fedbaa0efe3f4392eb586eb11446701b6cfff4080dfa9701dc1fa921c41b8d03492fb1080c0f11284e6eff72b1c4971561b95da35a194e6657)
(br 145
(br 119
(pk 5 21 0x101d62baba66b09fa2b9a2401e6ff4ece33958f3e1638b950bfe216d93f35f1)
(br 173
(pk 9 22 0x579ee5daf126085b58e5ae35b954e55c2b7e71a5ce8909c6baf019ec69f4825ff5d2112566fb3bb96871244b816b97ff9c72f399cffbde2094c95fb67f8e772b3d1104579dc7599c70bb866ede8ce34c71ce2726bc9cfce50235a84420909dd7fc94f30c60635f3965dc2128e2e5af390d94272e50b10bfeb4ca4d1dea79b3817bafe0ce26e9238f99eed2baa72bc5a844ad67f7fc9612a0b5c79aeb5e6e54c6a5c38f5dca2b666bd44412af8896695d729dae1678ef1f744a6f38177421259940dbb8e21deeb65924ad3ea5d2026b9381a16d6396cef189ea23b8ab65e359f6ebc258945424db448253e6925d67a2417f8f08f14ccddadc2dea6be3bc62cff5ceef8ea1da27fc972a199624b5dd21353d984ad16d81aebe380610cdd0c16a3c74cdd48b323c866e258421b3bb4407672e9077b29e702e213fe5ec8922a9b837b7108ce7f70c117443f1154a67e031c5e36cb9da2d61d8f9c4b3b90703479fd8d1568fb8d6df36fddc91)
(pk 8 38 0x6520f670ec5c26cf0b1956f8d6bfc6bb98bfddaf8e28bddc218f446527801c8fb72dc0cf705ecfae1c44b40c0333dbb6421aae1521118dee76b8557bfcb3abccc9f194c6223889e28adc67ad827b1ecd6de2e705fcb3152cbbecbb456734926d680c6739709da89e72af28661af88bbaeb39c76cbe22be3c3f4395ed67c4e39daa732be5be9b8769f8632a59c8acce5ff3f88458e4660d55588ce04076b724df1dc27182769edca0d0b0e2aa726692db3e20ab2663ab1a1ed762d3f9c6b9a9c9778d2d63548064a0ef3c9f27926b314d79c8930186885b6499a3943)))
(br 181
(pk 6 23 0x9bb7df2221f35836f8e339bbc6b10afc8367c2b9a4679bae810ed7893b61d0eab93f53fb9eecf0690d676da90c7deb7309fdcac339)
(br 101
(pk 6 18 0x3a658b6f9daf32ceae52252f486fec39255e59fba085d7bbcf6b38767d7320b0b1a492189463d77293f39)
(pk 9 35 0x579135b651e7b2492634c4ffcfdcbd3b5670845a9c4a70a19b679feb813a4de09af8b4bba205dd7f72e587c3b3eef09f359d1a68f57ae8e21da7cb1290cd2728afcb41f7524f944cbef1a575b6b397a05f10ec0c06c159a25de0233b8586db728c6e56bbf2082ad12406b24fc79c2dfd93de847b2b817fc4aca7ecdf4dc9759b587b3494858c69b21c7101cfa25755e2e2934af42ce90476e5cb0f9519606c3b0dca38803389124c4b7c575f634c05c373739c85392e9b9ed2d9f74bfeef5683b34ce46710b6c16fe291e6521322037dabd86ad4c8590f8f0b20e64a0216039b896158f37b3b126b4d87f62908e1d791f74b357bb8a7df7c34d07256f8b93a6110c92b38ad7f13abded0ef39ce5244e5f27d9c43a3b7785af4726bab49fbaf90ceb1fb1c716695786806028f2f444e4fe61186ca7f4f92b58874e2f89b2446300dff7b779842df2c5a72ad0cfa24f35c440a6cc85b2339150a0e4ac1697a47ba5b2a1643a249b90c4b7ba25482286bd10d2e1290deca8449c5edc9d30f08d2f89269b9ecca277fc42339fdb6b311391498ca209daf3e3e2900c095238bbd9e9b8855a24ca229af599c9bcaf224ffd8cee1b9cd))))))))
(br 154
(br 139
(pk 6 28 0x1ce4964a3d8627bc6479a455cb5e159b0ab26682792c24e912bbed320e93e5692b2d8364b01a9644fe276f39e1ce54efd3e8b59846c4039bbe554bd19dff455d)
(br 123
(pk 6 27 0x53863557cadccb5bac4562b7fe0776ea101b84eefe01e035c984e6fb77f9ad563ee94e9235eb42de9f5cd64997fd0b72b309f61a6d35e281b863316266af04837e9b)
(br 174
(br 155
(pk 8 23 0x2aaf1372a17c28effbf1d335c37b3cdc89af0f9d33cbd647fba5d9b0b27f0bf16183a7f6785178b23b1fc5ebbe9894af67be3adce7e3a6568cef55d523ffd2ec1e790d7baaf32851742bf82f0a568ce9b59042160ef50d83afab39dc4f5b8ee3b09a3d65369e5860dbe33e024eaea6d662fd91c27b34a7cca568ce498510abca20ecdddfe6389e9e46717ebd74561943e7b1a69f839bc432e80e7b52ce27f72e741d2a1973494b9704a038ad3cbe2c959836214d8ceba630775c35ff)
(pk 8 30 0x1c2743ad2495b95179fdca9b7c77c586330ac1ae7557b984aa25d96f18cc759fad248aaee598554666f4bcca9b069ffe8dfe7bb4b64aa25a6dca533e4dc59ee2a5d9b03165ae499da5b6caf4bab301b2494178600e7d7cde4cac3728ce251d678af382f3f97a3ad76197ee80fe2143a1295cf6339a5742856e7068bcffea0185a6e137deeb803c8401fce09588ce2ed993749bc6cf6496740778c16a9671129643b1908ce4aeddc274495b8295a0b421a5b58d93a16d741c0c6f4568fdd10965ffe8a700f2ca95cb6e739f924d2f72919aacf8e7fa256c97dad4f8ccbc0ac23dc0c34d6e1c1104596eca3894aa8e9a6bcba52036587dad30b0d57fe5565a0e497fd5e520d1d41bf))
(br 155
(pk 5 20 0x23d63ae24978ee49c312cdf2daf4bf753b35d26319fc3e6552c4e2a15bfebf)
(br 171
(br 143
(pk 7 27 0x71ebc7cb4e0e318752b34b0ef90e8cec3be4d34b1395d15e60d037dcb2bf7fcba6d60fbf8fe2ad757adc75f6c38257a19871b39297e6b5f2ce0d55611f2670d6555d670f855da037d490bdd7152fafd073fad8b380d07555895049853c9fe7c5b9ac12339243b672c497e9a4ba2cfaab3e257ff3f8d2bd187d7049acc2494faafb9bdbfcf)
(pk 9 29 0x5e52fe62824e293f0ec66a77735dceff8cece9902ace659ea76b48a1a2138cc2b3a919979157a35f9c24b37bc7893af056b76b5dfe2ce717894c7757e19c636ec54ddac339a4e8e7af9f0d2741a619c42b35f9c7aebfcbdcf99f35c665e76a9d246baa2f5fc490d633ba63bb53e248b2e6b5da3394a6f753e6b1f0ee78a2290a05e10671ff9557fc0ed66d62541dff2bf3ceeaab398c0e75efb35876f196592e701cf5c365935bc6eed94fbe5325784b5ace6ab1e0d75eba920f84a7d1eff9fd327fc95f20563bb382814ccb7057677fd4aab1b078d7b72f1c727f62093ae52ab77dc2fe816baa596c4a23f5d623376bdfe9fcbd7fc0c59cde87c169bd9f109934b3fb84e9acb735a7df20318cb2e9256e71d9676f5dfeb95aa9a40eb5fd57a0e1f72b7489cb2673ed8957febf2f924bd6195))
(pk 7 28 0x15fb06cded988497007db9378759f5a59f5c3b1ad962c6c6fe1ad67927709896f697dd32852e98526186554d9ed245bdb2947dd2ca7cca140b32f8e5db39fd13f2e51ac930ec2d670cba25329db3c4b557d77f964370d18d7e0dfb331b3774d69f0a0d0ddf233a24bfce31556343c934ed7efa1d8186b76cc9b5cf6f5329fc2b2c54d631afc7124da4661589dff))))))
(br 155
(br 174
(br 192
(pk 4 11 0x10728a4abca5375631397de7e74c2169b)
(br 169
(pk 8 27 0x41c740f13637d2b4763219a4db33bdd6e5f5cc3a698b2ad72b7b4f84b289ed610b04ce26141f6567198ef1bda38f9cbd20f8659bd8e3c6c9712ecf6495129d2e76f8d331ce15b431af67187e33e7d16607ab548699962917f454ad1d80c9fe5bbba90b2fab1984bd0eebcc9769be1d2bb2087e8e9da25adc2f121ce1136b4d25f7b894976d868d2619b36cee33b84cf34cb3fd065247b3fc1c52c2125ec4b3f9093652b6034327fb5a5c9b4f6c97dd)
(pk 8 33 0xe23ffd190f92e0fb912db25992a76cf066fc5493b39245e5e9b18a584be167df72ea5f4bd3a291d858757e8d9d8cbd39e73e8c683be33735cdf2aed0ebeb78c99fa706e1628a6e0754f9cf92832e1068a2f343034e455370ef0d9ac8bf2d833373a0c8ec5126ee49e09e1dadfe84f3a5f3ddd0a821e73a0d3497e3215c330b3cdf0e7e74a92874c2fe1de5c27d9ae97b1e1c8657744197f2d977e984512f45ec3d69ae6bdf97ac703432dbac8bec70275ae5cfa935981ae44f17e49bdc6e5e9d04c766ed9108ac2c86832c398e775391ec39dfcdcecf4dd4acd01db20c90819394ddcb8854a181a925e828a92f26e9fc32cc9447cf87c7fe72f56621618ec595fb982aa4f60a8efbe767de98421b27c56d962d3085836bcfa611ff5d665e8866c67)))
(br 180
(br 133
(pk 8 33 0xa1028becc17861b91e7213ba47c1cb103218133e33d67095a6695984c2c374578d12ba83e88bb077f02a7c26431c84bba5a1ef67f7ec125b0ed8761479dc290cbfdcfd4b1aff4c61849e5959ee6068190f347ecc994b3bddb459f3345679d871166e78630bdc5e30cb5c974158714593ed9c59c232ef82db50f2dbed86b7cf27df5672d8a263a64d241f3cf69db0c372e98c2d12fe32086154b5ba259e31be9c964644a61c784afee70b2a00c642cd133aebe9382ce32a730a59cff2f109399e381cf7dc90c28b4bfe2cd98e47f90fec318bda2698cf03403974c324e06b78260337c342d67f2348659e55137e2cafcd2a141df106838c572e119df4fe3e2e8ca3d67019957309bd512b72d8d21a05e718c0ae45b16ff9864ebd)
(pk 9 32 0x6d4ac375b9c4f938ac4b214bd3d8718a0ce880dea1a0061b7e7b3180a06d8d1234b78074b0e2f8938e399c1c7bf031633df10d344ce6c68f18cf9bf150b0fbebde232b1953f860675097a7b4ac2cddffd70270d5b97f3e060376734fc81b4b1f366958ef1e5e8926fd9c642f79ca93e05b686b95b780d0a033387cb3b47e8ec0686441c714b1837e279b0c642ae652fe4198a7710d7ab12849de30fbebffae5e0c62dff2d9a5f25e27b144377d37b85121f7f03414bf0538811c2fb1ea5bed4233ac4bd0b0f6384357a6395bae036b4d8c6562ac33fb642c197d24a9dce3b20f3e36be27b688c21a9fb10a6b90cbc4e2dc5228fdd0b98b01bbfc3ea73d8351476e4fb06e06162c6ec502a2ecbfea102868958123e0e04b0d7a0197a9323dc2fe449efc26d2dbd5f6cf33e0ef8df806e461cdc7c9f02d880fd9b))
(pk 7 22 0x6fb45863b976cea67c00edb0a60f7e158b3a9b993ee1b120f0f34454d70d6dd385375fcbabd1ddc8ce2f153865f68f01064dadb7b17851ec07ff033744b256b17fe9613b524bb0e7c2f25c2a6cb14919cbd0adff5ffc87c55a17972fdff1d27)))
(br 174
(pk 0 0 0x0)
(br 161
(br 141
(pk 8 32 0x1e67741d42021935ac4423389227f07c159c0c65e83563e0a35f0832d135b0e094fbbcb349e59defbe5043057a1c49bf0e18144c7566b27ec31d52c15c280727c1f279b5712c2f3484871a628a6e5fee10c99365fa8cb68a4893ae00f41e7698e5e8f72bd469b0d37be7a9a4ed77a3cbd5f8969b5b32dff5f1ac4e688170ba403c39a7c97019213b5d29f92eaeef61cbfab2da3d84824781fd1ab1dc97b3b0e41490c812bd099374fce559c43966b0d69275ea13b0869c35cc4b09b45eab6ae2b88429933966cbf744feb8cf5e2f97e1d8eefb905b9f82ef2f4babe72615fa90694927e9361d36d74499341e7694a3d2d7d992bf1d3b406ccbaad27ddeb661e3467d9af8c3024935afdd25e96d671904fcae464cbe15b3dc27227af6f)
(br 180
(br 140
(pk 8 25 0x1a57458be16b3521442c34bf9b26e0c8bf3f0c63e18c1916da0549aa84eba066ecfafc568b17e32da7daa95a6d692ced94789367510fb78a52e5d59f382c9bcd92e339d8c597e772167167695c6497598341774c724c2b5519cd32ccb3c119c1a56905261f55f526e5f7a9c40cace2c8972ba38b9d3ef67d86ede4d2568ad83b663cd8cba63effa84f69dc9d746731864c70ce0ac447999da5f12d2c9b59729686bf39ab)
(pk 9 22 0x59e6c86348a2318732fb7997743b32d75ea5687c698681b1277f97b4b0340d31d58cb0aeff3381736f93692431ad84b515590c97738d30788b219741d42c3824d644f3864865eafd3e25521d8d1e769997c16d7c4f59ccc922cabab1f9ba2495ac5f2ff8b52e6c41cce56accaba5a5c2dacc5a90cd8d7c8b6a42804522cab9b31c34cce0df5174cac2d962b05f39075582b19294dac4190b3fca3260a05826918c4ef5f9cd727818eac9d3f36bf30965ce20a21fa1d0726dd8c7155856e40a4f8e2058f9b7d9777f85754496b86b31c11371d8b279a5828d73e2afa46b77f93a6a83b67c795631df8ee6d191dc920ad0c0ca199d7f981e895d5b15c15c8250de733cb6a119cc23bf3a3cb259d9c4abf53a2165cd22d9ed941cae36459da140b54597274f8af04634f696a856f76964d9a504ae93106e99c1589e2da90a6e8b1dc7634b6aaafcbaae34e0783bcf59c651201ab16c1a699ce71c3))
(pk 8 20 0x2edd05b66138c8332d64bcd674907da418c9d076ba6eb334b661e1cfc9f1a2cd79da5d7abe59eb72b977443b348bd6730f3833f93e4d34b7fd3706ace2c1f358661f35abd59660279eea644a5f30ace194dc2d48f63126a3671678f16c197724d44838fdd0ee4b3c61dd6889e3a334b82da224ebf958654f2321f2f1754d8832c20bc3eaf56145c3379f33c291625bae56388ce141661618e269053cc2c340fababc762b877672761db0f9c5761b7ce974945719d581)))
(pk 9 34 0x67292c6ef6bfda1ee73095dcb86a6e722fefb85dfecbba2ea5dbf67218078851e56effba7724d5e1972b2ce49e65a6ccc51ef6121b03c39965dbecb0ca65925b1a62f708b2e1a06afdd199c4388676da3d81e96bbc6775e6af649c90ea91e4a142b0e277f8a200f723bdd8d84b2e1b8bee857f44e3918d37bf00c35cdb2ccaf93ed37b643739eede6d99cf757128cdca17d477fd7a80cef6f89187e38718597a6b5bc3e27019ac2bbaf518cbfc7169076faaa15a7c0c99c0699c6352d375d610b2acf9f5ff2cbd32ca9570c83beac5372ecf97c10b3bd9ea370b1a64acd65e8af23de767f543dce37cecae691a70719c97f77c77d3e81a24e4e90483f6ac2b9ef16b8eb948070a34cbfc06af32677adbcc59f5a7db0b39a7669778d6b0a3dde7101ae97a57f52e92ff25da70ac2f2ce1b47b245d2f588ce2d8dda2d7326c315f0e32619dfbc610cbf2fb2ff3032ae5d2d97993388ba325135c1a5761856924ddc2742e97b5c97611d59c19c35e86359b2c671da7184df7630335d962f0a53d7c117af39b0ebbd3615be4d253dd5f049823aed5dfa5d7d5f83275bc8f2bba5de64c92f3ab53)))))))))
(br 126
(br 143
(br 116
(pk 8 29 0x7772f06ed349b0f6344e09e45afbe76ae6b112e3a1a41aa08854926aeffe111385c15ca0959fac3a41493305d9eb9856690575aafa80ab62c3a83ee410b23fd85d910559df6b93049adb6755466f78f0673b4a61c4fddd1ef50555678ec759d1373d1b0f85ace6ff59d6cf5b2371e272283935a4419b2feb7758bace4fcd6273b8ea0a8f5fb5dee170405f70b32a9ce7ebb3485fec5d87e0c7d9d19d061da25767f32824442c2777f73de3cc7089de6d2a9032450466d7729adb6aa6d9fd4ee50c8ef59a4f78f3b5870b23926e934742b01ae6ffaebd4beaa49b6466772dbad060ade2d8b62deaaaba490ec3b36288e2252a6265c9355eaac60d3b43b56f5d878977067be35f62db4954dee320e292e2a0365f5b0a3fa9a6b5)
(br 102
(pk 9 25 0xd7ccfe24aedda2b9d4187dde176a6d49c490908853bc0ab714f8bad7e2706814367187dde690ac3b9a1766934ef9bbcd2830faf83b16092bb3be62f298cd068e3ad244c38d5d877b8aaea6475342dbef3053cfafec1d7cf7d764704eb8b621d9cc2b2b94cd776ab18a73b550b2ebec55347671a0cdf33772ed344eac6f943d142b5f9c67997814e87cae1d915343e15affbc2d06336f1bcb6036fc9a34dea1f8a5f851ab58451f5c475fe452e850687d67e47491ed0872685d72b8ea5d2775e4bfc1a5dbf2386c457782114d05eb2fc7747759bce8064708bbdd29dcd2c8e9ad0512ebcaf8893a83eed2399445a774788d50f3b43eccfd0443b65bece6cf38e0c49dd8ea7b23be4fe836a4ee0ac57475f6d687dff0ac77275f97fa99063be0ddccd0cbb194d2f51befe698e537b8595d488ab6f38f)
(br 95
(pk 8 32 0x137045ff9bae59732a96eb3afd429acd21f138151eaa6bbf3adad0ba0c972b9ad25f2035280da53f80c4ec16ebdcb3ab965dfe5beb2ef95a6f05f19aa5825ad555dbe4652cbfebf138ce6b4344b3d670b8b2170a7bdd10e09c61f1255c0ade8f0de2eb641f52960cb3d380b5dd1b2fa9cfeb3a0face954be068e90ca70312facde9a2b1bd7e69e273fbdc3e5fea74135b642b2b96d67ef0b04349aa26bd9bd769d90fccef159aeb60697ed30567b779264b2ec444e49b7e3621a5c439b955c61375cfebf358568605e06a2d77856c6b657cd721f8a3c5feae799afbe837795ecef76a11086df5575f99c6d95da3cb6cf4ec69ae87dea573aef26b7d7eaa142ea70b5214be692bb0fa0deaef5f94a6b0e3b)
(br 186
(pk 9 32 0x350e9e6d4d6d7f75f91c0d80d0f18cd3349aed4c9ee49fb0884668ae3a9bef1b1a433fbc1e1d6bbecd63341e6912693870f9ee572f31c4703474f7357ef91798e34d5198568624e28930ed473f80d7e6ad2d689edf41e15a984e452f35e6a96b3bdfbc6af326fbaf8ed057785c2b10dab78f33f91ced61c3e716bc1394ee1d0b866d48e1f4998fb20ec580aee6941557285d15486aee7f3eece15a0f0796b7adee2feb2980dae38829fd873de851b82352afbdf8e83d852334f73b8769a496920926c3a85ea76a694e280b346682616fa3849773f9858e1a5256735991247c35a4a96b3f78ee4d6a27413b48eaa6b72b0e2f0fa2bbcc7d902b786bf62b6088a1ea89145f54ef4726ef9b6743e1d19ec88ea686451d160ce0322993594db282aa411f778598ee545523645cd57f1a67b7c4f3b5e9985670eca672a9830466949dcde6b41c786fe36e4cdf04fc697dbe1d8519fba76fb31a3c8244e7bdf86e6dfc8c2ad0bc7d06160f9d2194c8eefa7)
(pk 8 27 0x1357f84fe6ff92e330bece5ffb87c0696ced37bd54b13b5199245c3b21916954e067f7a52482a29bd672196c5f6b3a2d9ac92a66f98449225b77a0a0c932f5347528e94abb499177ac525ad7a8ef0677c11385f7e6fb1c821a24f5874ee0693cd4309c6b35510ba0f43cbf83b3a3c0a498eb78c6eba9dff528755143f0e1702c7afbe38bd4446abfdd795f1dcde35e6a4cc710c8937bcd7a73bece26fc4bca71131f7d1e355b0ebbd7c9e7785c565b8b3acef9a77521e7f4a69413a53ee351d3cd1d32e16331dea6f3303)))))
(br 140
(br 165
(br 166
(pk 8 31 0x4e11b224e30dd2111c979e10f3e762af4c1093ac8c34e7dfbaa25f2482137be421cf68343c550d364bb5c21c388a42be547dd1b15dda7dad8981e7ee640996d5cd3dd2f3f05a477d8c9f627c31b642656f4d3c2722990e362259b68ef980e3ef792b8961bbbc1cf0c3202b111379864e1353c7b3ea85bd4f6270dd74e7e82652d80de7e026f7db7a3aa5a39432cfd24275f0eb72669e36c870e25836ef008cf98c7378df7592697a8cb048a372f8be28d38262dfd8516c70908988b53c977ed0c34b2a388f653913be5341b5d06a296df7e707)
(br 178
(pk 7 26 0x1c2b3aed5dad70a3c550f4ecc7aaf56c92b419da389ed2ef99a7932f3e117485f14c97dea8628b63caa2fb8fdd4ede32c1228b1cad98d610b68734b38e5fddc97ce36cbd4b682432290aed9e611141a69440339728caae8af553a983715fd3414d1c70cf369)
(pk 9 29 0x7b9ff2cebb9f55873790c92a5aa22584ca7568c22add21207b794075b0c9ed1ce3545c2ba36d1ce982429a385755dae0338fdc7b6f2a99e8ed3c768c9bce1d06d9276be348d2af2396ab615d36e99f676120aceaa70dd75e1842708a9da1352c512baadd6d9ff3fc23ed94d8752fa4d92c8cfd0c895110d6d678389587759cb79ef70cef2f4cf629ed9bc594b70cf77aae124b64e91961c86355b7a64576c412d5159ee82ffe098c9750cd3fbcb384c80e4b2b978acfd627beca0eff8645d22c211c36d8dc74bb8c21bad8ee8665027285956dd15b2bb4c9a864ebc305a14609d74b7ca0e1addb256768cd042619eb0a1bb84c341ef2d91ca72db64377c9a432768090c8ec29a15ceb773d80dd3acff2ed0e15eefc91c3fc4cb2e4cbf7d6b39a48d2d9f60432e257ff0543dea9e219619ff1675c109e02d3c03ee7592c8227909df6e75818690b34eff0093c069a692daaacfdff10ab416aa614ddb0efa5bdc425b7ab6d56e8dc8e65f308d544a7718ae7fa6ce385a1e35d0f5456439bc7ee70898ee8e458736c8ea8a1e02568d331d0752de9b659e99c32dbede6198f)))
(br 102
(pk 8 32 0x5b0ce8f67f98442ac43eba0109e44bbbadad6272a17abfeef110f8e5ef7438f2e13d7cbfc5bb8cd2bb7287df6cf4688d8b542c55bb018bf34f746b64b29911d7f82a3caefbdf0c226eff9856835deba087cbfc354ddf469c9afee1aefe35f6556d479e78602b588b797587d7ee5d5d142c346b548e389a5ea1598ed6032ff7b515de72b10b4d79f82d5f8966b8691aa58ee44d3c3e92238f36b2abfafdae61a3b4907edcab70518e7701117fc3f765d9868ebfd065d3fafd06f55d9de0f02b91fced8aa643ca626478ee8e46a29fd7e130f98e225f331a9c6f343ced52dde72559d956289e798891a9243c29ed75fd84c2d1e336f)
(br 95
(pk 8 28 0x6be3ee110535e09ef17c801c9737cebba6baf92482065df910d2e1a6bbde768d01a1733f0be5771b9728e27ce1b9c2279eb829fce326581f1e4c9670d1b2d8c3f996d7cc3a37ce4bb5085eefb53b0c0ade37afdf9551ee7729cb0fbc23443aad682f4cb2fb2e957d3ece042c022b43537c328b4427228b03c35f9d56a11158d6ceff9cfea03235079d60bbe1f0b2d5eeef553ba3db42cd95f3ac87b597c05eeaa577dafd6cb3d38146b5493390b6f9b1384487ac8442be5de5081803def0708f581a3e6d80c84eb59fec0bff2fc56096449cdf0fbfcd)
(br 81
(pk 9 27 0xaa57bb2ed846a2b25cbf9b3cf9c45ddae25d3626bb29cccbffb2ffcc2215920dd1a1840daeaa468ee442292576b44a38468adbc6a5773b5fdc357235035311a22bf022e60637c8b65a9a4ed3788df32b884a102fb7cd9c59dde892b9bdee5b0acd2bb6f2aa45e6fb0ddf3ff00d7efb729bdee33a6e0a468d4ef471172bdc0467056b59d57d47c8b606e76b62027ae46884ed22f5056350d10bedff3b4e6e9872d6309158a25eadb9b29ccc6ade0af7eb02fdffc445d615ebcd3ac27141326d1ca6337aa28f806cdef552702826be5b3b4866b98d36c308f395c0b6e611c4739fe6c9bd72b4da159c63fb79ae15ca331ef555c2206d455234be9d9fcb7ee4325c0de7721c857c4fe0325cbfdce9b278d62d868e275ed9bc45f235b709924e6fc3d58ed4e4035628de456a0aaaf8f78d2f35f82a99de4e0889d7e61810fa280c436389e11e722f782b56ebb666dd)
(pk 9 33 0xd01a766395d86d93b5eadb2f8c6e50b77f8563337c6d8233729d6dea14db64142dce8d0c7df7a8635720a8525ca3fa34de0326c5936570a1c61bce5501b94de9b858ada805f29b5cc6f6fbddfc6b55ff10b943ec318c9b037d8d60856710ce0def138d6b3b7cd3daec946ced61c03c862736a9c3ec379a980d6a57052195525de2205d68af36c3018594efc19c1085ced41ac32f9051a4db9c045bd425a6e7111b5457538a08cb5aa6e8dae6eb79ae80a3cb6f19cba349688efcda0d3b5390c61234d40c6df99b44ed7f92413119b571afac5fa708dd21817fafd390d76e346b97aa4dd88eb46a96e71c4afff1871283de37392ec6fb86b362c11b8d06986ea0cb6477390dbe145d5d8d6fd730b059bef31ade1c38774aa925f5d91c9b1f21a76b3c50232d472e9bfe6d4b6435313b902202c92b50f36a65f66ab38efbe639c9fd16e8591c15ee21a3586f1b65ce8fc6cd)))))
(br 136
(br 179
(pk 8 29 0x65138cb14de1f779ce715d8343beeeb0c6474dba3dccc76852e4709a0c660b03453b87c1a3aeb3faecb22137bfedb138ab666c9b0cd673ba38590cdedb138ab641aeb1d4d1597e0aa45f85aa0adb2db13ace520d155fa94321f5dbdc2d4244eb6b4d6618b4483e660bb38fe10a99a5d3dfca847b58b0f6c53ff02d53e6960f9139c4694f729a707eec7f8a4d75a18be8e8d26d4c0fe22bf7ca4d6e8a4527e70484c2c663c7f37da3e6c7713ece83019368e3095d8d4eea8ae5459ccf7caabe19097bb5d2fb9d351b4308645deb3a9b5)
(br 161
(pk 6 21 0x9aedbb41e468eb85ea338671f79a3cc72b8eff9352ca6e93238d58417a5298b7042737b583f670b)
(br 155
(pk 9 27 0x46edb3c6704b0c2e0a0d01a7f1c4f6bb0b82818cfae11beaa40b621f0e7e060d270b26c9df24ad42b98cad62c34dc32e773787dc2bb19c1526167b29ef001a4e6c1219718cd5ee4372b1c5fca4f56d8d4356ef9bf14a6fbc2e7b23d066a5f3b8b1a93c78e6c2c2e637dcb9a5c4bbfa5a8326ddd6721be2499a446a91edbcbe16e8148f8961de67762d5dbad6e4b839a24937a9fc3ebbef41e24d842e2718493f71d80ae721984bf74a5426513bd5c20b406bb3d8ce17239d061fe6fd26ef0cbbe39ec37478592b58b64ee0dc9c3f4a5f97c677fd4af34792e7723479d28674373a3c3e6f234e8a27b0b8d7ac7bb544badced94180cf8dd7f08d0341a3c77d4e72dbed0f5887dff19d871d47bd5ee2b29458c6e67f8611bceb38ec0a09824710bbfef30c05ba9dbd50deeef52543dbf87c51a863f939ecf8e747fef2e8511a65635388151c0be663eb816ecbb868f2e8c6f32da3c1687d07bdd12e119c4e163aa43b19)
(br 141
(pk 4 7 0x8f743ebb5f80c27197f)
(br 164
(pk 8 23 0x1a66d1a4db5550a8520f041dd9dca5f41b0c61da90d54742a448d2dbed36b9b0c16ec6f1113a0d671f1a8c98467a34b6aae5c4e193530b9cae826ff717d4838e932db9466b3b5a195ba240d05766ac6a0d551c7f1afb83a9b3ff39cfe62f899aaa9ef673ddbe6929fb0ee427f0921b0d1a39dac186a4686d9e1f222343b297bc11ad26f6c756e691509acfee7f195a0b0de6097dad8cacfec324d1b35a4f199da9961cee031a60a0c3adef3968508d33c8cda38de6f854cb3c26093b5e643239a8cdd1a8b)
(pk 9 35 0x15ff11a44d504ae209d72eb7e7218879db059e4ba24c7171135e75bb944117f711b8643199eec2aa1f20dfdd055ac1850f0f6792b58876330b656fc670ac7a9647b53e594b28d057047ff711068b1382e16e56d89d066bafd2942abde2342c3b29f9d3673b521bbeec055daa833a37e4bfa76795debee27a6cc739da89b6a2761b943f75de9317483bf9773c47bd5e6cf553a2f8b0f282330abb1cff34a7aa1a34c28377b584201edf7a879055bbbc4deb50710afd05ea76b79195ae66b235ded28e26ee876c339cabdc2b54f9bf2ec11d0d5caf8ae6477f5d7d8558bfe1acdfa9764e7b88bffde6b0ad287ce2151aec35fa3d9efb21b9ca825caf577aec2a91be09ef10b0d129d876158e99562176d8ee2d83b917aa38b7df2d09825b6fec0f67ace1e5121749834377c88df702474377ca0c15ef7e234588db72fdaee777bd474a8442ea44e7bc11491aa10ddb627bb355281846b9d8b54b0b2f955ccc719c4e157db590d62831c4f96af517ef73a4324cc719c5f4cbcc3c86e9dac42b18c65669478856ed6e541dd3dc0d36ef52b785f7f7c858bed4ca1aaebf90d1e5767b0ebf049134ac43e79e18ef762719))))))
(br 135
(br 155
(pk 9 25 0x4f0b748f72e440313c640a547cc3d19c8ba4ff517cbf37eecdf79b6bfc9b718228da8c2df2f889aac5de734a08855d021080675270080d76766f8ca8c6338c9711138febb3b449cc1e110e6f89a4ca4988e1edf2ff4ec6313bd45c12d74069b1c77c34bf0523444f543c063189c05deb991a5e374df2a113e393895850e3dfa35ea033a3e271461c5c97e0b5e578882a253b4c85c976c9abbcc2f501bf9ae3a8a9fdc6b611a74441b7615927b6efd75f00c84339d2ff0e98c43f799b05ce2d90ed9c3a91276d9a88932fbd85487a4d3b01ace6a0afb718bfc8d67bb11a0b6e830ff6363d7308c5c717c7418734ec59f84eb169f7ae83c23db5f5450f0f93cbaeb5fbd5675089cbf0ea4f3b5e5d57ace9b7f6f174443acf26cb92ec310aefcc6fa5449fd06eb30abc761fc178ddf91e45de116f0982215dcc3721963dbd78c8d2ce443992e2a8784d180deff584464b67aae95ae13287cee5faec888927a52fd67a123cef863bad859bb61f58b60975bfd7a9)
(br 164
(br 139
(pk 8 23 0x1187b0a1f5a63abf35a4828b94ce027f13c5b6b1f1ce8f88d1a83ba0a34e465918c8d6f254669908ae813ce72e8d060073b8cc4c01ba5a7ca5935aec8d098c85549464e055699eaa7f172e62c3bf602165d46c388afc4b3f8a9cad8fb18eeef2991ae3fd6d510c91a3677131f63e4e1713d069daf88dce13eaa0c66d40a9dc14fecf46a766bfa9b68caad42d515b13ce73a0553b46dd5db6dce46163af53fa92e9de3612c89ff5d35d1f33cd49c1f09af)
(br 153
(pk 8 24 0x8c54757c994eb6ffa6497448766ba9d546653911d0ed322599c71c577d0f177edad87067f6771fe69e39a88251b41e2fc3d763adf351329c54ee3aac8a759cf08395a70b34e8d245fd3828b6fe490ec746338e04ba2b361107ce4bc4f6e5dd20d215f85db6595d919b61709f7f9acfed6f38e70c41d48967719c751b7fc959c965ce2d911b6a5ace7056daa8762a6f83463393fb9d3b46d7e0952c3bb5e0519)
(pk 9 29 0x36d5e034cf273dadc2b545bbba71d33d36ae24f0c67ac89ea4db13d79f1d4fce82020860b6c20b8ff6be41c66c6d50aaee6ece8caf33ae66db49ad9f36b6570496e1b418e3b59bd13013f8044f4197cf6171d51bb38502a90f820dc72badaa55211860866db30d7805affb13d0602c3e180a021ab7e71bd80e25b3c262155e520d36aa7463ba1375576a5bd5ca2c9d46b1448ce832eda4bb041d523e2324cb20bd9cd29b8ceb10f974841225a0c6372d3977be7aa0f39fd7fff17f746b555b13863c3098c81ab761cf6d694fcab14d8b7765de7578157c9b3a17d189d48aeca33a0cfeb9afcd631b91368c2daff2b0dce3180a25066b19d7334a0885bea73faec58b61df3d8d4ec4f544b61311f3a365d89c933f86c66ae550cef90f6137dcac3af187f6696b83426db5f85b24ca56b7d37676a0ab9c2dbb864936f9c6ae3be1b52ec10ee8ece3561aae1c3b2cf4e15aeea4ba755e837a91)))
(br 173
(pk 9 38 0x7b1eece385bd76ce25aede3798365dad8d361b7a59d96fc959dfee778c320d94e63abcdc283c886f2283d5a099bd6f5d72b6495e48de1fdb04245ff5d2db6d6efb41d9eee2b84f49cd8c95b5f1ce3ff146256d2709ce739c55f7e25a08cef972b6c95ae985371115f504477ba8e9600815dfc3d19e7863dfc53719dff256e55d9a54b738b36e947ba100dfc696b556f8db33be2ff9b6529101864f6b4da506cf59cde5b0e3ea6b0b5d0a17882d0b7c852eaab586e0535eda369d9e7f636cd693e702c78aad6ca0534c3e089fd6c3e9dbed1ef35db78cc5f6b4d6a485943850d35917dac5b1f478db5b7daec135e6fb6d76c87e73cf0efc0b4b15fce555b799cee4c946046d9af9c56951a5f9e9e7ae889fd6e67c1529acd231a0d55be4e139bc3e13afbedbe31a8423747c97c7d12ba8318c45437e11692bea8cc1f2cead4b416b0e997db259ed941cb2f04234b08ad9f2fef535a9)
(br 179
(pk 9 33 0x46a6d42a5ae850d773035426b5ccc2a59c4ca8323408556b5f85db2d88da736d55bce72bfc884a722e52feec661588d161f13962216cac577b25641c7cad1793b9cee33790e3a55fed9bcb4e61936c8421c274ace7af58a3cadf8b648d7c87f89ca56dad31d3c716f20ae70aca54ad6e5b016c1effe2af47ac594e5e9602226b48d1112cad738a1f7b1e10e71845ec1c587b2b1112b718439ec085702136cd2ca5b951ff23795c9373a96776c8ef1fb7741f5d01b13c1f95624ac70bd9108885c6bb20e23b613d2ca5fc48388459997ddf93b46849a760daba0fc307f66ce7983e2fd3afdaddb2d80b3d6712bbaa5e4a32fcdea11dc88c67c6ec479e4ef24060d5535a27f8ca1e9c6f0aa59ac675cd06330ed4869dd552b92421cab072ae1846cef3f19f57bfcf6b1a3e7b04797553d92b41d8724be5646faf52a333fe211bb508c6b99ce529b41df1469943b2ed2c0633a2507ff0881a53754a275fbfefe1eee85f38ae91ef196c5113cca3353812e83fbcf2a33848ae603386edf2a5359fd43de13c9b058ea8564b4a2c5a4b833f62a8896dc654bfc334611e1a4c49e34339d8897727b9d5c0646b5)
(pk 8 25 0x6b57caa0cf3029900a4dded709936b61900d50ad28b75ef89773c2856331670cb6d928330d54db7c18d5e1e0cadabc13efb3c269925cc29b79864cc19d9d75bcf882eb81a6bfc79da82bdd0a61728c6158cddebb55528ae553ba70f99bf35786426894caa2050209d3b7cb6cf13a76158cc0c0b855d0b57a915caa046b36330eca4061f0b85bff7ef50eeb60bf359ca4c92daeebc2deb8f32b36a70a6fb95828560adbda9671f0ecaf6dd52a9487d365b01967bf7fc122e1d4bf011e4b7ff8142f69b95762db53266c95fc86324c042e6ad6b979c3485a53cc2f868d)))))
(br 139
(br 155
(br 121
(pk 8 22 0x41911d3b56e11f508cdc22bfc23744e2336cef08e5c8bdbecce756d6e7b0ddf2035cc5b722d8108dd13b8c22e5c23b677015cdf2728a51089cd297e0a722213bd4e4176c9e386e88d44236fc75f20cbfeeb3d884275f3b5ea3bc60d18749e7233809b34a8a3e6b816ef785b0a8fbbfce36cb95a35ea030552bbd733943cd5fcc6992273f8e9063eeb052d8ce19e95c254599d9064f3909c0dad20c39fa98ea46b9191478adc2b0887c737cbeca885139fc1533a97098e153a1d0339bb)
(br 115
(pk 8 27 0x7c7ba713cd267709836b98a4584272c9b71a97f43143a9b0223d908b7bc47e3ae8cf5c0f0038760e6a55e01e028908918688ce88dc942d7a522bf916e6ef2bc8d7345bb03987fb518caf2893f93c776c77fa31ecea4c1da2db8d48caf0810a4d1856b700f390b013f8466ca5734511d294421758284adcba35d2d30a4ddcc03ce17205a1223a06828eace4689e6a04116b4aad3ace574ba1a24d1a5d8aef010366ccf4572eef4ed188ce8dbbff51f1cba32852b7c7643a24636d9ea1a1d48cebe454464e13c51aad37f5b83b16eb17)
(pk 8 27 0x35ca5af6bf2b09bbd765db6ce6ba71e048f9125dd7a0795f58cd76366de311c183ac78ec3abb4d73b43e996caed1e2b99642619448774391f8b4bb47e1c8f8791eb39524c925f06b06769d455b2f6a76bf4501a44e4140bec2c025f3a653da3e00d7dea17d62f889c6eb5b896d90bdb2283abeeb5fa31705c748eec22110baecee8dd60238e86bc231ccfbd706c495ce1e9b1317d748fbca10ba95b23cf9286bd7514a4e97f89eb3ae6033941a94d5aeef0eced4dbf9f69e23931a551239e94d9dad74f12ea2bec8469e7251b3869e2b07b649374cec289c274a7399f7731ea45757e49999f9c9e1c3a8cf3a8cd45c3218d1470e8c9e212891567334f5cce49305ce864569c8ec223bc2110e3c20524d702f597e8cf53b489ae76b1a163d69af3617295bf3)))
(br 161
(br 141
(pk 6 18 0x6bb954b19c4e799c2ae04b3909753f2b4465b349c8f832696b3ff76d941a3ced09ebc5b7f29)
(br 185
(pk 6 15 0x1db5fcea5739389c5da9a57e8c32165781016b75e6a194795ccc46921551b59b1c28d0c7f5ff78cf4624b9e95c8af639183fca72ff9a427ef83)
(br 64
(pk 7 24 0xd713b1a7ebaa93f38a30b15bde73bbc078bed7499371f5cdb2721c9c694575531c03c2c1a359b19876528f14eb99274840b09ad86686b3b9d551e468de1778438c62fd9d368300f5b8e4583e8f9b82907c91cc4816e6338051aa13bc51a58aee70ba523da810dd469b35508bf28c98f1b22eb6a104bed67af1aed46ca345ace432b8e4723fde1cf390e94e79b7f)
(pk 9 25 0x3e3a31d4d6b66a23494789e6ba935fbc830968d0cae2347605a341d9c579b08f1ba04fcffe55783a35cc670489fc1807add1223d7056e113858242ee95523c8506e76a3549906ef395a82ec8e770b5552cb884c616eebf8471e5baf0121ee926168dc9ce16464946846bf0b8c66b3f91ab66a043a34913c46861af298f0605238f0ec15ab9f60bf9a3d5f6715c8cb73737f6309c74461223af4d84ed4aa920239518b118c8beb119a3414d6552bd18d58e8f1268d41829ac06e974b1466b7fd65c9b235fc24e6d4b733e4420b46a6cce59c4ebbde1482d1ad89cd724fcdde72a19fc21da61227eae0b8f3cc764191d9c47a335b0e1d9fc932db1b3737028ce860fcdf942e090eca4712b88c846b3641fca3cb102b577f388d7c27b3906ef2f8c6e45f1dbce9302d1d786b75fcb3a96170482bacd22ca4d42b1578c671cfe33aeffcaa59d18760698ca449d74688393a96ef2d8ea52dac659bd9de679))))
(br 164
(pk 9 37 0x16c1546492d8563357914485d4b08ee85fd403c4e2195139da0070696c9fac51233fc719592b1988ee8dbd72b8cacc7f52eeb47c05a8c4e177c40c2221eb60cba3a04bb7e7f0ae13f5ac5a8d8d126542b11868078ce6c11e59b8c608ed36f269329ec5152df617e5c4ec919d62895f8079feec13b6c57bb256175d4dc579b0f9adc93d60cbbaf4689aa0a47c44b6f53eebc9def27af9a96110b4af271dc3b5e2e0cd5462dc19fc635f5b9ad731ad7656ae61ed1afd0c5699a967f13833dd9a49343dea719e7360d19a0cb67f5bd52e80d7cbae7af6a39d19757c5f195896cba3311af41a6c1cd7463195a0d361da49740afc71a0e83018ceb12720eec21895cd6e6b3fb91a9ca333b88b21dbd3906b6d363a895d789dce8d767f16174ce6512b6d33daecae5975e53c5576c2849dd248ee24eeb5d0caa6ba31300c5c020b57e234dc567d88b4d6bbad2962fe62d3496f23ed6d7c2f4e5d21850b2a5aaa31d19c2a3e9b8c689355d00fdb1ec042eb9aab7901aea6ed216fcdfc289bd6dad82461d18bae6aa7faf2a9add9765f52448cac1a15b5a437a83ea48c5da4e6e5db9829f1dda6bce2a80d2403d732fabc3272bb6e8d)
(br 179
(pk 9 36 0x26e77bb57972f67554d84e924fd5d74b613c7326f8d1273b29107eff5796d1ebacff88778a4a5a9b4ef03c578fb3d3b5dc92769b8cca60f41954864fc4f4ef5a198b09cc91f7fd626b48abc047180dd59cbab652835f46a58766b0a4ae2bbd893718cc8615b3a0c2c832ce55f69d8cc83d55f477e084bea8bcd1ec8721b5a3e3915b15a750ac21fc7180716c5a96028c1554673ab9886b9aab03d871998ea59ad3b578528f88a32d806ea967b4e9adad063fb1679ced7c1cd37490ebce0bcf5da34bae7b70663a8d893bfc56857fdfc5f10d90ee5de6ba6be501ae65fdd9fd4289ef2985775e42b2f96ce21651abc46762beca3c3bce24c05f20074ec1ccaea5115f9d49e55bb276a5730691ea629f7a6c8616317ccc630ac189df2a3c1a831d31dde5321a6c662b8d0ed127fe1)
(br 190
(pk 8 33 0x8d3ecae37deed856ce5b7d8ccdb5716d7df37e15e506e324acdb1092b5d3299396734e6108dd3f2fc581583b7a657cdfb949593f138b8a1c549f6519fce837bb4dc5f8a93f5d858965372a84fef557b5a4aceffd733d4ceb102e0ba37c92b3a2d33b1e1da17fc321d27195896e119ee8570ee377b0551d9cfee73a6f45657faa844e1c36719d12f53fa84e8245c4950bfe276c84f5ab988c476989c2ea11c434bfbb084f8ef61713856d6a857f75bc85fafdb046e1592f89d123396db201ed6bd4eb2a6e9b419da1644bbaa34b5976dddea5)
(pk 9 26 0x84ba2a935baf35ae9095e2da887b510ef685b21cf2b854af5bbf0840cba1433a513c332de7339d499e3b0cc22b60d748e2158ef4a275f8154dcc5b8cd761bc20a815d538d79c2c06a5290ee0c156a49cd807bc5782812b85b47ba5b6576bf283c06ef5fa6d4c2b4f8f5eb3b9df16c85c8896bb5bb6c4e2f8d222ba62759c71af6f5c202197ddf82ebff904cfc09ec0c2c152fb4be4333db94fe2c4f7403361c45a64567f5066fc4ea62eab4ce0d37e15adbe4eec3bec327b52c4577ff17c4441d7db2b620ebf079c34b194094d670a9388793a96221b84e6db479c6d6aced9572d307522e5da4e5c6e72f4b5d364ace10e838454d5a0dde6db2bb64ad256a5be23854c88a6772715a32398db7b12db2b72b256267e59752c7771be5f6838af7f7424d78f605cbb5a1927e25aebe495b954b2b7d419ad8bd7d75ffb06e76607b8ed94daf26f6336c9ef8e5d3a8f5bbcab3a1e3657c59b24fd3b17fede683de30e63aa3d36e724908d2115a77e6513f0aecd910ab94eba545f59cccd715cf0a992af5f59cc3fabcdce5767a4c5d19d02efeffbd4be490cb0e26ce94efd4aba464377d5))))))
(br 141
(br 159
(pk 8 40 0x20c3315be4ba635db3c26bf12c12f89cbfbbc674100a5c72ca01b3f62d7db0e4701ac43bb95d2223a484f1b43068cf275d824268324df6f324836c220d0d19ca0d851e6e4166c729bb3845df6e057dfe638ce1b8b7768313cd20a2343db065769b6b1be575dadde99acb2137da36096179b0e838f10dda5da6c97145be8dbec06c39250647865d0debc693b5061398e32b3a3d5e72ef15a8d4202429fc933913cdc5)
(br 179
(pk 6 24 0x11b6e9c2c60355068769d8eb7d244ebf59c478316e24fec35d84576e15bbbc83aa6b3f80c03c6350a9c92771d437c8b71446148ac39b29)
(pk 9 29 0x29c7f0ed7faf11d0c3babe18ff12116b022b906ea48c318dfd26aa24abc89bafb47b0d67798491957c14dca54e13fc9d22db849827f1d0a228ec1ffc2490df2a770b5a0d5b8ce0131dd5889c155444cbde08a38342b0512db6f9779fefc5d7f06aa88416be44b1392b589957e1f358d305450c6d249b6dcaeff50ea0936b414e20935e6ee53a6b59d5eef5d0ac092e0c91415ae6b04be2f1a243b64b65ca3b756709afc93557f26514170e16c2c1b6d8405578131d55de0648832d6bf55837616d85e68959c517d87633a8eff94bbd4eb73bfd40c17e3aa38c62710b5cff14b6db06adc6351ceb7d56e80d127aadc03c42e52b9ae9e6c426113ace56910750f911253f59d5cb2e5bd2c49d74dcd71d4a784578a0848a0a763090cea30c52cb9954b4ddae04e5677fa96370c23892ae53db91db62d31c22c3195be5372cb896db0ee444b7c537474198ed76b54b6909ec44735a19a3a0d8b4a732135ab7388af86de4389a4068371cc72cb8cadf2e11840b6ee88f3613fa8013a896c2496d91c21a759d3663b5d86537e1d19a0888c2877612d76ed7782aaa3)))
(br 155
(pk 9 30 0x16e31aa27f34c4328977acd7c38ce7ad887f28ed8e9bf5d05b392e75ab4ee75b91fdf6b66b5ea8f19c7c1fbb528772aaf3ae10b826772739c86baf3f7d95a5b59ce586171d13b84360fb6c67391d7596dea270cae8b063af43ce337f0cbb72ebbce0a221df2b4ce4b897166fd0cb6667e4f03adb8e77339c58af2a75c22bcebea5fbd8b689155f8660caf5d0c9fc42c5b1e2cabc2c46c7d295e4dcd34796f7477190972a8670f4906b63bb8c5b1638f670a442dbf92b19ccaa114562738f976ee27b5c86e16185c4f14bf457d873dfae645f2a10197ed761d1afb0ca2db839a9407b8486c6b1c2bc87322f192e25c9e8a1f11cd65b6865bb9df6c71c70a8d322eb4572f7262bedd1a39c918e265beb465f509c441576e110e76136b4c76ba0f4561b482783d86d947a0c4497b3a30f95b98fc2398144644a9954a1f13afd142a265fc4b5a31dcefe23f50bef)
(pk 9 28 0x3e685de38856bb824dedcaf2c682d5d120596d5f051b5db49dfeade8ef5b5f09cd32e98ce561bfe63aedcaa832f5afc4e77dd0c8b74dc43f8ee13a44b7048387156db7a17d776d8712c154b6b432215fbbc4458b62fa0d3b9c8706f882711678beca2582bbc5aef28458e017b3b8eef4dc4f05b2e96f59e0be7544b7144b4b6bee5d6716c8ab19b265834795c18eae4f04e7c2c3e75b883719539d6f3b09fb28be2e29bd418c771a65f641b2add58d3b67a18be50e38f2f4ee41c7bf5d0bafe495c7e094e6ca197dabcb631d0dbd7c4758b5e353b0ed76b5060fdb8ab26ec0b4656f182a7616f55389c23860beb421a5876ecc7690710e2e35f61adddecf2baed3b43deb5519ceaa20fcee17add7f195cebb1f04bcd87098364ad051b16a707c5d427b5f9c3060b6b77aa8280c45b67f15a50d96b5dc508577d6a12dd9e2e19e8ad92efcd1c139478736fd9c140aebe505ed800e8675fa81316fe59e24557e452356372a6ed687321a1e0d228730ec5aec72c573ce8d))))))))
(br 154
(br 114
(br 174
(br 140
(pk 8 25 0xcc153b618194f742b43cd4cb410acd4679e6d0b105775d9213ddd3ef76c8cf7d3438aefd27e6e470feba4abb7d9b29c9befa7627a1e8d8cc8e0d5dd531aae3667de982d28b41b138f7ff379338be959b21a1601ee8aefaaa424112dd842ca9a8c55465f6f04a8d499fce2ab68e3679948d157ba38f3eb2cd5046d1f28b586a8a360b5f1086d06e7b29ff7f106ddff329fc8d155d2564bd3ab)
(br 143
(pk 8 28 0x3e96f74a1cdf777994ac9fd0cfca17fba2521fd21f3a7d17c3efaffcd830ea56037e61f2ba4875944129fa3ab65ff32a0d6206e5074491fb358a0eec3cc2149d2fd35e6aedca6fbf8757d7e0e7061d1f5892c7ddf0ef9ae9b792566537b94febf354d2f97f80d06542c2fd9806145d85aa1659b532b9457dcba35d274a69055d9fdee166f6fc3e0f859a59e49aee096e79eba48d354345d9d04ade9bce9ddee1f2b3e1086cfdbaee411f126b3492edfaec27fbf06162a0fafc94b3e94fac4761dc42933cd9341e7f74bdcae8f6f9047dad2383e92830b33014743b589cfc9b8dd42d9076d48e5f8fcd018398b2eb7c2e0aa84f19876ba6a16787d26bcaa822a35fe807db87cfe49ab)
(pk 9 33 0x548c8d59885367488c5ba37b52d55bd509fcf323550b3edf096cc3ab6937bf0677e8d11add04da33acd7e37f71ffd47bcfa24d3c03c42a55f9b48d7af381a2c36956a24d66aaa5234a5217a80791b783efbcf986dd4ab310bfe6a4fb6afc2d94469eeee0b74467d82bf1f3cd0415246faf572f9e70497256dea6e46aa945a01e8308f1d8fcdc305da89fa9b7394f4a14a93556f484d3d36cf0f97dca82c223bb124ed41d78fa3f3e7f1bf0caf2330818feaa109261ffac34d97ca94e2a27855ddcac33faed3b01a251b06d8d41a7c3e25a6cae5f57ef8ad1095cbed95d0f91ae706b97619fc94258de8dcee13480d3741985437e10852bc8df52bd759cdca15aecd3d86df7a80d37309482b69d2bd06697fc8d0ad751c770ee1b83574c635d52a1b724c3e1325661bdd76af166f364a85bd2152cf165941fffdf8afbf67bf9eec3490346f46d41d8e95176a4149249a6cee6a2a3bbe06cb3b7fa473e94cf83b7ebf343a81a03c2c929b72b0dff1091a47ab)))
(br 166
(pk 9 36 0x11a9aa125d74ca1f198ea9c3a543b9bbe231b3cbeb7329ece3635748d763309a0e0687633debec8a93150f82d1a1519e8d46c33ade24c8e6c3a4546a48ca236f238ff76ab5d0fffc4d89bb347e187e2906bef300f1282b7d4e6123aac54ff54467b059bda994a72bea0cb01ed341e7dd61afea9f46d687353aa8cdbec300f5b95cc25f5207eec8da529d3e1baab0cb2b10f8f561a35ba95dbec2dff248a7ae08af0f95e75746676a3e0bd41554feb13a506d4822d8d4f89f2fc101a251eaf0ad9effae82835069a570ecd4de545fab27d54caffa36639fc6988576ba570ed2a4f2c6b45737a844b6f976377c536336a4d81bf837b71a8b58837f53287c6b3471d19247ccd9b18c6cb38ebb509a4fe7b6f42e7c030555823e4a42aab3ee89b0a24a35769febf7)
(br 94
(br 222
(pk 7 31 0x1a4633b426086bcafd3a32b154ef5f3e0d82e7729b4149ff727cea7bfa98e9b35d4a8d619fcdeff986f757b523854d6683e9a9b8a20a28cc8e9b9fab27c3ef34d054dcfe277a9bca5366af72f148bc276f4f876956e1d46bdc549ff34d03e469d4fa94556e47af618f99f61886aa3)
(br 116
(pk 6 18 0x3b58a6b51981b822ca5548e3a419f07686d62ee9f61a312e81e7dfa64adb20e6539a609bc5d8ebec148c85dd62108cb8153f01cd537e874fec3469348c97119f7aeabf4da4695)
(br 230
(pk 8 27 0x7cee6d2f0d94bfaba4bd58295736e75da68e9bef32a3fa38ba4ae0a6c69aec6d8a4705265d94c3b10ed828a4e236e9e1ffb1644c3a3fb9d01cb38d086ad36bb2382e2a68bc8fe7f8422f27f588a979371fd95904b2f64df71b5760c1f61ad37bb7c061ba373e12e2a9a9b31d1b19dd23a7f649b8a91c668a591fc56afd4270507dfc9bba1b609d7a81669f48f3e2cecb8c82777487c218acfb30427504d97a7666f3523906e78adf4fb0cfa569417b28cbee453d9093e473ddd32af399a793f04b1a584e746fb4cfa9f1567d287c9f2f232b0dea7b2343eb4dee67057ea039bee8ba6925fce6a3)
(pk 8 30 0x1622c8a4e0ff3dbd4a2d5a6211387ec51827b1718bca95748b9652bf9968e459a1772eadeee95d852e9d1bca305413797f32d1c0d9dc68b746066f83fbc95075467b52cdaba2be9e1ecca032b5bed6d89b4557b237f2a58c704ab232f16fa78b3ed32388c3eb27b979203ef4feba66b9fd7631a29a5bda59f3e8cd744ccb3f905350646c52eb6a94eef4fb369553d8cedebd5be6d29529bc8e6a4688d6574f13ae99943e239a5d35d3ee8572c9b65d58473f1459b3118b27415156642177e66e2af7559656282411fff9be6d37ca8dfce0daad35369f7f145a32fb9a91d4b3dd1af501a68673e2f2de8d48d01e1a51c520f6d0f9fc7ffccab7cbd2b))))
(br 190
(br 62
(pk 7 25 0xab248591694c6dd55fd308342d4a7d9f2485edae71269bb3dff50a7dfcaec3296ec55b6c53ea982eba8dd1398e8d8360b64beab50e6572b0cfef5450b36d7857a56f4d9d665a4fdc49cd3e45583569b73a38411dfa6fa76c94ec27586a6dce1085a3676c53eb9e870ceaf25186ecbb57083ae25eb73a876cfb9aebbff8df34777be1a3)
(pk 9 23 0x11b23238e9fd3442cb0d25f14276f1048f3fdcfb6c9b3751a2563fecd79ffa1c2fec965cede95c924991deacf71c4ad1694ee108debe53897fe571320bfe596d119fca5f99f2fcf9fd1474da2f4d9bc8e46baca5490dd343494adf3ec3454d1d0dd18fa6f566d3a1c65ec88e94aefbba37b754bff11a6f23abcb19f551bf97d441cf7fc03cd231925966d3fa6d348df783873faa5bbad1a4baecca2a9294c50a89977f47f4532d2a68fe8e7d6585a691dea25926743d8bcfe15835768dc14d4526f9e7c5f14f5a6aedce8a8c6c9d75aad3213453dd1998bea527ebb23596ff8bd54fe8a52df922aa3579d10b2c50ddd2997d675a332fff04831dd1c520a3a68ae67f38e97d4ea1157d65a685b78bba56d20e18be5ebe4355ff17be8c6bb0685b7d426936896cb4df71d6f4f6566d24cdef9098e896164750a354b3ee72bb7a59455094bdcdaaf6791a3a4717a6d0e17c4d3e232359631a6cdc5e55e2f728e225be44f295e1a870dee98af527fcbc8d369bd34a59f7b896fe37bdc748d25655ff8bd43ea3bb3c9f0b10bfe6917a6ceeb323477ebfaf520a395d14dac3abe9))
(br 198
(pk 9 27 0x12b6f5bb2fa422f4f5bdc34f4aef2dbd5582457591a793d9789245a38f42d950e23054fbf98354d2ab2afa99603db246e85bd3688e28a5f6bc039b22b79ee2a2c554db94aeab19abcd28ca5968a6d0b3e20f4aed36e5069bcda41f76cd2c9f1bd1cd08e7d942566d8afaf765a8706addb2a16f282412f3d99415a82fb7bd704def922b29b555ee27ff8598a7efa454fb5e17d5917e41aa1e0a6dca6ac3379b5ee6c8b554682fdba292633d94c0390525bd3b917d350aabaee8de9dddfe10e8d8577537eb8213b69069605f531d8613c52f9bc0b362efd4497cd5cac34dbdd1a4102b06c1ba9a5eaa57b28da6a5701895cef74d8bd35d62c41f9ff8c3833e149e7ee6f9f5d52cba279aff8cfaa80e5168e9ed9053d39f6530df66167a96f5290b4f87fc18a7ba0998eea5bed78a4ee491d421fa9931dcebb3cc824a8d11a669b2b995ff57a2f5a30bc4aa14dbe9b5ff7aaa8750a65351db14692705f067c9f45fb08cbd5d87561b)
(br 78
(pk 9 29 0x37825aa5e98074072faac331fe750e950868576a539c5efe33c6dff0cc079edd6a593b1d52cbf4e78e17cc8d77c7fc43b4f01b499282fdf79950bead5108d887ffd981b02cd451d5d9ec8d493656d9a12088a5ece70414f1d542d56b3f31284997ef81bd705e9b378e4f65656e89342bb20d2ccb5f3dfd85e49151320dbd7d233e4ed2b7885e990cc2a9ba7290873cd24de0ea469bd56efbfd94e25d926684ba5bc1ff9e6179d5668a73f50f59f22f12af9169475c17bf4f075fdbd24955f7fe7ca9235905e5ff4f59bcd4aca5283af99bcf6a5f4f299f093e679cf9484389b2332f9b9d1241cafb9f33c4d969e365fc94262fd9fb4a7157fcbea898e8da243b6f94e5f498f73e990994a2a9446e7e84aaa5356f1679cf32f8cd14d3c5f56253cc9dacbf881e1b9aa94f1d5646499254b7cbeecfa42f328d5ee6f213dd642f7b5082fe410dd6f8079effe0eb2fa85ea46b961087596948ebb32dea12915bde6df7c43b1984da81549ee063a354732e9556fe3cce949fc8c2568c2cd3ef3e4b)
(pk 9 30 0x3fefa12695ce1b8a9f77a25238bd865f55823380ddbd2fa9cdfd06c69e3858a80d5ea56a294cbfef8abc26a07bed0aaaac3b9b8ce39839fd9a0efe3324d07dc19fffaca11fc3717ffcb3a5210d2bb4509a9454dfff46208a89347fff3134539a6f59b4a415cbff099bcd41a8ae13af7a9f1df505504a556af3dbac93428d1cf6635f71de3f45e2f953fe061501ab1a65c753eaf50f5904ce9b33d5e1b9ced5f225468429f0dd669b235f3566ba484219fdca4a2d0ddf28d640ec1c6710a69076aeb4531cf746b26f52a6d864e2dc9d76eb7aa84cbffb9dee0a17d54d36a28ffc1f9129f2473e3e49c4a2179b509e9405230efca9526523bc5c6e1738953e78e4927e9975444caf7fd32e78ecf10bdc4681a95fc25799b48dab0ddb8347536695d98eaa6d0b2dc9d1414c2577a97d4a455247339b782cdea5e5916694b1ec93d68269018e22f3ee41235699b4e7e7b20c1c5e5bd52fc8d3421d4548c1a52474536a65c635531cd2f56b9bd35366f7dd762f61cf8eba74d2937aa9d7eeab36be54bff1bc8d36aa858bca95ff5091c14f6d40d91aa525fb)))))))
(br 106
(br 120
(br 135
(pk 8 28 0x13c9f324bff56f0519d4b410b29ea89c00701912351893049a4dedf25d34f8dd351395c2c8d9b1077c42909f1054fcb10dc67349a91a9b4127c8dd8de5fa33b9a562f5055d02ef562b305af944a966b6e9e4670ac63349ee0e5fdd32dc848d4d13979740a45eae518df48d1385a0aaffcbf3d4466f48553e1581beaaa2732695049fbe91a160d956edd2211d86b4ec775042a6eb167a25f10ac6334a95ea27ed5f48d0b6b08d5ccc2255ba8d9dc4b0b15348449bd98ae55d23b7c42b1266603cb)
(br 143
(pk 8 23 0x1ac4b5d3108ef75d601ffc6a9595e6bbd04846ac236235801ff48ac4f69f824f9ab7bd4750f72bd534368a47350373e108ae48561d4fd55a6eb0437554ab372ec12c8e5abf20333df52605aff2a19d5b589333eafa43ade1b00e453e3a820a0587aacabfbaf8704476c3b9589625c4459bd35148e3d31db6d74eed713d2bd4e56d5bd6917f810e83bb8eb21aa9f3b4eaf5350484794abb6552f5d87752d5f90eb7e730d43b5daa8254b9cc03b3156dbd44fd3c49a42fbba2c9393cb39beed34f842096930da7f0f1b00cdedd57a6e137b37580c2c6c6b5a7ddc3ffd3cff849f693df)
(pk 8 31 0x1bee8ce77e74f190876ec5fe1c03cd43baf1bc58212214ba664642e505a80e3186e569ec557efb7cb6d4b5dbfe6b6eaa231d8a45272abeb58eeffef821c9eb2383a464dea87407888bc87667cf16f6f9a80c8eab468c961052cb7a14ec27ce4a36743b5422166edf235d2c68c35e036d89c55566a47235fd287b358bb01c8c8884eb84d415ff8201be91b0e611be6aad05bf625b807afd4aab3e02b5896274f9631449e731afd42f1ba64625a284ee867054f8abda1b896e3843bd30f1b2eb7963ff11c1c6b9b01bbaf686e06f24516e737aa564d91ac6fc6b238a2d7d8d707c3a78907c688e7675ef4032f21bbfe3592d159cd1a06820e7fbb836d766477b57e6bb788ff2359e2a716f044f498a966bb3623f480f2f)))
(br 156
(pk 9 27 0x7632b9d1fbabc675d558febaffb971613c3b10bfe33b5eecfad2319ee256bb52f962e74f2ba718c6b70ec4586bb0b6f27cb212a3635566658a37d7daac4a22af34cf89cee6a5f7fd74df543faacd2b1fa47d53dd193f76ff83467358209747ee4fc16197ceee7112c51e545f6f4f233b3d754992828d04a222101bf8c282550b7eb9df1234a5ac8e01a2c936f05b29ec9705139fd04c9299f1cede17864730ec2df12aae29122a614f233accd48d23aeaadb4610d6aa31e1d66f69931264447d2031aebc542b048d0375d6734f91e739ddfeb0cbe6d11c5239d18633f0d18955e3b3e41d84cf7bc11091ae74f2226b7fd755647350bbf1c7411fcb7bff933e7c224b6342255835630c1e0070636555e1555bdc1a61a71f2c2ca61df458257c8a7f9c946d3ff42ce962827d6977378a73a1d526f7c574d556be72b8a47cb)
(br 96
(pk 9 20 0x6b51b7eeb2fc54c31dc112b0dea8068e9a8a01c79f6ac8f26a5629bf46324aafcbe7dab4d1780cf74623a589da83ae38ad8a7d23f4dee2a47cd2d8eef4d86fe4dfb759f6132f003e0876468f3fffdb20191a6947be8c214469ff9c46f5904562370cc3d5a291c158e8762dac2f0bcd5ad1b2304929ee72ef75ba2a0e373591bc38bdd6abbfbac20d1dc2afd7612d76a4ca6fd99bc6a5f9a1d8d5070c1d9057e29379cbb04b04bd1a1482d7cd307ac8215aab957ec37a9b48d45ab2ac15340a3b37a2cf84125528f353089c2de9e6b797295d07dcca17b97412cb65073daebff54de8ea3fd58dd6692a85329dd167c8a2cffbb4f741234ee6947945bf4eb2379c4ff4d58bede8ec478e6ade6e657fc4b449766fd39da9b47f4d6f239bf965d25107fa06417c5862c3abe2fb0cfef505238769acb5530cf93e388abf60afdff350acfece64691d866dab1f70e8219d657e61cd5555b641d80e9a4affb95191)
(br 124
(pk 6 14 0x7be59128c2a46745f6a6fe35362dd4bea6ce363668374dc95932cbe89648b2d4473ce1c9acbaf06efebaab)
(br 90
(br 174
(pk 7 22 0x39dbd18291a748e6a5168371388c14a6875dcd26bf93cda673b58cbba2c230357cf89f01eda6731273c7e8de6d232f9ae6c1ae7935af15648db1e213d7cdefd4d95f7c4f2be41ba9bee30fee1799a6fc3028a8e2e532aa842fe78c1b9f4d996d48d2b91d866d23ab02f2d36f773aed869a462abbff)
(pk 9 32 0x7b2e99080bae46a0ed967355728a97d36c32097a691efee7e17ed842f94daafec4786d180e90aaca2d0d8bdd6e3ae9a6807b24fef5355a6dbde9f203786a5b2dd76206ee815d627415d01eb4d74ffe0a741baab0da792381b6adb58c7becb1c96c8dc8f0ff5e0eca4aee7ec33c73da9ee974ff30f7afb2c72417364d4dafef91e46904fe8ae3badf6db1f45f048ed6412a30e0a4c00faf2ffa81bdf23cd7121d1486d1a363fffc479247b2c82d6477a95eacbc96213a3e92c4fec3039ff5856b3fb644e17946debff7435b5af3fe377492c9acb5a683a0b244e7f59106c42d6646904ba142c8d329fd551b74af9651e64f3fb9be5b70b594b5af97d55b9c46b785f1501dff23dd47875d506c17a91dca69cb5d904e8e3d2cca3593901c6e1d05b55d91cdaaf659944fb6203c7a32c4d7ee2345ebb1757d56af0ddbd1656a038e9ef9233289d74c96592970723fa4ce9f))
(pk 8 21 0x14b0f34d42cdee52267c677d1139cca9cfee7babc0c1d80e6cc3f8c69449aacd7c9a7d2f8aedf874dbdd55195413559801ece7f4368d91a470b24c596f2f85f7ff71f58414e7e590b5de586b0dc8d37bead9fc8e0626ad8c3f66c2dcea95d867e0d4d9941d70e71aeced556f7d461d5766b39f8e7efe739bd550596f74d951ffd2353fd581b396788e98bca360a9bedcbe3346d5564c223bb39de9bf9ef373f92c3))))))
(br 94
(br 156
(pk 8 28 0xba1fc69ce6f8a6a1671e78c33e3080f326788846fc31bc24c9f91a469a6ef1be2108555448891ac34f8d616de3b9cea629f483b79a85b0d18fb9ef182b9d148d3ebbb0d12746fd9af177ec1862d5961d9e6946234b9fc3b741282992b9dd14d48d22b7c6c774f8ea0b24b2541dc5d787d7e9f352ff2ca64ae8ae7618aef91c13b56d8ebbb03d9ee5157cfd110fafc8e8abb6c8c3125907f24bb06994fe588d9ee718df2c3378898612469ac666abbee2311b79072d0646829a91c53ee065d7bb681a3db3e160a6a7ffa35054f9533d191a3336a2b0c8e57ab)
(br 174
(pk 8 30 0x2b83597a0e0a36417f32a6c423f85ab5d294d738a8c66b4d7a9ec7f9fd870fbd35544e591a2a83b9ebc01c120efe574db9d873e57b78539e5d6f19a30c3935fc379e5890abefc558d65e4fe411f1fd84679e0fa7e3655818245442469bfa0df3761add55353621157f33cbcd69feaffe230acb3c32cdacca4b955fcd2178f85f0655cf8255e9a3a9b73aea3bdc3bfd0b79e7b19aaafc3b61c7f87d3ebafa2b9683648bdff7b91c0b77c695d36c3df2ac23cdc1a031c73c5e576611d334824a4de6aba2af74d9fd3eda19beb9f646cf3898f701b6bc6c6a1e231f7385fca326463a0961dffaa07d866c30e78ccf1dbd2b596ffa6a7cea7f00cda4769885bebf1559)
(pk 9 36 0xfa0edb2e989cbd769a7b083f5143e34ddd12aa6f78c74fa8d7c5b257016bd4bd46f15052bb0eaa166afa4bb6c9584d1a0c05cb5572b9590b6ca2d00f46d86f9770f8abe20d7a96d06692348d16ac6f9b2388d1d0f9074d6adb74c3bf15e16335f8ea2bd5cacf647419491a9bbbbe03b7291aee3af895d12f69185bd48e8a9a6f4dafeef3866ba5209379bff7242f32acbdcc20fa29f6bccaaa5d6f6f80c1f6123a69ced463b9d45aab1a9ff2c46bea69848e595d80f0036adf8635235b4056f5cb74deb31391a3355f7037653f97a7cfa52cf6badeadf2cdae7357294b460fcd1acbc0311b9e7d34ee6bf72affcff91bddbc826b2878a3c5ad52c069a160a419f55aee19868acb22fd87d4b3ee7d345547ee7deb48a34c5956d6ca2efe94b6cdab3179374153824dee594aed35ce030f80f6f9bd64c332bdd5eba8db1cf)))
(br 90
(br 174
(pk 9 30 0x268bcaafa1d834a40edfc5e16e99576354dcb0fafe214194dd27e5765aecb30a745b5b87c757291a158bc6609474f81db738e65407055f2cd3c8caf1c845f498431b3daa8253e0d1d4aebb466b826a0a358b2b4d27b328d7874f95c9f6d2dffe1f11bae7f3fe6bb4c65210ec1f32a3ab27c9f0a4734ad317c585646ff9fdf44bfbb7c3b27d4aec46740c368beeb2cbbf4de030dab6fa3a8ccc6b2ce3cf04d395f64df23552e93d345f5223d90d56dbdceab7be19cecb1d61d28936182472678ea161d512346cdad955884bea72a39f3cdf0b0eca42b34b2c1a3abb4d7d0fbdc422a4766571d56447109ed870f9bd864ba6bebde6c0f7563de7b58a9263a7a369f2309836de89cbc2fbb2d99ea73a06d756e0a0924d3efa0355a379617ffc3359074d318d3e0a4680df69467cfb78a53a47ce9a921bd3e8ce7e418314cd1520f39da890e92cc3d92deec7b65557ab7c2cdaa539cd28e16f354b6428b4d1d341b7f05aea34556f6b558429ad441036b61a729982c769aaa539d268b3bb8352470e8f85924fa78243a7b2aa6a0cc8475aed927e096f54873287d6cfef6c6ccf3fc3faab56fcbaf)
(br 182
(pk 8 28 0x15e00d3746f599e5e2178dcadcaf5ab0bda88276bdf2c32b9bc468561d884665f61a0cafd61ffeec8ff0732354849f3c5ba29eacbb5ef52f9bcd28a3ae75dbe43e7f7b4f91c3edd7c8ff7ad79497c3e5bcb1ab3c4c20a90ffd7ba57350ec66130ae1fb8668a5f5391c766c6a2cee99abd3e3a499f5d61daf7cb1ab161bd4fb562a9f2bf2ccf4703576eff0ad9fef0536839d67c8ac141c8e3fd366a163a8d208ef395f1416de9253b9df61ab3f2df46692d927d48ff860e9a5e3fa831fed6be467fdbb23492e744b0c3e8a6f26efe37b2da9f33f5e5d47a5)
(br 190
(pk 8 34 0x1637885f1c973db66eb9d665770a33a23aa3194adcf6839d4ddb77ca2a0f5c1a162a57821f683dd2b89d5519179c3aa4cf596c875ed42b7e505be9ed542183ff1d75fb66cbff766520abdfc49cd8eb4582892485e182d069b579bdb47f1385b9d068238906ed43826553667e1b6df265f702df5e79ed74d194becf8fa8d3ad1d593e8a3b348e0a6bd14af7454aff6ba4267f6c9eebf962a95cdaf7825f3655e8c46525f6facc9982378b3f9b629140db7e188c2d1a67ffc8f4a11b07195801d2c6ffac5ad7b8c675a49942c4ea139cdb1431cf83a9f32abd1cd22e59576c8eabf5)
(pk 9 24 0x1b20cfdc3b23866d436522fb28cf32afa317d64e79b0b7ffab02a488d7aad32cb3c03ce8ff4a52cf814673e917aeca14982db233ac84e7249953fe9e0b4fbd3ebc82f4f6d93b0e13ebff7ee7491bbbb26d39c8ca5365f14fd95d566d3fc493273ccfd94f161cdaaff68c95f6cabdced46f2305350262bdded6ca84dac39eccaba2be7c124950b0eba655a79f4a41d01d06215517b6556a5a7f0caf1ebef348adefa67c1109bc4ee38354b7af58d79467c54175bdc5aa8e727a51d75ea57b85e58cfd965be6ec211399fd6594077caec1aaaa16ca965e33c597caee71c49350935966d7c8517885943a79f3c7f8079b5bef99f0a183d69f11c5234c3d2a96922497d3f361088d057a8595fad3ec33ea4a2803f2eac36228b2b26b6b2d4b22f59d70492452733ded4bffb1))))
(br 120
(pk 8 29 0x361123587230fb798e2cd1ae9988367146fa5007cd0abc701867a715d12034d2343b1ffbe37e4967f4e97b57eb632452cfbd69f242c77edf59fb84392e5f99984ed07d1c744f2ba24c7450cf2c53c130b2dc2b34dfa06d979e11fbcd83a4646dfa7cd6287578a59d28dedfd390752965f724f7117d5b01b7a4c1db33c77ba2be4c71bd151876a7e715dce658ffdf1559f8969b09)
(br 156
(pk 8 20 0x167ce379506aab5ce346d7e331648bce469bd3e831552cb1773d966bf709f9bf3be5ed7bb680c26f3fee158283309da236f239a967141f7be5afa873abf018ab2df64691d666f3264ba6512cf3695d262333ee849101a65f27da719654f983c6ccfb4c6b74f75f85203a9c59e32efcb1c24cc715faa741fed1da161f4691c0af9154fa91773c6647831e9e484a2b9c3afaffa325)
(br 174
(pk 8 24 0xa739f8edb216833b48c8d97fb5dad51b728ff35b2dbebe1ab64bc9e3b52e2d9d1aafdbc3b3e72ea7244d4996d842f3785a789854e1f13c5358cbf8d89ced78c9335478d98ffad9872537cd882d7c90ed669bfa0dea755460a6b3fb2c06be6a24fe8df66df29129995c15593260f38034fcfe9f25c54aeb3236bba5ed46c240a7f2346a407469941b1514f397806c944f2c8965fbe09119d0cc59ad3e0abfb9cbb3a6535a7c25464dd488d649bc49045a6fd209fc3edf4708d4bc682c201baa278cca43ec397a36590b154f82474c2ae1785e935f91c259a06d5c12830b4f9672c0ed26f18e964d68341e414691cbb4612a8b42f161ffe8291c2ed320f3e09031fc545e9f6f11a6f235fcf)
(pk 8 24 0xc3df84a5feb52c4e4acc97395096cc649fc7d070d825bf032684bee57379b446f39ed2cc948c25599bc83ce6d1f11acc0cb3738cfced13cdce72fe92fcc963b247d427a6542b8706cae6f23e7be45fa34a5343b6bb6a9c4f0b77a77e5e05a2d9919142f46b2d3665b2471f10b0ebe46caec90948d61cae4bb65f6fb326611bce5fdf3e97ff62ac3addd1b4096ea691c8c7db2b3f329bc33f38e33a36fbcf2ca7dd21236b9e6c52e706cca5f4f88c0d843367932bed605f9ebf0bf24ffe5a68369f176080d929a9ff719cd64a652c9b5365b3797d4e93))))))))
(br 114
(br 174
(br 140
(br 136
(pk 8 24 0xaaab8d9d755be39036b91e326fa4c49e8a39571264d741a2aab7744926ba3ab3c32df29eedea2a159afa264d1a239cab83266758b29fdcdfbeaa7f4192ed7544d3dd2db46c0dbb80cd7eb5ba6e132e1b598f236aa065d8dbd8f256a15d0b723ff54c70b25cc9bd36886543562c9e9ab9987747b3c45ace6a88ea1af89bc2b729c6577b9c956a7b81f46b952035a8a8ea27b9554ee357692e8daacd7a73951cdf4996ea635ba47cf833760b5214e939e7)
(br 115
(pk 4 13 0x1c91dd79e29c913beb5da28f0146d8d4d)
(br 141
(pk 7 25 0xbf7324cff8f9d8c420a0d1568f0fa3997e84dea610c9ab2d76639d8f98e8201e0d10a65c26f530b2c14d48f0524c6419bb0a21f83c46bb0684cd51baaae3851cec60d7f185ca135223aac42b124c92fae1309a99329722395f7c46190f94be9ca7dbf748d8434e6ddd35139932302239c8e5a9da0af52303)
(br 111
(pk 7 24 0xfe29f653638f32e8e7564c9512d774a6d1a278a84746ae6ee1dac946c1e11e9ea22a92b5a23cd8aef82b55e137c46d383fcb00eb253b9158787747ee5d3be588c58cf46df0f859d68d5200d1c0d463fced136886a32d7f906e3476b87106ef9bf74c9c6949288d33098ab642c4f19365927a7b269c08548cd7195d9a1ed9e76a3350185b2ca534042677008fb844f6f)
(pk 9 32 0x46ab6b43998e6351a83157ad565825eb26e6918d6e55cb3081bbef515cf04a8c2b8465efadd48c2712ac9e278275918b02a0fb86785533443d18f60ca355704267f7abdd962a9a9f8f04afe0c919fc92cb7aa24e37c438cc3561972b2cf3f9dd561955cb7f3d1c7694e13d9eba2aab7ba4dfe6c7f92e893b53edfcf4b1994717c42b5450f0512d730fbd55672499fc2251badbe49cf0570a76b999e328e162a0d7bab912575bae6035d290b3636ba0ef55387df53ede014975c829db6454ed1c8af56ef54063eb92b9f4350603df21e8cab2b91867ec720e888dbcdf1291dd118aae927365d15c46b282d9378950678f55931b6a0324a8f7bb84c2474d0b35689dc252abfd422f20309eae8d84bae729b13812789730fa391acb097f73deab3d18965cdee06768645da341adb75fd11e8d12161f016f11a577d4f9a9b28dc219ba00bb375f4ae7fb5cc744a5aeb749651e0e2ed053f875ba320cdb9d6d9234b2a8a3657aa748982b7d2c91ae56c92e834da390575129db5df5183fe369d9f6e93baa6ca3405121fe265d6f544c753865264a648594ac96d0ec68e4de9e22d6b84db28934f64ae8cef8638ca933)))))
(br 133
(br 155
(pk 8 27 0x13c66761d856b9894ffc2c684cc747a9d66bb1191ef35dacd4a7fa9ebc5bc1f9e0c7b9f0a94a2468b989e6125c8cd257fbadf842c294a75d6e5d7e72e3bf3c748db353883f3e0e771395f1e77d2a7c7ceb44a6e0dcef751e50d28ce83fa20d4e3fc7a5a8dd795afa7773d44b9834ecd1e135394f06d76891213344355e3a091923453ddfbb6efce5d5e190e641c291a77ba43e1bfb86341867e617aa0e73feb0c70491a339cc40f9dbf81977884e3824f1d868db4428d9df9873b0f92c5fb0bbdc2e4eb3de0ee9cba0fce0c6afe975b9d4e728f7aaef980dbf1d6d9dfaee7390f93873d6ee1dcaf7f68aeb9ee6db05048eab1cf8157567f44defc9d9dcc674a34144b41a7c46c1dde61a5df)
(pk 9 32 0x2845995b9671e0a2554ae256187c031601b3d897373a4201f797c8d3a5843b7e7de77a965ff7b81df76ddd0b7388d9b812f746e0aeba52d1a67183463d72cf45b659dd8bc8069ba341f611b45967e633fa5081bbb3ec3eb043ee6925c1b7fc74f51deb4fbf81f4f93f2bb9c4ae56192e7f3eb6adcbb0bf7eb4197ddebf727587c9752836617fd9e77007ff163a729faf1cb78eea67385afc743bf5eecb0a41eaa75a090f3ae13adcfc71dd2699b6f7e615ddc7cf31bbbc6b8f9c95aaa879041f3b4e1fec73268912af8f3719560dd8e473cf7e5393bf32ddc75450f12a3cf373f0debc4b9c2575ba76613aa60b20d997cdd7eece62b5c9ecf78f5d331c72a61f3cc9459af09cf9de2f8c7777283068c226bccab30b2cdc9648d5da304a089f0fb5d73598ea0fb965a33b1660c263336b3c3b3f84bbe5311852b98ecb19))
(br 119
(br 136
(pk 7 23 0x34f9b3cf6ff8eab3479763bd23ad37e90267d6438dcc14e96bf4ebb126f04fa83f7875ff7f22794eb39160ed55760a531d7d75a95753e50e8c18d5d6737e2985afcd5746e759647c6a77b9f7)
(br 145
(pk 8 26 0x20e6ba13a544a1e0946c02b204e9526053a9ae498eaea30ea7e529188d4ecc728f27e1689589aef80c99b3f7a4fc8d367632ca394e72b30f94e66af8eb9be334d70361d5c87d26b9f38211541a93734a53d123fdc33eab5d934eb168867ac1cc374da3924e4cb3938b971958342edc9a1424eecb45925baed40cd0e4acd5ec1967cf975d68c0d8e4749275aa532ac96dd02d729fa50e7ac4756c44b884bb353e04595d2ecdd1b55ac4428f3ad180592e76c27e048fdc7219195aa93f32a7fbc0e2053eb9ef5deab2aca6e5661d9b0b05d896734abee2593f01dd83fc4b5286db2df08eab361210d88d54c728cdf67325c8fa566f7d1f3)
(pk 8 29 0x208f9be1c40964061aae753eb98d28e52dd87496ab5790781bd402172c05cb4b806fd242b02a0b47dc378817f08357de9cf76f91ca71e720769cb2d0f1df0c8a2f89da3a87c8eb9966a7528a271b3db276853652e8f390ac3b9a15d4aaf3b57e8f7c4d79a4b8cf2c2b5594ce59301b96575d2f87d4aef4d390ad4e2c5d8398cabd5625ecc9358bbf2ce51e2ed3bcb18ce7dd342b0b23b511c473a1da3ce5560c017dfcd74ed4b189d769f02eb2ecd3955b3c3e479b02f389f1f55b641472fbaacede14498e0347859abad3453aa4753a3)))
(br 175
(pk 8 26 0x67f4635e77518d7e206dfadc3b6ba6cec7f43e203f9dbb3ce4777d331dc7601f2b3e38acfb370357ce9bf3efb9f66c496d8095a1f217fc5f46368656e1f43c3b67aec4b5fd62e80dcac39bd43b7c5ed7ed761aecdab9addbc0d3667d7e02d772ba5295f42951294f8dbbace537f43ebf0357c1de1856f557cd0566b51bd41abf0152b64157608af33544251980efa1e011d829732fe0d58af33278156ebff8832ff8f9bcae06fd00dd36496303dbef56797f8ecbbaeef2ccdcb1f6dc0631ae66d5d6f9aa9415cacfb36bf7a9da15b5d76828d)
(br 105
(pk 8 39 0x15e4f11c0c4e75ea5cc29a576a517f76083b9a34f032ff6fa7c4752abc24c98f15883eee01f7934ad3a805347453212eda7fa7e584f57bbd766387702a79cc4b4e1d72e1449da03f96a71e11d7ea8a864728c666a4129d75b68e65552ed291834e5120ddabacdecd688afd06b5e9f0f894befe725883483cfae94d1846b35f9acb1bdaf395d01a79a514c3dafa311cd5cd554bde010caff236722515fa2c9c9dccdbc1cd29a9dbf79c1937dcabc7fb33af9cefbf1fc6e1f051506aec331cdd8511dbe3a1eaa4705afa5d8ac73ce5df59d7b611dfd1b5d00f72b8e0cb7c6e068b232d2d4df2cfeb0d1eff8a8643e0abf5dbd4e91ede50d2b68d4339f1d3908d9d6d53b24febf2fa08a2c37aabd77ad964dcd32cdfcae7f7)
(br 98
(br 217
(pk 7 27 0x37dd12a586e46a34123adcca66bb59bd4542383d60a19b3dd754059fa51befcf76a0369314f75d6212c87d1ff56617faba493e4b0c9be6a5433f73aeff2cd70c9c9191c4f7d9a5d9cf39ff1acdb9dd6ef397f2e91865c2bf52aecde6a3be5a994e237ee9755299ab3c329b5f)
(pk 9 27 0x196fbf5bea72a4a27924a6f4fa511f3c4b2c842534665d98cb49235711afbd452dd12cb2cf239a4da6bf8db47bf27cae24ccfdcaa50a691fe80d1a129f6689ed12f94c8d193dc062ad70ec8efa5f2989e9b2346cca6fcd6a5f9a94c6b5433a52344de9668557e06eebf84f3bafb78e36594c9bb38f15c696f0f8d7dc47ff0515ceae88e09668d2f8743f7e65064d4a7be9f0951d4a65894ee335ff588c65f4bacae5f23453d159087fe1d7f17ca9d37e13f24593b84ae9ea55da71aa957e6f2359f849b79a91df54a8246e799e1dc1e15d73ec6c2ba4c9f8659eef332f849ab993649943b65b5dbea623bd4beeb234d5ef37e993e46213fe3e4bb2cdb0a6aa5779df6429a38f7b0d7dc4f0f94d3e5f3de9c2fa306f54a60ab7659fdbccba514cbe747732d24320fa33947a6e8e65f58d51bca1674abb04a7dd6d13e954d3a159fd7e6b8a8ec6f9b607918ffcaf7e7))
(br 179
(pk 5 16 0x1d238d76dde29b693efec37294adb029b708a6d6af9f4a95d76bf4d)
(br 91
(br 210
(pk 9 31 0xfb07b45360b1ed94dc2aa0e7ea8e0cc7834036536eccb3253e9088f7ee520fbb0c8254b74683abff37c59cd9e1db0c9b259a5b81f3b7e76be2ce66501aa91d9e82bebb0335bcdceafd3e82030364a7d83c9b128f7097e94bf55414faeebc4dc6c6044f5dfb8aa7d059cd9e76a948e7747bf819475706632533966eba7d8f5798e5f01b50942a049975d1506fd44907d4cf6892b74965b2f4c4a8e538ee8f660afa63e79b2601dd9d2ae32603de324ea0a48563c9b8cfdc239d3d9246372b7c41aaa2a13af9fcae5332b957663b44647b9d24d7877aa06febbc927be8a3c4a12be99954097c257d2a24b1ca6d4ba0d17cea3d07adcc74491efc18e9d735d7994bf4febb076d40d8b183baf4ec839f4e93c773ed8fc4af0ec4f6c877dcc78f034a3372c4d1d91b0193f539b68ecf68b84772af53f91a74bb36bfe714d7ea523455ee196d)
(pk 8 35 0x199817c49235a5555b8496a02f7bb15e7c57d68d7d4f7eb539b43e9b26d1c9b3a05e72a91c76a98fb3f756e128c9ee4223f29ee1a4db2975b449c30e91dfc03ea2a4dda842d17c7ea9c66758d0c8cadb6575cdea5f0ed54f8b500c3e335d6d72b35e6c6a1ae53fb0c3b19d2fbd5cadf14d951aaa9a7d63b8740d1b41e64cfad21f27ee8ed9b11dfd621b51c93de4dafbd41a2af7258473b7e209b4eb0ceeef153287c434a7bd794a2255d3c857d36c8177a9cd9251a2743a4a53a38a829e6d467f55e411b7d6547c3ad12a852fa36a73b1b976b83466af129f4aed5de1f23e7d7fef96f6368aa3bca36fd01fb87524ca1373bf60be2473df9cf79b0080dcad5536bf05529ab39b65f12568f23a09dd9e28bf9d77612f78768d4d))
(pk 8 24 0x5f469b0c9d62375a08761f36dbbdd36a5fa7b8547bd4708523bf8634dae6ef7bbe2c3128e2e54782b51077d4070caea3a84420ae15fa94d54c9b3b9fc9f0a10ab5ce0351c1e05bf11b2a0ea10fbd336addf5ea7ba354ade7bbad6e72a3ff84753cf47e6c9529376d2e8fb6c663889623f0adc07f4535f1f407c49f4646df7619f42847fa4a0100fd10f1f17ca81bc2faf3467d010ae71ee8efc46d09b5bc6f0575fa9d055d3a5c6604ed7bb3c4a1af4842b9aec17bfd2e69f3ec124c5694a53b50593074abbdbcf35cdb69f1bc0ac5ff75bbdee1f49cb)))))))))
(br 170
(br 156
(pk 9 27 0x1b1ae6725749b5a3d81abd568315232840d5e2aab4f10b5d39a8a4fea6567ee141e8a3a7e992cd2127e6a886c8c53fd6f12646df45e729c935c7494f945232f115ef5a66fa69d2543a2cc7452495ca7ec12f243ef25544ef4e9dcbcce7b9ad3378895bd33b191aaad36bbed160e6d292b89453dfed0e2f94dc1a2bcc7f48e0b0cd91bc6573b08a8a7613dcc8dfaff4a636357127befb419a46f8ab99177a0a28e69b74250a2b68717c466aaa7cb26ef68b3ec120a91f114f61637fba2d35e506e71edfbb4cf6cd26dccc96c6696f5047de619703701cda27770979bba4610982547de1d5c8e4733eef4e5ab35c0c1c3aed8178d7f41803ddc1cd36bc71eec23378637765aaf5fed86579f7be543ff4919dcca01ec36f678875564debc5384d352ee5be63593551cb7932546f294677c1b0f642a3bd7918572d87063c034dc743e41ee9bee15d2f15a6ef0f8a2f8e5ae6bb19aa984f60a2de146f1637a9aad5e127eca6617277aea93ec26834632ea87c1ac336c1bf)
(br 165
(br 222
(pk 8 29 0x149cbf6c4371522e1ad379f8a609c70aaa47fac692f148be962c5494c8e83538ab9df452825f4d452564ad34b4708fd7b29698ae3ec3492adea613a57c1a9a8a25986a673de2904d64e6fc255d55a1ebf4d58ad30faab9cf341d3cd974a56eaa29551b9a238faec238e3aaffcca76c64b4bf8658ae963544a1f018563c4b73f296e8f195d704bca704efc87f997e6c65aff70c3dfe65372b05a59712d3719ac4b24997a3c2f57759c82afd544a224ae1bf74d41be8ab44647b897bce47146d92190f8d18bf25169d2c90f89cb22629af9948a74f067cd5e34628eb7e09afcab6c1f7495426d92bba51b2ca67dd0f5f83ea68a6573a9149df16965f90f5384db60b51e4a47a9be398e032972a292b5d73c194b7b9c82d4071797d53a3c3c95a652f6f)
(br 186
(pk 7 15 0x523bc7fd29448bdc8a652d215829e223d494f0cd1eff37fd8ab9d56697d1f23c8ffa4a44a6c80ede5f1787c27ee397b94cde477d0f92c55522f4d94d69957bcdf58c5f3a890f1e5721eed0cfdcef0f3f656b791c7ab79495ca6f7aa06fe5563da0d5eb72998426475594a0fd688c9f60ca99bc4bbf)
(br 180
(pk 7 19 0x7985ef7d97b4f63cf6455ae1fe9dfbc78518a1edbd06537e23fdc8eab4d41afd170c5fbddec9591df6d3094258f5a670bdfa57e256bf6f036f33deca29d34bfb3ecd9c353149af253726fabc272a59785f9e1312d350637df85f15043b57decaa9a496389dd552555bfd15df5e756d119)
(pk 9 24 0x3d8f3dbf73e93669f94b480e5e4e16f4acf959712b0b43c89caf325ee959bc574de9d2cf33de3c967b9ee9b8f1d3d921e4de1b0f7eea589df28a4a37901fe48e7ba9bf0b23edba649774ca68a8227578b3f696b2893550cdf49ba9a28bc71c4feede5582555715d06c70977ed1191eca647b295a7b52c0f24c669930e2adc8da0d959e73b0a0906a7b2539bca7a453d632fd648a6fc12c78ae2a5f7dbcdbcc9af0973c8f9e2498f68f73bcca44ad1fac329d1ee75a62535dbd36c34d452905bd2550c2a2d12b286caa612906fdc6172995366f30e2fc9f6f7eb0f6e3996086f32bd8a7f2f741bfba66c8664aeb7d7bbccbc251edf2db3969d2c60d39597dd56b4cd29b4d4536d4cfb452ffddbc8a4b0f6c22a47dd33de6cde55bf578bd066bcb91ed06a7478e549f58453ab6b8e70dce825fcd12b61c50b2ee44a5eb247a1efb12b9dee14acf991f5ecf154c8f65fb301c125ec663dafe65dbc552f768dead1ec28c2275229f91bfec619a1c60d5db78bd3b6ca3e0c2643757e8835f7aaad356e825717957584fd119b1))))
(br 171
(pk 9 37 0xab0cbcfd76658bcf635c5e373f9ecad2c9be1b6f41a63b4464658cb091e5365c1a9dce1663071e6ebb5d30acbfbd5398c972f308cc74ee83738caa5fd14f958f6169ed30fc8322617c6cfa127daf0edd47095d38318dcb2e16ba6568fd2b91e55ce0db4c06fbe05242a9798c66fa18d4d77bc41cc6da0c867f7dc3eb5c931902e76f9b427330b0c75ea0de1290df1292b0b2f4795dbd2eb1c6552a16889c65f20ca492e5e2e70055c4ae925dc2e749abceeab2adb628f6d74c8346497beaaa56b4c49e8824ab86bb2e833f4ee83bd586bb06953cebcad3ceacfb00f5e27d59329bda112be9eb0a2472ea48cc2b47aec1ab98942dd614c0d53adb4d7e7297bb86fc22f08f6a4adba0b5f26d22ac91684fa8e70a4bdd7e597298f838a91b456d6aec55f4fa065d0d7bafdf2aa53b1)
(br 175
(pk 2 2 0xd1d39)
(br 180
(pk 9 28 0x154bd06f37387f52a75d799dd9e9b9dae79af3ba87be4931a55de7e79cd9ddce25a9dc2de37e3453ee24d4c0512ee86397bdc64d8dad2c8be5338d2d55997634f1c49fdb84361fc6424efbdefd7536067b8a7cdc868a99a2f3b85224fd8243b7ca6c57bb5a035892e77cb5394cd33ceac52ad149ee1d79efcc745256595597c66aa53179dd0629726f6d064dbf4cb0edce830036d7b9bd4b70be9fc6e05278eac341832e4cb457319369dd484ba97d3b97dc8e4de54af10a6fc9585a37d49b537148ee2cd0ac66ab0bddfe83aa17a9f48eeaa41e63298a6d20cb265552d922a5cc20326b7afd06e77ba9ce536fb1e19ce3cd24ac8ffb6197c4b569ae74188f53722ad7ea6bb738966caba10e536a6932865a4185e4ad0647b9535d80d1261894ab4af5c2fa1e917361d589542096ad2b5daa09b85d21212aff2c31cbe72a592b12dc2332f1c7577dae9257e9ad1190e63dae55bba2542ba654dfd3ccab9b4b5ced13bb3cbfb28e35d4e376cbec325e20b5eefa6f7995)
(pk 9 31 0x6f923af987d06132fdd048be655cefd860b4a72a19076eb7861f39b0750db700dfcbf288defb1297dd2498a22a616fd7cd19a1ee72b81f31806f6f68a215dd26e50fac509b940198d365e34dccd6a5c570caff22aca0c7abbb69371cc19b74706d49c56137ceebe37fd4f68f124ea0c31dcd6e2f175b2df47772bd7c471f2cd39148aaede5388f0fa3bb8c68a64c5e8304bd5d22b8c9077eabcb1e7749bdfb10bd4a9aec7aa392b05a2aab2acbc9b92bcb11efd7336965dc22529589bd16a8d2aa6d5cc92e753aed62af06f585124b5a0a2a6048b7e45af2901b6c55d62c5dc92d69166deec314e0c47131154fd48f6120fd67b8c895ce456f20db53487a695d061347825b26937bd4328a9919b9d48ebf72fba6fd09ad1a69be50a096df532563bcd87c750c94b84631555327ac5e9bf425e693584f6eff00f30c0b7c4941a3907f1ce528a645e19b7b9))))))
(br 178
(br 166
(pk 9 35 0xe3b6b9c563895c9325d56fb14628d77d4edb019a57453b9d14de0d1d92d0ec5628cd058ca6ff781a0d730682d145c2badb53fc40edaa9f2c36f7b7d56bacb43ea93514be6a28856aa04cb36aac935d33385760d490580c1a37b7fe235e68e6ff82ee63355a51f1df73f58d5c8d57454e42e6cba3a66b0ce5b6e5d5493373a0684ac6e027f035524a6fd4ba68a842b5d834d2b9f7a9cb2e0ce5abdb6f52fbad54de72a441a6c139f0bcfd69bbd868f55bd62915260d634aef33b5ce3a611a6a70b1c945181b5aaed9856f31a649986295c5134a3dea02db4d80c6f465f55065ff7f1aa5ce54e30d5897cb0ea9530da5234d7404bedf9a58aeb970977ac9b5538ecb156da6b526b78836f4d6d80ce42cc2fe233bee32c0adcd4510b6191925ce526d70c1)
(br 102
(pk 8 29 0x838224dc755f755985a269328a6084d660d5d8e54c5f7682652ab299855d18577cf35d30e5bbc822c139af55cd6e7f3699e24d5cbe9a25478ccabe61664ccf5268efabdea7f1bdb436c1c1092de34c9306c5136a3cc99da41aef7cbea7140b466d79f59f4cb2ef59fc0a6a284cda41b1c924524966da1cd5e3324df5ee02de1c78aeb3932a09fdbe4ac58ab06cb2980af905ee6385ab8bedf37953a5de16827f23011524e8b5)
(br 94
(pk 8 27 0xa506fe85b6d744a7482fe7213256f9058f964a52be0a9b0c73769b0e3bbbe87c9584e6ac5ea4d6d8eac35dbfe73ee6f0e1b31b8cde6ba0357bec5173997bef77d58aacc2167d9a72d4ffa0f7853025e1dcbc7f4177bcc7f85accafe1144e4083adf344bc3c4a17d52aa56298960c6caf793b495b64e41b7dbd45f36df07d4b9c2714b1779148a6fcf2aa997955365133c7c971660c1fe71514d29a432a922b7cd1bd12ba792e2a69ba298bc08aa5ea5fa12b593aaf0c3298bae33551d48a5e37e736b4e13afa4565036af0b12ca68361b95d963b661d288f16f555dbe9647c55dc1d45f143a9d7d15821d3959858d357a684d32bb67fba3)
(br 190
(pk 9 24 0xe7de628e8b3ff6f495add73228e67fdb4ffe5877e8bc52473453528114d37d42937bd36fb7a1b8bd9754dab9bffee23b111b494a59014d10bf914045ecb6b41ab73f917ff042ccc6d119cde41d1c5ef053ee6973a3eb0e5f221069af2f3f14a99ff71d04d252b28a77652cd462f18c575515dbc772bd29c94bce12b5755accc2165f7aa0db225461791c1364125f39c132d5314d910ed8f7214558f5fb4af05a8ce557fe7299d6e4adbd32aecfe02cb008ee31ffc6732d2a6cda53179ce2f0ac3b4d926333794df47161b5c1a026d4def11fb914baa4de720d7c5542b4d94cab02fa3af71cf142cc25252fd61867f725653c11cb0ffe1a7ae7bcd1cdd462922a3f5213dcfa469b77aca73f8eea6a525d5e15d1a9dbd12a94fea424d1f38a77dea68b081347ee6d15c772c53f4f753894e426e736ae6cb3fa2936c7ac475604e2bacbc1d53a327eab659fc5f060e1b)
(pk 9 30 0x55f7be4e4a5369aaf7b8a80cd233dbdf25db69679636f78aaad5e163f9bce7dc065501b2fada8f30b77b54da9ca5f22f0dc6729a97e8de758539e2a1346d3b3d55d0676a9c2a499eba283f99e66679c50bd7de2677c8dff543777a69f27106f5e7d37a989adf4a694620c2dbd96a77397cd29b228569b9a527c978a80caf5ba2f586deb5cfe8a6e4c33917d51b7dcb741d01dcb89638925f22f39557ff6c37f5e42bbe9bca4e341bd37fdf27984d51bca54c243b91ce731cbdf0c25642e394e175e694d75a31ad0922ef5ee2f4d46db6048a729b80c0469bddf684351602eff1c5360d143deba9b018a6f2ec2b068e2f90ddff17fd290dad7dc35f772e10bea9145ee4a5793634c7579ef67f542f8795ee38345334ed25cd245029b0b2694439ab4e5deb2afd1bf9c71de64a8c6f34b64ed6f495be41a9b26f7c69aa94adcdaa77d0a51b9530dd88dafb2fbccfea1295b9378ac32c94dee9b37aabace996749e68d4e256fb5a14436c4ab3188bd2a641b51501bdcfe709d32e94074c6534afa7e9a22f6d5532c1)))))
(br 143
(pk 8 28 0x3d81778976a83d0f46ccab7348692826dfae77d29c62686bbd84ae0086a9458a77990695e7e9913cae0469b84d5ea1329e694fbe6f1d86fc10d015de1ad54a718189beb865ef35e6953262fa5ced46ce33cc9e5753fc40f3df9b37413dd285ae864b26f7a87ce81f6d8963996415ea9b82faca7af58a6a3dc259b50c94fdf064d75805bbe8312cc999575124b89f34d26ffa965cde87a085f7a9058ea09abadf63ab7ccc1b8ed51776c820bd66a3fabbbd761b8f53b350615fafea4fc823b74febb0cbbd48511a62fdc2968aac4f5def3b4d21585a1e6f1995d063aab144de9505de8e1047d3238bbd372cbec578a036f812e68e5219559935553)
(br 136
(pk 9 29 0xbb7797da9f21a5dfc75a672037f6f5620a73a3446834582d016b5333e4e8193b74e777a5ce71da50634752b7ab153ae9ca98fe3e05f3a9085a22ec63f7c185ba51b2c9c8643e41b4d98f90c95da87c83efff8ef4cb460d072cbc704aad5e7ca4c53e11d107dfea46c511a1dfd89bbf817e2527c4974dc4b451a3be74d38ec319d2c2a4ffa879c1df081abe6fef0321a3f8ecb253061482f7dd3446a322c98d079da06a25f69bbe2bade06a957db62c839da2b57827a9c51ef7200ec5ff73a9d5eba6508476db0f9fd14a7d44dc9738c398766f7deba0d5ef53b5ce8f53856544dc73478c6d141d420b4062a833492674678c91e3b37d2678e13150a72bdef529f6c8e6b85329fcefa13bd261513032a2136db1abb2f8ab262dd4b8c7faf5d13c542ba3b15e73bfd5e8f529d46cd01e53ca57d2db0f851ba55ae82aab8fd60f977d64b5ac10a735d75b6c2b523a37a9fd414f8b5198154e8faa0516032f66a478efe2aeb4ed3275aef7df675d78fe067cc78a7e389bea1689333739662c193a8d41f7)
(br 139
(pk 9 29 0x1dee50f22bbd075439e1139915ed5637669bbccaefb0e64957821d269b15ce2adb3db5095c28357b6dce2aa5f3f7b94dae41fa8f3594dc555e02f3f22cd26803bd4179e17a95d4dee0a72fe1579a3411bd8ff0738bc245f3f43df672ba469d53859740dc8d2102d4946de9941762a15ba688e0c3db99b8007152cbe4ed1993f3bff11b86b98669bde1d7feed54f97f11a99ce4677aba0c26197da3c662ba9913c267afabe29ee4fdad4d80a6a0c2fd41d4669db1c88542aabba51f33c31aedde7216c944fbadc8d453ffce7ddd7c8e6a8e57c7546de63329a95064d7f521173fbce424fbc4a71c484c462c39a9c7b5726c7645022e68bf7e624d797c4654665235fbc12a30e62147a36e60c9bb62923468c38a09a4be271b6d075426c55e6b3f2299b9560c1519f87db6b4ffe333ff5e5d372fe392c5248ee8d73a8fea480717eb187c15730ed5536bae5c67ea0e69a7cebaec6621a50934dc57a865754c709ca305015cc66aa77bdaea0c2c635b9a91bee51)
(br 135
(pk 8 22 0x6d87d947254e3985aebb10907aa46fd5ff0ddb68cd22a865f68d06d7508c6b7ba55145a81555fcd74d9f1a70b18c2b2a9d79faedce330ff58d74d8ef58963880df2ef1abf93f41e31aec67be4d8cc06af0ac1f056da91526ef95d3150ca0e46b3f5d4d9d2ed37e60cc79be2ca9eb20faa5d288dfba46037ca3fec7f145ea474e8d0a7d51e1f001df3661a61f2ff7b0c2ffceb853ae02327ad78a86fbfa9bb3d45679f94a0e2782bede674e4c3153d75ee9a8d4bb53061cd38e9a8962f8546051de19a32c1)
(pk 9 44 0xf511a3ebb7cbfe689a26338e130b3191b079371f2f13a5e3a3c393278ea0cf9b0fbc46d7995747cf7c19b68c610b57bd428cca62342e36a49276a1ee12b8928e4dc24d74d4246ecd248bf6210c9a2b2f54794a98591a744d449194c66597052bf79dae17ab1c57ab0bb3514756da03a1e8d884244ef7cf546acfd1b43c2ecc8f9ce70b2e4ba6ebb1448c66535283ef46c92e15291dc8613b546da9816ba71cd21bbfef5308344b4d8305239937097f9da8a8df64991af35f0ea95deab7ab6c51552fb7d4e042fa380985b6460d5d87d55061337a766c2df7d14bea4b3e76d965c155e61559cbfe37c19d1057fc2de6332997d48f1d32e8d55f783e9722c3c75545f474d92602e17f15dded40f9940a94bee72348f047f4101aed14665f5557bfe1683eb15))))))))
(br 106
(br 174
(br 133
(br 156
(pk 8 26 0xe907256197c2585592a4786c0d8489e12cce10b0936793ac3f5c22890c6334ae6bb6193f7c4da3b8520f8777d9907b793e33966772b416aecdd871372adbfa2736aed7f4218461ba75866f4f90ddf54648a92e753ee71454e6f3db7626e83e49bd7738e3bd0e06fda5084842519a1daa41c140de0f4f92eb343cee28cd53866de049feb35e32dbe74515dbebbcde062e90b2c584bb84d2bacf78dceb33695ceb59f54c37d3b25d1228d7cd2ff9c86aa6d7d0b19cbe0372aecd68d2cc61fdcbe77cb05235decf0b4fc1)
(br 155
(pk 8 28 0x191d2367b24ba1de7d129bbe4d8777acc5947ce69284e9279ff3c59a1c279d11987c30a13d7464baaf20546dd6ba00713a9d85b18153e463ab244e4a0a8776c6a1d77851bad99f8c67b7a9079f432d8148f7a259c8560d52ddfc26518c74e118d2b09ccb734cf3fe5cb7288a14faddcc0ccfef8b7469f592cd3e34c5983a248d7f1655a0c84fbbf402dba7d6494b73f90c544ac31a656f5f7f85134e621f8777b916454c23ac390d863246bb7e2c83392b361b3c6f9be4b7f371fdc96e8c9fba73bbc78278e21da36ccfc972191ab993f0f44b9706d67928f13a9cee70dd9ff41c754fad84bc1e5bc328414129f024c2c353a0eb289324944eebdf01be97b587234f9dd3b13b3fd12596f13f3b61ded2e84981f0f0ecee892fc9e0f19af)
(pk 9 30 0x2e9f1d0566f8bc6892dc592d68b093eeff47c73ade65d79ce8deb0dd7ef734bbca6838648305d2b70484e0f5e4d4e2a5b86ff4576150e5bfcf739feb8cc32d20fcac71f8c56e1dca0e31bbeb6edd6c5926ef75b479ef5e698fae3708d38785771b7877cf61c972997de32be5a7fccf46b442c12ba67098ee67ecad643be7c78b677b31ddd219f84f241de795bdb7278ce5cacee87ae8eecf19d74878ddff72e21a1c51557b2dc512aab9556e69b0e38c5843ca128cb9b6f7d630e46b9154b4ee3953b79c70ddcec35dbe85fc416430c826a6bf3df78eefa5f4789db092e69c39bc4ae72ee19bd6d9edce5f58badc856994d27b5d610c97cee698e5863abb5bb9ca99252e0e2897c9701b6d87325ef158975dcad3d997dc557bb09bdf121e4ae76197e241912b9cc2a75730ef717c64e4f683df3e8c5d8c7eef8beae985967d82694fbf88d65a24bef52dd3e2d86af39dbd070dcd2f77794c323ad635d1984d616f55fb2c7446e785)))
(br 119
(br 143
(pk 9 23 0x14e1790e386818e269820ebbfee2781ad53e432b8b324865aa6e59d2884feab049c69ffa4f8cfe206809a8c6d9bb12d6a16ce2f8a7ccc2867c20de9bffe999f19f472242def8294a04ae9db555957ad3dda4db4700f5a7c47009c41ba7cccd4649d9ef05c65ba95d6ba71ac5569f22467eb96a836ead31096d735f97c4b55a0abcfa3203059a9f6af59751c02e34f84f24aac292f0f17432494ed4e24fe91c195b277d2b14787587ebcd17f3459167da4d06ff65a25ebca7e902df8d281b91e68c837de94efb7626f2d61f3c76337c269db3dae7dba667ed34abb68bd5245f8cb259e7635b1262ecd1cc970657cb2f77a8ce6b0a4de08d79a5905a6b68cf87f38dd8c0ce926f0f0d27137a9f9b8adb3f3d95c1a324480d372f21a78cdb64bc49d353abd4a528cedb1a42d3dabcd692042da7dc72fa9c7b4f83692d11ec0b1a4f9242d2ebfabface814592ec7464be8947b645b6f965b6d94ecbe89968936a4fd8956d255f292e04034a014353)
(br 141
(pk 8 27 0xe54623bb27edb68b39bbd4a4b9b505ea0e2d3c427b086dd1bc60b53ff4490185635ca050cad8d3e0aa976034a6d3a12600e24b65fe9f2860fdea760aba25b95ea74beefdf013990a35daadea01ece6e536bbdbecab98d8c711d48c3a92df634b62ad1ae6c690c2b215d88fe20337dde4bf2b90092eb9995de46ae0ca95079b46d34f3c649a305413a230667d94461dfae4cf5bc38033a8225875cb580adf12d74e4ecd8d9bb2197da2c691b95bed4025b391442b23bf)
(br 135
(pk 8 30 0x54cfdb2b3dae8afa5969f72496a33a09e6d529a5be740ab1b975cc143a1a09fa15b399acc9807f39be6327623224092664feb1af1b8ca5bb539f5a201e693f8647fa59f1788a51d404eb1699353fd3faed8d7209e44d9ab1b654e19fa64efbdac6ccb9121d64a368950e4fd3ebbfa24c8f1a7f538e613c91b968cbe3a54f97d121906415ff7f3a05003e4a9e1e1ecec17a9779447362959274ff7e1672a1ed49b1fc00e4ed32e83d925fe59df1c5a205279d145735d9a856a72344cd)
(br 171
(pk 2 1 0x19e5b)
(br 198
(pk 5 16 0x5a39f36c3c0610d5b91cd533e94d225671dafd11a48ec7b20a021c66bd5cabf)
(br 63
(pk 8 37 0x52b0eba23999d49724cca5d23d772e7b67378c866d5cd1b11a7e5dc5aaa10ae8103246ce61b5cd8b62462ddb6a284edd841eec6214732fc401d78788e14498b69daecd46478eb2db78c76e4992f664c6fac1dd75d828c60d55393251886049fbe33e20fe950e49bc6ef2da7c1902fe41e4b5b2c391811fee92e4fd1b6d96419499d311276d5236b9e38f4ddb249d5875cfb910a36d70513e8eba791a360b753ca3c5568f50eef012db64b34e04f09f9276e90c15dcc83fe26a5909ee58b668a102b9a9cb9a382be23399c809c747bc6755d9d25abb9f2cd3f25ac5ab98361e19bf8749fbbae1c86d42d70935c47a778eae97eb95a25f)
(br 145
(br 99
(pk 7 27 0x1ad1db63db585a3ee87b3b34b615bbc9a96cdb972edcc045b031b676a806acca0eb77aca532b009934ba267b688e3a8c5b327450caad7230ea33219874fc26895d3db6d12afb4eaac93157daf62d83696f599f1e42294eaaaaeecaa6d33ceb0e0ad723a6876948c19bb3e4b449a1ef8aecf96c044241e322dd5aa8769459eb7f)
(pk 9 31 0x112553a4f8ea31cdd72e6b4dae61618cf6d4da23430535e694e8deca7c92db235d27dd60db4684d753b44dff921d50a0ee10dc719b884c9bb26c4f2310a9e5a44fc9a8727c74c9b4da2bb44b5aa833a300f6fa8761c744961d7443d696aedc871f5cf20a4b8f6d16a2ee49c60d10cd6c93e4fa3b5dd64df4b243ddd5790ba8e7f5cc974dc15d8d69b58fe71c32e8ae67f47030681ad471d53bfd552d479e3f84f9b9aa6a24976cc3c7f7580d768906aaa7db29bb8414bad6ac327ae9ba1e32933ac9b88ea74d9d00fb73492db4cd436e7c9f4649b761c7559aedc8d4477373287973e23b549f0dc2c4772da0e90349ae68ed706aec971a4eaa86e6afe4d919c9373e16aa6a124b53e47353f8c8d4288f356459d56ca248e0d92e0321a768f04954fe1d349b7a32a71268d560cad3ba047f199ed6e137c47f04f3e6dcb87f021a9b8d2b9a6e6564d83770ae66925d3755e7e88d5c71add8042859bd4606cd0e292abde27c07a6859abbfc6ff0cfe26f89b8dee93ee44de5b9cd07ba496e1c9684b3c5d49907d99a524e838dd47778a73faec4e76d55a664c924bbe2cfaba5))
(pk 5 14 0xdde6b3673cfa3829c71cf79a5c2bbcf26c34664d8b2be74722cd7a5))))))))
(br 175
(pk 8 31 0x24869d8df119dff35867e7d04aec61a12b7b6dcb3ebb77bc6effb72ac06e54dce6e64df2ee761b9585655ae6faff9ace5a86d0d43d7c09695f1fa6d4d9985db6b5af296e8da8d11a0433bf01ae724abd3eb7eb19afd4a02ffb6442c35d823ecd3edb8fb3435ca35bb6c8ccd66d0a2bd3e66bae56e5d6e9b5f97dbe820bee7c4ebaf558b70434c766dab42a4a0cc0db65b294d3022d8d7022bbf760ca0fd0cc29f1ba5789573099645e59f372c2521e126ddb25b929c6ef06fd0ad8643ebc4f63456a9c4ed93baf8c9805c6b62f89b93dd942b5edbc83c95eb9ef7e76a0a3)
(br 182
(br 63
(br 156
(pk 7 26 0x2aceb6dcad11553aacff371c409675cb96a755dd57ac5e3077e8cd66ab6b56ee572b78c5155470072d4c475f3ec161975f15794d573e0ea3f39568d0aaafbcaf5d0afd1453e335553a0fb9f46b55f11c4a683dbcbb4fb69ee24808eb64daef1578c4aabfaf88754cfaab9f3eb7b9)
(pk 9 38 0x893282d29b65c2754e575bbad8d72853fa3ddd2b92b72390ccf8ec6d7e72d3af2dcaee521bbc280bf1064ec674b6e565357e5a38760d126ab45861ca2155689fdd8ced4dd668e195f5cdea3e3838e4cdc3ad970ddfa59a9b45deaf5cc141a5f61c11a28e29b914f844a18c9e0ac64b6b9a6eaa5705ab0e3fa5576f726e65dd5592eeff6bbe38a8e25572158cb47537a876c3738bae597ee65dd81434cb076e6244df2c4350fd299d14d5dde39eb022bd4e7574e555bc0e8c60a76332495f1fa5f124bea6e56884afe8e1fcef3b0d5e0aeac9fef7aae61d834de2abb7b92c4910c660d02eb1c586ab10d0555759cc0dc3db2498762c92956879c4ab2bf4faf8f395e4917671068ccf6fee5f72a80557f5c8723b12d56f88cfbc495368b51f51db44936a1edf3b190cbe820a476b556ba4b808abeb3acbcae81aaa861db9fe8fa92e46a3fb6a0f79ce6d2fa1e5dabee017d3a8d))
(br 91
(pk 8 25 0x21e825d0a46b5caa0d6ab309e8782be3a38fff11980dacb3db419121d8d1f79ca8d40555c8d3cac47e50e79bfd607bd4aef76366ce768aedca2a44816367c4ffb91d7c5d528760d551da71413bdab5d76d17bfd63524478a3a243b5de185f3a9f3491292f54ec932eab877eaed625d827d6aa673842e44da4cee469aaaa395c558d3ec13168c92dc333fd4bfd600d1a6d0524b5a69397591d3f5e7d09424eeb24420d8640cb562825d9f112c9f2806ecba013bee5d926aa24cdcd3cca2596d051e0172fb8321b2fb5025c93ade402d51e54016ba965a4910b6d4e83dad15199770402751e0155e523d78af013a1d5d5f3e868a7251db3c034987806a5e5655151afc55e0debcb)
(br 77
(pk 8 34 0x5f5d9f5318c3bf1c70817b7a92b5bb3c2b474d8ef6636a4c19cf9260aa70ac26b337fac53743dde2cbf832b6eb5d9368d248a8b62ddd1a7bfb84a16912bbd362e859f7b4a66d6f0051e9429cfc11fd76ef248c61b91da8d6cfa95ea2514512b98342b5da1e469fc54d406ac5e4d81f66ab24d764da359e8900f5cc32020d37871ee8d3dfcd2838bc9d8cabef5896403d053701b5034946a9b2344a8978c76225751d361dae6bb068a80b9e7c46835371c48e86758766615351a86d28d42956a6218944782745bf5ae9d7429b1c5c2ef41c93010549fa2dae633b3cb9a494cf6b75d4fbda5916c3a534ecf60d2c815bbe3c28790f1da54107684159ef6addf12ea9a0a3854942a0deb0290c43a1295d64a75db8a732bf43bfdabcb)
(pk 9 29 0x24d24490da0f77b6c5d81a6c3b44bbd3ebadb6c964d3fda7f26c94b65f26f9c49f711c49fadb352dbbdc8928269e83dce5b5d0ec4af7d1056b32d8b2de2c876c3fd2a3792d345269b12fd051cb53dc2a4ae721bad9efe1506f2c1d3549a9e48563c3bd78166e04ad26f3e43c96abcb2aca2019fca621d55bfd14ec586055f778fb4a0bee2d807f562ef12d37556f0966dce14bf4a68969cd42b773b45b67b805f1e15b8b195d365f61b908073bea15654dee5865f4db958defef557aedcff1c72da55071abfaf736c132cb6f70dcae05aa87bbdce6de509bbe2549b909ffeb2d765f5796deadbeb0747bcb190322509bafeaabfabcfaafdb729cb3e555f225cb44dac31b79ccf9b26eac41f863bd7996922fb97d3d66da26180d5a98e4fe29f2f7a386f5db0c8615f5808291cdacf25c3b0581e37d7937ea015f0097c3a1433d54dfb9d66d7d890dbd6027daa158ed5fe43634beef44d5904ef0237469ee0219688ccee5bb25bc8e9d96c920edc9f57f873f5efce619c93d8d2f8e4ed41ab03bfa06759ca18edaf7a8774dd5604d2bb7d2ad7f954765f15cb209ca9b5e9))))
(br 98
(br 217
(pk 8 23 0x8f0aacb3d37f49b3e234849f67a79eb09ffa3b7789eaa335f96dc886734af6e518da227b5dea1970e7e95dcb6641ca88e420a059f41491e311e6c1a6f3e2d7e87182f55f818fa3b19926aa47410e657d920f5520e86d919bea0a32a95406a58ceef78c42bf25cca828d76239ad939c77ee64ab190d74069f1fed93f87fe7a95be474113d7c01fa6468066978c3992e9a8d907a1fe8ce6a287cf0da3c6b0457d9758544247923977b65a3ee4a3f827b912d74b2033fc1cc9e5ca773d636f96dde335f8d49c73feb4123ffc3e92b54dd7e0a5f0acd126a9674a068191ceb33cb2e91bea9566bf7fcd5769b10892de5f53)
(br 203
(pk 7 24 0x41dbdb2532c9ee83d55ba312eb61b995de23bb3b5bea17a9fcaa145b6a6b94f2c21e8d544b070480cb6df5082a3deacb9f01b2359a24ca72df53bc6094927c56d7107535f68801ced529fc8d12a38550fe7119248deb)
(br 210
(pk 8 29 0x854ac3a9ce8872cb2f18d337328077625bbdead93a66b9c5d41539a79d2cc920953b451d1e5dce606d7724f6cd81bf1892b6ef006133e4fb4447cb06aed66656c92c9bd5fa59af9a2c3aec94252da244759f395dea5f7188e2fe5df875bc5980d7ed946ce32f9bd36253bee3eba603a874d12b0e5b26eca365f77b9c5fa14d995a82ccdb3468f4eebdd1e256481b3e5b7f1f4a7494d91a066b849eba4a0e1b16f64bbce34f7f126427d06c4969e7f29b0f664daf81b4d94ade4b2d32df5be1d807ceef6795c21257a9fc7bf7fcd378df7e3ecd25a6c12fe80cdef7552db51057ea11395d3ecf24887d3ba5435a4234f472b94ce8448a9d41fe929af366af71a79abdd7ce7bb1be6a3)
(pk 8 23 0x1ffa425255684e48d4d7b9d3923933e4fda78e2123278d9a951e0d40cb4dca6d051f0723e6b5a5a6ffa6a375b2c64edfb8b4d18e75a71c853e125369fc946c49e932603a68937e155f59d0fa63260e24e1c3a49cf5099e4919c0682cb73f30ffbc4d1eb4f893ff47bdb7449884e566107fb6cd7e78ed1499e46f7d4db9c78f071297d1e8d9fd439d971ca7cffde23831b9f89bb4f9dd6a1fa23a251ce82a94af24b8df35ceeb4135490bfe85ffef3ea094c8e33239f084971568a9dde53e1c2474a4897ee12e3303cb107da766231be6a6dde72b35637baf8a66fbf1be3d645f59a6dee74f3b0e2516526efd9))))
(br 91
(br 164
(pk 6 16 0x68e80c4b049a16bc81a8574076c04a490fd2f89b50fd2f8ce7c68896d79690cbb6eec357b94196d1b43627)
(br 210
(pk 9 32 0x1a040d10f18ce3f5a9957e9b8388eeedca473244f5d9a4de84af7a258c92d0da1e06c941af7faf51934aba8d03646bcfd6f7e06f95a2a73a68877e95077f111a252c9244f04a33f5eaef1443f8ca3b16a9d8d330c397f929a95d05f7dc12db5d3ea491ea85be49a66e1da1bbb360cd1cd28937aee9b06bdd4ea5abd7e0615365de5912a38fe473b8caecf782aaf557cfb0c2a234080d057dae3af8ae6aa897d971a625a480d62ef24c1977728354edb32b45b20da95c26357d766a8f5fa98c972c1c1d4c95f6c9d0220fee27a85a2656bb5164f7771d87676f883a811d13d3b9a1d7c51caecf7d324c97c565e991d34549a23811950b45242eaf9d679ad474d47becf9ee1d9a4b5259cdcad9bb3243bf45fe04d4b7d74f81c9868ccd26fc4f8d7912d757965ee662c8ec9411e7c42e506994699ab6d2576a50e6bf58926a7961a8ca3d9ea56d)
(br 178
(pk 2 1 0x1cb5)
(br 203
(pk 6 16 0x17314f5aaf090e0d7a8d332c28dad431b55b9dad9cb53a7c7556ecf895ca7363264a1fda952279c3365fb8d4744b4dae9b49b19d9eabde8d)
(pk 9 27 0xa90f0172b71c5e46c6e44db4dad395f4ac7c787a946653127cae7c12cdc87b910ad312fdc09d41552391a33064487299b5f49a3a4a01c3bbc121dc8fa579c8934bdca65f9f4adaf21267c9fe7de822d2fc3ecc029ab3c320e12beb5e5f1238cf476d19c03539b21e829a9f5bb9cfecb72b5291a6d538b386127bd78cb0232c0c8f4209391a9434ad68281204feaa41ecfe9ad391c8ff4daca3c07e98b3e73ecdb0c92ee32e867ccb5f908cba1af3a5b59e4db7acb5333d66894797c555e33d9db1ee2129edb9df5423fd5ebf354123405ff0cb65726248657e46885ff71c49528091aa17fcd3ff7893f9e648653ed95391aaf3279c24db7736dd0bfee190e2d2f55520faf41199c91cf7121c0ec66afcb02016a2261e8d61b9c3549094650790fbc9a7d12a715fa2cbb832da0c895cea565c799cf3c24e73417d35532cc1fe93969f049dc7a73ea64ff7b65d2e73a4ee49448843278ff4770ea335e5a6bbff39d3ee4fa9f6d2be3cd767928db87bd00d37235c2573fb03dea499c8a8d227fb88eda2cbba3e6e87)))))
(pk 9 26 0x36d1cb32320f6f4d98737a4b9c4b57ac907878df8641db44d83dcc83b2c944750e8eeef54112aad96bf35234e19a7f1bc8cabbc92eb0ef3ee564fb9581559c2920b4cabf7784f9a7f23435e67fae0f0ea6c3c9a02866d190322adeab7a64323497739b536d129a36a70900815bd2948d1c49879d55943bf9b775ce9b09337378de4ac0ae62b51926b178cee1bcd104e8491a01eb211fc9b078d343cda4709275f129ae60372e5997d6b7ff809cb3a625348dc3d75de0d234de2ae74d9268464fa63564ac90f494f261ecc61e0e8c03b9bc601973c99b107c9ba20792b46de9a7d048eac0e22aabc3da677779fd73ff9423fd4a330dd1b2325108959a7859eb6f4148e468cc94924074615287aca6a1c668953e1c6b36b984a64edd589b43b6c84ef1439290c9246a746d5769ffc9e2126dbbf484ac54e8357306e0677fa641f6c495ba35d3ae7c529d5336eafda21a7c1d4ad248e6a069199f3e4335b73f9fbc53e7f3a49577ac23436acc5be330ea1ecfccf2c849663abb8cfd)))))))
(br 204
(pk 0 0 0x0)
(br 166
(br 120
(pk 9 32 0x12c777ddff0ac662706aaaec136a37a347bef5c9eda550ed8c36283976aa469a8dcfb16396b1bd0f50a0eba38836028d8592ea75d96cd6aaa54dd048d3a47003c4cd566ab2332aece5077fc73be6db58e6c5de82b9a99ff8a29974d1995623592c9a1b451946bdb53a38ccdebdeab7c726a1412f11c4f9afb91d4a46ac449ef9ee7446a6af55962e76cde9789f2f0d9ef424078a1583f9f8e73dc5ed94c6ad64726f7c30ed82fda76a0e5923cd1be2da605b79c25b9a9f37fed0f21f69ae68bae20fe127e47190f5f71a6fb2e61353fef99aab299ed3fb65529856685146b5fda0e239bbf6a7c365dc504d15ff47236b335b364103539bce574cbc393a102f0dba5aefbf68c85a23a25622f136938a1623e341dcd1d14cc2470ba504f17d453030d3f1adf6a5537a94a8d4a6b152aae091a6795e512150e65749bc687aad1e89bd234d6ba62588d5b13a1e475d199c80d056234dbeabeb)
(br 156
(pk 8 31 0x979607349bee9e40197e69a646be566ba236bf7cae579e7ebe14cb020ed962c6fa9c313f9686ab0d368b093f04d63df7da8a42d19c9bc61230189c47763185aac6f1df66a487a314d7984d71734cb8265b51955ec3308cc1db7b9034a5acef4694423308153324079c6f8340bbd35a28d9c91aaccb4303413465357b78ded7e7413dc7426140ddbfee0227144d631abce562baef55a09a90c8c1ae75cc3b87f08128ec1c997691ef76d72ca453a2cf598f7cbdb0d6d6eb0c2930ae7ee14bbab095c8533ede5def1840aa49f6f559aa3234cb53aa7c482f88dccbba6561ae6b75d91a28984e554d6ef47)
(br 102
(pk 9 28 0x1874393fee045ecf3297cf6b55099f69964e6c44ac5fde234e4c6547ffc8e7b91a2f5092c11bee8a1d4bcfecf2cc7bfe475590cbf74cbafb17b0ea16faaa3d48048e2f2fbdb67e17daa87227dd15ff2912b12b58fba345f25a05bdba64d9f85e8e4a1517cbd748eff91bd6127ee2a1bb848e5b353b5667b48c4a8a76885c25e8212b7b74f7fb09767ec3bac2712e58a63f7911f7474cb239288d52d657874a554bbcb83c86ab3523849347f17d1e5e9a16d46a58fb8438cc61c387624ecd2d2cbbc2fc31d55811dec32ac797b5cbe165b461de07dd96d6094bd6314334d6bb0cae1647ff0951e28b0c25168d0cd0cdf4d1fca2c3359853e5f6590c7428a3390b17cbd04f7baa46a468cc42e1358eae91a386cc9450bc4ed1c7d57fc3bae43579eeef47a97591a7bb5858d70902518d7d63ab61870784bacd62ffb6f0b604dec33d91ca5565f358f6d52f53)
(pk 9 23 0x3eca28d5633b44e09ca28d04e7e1453df2cf76a22bd785767b29235bc9b415306f54036a753be8a232f006514dc8ecc52862306ad311c1fc26f299a29b235148c61095a7f63f8beaf78ef527b97f2c6a5e1c5378447042f533edbc233082b2f84530f259371a81f59ee87a342f2ba66541dcb834120acb6f91b54c3b0e283541c341cde5e4d20e8c4fee61c520f5d9d89148a8c935089e824561658de54cbdf1181874469b9acb24c57ddd6037f690b6cbc1bc1cd6b62337de247824ea6fd632df79bc8389ccb145e111e4beceff47d537a4eeb7206b5090e83a2be25e43d1a6c9a467ff6c4a3bee229448d488e9c28a348ade237971d16bac1e6d327237ec6b769ee39469f659f7de6a5faa77b845fce7fddefb453fede83a85042f35f5addd26e3cfc254786d55f65ea10eba2095a6a7ef2d9df35d6bae72351c5b23919ca1e7f0b75ae9acd48dabcf))))
(br 156
(br 90
(pk 7 21 0xd71fbed6f3f46c2c16f381b892fbec0b764a629a4d2d1bec3458f35bcfc2a1697df605bb25324d2d5e230daf6562e7ed394323d01ce4be1d0b456b61987be7d49915b4967b425b5a4a847be485b5d1424f9f7cd7b99ef865cd0c8f5324e8835b27eaee90edb7492e3b2e5929a2b7d42fbaf)
(br 182
(pk 7 22 0x161cd590c75ceaf379c2372e7f13da7de20cadcae70706ef93631c4656e1365cbc60296ddfa5255cb385f2ab578e2c378da26f690a8e3de16ae62a9dbe2a179f86ed68a2cb01834a5ae71d86bb72b2cbd89872bd243bcf1468fd7c734924b2e7d0d97deeaf65c1)
(pk 9 26 0xd7237e9fb4ba767edf2acab30e1ded50e80e166ac7f9d42a83f3b0c04dc8e4ab0e0f1b57c78d76157b0c261237a07956e1a105444b0b9c5489257bc79563b278a4cf8f42c36face88292ab229e1c53ed4ec975f23652a7ba5581c9ab8d019b5f58612dcb942d1426df31b74c64c070936567f975935673a4c5d8f3790dce8d97ce5f260b44a49e1d42e9010d8e7f6aad5e82f71fe87b0edf5d3d87b2fb1ecf9611a23784cd634ae5f522f9bed26f5db0dca1632a7d06fc71bf3c03156d1eee84602c2a6298cdf6d937b0e9ae55e03df1c510dcf6bab9b7d12c39a586252f80839a3aa61c2ac4b961cca020aa112bec37fb563e38767a361157d89406af2f809bc61f8edf148502b4ae9b2f630d0fb8a452079623824d57b9d5661d1c51f415ae5459af01497ecc30d8f7741dd59f5c8b2662ec4fa7b69ca7f76f8b367e74af81342af9689a67304c50b13d88ab5c61db3251745be1349)))
(br 180
(pk 9 30 0x2ea2962067282ab2e8ac4b552984ac96197dcbc8f2539163b283aea3dbcab14fba584d19168413d7c1be8896695d33280d42ba4786d1c06d1c6fd70687637a9709c8241bc94bd1e094beaa2825872ab080337a29792c0da3cde25654612d1416b7d9e4713d056cf717cbd04a8611c5768c8e8630fd09586037b9fd1e473dbeb7cc3355632186c4de9a5f1555895f542473b54b7a7360c915bdea7213448ccdaaaf7295594d040c92cdec3129554aacc3534611e19fb9e1338e8eb226d1c16965dc28f411ae8f561d82ac41a55a98ab24e6cf65744a85c86454a5ee6f6b0241daabcfc169166bdce5be61195391744b200f6b1aead054268a3a48f4f7d97cb2c389dea32479fdaec30cd58d693532f1538a20b5f10197cf1b59fd5576e524954bc8f70aadd21a6c5349b7d1c6b37f0c4e6d2937e88cf6f4790c5e52aab9bd5876f9b48f5941b122f38f66d1f632c3a92cb466818ead768e1d83554b2e47b78a6145303709150c6f9adf179ed52e722d2fa44dadd4c32e496864a832ab4d8ab7ca563f42f29b0e82ab7d2e96d76a76794d55bdf658b912d19a5a377)
(br 120
(pk 8 31 0x7706c86f6be4cde7b4dcb22f53378ac46554bc4bb6885708de4b0b02fb9c819297c2fb7caa96dbdca0cf9f89df26a72f13c773aacc230aab85f6f6fb992f4d14d3f447630660e8272aab12ce1cc389a302bdded41cb2080dfef4b2fc9378aad3c4d3daec382519ec32e64c51ec8381193dc136f538c7ea065192d2b009148a094ae0bd341dc2259c9bdee1685e6129aad9ccd2d761c03d961619712bdfdb095c1a12eaad2d2d964328af6b2c4b5d8bdac0650696ba61dacf1c26591afda72a6095db6cde8ee328d1c7b7a975851669f62a03558196f6f4e5196c6994fbea1238966b4deb)
(pk 9 29 0x327d04b53178c915bdb6d114c86ab37b94d99efa4a3bd7b9cd79a29e182f5500fe89dce0c92e7abc39fb934c2c9528c2cfaeb33f2dee3329aac114c5e6f47bdc08538afa0ad639c378cad8192557d543c19fa55ab036478cbb99ff68c6f455917f24fa4997d5603758a9ef44d761d3586db12b2f4543dd6ab2c9b5a542df659ac2c06240d9bd2263c95bdbee6f8dc5e16133dabc0406d1a98a6df8adb1288fd31dd1dd67b94a965b6f9fd5e2a2f04895e9b2df48e6d27e49bae08ee8a3b89bec1e76c1376317936ec5e99a7a0c1df2c3ae9aacf68c127df58c28232e7da99be82d175a39f604ebaf47e48d12f7c895b67f099ec8e02a5ec901e5a2f91c530575a5aaae72d896288fc2726f7b9d701c17fb8115a477592c68c5f96b22be9ec52dbdbd4120b4ac46feb2bfe9d755568c17ea179ec0914decb9b88d158471d0424466fb24dfee8a05faab8f1ca8761a3c5ff730aac2dbecb7d75807a6e3192cf73dd498668144b1d7d6b238ad05f8a823721aac699c82904bcc27ba59ac8b1edf7d025bbeb9ac83c2bc6823def466465b0adf4e51c5b09396aa98cdd)))))))
(br 166
(br 98
(br 120
(br 139
(pk 8 22 0x537b97aff723a6a7fe2a955daed6b243b15143fbbd454ed35a74aaf7facd326b7ed0788c4f878aab8bfc9359fae95e42c676b4592c7cf14395d26278e629a95ac28a347fcc7509aced1149ad84f43cbfd426b0fa960c498f6238aa5759c9aacd5c47ee1db5c557b2e46a0f54564c5a2ff18fb35b39a4c3e74fc89e5926e1e231d570b324a8a6ed13846a4d36955141d383e46f39347425a35f627be5149a4d0038c87c75768affa322938f8cddbd233b5a9661f35d2ae64fa9849a305455b8eb943)
(pk 8 28 0x1994e9cd5154a821d67b51d3b7cd68949814e859aa0f29ccfdc87a7e24c5eed67937759c8a122729f13bad32f94520ea67c8dc53ba29fd9d39e5e35964371afd8e5f283fa76c24e03bfe6b1ac1c17e7b943c9f893a733e6c474bed577db7c8d510b41e6bf71a61f70a1e3335018e9da8acf20a9eb82f24d4d9283cbb20e79ac3b4cfbb5cff1351b7d4a6b758ea296d543e7229be4666b75a6a280d7474721f7fd1a39aa18bab74570b3c8dd603392962573053a5852624e6859ae882f537b93f14d1d07a1e29aeefbed511d0ec66d7688c9be3da932da6fba2506823fd66433b42caecf350ec3283cabc60a26b5523a7468d72fe7))
(br 156
(pk 9 31 0x26e13d3a35d82b78dfe3115d08a3406ef354120d1c74068e80706335543cb0e94349ef81261da3ed6d25c46cb1f68c9bcd1d0e81a09a91a6d430eca8a768aa953791adb6b35c588364fc94c21464bb084d0f97d3ef1a2575ad4341a366d2a466b552349a14970a8b411b68d85482355463a75f116580d76388931d9e38ff0079ce36337094eda53a91d351193ea4de3a723378d7551fb37f3cbb09f70aa7c8d5c578f14fee53133eea43733f2ccbef358c22c658dd74dbf720e1e0c225c9cc9ee223717feca70b23292ac3cd3dc36292a935bdde1652e1358e9da475f137ddb4ae6583e8d0ca7ed30e1225cbee9d12663ecffe1f50be5be31bbd730519f0adb648343b198e8f90b54c70d343b2475a24b8aa4cff8b11c11b735428d1bda9348814843d834291aefba6b09344b3fdc533423de8392ef89f2d4ef0d3dc76330bcb051cb6d82a1e3a8246c44d8df11c4e343db7ee4f8ec8d19a0c8c0c0b44980cc7289ec635cda222f1bbcd63a6adf4d726da39281db78de0b44e0a6aef0b726886eda11df36dbe1f23524d11a826adb32b46ce843ad61d3588d4cf98747e7)
(br 174
(br 102
(pk 8 24 0x1f2886ede0b5046f1643d07960a65f799ea459b78e9bea435fbfe8737aec9344a0fdc54b21daecd20c9e11fb94abb0e59bdd872cbe3edeb795c53bee113dea7087ce90f6109cbee46637f8c060aaa8268b5758feeb1d10a347686d0c9a8e20d0cc2a61da7b4a4b776d995c7b494379e39378c3b6cccccf4b5e306dbda2128cced1502e8b5d262bfa667e480af75544929ad477a69a5269ec9df0cadeb2c38a49e532f)
(br 135
(pk 6 20 0x6f8189382d6a0eb19c8a91987c91d70a36df1febe8f2d806c247964cc037796c1272b36a2fa5dce2fffc9a4e57)
(br 96
(pk 8 23 0x41d183fce1633138beed7a88e0dbc6faa5989dc886ae0387dba344e035da48705a1d85a85ce1b8e95d566e82ef1de8c06a61daa69ac255019c85a0b9c8d75ef8e736d1db934abd42d96118faf966c24d8d95c83aa27075747caeaab3eb26937bf7c66a429c1a6a3966467b464ded5513d98cdae576f88e47d224f0e2323e896659e5b39a24aea1d67ed77486d922877a837b592c39fc54ff09d43de864f18d81bce359b3da11c84367b64b6d74d6a0f580d01dd21bfe84f6bf837de88e788aa1b39ef15252f)
(pk 8 29 0x9bd56f7783664d123fd74933b4b61be694ce5870191ddfed78cc98259a3475c1a6e5905a9a276b1cb3522cdbca574b65496a9cde2aef1394b0f9cc169bbe2309baca847c519a37b9411ca9b7c41c1d1c1feb0672d384157300f01bd43e23522f9a51c5f37cd59324a6bab3d1339d39782b3401a387d55be76aed672c9a19dd9191ad45bfd513f994e7e7246a1f3cad8a6648b28dd6ba5b2f0da18663fced0561edf2cc9e8906d74b396854ff018b2e50d1b478dece6b661c24d415c9cb08792f1a9c789922f4123bbdcb8768dab18dfc953ce24ca6cb570be5329c9598595f164a25b04858a89c3b199491a76d3a3cae97024e476a3611be6c4b5bc1b8a9ed26168215cb25a4b77d67ee9478e4d5168a36768bca78978061b25))))
(br 125
(pk 6 26 0x50e6f419a8d5ac2dcedf24ced4531c466a5e0323928068d2c9df58c7235dd6d27937a7dff38c9723bec5f923d5bc1b23bbfc659aeb09d6d17fd7ca79ef9)
(br 180
(br 102
(pk 8 30 0x1b344aa132683c8d35e8937ece169413451c439f32859d2d75ba65e35d448a265369c8257dcd2a8216a4ed014d44e289ca1b848e769c66b81bd2dabe29279a22b543b1984a2fc1b1c25290d831a9390b1541198291caa934fae96452f6b69664f457d9780abe4698e82e15535239da3324d188d659a92676a84daba2782532bb31f0e2970b7fdc5229d1611c263a2ae90c548e4a6157)
(pk 9 28 0xaa46d172e37359c9a41b92cde594598dc8ce45e52df5d350af8ca47ce0aafa7c33f6f44e9e5ceba6653950824fbc48d17c47b330bdc1d950a745aeffbdd1856a9a28d01b2f1561dee46928c392becc2733cc1c0dc0c550ca4ae8a1fff6a0e3732d99f61279fcf203da67e4623f73dc9f454106aa8de84463e18d74df3730bd58dbcb9012c77ba879ca7739da570d86d351bb0e9acb0f8717249bdd842a725b73bddac17af8fe86c382d1528b473a2708f8fec27f806468d02f50f0761fda769662ad67b56dff5d312e0dd7c3629468d73e68aba79076c1becd7eda70bcdbce20cd76641b923534b3e70bdae8d8e1c837fb0dd0b5e459b0c785506464991c0da84bc9bee6b2349664252395d55ce0d8bda207e0e6f2da9f0976e531e9a361c3b1291c66e4d64d0487652b987d572e6446cf24d45150fb2c976f94aa2092097a794b5877bfd9ce5b6135e3ee8833efa7373b39ccae4c41c962f955c988c9da25704e57eca79f0af3837fffb4532d3442478e1b37910f44f6f3837d27dcf28f59))
(br 186
(pk 8 26 0x3ad1ad16d91c37419a83e8d87454f9c9ad9609ff3b5c6643eef1883b307c97f74131d929a9f61ced689b57c02f5fba6a7d87fb26a4ce77bab8e5ee4649becbc6d55418e746a907d19ab2c25b44bc668610842a437236d91cc26d11b8ecb36e6ffc396f029af591a161ba298e7bc13af2c35239e4bd3e6b239284994ca51f156ee74d1d21a7de327d1d04aa107d323c1c749417a0ef4935f73985875bb6d19ac20e8dbcb91d4dd96b711d151edb9f27d847397cd5ccd632e4dd046b5326ea5e37b03e5e7b4072dbfe9adeb6cd6f1bd46bcfd6379acc9a5a524336f9c82aa5471f0e73dcc6565cfac8c4a8d9926bd475d66b1ab69351acb1bc4a0d8ce7c68a1a99486f2f908e3ee198d5bc935087c82da37fb9ee82a4a6c3becbc31c955c836119)
(pk 8 31 0x1b8732bbec464f6b5e324c1ba344666de16030510ea873fc3dbdd603f723a3c2bbe1bc521b833bfee6c6290325c944f23bad142d1e1b148976c46196f87c8e0dbad32b211a32836d1a91948246f0d80f9c3ae732828276f9a278d20647456d9b4b246bae367d8433b55519f6d42dcede8db7d1e037c837923533d1b1c6f41aae58323a46e7825318e83aa8648c83534d615384b3dc776c471929032164b7f658378a3930f84e3794b2f5c328a7bbf803f6e64a1eb36f7d4ebe5b)))))))
(br 170
(pk 9 33 0xa43185495dc29a29f7462c4121d5ef629a9198a5c8510d7da345358665e06afb0dbc8a5e4aa127445e5371c45ec350aaf7a7b18c6e588c2a5c2f70a9da277cbc62352a1358bce10fbdbdd865f0dc5e5bc636965886746b30aac5e042c8eeb22dcc5f0098e087286d71d24cae12ccb7cd632b1bcbc46920dabcf7c334584635b88cc25f8a55ab22e58584353822924c04ed6f96e68a68e7b8b65e9e7aee8bb0a4986e5718dc202236f4102d4968963be5ba3bac38e59964a9ac73f82f456f3e287a189e4549886f97b19eae15ea129f1435db0c06eff00f18d42e447f66b0ec9a69455261198deed0bd1551745a575d326c38abec4f2961c793466e1cb3d434ed41e9dc1bed3706cc2d74f296b3d74699caecae27b8466892faa9245fbe45ab4135caa8d74669a493947229bc4f2ec348d6c5546556f308cd9682dff7ef)
(br 178
(br 182
(pk 2 1 0xaf6f)
(br 74
(pk 7 27 0x4343527f758ea29caa919da5711a2bac75f667cd6f06c6f639c24f0466d78de2c9a9378c6f2be19deda1ad7ad90756749a926c2779a985564627abde3028230b0c49dda982cbbbef89bea465efd5419bcda2a7ff7)
(pk 9 24 0x3a9112ca672baeb0f26f524fe7588894a4862a992fa3d9453a206fdfd224d9fa0996df219b2b8a4c98616fd8865416022367e2da2b4f00a0884fe63b0845248c826cad6d4c709b51f1405bc5f3798e8aa4efd14ac679ee9295d78daf721f8674b7d6c048faf5594c9a82867b88716ee894ed2edee1abaf2d34ebbb32c598e573be29da6d55ad8372522b78e99aa48f29c314dfe790d80ea86d95a5616de522896dbe6cad7c3a908c7ba67f08954783a9a792562cf59a3d3259129484974fef177b65d052b29e2d0447512ac4a52b83cdab3f3601da3062d8d5ea3a7bbd3265232b85fb9342d619c82db4de531a8a6b7143b05a20366bd4ef3683b9a53144404220d463785fbef4452d50a689556b99943cbe404d5c92682413a23532c5de826ffb9c94b09a2526f3696ca6b4c46edd301aa4efcb7cadc2ced7d9a95d55741e5c96cde4dc936f5ee6f55115db68bb8318fd31422a683bc804f693f8af70b491a94dfe87)))
(br 186
(br 50
(pk 8 27 0x1eeef57a691a5b6b9268233268285b2161a3554e9da570a97c75048d4320c34c7043f1509260a289aef95082aaf783e2c3ab6b76f06e52291d468cd5628a088b69ee0b6d6a23d1ad16b0e60d4c1d29837ba3c2cc2ab1295cd628aaadf2c1f14f2d1c610e21b3dcde60c8d2223288610d8f236f7844def6088de84aa46b5e1c993598617ee045796ca6768cc867fd8747b3c6732de37e891dbe2dab9df962532653147b017caa98e37e888a4893128a76ff110a5c9bc1a5319a3126df4557094797d89361558d6dcdf9a4506ad9375994d1466b10f2ef3de1c729ada5b9c884a69a520890ad879085b41a4b14d05a2f777949b5ac46d14d492f)
(pk 9 28 0x5954bc75346b218bc92023686c2aa28a461ae2bbe0c92e475d634f0eb5ad884431b8b61b1abbc66492f6f06fe16b7b33d84de492deaa276bbd67e4b0bc6d0d910e56c86a624a285808bf6562bdbc9ada2b1e29845b068e14da7addd6471d17c5f9ada8a75a34928f57ef8c701570d6de37f7b5c748e024a1de55ad156e08b494bdf1229c5a222531d06d34af96778e5345ff6638e60d54a6220da0a28e9ad48ae75a196cef6d2f11086e6117e1c9a6a2246468598e41b7abc9a04438a12935bfac83c30ab0f0e4d6d0ed8a995b3099756391bcea98499e34f75ad8a9adbe1d9bca91ae3c24c8d2fb4f59b7c941bb79838cc74d959084bf26fab8e5dbd5e2d812fa0e336fbe4f653f7ee3dcb604a17b3dfac5e011b97c2f253ed1af90e212451b7ac36222e998422a42c2de1b903714251b82387340dfcaadf6126b62d024ea5f178418f0db4f2105e48949ac09834c9af27b7d9d6923597895f2efde679))
(pk 9 28 0x19e83cfeffa65148e49bad6d86c3a6acfda229a1886af6f20c9454026f06cafee6d0759aa4f7114699e1d532fbe6123b8455ee499b7bc14a1ef88bc6b109cd044cfd67ec391a6f2bbd8aa43b12866b975b91cc2df0f6de7475559572c05b3548a6fe2db68cb9a7f292a3f8af5561927ff46fb8d48d8208797becf44876479a27858d63f44d10d95d877b96cd1610968bcb8d51a37a2e18deed31c436d16eafbc6a9a3a7cb794c0804def75b8ed466a2903687349afe414d6387572e8d15688f65b41e19355e022d56446e33dc9bd966d17cde520681a469ca90ac8d0d1f3427ad987ee16d96caf9391797bd7aac5f6105abce7ac395b531efd7048a7cb2c163b2911a7572f34662359754a645688abbcd518dfee823a37157bc9564f24cc2df2f1ca28bdac6f179ac080d290be24774587197357c436f1aacbbdcef5d8ea3414cc9be686ecb4561cc7ff8c3ff85aeb3be095c04a631caade53394122e5bdc74d62f5ba1fb1666b6f79fa0f126048ea13d9156cc2df2a2a60dd8e50e5e378de37d149)))))
(br 174
(br 155
(pk 7 27 0x6f2d92a0c3e2f202eb0b0ec8cca6f4ed9e3a7baf6584c13ba493086bc18dea465637a35ce0e7b276ee8609e7743d114c78b9a76a4750ac535e49b3cbe7b3bbf814f65b578561646ed01b9eca9844f3fa1828a212e079d8ced5cd6e308ac3bf178c435b448768f0b29fa0eaa5ee1d91dae769265fc3)
(br 163
(pk 8 29 0xcb4313c075c9f9a4f676378d1e769d17bcfc142ff88ea09377ccbfd78d1e2f7a828366fb0b0e664dc17e79cae90c96a8ac03bb1a65c61cf67139aa1281055d098eaf8862567a093f6b8e8e987d1e63ae8bec28c1dcb11b09a575545e5fd12a99efeae2181bfd3aaa1f3d8567691a3c5eee2300d504bc67716f7a2b46eba7b2b9846756178cd25861fdbec94361c435b67a0c7b75febd4c71d507aac492f3b41fee957c31dbe31865f1e7ae88cc219d6fb0c5e638eabe2b80aca98ee639da8faf)
(pk 9 32 0x2ec2560471186eb3d0c02be3a871aa01d12a95559d625686d625637728a6fa147d1d54e3c1bbebf8faa61f55419a42c67466e102389fcfa0dab7b4beef1d5ca0af6c307b3aeb12d0dbc65a03a1899043eeb0988b492ef3d8cc0b1ecf2f7b80182662a01436f97d12f8835ee1d9bdae35d06f7eb4786e7426179a1c940a2982dd77b3c533a6ffb8a6fe4afd42a5326e74fee117a3cfbbe55cf24bdd865f727d5d161bc094d1e25ae6651bc5aacc28205309ca089686cfaf208e9df0ec4f448117bdcdf8f3a6acca6f12ce42d5ca43a9da29d0e158d85065289729ca99deec53bad11509fae15d4cbc537b0aea614530aa1fd3461e103fa59e769cfc54f60b5e3e95da2522f0eabd773cf6c31e6b99857a91d5b2be18a45e4a41be8ea3a21bdb5c7b05ba156bbb44f24c666790d4ccf13d062510fe98e332994b5cb2261761e4aef5d99495b7a5e578bcf6a1948cfc1313d24338f14d5dbcba7d53157297d5e4319d59f55e2987fba3)))
(br 180
(pk 9 37 0x2b875c9a16e6dd4198eaabb524649385da4981a5dd56b4c7051500f01bd428fc5c22641bbcbcfd0d761cf33f3bc483718b7ae728f70f2d89f3dea7a8e367a1ef583aa5d031ed64c74621935ed6eaa63a762d8962a900cbe930868cd29a76a48be9bb5b788d5c45838f22421aebd507a241b3ba99a5735f3d3772aec0a93be08f85bc47151e378507328aa858c1b2d8565724dbe4f3c629015bd0c26be8f2d95d429baec936f9257335b90938a5723c335cba8d8406ff348de3774495a24b6615334ed2b926cf0ad86aafe0adcf2add3dbd414fee12513ce361834e4c2df292f05f2f2dc521d5846156baac184d0cc7658b6c22f5d9ca14fea16f9acd153f43eeeaed4aac5316084957291d8f506b5cbe8f5d457da3358aa8a8cbd6e21e583647b1c6f773f9f6a5f48b0443df3930aac92661fd545e66ba6913cba69d7558837d5d776ba0f34897e221bee8886c29ac32484aae17a32accb2591b849a1426baa59c89ebe65912be8a693952d864955ae89e46b68e2f89abe4a7cbd926b9b2cabf512c3412495cd2833f84bbe6bf7)
(br 186
(pk 9 31 0xbe5b229dd1ec3068ae24c087c5bd953688cd5e5f1264a6c97d49142bb7821df712c3a8de59e4a573ffb851fc5ee535a65c225b44d20d02afabd0f0edd6cb128aa0dae33ab2a9dcbe298152c4b0543186ae0d5bb9466d1291d1784c54b75f7c59e25557a85fd6e121b2dbc02cf06dc27698e319496d56431071f07e85f2557b7c865b2972199bca5f45973fb8392ba5aa219f8254dcac74041b2ae3cd61f1a49665e8be3badc22db97a8b62b0b6e514c2497ab95baeaabd9e337d12a39ca37bf65b61d06e4d2f516ea609264910e28a53b6112904bc6623d58a647768a71ecf03ff453b448254b43c4aa44b06c67ee7b83eaaa6ae38794f61f1524c2630a1897e8768a94c9fbd5ada1ca5062f7b9064a290a1d0316c3ee17d7b8943483219982653494509eae4ed8e0cb9263b5ed16bc05af8f6f4629287579561bdc262f21d8e80c03c8bea4911b098ecf18c52273119a6025f3dc69984b71edf3b42c8ecb7d3fcd)
(br 176
(pk 0 0 0x0)
(br 135
(pk 5 20 0x2abda93583506df19ae6eb14db985963bfd61924ae021669b111c1)
(pk 9 32 0x19e49b5d068c74e59652e08958143d5e6ba186493cc72c8a92641f3cb61d60c43af46d76f115bf441fed1de92b579cef9ac1f2970507392f216233d9ac2d730f8bca0a84d3dae5e22b79bc42f2589e2735a843e2f2af6f877d63b427346605653cb292b9bc14c2af3db5a16b761b95762f15057f5c2aa729a0ee76bdb7985ea271851475299dcf659249262f2b9fe29c30295eac55c1a241ab70198e596b9845ff42938e86d73b512c330adc4f9a55add377a94e71e3797d14cc37af8cce55655e892943a1aa89ed76f05248962731c6649a3df6c3559856e2ff5ba245feb76b585ae3375927f426ede865b24b5d86f532aacc747adc2421b7c52c95c6381493395b18eae2fa1a2886de17e89654f3c29e16889555f608a412c1bedbc255f4118669cb14ee45eb559aff6bd19f466160d2baaa69bc6f2b85036216d19c75cdea012b9fecb358cd5e8e0f6cf29b0cc226ea64b139ad06fd11ec2537cbcfc4a573b996dcfa6faf414612b844bf550d8a963a5798d731bc4eaf12d736fbd4a4c2a135a0e31a9624b3cdea621d589628278396167aa387b6f9a37))))))))))))),
(br 159
(br 121
(br 165
(pk 7 28 0x9dca4e0071a69dae264c978796cad3a4f6938f5371584ebc427189946e72862c6b3c9dd65680c7a1ba7634d765113784063b90e1671a7a6b72d8dc7a4b20ce9131158d9992a501f39ca72f90dd76a52df98e113fb17c22637e26fca141b0837f5b770e60fe906721cd56f50ad6f5455fa1cafe81e4fc7534ad913067d79a69897e971261431e76132732edda944e55315a6f517)
(br 173
(pk 8 26 0xb6bb5d06e135d5b6fbadf682a55cc62ee359b54a49a65ed4ed99f8ff43dbfce738d776fb3a7ae4fc43c649338d7c9959aebcdf6cf7c73586ef925cb64e1cafa07984e75d9caebcdb24fd92cf667e1b97cbbdf43decb3f3bd5003df0520db4f6fb2fab1a65dc83aa0c9394f3a844fee755417089c72adb586c265eee0c977288a1ee13089ddefb06de67a17cc24e4b85656888068318ef8e01ddc509eb807256e913b69be6222f61ec69a6ee703879660ddddf23de13876cef256b3f5d1df7a14610dd9422188dc361ec5b83a16dbcc2b09be3986ee68ef5d9a8d)
(br 181
(pk 8 26 0x7f7779ddb7c3717fbb4bb01e211fdecfa6674a6432768853f3af279ccbdc4ba14df3935939f406275baacfe2e758af767b15842186e376a53f8289cef2d0d6195b1bfd62722774b16a97e45b30f78ee26779dcfeb17ddb003c6e2bbbbbc327a30f100e65c142b04932ebfc77abbb7d38dea8789e0c1efe85c514dcd6febf098855e6241af8263b419ef7d7b3bf7c4e779896c9915bcc14a8698a7b0b6ce55e770f7f77c2e132cd6cfaed1ac2619f31c80f051c80ceeba82eb0564e6d23ffcae28d)
(pk 8 26 0xa2e2895dd2613d8c6eb16efeed05ce09e2d032b6289100da40a751fd7d0f3ad1a3d3e57615a14f64422260cfb4032a2e615ce96b946d2d89bba2477854680b76fe05ddccbea2df58b96c170af513abcd2f90cb850f2085cca2743fe82efe4111590ef77ce39dde64171d705ea0ae5ba8d2643ddd8c950a8b6ee13f9df6191311053fa0ddb168e98a8a2e17d43d56cb3d91a276d8f7bc4692e5b70b2d7c57ae0b9761b6ec440affaeeb770f6cccf3fdc272bfa87996bf0601822e503d7313904c59dd9ec14aefb70adc79dd5bb8426f982ee4b9927de78f5bb0e7ae3bd5be532b620796e33de01b93bd6e7f7df880322621de271c88ef182f9195ae20b731de253dde72db0b993417cbd4151a3ad7664dddf6f93d33))))
(br 115
(br 146
(pk 8 28 0x279b40605f993d3b58ef84cfeb32259bda8403bf7c995f99f8e3c3c4f29befb7a9b5cdbc85682d96dac47900c2c6e1c86fc874ff1390f1ef7df22a32c15b9c9fc51a50271249a31b2467189e7b77171848222eff4132c849f455666fd7c79f2309dce40d4a1ac0d42d9139ecfe74830dc2d18b31fde2cc4d2d166ef5e2227ba15479f277af2323fe85d62498576724e10efae062a79a352b25743a032313303c930b08f9b7ceefa207d2d9943bd9b7b367)
(br 125
(pk 6 29 0x24c2d262f6ef543c377589d7e723ae91e96c8c592a35ec8ee74c77968ee7b2239634582ef6ef435a4c8fbc1243ece24d87ccb73dcc9e67777919c8982f1ec9)
(pk 9 30 0x49b7d92b6b3f62d6c89e597481371c3b39fbbd62b36c8567b139b489186d6f84d0f32889c6c9236396566c0f1d13db36704e943d8f1d31c03912cd780d91b5cd613151d21b57a3c52d4ec263ab677c288ed664575f2a50f2018dcf6172df98baf55b9c80d6dbd47893f5089e3fac8e17f12e2e5686e03449da3d5fc061b82edf1d8a95adeeb9662b225641d93cbbd65d9e9c8c3df5d16a1f32cc0d0bf33901fc424fcd8d1e825bd59bd89e4776712dd70ec4c82b74d1e9fdea569caecf66fb5fe9ed0a35d6e0c7f2781a2c7693cc19ec575e13cbf8dcf6643bf9a4b2eb9f0a3d67ece657b295e03c7fc6907da5699cdec2672d65cc5b7ab7049f986c6984cad6f43daf41667eb7ba0b158a1f33dabd67ede85105ad64e8b617d907f5d9cd785c9327add180ee73af4b77d8d6c926b3a842610e25a1b5792d3ab1a592b512f68d8074b7e2d93d92ece7e672bb3f1c228ae7cac14e4f68216d9e91c48e947f046be0c222d6e653b00ee4833d164b62e2dabc7aa10ed2d0d95e3d39de82fb21fc58f4e95ed91d56759bd9b2df136d77)))
(br 103
(pk 9 25 0x546267832d617ee06567f714f59de6f716208b5fe0b27d50ee2c75b40bf7335559d423a89e097724c0913ee8f4542b1ed9036278c8b393c2ae3be550582ef9d3715f8e98656c3159898bb3fbe462b37c5cbee55163d170ecaa2a8b24c05e5759cacd9f32b63598d420b23c7cc88aaeede92b25d4af3e93d8eea579b3ca82c9e3b8b855ca621dd5813dec666baa1708dc58e25d32b89de4e0a13b1c9933611fc3a623ddf6ef31f3ea829e2ea8cc7a04852a93aec99ba679d8f1fc53d124ad74122e5abf265b4fb17313ce4550f17564b877e66196c27b692e1da24733eceea13dafc74143b4498e61ccd28330dcc316ee3a6f734aed4a8913afc5c72e92ce64398899f4af95c4f31725d7e3d44fb4728b158d623b258bedde2ffab0bae88b65e60ad2e1cd84cf139b1c8666231c73625b6c9371e5885bda7186c9b25963f206c7333fbd8512395cbb932b39fcefb1397588835ee8924c673b9e8f63b1518464498bfd)
(br 136
(br 145
(pk 7 26 0x16701eb9df7645ca2a996cbec14df7738c23f11deaa099f7e1d8455562827b05395db944e1db643277b30a9d3234c72fd54148d31cf6e55d9cb65e64b466bcdf5fb3cf4e577c799ee56ba691a775b08dd770afc4e593283616f888daa5799a85de31117f0599e457eef9b)
(pk 9 28 0x5596ce499b99564e7f160b05cdf28ba2ce816ec170c93c76d78ed5d9ae324416bb391da51d255d5a6eaf2ac8bb7cc58622785a0b28933f6729aa512c7a068be068b768ba85dc2faebb4a7abd76331389e370b61c66c3cee69578180abe223143cba746669b38678ad1177163159dde3a3d768289ea9de5d8e57c446211af3f8b0597c7a723aaa339fcf1e6c9b177b0ed5b13076bbafb3d5e78e27098ea57f49cc18ed4d1378325cee1913a94e1222c19c5b3d1a639327f6ca0e6c777b2accf115b85528f5b2315df499e990cad9360b9a2e13b301adb05cd05bfbe47a478dd81b5fae72691dc7f1674c71fd7e155fb895ebb6d82c8a844ecf31c269abf0ba65deb63b84f7f1c9847bc5fe118c27d9b169deb8b3cc4c75885e0c7720c22ef5eef1eae21331ccc771def8ed02b0a9a0516bb7dbbafc17cf749349b769e9330f39014ff623d98ba57e319cf790f036b82ebc7f3a58877abaaba158f67ae519876b31d6b8c84c17bea58f26e49add42f5395885c062716fbc5f4de798e4d9882ea90f26e3e0c0a7a04bf98dbb21edf224c8acdfb380abef8e53c93395bb958c615a0ae69761))
(br 106
(br 145
(pk 8 27 0x154b3bb8eade5cab16d8dce5de3d138eefe0a4d553913aedd67f1fccaef77163b85a3424ddc5feed3f8ab9497068973332b5c2b077c954c5acd70b6c91aed79c8abb9ae464ac643b58a8512bf67836878f4970a98d9f872b6b053966e0b4e3b7912d3406490eba7d6758dce5192beeb3db23d7777a84ef317b0ed7f039bb91a65189a5d2f9156db5a1e3d67bbce981b598e398b6c711e910b824c07b7ea85f98869fcf6bbae05f89ae13cc51967164c4ccdf44ad90f4b88786cfe18eb8fe8d34d232578cd7e0b18543ce599fadc2cbfc4cbaffaa3a68d6135d0f749f12a724b9fc9335967e50f69346876179b)
(br 169
(pk 8 29 0xb72e66b1730e62dda1d8ce6d5e09eee1d926af59c3bbb5debf1386d6e8391066ed7b36536c23975f7a3dd08822da476b5c49e1a343bb5d424b9e3918cdda8f528760b5967dc43970d90e9aed7b42db282330ec93679a4c22e1da9a179b35cf47477358c926d905a330af89b35bb4ab52b3c8eed5eb39a451308d7ef54498256601ef72d898ca0c9877616b6a50eef6179a1dcbe2ece0b05bbd0f7cb0d3435672a3bd7d05d2b37cbed6724d846b57d515eee1d6162df71ec7633df05907d77a9ecdf2a49b2c5fe51d3a8257566bc99de2ac649964d28d05d9c7b6bcd1d305998df69f711ec762fc3c771cd543d9b05936b8926cb12639ada6866ac4dd77362e0645a3199fd9c78ed7ee3dc365b2a93cfe1d3a646b3f2c92e334d8b6bec38d)
(br 91
(pk 9 26 0x135de0c8697f8c4b23d17ddc9bf152837b3881e44c2750f3bc495ae6b12ff52995de2762d1885d7ef8fb86272b5f6cba444b3d8807de878b6c257c10137143d6713fdcba57eba3458be023de72f975a6af8186b21c0db3952ec44032cce83505de092f8b3af28d15c3016f7770874eecdc21ccf7b382fbc26663adec271b9ac7613c671accf65b0ace3c9889ecb33108e2d164760dc765c757725a3259e1fee06c5c16614b457fb8c9ca34c5ab88eacf0b13b6fbc7688d24d6677bb7785c0de7ad813d26f9579c9edf7765959ddea562dc316d7c7a0b7b85c12b361beceeb395aa5d96c778b3d75c7a2f9508985ec03bb058c7861a3ba69eece2702ee243d7d6765b0cc354aa392e376b69a4f2a9f17aa6faeb73fbad755e8d0be1bc21d830d511bb2bd7e9db5a1eb389d34bf31728a8f5c3ee51)
(pk 9 26 0x2bdf2de575968f5296567762db651e19ab34b3cbe2a5c45fed7ab47a76aaee9d8e99557f94f1d23af35c9e6be79b2b28909f671998655ab6bcd8b6af59e69d2aa11e7cd9fe13d2e25c8c0ae0eb9526c6b758ea253bd73fae92e9a235b5f0a97c3b4abed1e72a53ff7846e63a17eace58d9e4ab2fad967d926dec972ae69aeaae982366cfee59c3227754d3610abd7cf0caaae23a8d878b186af3d8cd3b47b3eecd27496d54384bf9eaab892e27d590f2dbed188e25da5513f5b1ff5e3b63c663b48cb6335c48d67cec770dd126789eb6b392e5dcd11636ccaabbee0f2ef722cc2f1c1d7c41a82226bc3c8c9bafd056c7723312340d722d8acd0b706ec3b9c9acec6ba4ef139231da56a9d250f67f7198b308185bcf2aa6918a877aade66dda27b9585b72bbdd839537562ded154d76b79c69ecc22e2248d37411616313c124b876f75996c9313))))
(br 114
(pk 0 0 0x0)
(br 156
(pk 0 0 0x0)
(br 196
(pk 0 0 0x0)
(br 100
(br 145
(pk 8 27 0xcd51573c6ef6be4e48d2d2a853fadc2b3918ddcd2dead30592d731ae08c73901b95f14dc2c970e633271dd192b37cc7bf1d6370501856bf0ca36bc3b5afc0391a1e892bd8eeb7da0b25243be454959d337aabb65656057f2af588d1721f7e462731c690d41186ddb37472f719d088cdfaa3399174dbe12598cb65d23a6db34f22230c9fdcadb39ef076bf93f775f91a4c89399b)
(br 169
(pk 8 23 0xe01d1afd7449a0938fe2ebe2358a6ff1035ac5c459d032ed0e64adbd4dc715fb03d043bbe49adf0ccbaa1dd041a135c77eecaade98e5f2341644d2617dad3415f8613a6906aa8a375348c824f5f04fe71be562a11384c8d65acc2e6131c39a648c936f9995e1131d71df37cc2fe7c5edbf37c5c2641fb231543d864ba6493f731abb748eac35cd6e0b2abb609964f11cd1dc64638e66111cc9561e2fee29a93236ac3ae55f9564f2fd180c547f823317d263f8b3584fbc7743c285dc8af9cac078cc238d0edcf9b8e976ec09619b)
(pk 9 29 0x16762836f9bfd35e407a12bf94237e37eacc84c768b8dfab8d36fdcba6385d7e0bdc4fec255ef3bd6790e20c07d71b701d42b313d90e2b569a57a33dcdf031d34d235585c7df7ebc9c3abf258d764ef999f13beac3c276485d333626e37158b16f91a826b779c7542e259bc4a7372a6806c24baf8c2272e6eeef2ae184d4246b21cbe259075d34a23f8457deadb156b8939b43cefab4d0dfef5cdaebabf76e1896159192fc2231da3fcd8fe8c4e3a44b911b74e92abe1dd7d7e83f1c3b4febf54ab372e65d3b8efd2be83861ec7561e5893d438aacfd048d4492e77b32f65eec58afe079049baeacea918ef62db2f9049caa4faf1df9e82660cb0875d8d79a48d5a6c0f7792b6d97c44d3c76dd1db7e2f92cc9330beed170757505da4e2fcd85f76ccaccc38d0e96dd7bb896bf7788d4dd570caa44ef61034c22e13366e8f8994c2d95c5b6d61377bace95e22663f93ef8b)))
(pk 7 22 0x3a7dc18ac432bb9e4b83ce4a3439a0c6fb591a2dddf60bbf3099fd202bbef2db6f46218938f4e90563d794384f5ff2d90c7bc38cc5920ca35641918c3c63965df3631d0f5d8f41b6bb7d3669e3399))))))))))
(br 153
(br 171
(br 145
(pk 7 23 0x35cca3a7201e86b734818652d78ddac9296ff58e25bdd88734a7b970d76e14eb92730e2d71807016ddfcba14fb7aceb5b19c9fa68251e1f234c9da179b8555e5b0e63f39416aa8ce46a59b18b0635ebaf30b85965f21bdf88fbc3b832139ed91996d548c9f91)
(pk 9 31 0x154bb3bf7d6d9ec32fabdf2ab34996fdb2963778c5cab73f8b02b170f2fd2e5583806b5f7a859269056feba1415aaaedc03a86e63fb9576660b8bf2fc5abf3d2d55ae67bbb285fcbf5d0a1952a0e61f799eef31391f8159e7f52a19e63b05e95bf0ad6e72a59fc13ef16eab31163f85466b414d6ba17578d37352290b1fd18b756558ddf2339a40b42ba15231f02d7cc4527b148b47acd2e5e99f5e0b1714dd8158b0b91e182eb9ceddc1484c370b80797a775beb54b3d8158fefd8d07f563081b7eefac6343f359b4ed158edaaef529ece89bb08e22e9975c5376f500f2f42d6e3a54d7df886ee297a864eef900f5b85f79757cbf0350eac5b14eba33d4bf053bd875d6f0719ebf7ca924c37099b419df3b807adc475e165e97c866561185007b1a2b3bf7ced559762d3b2a77ba4761ae1f055edfb7ca4a78bd0f8b12f072dce237f97e7519d5625c0791e3ea3f01a75a97c9942f5d3b77eb4166782be56ec934df815af2774ec6f1ba66d05994e4067b7d9a467e01cbfa53cc37bb0475cc4cf1f6f20fb8072f5b22f5b437baa59083f309ececd))
(br 164
(pk 8 25 0x4600f5a097215b95ae79e71d7e1f8bd07f7ee952c44267b0ad43508f8e4f3b30c91aeb0a762318feab7395f9a05392b56ed6856fb0fc660fd7a4d5f2307e3e2abb4ccd8bbe65b1b9367443162433fa6c9fadb90487e2a170dfe9e9a9c7df5cbf60d8eab35d3d62f69a78d6aa7d175984dbeb61b9cb3253af8b24413ba3097a3253acc27dcb133f5c55ee6b17f7c2e1b8be3e6bb49734fc2b367bbf8bfca53ced76faee0b92e2a77234d8e42bcf0c58919edc8373eb9286ec466943ca4fc74fe5f6bb0c7f2edacc2e57a6593d86fee0dc26bc30aef3c06430fd92990f9edca7269e74bb85c370ad473bab)
(br 165
(pk 9 28 0x2dd2ef76ba58cc29b857da76d6cd77aec37144ef033dcbf09775f60fcc735cb8ce0bea1126fa8f8ef4ae965dd50cfca2180dca1f0dca45e8fdfcf501864ee5b618d30faecfea5b9755690ab6ec3560f8269b90e94b60f830aded9455ee01dfc131f81456f6d7a679136cc2f73fd533c475a21d2dc85e8fce834d2b72f1552b467720b461227bf28c35e896b406a5b25370dd7ee5ced153bb5c3ffa07eaf396187cb6742dee92d7e43cd3f6cf39b04fa4dbef1db32770fbf8ef0dd7e4b01abc26770fd2956798fc060debcc3665285a72b3390f2d364a76695fb80701b656c3efb2b42dbf9d3947694b72a0b467a70e5c7e47ad8842b4b1addc03abf6d4a5bdfbecad0a33de6ef5b0f94f4edf6af528ce56afceea54b1ddb6ef226d9fc2b309da5b72b4eea8f3ef136ed3bacc88eef7a77c9dee51e679ce4391f921f36c3eef520a9136d4be566655fb21d361f893be9476b494a742b69496112b6e8f35f4ec32f73b97a8f6180cc261d57f3116e33612cba532c95fb790f86efb2dddc16a9622d71d1a76c54cf3972fca3387ff45833cc6ddf269d6936ad728ba62fb72e1fba57fb65b18577ea430f94be8354b0517)
(br 166
(br 155
(pk 8 23 0xb7e979b5aa725c95bbd4e798474f5db02b287c0cb95590dcdb2ad8536af165b8750b1e5360b5b66db087cbe031b7750c9b80cc607f439d5e9f42c3eef2f876521b8c5573205f98372adb0f854c4cf2f4deedbe5667b0f86e31dd05af8cfe90dc3e86421b7e6b895ea459ec095ebbc3e440fca88aebbde35998e119b3da9d325f07e74bac2261cfe6e3897c3bf216c28c22d4e0d0986e5f3d85b0a96abc9490cc7ba0acc6218f817bc650b1c40c52288553606159ed33ea166870192b32bea76e94b48f997c85933de4caf976cc62132582b07c8d5eb81f05e731f926b30e20618ebc1f9d78c6be7d582343f41329efbb)
(br 146
(pk 6 20 0x1b62cc9b71c44b18c1a7b9d7d31d5e7d8f058182c7dde4dfa806c9a729cf0dc67a6e7b09db8e91)
(br 135
(pk 8 25 0x2d8479b08c2142fae3324caf6b5b025e6fed695e6337edcf39b1536e1f9e596181b8fbcf5b5eb0de325ccf5917b5e678b44accf61f16fe47e1769bb4b6cd68387ebaf882adf3c1f597c8a84e9c2247eb631b0dae63876093a40649b6c636b8e82a6c54a1df63281be4c7f9e29c7eb20ffe443d7b5e1659e93132e87e17f7da3cd439ac7ea72878f06e261f07f3ca7e92bc0cca7485a51439e5a66bf35d177cccf05448fc59075919e3f28cb45d84c371fbe2695395585f2a1ef1cfc8867a4d66c33267abc0bf15f)
(pk 9 27 0x3c6ec93145cbadccbeaa76d85643613d4512f8a82bfabc3b0fc45f21f4dca5f4ef01ae9ad370fbed50790b2b02642b2e678b956cf0b9958baf326e2e3f0fba40bad97a597296157976ac5972f46f76226efe4cf5bae69db0d7c171ee6c965ea24d3d1ec694a5ab98135e0da9eed562cd6d87244de78cad865f5cc28aabaab3a6e9ef19765a59ff2e17cf0ddf259fb4ed94e5eb95a6e0fc5ba73b5e6c35594dd8d6a1eb60a5f78d4e52b7616536c3b56cbd55ddcc937de3c6e39cfc3ee01ce01d64bd226b41144857366157ba4554ac901a9ca46776ef16e64d3ae3a5368f2cbbecb21757be5b6990deecd2effa0cf591facfcd86f904806215a62e9687dc0386e79f78bd131dbd2154b1afabc9b0ba6ee90ddf2af2f4a5841730fd7f162c8175601f9ea509814ed5e83faf308b78d35e9c3e5b84d77de4335d7c3b0694be8c6970611a60b54eb6f8a58c5b7f0d33f97b36e90f8fff22de18cf79cdacb8cf25c371fb2564be5d82d25615a25e33d965d2f97986e7faf1661d2889d))))
(br 190
(pk 0 0 0x0)
(br 89
(pk 3 6 0x2bc4b509ed86f777)
(br 154
(pk 5 17 0x1dfe7f3de2e5cc25f6bb95a6e0334be20f26bf7490ef933fd47ffa7d9b)
(br 75
(pk 8 31 0x1fabdb2e92b51ed72566d16a74d6da6d42cf00ffa6d3dae643578aadd4a5eaad92f97c46569b9a5710edaec30fc44ed0ac39156b14e67568f19eb63f0adbaab6133cbd591c8d7746992b7cb28a43f12df23dd59a5b279c784cc3de79bed6ff4e52f442d77d971a66c60b4ca71df26904a8712c95b796dae8a58d6b984bbf6e999f0f4b6bc7257add2c56d28b64458be2dfcc2671df2c2c69a66c610b2eb3d663f1261ad707f362dc783fb88b349e3472be0fe9fdcef35d7c3f52c5f222ca197a31d6c5ec79f6be685)
(br 185
(pk 4 12 0xfde6e534adcad53a85d238be4cedb)
(br 169
(pk 9 27 0xc690fb33b4c6bb92b17a3f16e9dde72eb9b7349a44860b4d348891ea70656fbc692fdd35d36aa1d9490cc9aadd2c2619de9b5f558d672c24d5e9748f98bafe22a5397c66e2ebfdb82fd46b2e8e5ad6db2e952dde5d225d8f17a3f1dd64bad279bbe954e9958fb9d47b4d8a8729bde2af309b692b16e85ea256d2aa55db9f13bc5b29dfee32a84ef1329a502dad42b15e83a2d42f54d0c9a727ec6118675c03aebfb6d6cbaca4adcb807de2db90261e2f950e8ac77729995e3f379348c376dcb7a58ff4a2c161fd5a842e63f1ff6ddeb31736bc31eda45824ba0be91fe66ac76acc03d07add427416ab613975cef5d34facd82db0cb47fdeb9587fdf9b17ad7879dcf3151d5f1dd42a5becf68f52d7fb8b76b8b222f875a510acd6e0bba7717ca96c50e772da1e56ba7cdde44a4bd0ad7cd1cabd5663a6e655b9acbef53fa1e79ee1f9eefe76b95ae5d7c4d23a33160c8e6056d6930ec032c22dfd55f6af4df2467b0abceeb230848e56bb13794ac6bdb2ecc85e2e504b0d09f219ef26d76960b2205cde6fd)
(pk 6 19 0x2cb8c67212dbe1bf00e0978e6c5ea6c7ed7f31bf86d7556d5b869d3837ef26d2b06fd25685973f8b2f9cba5dee55398a84e57b69a43)))))))))))
(br 155
(br 158
(br 174
(pk 7 19 0x2971c2b05824ad73508e3dd285ec3befb9f8e3fd0eba60abcb2bb2fadd3b776b49e5d2f93cf37c2d3a4a3e63cee9ed6713b09be2e9a1e7a7673f13a1ee77b57a5d3d8296576a5ab4138c2e73a7db3b8ee9145434387edb08c9c1696fb6a75884ef601e6911fc4277c4e92b5ccad0a2b3d2c43fabbef)
(pk 9 35 0x19e75f283156dae2e77087c1bfc4174eadf3d070501a1c12e7d621b9a15f8ed6396e8c2eab34a3c3f14afb461dbad742b7d61044c1bb9d7d758561fafd1e63907ede6461c2673913d128f3a1d0afade4d3de61db9a9c1d828c73d6bf5279b0d78757e0b8adc2639a7d424e9dce779902b04f5d9d520d7582a6512ab5b9cbb9843f1567be8c846c28f1df70d282170ad74dea0d5d75bdddc8d7a0fdbd4b43eb34cb9ca71b882d6904e8ff13ddaf34494f70bad7ea4c2f729fd6ce5d1d59c1696232849753ba58e1f7d1d2717eb7461e7bda73a1fa3d561b864bd7383f83de3bce8169d744e5c4d317b6e52944ba0197a15194fd65ffa9beb9bbc4f0dc16965c03c3e4633bae094e2e02f9877dc8fe2233b504daa502b977f2e79be52d0dddeb3f1ecc3f62aba0df24d3ceb6fbb8b8f9b257a1d1933c4e3fdb6c96fa1f065b9645d0c0dce4e87dee36938d372e17145b6b752deaeba15f1c3ea05a503ceface61ef3bd677c705723697e64032891f06126c2e7461700c1e695deb16483f469936bc6bd36c745623eb7d9b))
(br 95
(br 166
(pk 9 26 0x43538ea0fccacd1e6d277be47a9f9c06d3bd8b8a5acb7636b7c17a76923d4f67e43ce279d0826a4b88879e77f99133d5f0f2233ee3be9947be49baf82c6e1270f2facdaee308ace3e24d92b36faceaf47d394f3b7085f0d5d856a76d25cf50b738bac8be578975f5904aaccfb38b3e7b690ce79959a3c87fbb87e23a6e23b027671d4655e9935e8f2e39cc3725c2e431f96caf79b5d3b33e0accb61d81fd9ce75eabee259c82bdc902bd95e9739fd5323dd593b43284175905d795f06526d79a3d769c23a70ba529c891ffb9cb90fd72ff38d4386e218b85b7c2c621fd3710eada99325325ba71b4276737e0c5baf5f40f0469c86af4cfd13725e0aedee38a95f17d3dc151a3d5e1f94877f63848b243711d9c3b0fdf6cf7ba3c1382df0b90459d1d3819ec158b31)
(pk 8 30 0x529b504e35db39b7a7b41d6ea50dc958f3b8d88687652e73647fdefa1f1e6be5923c608173994b9cefb739e0e33c2a19075637f88383f55e72440fdf40cc4ab3e87ea5efa703b77082be1debbe87e142b7ba9ca463f620f6cee190f2f97c741cf61f4c86ea5ba06fa8457141abd4b5d5dcec822e0456fb6146ff0ddea31007e65e886315279c110d78896b8ace8353a3d56e7ef0ac82234b0ad5bba14a9dc88b9c2b411f0bd22990c8ce8908d9c3755886be67c1a9d5eba4e6d8a4750faf45d182b45913dbec06a58285c377bbd44cbbc15deb))
(br 77
(br 221
(pk 9 37 0xe1419174b9cad41d676d98e7736a9cb1f91391ef62f658c73fb3018ee7b64e7747be125a23cb8ba1fd0d28544be385eadfb8c3f477d692d691670cb7c8b8406f918c51068c426f690f5e843997070dd737b87585f665828d9c7e192da0c52c2777bac4bd43fbcef3bc2af893a58230f8cba032fcd8b3cf7d83f529883fef0ca25ee8f39d6c77c161035b4be9b3da9c863e18fa9b62eab06273f7be4c724f842b06aec31b38279e4ac41cf0a30d2c5b6933c75663ad285cb3fd863361da714dd55905cbafb5a8cfa9b904c42e258a5de8c14efa13bc7c9bba05db3d69c59cc4e8e7ef678eec0266eb4ecc47052439cfd4274f99e7749378cf3ef39c7e9b20eacf667af4bb9244538692b29eec15f25dc786e18e43bec4af5a53fa90887d387e9b7391885743f4a0990f6118fb966ba30e487e1d8921a9cfb1cc5ef8c0a9317a265d1718664cff75bbf)
(br 230
(br 171
(pk 8 26 0x19469708bc86a76b31bfc8c4206eb4d699c226308dd8c7a507d4a22620c91af8a13dc9fecef4baec65463119c3ff25cc3f159774b2e632818c6bb1bfc3741c8facf7ba63f3aebc6994ed42fb07eb60fc3618fce8ce18f2cf9e708588a5cb3fb845ea6339e0c52d20366ef5508bc8c7f933d4926f30fd0cdf2da6eb8b08637381b677c98886bf7e59ccf04b243283b84ca31b5a2f25b219131cf683fa3690c76c1d58f1b28063e1d6aceff97d9de6307eecf9a100c76a588fac10dcc1a2b5d1676f92619eb7790febb9de319de3b47c89c2ca0c73703118e611cb2cf4b7c82b52ee844864e2f7dc218acb8cdc937d9b42737ca85bec8701b09be5b2963222be77d29d)
(pk 8 27 0xbbb9eb36f4da879de3f3e2b9dd17c5823742cbf36fb01817f21f80cf6a1b13bc76961d3693853bd5ad6824dbdef256142374ad0ad4b1385eda765d5cfe8167ba57d0ad4b0c80d625d2376310f859678c7b396dbef724de318e2ddd5e911d28f1225b2f51ea16112df29929ce165a518e1ff797337f9d90e2f225be5de2c5ce6e49bbdeee73102eecd975debe049f132851886e7b18d76077e2ea0c32569731669224312d4b0182f580d22a57d864ee53dc2499a48603ab0e10d3840effd4088add26931cee3deff84bbe7f8e037797ef8e5ebbcc49b76a0d5629ee7611484d5683dce1fd3801e43a9f81e05689658fd2677d297590e140a310cafa3))
(pk 9 30 0x1ff78534a5a15f1d939acc636f95ae10f2300e078b807328449c2f49c45dea54611f7b972ca84ee697c8897c86fa62069cbf7d89f2bb732fc44865f5cc4614ee2b077842b1b8ee2ea590444670cea4b6171748a942e7b12c06ef20bcc672c0ce5af4221f52a97f1c1f3d85df52d499ed1d79c7687d1905d247d6779183eb302a302dd2279d2b094fe329ce7223f1d64645b65f9d7d0b846ea967b89bb17a0b9897d766cfb08ada6d0f47a0ae6830eef9eca76131cee311a4757c33ee5f844bf7d53054adb3d9b46253d365f778b08dc3ceb9339fac4327b00f29cdbe5f218580c7782eb52c2b7bfa8bb0d21bd42ee101a6d4a2723ab39741052b4079652fc147b5af553956b392624d7d188c166c0517a4e8d04c73690cbf67f7e415ddcc695cc6456bb9ad1659fe8370b7d08e5aca8f5887df24ac4b19db6f73d97a775d313adb60afa77588c5c2161920afc7cbc84e2b47e964173afc0ac23a69b3d8b6bd188a1e2860caf815262f536163f19eb652fa1fb9c5b5eb2567a1ccf59cf7660357d6735a1227188f967f4c0fa3e910c3f0c8eadb5cde6921eac77118f87eb2447752c2c5c5f02dd0586eca1fa521)))
(br 68
(br 221
(pk 8 26 0x47bdce0fe6d5e77748bd1e4426f2e57657d9f9636e65fd2de5a57d98536774bab1f707ea755b841683562865090d769429de721d5d036e631c7ed6b9cb3fd221e4613186e295d7babcbd77014357c1fd2c12943caac3f110dd776dea308f1b3d12a5ad2279d394e8641fb2f82d91828790d5ea75bae850bd22ad1dfc2e01cad5db5a3b4a8cf7411708e9c47360a0866cb29901adc9c7dacdd94e9ba52efc611f7c3c52a1f43dd184165a5dd09d274a1af2e70430e7aea25ce499eca4bd5796592440d99e4e5d9b287b72f2695b807287db7b92d6f927e669e2f7ecbb175bbf)
(pk 9 38 0x13a321aacec64986ac44b01a0ec97d5cc47b61170beae6030cdd33c29dd6c0a03c27de8c60b0e7e4ebb7eb9bec12fc73f46993dba7dcbf3a0eeb647acb2293096cdab9adcbd09e092b3d85ac432052f87fa32edc99ec0a5fb98bf070c95a39e0eb41f867e8be7488164577ac467989c8ac8b936b432af232f17497c8bdd1e259b5f63aeee38444f243882b3b7d2d6f446d29b2b403d7302fbdf88ce8647902b6d730b018e8797d7208b8e000f073cad7d5cc06dfd684ee4f611921c222c7f8ed2c1e42cdbba2e6d85fbb7e569ddf42e590b1b85f53dfaddf10ed361f9ed4b6f9cbac438252770b3dc5c77d5426d82db6837f4a3bac4b20ff64ada0dce0fd7a1ff675cdb61d7724c3a77592e4e967259ebc882acc2b72438d3759c9dc8d097fea0e3d08ffbadeba69446822f761bd218518deabb2914a151a9cb2fb6a1118fc5585b995a7d9b69652edcb70522588451c10894adc643af6368b05146e5c03df134a5a8f1a77e53acee5d05623a062327ef))
(br 111
(pk 6 21 0x15a30ba6c937abdddea56fae65c4b6ba729334ace4b9dd9eab0b1644f64e8721b7c139687764d0f4cb7c273613f64c5ac71652d830a5d529d)
(br 183
(pk 6 28 0x7d9b4b6a10ec743fdb5385177ac44e0d57a854b7c25819dc327201c100c1a03c70a3638d2f61f00ee9df4b14f7677138b88db6d69dc03cf6a59085641165ff582b6ffb8519b)
(br 185
(pk 9 25 0x3be5b7c769deefbd2e72d20f58566ffbadd125fb0be38ee371df7e633bfc629056c34e20dfa24976dc18a5c9054af611bb8f904a1ef6d9a47fd2cba6da31720be95a2c1fa25662c8c8ef76b1a435fad9e697187255630a4c1602bba90fc3b19d06ab0fa0e78f3568a6e75e07c59bf52e72f41f465fb3e092d1fb6cb75ff784f83b39136c5eb9d94511c5cb8dfeb74111b2d12a55b987bdf42b5cc2cde861deaae9d67e7bcb55e53dd197e394b66539844f467bc4adccb4b5ef047cc14dc5dfac43e7d166fdd294cfc700f04e01cb20ddf8f9f414a4e8523fa11196f6cbfef220dc230991834b1945e873bd04bab2e5092c6739236d8cb52140bee15ac4b9befac74e78bfb3b39caad5eba2cd84250636e0f162199fbebd1679e596d97a8378c9321bda96e2d2cc64b89d36483fd92e906ce1b20f74bef981b50e0941b649334f0982792ef1a7edad913d82c6e5d170b24452eb1f52861bf0a1b8ed032fedc23ee1d7b286967b91b914fd28469e297a5877a1f96c5129589bd468f78d6e78fdfbc462e05758ba740f)
(pk 8 29 0xe7f343bf10c56770ed3790e49aad96a730861ef36a9cbc8b63f3bd7eb211ba1b80783ff76f9df4b06265ef34a6dcebf58addbede54e01e56aed28bd170b5cc771795fbec9ecb8bc8c33630fb93c9bef294865b639f71e558b05d38164564ba2e1422b72defcb7ef00f72ef955b7d737ba943b24d90f3b2fdde9918c2b1890d37f4a511a100ffbf8452e01d7f4b3753adc723483ccdf7afcb39d0a5d159df4205a58465b5e93aacb77b8b8172cbed92b30ec294893df18ae21597a05bf52c29466d2761076e85d4b13f38b6e7419c8e96752615d3a57a7750913bd33f4ab5f8eae8465a2e87))))))))
(br 125
(pk 9 47 0x33c14784e125b5cf8faadc2d7a29e54f8d983d5efc72bce78735284ba7913e7aed4e26e5037598737ca97ec9380e5299c3aacee85edfad8bd3d7ec675635c4b24b84de63d8f2ef65123f0931fe35188b24ee67f48a729c2c8fc7abbfb1d50785af462968e9a7b31f74e6663a258d07ddc17b212f660fc9c4d1a96ce393f8c475c2135d36a3d4b3283358da0b634d2b73592622b98eb25cbd3afd4a55f5616f9da29d066b3b85e43a857301b7c4501c26f53b57e2df9f580787af6231e8b85675f381e91721d85d7eae5f1f63d5b9a54a770ed661eef8e9fd321fc7b4e4ba1ec2363ba33efd75b2b39ddec3ae952db2fb13bbcb2d75faed322cb3b1c165ec79710fc5c77e7b643b295dd3263a3d5cd62e74fd630d1984261ccd21711ccb7d6c5df34cbbc43f3d6731dae1735bafecd21efaaf99e8f2f8f60fdc3495fdc8b9dcac90aab)
(br 143
(br 165
(br 133
(pk 8 30 0x1d553b84e5bdb1e6be44234b113e76e2ddd87d7410917dd98b61f2fc1954befe1deb20c46fc5b41c322af8b1af63ef21e7d96d69a1e69e7f5d31c4e836cd787dde2a67df84c69f359b1b4e9d8b682d9678d3635f1ce01fec3e9dbbcf1d3afcfb2d93d76b33b42d2e09cc4eff43bd3be80c882a96a513afdb6c6aab650ff317faea775add54773ae78166953b6fea5c31e52add98e13a95d7f61d5d8f905d631bbed32cc62772f60c4490bec4eeb0f8e84d7e87afb3987de7abc62ba76bbdc4af7f3bc66ce17d6cf3896cbed04ad52d6709823e613eb29efd741913cdb71f7b1a2cfe6a74ca083159cfb3042fb9e9752b09f67dfd34f5d7998e1f1159c323f)
(br 109
(pk 6 16 0xcf13316c8cd4af329ebdec60d8a744d9d4a9bbc73dc65763ce5acf648eb9489ef2264ad8b639aacc7)
(br 106
(pk 8 24 0xc854ed05d53a6793c71dc6ee57d8ee1b18455ae87b95b249d3d9c2b5e3b9d1a4a7116115186bc96b29e394eb38f21cc61d71644678b94612cf66e567683796a0efe2a823a31e78ce38e45b21ccc4bff90375b98888c8321cddfe974bf11093a72a3b670857475dd3c432bd1ee825e9ea67c17694ff6d96125a3992e499dcaf8943d6c1fe82878b5533cabec5bbf05b4f08da6a50cd582b4e5b6c8eb94621967af90f13)
(pk 9 24 0xcafabc7de7bb4fbe924c270bec217bd065515e27b8a0387dc2ebfb12d7a75e48c2af69e7d99e158e3b55424cf31ce95f19a0eac27318eb5e955045b49b66de78eaec95adcfeaa0cd587c06c922411fdda3aee2bec44438938ab6c9372fd0175e7dcfe5c0bfa661138b6425bdd7cef7705ada96eb35d5eb3bac712f88bf87f165f7bb659efb0a21f9e72ff6e8affa0b0a56afcaf5b52cbf6e20398d516716e5a509c1526056d83ecadfb8e22a5a94970f9fc030d08f58ea0ece366ce4e67dd2dc4f198b02c9cee59f6dd6ba69e2a310f9b676bd7a057f60693824cf5b9fc2de332a96effa16c59108f5a9432b7a147f030cc58c6b8e49d52adc403e519c1feb1105d2fb99e27d933ee8c95f8361a71b7debb5b89615ae814152625a0f0adb264c7fdc412ba835e8c43277055d37f671da9721fc23a151659ecd4acf13))))
(pk 9 28 0x2cf37295e2cf7bf3dd289cc71e653674071d509ed37220b1590f83083b3bed4aa4b3fbb6532191f33c522c0fc1b395b74e1db0e94a2d5ceb79ae8ea0db6bd14a52aed78b7d8e2210fdcadb0ae9c3dd5f515e579116b6418823f2bde4113b229baef58e94b06f56d95ddec241153dfad7c41aa56ac4fe1f5c5f1578cd4a4baea0d3b0adb6fb70bd43f77d58c27bc1208195ca43f170ee1f9d2fcbfba2f225b6cd62d4b20bfbbc2b1bf043276bec972bbbd84615b7aaac46ec2b60c3f7d8a1eb1f6dadca57795a15bd4544b799ed4b0fc1bbb550c8889d0c00c5d0417ba1fabfdcf7b98eb9445de7bdd851fc6bd78bcd093374e305ade56e6b0b7718cc9cdcae5d736505ea8a57488ca2b7e3cece67dd0cb5dca4ad6e7f31cca33211fce9cbdd8e304598f96cc71f83f0bf70eaeb08c4234e1560f59cb670b32a9c3f5d8790af977fd))
(br 123
(pk 0 0 0x0)
(br 145
(br 146
(pk 8 32 0x105b63a526558926e7b39dc77ef348a608e22a3182f94173259f64e5418320ea83f74b3967e524cc74cacd5575e7e80e25b93bc65f62733c4ea772d78192777c78e18f799b6e574db2252778b35f21ce54fc0627f54e56908db82efd841d78d1efb0c8b72bbdb299731c3989dce3f1d2f353be20305afce5030f98e67f4fb8e5a4538d1a5da69ee7611ce4aea0c678dd075d0c8ac7b6c52443f413bbf865162e79a1a3)
(br 135
(pk 7 22 0xb38ccef7599e3fb1cb28dbe5b964ea3c23a79918e32c277eb50a1e7f0ead9957e46273939dd6c2e97dbccb2b3d79ac0a2223eb160182c8ece1851d7b6d1f547991231f872460a590acf66b0ed56bcbb677789cdf2231efcb38fd1ef3821ff3d053246332c87eeb17)
(pk 9 27 0x290770787e724b46493826125b75cec907367823ef15bbcecc899416aab6218ddca04b1cb3fd8c7af2ce1472395da0cf3d7358e53910aed9d49550caa2c4fcf64335a0c2d74cc831939dfcf35b1bf42839fca79ed06319a42b542a3b0776e7229e66588baf03f5e5da921828597982f8835dc3b8632e88bb4959ccdcae57bf9434b0fc574308db8eea1652cf560a24c21674053d6eee183ca0d2e88db95e6352c4eef03e2ea926db3cdb622e52da3d12639262a0eac76d8a8c74b858d3ca9ba0ebdc9321858eaf0c9dde687b94308858fcaf7998533ce116d82dfc6bbba279c3f24c77434c984ea31c8d90b25cedcf167723ae534aefc7151ccdc588bb76730b35ed3c3aeb11775a6635265d1fa32deec3ba3c90e5fc933b53719cc8c3dee735d38aa06f3dde2a89460ff5977243f59c86df00f508a5dcf66d99ee7e0d5d59c27521f913d0bbb3b2575bd5a6f19263aa11ed0cb6455e6382a3d32a730b85de3f8f4c734a3bf1be991a7b3c55f255995ba19336621a30b823d0fccaa717)))
(br 135
(br 169
(pk 8 25 0x2a806f5173f80f3ce3a5ab3be42f5d6b6f94b567bb7e75869cae65d3d30d747a5d0d390edcec71742e1d85abb5d4ef55d973df770ef75f2e7af171bf5f14ff27732b85425f3f82e1a1641b935aa9c7db05cb73d31cd65f309cae61f835557e39e956bbc678baec15473db72f572b5fbac1fdd94f6e2b61e3ba9f9d7a3e2637d69c7fe125d045fbf73b08995f5b95aeb3bacdf6bf168c71c16856bd97a7a5e21665139fcd6ef3a3cc193b8b0cee87f9afb9d7a996b9072f8b88c5824d9ba607d98e7b88982e5a2f81a2e1696b5f3c679fc2e9ce4ca53e736f4752d25c53a4d7d0f73b09ce5f5fc19e6dfaf01dac8438aa0f5eabdb2b37392e3fa518d0ef09e96d066b0b2b91)
(br 115
(pk 7 18 0x167cd6ecf4e27a3de65facae8ea4ec881bd95e8e694db770e5037aaddf15ea94e877b3a3d4a968ce893084c2fc23293cbbb64b2f359a5a33a26bc5c54ef8ee5657ab6c5834fb3aeaf48ff4cad528f42eeb63826892f4e5d90760f7717af32b54a77db3bd2609b089c9d8b849d9c8913bf31)
(pk 9 30 0x189d25959cb6137ddb867ccd8d542b116ba6431b30c56772eb0872f5b20b031bf8c444e7bc75b3b643d7725d662f8f7ecb60185df97fae2defd75caeff7d899557e03e01c5e8440d8e1e99ccf067cbb5ecfad0c555f15298e5b9cb957bb65517a70e3f31a6c33a04b65f63a9fd04bd6bb3cbe15aaacebc1a7865b8f33cc5e9993aa313277129f1a3a6570baf3d763d5f8e994b21b34f33c25079f6a734f2ca5d757a679d4f4e5a7dd7893b3529b6130c501c4ea752cb2ebfb19c327660dae2ef2b6ce2cf309b1a655c4a827313d3a706d4a338f53c84cb31e18864f3d7a3209abc54b65e9119e654b4325b529a712d906445b2aaa724c263985b18a9f3cb259965f63da1cc32ddd186370f23d78cb31e5687c5bf9449874a136c8b8fc018c669be38e2bb2f65e58c4467529cb6e639eab7aa673727d9bfcc6eb47f59aa9264f05cec177e0b35d7f43b66ea0f61)))
(br 171
(pk 7 20 0x20f0cb7dee4ef7f1ff958ffce18fc8cae38f6f7db82f74fb59c7e67b08ff3b3beec237e1dd7dca22175d9adb7309adba7a6f45b22652e81b1a5c47e317a9c03df9dc5f1f391dc09f3c1e651dad279af9dff6d683de567f309944f90e61ad9bd2657c65c83c7fc274a58e87c47ac5b1c901cf442275feb5eb545b3f888e17f5bf78b)
(pk 9 31 0xbd4ed669964a0f3b85c3ff51d49e624e53ba5dbc98477f08c6c71b661e1221dc476c77e3877188cec959abdeadbe79bb5a77953bedd4afb67a9d547c4c321e78889eb3ae2bae50661f8c7792b5d2b445cb2856dce9c9325fc77e7b256779a661e2b43772b3fa0fac1eb0c6265fb77864e7e7198445ec63fdd2c76b81e5f2678f89dcd38ee751276af8778c87def2eb75f17afe1f99f741f56b25d6e4baed2add9dcefe712ec979add66446dfa9d1dae79d8275d723fed8ef67b95eaddf6a58ea7617e15b1744461272b5668f0f87ef352dcee5f61712e62189fd7aa517c970fdce7ae5ccfb715a61115d9fc7f97aa50b87ee75972b1d692dc3a1d77ac45bdb6487dfd7cad0ab8e1facee707e1f06d2c634d4f17e95cb83f54448aa3fbd5eb323e643261abcbe27a0f256f8eb7cf3beaae9cb4a728f96e7273f72b7c87d4a5f25800772656d86ebaad20dc21f9d310ca2598aab9cb672391f7717cb73a7777becad550fd66a54ed5e33d3a96393a76c89ef07dda447c4883f55ae7f1975bd679aeb25aeb13db5efb25cb253d4a3161163f8b8f3b9734cdde36f47abb2fa9cc711bf))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3.result
