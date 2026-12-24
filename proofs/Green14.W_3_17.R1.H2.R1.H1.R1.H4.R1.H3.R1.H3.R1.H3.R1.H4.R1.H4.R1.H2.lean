import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2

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

private def cellTable : Nat := 0x1000528002e9ec7ae0008f0007d3d2f41ea79e001b1000268006f9e478cf2bc50004c3c2f040016a000b8779dd3beee1e676e000b30008f3b2ec4001be0019f0000080081c000120001f001133a2e8400034e7b9c749cd3a6e61d472e0022d000ff392e41ca71e001d0719c580016c0042a0022900015800099c06fce0b7c709bd386de1c46ee001ba6e9b93aadc1d66dcebb6c769b58005f40032cd9b65000c6800649b06bcd8b5d000618005d9ac6acd6b55000b4800574001a0d3b4c6a1a580036c00194d1b44691a1352d01b467e001b9000e38007f19c66cceb350002a800054003c4cbb2d0010e8000819464e0004a6499132ac819863cccb1d0006031ac64001dcc5b15000738002898861cc4b0d000d68005b400248c1b04611818002b1805fe0012f000ea8007d4003f20004e5e9792f6bc17c5de00083000b22eaba1765ccbeae45f97130ab84003120009a5b96d8001ec0028a0006f001108000196859e00032599658000bc00414b1ac4591618001496057e001ce5795d2d2ae16a56cb5ab5000a92b2ac16c55e0018500042800784003e0a9aa5000452a2a815453caaa9d000b329aa615652cb7a94679498002ac00284a3a8d000af28aa24001aa0013e509418001cc000689fa7d0005027a9e4003649da75000ec8001a1384de000f04d9352729a1404cca1a6500043800681304be000944b92d80038400382001db000218008212849c94a4d0002c24a924000d491a444a9212569012c47e000bf000ab23a8e11e46c98a350005b8004e40036e000290003122a8a11644e00198449118004340007a00211000eb21a8610e42c87a144410922e8411841e0016b000408001e10440c82a05000bf800449003fc809fc418fd80035c003047d9f50008b8005b8f83dc7c9ed0009d8000c4003f60003a3c8f180004c00436002123b8ed1de76400444759d5000fb1d2744000220003e398e51ce720f038c799c5000f41c2704003686f9bd0002e1ba6e0f436e000eb0004e800640d835c6c9ac368d51ea6a0fc34c8c9a4520d1800734001906799d0003280077c0040865995000e1192644003446398c330c519a6240029461985000d28004c8c02fe0008d0006617a5e0be2ec609750008d8006a4001ca000410001b800010b42ce002242c8b1800118b02bc5a95c2d8ad16e560b82ae000e300098152540aa29e00171000e48001f0a428c5294500062142504002b44f93c2989d1724e4002c6000bc268998001b40035c4b92d000c512a4a09824e000d3000ee8001d09023e000c62388d8001fc004020001c228898006988821c4590c230851224209220e0017b000588001c40030c3f8fc2007d1023e400112000961e8798003d4003343b8ed000570ea3a0781cc3d8e4208711363840014e002030000c0da364003dc358d5000330d2344003d8338cd000220ca32400300318c41b86180042c0031c2f8bc1805d8007140004a001e6168598007ac0029a0000a158558008a85414e0020e148518008585013e000221384d800034003e600218128490962404c11c2b88c160458001d84410c2d885000a0082204002e41f87c1703d800654000720002d001060721c03a0de001d30002b06a1a0360ce001540c831076184002e81785d000488002782c0ae0019d000498006f02809c1484c0a82505a1203c08e000cf000548006ac000a00f83d000f28001781c06c0e834080190420c40028e001600581502e0a4002b2001790007980072c000c00781d0002401a0601002c08814048098004dc002440380c020050260202200c3780434001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10001300400000000000000000000000000000, 0x444469400c00000000000000000000000000000000) ∧
    ClosedState 279 (0x10001300040000000000000000000000000000, 0x4469400c00400000000000000000000000000000) :=
⟨(br 134
(br 170
(br 155
(br 95
(pk 7 22 0x5f79cbe7d668aabc523f03ffc2f930ceec1fd7ed87b9dd558e212433f0bf983f58dbbbbde52455bcff5510d8ebfb108214fc3b732fdb9b4af3b5d1cf3edb5fc534fd5ea987effa6d047932bfe466edf3c7bcbcff27f2a5414d5578d5f676b7e708e930236bb690bf43b9ab9c6742b28b02d976c2553cee7ae66de3e18f97ba42e648458477ad5e523901619ad3f2c66d83)
(br 203
(pk 9 26 0xd690994f499b9aa490acc6f4acf4bf7341a6d7fc90d5b382d368f7aa22e5541808dea2f95b81f454be055ff8ac734cfb7a97b19e7c9f7af1ce7052bece76909cb652b5fd269f5d0c8fbadfb63d1de422436f450def62551f319ddd2c34988b89583257663f67c8fbf5c736b599fac739d787beb908c69d73afe1fed91f733cf46390aff2b4f80c52026341addff4da33cfabd8e3fed652830fd3f2118ca56ee949a6d4f9fa22e2e867a52b7edd8a737c909faab6763acd3e1eeba1868153e49db19efe1ef7dc7e3dd1f78da3dd4987d2b7f774b9ab7a7e7bb6bf9ebb13d78e818f71fbfe7ac0a37cda7ad9b1cedd7e2560cab2118eac4ce7f146fb25cf6cdb909dccd8cdd59f33f847a296b6133663f65660d9f8347e9b4bf7fc4ab0aa89d862f63a43b612bb695bbf4997ef90283298bf18f6c2d214f87bb1de9ac877d)
(pk 8 23 0x1ee28a93b04def6d8631ffc772995ef4273d6785cf97e29908db4fa94852b13b9ae9618d2de52abc21d8d7bc3dd4c7cf46fb31484c3f832aa42e73dc0979eef5add035f4bf19a4fa7ee6be40ab71f9543b0bfe1a0873e29b0b360fe6d359ceacf5a54aa9f319362dc4dec7bf51a99ef49f5f8f62d8614ed9fe9f69def7ab0c68291af67fabdcf08c6c36617e66d5f3fff671b6ce046167336133d4da9f57c19553e834fc3f3fd85b67e92b2107c3f48a22ef89a4229c214ddc484397fcdd927ccef727f9c4ccafe7a797431cf9dcf77aa3ee55852b26c72f7b0c21d59df87f217a33add841cf59281bfe050fd627e99b7caac53ccefebc7)))
(br 143
(pk 9 28 0x9f16a781e0b6d916a9467c4e3f6ac9255d78a5df97e7bb6e4c8f4183cdde8a53e6f04cdbb3b950ba3ca41ec72492a33a633caa1d85eb2b74238bdef1bc8892a247d26377fc46c42d3af17868de4a8591536aa8cb8bb8c7af3dd7ddbe0e1b3e66c2de92a6b4fd3693f545e96e2495fec4197b8efdb69a7f6b8459416a5d9a6fb3b3366755a7d4f08a29f7b7cc16766d88c784404348fed9b8bc0be6232dd7088702c086b9a8bae3913b4fbf329dbfe277147c358e26b5d64524fb3a3c1e9b4028f0d1611ca229927c2d53113ec7e9d074da6bcf1da0c04255ae9f0422246d5358cb36eab1debce4fc24bdd3adf69d3f0ddfb9e0baa393b33ed737d365527c89de7714fac3464bce6492ac79189ffbf527e7dfae111e775abd1bf3e7b9e83e0dec69bb190472fdb6bf98c0a9f254ff8799c2f7b9a78d9b610cb05f3ef617d50bdacd3379ea07bb0e373146468342f96c6cee6735b98deaa37af03c35f24fd9c452ce30681e13ede83f0d1e85cb8fb3)
(br 163
(br 111
(pk 7 24 0x6723cdbfee3698f671fabd0358b8927f629b083fa05671adf71b766deb24d1f7a19cde44cf49fc9f67b86bb8f5eb2f1e868705b3d9584677af9699edb54983b88bdfa22868c5649be78399b1dcef29117a3d83324cde1ad36c2d8a9b5567bbfe833ee3cf97a33c2ddcbefa33b9a22f7b7cee0d229dbdeca2d6b8bd64df23decfd23)
(pk 9 24 0x737e9c4b13724995acb35aaf0f7e3b67366c3f124ed5ace358d7b65327e6d9bdfce2b5f08fb3586a927ec666cdfc27185d1f19e36fe5d909b6e71e30f88cfbf8d0e6db4d4f2fcb21f9dac5562669847478399c8c0be2719084cce8ff91ee830b178687ec9a3e9fbe5155fc479ec2597b05e66dee8197e90abc66c1eea5fb5a56856bf774b0cce81ef99fd77fc3f2fa230b75f89861ad30e3f70a6d7737c2f7bbd36d98ad754ccd9fa73168af3499b60a3921586678d1260a8f619b81fa560dec294576e3e6df33d91092b9e46d5a2292a74cdf385e3923c582f9f414e2900e4ce71f31e51faee763f46e83b136c260fc958f01329ef7cee460d61b14b547c44a43222c52f228f7063dc7846057e36c5b9cbf254e72248e6fa3681b17336768fa795bc4e61c24bbe67b3ed97e831159ac5d0333784cf4febc6717bdb7))
(br 119
(pk 8 25 0x112e87bde425996298f712b10897862dbe243863453e5a4c9080cef7adbaebb4cbc6f039fb9e07a6d523dd5aab0387bd174aaf49d3e61853aab78de52e203d765d99ccfd4857f3d2eb3dacaa56bd0fcce52379645fb5b7dc4b3298f6dd9effdf707a0198f0f4caf49d983cce9f711bd9f2b0f72b47acf454535ae057e83d547ebfd5a44e9b43f52ff978de178d3b7b01d74ecf77fd55f6908bccf7ae21a274b32078a6da85b3cf63d92b7ba6d554fbd37e58bcb2e2463f59f84af13a4263711bd6efb37)
(pk 9 45 0x242972142b4ec42831bc357f56837cbb6657be180f66aa0f8bc1a80a7dc5e4dac924dbe6ab5aee70bfc31a9245ee75af1f009861a9373556e63526c6f4b0e495aee717f33137fd2b46ac5715b10b2a0c8fa14925973bb2cc8573b6e3cf53267078b75d9e5205b36e64d8a6d356a0c030fcdb7e9653a2f07bfe3749b7decfb050b31e357c84a930764703ee69fb7d8855e329646599398c8fe13587f82d9b591edfaa79155e2c93a7efb4b1902a4d9ec307131217b7a3dc730c19d5a63165922cfdcdf7b6c21ef9c189c0a0b18ca46d998b2cff37c920553d2c4ec2fd2cebcdb0b7c9fa66da729e20d25869db9d98bd26b5dce27291bc38ef1c09b7d86e2928b228f76666c7b7ebe5f6b14a73fdcc67834540aaf4b6389cdc8fcf05fb6cf63a3ca5baaa3e4bdede8590dac78fdbef66333676818b598bc8ab11ed57d814fd5f46c8264e96af716383cf8833241c7aa69f47d2d4f14d7965c48c16b5dbe230e5ceb206dc1f84d9ce32364837622c556c7873be73979b7eb14a86178563739f3dec41bbeba3f6ee216ef71eb2f9610798d2c1d2a5d)))))
(br 174
(br 106
(br 160
(pk 8 29 0x33d2b325ad0643e7de5db2da844765b39e2b9a95f64a1b8c94d31f8ebbee33ece93a1b8b80f33e4ee996cd891af3ee39a5e2acd0716c3e8e00c79d84c1dbe976b8b34161c35046a92b9a0d959fe0becc4a8edd2db6b814a60a18b3548b88a172abd225d6675ae887c0a3693b7e93a0eaa832111b982f298c8ade9632e244292a75cd412660e62a869f6392f4c53375fa959c64211b5c16efd0c51dad92074b3718bad90c63b5cb6dbc6bb34ab1e59a532bd9863b2b1d0f9caa67b9a2c6579c678b4adbaec8227dc5ce8534864a14fd0ce25b014e82e7dba1aa27fe98c56b07256298fd1eddb32cda6e7b5cf36ecb1c8a47)
(pk 9 29 0x7a2c83841d91d5ae6b789005f69a82b70d79ad8f44c77e364173a39eb68071c191614eec828785cd070d508da4b5cf39e67bd5b4c3e27765d326009c5f3efa5133d6c051e6789a84355545cbef513cac5144e785e500a89d9544652171015ae0f9e6f0bef4074c4b5ae7b9ecaec91011b4e90d6e59d20421f6c92ab75532a5773585545c8873f9c738c76be7b1c1cbe933d59ab6bb232ec1766c329037dfb7714f83c8ad37d88bd6c3413b23ebe30dd80b3d12232ce429f49b9c4594954797e58456b8ca7d2da65f1327ea89382765f7a16d4c499b9ced42b5ce68c3eb694cbf4331f8bf22ada232aa08ef4f753ba16bad9e56d416362d9133f1c5f0b50c50f3eea2dd3d0d492a5f8ad5b0f7e72cec5bc30d4f9bb9e07639954bb304826baa4999609dec36396dba26d8edd7357cede8639db5c8235d51ed156b0d8e765b5af86244d3b2863dc1c77860904692f1b258163862b5241ca13db477869422e881c17070c37cadba2636be2efd))
(br 114
(pk 8 25 0x1e9540e1eb2821349b083f15128a6b7c0aaf3fdf64fe9b0a8afcf3dd93ecc6b7556533c4d86e6451e5541dd399067c2cbeb781841e6aed65ba2498a1714cf4ee7fb4c1eec93505ba3f28a91358a0e52c28f4187f666e9baf57e550ae09f1aa451367506df15ead2b63a361bafdf65b8fc47de0f45878beb62d61a8a0adcd681810be8293115680935e8c2aaea9b23adab6736b34f082f0c29ac8b2a98791fec93fce2cd9948b352b269dc8a822f67a0d8e9f6fb1b46de86e72911f785fba8199e7490dd961b150359b74a5ef1fcb)
(br 156
(pk 5 22 0x5e2eab9cbff7bb2f5a3cf7bb0d2906ee9bab627511b8a6dd45c523f40cd659)
(br 98
(pk 8 23 0x5bc404458e128b43b98c834e5f1cf0d6fb23adaac9520d449557af8976b82345a6af0943a3159af516cf9ce0eec17870f22545a67784aad6254bf1e716117e3d493ec2aa524e130f7aa11fb044a5f64ed30702af806581ebc971e835117cd32d073b24caf44ce16699d8992b69d531c9ca25f233ef461cb33c2ddc6f2af092a052fd431a85bb2f53b650dffbc4e0d7bd4b4e64d7984dec79f09d2f993eaf4852dcc6afb3fcf79316f9c25b9b37216b18f12670b30f89c850fcbf3ddce52324a9ae0c524845b973e4aee896e99373a242f2386716574b3fc0aaa52e2b6e8c89c1)
(br 58
(pk 7 24 0x165971d268367cadce4fa55da57dd6b9d98ece07d78aec564c94e6b368e9d01dcedab2584df545f8b17f1e0217ea7554d602c93b201e709b0b3650d1ea2164ad5b0a81ec8e4a9faf7a8910fd3d73a20f3b63aa9455e058a25556ca1fadc05ccc6c1f81160562c103c7bef835239d64fd19beca4a2bbd09b0a3c59a38c5622930b6472fd3b03)
(pk 9 35 0x27ca48db0afbaad8fb8c5692b1544c7220f09e317650354cbf16b0cb22cafa132fadd05457dd9e7e906a467aaa0b5a8e7ba3e43ba079fa53398b1ad43647041c7909db089c6e9328bdfb8adab014b2fe98b60282a9bedd92f9256e961361bf98ea1d1d91d5e2af1d86028f5b97c26be9bd44fd3754465dd7aa47b9e8b66c7ece81bb592a96b739d11ac6b893a04bec316bf4e6d3e0f639efd2be7a66d7d1bc8573abc4eb74843767b258badeb6315a4cfd291e94c133d26264fb9b0455659b64987c4e46d8ab7a36b953ac4359a7ee3af232ac968a6fb92aa2484cde199f3a7b86a527a8c4ec262ca38fb98e2d05c109a2af533d644aca69d7a1be186f4592294aadf45c29ada351e45a736c351255d2315f64d32901412556e9f5597944a8586ca933f53aa2bee162da0f4a86c8eae3f53add14cb276af2b8fdef))))))
(br 182
(br 106
(br 160
(pk 7 20 0x64b153e7fadd3ae32e078733dec046e3b3773e899e0f2733f7c0486fcbe6e7e8383cba5b18f7c691e510e272ed699e4b94c4c1f96fd8bcb9bf3efb3ee3fd4cf4b974468f7acbe4b87992b6f54ea7dc5bf47029b165dcf3f3f4dd9f2f910812b7cb)
(pk 9 34 0x610c8d56bedbe0a56e76714e0855b211e7e19edc7e34679706bdd15730c97ada69c9bec16015be8fb7cf5b45e7babc4c737604b2a3d3ebe0d0e3980b3f76c910e7acd9525699ee5b8d6fd6936892e2573c52667e456dd00c5313b0a4c457d19cbefbf3a46d2551c231ca4d097d9251f8a6e83f11e29fef5a4f24132f2a99f451ef59fe05ad0a33fad32a379fe23738d07e51c5b680a1edc255faad0b7b95a255ee1a0f76374347e0551c03269fa9d0268f26bb070fdbefb7bcf8ecdfaabef6c713ac2cab3294542deb1bb9d111a5c4e4d27fbeabc42865df6055b8e53e52dd772c7b095cfa25176c703c9da70d5d11e4aabd0b814bb44c633349401ceb4d545e7637934bf8711bd5c41e96044fe5b4e5f3db4c04745972e14c3dbe1ff2d240f4b372751b1beed931925470f6556f274cd05397f627e53c207c9456cff149dc9275db26fbd676e611c3596fb30bf5259f98a05a387f99a9f87e85f26dc76fb4944e4902a8addbe225f318114796dd1ff2e4b9f28f8e92888cf762751236d30b073d86afb87e928ddeec94d5b))
(br 98
(pk 8 30 0x456cf632cf44ad975214e8caa777c34ce33fcabc32bea75dc26336beb17e92a6ecf8321a01a9024cf2276fb09a0dd9a271a39cd3ec95fd8e6751c9f71976f974afeca0c4a73e71fbef3dc7b83806237a9db4cc65d02013d96c4367a8e0e0be72d0f7e20f2fc78be775419d2e539f88a3d92b13dc6e04d987da0da64cdda4c1c1881446c6375c1e7c094fd85f79e7fad823d5292551e7e8b4265d57cb)
(br 156
(pk 8 28 0x3ba2fc44b8ad4cc6520ec21a3b9d3d81d5b627aa866707afb3c5dc19cfd92819530f5cb9499cee050d074561255cc92ec131819248aeca6c92861e0ee5d44beaf7ac34ce5d3d8598d867e908dd03c514fda7d1e374b50d5faa14c16cdf7dcc1fbd8859651af339c6b4bfd59fafa9f47db81e07611ba069503d5179841d034b96dda7d1e736ca8652e5d10cdd968f4e9437bc6ea2f70e205254dcf661e6aa85d1e9fb740cf7e928e09)
(br 206
(pk 4 12 0x2c545d76154b9d61ab33612e8a60275)
(br 180
(pk 8 30 0x255baaf2ea59667e5b54c59908eb912ee3a3c3dd1eac772596c88782fcfe8f92c7596289d842d456e77578b7533d9cd9538f3152a29aae5ca38533f3dade8b64b7dd5f47eee54b7fdcd0cc7c96475e4079752f3f55afa2d4b2c96d92ddc5c19b5356c539b2556f648890cb73353a117e89507b88fc266dd537dca3cf829c79747b7e81277b1c7ed68a68eaf55bed210797ca33e022fd516921592d84e7b2d923a7d45cec8e452b654a997916eca92f3f717aa7cbe19338dd214fd12ddde5bb36ab3171f956054b1d2c9fad93f4ac0b642d06631599f5ba6867e8a6c28fba8607bb73f40a4aa91fbae50dca8213ad5556c8e018b4b6dd5bc52aa671696e7e96229d64f498fba7434c69f2551e772f89d8546e13274f72e25e2e43176fbba45b022d27f44fd19af7)
(pk 9 35 0xe1197591faa3ae8f2538e130595b4be39daf8fd2d16fec53eac21616e359517a4275a26f8247654a639613aceafb6fff77387eb2acd806f69d046b32d6f1fa1fdf7164197ea95bd853aa18595b3da569309464357dd8553a1f9faa3ba2c948a7d6a8bbef16dc56e047b511b8b52ebeec8e7ebdedd2dbdc2932022d2e8eb7e93333e88b23806f7b756f2d9ee9d40fa45b089cc59e2935b7490ad377b7d945a14cbc762c45f53d7de1f2e28676050e1ac216b08385bd859dfa24bfc8b20f5f0fc25dd84f8a75ee7152112de29cd9ce25f3f52a512ec19cc17c4f707d681e3dcb7c4080f199702be55a2f03e63094537a8dc2d83debc4530fc6e02b23b0e119084c97115783ae8b6a1ba52625dd8b338b4952961962fd50896c3403653188c7e94dce3f5486788392feb2b5c6fe49fa8084c2d8b788dd84a42e58275e0bab6f3f))))))
(br 186
(br 156
(pk 8 35 0x27d15355e757ae09077c1c9f3d771f6530fdef074a80312adb139e84fa729bdedfaa3d971076cfb7af703f11ba1fb989f6d25077386f7ddbec2077a14ffb9cd957bc018a70612a8329d88af2e22b36aabd622c2dd0fdefe200c6e4c507473deeb6e20c88c829e1824c4aedb36af70bc3b7dc5cf2c671a054537bc2547c7222f549a886c8739d5e4cdef651151bfdb876955f2bd6e8a37834dcd61bcf65c677b89cb7e60d7fa426dcb7c9349b5ccbf06751eb76270d070f0be341a1d1513b4e756fbe5cc6ef7a5f12dc1eb4b73b197ab7d2c95748de2986fc6776908d6989dc6a954ecdf1982ad138ee89de3ac1aed7e373597ddf250ca673970a6829a515b9d88e5c33f)
(br 180
(br 155
(pk 9 27 0x1ac37e09b74df09e59f41bd04d9799971ce932bf946423dbee115a77aca1a8fba40a8debf89a6fd6ee6ee3365751d7f3592ae67fb286d58d6db4f886fe84d8a9fe1308ce6bcc58e8365767537465ef339deaf099dbdc63cfa8556734d43464eefea426db5938519fca1c767ae66d9dd17c9d5a739bdcff41fac7b9faaf27cfdca326b6da6d73139d44d9f8d3f37a89edc4d908e917d17ab1c9a95288f77a9b5856f77315d84eff97315853f3f5b6f93dc9f6dafe11c9354ff4180adc66f28c7cccc5d839d65955be1ccb9d9b72103e4a9b7cc0e4d5de9f7558df80b4e83138b9f8c815564bb399b5fd4708e4d19689465c9284bed852a255de1dd6b2127ff207fb7368cdcf858ae17e9ea9b6491a3bd95a7c6c37ea22fda9549caaec275ba7e0c286ae21bd69092a8926d76a21fa5c254a6a3a7e674b84724e6d6361fa422567f6d564fd55d7143d2f3b4b8c9b7444e7ebddece69238ca8fc9a54e7e2b84d061ab7bfa32f728e0316f9f76b006778ae36544f7134fceaaaf5956dd6f006d6286659b0cb31c7110cbe7)
(br 165
(pk 8 29 0x4954d5a848ddf666cef9f1ed432dcf74fd0a93feb65134396e22fb6989c3b77b2888d40369bdab8f7ba1dcfd78fd2689c4526fb4fcf71ba280974c22f498e426752d49b308283d1162b2663ae4c6ac711138e5420322e4d2dc4d5ff23234c4eca930397cfabccedd513fa09add3f2b83cc69b6127e8bd5d8cc87c3de8659213eccd924d65e19c2351389b5d28d79368d6dddca2336f60ead196388a85be19b4d7e9ac9ffb3a80d580f7eb75b68f4da22cb4fa7ecab71deec11fe4c32651f53e5eca2c28f3da5bd56ef94fa45cef170ef8b9789bef970cef7e54fc2dea4fd350b96e8a2f075580a0c908276f547aab925ddf73d584a2f5136be7d54c3f2161de72633512463f94f9f32eca7c82a36466fd7ba69bd985dc7ad2feaec35275f)
(pk 9 37 0x9f96ec20d168f9d732dd12f6fea6fcf93e4a8dead73eb1761196575d9c072f550b3b910ffd3aa9396eec739367d3f7b80fa7c6cab4660ce68f6d9ac3f3a92abee934b9eaf5b7ced3e4fd9b6ea0df27547a6d09c9f0e056e8ca5cecea3f39bbdbaaf14220af6ef5c57383c0356bb7c9faab26a7e836f8cfd8223514c358a2163dea77546ef5b4d2ebef6a11cefb99c92bfbe46e07def4e39398ae65734adf7237be7311cdb6f828f70648bcda5f72be297c5762cf824b6e45c951f84742ae22547b124a613b77ac6e5f7135cfc7e8d3b9bf5a6a17cbd77dd211bb8a7d8aee4da6579c4ff6dcf4724cfd73abc44be9f8fd7751d215690ab8d4ce7450e4e20d71b7db05cf88bb3986b7b1133bf499a3d214f83f1251e19ace42912a19ddba7dc48a46dcfb65b9bf8b472dddc9ffcee84abd835eef331b28f6ecdf4aed84643e19e7399baa656cf8f6ee9097fec06ece453b3bbb48cd7e8149f83a4cef3bb9dba1a834ab8dbba9c4679f7c97cee6b7d92a83479d5472369a32a243bed6751789dc53f5622a8ef70fdb70873ead6295cf74fd472fb3744e202ccf1f19a273dbb7c452635153b17be47baf8d5541e0477c74b)))
(pk 9 39 0x4fc68151508e451eec5076e3deebe52127fccff3ab2aad1e4d07bde9f1b839dd8e7bb885f2e272e96e4d8dc85073b1cd75f7e89b6f74b83c4e0b650789d2e5d3fcbc1b3ec71378bf4762b84cbd1f0783a42273dc644d9faa11aaaf9eaaa834989d8e37095c4efec4daac925d1183be5eb38d8814ed6eaaca0f02963d868c6bedd3b3bb0ab281fde1b9567eb13b65484081eb403443b0227510d098b18e9b56ae9a709fbbc731b7c7256975b74e67efad961530ae5512b67d42e5c9f5bc1bd1353699c648226d3b6d42754b9278e4ff7cc76fbf47ef104d362241160b26d83b705a8bb85ec741b4d1e0f26dc57cc71927652dc41db9d8b42efb1bcb7f934efd7b107d49999688d13f3f44566cf6fef041aec257bc4eca770b71aa07b6c057eaacee2ac152e42ad37c4727f151ef1497286af3ba5a89b846825faa26cbe5176ad17a0a42aaab3ba298a2fccdb155a35bf3e09f68b29d8d4ffde28a09dab58b3e7b07a5a7e9b4eab78308a7eb756b141e96327eaab6c5bdc2e7)))
(br 190
(br 114
(pk 9 36 0x38a8877a99d5685d8e937d8680aaa7ebea753fce4d413d5082f1a3520a6e7945ddcc2c0e5e5d33c8dc4ff00e5d8e0da10fd2b5583cab3bb0a99f49b0d937a8b3ce3d2ce9910ac469bd517ab1731b8216636037656f59aa149a3632ae23c58ae1a2f0e025d0cfaa0b4e4a2be197e01d87ccdb52fc9a1f99d1eff9331c86fcac42632e9e8b1785f420df0dd2fb268cd12de4ceb17e0d041d7046aa1c5dbafb2682edd4473d8fad6d569970cc6739bcce8347801a6bd37fd0fd47a0ee2972c5643ea4d456d266f5d3b3016e7a175c2637a4abf97ebe974149974041ccfa2c36386bb01c5e75b7d0766feadae94ac0caf8b01987dfb7566a311abb2ab0980b9c34f261a8adcf40840917abe0b1c838da8435578467a891080745cfbcb1c2d86dd22b39b262da8aedd19ae9262cf3c935f65d2fd847b3f2c911267aae92bd0d18b0aa7eec97e23cd)
(br 98
(pk 9 28 0x136f423bb9e678d1e894e916760276a51c239d868e2e113c895fb1fb2d3e7bb4d845ef52c250b2557ddc46f1e51ec5e5c62ef4be640354d34b94458999e31f3e5d85ce1a13ca11b162f4be19bacf288c86a314ac9b7342507286d31795d5506c5c22be76f587d47b97e2fbd764652c64cb97e9d248bc65cd2c0544892e0ccfaae72567e678dd66c458632e6b6a96eeba14c30cf842e6ca670d48624f74fc225eb0c84eea921e68c93ebf2252f257a8379cab5d82449ee67d13b7a86b4d256197e328c5b57385bb24619d2e457a49bb69904582d2a3d224fad5f6324157b0d52a9bd861917cec588a4dbbc4ba02b9fa23700996ab1f661ddea09052cfd0f77a7709839955f77ac336d67d54046f7391e7a320f698d765252fc793748cbac32d)
(pk 9 37 0x6c624cc0a457c8bc25732556e820851b46f4b99f5dfbae074102f0f8b81c124fcbb29eb4c1e5759167b65d91688c0f2be38ae9d1a6e81ff925866a174834baf50b74f3424ab2a1ba5420eb3b7945d9ffc21fa3d7504b9c6f7a9105a9678f658e7cbd1660c7a59b71652a0be70cd10deb477543c8d1e8125846b70c5907898ecf416371705b1d740bb3823d230eb973d41119d99b0b2ffa8b77a1cb7552a89b73e2e5582674adbab2887cf57a0b757f72cf4ceb9e45917e1905758e9350a863dceae61650c79e68178b99b1e5865f09974f70788da60e1a02e69faabd228a5c672a0836aa56117623c20796cfc2211517baa97cc6594b1b8f79d1a8b553dd73accc797f73361f9cd95e7e51c5ce750d12773b67fe513d8214d04aeffdf4349663cb9de423dd455a7e9432bbae22866beadf3e1ed17a9daadce0edaade59c7ddd276c8b46d61cf)))
(br 194
(br 160
(pk 9 27 0x44eedf712587bfe46678890d6f5b65c772f3fe032071ead08ced8bbfeb68bc8301a7db64547d7c18e5c8b9effb9da61c5a32ffcc84333dd776ffb7d5a2d1941128d35773403479158ba0d1f17adaec8cb0ca631b9cdc67f39386543c840f13810457da6c3411a4bb4c974b08d2e6a2f03e9ab425220207631923f8b85e236f08ed423061fa45d74116a4202339e378256794cdb698d0ef0ead2758e434256e9433191f31bbadeb68b464dc4eb64b8e72283cb99eec7fbbac488ee7343cda56bfe9508c78a63d72e831c8bcc8ee345b271dcb505747116f763948bb75a645ff19cf178b4b7c1618ed7c9f3f4ff0fdff416d93ac554cfe73744406118c49f1a263297e5cf797356276ec89c35b601ab44b47808709d6c3b87908abdf9725cef8616c47dd0030fb64bb6cee57219875a61bb3252ead4fd6e9f1ab6cfdcf2210d2e998b619115683b7586ee8f136ec2d490981d7c8aed8ef574c1dcb56f2e2f07138078bbd)
(br 172
(pk 7 23 0x44b6e564db9c84ee42ade0a78267af8bc837ac9add252fc7bcb0c8547a0d8d83a84bee21a12bb1e41e224b8ad9932f925974d25dbca7e3aa257ec35b91faa26a5f6cec779daacee9f0986a0c252f9104eb5e93e5fd31e9ea3b3597399dd86f5931eaf9c4ec6904de3dd30f2049105f26d311ab1ddbad80361812cf5bc951783e5)
(br 176
(pk 8 34 0xfd67bd4068e4d41b6ab7a6d32a428097ec91355d22e61fdafa92acd58841bbebcfc350bd37fa4bd5957ce30e5b9edc4d3f5dc1ab24ba61bab3dd80cc158bd6690af956c81f7ab4c6f01dd12381c09b99e6553f1bc041c4ab667b18ba03478684c961353f5f2d8733f14cf0765496ce4fd887967db85bb7ad27c1e7adeeeefb00d580917c97773f494cfaab0f30333dddfa00c4e6304eb728775bd6a5f742dd6eb427971195aca96eee5ffe85fcda7eaac4ddb36e42f58ef5a132cd0f86f45bb0de8ee7c252deb57f1bda60f1ec7815811f21c6f0d5684a4e90b98bdcee24a846eeb7d5)
(pk 8 33 0xf548512d3105cd3ba3e4d9404030997d6e671bc264ec6dccc644d45095eae99f49273fd5e7b9fab7b99a4e087788e6576cca3d7bcbfb89a0ab99a4e2a6d98d9a83d1e42b29bf209bc7bee94777f5689105e8f5239ccfd66311be426128df8de32b7ab4a4dea7202a77ba5ea96b64a90438aef5b7971fa97248de1292a6dc15d1fadb4fb1b5684df6054be7ba8e82e6a3f98f6a86fd23ab4bfab7b75885d74ac035789d7ee8f33a4e5cbe509e51f73404265d7a8deec49ad89c04edc4955b8d3ae08a50e5e09d90a0e0acb6374da9fa42e2fb568cf1e0f2716f6cba1a02aa93e71e8b43f7993e9e79ba0f188467b66921c3))))
(br 165
(pk 0 0 0x0)
(br 202
(br 180
(br 115
(pk 8 22 0x5b6e0abccdb8a7c3e805970e7eab4261745ea228b46f270d0ce272151e2ea82c08456c230b5a2270b82554936cff11973364b9fe6fd5a6d9b9ce3c22df47fa85a88e7423beefd25d6c8f734192adf3367eadf3e1bf47b9a6b77e5b3362f0ff7444e9cdbc933785ecaf4b92ae230dafd6e99b7707ba9cda3dcfcaacd9159534ecf8af04dde65b46d00c6b4bb9b2215f71a77bdb11e7053574fa3ce7649fa1635058d4a62159170d50ed8c9eb911bca6d419146ecae756be5beaf3f45a9fdf72da369ad95)
(pk 9 35 0x4bb4cd4cd92f3f73bd62f35a88dfab5064b8fbd458097d6dd76e84bb9e75a6375b012470b1aafa655369ad536491399fa9f812ad91bda6975bcad4b1bf4db75eaeb88b1a3c4d1305bd63918dfa7756baefb510109a3c955d0cda680ade9b4ba519f9acbe5b72ae74ba3c9c4aa5cbece03bf45b0f4f84df6977feac960f94492d92a3dd7cfb377b274049f9ec954daff84e8b9cba19772f8db4ab591b376ac5fc91facda5a5c063d8cda6d0736f9cf74f93ebe7b4fd942744ba773756c68f625ad8fd9f84d2ec9dbc205a1cbe8f69cf76db7d3f7b39a555e4ffadc585a63931a580d50fd7302899acee9fbd67f92a07aafb1c8089b37e633249b6899b7a8599c4504a2d923ee7364da10b756f3794fe5c0189cde5eaefebc0fc8606d54f934e552e534fc77b1abb75eb41c8449578cdcbe13993e456744b75455ef59ac1c647b9b4394a92e63cad389bf65b3fc4a8d1ed86a8347fcb82877e6b3e9717b61bb3e9a9f92adb1ac7fce4fbdc77e6a9b5d75797464b6022f077ab9df67fb7595565c1))
(pk 9 33 0x6e82835b85990ce57f4ca2301bfe5f50e16e996298609de61930795d5a7b3362309b0c68dbb72ce0938b3b73c9056a27ede58be18d7edb37eaaac26caa1c20d276186f7b6e99b1e5d6286cede00f9c896df3406d1cae71e46ab7afa2361b75cd3364d7fcbfc4f720978082d04160304edcb482ba0de327586e12e98535fa0161e993f00c711784c26438633171bccdadf0c10758adead713d84add738f27b83cad7eaada62d015b16e825b84f55627b0ca094f177a189b3b6681984e6c98aad1b0c9e459a69ecbf4fd0a27f8643e1299714b3ff9fa03ca159fe130f122bfe2f2d8de5342159fbf76c8f4bee963ceb7825e69ee48e66ddf80fa93f1e4cfac226ddb16db6e76b065edcf3f0f6831bcb531a3dce79fedbade5ba5c9a48e9fee9e87f617d33bae7962b9ad1b04d86ab0c3d917bf23604b24b78f1ecdcb73cb0839ea4e0d5a8f6eb4b81e6c6df89c60cdb960bab019d76ea0600c128f27ebe6744ade3c86e5be75515edc5b275583c082da8870d6189c5b3709bf574619d0bf649ec79b741a06037d9954fc5e6b2fa3cb796eb9856c9a7bd991))
(br 114
(pk 8 34 0x9f9ecae334b68da6bbee0bed25f7c215e2714c6db716c91f72fbb9b2153244c6242113fdb6366b75c8dbb49dd43316562bd4cdb22724175363695b090c9f22d5e79129fa5650cb65ab1494bf77e16a7e970fd2db676cffcba7646f9c161ac116b2a56ab58a4aefdce93a146267f35d904f80d8db9f3def74dbc3064f64feda56739739d7cf50b823dbb55e78d4de5d977e8c56d00d64db61a7ec22719a442a9a0601b24bf2e9649fd891)
(pk 9 29 0xea3cab5fdcbab34c664f7673f16cb2763f65acd5e8f25d6630e5cc6b53ac6f443ef52edbb24b53dc4e936f97c0f9edf27e8dd6cb7128953f52eb33f1ac2ea803341d178918c0910f2dd2da3131b0c2612a4cba66c46f501ff942a1a081b915b1797d1e130c42442127ef733ab4653e771bbd8451f73187ab373f55bfe7b87fce25918da1d91a11ef0476033aee76ebfec6cf709c06a18879e3d8068c5d911619750512a1e6a850406c7dc43285ada67eaaa4c0facd75d1e02e73184cba237aa0adc45971c88cb6e20b3c938277b8f4b31bd4671edff9722abd2cc6ad763170b7b26639011398d2b7111d520a5cb613fac84378596dd7a139e99ff236a2fce25dd8efae3641ead28696a11900f747617279e508bda749b2bec6e131c98da6027e88cf6277aafa311ecba3245ac986c9739646f015b1ed259f8b6591e73c2da376600f649c899e3c97c251a8bc4671137a19750542f513f376ccf5f70f78b808a11a96f1776ca1df8b8b0cd7e943fdc7ec95ce67a87b66df34cd8727e7b2ca4c1d429762e5b358036ee79682b726dd2d665f84a2dbb16e4bb68192ffe733f58a9fa59de099b20a1572a7555e1))))))))))
(br 170
(br 119
(br 152
(br 141
(pk 8 28 0x6d4a6fdefc43aa7ccf81fd6e27af250369a6d1fa3f7fc239e6f7de9df85912ad53dfae725474650ea7b3de6c438485e1e3d65e9269af9211ae61e871ee5eff85eff255cc9cf5b883ceffcd9be2dcccfc2924160fdce17dfa6d018cd9b24aade8a30a5e6144d7787d0d9a7b9ad308ef7b7e56c97ad29c25fb0bc8dbc4cdadee6467da42c3671fa33ef8d93fc950b02b9a061f99b0211d6b1f7c41ead4da6e3f431d6a9e3aeb86ace237fd2559)
(br 101
(pk 6 22 0x579fa5926d1d53c7ebd30a462c9c8ba922473f79998ecd985639b24b4a921fe90a4859d5ae22e93aabec5e9f)
(br 121
(pk 8 25 0x44b4c6f6141cfe9ed11384333e5c1227b20527534329aeb4842b7b8f38cdc94efd071c896773e7b4c5eb5dd2b7a3e0ec3339a180629a246b7ea4ae68b0585e4d64389a79f6937385b7dcc26bd9f3fc955bce79665a799cc6375f954e71d19b89490d7ce10c21e16a6e6bb27eae92ce6ffe1cf8f3edd5f75bc2cff255fd318dcd63f5123a0eb39cd678dc4ed363637a4cc60f4f086ba3f1de32f35b567bcd91b69d5f8644fac1a0ebd4f8de9267ff44ccef6325f5c93076569e39049c9505d11b881cb5d3ae4b82cef7)
(pk 8 29 0x53dcd779cd5d0779d29c77f17b92a928afa7d52fb6edaaa69b4582dcd0ac4b8929bd63bdacfb4b5b9b95eaa42a8add5a46eda95f86ce3df4e1ba5995ed692c021fcae6bdcde43925686eb84d219de031335b90af788d6f1799f8b86a89a1acd138d69b4ca8de1db554cf4cb2b2575aebf7e05bd029fe4abfa966b00d037fc3f2699c6ebf3fa7de9dfce6e1407c3c709b851eeaf0430ebda2e7ce2bf9c68d4933781f0cc7076864aa8bafbade65962353cca6569de8b17d8684882ca5e5f0368e4b223053cac327ad31f15ef43d77d10b5bf4c7beb2bd2cdc1b90d925fa5b0ccd8bfc295a7ea5c492dcec97fd7939d655e0317dcb14e95f3a2446d3114e4e81a4c6ca53bd6158eb7a9e374912e4c01a5f3f9b9f))))
(br 173
(br 95
(pk 7 27 0xbc822e9c579f1f2c88cefcba7f7631624e15ae23ee5e6860bb349c85c401f345e2def05afd8e47e9e59cac16ef05c123ec65174ccb3cc58421e780367f9b6e8855dc30926327d0b2117a4d6ba902dee715e52b6100cd76e47dff33a4c5e950d93dcdc41b3766192416b2e662f36a5d4db66a788c95d32cc5edf27d8dd20a71bf4856bb8b08dc7394287dde92af0f19)
(br 115
(pk 6 22 0xbc2c2f0e352499b555f41745862563e5535b4e457a59955e8d956935afec33fcd0ffa636157a061ed6bf47bc53686e6b499912acec7)
(br 105
(pk 7 24 0x13ba45e17c7dbeb142466e9ec276f5994350214d2099f6a7be7c8482d67ac0590afc8f918f5ec519fc91218f8389fb423d31e8781d2353d647be18af179e9d2c745860e517822cf686790b59217b078b0a6c47a2ecc84ba50544f6af5aebfb8b09629a7b83ca3be95)
(pk 9 34 0x185af4985b4d85496383aadff425eb65909047e452fcff3ddbecd81705852a1b366374da1dedf66c0a76d35992a9b58eba0f7119eef0ba2125bf0445edad20874d6377492a765fb8b0a883d667baf8af02bd70466dee7fa4a5fa4ced660f1b92a6b76b38c2c17b1349087bc859447e56fe8bf9cff6fc10ee0d6a4da65f1eecf7b37fb4743363a9ff591f3759914c2ab788efc33a31990dcc2a69ee11c20e14baa2cdd79ac5897ef9dbc424c16f8dd265d27fb71d36906ac908781ee28a322fb2122b883c45c28cb25da7b59e11c566ac205768e59c07b375af40e66ed705b8b3cf75998f0cb124b0a1235269d814ff5789ce6dbe1b2c216355ae7f8cfbe51c28c81d835a085483aba69f4c161e10d7c0845921f684dede244e180534308e7f925870a0f4fbd93e0e7ade8bfc58648574c24e2eb5afc58cfb29ec1ef59be953fcba6b92824e3cf80aba1d4ebb42d627accd3fdbe2947cff228bdda649517d66f8921768cff4e35a7b31f0deefd))))
(br 180
(br 96
(pk 8 20 0x13e4aca1c300a6f4fca655d291fa66997fe4cc076755b456efea583f34071d514fa9e46511624b4cf4657c0ec3c7768f4b732eb886e7d7f44d22f5bd8a57dcef62e46c9d9583b4f3af924e9fa0522886f90fc66df4ebafacd8e6bbd243f6fabeeba30f172e9ea256ea799b4cc086cd87196cafe38dd1d1cb7d3e0ac669edccbac30dfed3424bd0effc48529e75c46e49a36e6ffb9df652495bcbad26eb9a26d3c66d743a4aa59ec3c24f3f392585cc472d7f1bc4b90b395a458cde38392f2adce7ad6499489b5735482ccd3dc1)
(pk 9 29 0x66b367e92119b5d3dbed6eaa07f33255cdda45014e5917ffda4cd9fa76b2b9b7dc1d42a3361eb5d4835ff762ec6dff73a9336c29ce035f58e486593e90a57047e768d6ff9faa53bdf87ea91bafa9d0ea7d36a9e82c7ab736c961875fad33bd8e7a96af08efb6d5ce4aaa6bfaa92cc2a5f3b1e42453ed2113f6adc65d3afaa99fa7b63cf83c5356c94da108c3aa829f1b9be29f9b14a291b558af7d9faab76b0dcd4f3597df37a706277b3663bb52466c3cdf969a4be242554ff2eb24ed73077383c2cba8a4ed58ff671eaabbc35bf52ab73ed6e6e285366d0fd1f8ddf2e63a27f0e583f733367f9257f5bbec6e2776f103fda89a9622bf67d922759c6a77a58e8fb90996989f7ef692cdc90ae83c4d00defbf2423f67c1fc1731969a883f9b4ff1fb2cba769743c4868f15b9855bbd83f54d36a58ea92183a9ef36fb2213dafa527a0554c93a76d49aaa33c84e7c58e57cda9646c82aa7bc912c7e64ce89cf6c726cf83f71bf8df2df810c4a2d97ebcdaab5a7d7d71615369348d8e8d62367e8eafa9b58efb64d589526a591b714eaac3a6e648791))
(br 187
(br 103
(pk 7 30 0xf5ffc38913b9cff254c3d31bc2595858f6fb949644870f9a53adec205d69b82cc8a48c1d00c464416ecd35f248f73d19a736ebade5e4ddad7330e6d61464a5846f666d46fe4a56f515254018d4f43eafdc595aa4be0ebb329b956cdf611c22f938ad6864fa8f92a5f699642d4f733b0e8de66ccf6967563d336590f)
(br 89
(pk 8 23 0x229cc659bb5211bcc68ae1a7d84be0f195b65dfbd8d6b33219b78636b1653c95094f67158b19739488cf41e66c74a78581b526524db66f367dbdcfd30edcbf5aeaa4996484f66e1112bf642a7d5a4f724bfa77b1777e3765072aded13ec7b554f3fc1d7b8bff596e7a167fd9bfe3dd2a35f31ee11cc5accdc520e7a7fa4d66ff9a693da0e9e6deeb39673abad00fb492220ef3598f49352c97b2297c7ee181f2b1e874f9f61d249483eab089a65172c1d4c497ff03ac93e0f0fa53a12fb22bb4ed06d7a1924956114fac52b29658abc9b67b51fafb2fc8af583c952caa9279a3d373eccb878f85)
(pk 9 36 0x12d4f0469e3ac914deb35962237b0b29ecb44c20fa634ca5df93eef190b32859de6e1d1df2163bdc90cb05d9833553e4ee174eaf7a495648f8e7a62395eb3d92ecc6f2cede8a985568b3bf50c7b874cd3596f117f7286efdd73d614eff1d5a5268aba4b2e687212c7864b14a546f49b0dcdb56492c58dcf69d0183797369ff7daf9860eb34da01aaf68ca778e9e8efa2591b846dc23fd021ad2b31ee11bd964cd8539ac7bcb1860e38cd4dac2806ad490bf424ef7ac952497c6f2c9eddb3e1d4ebec975ad0c824ad585a422f64aa59642d55661e42edd4337fdcfdf9da9abee81add36a9e486b4aade9cec607fdfa7d29ef73fc074db31217ad613f1f90cb73186ad4b7ab35b9dc98f9b3417fd8ee7194daab138f7ab6f2deaae6ed3f56482c3378967e9eec776bd128976644485e89d2cff3b3b564b7d99eea423f2f0cc690b9a4bc2b4e52322c1676d9a544d25709557ced07eff83ab4cd98de9651f4852c2c3c4da4ed3bd6f78de22ad55a7ccda58385b9add213745)))
(br 201
(pk 8 30 0x8decc7be39498cb4caba21a87224190a7cad218f5ae878d7df8ba6b3df240f4851456907aea4e3e416fb0d99057c7635d1a789c7e9eb0f215d2355694155a429f4997c3523c7324bbff34cc3660f3da7d2113a89069e2e90f28f69f07aaa9eb33f4a6512eacc6a4283cf67b8b3d6510fc407767bed0d682ed632aecf0c90924192ed111f4908f2c10ef2e197d26f7175455a325fd30d423cac313a4cbed3094a7d19f2548f8d49b69a897ce6431907618b0473fd8616f62982b609ec65efce895094b0a6b3f59b13af7ff8c2c31ac16155a21aa80c54c8a741089dce21ab6ac16a232c20e524af130fb41e3a51338d4ff4da4d57b8a7c3aab0797dff37)
(br 81
(pk 4 7 0x2dd5e492c87baff155a7d21)
(br 194
(pk 8 26 0x3d53c9d5eca56bdd7f07731ea9824fffd6f2de9591882c7eb09c3c23c4e326320948507731a8f643dab701dcc955bd36e3a63b4be32ca0f529369853da019efff761108b4d6f57843ed007c4cdbfe891fa6bca53f98703b1adc49d695bbde3950b9ad35bde6dee7786114110ced5a40324a4dff11b5bbd22926f773948c83e58cb4f11f49a69320913bc2092edd235194a77330f579ea4da76f866dee96018a6c90cdbdc7edf61a121d7f03d7edaac4d61284798fd61b72681e599b4227bc15d)
(pk 9 31 0x15a22e6b2c1736f877c135498cb4d2c749f0b191198d2d26d326df2f4d0d560183c35059cf1fe2fb31f68277bd981e56c11abb5d87bf3556b350b2481c9bfee66df411ea422cdebdf2b98f7271bf5b8efae0bd307574c786399108f689d7f0784a2329590463ad3619da0bd82145e196526959482cc88c4e3d12b24950794c19e21d248e4edcd0482ce214a671b30777d852caf9c5f6b7414b111cb9b4c1e41a7b7cd0d5601965863dcba8367eb18cf59ed4a5dae39c9080c5ad731aac953d890bd2ebd6493dbfeab5bbeddfa9a275c7b618071f02b24bf2dd74c6b3e90baf41e68601aad66aadf2de096585242d312be2af217dee6add044e634997dbf8ffc28e32f982e7cba1ebdc7bcb42e2769b7cb23931b9a0184fceb465e3ff32f6aaf0c976ba88ba7a64a2825d0be90e6b))))))))
(br 143
(br 156
(br 145
(br 112
(pk 4 11 0x1beff93536bfa26e494a74d633d88cf3f19)
(br 106
(pk 7 19 0x12c6576b2b74b74a5341e455d8cb3bd734348eebb753f6483132afeb0a77ab66d703d525915a665514d791854cde8a323c5bd4ef655052d9caf03c0c0a9f87e670633693a236e7295083d6fa7aa8c548e999792766d137fb98b851ee4b9b51fd729e3f11f8f23c59ea0a5b391e6f37e2fc4ad52a84206d1999931547abcca533b2df8fc37e52cfb8a43a688a269d9152aaa6f6b)
(pk 9 26 0x2753472df2ff9f14dcf5cb291375e3d6bf61f2c7ae58a14f79bf89249b5de40be2b27d86f1f57ad78f124937a1a595aece3e7881d34778b53d3a58bd41abdd77b84a9ee9d372fd2d8c57c7a5bdeebf495e1ba175ae9b529c29a6b74f773a8cf40b1e23a713f7bad7aa293de081c2cf4d6051cfc595ba4b77b0b1f0c90af5d1b4efb0dd244d8a86e95d338a5bb1e81c2e5a7e0baa931bc954da29955ac7abc88ba775d5fea268238bf9608e236276e9e21bbdc85dfdbf70280aaf6fd53d687c1a11d6f056d64d9be77eb2ae9df6258cb2fdf36bd6a3672591fe30614d2cce338d4a81d2d6bba5420714cdecc474cb2c8d2d73925bb1b8364cf985df71f7f20da6c2be445eb20cf796fb2f19c9b5de15377cffaec6c9fafdff1cf36c945bddcac9b5ce91caf03bb4ccff83e33a6aa9c5ee19c7f4f03910f)))
(br 117
(pk 7 26 0x15ea79de2f97c46f69cc6268962f89b9ee4b454f64d339243c9b421276123bf081e16d3814310935ed60dcbcf67652b2328b7a61579efc9c4ecf7cb0d818fda08ed2a089859eff560361eca92cf5258d3daf69ab667c7be5b292a931c8dcf70627b06cca9f6f4d385c346f8f)
(pk 9 27 0x7ab89ea7429d38faa80fe242821964b39edffce7a6b5d4f29095948b1f1931afddff56cf39eb3ee77de7138f5cce7ab1b9cf68205df1d8217db9a6ce6b17c87eff9ef971e75d64e2b5fb9ed8549259c7d4f7d26b1859f8af1361e7feb55873f24d339c77c128b650a7d61b19883fd6c67a93ff590c5af3f7b8d34ab59eccc4ffbb8214ea8ed24677fe3cdfe9378c63b1dcb55aa9156bf564955b64eba7d1da55f50f710e03ddf6f1467ab6ccb26c0a6b39bb77c057b9ccd91bf28ca474e62ee69f1bcd3872152704056ec97f785259ad57a64b3225e5079ee45628c8b01feb7b2f25b4d5e4aa1771228c83a3cf5f66e3b6a8a534fb96d312eae2e7baac6ee2f783f098412935621fbd71e62f5e31bd4b22c9f85e991e239c4954504aec1b9907978c7041c77eec1e07c2c6e4ab2a3cf5ad74db62116bd343973935ba76c2e950b28bcf78823ff4db2fcc80876adf71079eeff87eb15ae9253d9e583f18bf3a3d85d22f9f7138cfcabda22bdbc28d)))
(br 155
(br 111
(pk 9 31 0x44cec7e67a732d3cef50fa7791495615bc256fb314d85a50a00c8516973af09c6994de13adecc5922192aefd8e6fc033117115e6af29a24f567845d3a21b7c3a7bba45a37936cc4d3e593066943524502b7c44ef49b31214bd0617b14a42b08ade054494b7c27c509415bde3784e3a7784709c680ccca1cd0c6fd074f18ca41dca295f4bd851eb145e5a8324ccdbfe7fdee89116173fec1a19f9f3c6f2bd48bdcc1c7a49f5cc3ee6b10d54dcdc2867f3b3abde6d8a379698539c748564a0efdc429e9118dcfd23d16a6c3df3f0d1309ee13bed9c342737944ccc9b0750a833d7b0cf0eb9a87f29355598978399d5e1a4aa0cf6591211634998ece11d7dcfba78ce6f01f7b0769c342647de8b48c730fd264eb102bfe456f9bf8e714e963dc0f84700d43e5fce92c5ab162fd8b485a850b5574e62a4cbc34feb94392ce7cf19e9e34133ff9e9331c4852e7cf7d90adf3ddcd30a5ef609d49ef08262f1de85230f769f29109bce36bcead2f73d9ebbeff846a584e71af68ce694e4d8b)
(pk 8 28 0xdf27e1d0ff3cf6e69332c8b4f7e60e0ac043ccc661489eea19a1aa62dfb3ecd6bf0f7cace138539f7629c666450705ef6461a12af6158ef29d52abecd74f157cc045831e57b9d88b31518bdf72c73e79ec2cf7931a70baa7b7a2fd0a02c743f25435ef5e4b0d9b41f89cf500a92492aff84f294f379ebd2010740347c72a2a41d4f31fa40e9b114a4de8928b9ff0da57cf98876e74adcd4b4a83a8a1435fa8390b260058f29d8b25925e83f2682ddaa9e83b9d7994e716f51a3d7abd9ba76b356f44888388f095453cc1c8532e9c6f08decbf6c7b83))
(br 163
(br 141
(pk 8 21 0xdd57a6949b8879e4574b7cf70b086526f3169e3d7f53676cace0e91555d2a7a6d26d95cc07cde19e6dcf36466df71e3aea6d727cbcca94fc4378f747cf5cfcc64427ee7987c7e9f7eb2f03ee05c42651fb9fd257a6c1f9eea792a3378a73163a1ee3ace71679ec278f621339b89b67bd645339eef4ff9fa6797b59cd956b8386c978525feb67a56373ddf778522479ff5cf9e6a74cffb33885517df26d550e7b84a0dfa5ba4d874b26d9a793f53dd24dbf46b710ea3d1b3ec3a497bc8adf3bde9884f62d84883a628fdca0fa2dd2c2e6a566294e788633b7c2b0697ec96f9de12bde1d7c85bdaa0d4abfe22a7c66f3d030e92ac97fcf7ec2f2aa4a74cfaf17efd4ac1b257adcc8affcfc7ac31f85)
(br 165
(pk 7 23 0x5a6ad41762aaf905b6f109573da63bc9b37195fe8ef3df7c7b88c786a0c92c26db3dce8abe557289a5aab1ee26a3ce7276fa74caf722abd5609f3ca5decee24eaac3fc501fb139c2c5a5d0c5a51245291a33abdbee24dd52ac89576e7c0b788b11559b784cb9d120e12868caa692a85dfb17da9252d26cbf69ac42c8335271e69fa3f48a7f85)
(pk 9 25 0x5e66c47ad58d3e1f4238f7378924fba623cfb07dee6869176718bc5b646878b85e07f2847fdcfc18a111db41b1554ed6b81143b634118fbdb2aa80c79cd8c1c271301f1a3de0c7ec998ba2708f677b2b9d49540f9bf1ed0a08d50fdfd4daab498dcbc2149f89cebc378ef672fa7b557f57eedf1ef85ff19ebd57f655453f463139fa44cafbd398a52aa225f3e615549a75ce2f0709abca5c4c8ef03a43094537add237672d1ee493d9cf14a45e9b47bcfd5623a61388fb83ffb6501673ddcc1b34353cfd44bb295a7e336be79cd0531d4ebfe4d7367c0592227ee140177a7e9b5567e914952a9ce6798b3a61674d6b84dfd62103e493def8f71a739d16477f3f111ef783018bdcbce67e910bc1147d8bdd0a39b36e21d1bbe5be2af4d3445be8f72159cab4f10aaa1b7f7f4e646bcaa8fc284d4cc4de53a79a1307e7b8fbfa01686738d23dc43b6b8e60fb4d1f4f0c97888fdc2ed8cf632a8d19dfa2f0bc88369e3bf4c2f3f72953c2cf8b)))
(br 160
(pk 9 25 0xbc479ec8cc637099ff1488b8b9c74bc9c1ddf14a28230f023df331576c46ffb9aac3a0c233d85e4affdce8371763b1289d69aacf71f1a6553cb46d7283dccc1b698c6d38de4ccce0bc37a7cd6203c0c791f561791fa73e578ce1f06003ca8fbfaab2f007dbe494fb2ad74d483a3c854180f123e1faadccc6e670079468e6cda0ebface32aa7ea7e55da9cf99867b2c2866f4dd90700dce8a84a455521405de659d2d23ef673554e6cb336450ded67e9ffb153dc499bb164492b59ac8efea45ca1a0cdbab7edaacd0dfdc0375d8bb2a7eb10ca9ea6d70efaf36cbc3a17fcb29fa1dcaedceff9fa052f1bcef0f39cf82fca23319685fa63b1129e20e8d19cec4a3feecc3ed306205710d4a864efb5c77ea465a6b5c0311834745beb329483c0a4a84a6e2fbff1de5a0dc7829e69971d6f0b48d3ab5cce4abfe2179c349ce24453a6f584b1f01f2292bbe0e83adfaa7eb108fe97898922503cfd5a9bfa703fd6428dcffa551e1af655110fc8501f1147f89cc3c95479cec6d33898dde7b14bb0d338bed)
(br 161
(pk 9 24 0x36dce1d1d864851623e464e0be939b46391dfabdce76b1d89c06df08e98dd86fadf06ccda7eb7f3337ec854dadb0ff149fa37acca2c7307c4e4dd39f7629da6370742322c97ca8c2da71def74da1e6298a1fff39a29c62925df2a6efaab14e9b45319a1f810b5b0bd6377fda66c955cc9b853ecc9785bdee4e76b98ddcd09e7cd7848f9efce35a7c88950ed4ce9df2a76b823fa8117baad3f029344f547b8ea19b4e5e0e9a76b1b9539f55ad74798de123dcc953dc2ff56113e2ee6a927c24fdc78bcfdd3047aee6b4d2b00d851e3bc5ef70f03d553f9b432735ee2f24a74c566d853434dbffcf11e51f3b7c1e2349b093bccc2f3c9b04bcd39bb647e211de92397a08d1f4aba59e2174a87f1e9f27eb5e8c67f512bbe290f1d31e2ca3d330a5e34c5dd73e4fd7af50b30bb4da0f83)
(br 175
(pk 0 0 0x0)
(br 165
(br 141
(pk 7 23 0x628896a230679c9d9e55589549c3b7617079de4c3ee2b1b936df6210951e3640af7a3eef03e983f74dde2c47abea9358ec669fac63d54904a277adcd2485b7c0a57a6b384912b4c46934553a67c24f8d)
(br 111
(pk 8 25 0x66d146eca678b7e55e2349872ef33afdc6c9be2deb4b0e22d0a77914ca4f5cb49b9a364d3fc885128ef85e3c3658a679691ca583deaf597dabd311f2f6caf2bc899db6fd0e4e70ff4d942df9fb19eab07b1b77e1cf7296284d66c4dc5db6ecbbf69b14a71c66ec4440e85ea81ff6672d5949caf7aa749aaa94eca1a9302ebd5a594471f31b128ad3ea8f55656ffd89bd389c72f96320d2667a9c203c9acde3a2a9d07e0333f2803df0979c0f8654dc76fe9dff62ac433f3d59949bd333e59d5f769d5b2c522b1d8bc7dcd099f62523e463dce49dffb7d6a679563e5adfb83be2beaa473bdd8affb7c8530fafdc5a916394c49942500d56f7b7dc4c62c7b8dfb889a1dbef5db08e10da3)
(pk 9 26 0x26cb25d88e5f2f5a4a934fda71383ef4677969d2647c3be4a426c7c589c27f36656389f1163c5fa09a2e5b391f7eedf1f2a7bae3947d9b830cfcf5e26a282d9e3913bed1e2c45bcdf12913627544fd355507ea67e133d243bc228b67021a73e794fc72fa04357a61de9bc4677cf5c8f9380fb9f297d0b33899a622d1e114a8d2402161ae7aa7f416ef09b764c578f7c51eece22cfd4afbea2fcfd1fba7711bbd68f00d795616abcefb27e3a63e124910bf7fcf747bedccf9d85c492af074fda72c3c4526aa8732ae698c461296a370069f40f94962cab5ef595ece339942c08e83aa3c427ff4d3607458df83bd6af49ce9eb3ff8e1626071374c44e22dff4dae68e46fdeb29effe381eac7c4999f9d46bf71cb28d24b0ed80f4b4d2fdea9ceef2762412fd8f79332a3de3d15287c92ce73d78e5ef75c4edd2d)))
(pk 7 19 0x1f71e557b99b0fe3d368267bcfc778e9555e7791495737e91f03ed0212866f34f1eecb8d877bb59b62e3900dce76e7f64a99e6ea89b1ebf3b4ed1d55f511e9aaa1d0f24dce7e83dd9b5cfb3f41783d566c348a70784c6f3e2aa4e7cab466b670dc4d9f731197f85))))))))
(br 139
(br 152
(pk 9 24 0x3df9d152495b3e1a6703e9297e3de4c9a04f9d3e3209a490a2c13217faf79be9feb89fd30743c3415be49a63077b4e26e32190d31b9c987b8e9189a7fbec641e675b88c4c236b274b3d5958d98d6e4a99659b563b9aa993e9a5f87e9ff39ce27ec9948c5fb3ca639e7cce5fb9915aa69b4353f31b9b252afac0fc75ae082cd3e775cd6c74b39a0c85ef195bc49230ce7bd175d0ab72425e0f76c4890f383f2769b99347ef353f07a4a236575c9ff576a5dae27c4ecf1b8ca251e021b266304f4c1e0ef6ad70ba783a8f1ee01f299e5868ec85d913a66c53358ebbf34f1e9a4967e27e1e4d5f996b40240c3c9d964a924e71d54cd66862c1d7e8e7e68f9b52e428f734fdf685cd37e8ca092a2308bb25be4cd5a9b5de0ddd01fce4fd3375ed703b951ea24a8c88cca969207d68ce4cc581efb9b5ba07a4a66dced728f5e246999e429fb7499a6d5688d962ab75d)
(br 153
(br 145
(pk 9 30 0xed1e2226c470b133b5c0e1883fe79683b64bb11ee3dc142c1f74d1efbe4b4eb4cfd62ef799b4dadf0b5f8f5dfdfe47ce73b11b3ca56b936df1a9270492ad902995db7d9fe479167209cf6b93695558a4f4231a838cba5352c9519c9b1619f58674c39d9d4afdc1c1f70b1386a4dd87e8dd3375c4c64a95b9a73face7d3b5c45ab1240fb629ab2fc14c77389bcd3b221e58b7d6bdb80e731f23ef79236ff8cec3e4edfb8ddef54d62929b69a5fcb7acf709cb5c659c29a68781eff26d4d8eb87a54176e224b824b73adc0f8f3dd7f75c0358b289c44ef41e903f7c96ca1fb177fcf73d36d35626a03c1515256aecc35739ce341c67bf8ce9b06bfc4cd5307daef58ce8a08c3dde1a83fec54c3e4a7341c231b622147a2d46f3b6cef26c792d2a02bf40ee9c540539c68ffbee54dfa8a92a3650ba8e519c46ac6706cb8321)
(br 173
(pk 7 21 0x7383afdc9307c908283d1e02bd3f47b133a6dc131b7ce4cefe0f5fbac658f71335a9b485ae986bce698d4e71084e4cdfd522909ac51407e99906a7bcf0769bd607c7b1373464e9ab16739330e624a56e2739a739cb10eddae1bf1ce11fe7ea3c955bb6cf72314b4c4e9373899edbb)
(pk 9 33 0x16b1f10dd2c5debe72295b8a1625c79353a444ee54cc47cbb318da74a89cb149611ed666ae6a7ef723cdcc77e87bfa18cf34da6d43708ad7cd26ec1deb028dcf446591f3ffcc4c76e733323c4f7f08e2123c2b19efdc65a78e11799de55b285cff69da6bf92c3811e583ad4932511fe622b3b4e2a0b73699a8ff69c8a491aa692ccf211ee9526d19deee6f496f9d3b4bded866d1e0b96133d9e8d46ec2e6bdedc7656c949cedb320e2313524db297617ea798dbe6fd14a4f1449a945622c844dd3c739cec377a1d274da0a4640a90f3336bf92415914dd4989dd84fa78eb30b5f7ffaa67b0f053ced3c75b85acd627b0e83fdd61df55ad71921ca2bdb01e3ae724abdd04f5153fd9c035b92444b5f7da7e71ee0a22ad73703d06425afd2487089c75f6c8da6078ceffedb4ec71fb81f85119b641da60992a0eb74bad2fbbf4938226c8e53286a4cd492f4d2136c8845dd226c8c23491ac5b093b6b8456be9c524cdcec90b9b44fcc4d86ae937eb5da67ac2b77b19c7bb6e581e0a0e47d14e81e4abae01becd68f65414b07bf93b6e07b1803d3139ce6ddae7b89f72769b2a4994dd7b1efd67e83b1d04959082c8d6a4fc0f7eb9a0a6dabcf)))
(br 155
(br 156
(pk 7 22 0x1357f22b6f2f13a3e7b6d57f9092c7e4bff89ab52aef97f9b4976ec23ee5cf89adf6d85f62f93bf62f548a22f423561127e5914ed3ab652a1b72d544abb138155adcf53ec2ce49a7c03e429ee5ef611d5667ad73)
(br 121
(pk 8 28 0x3ae7358d4f00c230152c29653f1c44ab0e4546bcea2273d89f89bb72d8a4b22b13f55694e55a2b26e6294a8a5b67baa8d55623731d13330e3dfcfb4b9f3dfa8e7962344a9e342f003da88c7cc5e7e6da292d29cb54579caaf6ab27d0bf7c9635efa8d58a670fdbe7e92a4dafe5aa7d26ab3bce7fb08e73f344984c646a21a8731cef2712f9c69553f3588df63dfe5ff0fdbef4e7853eceba86e917a56e69a18063ddfe1a6f925e8ccdec7a7e92a9f1787e67735591cf)
(br 161
(pk 7 18 0x1def5bec2b6caa3a22ad292f0f728d014e56f3fc955fced26e63afb65102a7f9aa993f368efb71beceb76b1ee4a8fc7eb360fba73fcebb15f27bb4e7fb9bcce677a6d7fccd87ef93f4f717b9a7f8d64c735ce3b8507e7e9fe24bd7be9fbe4951ad8799ef5a099e91cf)
(pk 9 27 0x3148b9e77bfb83b9f98e49a1af291399bf5bb7cbf1780a14e0bf4e04df7a03e7a0558ab43af77a93f1ee779126d2b1ef945205ff55b3c8c52f5763fc632554f40ccf2579adc5e2712ae62f1ddb03e09bdcdf428dbcf231a9ce064cbe81ab8ae4fd50ba9ead77e89053bece6b3fb23183e732233a14ffdb7c8bc99aa9ecb0d25a9e6dfa84c6a8913b9d840f6e232d434a5577f09dea6d89595b3cc925653ac467bd1d31cefab5f75bf9cf50d3dca65c50141f33ffe07e4de71eefa25ba18d4c6517c92557dc8503e071a69f2adee2b7fd8a5e09d14ec4d4b2f0bf7c9f4c65a92dcccd9fb9e6d9ff1d2fd624da1f5f7328bede22d3c4d6fa59d8d12fd52aa40ecf510d2319b268a7fe7eb1b4ea0623648a57f84cf513b7489c8512f297b081f2267a43e0992b7a1d1ea925a9f9f9584e2bf5329573f14cf6d6de2304663cbca2f2208efb086f43a1085ee75bd8be49ea2f715ac41cc6c909b4e4ccad5a88eb4994492f19a429d915d2c2c91a03e5679ea9a63bb748d5845eb19319d2af79f))))
(br 156
(br 113
(pk 7 22 0xb18ffd836beeaa6332cb7125fa8c6ecab8416648a31d3cbc3dbde3c66636defccaa35bb4fbd41b5fd1ee6d371ed27c2c3829d5589db1b73716127162ecfb7b5bb7d7f2c63dcdc52f1085f565567)
(br 91
(pk 4 12 0xe0188925be2c4e0f5ae299ecd6663eb)
(br 145
(pk 9 31 0x12dcef59ef2e7d1665f56eb954ad6ee73dc14e7fbd611c0fcb079c8dccaafe49028e753c58894b1b6e936f95592f2c992d26494251f5a98b8fa0b2f12c23ed9356233ce915fb178631acb4906bb60f7d934d6159cfeb39f415092d77faac951155764dadb4eaac9a1f9eeb13bc8066b662da92af564add1549b28ddc5f2ef0c9de31c9ef93692c3dc42ccb655b2655bec51130fb6c5e4b37d303c0faa676f8885b2bd0dc0f324e1162b6c0331acd236f12926671453ade62cac22b5136fe1b935de5fefa71ca659337cd93e6171217fb4d156e869b4dbbf847589ebc42fb78596f24c5c79eb6e3d7789a6f2cb7a59de1e65479ac3f00cff7ad6f53c449b29197636e75628f1db581f163ce764d8edde9a58dbc7c0f3bcc5b12aa061601cb4780f8fdce4db5c47c643cd68f4eac53f73b4e90d587)
(pk 9 33 0x3d9f26fc32a26862ab47de8ef7334ac1ec531ba56badea79903dee7f86563da1f401836aa4d6f942e74da01bd1df84df084dbb87c37ecb64c264ff7b112f02c7b9f0bc3dbe6555618ffc323b4c9788996cafeab5ae0fe22903de88fff3bc253ddd71b2457ac6e4d8ef32c242ade0b8f9488a9e4b0bf8ad4ceed266630fbef0c9c45e982d8bbae5295936b5cce1f5beab768054cd8ba3ef7993598cf7854963962a7c47d4e22f9303dc6b647fd3499b1b4556edb4fb4e4526c2f22d516af7110b1ee1e2c5de7fb1b6d83deb3582ea9334aca1adea7ef93fed55ad75fc389f85ea43cce8f070394b0a177aa29ad7f76065de3947d153b2292a933fcc6ed712f5c3e65b2d37a98a8a9de849fe6369a4deae20f86fef0b0bc8b0a8475fcce8f0165e95a3c1ed3339dba59423ad7323596ad9c420706e1d5690b29fe5e557b62116aaa3b9f878f714c4735afe6727))))
(br 161
(br 173
(pk 6 17 0x214a5241b079fa24dae8f7a89294e17a9930e4dc1ced9fe2649e11faf4778bc2503e135174b0ad776829eaef6f8caa56dc4ab6cdc6713317523de7423b0ac21d769dafd56a8cf96bbb)
(pk 9 32 0x3ae26f9a6f2662a56f62e737bf23f2b39bd27624ab4c52dc5cf814f931744829133e0293fbfce6f83f0a739eecd9ff59add44c7ce77352477b6c06f4fb5bbe44c44e6a270837e279f248149b5dea4ff14c982616ec0561e07e2a7e37ddf5477fc80a646d93bd2a5501f9f25596c9fe224fc2c9275d48deb7b4bc1613291adfc671ce64055267148fbbe3bd2b9f2567ee1254a3da6e973d69cae51ae3e54c9c2f739e84c055219d3610fae913e9c44f73267dde0daad3f3f4954851e7f83c6fbb485286ef3435b9fe4a83eaa539b522e60de7cf747d693f1514e9c649d454d6c24fd13f4dab7cfdaa0f0509deac29094b4f7f0855ab0c9852d623f2b5c8f89b6289f6a22a1655afd923e6db7e4c0ac3bbd71dead4fcbe8fcad297e9b6648f293af44267ac2f715b3e2cf90bd6ba73985ffd30b38d45300d1e7784dbb27cd03d558a23fed3b3e69c36b737526db1bcfe6d18a66c75923332f29d62e8f733fcfd0798a9f9fbcdc28e6bdd1f0272629a753f3ec066b50fa173bc331fdb3d095db493366f82b0bffcf))
(br 198
(pk 0 0 0x0)
(br 165
(br 137
(pk 8 26 0xc78fd540c8a27e1e0aff87e9b43aab268df89d88463a497956cf16519d19e1ecc6581ecf3745424879a72d8a9d39b1b49ff381ec8ebf45556eb88f12adb99886fe2a47c8d4497c423517da59eec42e723b62969d883a1aed8d0685172f172c0a611165bdc611a0dadf1cf2f3c73a6ff497a60f23e9253d9e9dc514b9f880fbf4e7c72c47eb3b7edcca443719d9bab33c237bb88b5b126a5d59f)
(br 173
(pk 7 19 0x103054fbbc9f8709471edc91193e4db2d12e2f788dccc72a78362ce2b1ceba1cb4a70586f282db78a29f979a02b1858f706d3f437db2d65a7e9b417c56e1b8789fb7d36f0f93f714fc2e2683f244ef389b854adcd629cf4f7bca4960f9de31e3e5328580716acbc9f9cf9e97ea76adcab90e1)
(br 179
(pk 8 25 0x90828158a7e9a420ead43516f54d960291b240629bf29b447e42171e0bb702d3417cb5b80e7c4d5f592f90b76c559e1180c4e2aa60ae585a6c4cf239089ccf52b725a2909d308dde5924bdf258b454b1e2d398a7ac359d973e73a89de6553e4d64b89176ea8e39e373f53f33c885a3eac3dd565b6d3e8a9f3ff69c8fe9a8b888c2f29a72acef6523066eac2126b6cbf7fcf70509c4d9fdd0c9f2ae7b7430b4fd14f5cb05eabf94fb316989efdc17cfd2f88461af1a1f0f)
(br 185
(pk 8 24 0xad26ccfd8bc4fb12a2a636780b21016acc75217e99be444d8b05f21510951f7d87e9b5625fc2e27e5f8422247ced2fe217e489a6e69c59d719a1f8dd03199bfea1f582dce8d8789aaad34853a0287bdcdf3b445874e46118dfb8ad7eed331e3e129146a90a2a4e22a7e168187e377fce255054846fbfb63dc46f5a75150b13bb59cab23e4d0f8f36c2edd54588bec3f3f51e9b4a5ba47cce1e217677aed8a6c490ef81f7fdc490e39632b03db7a6b731cdc4fdc4bdb69b2c39d4e7815ad4ceb711b889b1622f7e5)
(pk 8 27 0x38ac24baf54c5efdd626305ecfe2bcc47b831c50fd4321094397ef24d73ea3e2c22f1585b3d6a4849b8e2ae786d846791b90b6d49951f13317368048b15929b444fd2fd8e9fd511bdf017fc6669280ace559655db324df3dc042133bfe52924fd56dfa1f27e1d4d004b492cbcdcaa6294e786fc3af7ca67b1f0b36c902bdd1b4da07dff6f936a2afb88de624fdbf250199bf56649579e2216158f7f93ee7c46d578f0f9c563f6ac3c3e19e6d8192cab3ee6ce71f8231fb6c46d25347794b9c9cd43c4b73462e2d3f9ebeef788892041b35127b5a6f59d7c23e84fc4ec5d4f1a93f2f0b22a690bb4e45fb628d94b0f0d5ce22039453d3f69c2d352d9b0238799bdf46d0ea2a9d555887de231b3c9fc711f5)))))
(pk 8 22 0xaa26675fd8bbbf326d71934c5885f903b5abf95bf3da714aa42098cfb662aaa7cfbe670fb28367ea7e93d327e8a8fad7c93f0706cad7ebec0a8fed3e6423ec6e0e9fbd61347d683bf2497b845214fd584d6ba424535eda7cef29ef70fc0a0e7dc549555dff3c32679f665851303e77a427ce54fbb6fdc6d9b6e6d32369d24d683e7be4db24f6a422d45ffc26f88ad4d8dc01b3e781f136c62931b0f8b531ab7a40748ccface20a15a85cf0e5513df0b54a83a7276aff211364cecf37c47ebdc7eb3613414361bcf96b89a3c685aebf72d64235f229df149197ee2df64923c0bc4db3383a6ce28f220705396a493b7d93616ede2b38ac318d3b6726d2a02d547c08349333d946f693ec6131924c9d2519d7e449188e1))))))))
(br 155
(br 111
(br 137
(pk 9 25 0x92f5095f3b3145527946a526793422fd4b8334ec76332447e617bd86a6fcc2a6b363dc75b67abf556c5399fa4473f3efce6f641c99cd14c2d3a499888e419a9ce3f60f1c9c4919fd52dbec6c5e37a1431e577ebfb7cc2f3a58de7667214df37e235e338ce93af230c7946a0ac9207c23a5b4edf3fb9e37e2c73e146d9c7124888b5a22c188c279302b7dba96179bf55449ec2de8ad4b63f3968dfdb33a6d08e19f6e0662d8aa9bff262cb37d9b1685afd1fa84c189706ec13911bf2153afe8474ac2c61229b2dfcebea593abc92dd99b109e626e5abd54921f8df98c8507c7348bdbdedc931383b955bc2533cb4aa9becf160bffa53ab64f4cb2b3bf5bc231f55c733cc68ab9f5cccbf5fb9646ab7ba54f1ea158425dd05395455b1b2e7ad44d37e49934bc7ba8445cd6293615cd657b0595f94b41bc5bbc3)
(br 102
(br 96
(pk 9 25 0xbfc48652f849132cac46118c4cbea187f9bdf98ade5ff0e7a52c26369d2133a8abc66e78c5e6bd4ceafb17bd6f0a7bb61ce93b554433754b4822fa732adf635a449ea48455a56f5894f959392cbc3f9449293792719a06d09f14c5833e7d33c9244f3521f5bd066feffd04e2f48490cb517e762848e9b65164909dedcfa53c89cdc27ee14d3c76fe8b29e4ef508e0b4fffd84707214342eb52ca7e1a884f21daabc938b9e6c37f8a56e5138475792533046a7948936f3dbd46719a22c2f507cf19c8619fd54f272b4cace4d21443043fb57319c674973619b5b7ac4466c810a660d7fc735259d6267a9256cd9335bc224743e568b32ac5ce58736ae793309f2ade65166d7d54f29ecdb9e283e2860846716b7ac4f467b1ac4387e422f513b25868bd0aad265fb6129f6fa1f1254f259796f521c3f213b09c85ad22148c428b029cde739373c0a71a4e8423376aef)
(pk 9 24 0x3298623df1d98a3dc7de8de11e53155ba726daa66d669dafbb3173269fb95497d1ee51bd85353288fd8a49715337ff329edd212b0c6f1147d3e852fefa99b7fd43ec6d136f0a7156f49d3c77ef5f6d38d44347c0fb0a23ce5e117f4ef1a9dafa07d4f3f453551636e752d368cbb649ffaa64990ca27b3ffcc0a538a4b0e01714dd52e6fb4ace6c43aa24b9aa9deaf5fc4e0b4ce91276593b0915f8b15213217d88610895cebfe52229a34efb2182166cc2995116d886442e6ade1fbfe650e01f39b6fd37cef4844e84abdccce21b9ca5f64427e99b32a4d37ea6ffd5e79bec54b4a95451b1cadb4eb9c55e708477a422c73d8a1424842a29a67b285bd8cd938dddbc314bb19c77843564b19f4ec35526a124c58424bde2aaced03219a74a8d2177399b62843aa73afa654fd3990c212adf76e935ff2d))
(br 95
(pk 9 24 0x53c94e9a2199cf761f363bec4341ca49b4d0ea9b6f40d34374a9e593d5bdde2d41bde429345b9c2f20c4dc393071348906a5f67da0ec4c362a85ef11297dbd24cb4e64d58965ef166e8d0bc1f9efe6f9d6f5a4a78a7d42dd89b1281b1e4277b9c90910dfa950f9eaf375efb254b1b73ed07ccc6b79368df83aa8b134342d867fdcf741ff39cd88b15573c42a0dd834350d3daf3360e932148c1f934b4066f9b6452c6e710ae99587babc2b2c4ef155ae633d8d2b29eb2e7fb11979ea94e7a3332fb6e0ad5e2367ba4e74db8ae0c839331c5e11cf3b62ea7e185e9598c69ce41bec99add854441dfbc8d4cec349fadbc230d3b735534da0e637aa122c7b96e501418a2a014e1d84ec681ded7bcdaa8ccdf6ad3fedac248fade8abee426286842715be5bfef3ffcc0e8faa85bdee64cc8a17d3dee5511c11c2d9ce6a7abc998ccdd708e1ab783b3)
(br 176
(pk 6 21 0x9363aa9ecb2895170b734b55bc256798ca2fce3d0ee904a4a75a90be7b0a4533e0c5a55aa29b26d2f2de6f293b)
(br 165
(pk 9 28 0x1a4d134d3d8c9b257d42e4dd1734b544869157eef516b0c9b670b2c4f79091f26d98a49bb64ace5b2b147c2d93544d3df086cabc4e5785b3a539065797d99278e0bddea2a47dbf5275a26ed936b6f094c4d3bc93cab3dd134a2516719d247ba29c7bdbab6569176d8d4a79caa0b4d295989bcefe956b435034dadb0cf94a4ab860c5ea2f6159bdc61bdc3f5ba426c89bff1377445c7baddecb154d4f24be4345e5f514e1ad7b249affd583f03ff95886ca0ebc1fe389a45ff97e57d56d95ff6162d54cf653c288949bdd212aa9087151ee81bae0193342ec5ec536bfedd1483fdb336736085675e3dded578a516daccbf619459d5a0adf39c0183f1bf52db07e43c2907260fcb4fd125ce52f724f0c49feaadbe319568390925f66732e1e39852c6422c63d531f2db98530a36cc297b9bf56db0fc1a2d6629fee29850fa677b1f66fd527d2f2d4fd638b4aa0a6741b0eb42b)
(pk 7 23 0xcd955eec940cbf1edfa29ab1eeec95d99b67ed689b3699f85379cf2fd2519c9b4ef93896eb1730fbf214f64846bb27a99d8aa46719c69ed2a2d17f063367ea75ff26c5a5963bde429de52883b29db1ca48c4a948a5573d1259b92ecb2b199f4f16234f9c524ab49533b9bed0766533deab16e7))))))
(br 91
(br 117
(pk 8 34 0x1ef0b7545cc3ec5d62a1255ef4ac99b9aa784aab7ad9688c5d39275e2997afe57bb619568d82f52239086c9fa4ce74b16188c9b1cb312e91b3b136432cb33aef639651bcbac302a5a76b42f4b5992dd8b46ac32ae42b275c5e1176a79344cc2134b7b8c2965d81f30fb0da71c8fd13161dd68fdd2b53dcd0fcf726b1c6a2213e70fd73a424cd84cdbe49a11ad26724e53b58d6f6131ff6b57b1cef1aa9e7e9edd9ee4e4b6f90309a59d815fa4fefec52c444b28669d64a06c74daaf4b1fbe4c766cff739eeb3b7)
(br 152
(pk 6 22 0x47ab8601a4ce6e56e935df921e769c7ba5b17ed85494bf18d873f19d2a0e8d94b26bf4e7b730eb58e6198e6d175fe05)
(br 156
(pk 6 22 0x3fc0b4f7f97edd68e5215baac6baf5fdf27dd526817e56b57886ef2a9a915df187efd6c6d8536e59ff11cf7)
(br 180
(pk 9 27 0x1fa9f935921d61488a6a845eb53eb4cde9c0ea7729368747e0daad9235b36af893294caa0925e23d3ba4726307caab3378a0eaa95e66f14fd6f8e70c1170752ace27eaba7648312e836298cf5666c9a65628ea6d2ae190cfb34e93c311c3267e44fd29336c21d7f8c5aa6a4fd54fd2544ad59ff212b422fd2687e9b46a8a0d63a45f6c2ab4fd5bb9ccd8364d4db2c4b53ff39d6e2cc513fdd35877ec08be2a5445ce61c925548745e652963f357f6149fcda9d0fc1bd384492addf375140e392488c4e21afe9b52b654fdfe0fcce0512bf67eb7cffb734e17c9b153faf1feb711ce54736bd8cd4051ff0561dd06c84cbc31859d2d5a58511249fa1f8869a32a908bf6c635778fb529b4432594c1b02b0a6553ae72ff93540db24a21dd3aaa6d03a198746b4ff5bb9c26f6255097acef06229b148a0d8d52e9e4b3d8f7cd249dee717b63fe33593b6a22719e4211c33fc0c6bd29d7f0292a4edb92c46b4f5ab5ec53c2176c838cd22bfe4d2e8724dc71976d5e0a7b25cfd7f7a8993a2725d3d3339a4916f7)
(pk 9 33 0x498469ec9266131ee6b0e723958c8a391149c1376268ab3dd963e4fa052d4ec8b7c25636ec8e40fbbf44e1e3846f60e84c589f93f7b9db0d853ded85874d4af2555a3dcc9ad4e88d3f2eed9eccdb0aff115552c950ec8427fb64a934934514d69ea266df39b6f736f0cdb3b237ac27abc70e97e7b0bffb14fd42e0ec2cc54f7a9ff4d6487e4db9c2d8508ead26dbfed89ca2f6aa22b72ddea2731fd9ff62c8464939a8d649110b450c6525dc422353c1c3aca0ea6d98bd6517b117636fd42cf5df484f6b731e187b617fe0a2eb2844fd55a783fb163b25eb08b6c3f3390d849a9f87757d0caaf64a85d4fd8e18c84165be5ad7b9bc61c9844bf56e2965544fc8ad506c9a77eb2c22c67ad0f9eec5c765fa9f6f1179c90c493e9ea6f1374e499c814927aa54379852c891985ec17f29c8a2a1169f155e299242637b9c1d0506cef292c46af2491521128f5db0940a9094f7b935853d88dfe26df54b4849562e12b2ffc1ad8a5f91734ecef4ba7994f755fdb9d85fdd8b98d6f22bbf00dff32bfedf4b1fe46c5c23a1f24eac4abdfd41ff2623f5614cda5cfc7d91bd8ff90a929e93352f)))))
(br 115
(pk 9 26 0x11f20f0b7c1c1795435ea0d863798a26c2f602a78b57e59a7eff1dd7b1c3bc46a99ba7d3ddecac5d3a958477c99943f627fa48275e110ac232655c71eca702b050f60b5a4ac26eccf4988c7b77847b3b1f81cdfaabfd98a51f617da55ee2c6759ec74ad7f015a55da9edd33a2ae7162f7ad54c5a6b57cb15e7fa06dfb30fd8e6b9b47bbd65999be67b3ab42c6a11c4d03e712bb331a55c5145c1be77a7af08cf2c1fcda31f7d0b86b59666047a5682b7c056b4da8183f49254651b2c92e38f791c05aa04d2e3ece4e9bf54ce9f9965a864b73aa810e867ac1f899bece6552099198b7f32871bf94451b19e2a3387e044ebdcff075fc9567dc8d90d660b65962cdeeee9e3dcfb4da3f3f423a06aa53dfe053592a05a4ef85f253eefe62becff029db4e81acd9c05611ed56f8d1fedf02012772ab4765f2c0df36b3a5649343498ccd252e9de38561be267ace2f6183b08ce6fa37541ac2557b5a53ddd1db)
(br 99
(pk 9 27 0x3dbdea8f75a81bfe9333c5b0af90fcfb9656b18aff5dfcff650bdac7b4d196a87233bb6149a0fb8d64e9634853fc77061fa4ecc569fa3da95f87e5302f7ad5499ff661c3a292a9cef51189d49bf38a70427f88b28291b55ea0206f28cacf25072ad692e77349b7aa9ece4e333379cf262f1eb35b3a2aaafb650c7f55988cdead96553ca6614d808bdd8381ccec21bd8f7df6c2b321594a60e1a46d2553c29bfd7f02b7c9222510d9ee1ef85ff61725340e5507d7f9624d8a42acec2b7cfd0df2b738bc7449075d233e126c479e057a9d9cd7b87359cde853fc5e75d3467df0d37eb65ec7629ca6866317b61383d581bc88d9319fe29c5070d2e86ca6d58365034fd7f229c358bbe3a3f47e0fcfd7ce1422c289bbfb66dbb208b8d0319283a2cb20ea6cb1f7838ccdf27ea0e582906343e9fcb07dda71b202379ec4e224bc2a2af9ab21)
(br 112
(pk 1 0 0x61)
(br 95
(br 113
(pk 3 3 0x36cec59b6b393)
(br 117
(pk 4 9 0x2d5e4d195fb7d2360b7ac36feec965f2e7)
(br 100
(pk 5 14 0x3b016072934ece389a1612b18bcb3f616af3bc18b1c6fc23b0c1f058ddb485622d)
(br 106
(pk 8 21 0x18a0e5fc3566ec3fd34ef2dd3bc05aa02b3834ff76070c472d94ac9b3fc46e903ecc4ef6593248124cbc7f9ec841493a47155e04c5908932b1eaaa360b1f8064c62d50d8ce8500f38dabd4c605ee7aa4c2d4f7649846425e3a1640f8298ece816f8cccbf24cbd6690b152526b1fec8f91fe77aba585cd215eb318bc06b5d501674fd8bea5d086a47f9b210c8d6d20e013dd36423fdbe884e7178d64c4d4d81b2106f38b2424d7a14c5967fb149ea5d932cc68bc2dd9bf2fa638e489d829c2c9085a4c098eb20b656318e4512630b77863937a499784fea8107c9f8dc3)
(pk 8 28 0x31562552abfe29e8542e9a0ac6a7f8130f3c0234a566f727eb2c7089789bf64febc161a275ee043e6d5e8919b524effd3f5fc8929a69647bd8835d2e6c58bdd368a963862a60586447a3d632f053084f77f87bbbd627fa7ef590c6b178d38acb5eb2966c029d7b912525336ab2063533cdd78cde2acc33b431998cea1a497d451357e62bd49d1622e96eacca6c458e19862c476f23e07ddeb0cce455988bbf02bb12fd6fcc473a773c04a48ab32fd62ff005fe2221acd8aaf3d7c97f1507b8d5999d9e2395ade2252160b4ee298b5e6d70cfea89216ce8bc036f8ba0422e0a72c62ab78059ce7ec85ab3f7210e49b368f701e6d248e41d215ee0ec9b0c0b1d9e3dcbf28a149b9d9429c9b7d5d7214b2ffb1b7654f27dcbf318bc3a236385bb)))))
(pk 7 24 0x2885f5586ad196a8d4f67a5d319be46c740c0f87ba234d3bfd2637deffe1771c5e2377b649a123a387c1d853f09bd75a56ac70c66649efbcd906ec1d7fb4e4d249faf71bfb661f08d3d368758a59739dbcd9748549dfc8330a3a040384c3654a6889fa7b8753fdb40c4ddf7ad533589b55069b4cdbe562c5af27e55db5795af73d8ab5f7f1ad7f4d2b60c7bbdb3)))))))
(br 115
(br 163
(br 161
(pk 8 22 0x1860d85e9f5aea44dbd20dc38f1fa52db0df9a358fc9f80afd13e6e3fda8fda98bcb360fd6bb08a5ae3ce926c5ec2df9b48f239e35d511e0a7342e4d7d1b5cfad0538a4e445ef26c3336f97d87306be8066d83eaa7b8146c8df90a0a71782dfdc5131ee7e8e5be835d2d70b762ead70a5af3c8f23f3fa4cfc35507d138d1484c2dee1384cbd6a419b626aa8f23ccafe9f23deeca3ded733665cf23)
(pk 9 26 0x8b750b9de3705bf4175a050580dfc1ffd9f35e3b6719e9e17e54da65168bd2a248cab4e6440abf82bdf3756ba5611e71ee95014ca6d24fe4f98ab2e795a8f1a0debacf0e068b3b35a9e8f0299ea8478826ca65df3b07231ef847161abdbe2ce794e130620547bd05948051f2624abec18837cf7e80b92ce19a11b3e29be7a3f07f1e0dd9c0dafe9360db5d2535aadfd8633f3136c355220d85cc530c357f77ece9337f9c054ff9818979eee2731f8983446ea8706ef439f99e0a453f4057b99eb519c1b45e3dcf6a95789cd2203f2b0268f6285e787ba7f9ea7999f6b805e6ba79b17ece338fd927e9ee1bf312431a79d7015ad1bad24c2d4f04f8bb38c576cc23bd63be08514d897e32bd31ec35519a9b5b6056f8d16b99fa0d6d883cac56db2a2d37e6d37207859c46179cc1f0e0ef63df2233834dd15733b11ac61703f6d83a1755713dc69fb7d01dde67c782bf99f))
(br 171
(br 137
(pk 7 16 0x5973c18fd2f3dcb11fb072d5437823f3970c2332618b57bd689f61a6f3c45629653e8f76733b3a49b835d072e95698f293ece5d618d1ee4db3e5a56b6c653a76e6dae2063f41b7c225fbf4cd9066e1786ed845579c5e5ee556193efd1ba2a769b4468f4993e3fb17b)
(pk 9 29 0x58a0c7eb51ca973acd6f850ce4063153bcdcf1071fccc8f7b81fc7df5ecb14cd1f2c5ce58f6e68f63423bd4396739b26b371ad03e9de3bd36f6f54f1cd8d80ccf72d4e4a46a1c9bc6fd5a73fa9ee509b290de037b715923dcd0df78e75a375f5f256c54469f2f0de293939a392cacd6a11d1f0df5a457167bde292f3d53d26440d08e72353d3f5b62357b3dcc38837b33ab5d936839682d3541b186e8f4b3599c93454b5b6428e203ca7a38bbe0d9e1685b1f3d47d533dec6d9edcd01a3eaa5e49b3c6aaac64b328719f1ef73e3bd66634b53cd6db554f8d1c45e81a6d6535a4c96035aaaa0c8a3799cf6ef0c1151f5de67bb9ad3b6c4cd49646f25968dd4f070d7c99d267aca4d8bdc4c85e6de1bfa748d126a831274c3db5fdd28fbfa8f0acb1f9454c3675ae32419877fbc72e9ca1f43f25c7a3e63254ca645e618bc951a4da33f2bb64ed3c8f0fc8f976b9b51ca9e4bca9fae1f266b5f9cb1717b8f5877cd5b319d48dfb12bd6bcb455b6ba552d36d2def7345a2f03e193666df283099d8c7ac81))
(br 175
(pk 8 35 0x1ee6d91ca85034da7794fd84ff57a0d26960ddb4552555b32b488bbcc1ab23506899cdadea4b2324d9ccd95a11a172eafe6d5067f9254c791ece33cda291180d3f12a0ad3f3fdac837eaa8bf291a3d4ce12b434954da6b11807b60d137b3d51f11b2838d50b98d84648a1ae684cbc2ccf70796c235099146f3de188cef2908d9e7cad30dee329b5cec235178699b33a569f7ae3846136197413ad04fd49c4b3dc0a7ee1b6c1d3ec7197399b2911f115b874f)
(pk 8 36 0x509a5808b525b7cdbbf914e5fdee32e7bd74e2d5770ccbce6f9cd75c4a406c4026f1754f7337187cd64c37c9ee4e69caaf77a3dce488f7214db58bd93176d70d168db274df2936f95f7199a4a392d411425c337611cb9c3f3ddb6d3f12c5b76b92e3c6f1b604b55ae1aba6fa5a545fd6babc952eb9d45c395aa3d8d9ecb69e2a0efc3bf8bd2637d6804349c2f1bfeb028faa16a9b65f3b303f8a99c931edf7acb523d64fd5fdb66ef346fdecf59ee22f00cc6c2c70117438684c5d0d8f9f35e6dad796073dc991233531eee6cda9e2d230882fc3ca4a88cce832c96a6f84f98de270d37decabfd1e888471bdccb24aee82693598e4b526cb283290d96b5c01b9a175fccdf38b4ef9f))))
(br 163
(br 111
(br 113
(pk 8 23 0x113f58adf1fa3f3dc7cbf50bd8b2fdbe5ff61814953dc359c0ad140e8d5902d9efd1fb4f30fefd61fb6306093ce6861f47787d7fc07623ef3f292786f4ca769dab2fb53dde1ae93ee4cde679e9a77e964ccc33f2a661fb979a49cdb84325ed8b0c386f1df4f0d760bd9ead909506fd19e6ff67de103bdf987ed88fde6a6d4add76162b7ce6f77b05b99683365e22c50bfb4eff3cfd0e0299feb64b0bbcc558bd8f40a347a5a0cdfad48b137be2fef93392714df7bbec3dc5b2b8ac4f62614a410b360b61c620280acd9680a21b6df62d0b298ed5)
(pk 9 26 0xc2eda91a4d588b4e6c74bf10c77f12c47d30a2f38828565fe3deb1859dbef70a4f74e9357f67a9ecf5ee6578a77d031bafa37c68e934ceff88633c94bf17d5fddef77366c6753c7e38bd0879ec6c5a273dca4e20faafe416aa42bbf17806ef3b42ee7d0e838d37fb49b7f45ac2be4a49091ac9be1d2c91052ef22a1726801a90c40a760b55ff44af6b3b4c89225f4bdfafb3080db1e6fd50d08b9a3e2989dc50d057da061f98566c18bfe62bffb6271d1de4da54428b19b58be534fd08c67bbfae0b07c7ce7b4c2d480f8d5f4cf958463dee3f42df3060d7fc1dfb3b55446a4fd0bed775d06b22c83f3bfecddecfb5ae036807dfd1aaf2913b6debec6f255cd9d851fa5ae6153be3a02c7867069689d629d47d86db17bd453839e9ea166d94d0c72f7b9a9b5edf57f30bf2761b66ffb2156b99b738ffa6d61db2699b41b9f3cbebdd3a760ac5e1a370b7b2c4677ac29c53afe0adcd6b9da3df28a0eb9c89bec28793))
(br 103
(br 137
(pk 7 23 0x1bb9c2ed353ceca5bfb692aa656afcfbff914b2678c8fcfd11ac47bbd2b59b0f71faffcfc053f56be79ed688d250dc477cb5cdba7e4866eb4533f1bf38469373bdf152c47e2667e88ddf689fb3d84446fda2d4de270de1c729b446ffb1467e4760d2feae14329aab)
(pk 9 25 0x3f03bdb8a2d6183ad37ba368929ac203ef5b0e3c6e4fd9e11765454454b5fb446a5850ba75f65fe29ce0e44ed0e9eb0a6aac0a7aa0761f31e91b5cf2bcd82b039e9674df64299df13f2690a8f22f59e9d612fbd55597e3dca3d4d0bc7222ab0e428f71d27ff62d78302c79908ef92117df7c5afe5fb6aa7bbc05f3799ee4d54ffe7dcdaed1e90a8f41a1722836335cfa9f8f49b2266d1f53cdfe47c8b328588c3a1fb154f909548db75368dc89d3da3dddab34030fd2632c36ba2a76abbe87ea17e6955956bb3119a4aa0d86e68f0e89fd55aee6cc5eb61a3c3a4a8714ffc8b21698dad55f846177f2746e14b5c254f41cbca7f5405494546e937fcbfbef981bb5c32e685bfe5fa567a3fdf0dc1b4d3bdb3291b5eb1bc1d7cd51ed882e3c1c16a4ad244edcdee739f9a182c66f9c0630f2dfc229f806bfad758938efae0b5961248df07716aad7127d694e95b093f93228dc377ad3fe665591cc5bbdb7b8a6c51e9df54e7377493fdd006f37945fa661e97a840fb28d32828b5553bcf54954aba76db10b2a6c1ba916a1b56d711f524284aebfac0e9787d095266f1554bb03b54f69e65cf2d7553bc24a7613d6a79859e666e3c7a667daabad))
(br 161
(pk 8 26 0x9d2787aedb268e1f54c3f7fd5635ad4d0dcd00c35a93430fb279e1ef9f7f2c85aa4fae0186c495fc0afb559b95429c01b0ae8bab5dd86f419c9cd1b8b24cf90550fa175fc72765d715b4e163dea8ce347b85a17832cab63c36bb71e596f95a5363436b3d61b17918937b92639db3b358895a5d137b667e10d20e3e7ad2612bec4e77da6dac85ecfaa7aed755a933c5cfc0d4a79f8a4bd150291f85dd71fa4676ff83246057c9246ff66fae83773d3ab4856147c4e1ac57fd7f3ef0a358a7b6b5c8d98b8bbe73cdf7d868dc666bf935f21b1d)
(pk 8 27 0x2c642ab22b0afe0da7e47c9859fa76d533fcbd6768e9eed31bb6cc53176d06148435677905e664a484888ac9d88d3cf16a9e025d0b00df23e8461c4d0530bd63788d9c053736d7e49bdcdb02bbcd382baa69d277f1fa8aaaf6ef924ec4d12584aaed8f9650b80afd14bdc496b1b9b71e4541b39577c24b39c89b29c8f9337eac053233b6dd8d0061d1fb56d39f6ce591bc3e88393ca373bd7f0714c0f0baa9cd31948dd0baae9a3dda9ff327e1ae7e83e6452e836a787e49bf5ad06e9028363330d653b19d7eaa77be58aab58bfebfad716a497f0ac0537014b10ef733cfd3b0d41bfe0d89d565dc23f529deb1d1621b8fad))))
(br 153
(pk 0 0 0x0)
(br 74
(pk 0 0 0x0)
(br 99
(pk 6 27 0x3786ac811752c90fd06f60e3d5ee3c9abfbe5becfad4957f2488c729086a3e0e4db6cedcd664d4983cce7adecc62c269ec58bcdc7bc20d89b549f2d4b)
(br 111
(br 95
(pk 9 37 0x1645a29eec2cc67dfcb4d6f2f09529df60575d66174376a79430b0e286c6f902b0b8a82c765e6ab53381c5a83bdf7c90b9953179e1794347c6fc14e7b9365a49d8303a3eeb9437a93601dd978d42d6ab2110873d0b7a99cc6cfaf1cd4f7a964380f4fd3c71cf2829d98ab4f72d13ab507c00cd5ebba77e0df8d51edb578bca07d9898c853d05a6c164414e376eb1d9e27861cd4f7b9149b46e5f8669e3a0cc32d616ea684249d0ee6df0949aaf6ea2a635abe4efc65ad38acc4c6e2b2b4443934c5dd0d7ed060b37485a65e0391cfc363aa8fa3b522c8788f4a77d85fcc853d16b5e50d530bc38ef1c54c3e789b8f95e5b86a7c9807094c6e953ecdeacfc30b651a2cc56a4def2f7659d4ca181e9e3dde94f49d784f0c5a4b3370bf7cad20e7aa7e39973c07d37cb99f3662d312599157607d64a7c182533deab30e37651a2d7339581a8307a3c5a4f9c46b5cef)
(br 171
(pk 8 26 0x1ccf6f769dff0fc7b7e8ea9e0e65e20ec9b4c67760cafdf9731692ce1b6c92ff8c37e8feb42f0d631359ed387f1e0341af78694efd5ae6e2155a7b338fd493bde883b11ef579c7b5529e53c3bdefe3f5a7732d5781d1173494bf08bb6f0cb2b5cef243ceaf1bef8fd0f2b476fd19d970cafc28c350decab61e29cd222667e96a6d2b49b4f5ae6193697abc7a34f7679cdec598f1bc968c3ca4df48f77647daf544c4d99c850beb45a4d2904e0dce0f30e3c3ea4cc2bd0d5ae77a280de2dfaa2fb3)
(pk 9 39 0x1eb023378bfd6ed73592f6a785aaaa9b31ecd4aab793357914ebb3784e326648d23d5b8e47e539b0606a922b8a4d954f63bf455b353dea7ad6e18fb12939eb6303d8eaa34e9f86222d5fa17ff445ff8b5830bc69c7d526117b2bf0a23133b4da9b57abddec3678823da8d04e9e094f6d31bc44370c7be6718a8e99444529a95a9ead09e74ca35ea9331eacb2e663478de656984535be028f7b12cfe4c5ca1ef9155e59d5d517ea7b363361133607fe56721329695469cd2b0d54d56df03e66cfdcf09afd1193c300193b36b1c287d214a1a4d8d8df86814f76f914b509c4a85c7262f8ef427d307aad4f117ac5ab798dcd1fce3f6d702fb308e0f498dee729ad7613919de2680318b9e5f816568ab7ea8884f927cb7dde0e8658ca7079936661acede4a717a061d5983d0b9be5b947a06607c78cdbe44e85c8aff87edf2911bd5ce4d3bf99ced704337bd684b5423b9d1eaf5fc3f29138deff8683ddf687)))
(br 141
(pk 7 23 0x67af7a8526cf17d685a2f37c3074f5266a0dfbbc851bc7c77a9328dccaa45a4569ac856bd65df08bb17e70b43ea9e491bfac17bd678b4851bb281f2ac7c04c8322f7a9a26c78ef698c87798f464e7ad1a1ef380879b67b83ddad7)
(pk 9 29 0xb3164c9faca4b933dc3eb7c4cd62e6d9a4d91e1eaf31705a642dfb35792dee0f1377435589b6b97430d0e36b0ac557a6c46e90e3dcbf26de6dcd07c599566d07cbdb01ecc7259c7c6681d3659ef99b079675659c7b9a6e73494e379607c057624d03e55df0faf36a14d9cf955633693837a23c935ae0d4d7f40fbde0f9662a6c5922c2d9b9b7f13594b4f5abc657f653ddea93748b556b5d1ef91d329ba1bbdd8f42d77abd6a931fab26f9bf094b14da8d88a7aad3abc23b665c28b54983e0d8d4c2e78b4381d537c9fa0dbfa07ccd8863de6c49a3a21595ee0b43f333e3e2f33caa0a72b48dcdfbde839d0b6bd42011aed9efb30854d4a706d6f1ab6c4daf931b5df0e76df2ad2c420d81b5aa0c6b945a917981b628d512b7806e6aabfab2614be5962b38f0d51ee6a78bc04ef766500c3dcdf9576c42bb69c7b8e8f73d3bbeeb519bcf16acf06d942f01ac57dda7e63bc1c1b553b5925b9c182f00f29b8a1c782f7b8ddbea9a6d214b6b4b3499ea3eac1cbbc8500d1f69c6c8beef700d29ce93706d857f4bf44244aaf951793fdb3c5399f51e370c47d5ebfac8dcf75ae2c8786ca5b9aaadb1c8f7b14da9))))))))))))
(br 174
(br 114
(br 120
(pk 9 27 0xa1f15cf47a1e2c0a078a8aa2d42bfa2b2c16bf05bb11674db2fc9947a64b4d2a93789ba76b619038b21e2c0f2667939cf420bca5fb0bd4a4ed6fcd6f35839944c8a5f165b3d6115e2e587b55d46db9d55f814ff32eea56652c85bb1dabca405a71d7c9cd355b048f714b19edc1de6a36e9b896db16edceccf13178b711febf1bc5f8d568dc0b86509bf260d166de9be55b44b7e752a8b0d1d4365b095e3acb4d17d5e6e07ad2d8be5fb98785f678f1434546fc4e68f112ae27190f612369d35c0c0235cb6f83c2cca778abe88db7d7eb695f6caf4b06ba96dc4ad0799dc5d92d1581eca934170492b5913036dd0d99944d18c1c267a0f7ac13af2da8d5c5781943161d4adba5a078b58a496eb9d26caa2ad2b68ce2356f3384c7af96fb986ea457a2b79eb135996c0f0e8f5f135f2af6f9862dca54cdd5ab79be5fc51ded)
(br 160
(pk 9 25 0x3875c302bb9ddb88b3e15d6edf4507f3eb63afda74755b8a60f47d508b99d83f9f51ed148eb638732598103b94cdd530167b242d7d2db5ac7325536563b4ca43c3857755ba8a3e736bea74a55a2bd4df6448ac5b03814f83ddb7f47f11255eb68c88a05be8a8381fcd0603e494afef902b7f888ad657cf88b3aca8f01cd49b229d9488ad6f36751acbc7bbeb6a3ea83f81af873559ed341a757cb62bc0c32ea3706b3811c3f40c3a0cebcc0f7a2fe395355222ddb82c34cb533bc303f0b6567b1dce521c15889d5dc735b4557f553b058df0d6f659f6fcb16d54c5b2bb29f5bd06cf2ac8b1b1af2503089ad5ac6c7e074bc732cae08ae15ceb160f1bca1b1d2b1ef6d516940d9455d385c0a9d47b74ee1f969da1f8a9b8df67ca45a7694c7407d1c19cbfe861652d6358d6cee2fba382b6483ca3db4a63ac6d27ee2479d5fc6b1d0fdbe57db)
(br 180
(br 155
(pk 7 24 0x27c2709f293a577715dd662b591581d3ee2bd1c0f7f2a95ea6099b63fc9499125f32363508a591b7da6954934d35d581d86628ea171a86bd66f134a67672c37bc77d38df93eebf915eb33be4c37bdf33e49138b487e13a68af562adbf31564e3a0247dd8b156166dd5629dd4372a76dd36f1c43c2286e61d75)
(br 165
(pk 8 26 0x920b5f6fb8993b6cc6a8ab4795f63276edc5f85cdb8f36c145e0bd351285f2674adbac71b94cb615d7dd867db07c985707636df2488b9c64ef169a316592d7d6e0e5b698fc110f7dd5875914ad950b814ec5e778ddce932dbedbac719168697da6ee09a6ceeb74e83b0ab1b6db7c5b2891c8807cc6ae4a56c708ee92c7e5bc982dd81ccc6a9352c8df39c5a716b4d26453b023aba86dda99955553168a6d349bb649a3a08bbb1c3a769d51fd88911aa9363936ae7c663541cec0e1b44b61a9355ebe7cc79f61e7d917389ad63751835220e765f0d75015abb246e5b498ced83409f63fed)
(pk 8 34 0x3bd56999c9a2f6e91568741b73a452b63aa9d4d78b2c0e2656fd8dc8d996a65b9bc342501e7c9f37737dab4264da227cae47898ddcc3f30d6eee9b739cdde2d84aa4e0b0260e1a77a3c5d52d03954570e1f8dc97cc6f51228ef6edd65c37db1ca60b023214309b39dc9b260776110ba3144344cee93169fe6b3aa3c2c4e3761195187fda0d08b9cfa1714c646e23e89d635ed49b4d2c3f3b63af9543c9d0b269fed33bc92bfbecfb0f479ac935bf373b25da0764edaa67602b64f83c9f638c83dccee5b57ab)))
(br 152
(pk 5 17 0x51dc4585abafa8cee5b47a061d07bb391c939f27e0996a6929d43f)
(br 210
(pk 8 26 0x1a69f49915440faaf79d417c3dea68be65563dfb1ebb88cfb5b36c73888dcb6e2776c9a22935107aadf6f5118996fcca1c28a85b22dbc300f681f060d2d86728a6afa8c32b6ab02fb06d561a0d86cc7ac749b0dd9425b61b785e37c81bad0be1986bf7bc89d99344ca356639b45153ab1d494408cb46fe59e112e3fcc1d269e9dd3ec2b630f38332a171a9dcecbfb7c1)
(pk 9 32 0x749430b09875e7612311345bd61a568d88d9d76651ecadf423afa1a0c0229b3906571339cf20538f42d0677f3bb5a63457ad0343c87c3b694847eaa56b6bd57c3a1f935562f30aacda746c57024575bae55ed5134e562f59ac2b6ab438f549669e506a18e344be7759c9fbcaa74a8b8189014fda6547eae398602c6ab9bef95fc6e930fd2c3b1cefef142ef66db73b713becb72dcaa1e8b07fbc460951a24abd95b46a1706e1bed1f154a227ef2f3ad8e6473ba88f5ef0862ea8eff68f294943ae6abe26376f6280ee2bd26a4b2c7a4e833df66447a5f73015b07a758b0ebed2c06740e788bc1d42a30175b9a95ada531cdd999efeb8eb5b143c53df7d5bc0b2db2a3d6684f23f4bb20d5269e394784e927320135b6caabf0094d6e2de75948bb25208e478c56fc1c3f3de4ebd014d63a622ba31764133dc71bcf7db89d44988bf06fb34d2b76b6c91d6d1a89d86a204a512c52da4c65d8b3610ed6e045a56c74fb7c7b9475b79570626fa1fbce63f0e9316dc1))))))
(br 106
(br 160
(br 234
(pk 8 22 0x51a2908d35b7d2d8627012f83c734747359e42e7058a0fc7ee5a88fb58be560783f1aad4b07f3a765b4aed71af7cb5ede2de3766073bc95ada89c6245f9f6181fd9a7e09bc2d7908750c0d32871380d9b3dcd5f4b36d75b9916d6e1f4b55697cce6b197a5ae261cece0f4b3f4536290cd6ab8e37e880f82634c5633b03d15669eaf8be954791e6b3b5b56f68a18072fe3f2aaabeeeb73b9a1d5aea4e62fa0b7c2673e70d1786375b3d8aa27796d5ae29f37c851cab43cec4a45c9dbe8d69d4fb949430341aef73c494337c3b26a9d8b)
(br 218
(pk 7 18 0x2243a3cc6b7b3ccabd44ea3c7c2dea274acc629a235bd15ed61c0f92b5c28b594a369d68222b5d7de255c6b8faa071f9be221ae8e52be35e48b77f478d6c73d56d4504397dc7fcc5f72482d6736dab88b5e255dbe5aeceb7d9a6e84ae25acf4ef64ade22b5dbb54c6be92dbf479d37cc52ae78dc1dacff02a7ca3f1079557c3f13)
(br 206
(pk 9 22 0xdf524f8fd12a056b82c91c84fa1a8f379eb28757c836f20e7d502fa2a4eb76b3f98528a82b3545d9a67664cfada2f86f9c0e2982776ea608d76b0dcd6531b4cf514f4356d5bdcd31837b5a6be0bdaedc826a6487f7dc1f8767c511a09c169c0c4577ba079e84d2c3566a56dd51c6e628eaddce0db27895a115f413d190d075b17cb607c655a02d922cf09b88b61aed09cf9c53e3f24ad33adfa29b72b9d83dae358bc6ee6497143f3b162f97f17c581675adeda35445f084856183e5582456350e8d5ae228f5b88fbfd10dfe3904c944046f5f058420f25ad81e1ba6043963e47dd8176ee6b4c1e42bed86761bdae819f6b729b1c772d041b132dc175544ed8ec32dbd0d426a2e75ba4a557a0db1d6b96d077fb264837280b44f43375bd9e6794c22d64fc13b9d)
(pk 8 21 0x18b6bacd1175fa191f819e9b5b6b9c0a76b9b85f37e8dae0f636e7ca1fbad77d915031ae8e4490fad706fa19dab47eefd16e35073cc5bfade4aee875a4773606e1f47636827a3f756e496ba92d70e1cdfb472060d9fa525b57cb5cdc063cd5525a1f967a1d7814c5ade682af02b8a7cbee746d5ae81b2efafe5699f2d1f03fb4a4a6b792a56a8f9217e8e259ac15fc2631e19e9dade4ab3e387e57))))
(br 120
(br 155
(pk 8 25 0x32804e56d735862716c6c11dd9bf5e5b42c0ff396cf71ac1429bfcb7be8176d5567cbc5dba15c951265e2e7f9ee5fa0662fba9d90984a51b136563bc73a372b5b64c4ac1cf712dad34a7174ea06e72fd92c6c53eb25a362950cdf2de1b30d76606b58b4eb0b3dd235a58759f2b0de91c37fa192efa4b25db4f79cb691f4d525997f8d9b48c33bd6e2cab3a734ecc84739a4b0325f389adfaf648140c4ef32cb933fc964d08e7a1d14cf74eabd0364c84e6c2628d4a8f47a3adced6022c90ad82dd8d6a55c74b7c584dd96629586b26eb948bdbb6d8909aeb09815eb5fdbe9689076798be126cab216e8a57f57815eb46d3dd2dbe0fce61739bc7ab68d30b0fa565bc7)
(pk 8 28 0xd1445db8a367a104f1c9a37d7fa30b0e7ab5c3a53be7fa3d5e4550b1d2526c99bf660d32556fa428f579ff1533868580cdd293a328f3d6d134c8f62a959bf256ebd48ab5e596f84132711826ec118dc316bd199e7b97ec56d659dad9be5fada778dc435f5eb14d2d92a13be204f3cb759e1bb496b62d99638b6edba2733f30686b1ad351e36888d12c73b614b13a5409bcd2dbe1c45577d9243a738197edd5b0f1beab45c41b2c129a8ec3857a3423af08e3425726bd15c674ab7554ecc56bc5de8633a37667e9ee59efbec3a7a0d352cf4c2559e3d26e20419c5d1a3deb2548a1a37b745e47cac4d0262f6d30dae4bf53b325526a8434041e247a57270ed543e384d9d1343cd68f5b25867322dbe19c2c713f35f))
(br 100
(pk 9 22 0x16ba2d526bec9285cff57a7c0549954f59cff578f79f27d3446346fb3a540140b1cf77ac92df7ab792abe3bc375f650f1beab46af0b49990057d3e4a87abe922f8d5b93869d268a7c7a1dda3545466b4d32bc0811d343af53dcefa35ba4e595bcca25f6385bb0c77abf849639cb48546ad32c75b8080f31ed796ad698713490cb1a31ed7c20107af9be0f04796bee2f79b7a76bb5b1341cadca117795b4423670d27ea9daef0c160d08e79ee2f7a06d047284536051d2fdfd0cc3110e55c203e1604497171fe054d2856dbebae7311e9206aeb7bd0c1507445d92bb09bc3d4dc6c517371f719615175092aa4a326c8452ec50c9b67acd3b3d73dc3f40d3a11e9734cb6d14bb5bc952bc98f49529c719e2d46b751578851aa7c1b46f2489b2661a4d8ecf764a8ec089b2106a0d175405a75231f77b8bd4409011bd42e93ac7b2661e7b1f2c497d1df64b5655595c1)
(br 180
(br 155
(pk 7 19 0x737b2607c0a8de4aafe0064f28210fc74bff391465e70e19fb32c32e1872f5ce27075ee4453aa1396dd63bd8e32a12866a499873e4ecb73139444c6baa0fdfe4a8de9a39c4dd84dc330edc3d779384e7bce027ef2ec95163add21bc779aa86c6c77e3a5630c5bb6ee1258969aa17b955fe44246cae450a74635a547fe486a1cc9e76f81c7f21)
(pk 9 29 0x1ed7a20f02ac71ac06253e3508d1a593ab5e4247a28deed698ce2c22544aec71fb382151c8848dad7e70e93eeef4ac1eaf314d418b1d09070437aae4a9156eabc956b47a84ff02d501f140bcc2247e6b5681f98afc68bb4674a9468c8f551907731650ad7020110cd41f925b8276b9fee635190384c2ea83d2caa557b46c72981caa26463d0a61d26e21fb1dcc652c1e51134d0f5544c9fed519422c052dd80426a34f836a8cb1c9a0f119d9381f08f4dfe69092a96a369846abb405958e5bbb078d584649bf605813abcc256387e9b0fa6fb29d25ba7dc8a3dda7bcade1c07119f4d2dcbc4d95cd6370fc3e81f6fd108fd9da13765f637cac23ba07760b0231ca3bb546e192c374d675da259176a889d848dade2b6b96b94c29d1c9d735718dbad61ae5f381f244b0edf7d99551dcec90f3d01dbe3737df67fb0e74925e4373950fcb07b7542654968acae6b6487e9a062b5d5a0f1a73bb5b))
(br 179
(pk 0 0 0x0)
(br 210
(br 50
(pk 7 18 0x12d464842391a3286e6933517ac2b7823040b865b16ca31aa26e30f2cac3181b5c82935aeec0c687d1e7b84c534d63b147a3a7db59672cb364b0a5c11de1e4b0621d1f88afb62ec54b0eb9d2535a7d6c5bb7af8f5056b9146e7fa56a25b3dc84856b361b73b4f5051f49b0ab9ae71159b1b5bc98944b35f4fb0ced6e82e21361c923687ef7a1)
(pk 9 26 0x16c8a93465c4a28aaa26bd5f6f9eb6f045ee55b8c61ae3c8a6365a2f59eaf4aaef0e8be65251196c6996b43daab7b156b898517a470c025f88c4d5b256596fcc22af91f7aec4d25811a9cda11eb2514526f3ac1fef86992b690b171d76f0752a51b3822f84688e2be3be4c2235555af46b5131db9ce0d7b8b86337b3610468912344c5f1976009d98d6ede0dc330cf4e6a6bae959d644f396c22d6215f5ade4fc8566c297067461a147237b99056c97210e64da63276635ae4cc1badaf9934252b692b8e3ac6bd56d7db9a7d476623286893bcec12ace30fa3ebe5b79f5d759a40e56e21d0233b1b9a77d116da25b62c10ce106d68b61e2db09860cb12a538e01c3208998e7a8d09b1747d26893ef9a49c124e745355e926a2e645712dacc0fe8daf6e5331c8ac3f5f7067139d732287e22025264c7810cb32afd350313e638296d15b9915e86819ef4723d2ab7c33))
(pk 6 23 0x8bef52ceb1a8aaa1993bc65e89c6a12a06f5621178dec6d2b5b4eb73ad7ca65e90bf96cc3d5f5b3b5bc4dc3)))))))
(br 98
(br 120
(pk 8 50 0x6625b3fdcd9b7b89d042d8d26cc6523af569bec6a93119fe050742edf14d155ae0b2d9692be4ca85320d53fdbe05a369c8fdb464a39d11be6732701659086b82ab864b371ccd9a26f96cf7b451768e92e08474551f14dcced7a052da4da6375f34eea3396c3c890796f24ca490786a425b410251f11be6376d4f74bb32ad7a0c0132c30ebb4f4f99086c8d3e40ef39b232c36166c1dec9d90f03cb1686c8326e0b197d9e29d988e5ea3d19d342e3a19b15af82b11bf917fd396519097d0f05e1acdee0d9078694cf4cdbb22d24b9ce737c92886c8b52294b75e225c85662d513dcce0f4a86eed14af86f856b86e4e2f8d33e084cd63dcb495c71adda14f88dc1efd1ea8c927b8b504024e02c847aead31e85878932c969db33fdcc274ab0cb6af57)
(br 100
(pk 9 36 0x7cf1639d8c87e7fb3f0cec6435212b814eefb79b6f8b4b89ff2c6f25c993e226e0b023bb18e242ad76152fd7d29b7cce1744aaa283014fe9c3baf515232876fa0c47ae228a53a6ae2639bc5342637aa4c65946e0ba2b5f0905868c6e83b0d15f2499ea276025fd330d46a276492f9146e05a432cbe37193b010d836b30c5f3b94ca46e1633da4f904598cb41e111792c9d0e22f373e738f81fe7f1388108d5846316383c8314f4e4b17b58ff0782217b207a496b8393b8bb1f093eed6c0bf458dd9cf69a4ca4ee2fca609da5a55c33b012705f270f7683eec31c45925a6e1b5b5aa019d0df7c67d3a89d93a1cb661f9b0fc225f69828ef551a711361e850370fa32d858b4bc0f24b8859497e61bed265b3b51f360bca1fbb8440a77ab3ec345a544b6a36b038d7be79b02bb946345b0f9085fa20fc3c64a5575e17c5c105cb0bd055ea2df339d97e0c571a693960ac146ef97128c3c4cc79be98f4275d7c5f270152427d39c5210b4b42595064969cb420d9b69b4e2d05415925cabe94aac1eed2bd79460bbeb39f25733afcc7073bd3a5fafbafa2d1f89dca1aecb1ca4ebe9cae0f2489c8cfbd)
(br 180
(br 155
(pk 8 36 0x4b17a751b42399e24ca91b69c2c4ec70c9bc21b5afe498420ef393bbf211242f9644eb85fc8ed557cebb9c6f49b2b1cbe738b3b510e753e47e0ed79f27cd1ca6c9076acab4a8920a074c8de4908eca35618b5bed3b09ac3f070b738155ec933633325799852d149616af056a2ca7627738f488deeb92a057349aba0c09de8a189d9c7b99ba38eb2468653224a1f64ae3d3331ea29862f0d13f3e8ae930ac29871ef38e17b24b62722243e6cecf361786ecb1cae3172f2188b2cb3172d8af7b2b1ea48771246dfbca3e220a92f7556c963f3cf8c74ac9d86322f5513)
(br 112
(pk 5 15 0x2fb416051b56b88c6c99d858613139c53e6711a233602ec9573)
(br 165
(pk 8 28 0x72ed3dcb63750a4dd9579d43dead17dbbb7416c5dbacaa21a4b02077e56c1bda550ff7cc2678890bde1f1c9706192dc78b690e99c4b6021e49a24432480815651efba3be8b9f5a632830387913ce165e767689850f8a3d5423ba320f4b287fe4778b008715d4722b6f9cf92c2966189c5ced298d3e7c75f31d5e652bcb059121ccf3a4ec99bbce0f2488d9090e428bd1b0219d4788dd527786d2293b47212ca92e0c8607d3912532485305224af5e072fa4ceccfa95a8f5c2992fafba0b125de132fa863bc34263bd7dcea23a2481f4255e765763b3b363dc1584c2d2248150857d639eecde49925f17d1f2c884334e3a7368f14cba18dccaabc7e49e19f)
(pk 8 31 0x11136222c254ad8e89686854db288853c737e561c23ba3786ba61107a2753e5cdac07166e01b4a79211258b020e80f392a33b0d5e354b638b446e71e6fc9847ec64c30680c8492d37d8c6d374b0c351eec90a5a00c84c80fb7d3ee62f1bf160ea7ce21d24ce95a439ba6ec74799522c95b0c77b9a73e6be775c1d0e659116cdf956bc5abe0761baeaf33b25e6c92ca37beda632a3842aaf8b0d1ee44ee16e9b1c22b66b2b8a6e690b0d849c164846789ad8e3f17d3e3549b1cee2d7333becf76fb898f84643f1b96fb4c3763bdbaa10d03e96cac71b8dee6e7698b43f498c89c4c5f0b5784d85ccee9f3b710f))))
(br 169
(pk 0 0 0x0)
(br 210
(pk 8 26 0x51cf8b721960f2969a4c77fb5523f45eb989d3dc1eaa8fb8abd26f44c3ba8c45ef6947088ced3d2de188fbd76b5cab661934dceeb83a441e8a914ea0d191f9ac0d37af224a669e48f7aaf40d7ac708acea8bdbe29fbd7c2d97d5e9f4edfb0958bb2bd586e62351a58de5a126c75f19229dbd7daad42b3735ae2d09a89ad211111b0e0c1ae8afbae357a88c3a5b3d16cf46afb178747b953a6b2228d9c541b8b9c4f64206d196e585b2259d18308accc81e1ad33d4863e069ed1f69db0c5a0422511a4c58e9319169dd852a7330cf46f2af2cf93e3404b62d044747b86325b5984d47617b8ab5b6623561b0869e9ee9f908c25b9f7301598c92aca13c90f5c2c314bd9f25f4a4c964464ea736b25a543f09c1c1)
(br 190
(br 155
(pk 7 29 0x1cecc40a32222fe70b011bf0897bcdabddb24ec6d0bd25f72dd725696bf39f24e7a2e6c24b930fcc2950bc34a63788f8575630c7dd9088b75c99a568aaac53255ce3a0fcf585480e2d86cce70b130f47b95d72fd44263df081b4c36605756c99f2902b1f8c92b067375)
(pk 9 28 0x23c0fc40f860b4d99c4a8e81c7d16d4ad5cf7738743430d36e70f4217e1c8d53e5be16c377842a77874ac45ddddd91136c814ef1bf1b84536eb925ce5283255472c30abaec5eaa3d43861a831bb9dd9297aa8cd4021e39c883c98b688e5419d48a937393628f3c79de2fe5b171aa56be7605d12f8ee7c4ca3f65559e13173ba58ddccb4350986e1304d5c0a8099d2cbf764959dd2d9521551b8b8c5c6af8be3cbe60d1f3b22ccfad30eb636eb8bd066e2b02a7576b314acd0d66871e5431433b1783c98df759eec4202c6ccef5418d585cd5223639eaa0c0b7d499926e574e8745fcb1d54914ecd7aac5fdbf069e43f1d7ec880fa67762e1b9dfb4b5e8be429189dbd79d26022f11829cfa3e2361173b4d968d8b9dc6557c57af39cea932f46d14de92b764a8719893ee1f57eeaf7ae926639095262317ada83254af758d04c452450bd3b968f7c237f8e3b5f68f49a0de84cbe3d0e8bc58be7ac773af119d92a5b50af50d1699))
(pk 8 28 0x2585abcaeca321382e73586a8bed56ed69b883c66c751e631b888be50c78d465d717e45862d4107812896cae22e20f418dd1e6361df42d717abaeb35569f4ac933ca2518b0b9c01766581533821b2cfa4d561d82578b5cee226f51de1eed1131d0d921bf07c5aa11a7385a2ddabe5090477a5634b65e412d004e59c67a2c258ad8c2d5f7ae2e2f8bc2f4d9b0865f8799d077b3175bb38bd1d66a4d8499b4c1e6f27b8a6988cd83c265f4141b2b4cc828742820540871d0f1750f39d95f6980ab4cb4a16d4f72862f3c87932cddf45a80917a0589a4cf4ee0f76ada32d35ae195f76011ba7d84eecc95)))))))
(br 58
(br 186
(pk 9 24 0x29b1caebeb5cb7023362d5a1d55b996617545f4a8377bda2704e26114ea4e13d50e805eb99daf8f6dc5f5fccd8d41c6f91022cb5e0d642fc6250c6722b54d690bb55ef5ccaa263aacab43a1b0f5dd6b88dfa3d079566e2706bf4ab451e9fbbe6fbbcf7f39563a7b9db9a3e4aad7a331b0dd5caa776573a0dea19806dfdf5545c44ee3404809a17a2540e05433de6f41c622b8b57a2524a22988fd2998db177382b42a550e9eaf9cc17544c495fa6714c7ed5b585bfaa04d6ab731ebba0d5a1319b3afbf740e3dd7cfd0e83b5a551345506930d942131efba7eab58846f4fbb044040e912f4fac5c99a3e16e7654199b592dccab21623e0402b51a13418b2be0776287d9b0fc6e8308f3495ef6bd127c27167a8bde82ead85eb32f31cded4df8a98417eb4a81b3f4744426f8b6b06bec65ba6755810eadd50cd6ab2cc19ba4faca4c34837ae706f1c777d86942956f87e0d9f3d059641b1d2ae0c83dd9083f3dd561386aad3edf3dc29acabb0d9c1)
(br 156
(pk 5 12 0x6fa56d5b88a7c3f195511286ad3b6b8f5ae0f7bc1cf7)
(br 194
(pk 9 26 0x2f839dcbf568aa76831dacaf8eeb65fc6206fa6b627e63be18f4b76e2d9faf56b1cc1c888c4caa55d31bf179fa27678235486b75692a37d195a2cd5256080e446b5b9316cbec7c64ec048abf4d60566bca193739db95ecda4c4ec5d064ad9a072d8f77b1e0997c95298f709545e69ac8fd55a35b8b6ec2f82378b34edec78f5064c7b8b3044c66cf51e4e23f66b2b152b1b8de830dc301e3f2b90d847baa96c792caacae7eb0c45a79e254267664ca73e33dcfb25a11cf3dc3829c83ba418aa56b5c73abce3237a4c224e3df28f4b477373191f5b4185b0e273b8b43c8295478fd2da08120e19081cab04be1b0b33e7bbde2f827d9cf178fd6b37cb69f3f798cf219efb516dd93b29acd2af081c595bc31cd7cdc0f0cd8711c935b09fadd770530f3bd2632550e7bb99dbec1b569fab5d844f46099cc5e42ace504d1e92a7cb495ed)
(pk 7 25 0x3a66ccead0114d1e3dea9ceacbf40d5339ad7286ecbb4f77e8e6cab1df751efb1d6ab0d6e61e541338956547f30fccf7364474a869588afc7ec9422436b09838b5f773b4d2622f58d75a818dc7e816bc3f2552b5ae5b5583796b0ee75b4452632df1396d6b99b1bc853e7bab864052b3bcf72b924ee1e079ad252b969da1d412fbd))))
(br 190
(pk 0 0 0x0)
(br 194
(br 34
(pk 8 26 0x1e5bb8bd3dc66ecd15c09570433657596ee98882b4b4fa81ad81e4e17d9e0d9e123bdc8609c5f597ad31bd9efd0dd5394a6413f5a7843d3b5ff764cd32d7592d1d85923baed25755e1d1c1487b89dd2747518b4955ba0b0cd3cf336ea1f9ace20cbbd52556b83cce026319ef68d3e3f65881bddd3ddb5157070850afe9f77055b0f7a3c78c259016e86c7c955ae22937141a95f46b1fc841fb05ac36679ac453b7eb6a3bf1164bc5935e498a2283bf5ce2ce4aacb683b099b61ba99ef71df6b543f57ede16df404cf13d199e67bd35b0afab63f4ff2d99b0d948be95ed)
(br 26
(pk 7 22 0xed1cf1410b583db533dee2b90df0f8f7be8d6daafa7bad84ad5c0ca3d9999f0cca39697e3b5dcbe62a545a136181f2c5f0230afafaabaae233746b72ae097e7bba829a3d59651b52c449543321562a06af10d6eed25fafa9895a8f3b078d7da9f5ae3f2bd04434b2559e81bb9497d46133d4b2da06377ad6b99b57711ae8e9f28e1eb74997e53076b76baa1b)
(br 18
(pk 8 22 0x5baba3a0cfa258622819ad84bf09c1eea16d9e44eca435b0d9edd2345c0e6f24f0abc22524efd16cbe820d9f56add2ce6ae2db594702daa0615839496d7d2f8b6d68dadaa0666d5e76fd3894c95591687a89d7dcd463f59eab5aeb63b831916cee345913a3ade6b039ac79c3328fd9f2d2574c6b1f83655948ee6b2949bf55e55f38b3947e9399df630f4f5477322cdae178cb2aaafaa333ad74783968d61b1ad470257beca41b736f9479f00cb03dbc969539c1c11ac7f2105e07aa0da37a0dafee6e2f51ccdc1cd6b5c1b47ad947c22ddbc57e7e18fd2ac384d1e5fa06df6e95e7c5b7652110d16b0c08ec1f28be73aa134faac3f568a412bd7728e1e2f17f7742826ed6495ed)
(br 10
(pk 9 27 0x77aa46c346f499330e4ae789c4615d47cfb72acbcb7765b8151ad728e2667af8ef5e2dd6cd65a5b80f394877da1b14a4211e95bc8852b0d9dd1af3ced264ff38ea522629271ac3704ab6799fa67629834657728e1e1c262d96a0adc4565fa073e67bdd0a1dd9f4735d6986e763673bdd3e29a24a41b224bc7ba375a4cf51e4c1ad7c1c8d86add8504532be794a42a157b3611f50bd463de097dce09bb285be32c311ab23641afdd7a3b13b0c1cff2b4bb9ef2b6957210bfcd0955a42952afd63715a5d43d7d0ae772fbb5aceb5e0741428d7032da42a0677a628ebebaad8b7067ca59d83e3caaabad0eaa557c44ab7edc03c14af4756964a3dbe4aabd6f40e7c6b291aebc4e297a50ffaccaaf5fba14531b4ab379d83c820477da4faf943e2db5948deaf418092a35af9dd69156d76d17edefd59)
(br 160
(pk 8 24 0x2f84fcdd506b7765030396dac954955a3bd5b89541d5637a0d5a7582be91336299f06c22c314cb318b6f44e32b5c34158b4cd8097cedfa51ca60b61e8e63099480947070947eeaf479d57c3f67efa17c18eb6d5bc95d31dc02b9eda89c9304b62dc54dfcab79866e51cd72cc68192a2540a0c5b0f478a78c840892bcdac7e1ad6c6b5f73292146e2306d584a2f1ac4d03399dcec263757b8ba8ed2a099fbada11dbc757cc78d63fed)
(pk 8 37 0xe44eab2d8bcbe9297ee72545b508b5bab5d940f3e8fbb2321a379de3949b4d479e85738bdea7393a3159b4719ed35b1146d551385590e78bccf275197c956b462e7a2e33d6c4e22252ac79862609d6f080f866b76072b62717afa4453518b58466dc90b4cc6761ac316fb408ea7eb9c3436523f433649aa833f43f1c88d3e4a8a6cf90892532cb6ca1307e021290ae93b9861d9e37b29241327148d1c9108aab779ccf931ac37041efdad311648dabdd6662264df5a63707b172195642afcf262572bca69297e81948d61b01ecdd599e3f09c396b10a0a966b0f80a9ad240f2169a4c8fc6d28e6e0d949478328f94a3a0cbc0eeccfaf5bbf435bf4c3753dca56e11aa8365498a3bde09da9f56b0ceeb749b39475f1add906bc6b1feebd))))))
(br 218
(br 42
(pk 8 24 0xe692e6b71ba4c8db257d14ccb9eae832db59ba3f1ae5628fbe1fa3c6b750ead7ba2b94cdf555fbbc4a8aad67514d7f1a838cac8af474f83dc4b65fbb8d675ab0242d79f541b55bd6832dacc6ec29f71e99d16ad72173b404a6a9a7c1e51cb4a3d58d6f4e61b3a87e3a37f3dee0a5af9b7556359045a7ddb5a116319d5b842bd1d7c296b3219c6ad632e29f074e8b5641e297a7694ba45305a631968d6f52107849a1572bc38a789479f6d6a81cbe7a5955a4a22854df5bb9a85f2abc3083d24a9bf45acdfdd698ea6435270565f03f6b6a2976acb88e96b2d05ea5c4aef41e9f3dddca3daefd)
(br 119
(pk 7 22 0x3ae636b5f4a594636569871aa4c6b2d3a5ee1861f3c583d8566374d0c8ac55bab5ade87e91295aedaada3543339b0ba10fd291aad79083d791acc8b24e147cfaac955b8a7cff2546e9319139ee1d5aec2b32df686ba2591bb08a5eaccb6be679471652325b6476eb08e955b5a594bcd924956d47e969ee5b908f729270d7baf435a95e417a95959c1)
(br 105
(pk 8 23 0xe267cf84fa4ef508fd6e84c52ae0d9db43442caecc4952295a756f67ac8a52e423b5ba0da964a7d7907801c30e6a0b29b5c3f57c250107b0c6aa1271930c6bd22c0a5e5babe99f92908ae8a4eafca3b3e7c25438119fcc4eea7e8d7c36c13094bdce92ca8bb23b8adec955b753b66297a749fa929684435522df9bb5ac9504e8c175a2701c5875928fb3de81ca67d2107844f41e07595f374c9d2036b8d652678b19e2d9b27d792fc042ba292a5f9fa172104ecf22eb0459b31acb62a1adfbb5)
(br 165
(pk 1 0 0x29)
(br 189
(pk 6 19 0x1d457c0a8584a3bbc6aad06cb56e8e21f0c1e96b709888c81bb304dbaa2cf149397959c1)
(br 203
(pk 8 21 0xae15daf3cebcd5655ac90616a4e9ec86b4ead72cd1d10afa714b3de4a57822fb5ad767b4c1dda07590596b0c5fdd5f41efd375667b83c1c3616851e4e0f48a56452e6e3114906ac5fe896d046a66d215997c5ad662910ce8a466d75f46b0d85304b2c312182128f2a316acdada60f09cc43ca4c641d7d7645b6f20c83babc841a982c30b1396c1d9d14db9043aab14d3a49c62b3e92cc3635af8d65a0b516796c1b0e51ce6d7914daebec54417e8b41eed2fa58360dea564bcacc82f7024c15bbb45b47e95af9e41c367)
(br 157
(pk 3 3 0x2ddd39c16b)
(br 217
(pk 7 17 0x33e0e08397cf7a382d483616ce705af75b51ef66be8fd928a4d601ab5f45913411ad7e0d9cd7d252d77374451eac1d7d5e451e61fb56d6025f87ebe8a3dae0d92a82ae295e4a3da5f14cf82c3cbed9c546b2d1ad0451d5f496e6b1657d04bfa22d67)
(pk 9 31 0xb72f80f482ff9bd4a584be90b583d3eb5cf71664a867babe9cd263202b5c9574e98b701e90e16ed7272d72d1ad792aecc015b559d4852f292accfd06c582ca8bb9a1d23ba0ee92d7020d8d70466e19b6a35cac05be859a39ad05cd9475aebc8fd929047ed1eda55b3d5e890451f9af804b2a169a0945ac83f53a7ae270b5f4792235c94a21d2b376cc5bca95aab4107bb5852b3b44c5afcd7cbf0fce97b99e7eee97c3f64f34acbf06ccd9ee0f750214b42a2986655abb6a7aaaca5cd8f7b3016fa165574735939d25b1674a56595f43829a3d5af26e8b36bc94b5cb41b45af56225f16acc3f3a8357aa756673836bdd37609ba8550cc11cf575f42f94dae2da0ee9da82cd96b9683a7d2ad6e52e6c75c96d441dd2fdbc953a4b6960dacc58d6b5d793330b36b96a02c9164d7565aeb6a12acd664b74a8b65a0dacc4ac15f4dd5e4adda956821d6d6de14e2f84ea4d61ad645bb5d420e44dded2d75e40e911619b82dd20b58a564e91316d7ce76e4fce96bef8d61b28fc429c526b17f74e226b706cdd8295d11acb4a3d9c54ab598d6b25f67d6e1667907749547ab4e9b714ac8272ba22d67)))))))))
(br 42
(br 226
(pk 7 21 0x14774bf2be24b62361b10546aab80df4dbaccb775242f4a15241291696d6718b5be1f3dc6bab2fb6b99f6663fc3f01b6b572964ad72fd5653186d67a3da31e9914939d8273d578235adcb46b5f010b994b5bb46e273a6311adea7c5a7b8e8b76bbf42f9da9086a09cd8e87e7616b3192bb5a3159)
(br 234
(pk 8 29 0xe6d6ff9a3d66c29d0e80aff058d8f251e84b6cf17fa5455d476365b3a56de6762f50872cd6594f55d463cb3cb603eb377508dd1e1d2c8d0bc853ba3cb5ac5983f4ab5af259df56f15e563a86ee82752b36e8780ca52ad41648b576be90dadeb352b28774fd8c447d98e7041c345ae5414ebe89b06c1dc414eae0f29e95bd42958ebba0cd9ac9bc536b8b6a940dba2959a06a3aac3f64716731d3d375679c6fc1731955be4897e849822c1e2c8703ad9d36b8e9a3968c36119e96e8d64e8c4cfa26e968a5ead71ad6cb2b307bb83a57e3213dc61b5b99154719098d65ab31ddeaac49732145a35bd14f13dd664aa8ea8f63114bb068b564a216d1aac1cecb604536bf687e8fd52be9ee572f3479f)
(br 242
(pk 8 23 0x756b6367617dac0f8114cf56b874aac9dcff1b83d668de9f570596eb5a7d4db8ef865b0956b0fc47a4572558453836d74acd236a15aea9a4ab334335f4452b3b87ee6c6b014c4c5ab156d7030373a14d561fb14055485c1b01a24fe1921294fa56c8ef402ec6b412541d3eb229e23a2dc36448eb8ab41e9f699d4b45e5ee76a4265254e6b51bd0459832168883d38635ad8595b41353a4b459636120d95e86fb712a52b724b896d6ba0cbe1b14878834716b74f56bcf9c5d8a5eefd)
(br 250
(br 176
(pk 7 22 0xdd053cdfad66301738dd6b2badee75f564577a2b936c36eb0fbf457e5566225ad64e9b79ef5475b76744a98d816eedd61f7eb9cdd47d6f73ac9d33a22e2f9dcb6c31e56f73a7433d27a6e31b6d4ea8fb5e7853544ca282d0cb3c8e359312c8f27e947893d8da375adeb0715dea7426e761a3e351e56fb34ddb87c75966d7)
(pk 9 23 0x2ba935adec2315923b9c26cf6eb238d78d9d32b1486cb32d87a84a13b8d6b3dd09cb3cebe2544ad9f9ca1772d8a5e8ceb23bd592bb5c699e52dd2556f2245b1b822c882760da914f483c48a6cd3430fd165a14627a7b64ddbeaac9f95882d63cb9c1ccf5f4cf2d06dbbd255bd1ac5ae72b83ac9d36bc8407c6dcaa574267b74cf79b7eaad6bacd3d05ab7ad7dd59ed1e87bbccf6296bac9e8f544b6d62b965ba5b353b55a5635bb8a685662b94964b32c9d94b596be4705ad72b14d0af92b3a5ddba51ed72ceacb2342855d4913d2c6c3f3a8ef1d14bdcec89b31ae57041d0d63aee83026aea32fb14f7aa76a5429899f28f6b956cc521ecfcfa3cd986082d6b27e95bcec5bdd6983c5204dd7a375ac5f426e80d98a5676b8aabeed1abd40426b343f59323d4106d7f3b05d0b23b3cb251dd2577d3b44c3f14879479f14dae29b3225ee2dad))
(br 266
(br 100
(pk 9 28 0x24dccbed6c2820e6f2570b374a5472b85394616ad9561ce95f1652a829b059ba92ce195b99cbe9f3dc3554953a55c53059e0f17f08a6843ad8ca58682de4f44fa5967877787333ebb67a5ba2d76b5afa29076f23773fd674e12427b95deb6a5fbb8ab1bc9b74b61ae27b83cf53e672f90ac181dd86ba38584624edcd3ac5a14b5bd56d16ac81f0c4e08b5bd3a70e5147a4aecf2db0c86d33e81f3b73499a5642abe97cf585e862d28f43ca8c3bb6f022ee0ddd1d6a4778abe4e66e492fa4cec07cfed16d6d2ce36d6be845daeadaa7c1e7b9b48bfda4798363d2ca932afc6e6eba910aa656a36836b6ce9ccd955ef85fe6cf23ee90b38bf1f86e1ebea7d250bf75b1b570b312e69a1b23a56272db0d9e5f15c6b3395cbf43e4289d0475d7f48670807bacaf47043e760da3a59f471ba4d567635e3695b79092ee35d533aacecbe158eb44b3c6b6f3421d2d78d9d9e92acf579643f30da887cea436f2a51deedadbf11588a8949d966d7)
(pk 8 26 0x7436767aad2cb746e227541b5a8eb3578af56e29f12a9d5f83c521044d5c178b523aee888a6cca3ab6b18a2957508b5bacf1ff476b713ac542bd0fafc5941514ab6a67e483b6faa208750bb5c0c29451f83a5246cade4c57d6475788b74ff67d541b599f474e8d63a2bd59be0f249d87e8a5792a1d2859cb6750ffe4a3f10239d1d3a754945ac906c3fb5c52f7191d66987cbca3d03892cb753e7ba8e03d1ed701b165a95acc35a975b7))
(br 278
(pk 7 20 0xa4361fb23a8ea6cd9d1277495925f8d96283a3f55a7c1fba35d6888a6d75b9477b812624a6a9d4f75783c36a398c6e61f59a436b953d64757074d6936e8354a8d84e95f28e5a326129509260956b60b5ade864178b33f0d8425e9513d0354d782edc454ab6aee0b5bc9383aa252750fd8525b5c6b76fd)
(pk 9 32 0x2bc48dd1d3a45962aba94e8b5d292c4accff6d591d53aa831b80fd5d4ba52a558f6b4335f41db5c22eeb239bc88312ed512db8a3d2b5ae1d2ad1fa53e0f2ad98dcf55653107a7241d0b22ff3aa7fb5a4a45b3536487ebe9d9c6cc533e557a0f85c575f9bb0333dee4498db23afacab5cbf40fa5ba9f14d1ca3bdd676e2b88fc4a96476ea06768f5aea3b8905fe377b52167fc8d766748797e67bdc47b59d8fc0814d4ea99d6e572cc7e81b6af87e25922d599a19ad70797e7bb23ba8ea75b0cb6c8e5931a21f67ade9583bb0da4c55aa437dd2eb1bb0c5a8bb4b6596476eb59d39e22b0f17fb54f8aef789077dad6be0b25b8969b5a841cf4b467f4a4a59b5d7d0ae61b5c4afa591add595bac2a83367b23b6a29c6c74dafcaade2927dcb2da89d867ac6c854da45275cfb9128e3a521118251de8eb6f25161b4831a90a3765c32d9470176ac8eb5f24391c6bdd3a73c76adc65acb62453ca8575b6151b5d7d14878457ce7c0aca5eedadbf19f125b54a5676b5cf2fd024addccb683893a52ac9ed947b5be4ea81874de4e71054db59f433eab968c3f42c8e44cacbc90da48774576ed98d7ca83cf75ae1b)))))))
(br 226
(pk 9 29 0x1ae896cf755a8ce6d6ba310b2b89ca24b6b37546dca46526a3074f755adf496f66052cedf5bd1118d0789c5a351928eb6042d8b77546168c5e8b716867b594956b01462575ae08db96e2ddaaf248959686938c61db5ca7a4f4319685ad6caab462d82d4af2fd05a421b12176b58e809eb892a26e8b243f40d6fba5159b6d16acd3eb5ce6c1e8c464ae16b25f46b1d15d48a5d4fd4ac1673874a7a44eef2fa736bca05b588fb5f4a8bd6ee0bab17d960ea568373b75ac9527eac1b540cc2922e9647b345b5ac45791cd4f5c287c5a171f679a192ada836e63a57074348aa2b6ac92559e07cd0ea8a60cbecfc841d4b7b82af75dd92d6819d4bf5bab40a0d9fa834999d953e7bbd14d9c106ad6ec1f8d63707b6aaf4192a5f87e0da0a95f566752abf4599f39ad876b5924ecd0f741e271e407adaa83612948cf4806311fb3e4fc13a5ee29af168e9d25b598b34716c099eecf73a49c7baf22d3ac799e2d0247947cf77abe6e96e7b874162bf4d55082593a25b9196e295907fd9db562ccf8d78669d18b264172c523797e9f37ca3e7b9d2be9169ee5e60837daeecdf3b4b43635bd13)
(br 234
(br 141
(pk 7 21 0x462ca02aabe87e90d29038f465956652d619e93a49d18beddca25b59a85f60d9e99b5735ef99d5add17bd41e3561193d0b2dace8c520f6b8a4f46ab317a8dd761836cf2cb751ec25be276115f49667ca2e94ac1b618d45aa1192f2dd0b3583898a40fd2c2f50b13ad7193a4b46b5b3b5981bbab5d64536d5f)
(pk 9 33 0x5fb5c0504c3ee69d632b23550a886b6a55ba9455cbf0fc4495e7d6bb8b0b9a32df011e5fa1433efd739671b28db41b147471e41cb15d087e73db46b2728bd1462591ad044cb6af836d71612d06243f512916be8369590455c1736a63764b99aca56d5b808361ff397ec328877b9bcd91c836d72a6f2ab07ad7518096b8d13a88b46295bf4525b44c19db7214c64a8f26f2be8d7ce9f734a56baac5e61d7947e2a32f89c5344580ec32931d514b3aacb60455ad9922a1e95abf4b74958be9d75ce7523741b59646e994f83dd2929cdbd5555b1e035ad4af2262be853576d54764d08a6d76116439bb57662d37464ce0f4b1a8589caeb5c5a19515ae5105b478961e79483774c306d0a3f47e5127e9288396deacc22775ad64a3560e347a6741b541e595987e4b38d1333454b6ab28a547a6a04f58641d5695b5afa5b4b5bdba5594cf8fd4b832af249703224a70906f4738b1bce7cf2265674c625b22a5ab792a5b76a29c6c6b0d8e8d63f59c19080b6182a5188fdc3f54dae9589c1e2d2db0d660db3dbaf7))
(br 242
(pk 9 25 0xd4ad6d1456c6acba6736e68d7ea276189d221a4613388b2b83ac99436acee7ba2a2728f06af2c8b22dce0da95f52b2d8b5eba457519658604b89bb471685af4f7aa19c2de96d66e61dd4acdb80752892f2234584524ea31bcf70b1696ed700e59a3a95b5267a95afa2fd08d5865b761fa28f6eb20db7446b6a94989dd20a78966590f54b38a9c64cddbe8f79d0f43a359c1635c7b7c674aaaa3f47443da38787b466a32f48d70cb7519683a0e96b7a856cec14d4896a4eaaeaf5bd064aa06c92fd91c1b1d222aed607acd92818756d5e43f16dfa296ebdc1d9d14bb5f026e912c8e2844ea5d2d6b34abc2266267133e35acd17657357d169d32615e842dd370f9420914a271b074a4521b73a4ac9076065f9067561f947297e812593adb48319b895b595ba9d64706c10adec92545af707556cab6b9a7bb0aa856f254de6561d345d95ad2540d7d2c9479d024835f85b256f1ac7e5e4e6cea2957375ee443ef2a58db0a06736a39ee93074fd9c1)
(br 250
(br 176
(pk 8 23 0xf2949586cfbb99dd3c3ec557558fdc48bb1b5773987d669d667d5a3dac359bb8ee87e2b9ad796d40b530ccab0fe0607fbacf4c4156ae1ff5fa67452bf0cfb5dea2764761a08fdd032bf4bdc9287397bad68663bed5cabd570f804fdd7d1e461f7528e187cd712f525774f70fceabe8dedf8087746ff483d1c4968ea4521eef374f67420e8ed63cbe5bf561ad49d49567adeae79b55af2735f14daefd)
(br 113
(pk 7 17 0x173e7a9629b7518d2743947c3149389f06fa56c1ab251964c8a43c290db76cc7eaa9d22c13a109d793fc274a8a47e678ec128889a3acfa41b0fcb36b9d722b2d027473d6196d663f706d9e9d4ac5af7)
(br 185
(pk 6 14 0x550853ea97a69cb1bc04be87adcab13aa8b61121c22d00978a44f43043ab5aacae0f666e96dd912c8edd34ecd2b1e584ec265e6d7388de76f50159)
(br 221
(pk 9 27 0xab0f47414acf43f1572176b5acc3f4f75325068cdd5ab93a6b0ac3809e869eed35990a9d0fce78a6b496172acb2b74e8ae836b147ab4287e35ef95725bfb1b2ae840e6b2d1acc3e95b898b2be27d649511bec1b67b74be2d2d8781ad62dd059ba3956754adccd6ae5f6364aade2d97cf684e92d3332d715dad42b72fb1b16b3d792d7389040a94ac3f1dec56b009af7c0ecf0f636b78576b2d14d08d6bf150c65a0ddd23ea49f0bc31ac8d463a5ac1aa585452de5ce297b9d2d0d66c6e09bab3a13a6d7aa095f6a16e87ef4afbb416f4e183a595b1dab76b5e43bdacaeb77a6e8b41de93dc4e0ad3e35e11adeb1b82ee085d3e90b293d03d9877aaae484a56f2277416b27b93f66c6e08dd6b5e4b329a10b61d01637d27a2d967779c336cf4aceaa33f45aa1647215bb47b5e582310bd25ab5ca54609d14856611804be775ba7e88b42d270b5661b1a1bd33d6468521a14eb7b1b1fb9a1b3e099ec5374b4ae02b33dc1bce2948e298259858fdd05d38d8d6cf73cac529f2559ebc85a536b93e2c8b1333328eb30f67)
(br 239
(pk 8 28 0x5af9e0252e7569053ad72f24fa0d871121d64f4b5f74b5efa29169792c9e8b6d77ee06c5b027a0587591e56a256565ae3e82c07cf2903b5b9d57d27a6a14b5d09d82dda7aeeb30fdb5d6606d49dcec5bdd1396ba0d646b552c968d6f57c0a40abd53baac6bcf2acef7a591a1485c487e958ae15d492baadd4b5bcab02188ae3f22636c8489011bd6f50e366e8588cb40b52f73b1aece08bef490549ba6a4af1b25634be94e99d2f70a68dae290f149aecf149f168345ba42d131bc6bc34848959258ee0d6f2559e7a160b2d82145484cee8e37a42c36b9470f3a40da9b367)
(pk 8 32 0x7335adb4fa4ec73aca91acf72d3a7087e297ac3599d420a6685b263387d48381575ceb5ae42812b79a1b23b9e24791396d863f716afa03688396bada473f5066b34eb7a89c79359125a41c36eb4cbe86fa48974878dd2bd1d066b5ce6cf7078f2272db0c5ac8ebed0870f9ad85d7214eb5ae686c8eb356f678f2e738d09461e3f71396d862d5f57927e560a608b5acc313b4dc5467b9496c90f9ee5a29a3d24b2957078d329890787e3f72bafab216d57d21c2d557a613d0b078f22f3189d862da10a6896ed79082d7e9cc366ed53768b0c2d592f255c9254ecc6ca684536badfdaef))))))
(br 266
(br 100
(br 18
(pk 8 20 0x70b0ef15c3a7d44581d7ded55f48d7ba1941c2a74cac51f1f7293d6eb3e4c512d876799f56f6ee98820e59a3947aa5e542c2a0846b522fd0aa4aab2096d86593d35abc842ca90f0cfe9a2272d9e9d9792cafabe7499f44b6591ba05a3aac84e9571ae84535651d9f2b0148352590fe7c521e3404f4b6c3dd7690b5bcdde90786679e3f7072151ad12b3674cf6863aeaca3b3d791af6a0bdd27ac2ac6d6d3add750b3d57470491)
(br 38
(pk 7 19 0x2d739ad75feda3e19de0c5565e49f43bd4ec6b5f5a61176afb0c0f5a115e4cf77a251c1f08236b9d55a5e4b2c32b93b6a32a97a1d6da9eb0ccd95cd74728e1d9f73b06d7d1608ad9eb0cb2770633cb6ab3bf49dab6ab41c6f0788e508ac8b64ec3148b1a042951d290b5a7c3f6367b9d57d2b96d07164ac1)
(br 80
(pk 6 17 0xa3814a396c4a174998fb9ad4913ba4864a3a6428252bf375791487892a95716fb40ba3bdcdd42a2951b5ca3ad75f)
(br 24
(pk 6 21 0xe6e8bf47ed33e89cb6c3257d235c12267625afb5eab7b9aa149b4c1c7ee6f267d2d0d7122c168553e0f14dae16bdc826b2f8b53b250fc822d75)
(br 182
(pk 3 4 0xc8f12522de9)
(br 10
(pk 7 23 0x67e2151a4268648439470ace9576b025b5115ba90aafa6ea428da4427ada90aa083e36766783afa832b127ba436a255e42adaafb421471d41072bb8c84b451d4692eeb9575d04eab7a74854441d7d5e4116b5f17c28eb6a2d65ff486abc4e35968a4edc56d568cac83a854ae17dadef68a43c22b52cf40d8da5642a3692f8b4bccf8eaf7)
(pk 9 29 0x5344f586195b0b41376adb53b5d4a3be9cd7d3e7b83c05d1d04bfcd567b94f481d0b3dcb674415206e550b1ab817cd254e9641b2fb9e436b6a4aade42aaf3a87146572fb5af23d39859797aabc1e7abe7b8157d126dc5f7517d2ae29f5bdb5aaed2822d0ebdd22d6114a94792910a060e28ed6dde94f83cf74e88667df46b3acbe0ec376a7c1e7bb090da21a757d168da0b1ef6b0cbee25b5f45acf4f83cf75e4225742a35a8ebf02921da9136f7717c239e679d6c312615b37e09daeab79122c237d074f83cf72bc43e0b76149dace4865b6b4746d7c87e42a51d5c6bbe9d42d0d484ae7695ddcbe359ddd24556108457d2c9d874345add9f3dcdf49542436a3697d10f883485af74884f7149bfcd1b40a76ab084a3ba9ba5a42abed8a7064ccc1b5b80be52d9e596196d10f89652d7babe9d444bb84276298229df6105affef21054d1d7d1bbb44510f9d46bdd3dced0a74878a42cec3acf35b0d10fafa4abd55e750e44af2c3686174c2ea107498c949d6750ebdd224486db55f5acec522cde459c6c86d4f9ee0f369)))))))
(br 80
(pk 7 26 0x72ac8f476eafa0f2c8a2b202ca82e75b44e315b6ab7ea58d87e3a5eebe29a11acb41b28daef54ad6d636b20dafa7a826d96198721748096db500f2169c4e79152d0a6257d0f0d61b1644dbcf71d39ba865521629b1b4ad927bd1d865b678b4ed0badea12fcf41b57)
(br 102
(pk 8 23 0x128ea7212a704e99f3b195ad646b1faa8a62a6a2829f6287e53d276aa59e1b49f105ad5642c52433a8f015ae7743e1dcce1faad6bb86d90af2dab757d22767a372d91091b55aa6299064251fec045b151dc775295376de0131235b3eb6a76022c068589dd395422daa5502c31656cecf5b55bc9507ed1e9652b50b23b1b739797d8b43f40c3c52f705a422d5fc6eda979636a9a569d739d48daaa066723ee21ad7079ee1b)
(pk 8 38 0x196d735afb741c950b73499987d05ceab7552c6d6f5b52b591c46e8ab995c1e315ba9b652b2542d06b7a36042e6ab25723a4af87d92e94eb6a7b9ba5a16818df5e744396f58dc8ad8a6be9078bebde17a3b09ea3d56da9dbe1f4af3d426365594b5a56a116ba59e7b8ae8da4a9d6d73ee2d73a987d6d6471fb915a562d5f68e67bddba647c96d542abb3312c4cceb89636227fa0c9552beaf216489ab5ba7c1eb5f74f72bc0cbf2b4dd8f2fbd0db52fd7d39b4acaea15ae2d67ba47e15e44c7a7c1eb74b2fc0d858deeadf88673656e7948bcbdd7d17967dae2d7e90eda82fcb6faad543fe96479d1ae84a3afc5a988d607e3547098b6bfba74e79125a4494b9b0b458a6d704bcf8959b08b4b743fe99d1bad6bc97e530165b59f49db9e24f542887cbc9d51e186cdaf750357b883d6b9ee1b))))
(br 10
(br 96
(pk 4 8 0x14b9c8556fce6d91c1b6e979)
(br 278
(pk 8 25 0x52cf1af74b2822d39ca435c4acd2695adcbf07b8ba7741c6bcf0a62564336d78d844eed1d06c9494bf2541e9f0b2d1ddba7486bb7cd8055ce95f1bbd25a218b21e29ab3b70abf41f19e412cd596b30fc4b23a0620b5ee83b7d3759e83072fd6ed3712542d3e0f56968c6dac79024681ce949ee8a6ac74b5afa833d82636571a0776fd1fadd0d1689c79739d604a5661f64721b59f43cfa03eea449ba7a5e5fa4aab5babcae27615293b2cd59191eaecc89290f165562ced753d4a5d7a13272a3426d62d2fa096cbf2badc4e162ddac2d29b157d1965e93779ce7c8e0e94a42574336d4bc86c592964a4aab73dbf166cc37751e40ca0b29a186dad2555a8ec8ee6c1f6d004656ea59e29e716acd92819d6d737457528930facd6d542e72fc7957b23b25033a91)
(pk 9 43 0x1ba3ac0436d75b45289e9578a7985744a90f28e2d6f41b36c91683b9e3cadf8ab0ba3a7410b25cc432bb599245b50a3e4abaad1b2ad0662d39b5bf10db564a757d92947155ccd0f7555cdc59eb690dae681275bae686448a32b20e1692c48b52b227a459b5c4308dbf14a2128f928664166d7d224a5e86e6db5147575e452ab2b92ac951b3cb61e3756bd1c6eb7a0d0cc95042dab244579eaf4ad6e2d9f37677141d077990daebb950256b8583d3e5aee6d7d64a7435e4729768b41e2761a57d25331591c0943364d997e029c4abd5293b72a4b2d3a59b509795bc0921b41edd5ae1b04420296b73b656373ace6caee7893b73dcaa84bf06d7d336d62d316d7750e7bab349504ecee66c2cab90a0d6eebb956b818574e9d28ad25768c368d5bc4925a16152f8b5bab68a41d319d66e964ebc6d8475c11b95d420b2d9dec2323ca4c85517690e617de461f3ad6ec7dd3128f5c5f6141568583bae573ad91f3c92a93b1d7561bed625ac7a19d28ad666c36a4a59508b5bb3e0ca2b495baa259b5d7d1ea4a5f9d59edd3b3ba065f2d878a56ba74951b8f28195ce96b15fb640850ab1b1af6a35dbf2d7751ad7922fd)))
(br 100
(br 18
(pk 8 24 0x6b075e1b0b3c792db9aa22e7caeb34ef0241b0dd64793adf0fa931b77120f5585735aac1e833509f796d4eba3e155f4a3ba08ae2482d632bef49dbaeaf139e9652561550af954836b2d1ae561ba9f4ee3712dab3d6f2f9a18b47eebc8d603e18eeb6be94a56dd55f48beada21fbd09bab27a124952b83b58f5496d5637b4449489c1e83ba195c4ec49484e5adde91acae6f14d787ef42928a6ac522d734796159a820eebade42a92a7579908e930fd1ca51237ade0038dd1d4b77ae51f3dda46b44acd9d28fb522545865b2c99f47ee1d418ddcd56cf5f4be093431e404ba91)
(br 176
(pk 8 28 0xef4c487e436b6aebae1f028865fa7c51ceb2fe253e1fa9484f75f40eeebaeca16b7a3e0510d70fc43e0f3b46b1d226429f07ade15912e6419ad48a6ac775ff58a43f76b28f2be4dce60fb5c5bf5ae5fa3a420f5f4a39fbaf224b12e66b1ad795ae35accb0513d41b0fd1ceb50b29a1b2397e24cfb5d7d5bd86c6004a9a3c4afa1c375d6d60f4998cf76360e22b04baeb87ccfab7816ed0103e192556a2af3f713f48e55ae843d6bda86ec49659e7589e8e9d436859b12a10772b47558297d42a29b5cda42975b23a84c3e81b1b4e87eb35da51b443153e921b495b7e1bc956f2a8246fa967d3dd7d2fd5c5279147575aeed0797dcd75)
(br 182
(pk 3 5 0xb695b23837d259)
(pk 9 25 0xa5bb471683c01f28b82f569a8c1e2d76947c36e9bab6272cdb4a39e874d1ceb52c2771228f6d0f55b3c79612ad65869d892d8713ad67ee115d1cb4b6cacc285489dd5f4a38a3a97c3e42a67b3bb41e77129d20d597ee7ee2d4ad7d6edbf3284e13a916cf2ca56ed07b4c825a76dd5f40e6b5bcfa4b5b57d5f147521747094791068e83527b9067c1f1201a161514e362d4ac0fda67df5ba35af9865b3ba567add0f4c4eb3d91cbe5b26cb3123159d38dafae54a3cac89dd31b5e40f5ac2aa1352aca3a99307c710b3ad467ba0dca9071b07bb54a56cf28e35e91382dda37b4cbca870c41e95b1aefa6796d05ba7ad36154fa84f72d77807243068e522d5565e90b77416f4835e14c1c241b72564e4159322915d5a322d3d1396fb5214114cfa58a43c02d12cb0ca52d046b7a10d2ace0e9ea4a3af74aaae453fcbf14a540a290853edabb87b12f71a070f60a915d797c3e55f6921572a3ba1074fddbe1a95944a4edadba619697c35f6a4201d48b4862a9f079bb7d3a84d8b5f9ee734a91252ae16bd14b7786d1af6b5444a56522da38a2d7ba4bbe8d6cf084e576a74a546b9282d7e7487822a94ae8ea19f147896f26d5ee14b5afa5e55ddee1f))))
(br 102
(pk 8 27 0x2146665b0716a08ded3042736c8edaafb475bc950fd3a3f76783b85b2e8ea328ecf74c16b1aefa2973633e26749d0e0d29b5c2d8356505ad3ab5f0a87e74b2390e423ba8c040ddd514e8fdd6bba58795b52556f07ed14b1b5bdca99f4f4ec5aa15b458b2e90989ddb25e47eea116b238782aa0e3691d6663cb9a61f895b44e048cda92f27695a84f42fa44d4cb6371b509d84d051555ba56f3ac95236cfdd33ca5cd8a47fce1ad48850dfa3f36b012a72107ee8a9a27779c8b65d20e16e69f9d3997c8ad3e0f54d0a8a9b5f6c8098f3c56b54c0504ea4aeedbf03dda9f7daac4e529d5bd94950b3adae3d0e757914b9b14a747e447174d1dee3b52173842ed275236a9a060433a47dcce2183cf75ae1b)
(br 80
(pk 7 20 0x10776ae7d865b5bc2cbf0fcd63f7107a586d33b013d07e4715cd61fe78ae0f3fd5ea16476787ebeaf230fa4d6a10fdbabe8a6d715d6cf6422d75964ade16c32d8083afbda4495d91cbcbdc7bad72d06cdd75)
(br 120
(pk 6 26 0x57e716b4c887a59e2d1e56f72a75496a805cabb508eabc9672b0e902b27b64eb54e9b71b4adee5728a642835f5ad03479ce5b512fc2682cf44eeabdc41eb5cf7)
(pk 9 38 0x82ea5e4ecbe90c448ae049d65b16aced722b1ebed1c39bb5d79112a7b4bd0c59084b5dd90aa56aba98247917eb9bc97910d8479615013669a1987dca8b58da856d43685f75455ccbcaaf74aa892a7bad61d7619d6b7713ae636d67773715ae75812aec2af55e7acfa6740961361aad4d050b9eeaedda3a88b51ec3d391c37ea9332554a45c8a76b337c3ef43221169419a3d0b8b4e6d0cd6ba764a554faba95bceb679a181221adfbb490a8ddcaa45c44912d6cf595fc8556fc62b6fd59cdafa22bb5df0f9ee5af666b6a56c8e2d1afa459a219dc56d42273d91c6f475584cecf4bc964eb920358d729ea7473d21b4e6cea325e6ab99dcece9ab5718adf0f835ac8892aae9364be1fc55f45ab6a852b6472fa55d9b2774f73a6d7b87c0b6a92b9eaf05ae20f5533ea3d6ba87ce6d857f4af3c57c8eab50d1cb2c2ab34ecf4bc9fb82cc7aaf74f72bc0c35df57e2fae71e3cb3dd2f4356b6a7bb8a7c1ef87d666866b5c7e02facc79dc8da8eb7e82c366beeeadcf71794955362a9323b9b551cd92aadd5b68f3a28ef70fcbcdae51d7e2d4c417d7d76c8c8fdd6ee767ba82aa9d316ac5fdafa56b897d2534722438b4ab6f2090c11696ceee7475b92aaf769bc91391dcaafaae93443e0f10d42abcf14e1528e52bc97e53)))))))))))))))))))
(br 182
(br 161
(br 94
(br 122
(pk 6 20 0x2543b9e0e66cee76ee131184a76225eb333d6553588695ea8f5ac878dd2e2fc18456c97195e607abbf4c5a3)
(pk 9 28 0x4ecf123e17aea8dcf73ae84bf4aacd87e87cb92eff62d1d9f776c839cd97ccd89cff7cafe973b58a4c346f4651b986c51e5e0c67550fd2e598f19c6739fc8bc357f3dd1b68e0e67d53b849453b361b974cfc5d66c500d066ae479bf47ed90fedc2f6f81e57cf33167db82be2d5139feb68760cc1b625bc192e67dbbdccf933175566c831f81e1b5e41bbdc0f833af8a951ee4539852aaa4b8784c1ccd9541e931d217cc47e94754b276a24bdb94750c52449555a06b10cd89e5d62f5c188af7cf759b3813453db4a37319498360541adc443a4a9fab1b7e2c8e45e07ca1b7c0a67fca3112b44521f759a4cb61c9df640ad2e50edc4ac1e28cf271d8ebb56d2fa8bd58541d84f7958593b0f4ad988683eea25b419cedccf4a85fcf5b84c1f73f5ee16f0d9ee8b7f6e6f3f164247cf19d15d1c8551d0c8dadfaccd0b963066b696ee6cf90da4ccf1f888677e8fddf07b267e27ece2f0714a29ced6e6ee49dd1b4ae1f9fae69a1baca3b3c9fb38dd2633b434adcd0369fa86f71fab62dbee3b8dccff907098366540a19e5e0d461f91b5892ac912b551e9a01b9f84cec3cae7f81556c5075fcb21d136a8fd770f77eb9c1edd1f7d))
(br 184
(pk 8 23 0x3b4fdd81f1601839eb467ad13b8a196a936213b19d1feb6e0738b80c214362c69bfd91b6037384a5e1ee8f621611bc855bd262fa450c268f8305e141ef262cbe5bbb81f6ebae8f325120e7d647632dd7f425765ce1a833c8032c8c84a224930a3c3aecf7068b37d34df9328eee83515d0c5b70bc4aabb67b8039f498f2a995d624d0686cbe77614122aaf8be773f765440d8d27eb28f4f8ef0a7774f69556e7b801db8b4484dda8f2d1ceece7840f325f22aee9f5b8c2bb5bc39ba29c7a0cb7479b83a0e095b)
(br 106
(pk 0 0 0x0)
(br 115
(pk 9 30 0x162a44e95806e75422e81a5c158a63705248fd2feeddc5d5a21e7d1d620557dc0306f470b3b89de86e658cf84ebc8154bd173ae98826d0c672d2d865ee099fb9d995bf4b145625dbe57a38b434b6768331fb9a1a56819eeff0fc9502634df7f86f066f8fc42ace2d00c54e5d2a456b325efe58f333600b8a1a26f96f82b16acea8a6b4f79f962e65981c89d57acecb684abb9915895ad9f8dcad7b9479f1480abfba847900f174acdfc2a7f836dabe96cf77e871ee135fd7ddcc8ac6cbe59e672543f8f0881a1625138a3be64f5af2f95fc8366c4ae9d48fdc05d17168944c524abb1fbcc7eba43306f71fa54d2b5a14bf58a09cff3c1799ece1a833f4f7523f17d9fb4315309cfe564ba2b0cf22b4f88ccf8a2bafee7be7b89d539c678d52d38a6cd6d3dcb2761c3dc252623ae91c7ecf5258d51fb9a195656c940c8ae3d9561)
(pk 9 30 0x17ca23bbe519df4e9592af5a3f3ea629b100d85146a56f65a989d6d50acd47f176152b0711acc4584340333ca52b14c6f1384a57119f626e64aa8c1d66c201f5cbc9f968a5ee5898a4aaae7ec207cb9fe54c7475c454e79074747897a9ac56cf77633f4ec50b67e970fcb683be84bbac7a925481f0715e7c9f131d79fcb9d76879e6fbb9bf2b27e5e4bc1a3ea63ad214189c6553f2f47d88951a62df47a86acca4eb0dfae83a9b995d9f8516ac8aa9ffac34d0d8bba52b1539fcb84cbec7862eb33f1fba7412e15f69374954c877d7cf3aed0d2b2c52b891696c6fa951d269d0d1fb8b4d0d12bc8e9eec3ba7658520c02b2e4546c227513dc255eeec765e6156c41a93cf5c7b9642ea9158a7a43f737ca67e030d145dcd93f3b3baeb9582345dea0ec21a76253a4edba50cc2cac79765a18165b7668b9de2e3a4b6a24ab170716c9c85a9aab98061a7ba6228ba49f94913b6ebb214d1d3a49014eeaaaefeb0ae2e73611f925432aa0f3b1397ca3917cb2a2565633cf947075b0753ea3ad28e229fdf73172bdf6a79e2b91233d25afd2c5553451abac40ea54eb87ab584f79f8ce9a486fa1b)))))
(br 159
(br 143
(pk 7 20 0x12c3658d4c6f549bb5446fc4f9e0b31e3c362669fba5da0f47ac474ca9d7c281b47eda3133ccf161c2775d440962e1a773e43f118f23f0ab300ac7cc63717cb36d1f6698551639430e04a460c9f84e44355344e7ac91e143e76db7c595c1c6a596391e27fd70f734b17b95d6f0b63b6c882d2c1dba12bedbe4902b1cb223a663026382cef0de1)
(br 152
(pk 7 23 0x13fcadc2ccb9d3a50dd212afe9f1deeea32e1d1d2ec9a975cd23e2569cb33e3c4ff9ce7967b95d2b75cc6a2c70d8739ae78725a7d1e90fa31495d93b8d1cd16638914363a5d91dfdcb531e43ed33f7d4b7dd14327fd959)
(br 173
(pk 8 19 0xb7736dc1e326348566d39637e3a42f3d44386fd3f0949f71126b9c74db0eb1c531331d7378accc65722ac6741eb70d8449c6dcb06e3d1884eb73f44573b8556072c52ecccd9c545ba37ecfec9cf8e635199f3e7703db9fa61556adae6874889fedf686ff0a277673497ba3be2e831b95dda0ecfb23b3cc28d52b7398ea6ab1ddd44863e656c4e7b73173ad9866ead8b874ea1fab5858f59)
(br 179
(pk 8 24 0x1840fdb37f126aa9a3e930fa57cf01f90bd426c0acb5b52158f3acce7378bab5734e70262eb35b46f2d446e6ac86a5e0973130acd8c4cce625269fa8c58527d2d4ee9f062054acea9717b1cb3a6113859725f6c9f9a78fce69894e73798530ae21eb1b31a6baee4ba68eb2667baac9a849365d318de12a7724c2b6eb4dbb7258b3a6b38f13f5927fa65d47adcb38c73107f7db4ccfd2cadaa9ac4eba6c5ccfab763c7cb79667c6325cd73cd371638176479f39f440d956b0a974ebbe616a2df484ee9fed)
(pk 9 26 0x3e4bebadf741da9ade19591fabc9b6d0c7e8649ae928693963736eddf31f058e6bf85adfcd056be84a7347e999d3aeec9b2cdd8f64e1402748ef0a277eadccaa3ec457cf12dcd64fd49b7d8a7badecf32a07d1d6eea569cddf0b2742c756f67a8cebdbb9aac79074161d3fd46b73f4d6c407e299540d855baa6c93dd567eba92d340e99f5cfce67333c76456e7e6f5179ab4e580f8f02599db8fddf28c2b32a2c84acf286ed5bc358faaeb4ad3791feb25809be384e4b761aacb3ca3fdadcdfc75fddce64d164b53f5159d44fcc6e1e164d57939e150d77df26f964a1b6d853227fd773adf530eabfcfc66943268e8fd9d065644e4d0477eb1d85b1748159d77c9974db9cc644d63bf5cee95b8941de387864dcc7db0eb4d3eb14e84ab774a3d9534d6f260eb98350f4544b6c769a9d31dfa4fdd74eb6c11f1d7908abacfea6ed18efd275b875ad94ea3d6edb737499073d91a9de759db9f0ae7875d659fbe6154d1fb3a0ad7f74adddc3aa75bb85b6cb8c71d9c5d513bac28ddd2f9356f96eee2749e1)))))
(br 163
(br 94
(pk 9 27 0xc24fc13abda933185f018b1da162767aceab7cc6377b82dfa738320eac7b9c4ae9a9519c756e0d8f0673d6f2e2cf0be4e72e6eac80974eccf4d3763c5f130752e8fec9bf6e6ec4913b8eeaae2d340c3a8f11871f2672b87e66d421b6e1d57b4ce61a13e23dd2a39cfc91c6e01836d375cb2be7f759ae7e2af5965519573d568f254ce930d388106fb4a38f71d770952bf6871568f615f13f4cc68b2ee62870bd10a4cf715c361fd9823b3ddad341984d1e6fc193f67af9ee51cb25e7726cb864337ebe26fdb8baaeab17fb7674187e772540d8ca6844745f8f04c07a3ef9dc9a5f0fe5d7915cfd2c838748acb720dfa933b92a1d0797730af47ed46d2211343a669ee32868b54d7f769ee1b4fcb68063c910fefb8b20ee7adccf8f2699ece479ee04c36637ede5caaae47c1955cd3f41a5c041cae0737499deac1355110b7e8f72bbfa22eb9fa19598e86caa90be8fed599c564ce0b1d33ccbe4c958b091499da04261a7dab8068c577738a7f2e55737ea0f0a7126aa954751e892d)
(br 152
(pk 6 14 0xf74de77b95c8579a0eeb98bc847ef4a24fd16634787594a1bd4bb5327e8ac462b9fa893dcb32e25e8ee6cf89a93dd)
(br 64
(br 122
(pk 6 14 0x24354aa358abf84d2e5e1ac96576512dd02564598327dd9745906d558a7498b10812fb6fa0c8397b3059df681af5f147a06338e82dfaed4181)
(br 186
(pk 9 30 0x5515471f5bb07ed485463741bd0c5f0dade7e3fbcfd2a336feefd04ccd1fdd219fdf703b0ad999f3e5b83cb9631e0427e836329f485e863a336cfb7e077c44fb40566375183683484ce4fc74eeb715e7d2e1973c353eaedd3b194625aa8405217e89f1d8f27f6271286e6e8e0bf2924265d0b59bb5a6b119599809314bc4994e22ae7bd43a76ad49cfd949507ed3f58a76b2ab715b54ed8a419b3cf8b297553f71092399e44134fc253b1b97e0c0e5fb316e1c44bc9f86c0e8f039bbb4cd9fa1d022d4c865590f21328c9c57ced8aefd738aac7acfdbedfcf0b651394236a81f01009bf69db462fac9be1caa641b6e7103aaaae7e77668301ede5ce2ee673b41355079f99cee558b7dbd683ad1c7d6974a86e4ffd72137e7d1e4ba7e9f58b14760d90bda67d68e82ccfc9fd17255420daad8b3c989da2aaf478753e7733df725c48e2479759a4c521a399eb28c542fd038ee29d515cdd3e2873dfa59042f6efabc4cb7972b58b1e7f773adaa1191d65717)
(pk 7 26 0xe23b0d22b7c47d951cffb49f876981b4ffd4ba6f834273f16775b92a1bc9433e7ee687eaf257b566913f4079f85a8606889749501629dc77747656e22764767eab1437e9dccf2e5b839fb3e5b809faa15b45a5a62213190b4bb9a95ac4bab36249738ab43868121fd989f4bac59b8f)))
(br 84
(pk 9 26 0x9f6f8dd2e1bf1768388c8fb302974237e8349717b360d12808df021c02be17acabab81419ddbeb74fa17094edba0d99c1754678f285fa3bc89571e5b21cecce5d0184e2ff3acd0078a640d169f75eb4ca019d8ef831face3897c5b10acd2e645f1ee34085686c063d2e3755aae2a674717c34531d526472aa9222fee3dafb7aabd8a37e654cebe22a352aa76921223a556328e55570e290711ad052ade2490b11b7d0b8122f06fb44c13b703b885fc5d5690adc92caa325526aa315a7c556ad0ea6cc66d42ca57071eab2d34ac99a841c3a85c641b3f4790b57adc239744f9811e2214ca99704c6e97839f9da5f599f6f71b214cdc5ff917e4cae0dd5c3b7c16ee51899210d82dfa7bcae8a92a52df418bc6f3e974d145c8af5b2594094ac4ec51947d509ab357c78140895fb012fd4184d2f85)
(br 184
(pk 7 20 0x1a62c4fc196abe9088ff5222f9e4092e9ea041e24f70fc6e9fbb2e748b96e0939c0b31112c9d93fdd698322cf2356e343602571e45acd75d1f31b0a7e93286d32cb74bb94ad075b78af547be526e737489ea2655574943f36dee0efbc1cec79ed0683a2cc68302404ae01ed0589b0a4a0f85)
(pk 9 33 0xd9156fd06d5c236d7c755a0ef130cf8ed9f1f19262b39fbb69d39b5580cc24330b366f8f71d59a4d06327ad8a3201ed69fac651542e07c1f8866cc434844e939f87b8eb399f3e0d7e83a9f7d92a9359b1525ad316fb8c51a0e053f4076c45474ce66805c55599b4f9faca99f85480fdb855a3a7c3acd92a5f76d0bab467b717e071e1b29f86c8865f1a76b38cf3eb36d986ac66a4a33996f9fa55c94d33c34a1ab45eae5b99eb70baa934799f5a5b93811db7b5ef44b9c55e7d69de1f44e6ffa81f1942e8fe236ea88c0f8cafe7b9756e0a0d0b7e9c5efd31248a7df1a338c189826ab3dd7f095ef0759ccf5f9733db69f1fa4841b1d0cd573acc199b3bb2a90c02bf7d68f1a699791f267303e269727e09b7f6cef6e6d872a89fd78bcba0ef68ca94e89c0d9fa81b24ec76cfb63386c784f84d23aad257bdb6c9aaf5f39268fb71fb2eb3778e9970d83074be89056fe85a4c6419d2a3a2182b553366fa43c4be8f1ab31dff2b7028ad33))))))
(br 160
(br 145
(pk 6 23 0x374451e01b4ceb4ad8eecb9d668746f1381d4ade2b839fadf6e98c461b9ebe90b9a5d14fabb45ddb)
(br 143
(pk 8 30 0xebbb422774ef636d9dd37f68efcc52b4b45195ec853da25074854b6620a8978e6b9e4fceb9d5534b6639eb1257889be660960c65d9c70a1f594cba69f1d93feb9858302596cccff93999e4be387ecc46f4791294f8b48cc73b69a8ba56c5ca187d106ed49793e3ae381ff6cfc2be3aaade756155b4885ebc8de39f6c78ea3a4fcfdc2fd3143739164a63bf4c58186e75c288c9c27e1ea4533ed34b61544adab356212b286fb30e197b49c45c76c179148b0a8eecc3a897388c1c2bbae14c2c792bd303ed8d09d1fcd)
(pk 9 28 0xc7570eb0a1210f476151e07a3c855fc6e39964a96ecab7d06b78de135d1d8945d2f6996f6633c4c3ab78dd95a719255be1bda2feb7520fea079f8355a8c8de54c758fc62e233f28b80ac7c03738278870a0ccfdb65924fd3123ecaeb03b0a955bc2d72ee98bdf7886a5aadc2506bc4892a95c1fa812699d979064fca4883ae85dd31d75d326ef552b331b292ab7812379a18bda63f762e76ec84fc8f13bdd149b8e43f4acefda00d6f1bd4773b1729076e9a66ee2338e716f823b7c6ca756239960e329599b230eaa45bdde381f3fbbbc77ee9eb8b98f2b1d4c89ff5c1cbfe3b7d1e353d5fa9d615115913b32b31f757dcc5efa1d131dc4e7cb84e19e1c6a2275ada2300c65cf8e2769bb31d9e8acbfe9c66823c7df16f9764759add62ed0d12079586acdeaeddb13f0e07972d)))
(br 120
(pk 7 27 0x3b23cb8a3d7d95ea5d254b5460beea4565a76d4d463b4e7468f2d2fadbce2ca3909db6c5172f1d4457b6e9318d54dea932860f0d14c6fc553012629362ab5d940dd28f18a8af6c583586dc9faa72b27546ba0d07edb31752c2632237a9214deb95b62e680eca2f2e88cff41abcfd555692a8f484b5478e13f7634aee926bd5da9351a9)
(br 156
(pk 9 35 0x4b01f8d8aa62d0b837282c7d7bc1e35028104d1605d4a46526224b2f4acc6c27ac1e9616ec8f30a5705d89ee9582d563959a639f9852b8dc929d17aade860f3ef27b9794d14806963959a8f31ba92f6c092caec2b9c6b256f4ccc2a54c294d56686ec8f74d06edb10a3c3f039ca4c399581d8c1f806b7a0ca16154a566373498fa26d9aec0d19d2ddb0b3f26865eef431553f4985e2ba81384766d876e9498dcc9667d458837c5d3458bd03765d2ddf7842aababa5b6af227ad2fed7c615d7ae7647207ca1b7518acd4aca4c6c22576edb7602ca3575c52db0ef7935f6933aae8c976f7cf9621bc4cd354308f4a567531807b2612c489900e9bae749789aba07db6e8c5c28f765346317c2b6df250c6edf3b83935d227f2d7f33a4d252f28f6da7ceeb714cf765095ef55a064d6f8df845fb102d334ad6e640997)
(pk 8 31 0x1cd0ebc7d3ecff1c6f733ecadea9cbab41cba2fcf49874b52527c01f382f0ab894313e3f44ca3e152551e5d2d1bd5a77cf18e770b3a96b0a3d5ae6ac5ee9365b7134eea41de5c5f9e8f2203fa6485970b54dfbd9748de09f39741d1e1d2d0ca69dd21292320c1d5aec778508d2e47bb69f6ccf14bb118e40aa7d217119698d0f710a631c8de9f5bd98aa7d974e786a4ad3070eaf8e7c73f7d48f01f3f1daa0b5573fec67ed019498e48ac3c5bd4461a07ed4d00e5aeb87f485f0ea19db8e718f6140ea41aec37db5b834881)))))))
(br 186
(br 160
(br 155
(br 177
(pk 8 20 0x1bdcd73ab49de00dd6eb8c9bef63d87099ffc3eafe02758eb0eff25c673c1f41d188ef960fe7cb778c564b0a77bc9691c64cf9725c62c288cb57fcd49697ca0cdab9ad856280cd3d68c56778033dfdb3cbc50ce79600f0a4fd6c19950650c01f3bae8c49c4bc51af7dba6f2ffa311632c08fd830cdf7805cdc28fc67f5dcd37e6d1d70a4b6fab99f7ddb667b599e8841af37fe75d21023ed6a352153312e0e9ae7f38cfe67fec4dd83191f92e266b54197877e627f8f70696324cdd86a9f27fe8d62f3a92f064ba0db73689c9f0723f2eb7e781d36cb2ac091)
(pk 9 25 0x1786a17bd812c6ceb21414e830727654b00c3d9dcef0eb6c1def33ce4033520f290a2c7ae0e310725bd8dba3783e7b28c9ecff62eebcb83f0bcba164cf3ceb2144b97688d4398c65d789066e51ed744e9b4ef4fb3141806ec1aa243b9e0e5d58a5baf211ec8c2425f9e0409aacd4093bd9464cd97deb4b30fb7d1223c701f3f3c4e1f875fd0cd9b553589be46836142ef2a0eb16b1ed0a11f351239aef6c239f1771cbce6c84c7eb9062c9081224b89c5d6f6d9ef28f7f683419bde663fd0073681f3bc724da446a5e51266c3e1ec88242204646b2775ecc1bcd9358e422231f9108f6c5cba5e41a6617cda17af9664e11b36115779a30a033b662228c4a18710a277fd064aaad54cda5d3e5fc72ccd4378e7cc4257b0238df5d2dff73499b6d3f94cc5147689c70e4c9d7266e5522ee73362f99bc7272adb67b65351334da11ab639437387cf36d66233287024da0a71cb17735ce8333dd845d67b171f))
(br 161
(br 117
(pk 6 21 0x16267737989c9737288b7eb15217cafe0d7aebeee6feb15f2df0fccacfbfe5bbfa3ae163cb732254eabe25432fd4feacf93f5fe6788a7df2325f0f0eb1e976f96e325f1fcdaad)
(pk 9 26 0x154c5c2d4344bfa3706c1ad2a3b87a7dcea8dc3f03333607cfd2e1e9ddea031a9d4fb3bc6ed34a8c87d070b2f8a1cb86f0d93ea2d3891d51e6b66ffe7e8f4d6f9028dc6b4aaa8d64e35b775c7f81d44bdf6130785f3e2ecb857ebbac64eb96ea29fc5c44222fefc97b78ebcbea117aa7de9eaa3210bddaebb170ddea5cbab7bb8d69b43a7ad47b45fe2b4841c2395536bd27c4c136727fd40daaa7e1326cd3d107bf70bd44dd7f163b97c9b68ade89d31ddea166bbe3b8eb87975bd121f42dfd4f83ea487797b9b3e3d48e97765437f492c6c2f3fb3eecee7a8fab7e29bebe28b77ae890fad317adf1f0393848f8b94247895bdd743696f44b75cec6cef0493f178856a651edf8cb12d60496feaec91216ad6775bcbd8d9df923adf7eebee273b614750497c26f57671467dfee2e28626d1fa204b4c0e5e490b2f92f6f23f124bbaeadcba709d94be6a4bb7ca9bb9bebeab6ea7e6d0ebfd3bf893590da83347c6a77196363b1f4922bd59fd9b53f4b8386b949f66ffe0efe57ae9f48b9dcbe0cf5dbcbb2fe9941235c48584ab78d4fea6d2f136ec72aea9f87e91cfb419a7e9f6d923a45cee9b5855f7da91cf))
(br 143
(pk 9 32 0x4fc8a7fd2aca07dca829c0578e38d404022d0606f1c2d6f1bc85319432579d943ea24f5ccc25cf00bbc47c5cb8cf05f3a43e65957f5fbb95025d726f0a0b30f937eb05b6c031bdf68307b88e57efbeb333e7c8f730e85a0c8cf9dd187c8fa6d277bdba391d73de8a6a128d97ade8f53612e9bebade4a80b3c73be38e50142d909a3ecf1625dcfae4619831bc9767e391006ab1c171f0fa02ae68f9a8de639c98e4677f34e684cd6379db369123a4fe38088d66cf73bd63941a5d856e9de5e0fac7029e3e831bd7ee3d0488ccb9eb37345fa66526d08ce4853d1bf6562f8ec29da64efd6f0188b0619b303b97885b3dd876a7ce42557a3c097344e320244277a47a54778b08853a0c778ce785eeee762eca4cceda74411ca50d9883c69f2f34f9dee701e5e66e5c0f47c581e238444ccaee5984fa07aee72864ccd44da356516e69dccd808dfa6010cb0b9e4e11232ac6a6b11a5c6426d317e381635576788a1e01ca0bc2b7cc7f58ab0f050980926d2caeaf7fc3f9f18b5fb66fdfb805c55566cacf5fb83dd60b67bbbd2cdd87)
(br 179
(pk 9 30 0xb77caab3d8edb7347d5a1d44b0adb9f7c9ad1f0fcea7fa7e5557730e422e79e8f1655051bce6ba2617536a24d76e84b4d8e8f67915b6e72dff4841e4b5b8059084a27662390b568d536e782eb4bfed36facddc69ae9fa4faaa5a3d3f7ab37615c0fe7b7c9f7a32c756a7e3780d58238dd6e0f559febf71ab2b1c5edb3b03ced2155270b7ca2217853b4dccc4d2c8a879ef29f8dc9ff555a42f47b66e677e22e82ddc1e237a90a8f47d3e950a3bfe3dab2f2546f61444238a1a25ff7ca2a1fabf3c468f9858f08f9cf89b1ff03e372fcaab32fa8de8f86fbfb312d49f11cbfc791fcecc055b92a8fdb27cb3ad359d5cd2d57f47f4cec3d2f3f4b519bcf37edc45dc2f389dce26e5abd7346f2e8c8f4a1e79a77f75c44468f37c9567afe37fa91f1f909b6274473a2e2350894cf3c5eef26dfde42bcda91cdfc5ca385192b4cb75c01b9519fd7ab614de518fa88916eb3d5122f516623547aac3534cbc27c5d7b10d4e336a8bb84616ca3ae4de54494347afdc09229ddd613358e4e677923afdc25098e57dc6a917cf2c5d49f914bc89eaca32353786f44865cf2ec4a6d2f47b4c65d8853b13e8d574bf72ebbac45d8f2863788c65a6e7c797)
(pk 8 29 0xab3b73cbfa875cb8b2eb1cf497a22737cab589fa55994d8595736b8efb74ed7f025188c66fbac093b779773431bbe39ea9723418ee5e3789cdf5d0f56a8371555697a89b328f9dcb1daee63b3e5d062f4f8122b643aca83ebbd0947716f78df120e4c8138bae8941808de276ebde2f46204b9a8fd1289cd89377d49b0b138e6bafbf94e69d69f8c556c70eb55e7b6adb0e9cde2ec4c0b3af36bed2d6eee651787ecb4f8b42e319198e8a3d39388baf7ae119dc736f2ef53953766d5bc0944b1f3ccf320b2eb1c46f93d1925eae0cc775d5b211d1e1d02a7df2b7710b7ab3c4c5d277346f01352219e3bfd507443e829c3bfaee6ad51e16bda32ece689910893b1726666d2cdf19b73b71da626c5e3be38e4cdae96e6a5584cee8317bdad)))))
(br 156
(br 114
(br 120
(pk 7 15 0x28b7d2e07bd8699c961a378bcf6ecdb225dc10966b75b14214544ee272bb754462fe8d358df7468d5f25e9a8d2efe995d89c97b6946ce0713869db2990be2a557b4d24a672285e75e518c69e9049fd49f86e1)
(br 90
(pk 8 24 0x412989ad6a1b6b77952f765d25b5de58ad8da6ab2af3803ca270bc1f88d0ec6bfaf53c995431238f2444502a8cd3be44402be77c46f9bdb9eb832fe5734fc5b6671ba0c5ee607b711afa213a0d2ce6465caa50d5ae2cfbb4d264cdfd11f796e6b06817cb6c1e0d760d3b67636e6ad4b17eda2fe9a8cba971aff716fcdd54aae6d6320f7b0a1829420544396a7a8d5b962b2f06bd80fd343d9a274b8eb17c1c5cc5ce5406fe94205628bcf6cc7ae58c8bdbf18dff7b64820ea16980a4cf67a8d33167431a853888714d80a28bc2f1a69fb642f827b4fa115b6ab5f557cadd884629d5ab15834152ef78bf759ec51c5d5a9376ca5cbcf2113d8be1f064180aab2f5d3de5d12bd25dbab1653dbb4b9c8555ee63710d56a997eea1336f2ebe1)
(pk 8 24 0x2dd447ab7222ebadc411373796e96ec4183f503e9962ab3b33adafeb75eaa11941025ba7d1eca07dc482041da6ad8f84c5060857c2bd7a0cc6496dc155898b8bba88dcddb71a7acf5c405fdd42d3fb13103f01b7eddec8667a4c6a84c60e110ce080aa938f9af7ce53b0eec845cc64569bec19a355ba5d2aaddec5f831da8aacef6e9348a328c4a1a85d2030483512f8083946afa96f6d1eb04f7fd2b55e9f4b9dcff07b4dc4be971f104067751771078c96ef6ad31aa80ada4e2dd5fa76d83c9a632b65a8422e08482ba1ba28ba963708b9d7ba22a0a8c19a7fe88ab72701e87cd754692c5e4b4d710dc253)))
(br 204
(br 143
(pk 8 22 0x95a1768255cfd1f1ad6b33036771e0d0852e57b8cb069b8662a74e51d837d73173faef653b3ad27ea7a9fd1bbd66b58ad45c69d66f3ba4b3886d1eab833fa5597e373b8d27eed6d179eb9ee988cb3f1deec9886595255173bddc201036ec9b1e4655e971cb0c48eac6d854eb58a244d01a5fbc26d45e84a1bfa01987cc6824fc68c9b66ecae71a927844fba62acef69e7ee76daa8e1f4fa2bea2b667e7f4694318a706c032210628a95e350e6f30cc89f7bd1d76f)
(pk 8 30 0x1789c75c01c1a355c40ded9550667b3300746558660f2b63d6e9f3d7ca81b3709ffa4fdce1f4ef078ccba58018773b7cedc4ef495536210faa19f85ea2040eebe55d71361b19cc85ee3ea831dffd7a03bd351d84e1c658344ef9315438eb97b78ee2428878c46692547bfed6894c439cee0d17ab259ebb8f4550bf880875b40f8c9310199574a4d884a3ea76831bdfd3afde3a731dd15402d64da26628fab556e739e0e09453e9b6884a120ff7a4a3267393833a5689363ca2dd73836931789d06ab6152cae4de202a0dce7682357a4b41ca0726aacdcb712b067c255db9d95c4f41b19ed07913ba5946eab26a4d2aba3dc821b891e9312ea24d637771a06cf77f4a1b15b6ab0f70d26ff67ef7e1))
(br 120
(pk 7 20 0x5b86a0cf52ca38f3585e8f248393f1abe17dd5cfff578be1af5db0d6be9a519acf6b45fe250b9cbd6baedf0d37ea6f59d56e75e428357a5d2cf46f29a7bc1388956b478af5a359d468ea8ae88f7d3225baebb6c75bb26e11a717b593696f5a3dbe0f39f6d85a6f5317e9007aee54e541d5e75759311af146bdb6174bdf9475b7b887b44a8bfa4fad69a7bd5)
(br 210
(pk 6 17 0x876f9cedfd512a6855ca9954333a8f6c28f62d2c6d2ed6fef8a115e4f79f93f3deccd316b758de2f1ab140924730facd7f72f2ab6d94c756de10eb6b7162accd0cd6ea99eec275335ef)
(br 30
(pk 8 25 0x969aa2ab5554d477f74986b144aaaa8eae436b0aa10775613dadd6f0eba59e9dc19d4d7dcca97effb0869eeb7e5bf8c4fee143f30a8acc290c9b3f2622994732a0cbaf49fcb927fdc824e32335a61a8c4037fd8538a687aea1afb1390daad49add189438f1ef02ca4fffbb9ca2e5d75945c9d6f0246f3dc5eff8cd6149a1a018727eaae7139ee1af67f4e6caea129d88045e52df2756da8fd71914351c64ef6ed3135d89c344bbf97e0323f0a334988a7b5)
(br 234
(pk 9 31 0x15326def0e7a049de758060a0c3e94c2c72873b9dedf59b9f703b59ef357398d1276026da358d289d8c9ebd8d745c91d8da844e54cb736b0491d2c656a9620929ff43cba85142994d66f2cc438dcba557a831ada7452c7fe17bd91fb57d88dcb2c49aab04588f239662b6aabb4912a3d328950f56c5ffaf20cb91e7cf1b7154643a3cf6ca971b9e907ece676e4e0660d880adcec7e5306ed80122ad55efbb108b9ed6ebeee76de7dcea031fd299eeab00d31076f7988d93dcc674d117cbc763f1d9c8dc77c43da1023dca5100e1518923b1b3bc7a62b47d6d3dc5e17bd945e08a23de3625b9b87e7b5b4060bdeadaab3ddd43826edd1f179d9ecfeffd25c183331ba5cef53aea601350c56ad145edb058515aed614380c1e354b8e203fe9394469cbf2316f2031b498c0aae2bdb4e277851daf93454e0b6bfd1a70fb5594bed634aa00c3876036157b286e2964197b79ea2abe5e8f207d8d936929ee77b9aacecb50e589a84dd555a3f533abfbef008f43b6d2ec6c3d0e7b5a8de62ff5884971f4ecf741947280fb873dc032730a6bb7994ec6999f837bd9d97dff51727e5ee2049d61a891ac5ea2e04a313b448698d6edb717fdef29e1)
(pk 8 33 0xfe0d99c1983a4ceb58956e2fee3728bb5b7fae2df0117d05e9eb45cc3e3de3675b9ca18ecc2c199d7423d31585f3dff4eb7782560e09e8dc049c7a6bd738993e45e76379d4648add275a31c2d3015938d143ca615b7918bafef1046e7f77af7aacdf7b2db45d8d9ca8c564e7b956ea13bafae8c43439367e1ad256d556758f64f3f7bc668d6bf144ee4d9dea18bc093ac793b3da8b8effb627bca394a2ec4e7b38ff55c75e13e1fdb2983d711edd98cbc056d67dc4354d56daba46bfdd06b358da849887e7bb09d4eb8903f75612fcf7588d626cf65d1ba4d2e961cbb2abd3bc4adba3e0f3faa9f13dc55b5c18e6dd7ae2bfbc278c4eb9ef0a3ddbcf7a86cb3f6d9348841e56dfbfaaa462fffbcae33547359348d8f47e03)))))))
(br 180
(br 165
(br 177
(pk 9 35 0x4ba6d55829ad328a4f6deb0109921a325ead6e7fdd8aef90769cb57b1d8ef999ed7ca3ed0e41d2cece2ef555fb81517878c7972f947883d8a02a37aced6eaaf700f964578adce1f3d88b839de1f8d43df637e5a9de5a75fba8526dd4b614cead190d0981537688bd0477bae4bd122db38d189fafa5d47dab718e5aab4b999de46fd267bb6ddee2277bc5e05546b756a5dd8ec66cf777a21072441e77a6c779472e428a77e1effd0715c1b79cda90c3beaf1caba1113176d40651c337546687effed40336b3698cb573543989ce3f68ba6651d2d533f55aff87eaadbdd3fb8466cabc36e28f9a24cd36336ffbe4cead10caeab1150bd81d5a555f0f0caf3937ef28e0f57ab4033f43f50aad53134a64526c458e77c19058e55877bcabeb88ac152a9fb532ac3ca3426e9103a0f3402a1d3636f15537fdee2a3ae396391526ef51a881531bb9f)
(br 187
(pk 8 26 0x339a3be283e970e92eef1deca98bb9b5a2b67dd9122bcbb9ae66dd03e77eb93e26f93aa7ecc4a30f4baa7ff1b27e87c0f55f5b9c3de55a6a9de5d662f94252157923ef9da27ad2b5da0f994033be206d01eeefb9d7393b5dcb7714da908dda72d5cd3a9adb607ddb44e551275d5e02ef03ea29f8efc40336d58ae66c1b078084cf6761f945fa2bc6d15f1b1d9b25d4d0e3ae3f79a1ced76fe85a8c03c2944afb74bb8a58f6fd3bdba132663903f264b554da90be54602d5926f602c18f76e4540aee6dd695aa2aaa9b3126df7bfa3364e50fa6957e4a9f39cd076ebfbd731955de57aa95474a29a7ea667cb15ff0ed589adac99cd37deceeca7dd6b312b64c9377946ae2a39a9b073e39b3e06d77efeea2e04bdefe9954fdb6c6d266d534ef557bc1)
(br 217
(pk 9 26 0x1dc85139deaf1dd6a395100c3fe75781503e559df88f9a227d771a96a0f9f38bdc169776fa3cea3507a68ee4e0b590bbae93eaf8a871141e9fdb28d9ca3da3ba88df9c68d3e2c510e3703bbdb81db69f7689faf777631750dcd617644536b4c830180aea3ba127cd4e7770174ef62ddec77b1b9c031c8724e194368d427c70c7a3bf49aee75d9b3ae1b657bc5ae2e3bd8f3693397146cc543ecadd0ceca37bcb8ab4b9987578ec4574ed2772edd038b39cc98e325d4d1b746973b8cb75a7427bc1ede58ecab4a8f3e8f90e23368e1f03bb27c9f77a6607c4fd5c2946a2ce1339f4d13407d33163b6b2dc447736cb113cfa226a714fbde4a239519938bb4ab4675dd99f339c5bafb13d6926d3528dad6a711439f3b0ee7c6684893903e3de7fa4f96e64d47602a1e8942a3964ff6e2e074f8881dda247bf3327eb49cf2c9a338e02addec393b2861675a8a5bfbcd13)
(br 197
(pk 9 28 0x3755b8e115f95f36cb74fd5765066767744b665cdb9b4eb04bfce134fb1c751acc4ef39d8ce7a2efee4fe113d18beeffd073ba180c1de72770ad3079d3339c6b0bb283320cdbfd558b3b3266edfb9bb42223fa3ebd945c8562e937f73dc4802bb705853dafdd267756a279a41734224e971ca84cdab4ef7f761ca30a89116382522eca1c4bff526ecafdd95ba2277f1241287fddcdf7bbfc5f9c3a5c99b0a8caf271c8af960328e57a6d0f81ff79072274852f044d75266453ee860e60899135600d8714891a3bf9f41cb99a42db3dd5a60ff4e7611c8720315eef42b9f49686d15ffa738d8da09f9dcfa8f3bc05ef518a1e51c90a89569671331cc987227214e70e935ba8f9aad198bbc62ebfcee697ee727330d4e865d073ce5d4199dd943ab71cc7449137ee44779cda37b1dabe82dd3da4c27b15ab42e8795)
(pk 8 19 0x778e44542e66457da4c1c5fe20bf96083938cf45a603cfa8cecc12a746ac0edb03c157a8a8439ed11388d69d52c569f13889dea2edf928c1dec73e8e51266dbb5526a127deedce6aa655b73da58b208729f07a0cc9d0c82be7f45baeef6985f77bae9b5cd0b2260bfb9d6b793099c9b1c4ced2f933896168ab48be853ac2d46975bbae249cbb24c4cddea19cd4198e4e686e39433accdb4f7476429dddad37b15e4fa0546fdb6dd6153de58d87d4da75bbceba86c5c4dc732614ef28f1c672e1)))))
(br 163
(br 114
(br 153
(pk 4 9 0xf76f6fcf6da616973a63d467701)
(br 33
(pk 8 23 0x13edb27f7cd64f8ea0c775ee20a76fcc4bdbbb8cb5ee33f3fa8a0723e4dff6a9cab982175def2dc1f46c5776aaa7cf61da980e097f4ec885351c9fc5359d55307fda971d41fdbfb71d4cd01dd15c361c6a94cab4654c36bf815be1d28f14ee0eb8cf87e8fad19ca3b5a25548a334a1b0992bceedd015536ea7dcea93e3a0ecb81be321f00f5e6549232df6d99edc3a33812de539df8a7548d81f883f236abcc1fb8abd14db0e80ffcc52b86c029706dd7e1f13f573d9bee33ee6973bd589f8fceda9bde9739b55897a98c91b572aa2be7)
(pk 8 26 0x1faa69faa81f192aab9955bf1dc6b9fa7c66a684d9fa2b3faabce26a3614e7dc55e6b02a7e29a5c6f8a14cd919a28f15c7ec83ff2ad4c644ff4edf5788beca3c51b9d5eb2a7c52e9f570be9f29a0a5c65be229a4b8147e0749b3eee4f83e6db98cccdb2abbd9c12a7c3f1ba0da77b3a9dc7b7197193a48904f6a98c73e134bee8679edf31057e2df3b5081469b76e5f41022367326994fcae55c53b7ca843617e7e3b7897c17562bbab980bf21d26d54b81dc57dcf955dc823f418ae4fd552605db1d65c175e69f98f7063dcfb8db96ec5498af1f1c9dee723e0d3eff91eea1d3ed3556772fb7dc41f0142c098a41571dd4dc4371527d541bad)))
(br 184
(pk 9 29 0x3e07379e919a8f8bcd693614fb201fa3dc3e33ee9ba3f15c12673b26dcdf2d33b84dfadaabdd7628bdf61d6dd8a4aa7c093b7b329967dcc13fb2b60df275820cefd0ebe4eae629d1da75451c5eef2686d99af6d355269748a0e2eb386fc692795578ca05645fae568241fb17bf7b96e047ba99c5554637e90b99dc95568e53ef5a087ec52dca6af3176d5c823355a4fbbf792284c1c451bff89388f7557c137ad5a2aa0cd85522e19a91dfa9f06d8a4a87effa7e4d2e86e4ef68f01f0e748d90f9da0549927840a80b3113a3da60bd23bbf44e5318f7ea44c7cad329bfaa3d898ef4147ad489654cdc47b2d598add26ee3da0af8ef47954bd7ee04935ef499dc9b0ea183447ba8cedb9fbe53e06ffe215577b1367b8916a6ebd8e5135482c27e8dc26e20da69553f07f3ee2be7fddffa37522eed4fb6c3fc531408bef8aae0fd311d5159fd5bfefcc5442013349a28edb48e01a0cc1b854ca096ebbf7cbdefe9daea1fa7efd27e13ffe147b06806b54a7056751431d39b1d534aabe558f069b8ffff4362861d85e7)
(br 122
(pk 7 27 0x34e6ed57b3b33a0d5ae2af7fc8aed3767ed311e675e423af21da93f2987f790ff37686524f37a1a7fd709a424562986a8fba75f6ae201bf4553abe4ef76403c5d94ee8f717bc3a1fa437dc62baf3f0fefe0ebafce41020a7551f44812e97bc8540af5bae75e43e1fb899b48bab8a13f43f077173bb4f5f6caae751d8b3e47a249fa10141286db23633444ea5d3f5d213614d)
(br 204
(pk 9 22 0x150665c264e8657243f704ca77897cae7df413b912651ee90e5b848f1304898fba59c779121c26931907ceb9845e415d0147bb5ba4dc499eb48dd1950c720ec119b49cf809daf9a6e54680ffbc66d7d3f54fd559bbcd22e19833269bbca8beef06e11df1f0e62489760d19932aadddc5e27d2eef1de64451b07fa070265ed37f5de41077641771ead377e152ad7c0e4e86ad25a97cef7ee3bc1f26c3bcbad37f79526d9b10b263bcc91fec80ced1b9b7be73b747874f74fbec321b2249f0e58ad957f55327d9b6993e2cf713d51b6e750cf70b7bccefea26b48f75d076095a41ddeb40707cb76da7d2edd3bb158c6ef00f3e91ffe813b15bdcea933b9557c3bb15b74691f3be08894d991344d1355a4ca1bb21ef5bca9ddcfa2bc13955f0d00664e9feb3638aeb5d24d7f5214b9ca9c7286aac9aae455fd32778ebf4f6c912f722bdfbb37ee1debe3bccbfa024d9d84c6532750d071cdd6995433d6ae4dd8ac198a8081f19be6ad7fde29c574d06c77ab6acefdee7f5df937b64e54ec1cbe07c649b3bd549a26e2a03f5a1)
(br 218
(pk 8 32 0x9a117b13408154fdea1d5d742b1b7ef27bca24030b0940e0282fb11733094bc37eba75f1093e0ab4c3ac7c9d27ca91ff7845dc75f17138cb4c0aa4cc6efdef3bdfb80eafa5f951d47b37e9f1eddc77afb3115c4a631ef779bcc5c03ad2f17c5f413dc1dd55a67d21b491c9f78f82fbd9dd2ec6f177bda605543129319ca1ff01816cb5b9f7172f138c566f2feb1b5f748b92388877e8337d89dccc86de55fd33e97ba8ca85563bc1569a4d126336908565eb9d72f518ebcfac42369379328bc0a84b8bbfa137bcc69344ff71edd7ec803ab9781550f2a0915666cf74f85e018ea97f50eebe2e77e97325af382f7f750e576ee820cf95752703b17ae0702419e5317fee0da4cc6c4dce9b32e1)
(br 234
(br 188
(pk 8 20 0x2d50546b72f95391720cd24e9772a73e755592e7b6b428e4e57a476033d44df5cc9dbb50c898d6e926dcd832af6fcbeffd10a8ac570a794bc9acee16633b0944d9cb6a01999842abba819efd9536f8a718adff636bee01a45e26c562149b451ecfef2e37e773a96a4d84d872f953e91ecc9ca80cabfb7f55c1ba152e37e5a9dd9cefd9522e66c0327d0b891dce473ee5823b76898e93bc9f42c26d665a9a45db53662a77e09)
(pk 9 31 0x75cde66203094720e776572af78d90258d9dfb95890ce100332315bbf196086c4974b526cebbfaf524700cebe57b15c6b136640347c4bd50661a1fa454d7ef94ee5f7f5989799472e73b9ee752f8f6134d6fd5b80712febd5fddceae0667fde94497dd9318e4f73a859922708f6ebb283e3644a6c1f0aab78951bfaf51999eef639229dc51ea63b44b2a5cbeeb9ddac89c6c381cae0910aaa0198c8a393bdfb8e25e7bba88519671d7f531866794632f8216a0e8f2f85812fe80c5e884075aae8d600f2a8def024cebf77f468ea0eed7aa7d54c6e2f93b8e5469b7788acbc8768edb76bfe023aa2b749773ee2bdac0493561a315accccd85e98b1b03e15190a77dd22e077bf3aa45d7df6a04b08e97797caf326722b6d4429741f4f8bfea760480dfd3ff531ec67b2fef8a3bcae162bbd97cecce33647a6bfe48e577686ff44e193b439c9127783e19456c500c4c3aeb50957ebb9d99799135312b063f5239cf1b336ffbdb6a391d81435ffed3ff3e0be28f3fa3a2fdddcc80e030eae829b58740a9f0719714ff6cf7ad))
(br 274
(pk 7 23 0xefcad76923b61fb5aa650cfc55898fbd7bf18af95024de489c6c487e0cd6af87cc6ecb0a8dba16117a3e39dd00879b0bfba5c0abf9108dd1ed63f47e020d9df94d8a6eed99b3dccd48b8c565336d6ebd7)
(br 113
(pk 7 18 0x15cc6cca3949d0be44abbb59eaec6dd084ab5a7dc46fed65aaec93fe6db0e81b51e3599987e9f33ee95ceffd34e47df2128de1fa3decb5196362f099effdcc60e2af430669319a637f791710a9dfb984a07c66f7efeea991f67d1bcefd74e7f2315f2a6f3da522ec6e24dbe7)
(br 206
(pk 7 19 0x30a93602cac2e917be29ceefee76b75547431c56f93a8895d45d359f762be1f2150f6ea8276f642847339368355b63f43914265de543edad1f1133afdd1e1319ed36e3a810534d6d8fca3bdd53efc22b5)
(br 266
(pk 7 16 0x2aad7b6a9de2a3dd8ac576e81d37e4b15b1a4ce9821284c1d54c8d99b137b53dd9c7f7eff9f42d79537949a45c0a84a66826090cf2e8f0425096adf662aaf69f19fb4e24d570de639362ff4d6fd269cc217ed1cb7e3f3797499f4884336a61da7dcb549ba684c531586ea6c09a3e150da7fa62a367b91)
(pk 9 23 0xaa4506836fd8541b11b0277653dc4d478768e0ee4522f7ee3976b2aa6365076fdd27e98daa74706e2a51d6fec563d8832fa4edf89b478aa08dd220dd8ac2604a7de84226d24fc0d9cb8da45d840a8dee2b7c97598812ef66ca1fee245c8dbfb99b4d2868ef87cdb5e4f73b95d530ef6bed27f4cdeeb381c3fba7bfee28bbce749367487e7e9eec5c6d5309bb4bb2e72840fb1b08f4afdc0aa7e7aff7feb0be29cc9ba320a64332536b46d1dee6c1088b1b18c6fdef077ec43ef94d06cc6e8eec9066d26ed4dce35a367b93f72b8a55284856db59c57da5082464c6ec8c56c6c9aafdf91f3191214afd77f77392380600c255fac51fb6e7755ebbd83a2c55c19875c5542ce43595d43d77332477380619509cb0c13fa42d18f6aa0dc7b4c931def7da268d12fea7ab58bd261a48ec57649b610ebde04e523ced570e7bba8f523ef677a1077bc6f651c43b47f9039bf08d6915d8c37b2c9bb239a2990640f88ee95ceee6668d69a49b3e907ce2d44576e1f)))))))))))
(br 161
(br 114
(pk 8 25 0x1a6735f51a4c1c1742f5399fef939c9aa67534e3a053baff047368c1c92fb8f3177c0f973edbf3e69a8cc5fb733957547b752ff0f955b69fda9cd3d4bcea2232275fdba0e13cb9dd3f6e3e4a69b6e2f1908e7fb751f26c0a650e69e5cea9f97ceead0e83c9ad31f8bedf0286a8c6cab4ee47f748ad3edaf393f6d46ec29f0e9d5bed347a4c9a774bd589f4fcab6e752a8ee293542e7766283a8f5feb53e9f83cefff0646fcc1e4fe5cbead83)
(br 184
(pk 8 19 0x3175bb6c85554884fd3a8dc0957317b720856ed024aab7adc42a9907fe0e3f68ca37ac6a42a55a992a751bbfeaf121de2113a7d342bd55f739ca803ad0be567c3e96eef28e4d7dc1683849f4d20828a3aabe2eee803e7058702c57aab7cf839d5fbc92396aadf550d22eefd6fd4348bbbf657149a4420d905fa4fca194c9fa98a1af83a7bd189fdbf3f7b46579c82760f3a97d3ee754ffe04f173ddb6cfba249a7e9d5ff27cdd5ffa7c95df63561628ddfd7fddcdd2b99f71d106fd024cd1433b9d8dcae9f221024beefdd9a3bfe413f67e448fdcf85)
(br 120
(pk 7 21 0x12e7e9fd8332728677bd45f09c859717f5c179fa4e50f1b0bc7d0d08507e2e2ceb870cc98bf1200cebe2bb1dd68d3ed85bfe7517ea957e4df66d5a7b9fa8f1d7768c9730f5d06676c556b4efe1de113a5deadd419a1b4320ebf8151f499de1aaa1676d3ab505b7424ba4cae1ac5315d8587d138381f7cf7006dfe7b7)
(br 230
(pk 7 16 0x15a4bd1e1b93a843464ef17fd43fbf7e5e5547c5e4faec644e23d70246a55baf8423d2613b4937e55978eb45c77e5e27eb957a48acaa9fd4c6bdb5b9db26156b07d67dbee17d535bd502a0a7e7abb4f9dff5d6fe715fff8b88337509fae1aad56f73b999de93179d7419bfec549b08ea5eecebb9d42018d7d4eb9197)
(br 214
(pk 8 23 0x269d5d9dc67b489c2549adee91d89c07f1b615615bed617825d913498a253ec5ab1dfba3aa7e7e9de66caf2e17fab0a45fe554251787e0eed5585e44bf73b6162149956644ed61dcbd6a20c4ba9b50483f8f97efeaec8c20fe5465dfa3ef5764094fcc5618af75d600afd32a51f74579f90cfb4917aa45ea677ffddce23eca5f4b9de93c6c5ec234f556edb2b8855ee1f9138aa987bcc8bf391d0dfa36a9b0660f24c8f993d55c2562974efab09c5dc212f2a2af0ba85e4433d97592ffdd4311eea04ba56e3bec84e853d7e554f713677b5a1)
(pk 8 28 0xde46f28f6107c3ea84ef03795d33b0bc7719569393673fa891f082864f056a00f1b0253e973093667765502f29ef30435cccefe549b7a87d0751b5814f5763b6d8149ba12acfa5d5c00c9d8427769f7e80550cb50bc2fad7a8d46fc0632254ea91c773723e5c973b83143048a1cf8de5ee00f1bb71ceef1bd4200dd8f50e272157f726d42ec8033bc9be90a19796afeee720cfa4de28e5e7e9eb2f943be8eeca2b1475756dbf09d9f795610eaae091df8d8037ab099369c5c4be287607dea976b26c75a118579ccaa63aa4761134120271bc5f6a7aba451b0b7975c282b4bcfd1b486ba40af5614b9de2ec6dac66b0a1f40943681bf2170883852f1f4031375a07cef0bc398468ca5d96240f0bd7deb1ba3c832e761f48898862b01bd43eb1b7f774b081f6db0ae72876f))))))
(br 151
(pk 8 28 0xca5a8cec637e31f2afc7dc56ad97330bfcfea2bf48c5665ad232b1d7efcad088fe5324f041d1296778ce39d5e8a1d5ba7eca7ea6d27f8a0f3143ade4e0d9cf2dcfa04fcf04c9ccdde6a057a109d0dff8e57f3e8ce9f85cbead29b5fbc98844c9d960b1b3b83d2d127783bb499958ead939a6a0d6f09542775fb8741c9dca8cc17a8e4857bc6ae94b3bc88bc0e07354db7401291dccd9896fc2af513c11dea19bbfdcf57641759367ac9b2e1)
(br 172
(pk 7 23 0x3466f1c25a48d89190e6427722598b9a4cdde4d9f19338e56e2762a7f0613af98e48626ac734ec655712777f93e55db4daf7a8b98fba2762e6a3312ea4763ab4a4c4eab1950c448d4bcba771c9d86adc4e9b41dff86b3fe54e69cd4d7363b6c093b8c9437c53bfb8ec35d6c6dee751218309ddc5c107bb49b65)
(pk 9 32 0xa3136899ce3280dfd1ef06261ae3a867c131adfb866914e6b1c9f3550c45fe93f54cb571f284e7355f17468c8df98e720726bda41b7399799ab49fa654d5bc6fdead60e95cce3250d3f210e41affa6af5e7090f39ee1d03e35fe808e53306a7312035df2f9a229437349c41f389907566e86e771586a72270e7952dc1f2669b404e7ab01a845892395bc6db58cdcf9335bcea032f016d650f9c398e17f2a130774a586bde44b712642ad971581f2b808e4be8ab9fae08fd1fd267cea1b95134a6ab42ead4da5725490a283bcd94ea163abdcfd5b9383ebbc90aaab5ce7bb109fa960519319decab7392425e13b291395fb82f58dda60f76bb8ee0f4d836d8feb42c51bc26da126b9bb6037ac162666c3e8398e34ef49b1b3d6f70060e139f08ac55bdcd7ac725ddb09b299b0fa7783a7c36fdcdb2f0454d5fd8e9f070993b286a84f722964b569acba37b317158bc360e081d36d307bb4be8976dd))))))
(br 196
(pk 0 0 0x0)
(br 176
(br 100
(br 184
(pk 8 19 0x59b6850986dbbd8d476a2ba2ea286a4ee23bed638ed345d3704e34a22c09556fea961268d6e3bc226ddcba4d3109ddec4db0d12dcd4d3abc352d5a0e3dcfd6a2a870251bbfc703e0c96e3eaf4eded44daed96f46af139066a19ba722838bce6d8e418ec68bd3469eb78bb5ef9f3ed06118593587a41d1f8ba8a26c988576c7138c65d77074081d5b5ec0aa3e4d3a4f6ef516113bd469be23aa3d88dfe13bd3d409019974f72c1)
(br 183
(pk 6 19 0x3901ef706b5498e4647b615cc45a83e353190aed1be3af7ae3da307788f61c93023995a5ec9213179dc5b60e08eeec837b808b51780d520c7faf44418fdc459ba63c7309e8d)
(pk 9 29 0x32c1019868b0100d14b20d1b1e0cd988a3988e52f841e93717683baabdb63a926172ee20237073584d45dab796e6a7b2701a824b50163c198472e9ee214f275987c1d273df6eea0ed09ac9f4379276e803395098cec7589d8ea23973316a18c1987431bae503fdf5b2ad09c01a7d0e72af79dc4e969f49a8b0a8215b2ea093ae5cc28983abdb6a3ab4d7df92f060ebd8ed8625e8f60be0cc2d56dd61319d72e96f783eee2e931c9cefd8edb63ee277a934fadfea3da0c4e963926d958edd09cf6ecd3cf9dcf706891e5264d9dc3a0edd20dd88b6e778d409178e65c0e41997a9d9de89446ff90d3edc1020c95e889cc2ed12c77b8839341ec8a282caba776355710f2779dcec1e75b28d512e20fef289c40f68589dfd1cb54d67dd6ff89210233407e2024425aba8ebca0cde35a1d28e51c3bde335bf5325c97b73b5100d19dc794fb2a487d74570395abb62f7a7e376d5ee0f6baeaca48ef51e543009efb6053985d6f78f25ac49c44d3bcb9750563853d4029f5544ea276772eb2b595aeca2542ad2e6602e213b088e42bd472ca26c3a4cef1ca28276ca9f9acf6b7837bd7)))
(br 90
(br 165
(pk 8 29 0x7b85fa6a599f1def54c5f7508b2e632b857e3f290d890662534eaf0e1de77c436884e96ba823b166f8238684d4522e42a0fc42ccf560bb731f6c2ff7e070be2494b55b74ec75f7b0a874efe0adcd60bb10daa07add55ece297319da4c3f6d8d93de7bfe7aeb7413de1c4f94eb9b76f5a6505f17bc1f00cc6231cbfabf76fa8b1096a1f546db6398e6a4fa1d2eaddbaca9b08dea344d83bb0736ea33b7be682c16eb38f683dfd03bfadd6299c0ecaa8d6f8edb3742ddaa8ec6ab4ab5d0121aadca1e7de7b9b465672bec4ed56909ad8e7b83)
(pk 8 21 0x1a019bcb53a85bb3aef739a1aed673de75f6c6bb72ea42af4bef8ec7bd576fd8b5e671ab3aeed0d0496e07ed26cbcdf83a2ca75c762c6dfdbfac4aba96e1c4e74efa8c6c89cec03aad62dc6cda3d6f721823df130273683c9502ba43f2f812eb978951d1d89df21f9355a9b41e5f831b8e706df4db2ef63bc71c7b41d46be68a546a329097d8edb07adc0a5f5cbe73165f83afe576d8b120deedf97ea9aaf7c7b7525e89066f1d49c7b6fa0db747614db022b9bfb6738348405853aae82d444e7364d1370b2874d6f7b0a909d469be96af26a5d060e930fcb75715eac3a90b6d3691862b6ebfa75268ebb57b8f5a2e1add615544601b2e3c1))
(pk 9 25 0x550bdec17cdb04951ed356f13575062f9cd0e1d0d7a269ea363a8af36a0c057debe0f3408c8151c9d9bcade3d835f71bceb1784d9dcef9b4443221236c6cbb8511536ed85f839725c1af40658caf4ba834bb98de1a2fc70fbe6db1367e08dcff07e954783dc47b1ad1573db0b31be5c4ee4aabedc21522b6d464109cdb6b1d36afc16f5cccad507e0bdb6e8be58c730a3fe5521f4daa3a210f97aa262c11b97775b519abee4d37fec7400f6d6d0b0e85e3d0fe69d7ed024184d827b8e8d8ab36a8b8c2842a3f5d6e972fea63fc9a456fb4b2f237639e99504255a3aa72508bd71e9ac73830d4fb160ade372ecdb56011ba8e327a3d55caf74c49b5532bc3dd06f45ff54b9747b04afd71d6a6169b49b544af6e4daa30fa0f3bb283a59440a5cecbc9b70936b31353b5368f22f511b0cc1fac4bf5b924f761e689a7da0bd0b2f226f35ca9108e6bde4aaa96a9aad5f122cddd1d66d39b2f2442b744a4ac27b91bb3321998d9d6735eb2b7dc773b653d59a1d006efec43f2eb1b24a5ca25e54fae75931612ff0bef)))
(br 155
(pk 8 24 0x6adb0dd55db4b8ef7bfa92163d592eec092ac6c7c9fa7d2b58bbd1ea49a7d47e7e1a2868fff5ec63b17d4ab3d99e2ae69ee0540950fcf8f9e9266b73bcea1de5e02bd80b2e3ddba85ef7364cab4fa4c8c4cc466c98e66d85195b93ab414e5e6d1ed42ee0c2872650e2ec6dfd110a7cea3467221c71bf3f6d8bcebd690d62e76754f87dcfe9b27fc9ceba7d3d54248e7b25dd5f2ad138d94fc19fd387c9204a543297ab7a350d47cc6dab6c0d3679aaa55a2123eecea17bd883239b48f8660c91cf6c43989bb8e737a58bc49885ea3bdb73f31dd815024ebb788fa661adbd429b44e754b9eca1b1d8bbb8e6b75692af64dac69614c8c63909be1aee0d9e6bdc831b299998e38ee4e662ed7425d333df368ebe6bbc4e4fa6d1a90a4db6ef6aa02a7bbb3b8b)
(pk 9 25 0xee1327cd303e0d3ebe33f6834be6e2f8b24d43059420d935fca75c336bf8bbb8ed49a37a3a9d625542342ea85176231af7a5abceea3286e6176e1d78b88d1f4183e8b1941eed698d75d334da75e8cec853228b836febdc56baf8a0c9c36c69967e892a77126caa10fa428d3bc65dade830b11e21146be6a14209258cbac99bd3f5885368d56f2e9b58bbd6d83d8d836ed0943e8d5cc9b65699fd762313859434b9788973469bce69deb7515d0ba7a34d3d6a5c4e3d07c7b063d76bfbd708513b759d46a2a1906aa3b9fe281d7616ab8519b550b4b906757675cedde1ec48d51f0fa250eef4eadd1bab483362ed78d95a1b1397829bd3bced073682f7733a8d2e833b01f3bd26aad3b290aad06ca1b7e886db817a774a4d94edb6dd419bb6e9b44e833324baddba06f69df1283373518be41b7a9bcc299437eb99138646bb74bc18dd372152eb7a889dd29324ffba712ea35106faedd3b364ebd6995a72144e34a39b43d670493f12ed61bff864df42f61463466d564bc1a4ca3766719b3720e3cfb9f143ca197b9db55b6be3aebe637793f418dcbc76ba518cd6cab5e8ca9713ab45ef5dc9fb7c7)))))))
(br 160
(pk 8 22 0x908453f22e692cb83dfa4426548da7ca9a198fc53179c939b03336737fe110b7a97446cf62e958537363a005a9a4a1f99b14f892b3f33a069f37907ab8168797191b93f576985ada22ad00c2254d5d9c1e4af9f389fb39ee38ae7391b64b748907084634b61e788c0278abb1c5a3f60f354dd4573a82efb9cd2d219f82ca6015ffd60ba227f217a075111d308c78132ff3dd20888e802b5366f2b3c885d97c91b77e654210155c53116490a915b1e7c1f54aa7305cb88dd4496a92e8a96fd3fc0a433ad1e878095f79f3744ac334ea899b19415f716ae93a3ab364c5d75f75bf0fd7d39b32a335cd08bf4531d77)
(br 172
(pk 7 29 0x9fb983c95652485afbade1d62e959d515b9a3346efd41afa44273675037fc8d83abd97070b1bf179ffa246c925582eba756f2cde6a2488503256893b71b2637dd7e76e79053ae6fa1890915fd3e0f5e453)
(br 56
(pk 7 22 0x6ec62b795e654286bb5ce69d8e9f9c7b64b1e72362bce9627ed7bd17966b9b448886762efd1e41b7a06dd1ef683cb19739ab7f18da4632b27f8b93325cba3b73521553ba06024cd9256d8a7c5ef56f11f5dff3361175ec48acbea322a5c231e573d0c3c233efee418b4f2f463cbac57912d794331e5bc88c50d188b39b7dd2b266c5d3453)
(pk 9 29 0x12af854c5dbb12ebadef52481d243cd01828507b998745c5e2f8bdcd19aa3709a3c04e4715dd4595eec9f496eb9c16baed1e5d723e833b8ea2639ce459d9750688a2ea4bb1970084569a9f41b240f53049f7927f8d89debb279c97735d817214fd53eddc969f4eafba7ead3baa874aeedb1374909360267cecefcd7683b2e6eb7907723a8b8f29885f3aa140fe66e6879af657a8d7a34eefcdd0f72a97734d0c0331b17ef926550327c97cc6c5cd25e863177eeb95774126ea5d460e4d2213f471972367740c4d4c57e5727fcad9a10774b1b3724caf3bdc734e02131bb9a0924ba8f3b4ba0dcf6f2208bb5ff51a429f17bd4b4e81088a745e1c4feaf38ae263f544b4ba2b9d6091b1cf8559b0eeea16494e9da66735db273dbd790fde690a7c742d11192891688bb295b9b854fd2214ea36995085ff23673a429f1fa2b27d0512ed3362d4acbe773f49f8248848de381082dda494e97426762d4870ab0d3ea2e68c9758da3a8fd8e3453cf))))))))),
(br 166
(br 160
(br 170
(br 102
(pk 9 30 0x46865b6e276e51a8e79f132230d2f864d96da3ef913b2cd7552ba3478bf72659f03f8c581b460b5f762713eed6d9dd19dbf285dbe8f078a3160e5a88c720f02b913fa871d8f6a2a85dbe9f5c815b627ad39a3dec56d18065fd84e872c1e5a85924467fafe4bdb7198c4ed30d47936b96e9d9ed5aba1c45cb318389cbe7b5cbb9626b4facccece6cee7b00a8f99537c8e4f677beae609043b9da6f99b6066e72bf4caff78bcbe391df10bfcc868f077a91058af2237018252ad2bcc95f092a75440f9afe9f1b98c3e936dab7e58a9d7a3a1accfde7bc052db5ed25cd1cedff8ff396da07ccff51dbe1aaa77113a41759997dc6bf9ed1507b6a9f20602732740b58ee12ffb6a95ed8e33baedc9637d2fbef299cd3eaadaa5bfee721955ccbe9f1bc79533eee5b50ba81d4ebdbe74c6d7fd7f078868859c9f2e9108dc5f16f523677ab1d3532367632f7a566e8a677ea7fe0f5f4737cead02e1b0ddf6f519636f34acee765f3d9cee4ba42b85)
(br 106
(pk 9 30 0x5f4782c33fa85a571f2496abf812ba270da31fce9b76f8460f044d85376f3929d35a2e9172a47d077729ea0e0716220b81e5f7b32afc3265b7d5afea0f7ee54f604806cd1ad7edd7158bf5bf33a752569ab65613916d6a8177bf1ce38178f8de5f8465d8f179c766acdea16ecff97e01eec8395ffc70a7d3dfacd36b92aa7b0d85fb3ab02c9fca4ad74a60d85fddc700fa3cad7e32ad3d0f24caec440bb1832af5f48aabfdc004ee071ffdc465bd0d6fc95b1c1e8f4b416ea06b358d5a2cd3690d91ebfb78bf37cdf670b07d1c1756ad28f2dfdc32d183ba5fd56b1d1881e77fba7c0e8fa384a2f319d2fe8b2fe4f38bf638bd041dc616887d2cc3e650cfcc1edfb8c041e51d7e1bfdaaacab3b3207fa90cd6fc7f6fbb5c60e68ebe9b1daadc6af4b11fbf2dfaaffa04ade2ad9c91c5e966d235b8d2c0973fee28d046fb7e1b56a9)
(br 82
(pk 9 28 0xf46638c810f06d3a57fc9ec7f0d93bb598f04c7739f0cd7a3f467795bd8ef914f39c507cc1a5ed32be7c46760d071fd3ed37688d7c2fc7f74e6ba3b45bb8f78d59c1962f29f38a90360eb901616bcf7be28dc53f2dbe3fb9cf6b93b8a4dfec51d99d89c0e46ed3d81eba82ff00d0b23e072cbaf1189fe6edce5f1d9a1b586e6f3d9ddbe7fbd60bb92bc47672585e07a3e2677ca75be3f815f67713a09ecba7f9aeb40e19d7cba1f5601992d8e07c1d8541cad66868c8079585d7b9d7dea5c939fe195d0cd5972055ac67a8961ea300f3578b0946e2306ee82ee4a3451cd7dd9661b109710fa5a84b2ca3165fed28c8ab90a61bf917c144e0780ae96f06afbb67c2ebd68df3f61386bd59404fe2d40942fb5d868dc92671fdf6392e89c0ae7ad38d5839a37b30a96ff8f)
(br 153
(pk 7 21 0x2bc05f6a39fe0f478f6af194e4238dfab4ccb7189c0f230e44b466339c5b4c0dadc835b8df96aa396ec37770d65fd79cdd9ed5ab982413b0b5197ed39ed475fd5a57dcce86e8fab096663dc67fb744651addceecfb7b1ee09ddbeb923d7dab2dfd7a9b1)
(br 81
(pk 6 20 0x38021e8da67b1bd3e59af9ef2af8d4703ceae4bf82097256f738cb4c9b414fafba3d4710c21d697e6717ddc73818cce372ab10bc7cc607d573b624eef8b)
(pk 9 39 0x10e453b6eb7ce6d6f7b9d6f0b0be0425655cb8cc9048bd476f62f81b2f8d598acd025d2ab02e2237b1c391528fd45f8b6eb1c0feb0205afe981dd8ec0eb716a33b8cae556ad1a08c1c1e298de5f03d7036592c0aaceeb7ca5bb249c4f95fce58de4ba1f2fc2c0f5a67039139dbe08772d66e70097c5aad72f513b1966223211af859dccead00becbf2dea4b7d97f46d62f995468f9a7c5be1a8197da013ae9d17ab5f6a3c1830e71f7b496078bdef053936f97ae5ab53e4937e05efcff57b3111ae5ba61f59a2733d182dac27fb559cc2c4f6e7701e0c68ceee37107698e5d96f1fdefd4677e04ce2c8a93af9df85c1005dad396aab34f81ebdef4256ef5886ab35db48d62dc582b7ad5ac7339fed3a1207fdb4c86df71fee07abcbf559079c1a90e5c4ca39e627f87d2d44604ca161df6dd328d19ea88d1ae4a31a936631c84a1f40b86ade67638de0e0571bb0e6232181b70592c6cf8049c0b05d98109447c58d50fbb5a6276e9d88af96e0da333947953e0b5f7bd5a71bd7c6198232f818338c64257c9d8889c8b571e28e3c221ebe9c65303f282b02a0cb77daaac56ab07a0dfedf1b2677bb1))))))
(br 176
(br 84
(br 153
(pk 6 20 0x258d65d063b772bfa43e8696d7f0eae4f6ad1d70497c67dd1c0c52e3ce7563a86a37359ef8caeabb7275f69b)
(br 81
(pk 7 26 0x3d5ead4b2151464726371b7c33d237b9ade3d13db8b7daca26c25652dd18bfa64b0747a335bcb81eadfb1e8d01ef5ecf92db284504a5c6f650e22f69a6fba3b7c4583718b76e69dbcd5045b075690d319edef2f)
(br 117
(pk 6 24 0x25abd7dd25467cc650bbe4d4ceb913868b6eee33d9e914be7a9362f73c5c97ef568466f25c1)
(br 63
(pk 7 26 0xcf326c0a9ece70eb747c5eb951f3b74ca6a7b0d4f76f33b7c973a8f96f56fb329ecbc22cbdc8759df879736cbec4667a3f525f6b4c259a9ef9b170722bb3d6b5c6770d1397ce3228eff987b7dba6d903cefe3c0bb7e596e46074fa4b9d017fb376b48f7181707add2f6f03d955b1f75e96f7c10171d)
(pk 9 30 0xf6969f02e2533b1cee0f568689c1a8956c35638689cc67b7ee2dfd4398bbd45bb7acd0d02e457f4b5a318e7b454d9466fcb98fb435e916f8cbe4b97a09ea9f03c64570e6b4660c9ac9b3ae2ea2eec81205dd276dd5be598541ccfa129d6ecb75d2048177bcd58f2ee30d1397d045f4af2eb95fcd6fb5199cb576b8d5e8ccf669cf6fb57bd41f547397e21a69d7cd3db8e3cc0b9ec159791c9ad6e73ab32afbdf2311f960eb1f2f9b7df66b25d69e6d363aafd3a11d1817116ac0fb94125db823356997922b4948557d63afb82b35917740f654198f1a97d3a8ccd6826f5b3adba12c7c0b93eb1d8bbd50b99df2ad7bd199adc62197e69e749b01e433593ec79c7ed72b715c0e2fcb3d81587c62eb9db8e63f19dbeaea62e215ef0ea2e05cd0cc3efeb0abb2dd03c4773bae654d75e65663be7f5942d4eb04bec8ad3318e40fef16b8bafddd96e87d193ededd73595f19c7d5b66bdc9)))))
(br 112
(pk 8 30 0xf2dc91d4739a2abbec988a62e86ff15e746ee3650e970563657f5f5b53982a750bbedb6673d18dc64d8b7f3af31c3ef9b6e37f9eb14d6f718792563d1e063afcc1e39ec80f03f79cc727dadf250ba75c6f7f12dd5ee35bf7521233b7f6d198e34147dd5f78e92a8e29ba5d97bd1b51580764f33387bb2831d5e8dc757f973ef42504e6ae771ff6e9d218dbe6976ebae7a85cbe734526dd97cbec7679d7886776b0fe0763d325c0e8a7dad9ccceea7d8292f1981d7db503df6972fe480b6fc0f9f35b8c78b6abbde2f3b10dccea2bb5bd6b771bb5051f546b551d)
(br 60
(pk 9 36 0x65c9192be379d6f8a9abfd915c63a437e15c439e97cc2bb759d3ef17c7faa2efa193e4de2eed02ed39d719ef9291592ecd7953a31c5f7853b5f92d79275312ab2a3b5ae122b9d2758afc5473a74e493121539b32a5fa4af7a3302fccf7e3890ff3dd1958181dec208656cbfce592507303dd35cb995033712d21f462e31bc72d61af1702ec63f753c0964ce91fe925d7e08fa63b53c095b5d21c76f4f5652eb3cf5ec9f4b3d6fa12e282d3aa18fcdda4f52e3721b545da6c8e6504acdb7ee93dadaae195af75d2a78123f76d5f0f8172b8e9d2c5dba7a8661dbefb61cf7cc6f5a3e96e303d53380579acd17b741dd8f6f76dc4eeaf765efb7106aba53eb699c6e5d4193bc483472dfe4b8c3a60b5e7957de54e1707bb251afe7bfb02e1aeeb1cc2afc5fa2a0684b4d6f721da55d25e6daa0c6ee35b90c0b7150caef3424ce377d9ece96ee4aa97e2fdfe733fc6e3281e524bb50eed90a886f98f)
(br 210
(pk 8 24 0x37cc5f1def01f19cb92f3c3e22b8e750311b5d79b0abaea9851b243cbf9ddbf5ed303eaa0b6dd6df8f5ac05d5e3a0d5d4772eb6975d6fc98a4a6dc0dd9b722a08aa3bedd724bf07b3ada4bc87f33c0c0c64a1ffe475e338dad5a1d8f37d5af90ea3308daea8f179af1d6d242a36566ab5f604817466bf736010d573c9416fdbf0e76fda6a9e4bbc81ea9a0b8d86d1cf2423986dbfbb5b63edbec2a05f25668ddcd9cd29e8e39bf79797535931568b64b862a7c6635c943a779659a1bcbae4f67656c91b2a8efb59a54e082138a3edcf7ceb4e317561527724456f7cb208e83ad61ad7f8e4b92a077d)
(br 72
(br 109
(pk 7 26 0x81ab5dacf1b28ab8bb3580e8a15b3d184a33db97dc6ea2dc18ce6e078df893119d7951cc2ed4c2812fea8e0f56bed7e3ad78fbc282821e383e06be995ac6b49e725cbe7b07b6bda45f6dae5daa376935d50172aa483c058ce4af9)
(pk 9 33 0xb7fc5477499cf64d8e47d90dc4c6b9e6c2ab350910aafc5ce152c9654f8aaf31fd8fce5c9b9b5df2e5795f75b9cebc7ac772df6c762e3ff38ccc39cb5f5fdd7655b8fe83549205c7b7dcce5cadc864b90f91fed25b19cf8c019f1973d8967a6326c3514bfc55be497d82b718ccc54c388cec0bb8da7723f8929754b7f5e1e071bc3464c6843e12b2a538e49b17b1c0a836f8fe96beeb733867e7af7337752a9552f0b25012bee5f1c8c66596a9f1419ebaf3cd956588e8ce28ac34f36af827b37cff188aeceeaf933e8754b62f18d1cf36e3d279bfb21537c7a870d0e5e89cb62fd53be385388af546ea3b1757afde8673493882e3de35f5198873a3cd95f10fb0abee92b4d29df205aaa3a5b58eb2bba529d0bbedc6ca7362dc868daefd6fc73dae53ebea3335a75258180963353c095bd958e2fd503ab918fa18eba38c5e5a5d18a4ad67b2ae9ca751739fa45f769c4e5f53d9eb6ba5eb8cdfd276a9ed855ce466e6cd6e239b7525abf30f52fe2ee902554f71998fbed46e736c2ae257ed215ecd4b39efa3765749ec75c7466f4351e1277e0496c17db))
(br 109
(pk 7 29 0x8ccff2fa338636e11f18dc0a5f32dfcb6d380aedfcda2a04afc1ee2012a45fe5c772760528d9de6d8f7d4503fec679622a599c25b7e0276a7f41701ea6fb3389c34ba767b3adc65f2dbe1f67b1c8840be15d463baaa70317f540f92955ace63a71f69)
(br 76
(pk 8 28 0x8cce6dd6a7c62b7bb2f7ca769aa684a8d72e6718eb5be36a12f7b988bc41e07f3ba8ae45c296e8fa6df67a9dc5c33fd31751dd66d97b99bc9b6092e409c2b4c755bfbc5773b3e8fe95f9db692b4e8b8ebb68afdf8c5e5dea7b56a7dc642b6f766cd0c2ed5ed52de0b954dfb77c9dd46a9b9b8dac5f7615092bb299d540bb1c855d5b6339b9ac77d31d67497825d15fecc2f656ee75e1179c750270ab79cf8b8dd6efeb1cc2c94caa332ab5a8e05dd9eb97d2bc0c07c54ba83411bb8c7f4e9ad6e43)
(pk 8 31 0xbf074e82442f7b4deb1bb8bedb52ad1d45c3aecab8afab253ecaeff3ec3cfbc9159f7da5199edc67495dc6a3b9c1e0757d3e8cdc6a311bd4f754ba557de48ac6bed27df1077d64137e6578aad73ae37dc712deed955c353725ddd3e5d410ec92aeb65ffec9d7be8cce15f897c2399c432e8df996fcee6702efea6dc648bc6657b5815a632cb7e7f07f48baba76068322806dfe9c55ef7c6290fadab78f90fe8662f85718af8c5da12be5f6e319d950608f2df6a38ce1e7b4d80cc9df78e4b7fcddb276d51e81e5c6e3afeee40fd72febe9ce597df9557198bcea8e79bed902f107ff97376a8e03dc869ecee3fdfc8c6a886e373639b17523abf39f222a8ced04eeb788aeb69d7b8d56fb8c2c107b882fe32d557dc740ee141775))))))))
(br 152
(br 161
(pk 6 22 0x7b7cae128151c8bd6f33ab4ff0ea091fc67751bb5955a51996b1e7ccb83ff3e36fa8e570767cad2f0bea9c7060ff503a5d47d25d0eb6ef48f518d0ce464ed3)
(br 119
(pk 7 36 0x7fc1e1f2b99ad6d58874578b11dd703ba87d69c8a833fc851fe5d6f6381de8e54f7d8d911bb5a64b698d17c9cc71b86ae846270d713db73285f4f5f47211ae89cc7c286c1047056e1a05ddace0b3add773ad)
(br 105
(pk 9 30 0x4289c7f99c09d4640b84a2f66242b1e5be55a67a309d8c75f58c9a34acc7da38af8d39c47c381d4af8c95f8e2f7ad33b4078c2d21d4089f99ebd61e39b4d0976abcf8aeed0044e1ada827efd8bf392ba9ceb5e05f3f10d6de05d7c75e30d38722ab50924b895fce2c749a84ae333811ac7d118cb4aec5fd2b7d627a3a9bec3d0e1ae3b71ace9290e318bca4365c1051d4d5c3ab43e88c851975d1f5fc92c74a7732083ed18d4ce04c7630d07b4dda273d7de505bb58e271969bd5b51fcf4356e9f8f31dfddd259464b02ae7fa12050d4ff5f39d9df62f937a75b8d3879f23e17d91cc2da77d88c3e99e8fd5c63f80416bf1e2cd655731a3c9cc773b2bd008d23d6d51f688487ad2bca376f33abec033e2658f02e46d8cd6e05324af4e9428f4617f9ce7a32576f38892be3799c1fda4355cc2c1a99cfb538fd96f6d54f29a53982eb33215017615ba7aa3a086ce96f7366163ceab11d)
(br 189
(pk 9 36 0xe447cb588de8dbe1ba14a385c5e83318975e7fd5e18b4e49425062a7c7358cbb63cca8de1d31e177d8eab1588cf56d957b8c782e332bd5d471b8745f2d09318afa73fd0609452c774b9c0a05ccfd852e32d8541b1cff1b2418e514f7f38eff397097c2f3077d98cff17a0d1f248d47d0d458cba3ad06fe8c1cb1638bcff3fe575bc0b85f8e5e44351e5a3e052498ed0c4dba80cc723aac4978f1e7fc720a919a14970b8eae7472e08ccfd9475a1e0385f166263419fe1bd7864e425119240a1f58e05a6739cfc58ef4320511b1d5ace479391eba0dd4ae205dd285c050e4787d18d0d602efb975bfaf3aa3101f1a7f92f88e70e19012dee7a305ba4afa307cfef1b40bc4af01e7d2de6f5739ceb6ea9e1b199ce6375dea758082c04cbf13fc4e1a14c74f4baa9f0a0d40a3ace4bc19c4e22eb6743a4722f353ac0661f5f237e3781523193f80378e46eb868398f2c37a798ed0ebd064ba947c725786873a7d7918dcc63947c086a1aa79fd5b047a81e95871fc66637f2cce1d5fbb0afb39c16989c96f48f1aad719f)
(pk 9 33 0x12cc6b702a397d83c398f7151bb48205ea467d2469d0eab40f11ef53923718150665c5866dc2505815691eba466c647cbc16b50be649c5be49dfaea8ccfa022ea0f744ead2bb17c72d4cab4ade4daddbab35d731a3e054722f1b207ddabf8fead5197c252eb1c7d2bc00a5f242e3d3e57964befab5a77191fc5623cc68a18c58ae472c0a8f808de51face24ee305a5af87805fe3709438c2a1735d4dc5da7fa3c1b7d8e92e160e55d2b7496a1d62e6b466374d68d1897e5873c60d1f43d2fad01f90f8464e0a4bf2e272eb8c8f1c1a6c91e17de6f8895fad19eb2e1d5727f172dfd68aea3b592f198051f4ad4a3f772aeb90aa1f48b8de6f2538e17f1c25569b8701c1792077b8b9eb1551c161e67d2b9dff5ce669f4ad6f2e93d5fd038b525f60cbac710a17d3ee498eba4ac5966bac53ea7383233982d5c231c97e576f1c6be333362518ae46bf8de12abc6e7a1619479391ec60db74667a8fa51cf84fd73bfc767e718f4b4f69817)))))
(br 194
(br 143
(br 125
(pk 8 33 0x649255623e6f90da9d98953a7d6f87feadef02f2f1548b9bcb9ca9c571bd22e35d788792b79ff457df92eff36aea03ea7eb85be2a4fa46bf1de2e54f6603eb63b5be9e478c8173fceace57aadcedb7f73aa903bd2a796115ac84cb7ca0857abe621a3ea84b23630d65c05dad329598696cf5d7dd1e9576f7723d539b95edf1da5c4ea1f62e08dd948cd4ead2a7acc0b887ccafda809b60c75e02ffbd69fefd2e0f4acb67a8f81aa9037fa8f563b5f8dcaa8abb94c970bc3e0c8f6ea58173b4b92e02a1f2522eb303d3c5ea1f156c6dfd236e8152280bae95a87d22e05c8559b194f4bb99bae64872daccde4b8389cec5ea7a92a9d45ee54a52cef6a1bf1708e0c3741bda5)
(br 145
(pk 7 30 0x398fbf18ceadf69cce7f80cf9815621efd4614eac638246451b8cedf71a5b31c5d662ceac68c7a61281701f9d3ca78ddbaa47183f3bd1eabf6a57aaede36e3e4281f2922b8c1e8f0a79aa7d3de52b1bca30defdcccc642871364e1280f4f11bd03f1714dbc0baceaa0caf115e837e223358731a3c0fbcd667b54078a8791f6f2cf8ce383b9)
(pk 9 36 0xc5fbf3952edd22f18cde3b37e9772a06f0f0332474b4d9d7686c6d6d0be563b14a15d67119c9f31038a78bb9cc7d1a183c2ba9d15ce2e5156def6e8ddc958b8c1c32b611dbe6754e462281ee5ba6e5582e16d144a0cc6a71bcc6a30e5a9ab8ad8840fbb4854799c255cb76cc4fa2952dd87094468f5bc0f9dca44ef7d3c7653a66623784a216e5bac93b6981f11a3c68b9715bad98b251e6d90d02ed37bc64bba784a236eaade805cff8e6ac57db4b33a8c4ddcabca3ec8ee19b9758066a514c5fde8f114324fcdba09cbc0b8c83bde22bd5bd1e07c96e972369e3d9711c7c0e57dc9dcec47040e02a7542418b8a56015bfaba3355c7ca56d973308cde0840fb558bb41aa6ce772777391f95a59d40f29c351fdf8ee0b84e1a5e3d128dbc977e2f41dd1dfa3d2c8d4f761bc2341efd8ba90a64bc955b6a8f529b658bac425a1f599463ae1211cace3ef0dfbdeed0787d028d6e4c637946db5b49f46f3588e9e03c241eeca5e32944e52bb218c8ec270fcc765e03c245e346ded5631f53810dac46b3307a7c15a95b46f23d8cdb967562e11c1b7d5209e84a52a799d7284a3d2e4bbb2d91e46d383)))
(br 155
(br 183
(pk 8 27 0x23e65b2ad9749cd87def3adef24fb81c29d4f1461efe378fdd3e1ccd57f545c0b64629c7eec6cd0ceff8db61cff739cb0e46a1a3f71bdfddd9d452a5b19d829cea1a8fbaf6d25b8c6f053a3e1a0ede4a5233963af9bfbeee489677e4db0aa33af263fd90032c65bf726d558f252b1cdbcaf0fedfa54b36e330fede4961c29dfc6b4beb9d76a6497f71b9c7fd655a938cdd5239818f91fd389b9f39e516bef0e4e67df873ed73eb01f071b150c68ff3191c97f761af7b10919b7df60a73aab8fe73e315fdfadeee1fdbc9481b7ddc973eb5d1362f5c9fe7547d570655857e53fadd98a0f9ac5e6ccb2caf0e55c6657aae7c41a5393eead934308efbaf1bcc9632db152be7cdbab47f74af6f221956ea559c9bbef2ff7255a997)
(pk 8 24 0x3b23f4f26c2529e77c68316ddc5b9647f75ff23fef5c8ff7bdd95bf29bab9ad03d784e1a5b57cf9c6a40fd74b95f2b5fe3e497da8d2e9f4b2af99d64b92ea30eeb8dead31e518fa4effde0d2f418c60e4e2dd3ee375ead2e92abd2c0234bf41db4caa4a780ee853c7736636ca5d95b45e07f9a5b2506f903d7bae37e37ae5ba1ab7ff70e6af8fbfea45e9617a6dd21ab68e55adf38ccbdeba3285fe8f6d3ab6c75971f1fb806cc57ecd3dbac5ccbdf997ae53d4ac45fb1adedad5))
(br 198
(pk 0 0 0x0)
(br 179
(pk 9 35 0x47c8adb40bbfbadc6a03e8f5a49f7019be5d23b42c7b6a95ae45bc79b8eb5cf5c63b311f73538ebf17725e983be6d38f5ca6c4547d58ee7f5b5788acc46f3bb4d72db1fc5e8aa3e47b9f157cf80fa9dce2317adc9b57a539dce7e6128f63e52b34f96e6e4bd37bf8c727c91e3318f3fa1736e7dc57f5cd5895ae4c64c547451ef2461e11953fc86c520d48cdb315e739c2acffdf91b956625709724e2db3df5f6e1158f31b8f7f2c52ec57a919779700fb11fe3c1ff9ac6bc48eec35c7819a94a9ee4e7569f017887fdb00b8d63c188ddbe16fc37ff6f8dd29ec4b163296dc81eda127657bb81521423059659fbc1186d6ef7987c0a90a3fba9eb8ad4f5fb8bd1fca3af3f54db1fcb61fd1fc647d991eb73508d4805b311817e2297a5bd3ce27236dff8f1cdb4e31fd3602b8c1ee296ea03d6ee457aa0432ae40ab8868f62e7735a171b2c28fead2e78d2dd20f17aa73b4f8d006ddc6b3272593e83cec0b81e05c6efc6e3d5506ceee4a7f30178a837d4f2e47c7b56cc7cd54b3b7fc7ff32a711c556e039437aad688a7a12b2b9d4f118093e8da3)
(pk 8 26 0x5fdd9c5c646aaed14f23024528c4a5bcf83db72322bbf53c6e37bde6a2ddebb9ef8cc6846b51e91f96b6eb8b7232146f3d5984b2e1ea5c6f2354ef7a7f7c2dbbf26cc9eaab288cea355cacddaa305c03e5cae6b33aa93627233b325befc8a7ab353dbaa9ddaf9013fb4c1a4d8d46eb3424324ecaa9dbaed7bd4f35b4c46a32f05bb74b7bcba7702e76fb698a55ba786415558cd3eb354e451bdbaca26dcd4f6eab5da5ef96329)))))
(br 224
(br 161
(pk 8 27 0x47c46392f9d32e11db4b6a7d2d506673b2da6d97334115c1f655199f6de5bd97b439febb25c9dadd4603332cbbfa6a71838d0ab8541ade77ce1b8b8dc5bdbdf282e347869d7b6bfac5d8551ae86b5a4796e2de5fa62a4dadada9d7a2ea350fb170771f8b96fca0a77337f40f96a73f4945dccc8fd4238308e3e1aa3e05505945bdbce58bae8dc4548c39903257033568dd8507e75b978758fb288d98b9575de83934347b8cb50fa0e1c97eecc43ebfe820f2e37b6a6876d419059c39054394d8bc8c2fc5c3743e78c7286a0ea30fac5c6f24703e39e95696fed04872a375d942307f741dc7f9c048711fce8f81f41353430cf64460de9b024ec331f3437656f46242f5c8f8d585ca192bb0a5e73bfe5752f7e0fbba3581c868ac3b3d76624dc7ceba14a79e0cdbd3e77d3)
(br 173
(pk 9 27 0x319c546a2efe90a319925db997d40a3c8f3799694036d01518dd6fe99cf51f353a61283559dcea2f5f239606ee4ce55ad46607dfd66207a7a0ce9ca760b325c85fa8ffafc7c7a8ff680ebec6424edc6ba74a5814e7d352e82d471e6728c8d19bfa657a03e171f14f571fc729667b692db7c624b186c9632c0f8146e637f546e333af96699022f96346635173b57978bf236fe9d874d62cc3e2e631adfdf50eb2d5ab733eb6d1582de8637e832e92f172150e9aec47a63323b8cd4f75f38be7aed178cd4e1bd1f15ca323414668f33bac8fab3bf6433a62c407e5a31443e6373eae5e866728eb4e954f1eb75c3e3691059d189c6b57f73ea5d2ada2da657f20c048b77e5d58b1717fcfaca32ceea03ccadb5652ab56d9f40c632c566b1703e321f4c637ee662f1c88ca9ee5eacc556f507fb7d3a41cf403a362d7c5fdb435391181cbdea739d396cd3b41a8e43afd4e650588dccc6f27d1badaad1903ecaaf0edc99437461cba40e8b5f76aa716f53ae594eb7a76b19b49d269c0a6d9738bdea7adb97346caad3bada1dda379d2c6887fbf2a71a8feba53dd2b7ecab835028f8cfde17d476d247411efe97a83e74c668f8bc8ceb5fd3bdd)
(br 179
(br 180
(pk 8 25 0xa6ffedb6b72a05463cc4722310a0933e80ad171d71f1791f025ff14dccd9899f4d465487ceb4bd72a63a01feb91f7332147201ebbd6311d6379d47291c07dc5dd5ceb8e5ccc9f57ee378d51f119d648ffdc7a8bef55db637ae45e36404add4e247107298dccce76b32b9d5c6b18aa7efcc6c3507c07ea7ab00544dbac7ee5a8e79dc56d63786fea707b6cea67d17a9e54f1f1a9923dc4049d7416ba506c1e57ad0d4cc545c5e635f11b9725ea711ba356fbc972bc91ddcd6a328c08a6b96d8e51e76ab19be83ba375c07294a82f78596ceb22b078bfc43bcc0d902cc45303f4aca7a5b3ac1f1e4177294ff87505f29291586ca9f7dc66bb91ff46dd4026b1b22f029db2a0b9b9c435c83d1e75ab85)
(br 196
(br 122
(pk 7 22 0x2ae63d0dbaee979b3d048deb68bdca8dfba43c4db18ee9f56682c8c7b1f38c0843036af802f92b8b75d46233d4ffa9ff229ed99cc06747a858120528de972ee021b35b7cff25c3ccfa9fca03dff3fe7551e3c3a0b451d6cf990a7f946f5b502b079fe5f3732bbcb2cc5eec012cd5f5762ef571a3c1e9f3b59d5)
(pk 9 28 0xb6881c780963215cac62b34461a9ba076fd4f75ceb27d2db1f23ef56c723782c0b6dadcf5ff8c65875032fc08161adf5ef37e04a43e4bad2b349f446379dd191506a4551dc43e98cf46eb687fffa9eaadb3b4ea943b18923cb5f0597e8547318e3c928153e59ffb6b6c01160bc5d66a87de6c7ee7b4a10d7eab6b1cc18ab68c179372cb575d2382fa446e7d2b67d5671b93b3be503afd49b6f875cabae47b5bde050245f9456916ca6a5693ac72ebd982e8b8dcf55b02d365a90a76c72e5cad655b76a23fd708d6d27d5a47ee6a3f90a07dca82dd60b63048a32f8b3d47ceba793f9427d00e5a79d5ff3ac722f48e0b047da55a573465ff49d8e937ea2e63119d6396d45fdbfa82c755fcb891c07cdf86ac64d9d6b647c1c83ebf77ee975ecd29e4fbb9f435e93a72e36fee77e8f9940cdb52149f46f3189f69e90f8091632c623785b3e9d7ad2463ca918db5ff2cd758e6cc748b3d14756e41b0298cec72db7f7ad570df9ac7a875fab5995df8b3f71d76d32bbf3b21b46e6fc6f0fdcbccbcfae9c5cefc6ffdeeb9d2cadd0cf4ec72e6675bdeb355ce9631d22f8151bc0f98c855697abdeae0331ca3cd601e67df956b60bda9e9198b8583d66766d91c8d4c62333ebbf7bd3e9bc99))
(pk 9 30 0x231036355771581f7aada84ab40366ab4814eeb662733ac0598bd40a5b378eb6339bbaada655c793e835230cafaac258b21518ab68db6f5cb539bcb95179d4230bc467f615a72a77fcb85e3aadcae31dc3c168553caff520afb4c30b2f290ad3e27a0b7a8102e5b9a174fa065f9d6b75683e8c02378f01b5732b180953dccd98ab653eca6a398b0261404be85d7d2300dbab471e1609e80fa1f2e5f28f8b288c3bcb86dc67181115e906b53e85b91ccc1f0171706d1ef433a9eb312e433df9a82eb4a9c2c1274919d2eb16eca8df3e9d2c61361aabb3127d049bc85742d4ee97a1a3c978b9d631b11c874acd0283c435758b9f43a8da3d6d15dd58ba0d58ea5181cd4e8d88d7c849ebc5462c54ea9b285fbae8d1542e8d817980573560b775b82d94eb59a42baabb1741abef0a35281136b6ae4fa7a8f3aa0f5c013290aeb72a049e836aea2ecc46d27547b4c67d3517adb1f329940304bea99b64eb5b55abc3e5b2e6a70b2bcafd3addc6ad1bd198cab8f2ffa4a3db72a2f6b3b)))
(pk 9 35 0x5bc6b32b74b11d07c07fae36dad23cb16f26e317c8df875f625e7b5baec667d067ddcf8cc9665b7df545c5e75c47d2318757f25ff7de11ade5c3ffdd2ea2e2f31db414e3f850ba46fde1d47d1e3b919cb712bbb48cd6c82baeba3d2e47f38e4eb8c7042c48e5d5cbe56f9747d4f2311f6b45639cb9fc972dfa897b7ff751fa4de4738fa37acc6a91751823b37a5d753cf51ffe835d3c72feea3bff045fdbfb22badecfa41763a4ed66bd63339ce3ea37b7c72db3abe65cf43a8f9c76f51e2e0c5ec6deebb6e0b9deaa79e87453759d923fd716f9c5eed7a83db6752be7aa73de35c294f1bb9c1d69f58bf4a5bbf7331bc85519e9ccc6a231bdef467ce0fb2e5295e3e2c723deb91f4bd9a62e0befc6f764b3b88c0fb3142d951acd75cf47275bb28fad9d7a9c5b0740a5bcdaa71623fb5c79d477b65fa08dcf372e01a79c63fa3d2c046ea797e4bff9d4876f11f479b275ae4851cb8ac7eee715fd9351bb0a2987353e7af9917cc6dd636d5ca812fee37e37afaebadab78cacd45dd2ed07bde208e8b2bab4d4031e31f3aa7233962f1d6b797dd966a7d9a193b5bc2d74cff50bd5385a581249615660f5fcba5b650cc66dd7bdeb2e679d6f56a3b5bcabefd3))))
(br 230
(br 173
(pk 7 26 0x3bae46a2e3102a1f4be6b2d58856693ebd5e8c8de8cc0ff39ce7ac68276e91745e17af9d96b1f0c672327b7aa8d1981f05c5fb9c9cf6d231352ba3354e1c979cfd217f33767fb828e310b1bccfa72db56adaf795c6e42a6b46663e75cbb22bd4e73e2ee9417582af3c62b9162354e31badd9662378eb07c72dd6d8022e3ead2da65ea05c5eab41a78635b8091547cea9c6a2f27)
(br 174
(pk 5 12 0xee3e7b6d5581f3b30fa8b99375d6b34c652e7)
(br 190
(pk 5 15 0x2aa6cbae74bae46aa9ccb17035e75fa3179d6f572acf)
(br 161
(pk 8 26 0x3bfb35dbe49f40f9dc6fcb502ae926ddbce2b48d437d17748125af38152e95c8c5ecc4e75c9d96adb62eb363e3d79e8c4e373d0233fe3e0bab4adc6fd9882ff536cae46c5f9993e8f60ce66ba569eb804dbc62ec86fe91b96e4eb36da02e234199bcb23b171b99dd708e5c7d03e9197d0546e962eebacd4b8dcbae67ba47866dc55a3558bcc3ead1bca3e759ab7da96a0f08c232b9a9b6a35bbcd996e963d2e540f37e0241fce47c19dfa09db99e6219b362a1791ff6b71aae84647c1938f464ba6ea42926c5f2f36c88c7d662821788fa40a94628ccf48bfce6621f5ba6a2f34308d371f39c65e89f5797cf)
(pk 9 29 0x150b47c3eb31399b1a6c738b47fa4e60be9765ccc3eb8ac739e5cb0f95a40b524e6a73bad661b60a85b8d7247b8faecf521f52ea71bd7c23b723d74b905a918c1f4739eeb9a846b518c1275c52cc446e93ac72db466bf96a9f2be7c7c0baaab59acf1ba7cb526ceb2733c05472e08649b0ca95189b39615ccd72738b9709b718e7638cd9885987d7eea9d1f413255cb8652eee75ae56c5700baea79506755ac53f6fd033a8de974665fafa47ba136be160b02bce2330fafdd1f3ade873e790acc566b34f63315eef04d0cbc3ae08a49b07987d7ee1675afb752e5d3d0fac2a77e1cee87d18a707b238dfb99b190a11f3873a9c2c0aa3ee752bf76620f3af171ef261f47d19bbf3ad9edd319366f0de5eeceba5d9e17ea153f352686c8ec6cc3ef97a8bd6e0297518f6e4ed26f3c1723cad306b405dea42ab3300c6d5f5d946231f4bae7ab35bf614ae7537954e1eb18eb82e461bf1602eb67397867a4c95713b9566275af812b35bb6d)))))
(br 186
(pk 0 0 0x0)
(br 180
(pk 6 15 0x8297214725b2fb9cd65ab8c2c8f0fa43f189ce2da8b81276c9972410f48052380ff337bdb55747b6d5a7b0e4b07a3cf643)
(br 190
(pk 9 31 0x39526ce99d51abb9d7d07dc42655f68f1dd045f02b99dcd2966977fe39c2945e3353c8ceaeda01f2d9a972eb9987d136eb46c236f50b47a5d07a59f4b69df8fbd928bc43edd25a957dc5d035880e59a73d1e4a0b768b8ae1081d7e078da2aae79d057dcc6c428fab6566adedda51ca9eea2e4698c5a3eed662129365d17bd43a2f994164759a33b6aadce1850245ab4f405eab30ea334356c829c012c28fdc587d5fbb1f756bbf7a8719e707d315a0cdd9a2ea7ade67d06f4953badbaca887cd40773816cabbd4de566accbf3d79ade5cc1058f4ee27dceb6472fd2d1e2c3b10e14008b59874d84682c2a8dcaae74326cc6b7a3ece0754eed016217333188c9b27d41ade5d7a1b4c37310e2ee4dbabd56f413914f0048368b0159aa9de6c9f56e9f59b953b9c4a61c97055d1e6543af435bea8751c9364fa5db356f369192eab7a9f563aee852acc1f4bbd4eead0b0e1ae7d58c6629f052eab2eb4c46179631)
(br 155
(pk 7 27 0x3a4029b295d84a055d23dee9e6d8cbf15dd4393180c622d9789c2316a7dbdd903bd3471d61d8ba33b68b92eb31418090a462f0b4b7498c679f416833b8bd4a355a15d56ec8474a5fa313a9ddb566b745e91c979585)
(br 210
(pk 5 12 0x17c1cbd970f82e71c623eb9d66af55a9e5e38f9d6f5f08e331de998cb76d)
(br 212
(br 161
(pk 8 26 0x30a97478e7bf0d3b97c4e77ce0efc17f5c5cc93ea0d988e672f6f3d5cea502e834668c5d26f2774f97c4fd71d77791cb79a81defdd27adbcd0c928cc4a1cbaee902a12a3113d9a04bb2d376867b74ba332dfd736d5ce3078bd2e8ce3e1dfd8e8ebdbfa404ae4398fba43e3f775cea830241c17017c29e87669dff648c6e08f8f872bb99a8b91fdabaeb76e864db3141f39746a1287f5baa8bd1987d1a84a46ec8cb4d66bd)
(br 198
(pk 3 4 0xeb2ffdd5d8b817)
(br 208
(pk 7 29 0x16020f1bc0947c3b7c7f40df6db23f19a7d92752f872577fcea1d048090a702fb67240f8fe4d8756c9adeacc4b50fa7718992de54f0dd92a7f2a8da3d6311aa0cba23ebacd14c190943f4947ec8af539d9d3)
(br 242
(pk 8 28 0x53e3c4ee2040a4fa774fb9adc72a30124e2ffd52e02ab61b6412f43fbabaac9f756951b8c08da58b8db26cb0a772b4f38f88c7af32d8dcb539c5447f0ab7b956aae3c383774b9562f1e3e97213e89f40d3dca8e5fdc558faac066b9734b93f2c39164b8f0485b175af50e1f1cf7e1bfe90e6a5be62118460950fb1087d76bae0505fa96a7acc51f632e60cba29e5b318dfb9575c38e5df3bb2d3)
(br 175
(pk 6 17 0xb6970b26cf45b1bdea4db1afe12953a2a3d54e75c90f8b8253f706baea9dea8cf950c9aacd0cd3c8fa5c6a167afff65a657)
(br 50
(pk 6 25 0x21cf528f4a5fa064dd176153aa758bb0a6b3b95766961c1a7215eae33012ce0dd7dd22f1198bada5c6b0e11bb8f4e4c95a406dcd2a3362e079503d3f9d53b4dd9)
(br 174
(pk 5 12 0xe55d9179bc8123f754e12a065739ce706fc1f3255918b15ea705cb75fa50675)
(br 162
(pk 2 2 0x1c4d6b9)
(br 228
(pk 0 0 0x0)
(br 226
(pk 2 2 0x12e6b0d)
(br 216
(pk 7 18 0x1364e019869ccc8c6d9b315d6c4d9fb8650da466635988c0871c832b7598bfa4b6ed5197c173a4ab3226c171fb8a6ee02f1f0fa0de14ead1c872b4645e2e330c74a1dc2bb45bf35f3d98ad2db225017cc4324e73808d25cfdcc2aee2e74bd44e3f70ee3fd283d92b90e8f8e40e391a928c60963ee5e1fc2ade41187138de16f50fa2f1c9a8c5d72f5179dc6ad3358726f95)
(pk 9 25 0x1568f83159bc58fddda7a23009abd5660faa31a08cc596dad065d1ca3e3f761598e2e75038240f85446024d43243bd5199363345c3aae1785703331b171fd2e5b16e33748df870b68cc126b351cf1733ab46a3f8cfa8fdd0617ae9ccc0579a5cb6460dc7de94a31e8c95dd35a40ec64bf330749c73e8e47eec2a634662dd205da2ba335b0048b0e6a233a58f919c19ccd746fd98837872f15d198fdcee3fadfb1089cb65d4191e4703fe48713e814ba123fa3c978b87466277499c720d1b991791e391ad9834fde9407c2b8fb81fbd4f171d06c1aff380901bacc0a8c3a5c91e8ba45c252cd8dda118cad8dff381c4eed8abd5d2832ef5c55847d152fe8b83c6fc3bce6b025b11fe7b30c5f9c596c7f663cc3b4cee832e936072fe5418c5ae43a8c0ef5da5b1cc3fa919f2a5d1bf6622b487273173f71530e3a071a52c94eb91b79))))))))))))
(pk 6 18 0x473283e174f8f172c03ea7712f9adf39972407deb5661f32bac380fb3bb22ba3fd777e03e0b9cf5a7b)))))))))))))
(br 120
(br 161
(br 139
(pk 8 26 0x2955cb77ac23bed4946cb1411dfeffb98dc3a2bfc9dadb27b0a2fcae370ed68ff2e97e7573930754a5fbfa29814f4eab66dcb95aa234ac5ff3fdcc0b7f73d3a95927aed82b7d9316d4e65f8621a5cd9cf0a218bfff80adb4519edc0c6c4cf1362ab5250ddfe17eea7ab4d4acf3b02f8540ca3cc7539b03e1af5d39cc755fbfc1d364feed8ed6dbfb4b8a614d2f9076b6fe61115cc69698c86b170af985cedab1e62bb2d3a061bfed338470716be4614657f3738af6cc534915ad42474a5b113d6ec934efe89e1daa0cae9d09a5290cff55a672369289e1294b6fc9daadb19e06296dfa7724692fd624796f3e3)
(br 133
(pk 7 23 0x67e62990a7aa53fd6d2ef362f1b839ffc509e8f3aed8ebbe0621eacf2f2fe5dccf987d138de190e3769a84ce1e2d8b61e3a13c1eece6b7571a4056094b5a37ffed32741dfff340c23afe2d61252886cf50b0affcc9e8a8b4b163e2fe57e7e6ce6189cfec27ad39872284f7dbfa1e55fe4e60a7d8bb030f39efa735f815db83a0ef3425ff7577)
(pk 9 42 0x1ffd3adb24ea371fe67568bf1ae30b4bcc3b1d671ded83a1e10ec427c62d8730a5a41f4d939d42355bd859e92c4bfa3497e0c799cec423815945ac5071691b21286b6affe48dcff8eefeea2db0aff8ddb53a814158eeb514e63a8781556fcc78d38ffbe9146cadb24b51fc6ead7fdf2756fc24e32f19dbec2adfb13c3fdea0287975f6657f1fd8516904ac2b759e958b4b57f56fd4a07c0f9b24f9095ff02afe137500aea8a73db03c9e67b0bfe8481f6297cb82dfd28763c0af369d22b146e2797e34885df075f5f2b1e37d99eeacb44676502b048354ee40c19c3be19d927329ca5f219a532a52df52e0735cfb2184b8293e1239cb63ceda1232cf10d2ffd17e273b02ea1291b817b2b114a6e0e69e5f997f19dcd2e0ec3b6ea339cc06df92c78e243395188eefa73aa0e7c9b2bfb14691af1e2178f36c31291b9121cb1e6479ae62cbbfedc7308f297909bec06d849a19b72eec956947306272ea65a26f817141bf1307510627fa4cb6971b90edde6ce61e551d0e5363faa6ffab4eed357)))
(br 133
(br 155
(pk 9 29 0xa57fc9208e051b9e81b49e29b144a7df40d4f33925669ff3cafa9d7f58eae02dfd625f80dc5bb96ac949a9e0291a6c92c2026fb099d7f0c838b1a4df4c40b1d2794f0c58e63c5b237e615c16fb5e0e89ef597ec57fdbe7305017f877a544924af57b300a6e13dcd4aeeb32f2c426fabac4bfad228af27a947939ab87566493fe8c3dbf9421ddf190eb081b56611cd0da73fcce63e611715c141d2bb4ebfa95d951d8aa30565fca70dc9e0339330a48731d13cff62b3e4d667a6fc1d070b51da7019afeb52dfc865cedcff97f0221a17736faddd4bf8189be92bfbd65893d5a0368283a69e60ac5ad989b7a77540718d9293628ef53373b6416bca9f5d66914ff017e4049dc211710da751caf2b81b4577f915845d472488607b13af31cdeb62b0be43d500bcedc57b3121f57d0b74e9df615484f6fd6bace6572df1cfe99056055f405d3845c67579b837b7752ddeb14052795e59e13a815f58988ef205cda7628dd7f1a44f7f8ce575f5b5629d5360b1bffce746731d14aaf54768bb611afec91b96af932b98b3d09f9e1ae10e81c46755997fcf69cb37f97fc20ea2b05eda178997)
(br 91
(pk 7 29 0xe27742eaf7a83d8d8055c038eaaf78c864a9d6f23dd69302ea5c73289427437bcb99a4d6f16908ef7c4925295750ffcb246eefd5381292a4cf370b81710c4f0948bff61196273c3df956a45638de05eff2e348704f12d6819ca8908e85d4f29678122181502eaa2349a84690948a1e8cceb313816eeba13eddfd)
(pk 9 43 0x595c5991bc0664284a85d8a05d472befe752123a7f96c4652192bc9f9ec7619750b7d5a0dcaff362d2ee7c85d696a47e4c713e4b567817af3abb9c6b4bfbf88d8e5b7a2244a77047ad11b7d152fd7f22f68a540fe452eaa392e6e57e3654f8e1d4988c355b07dd1f79b3d7ad431eaa1b9d76e2bcdcd21c62bb4f378e63ba8d21c3a27a3e7a5b2bbed556e237f7d467d796d1eaafb0b763889e1d555afe8d49c04921c512a9d8a05c594a9ec24be7b1cff2bc9e57f6a84a173bd0956eaa34871e93a4c46765b24d182d9cba57b7ecc26c396c8a8f59bb5ea273b2ea5d47b608f973b7bc06c46e52c71a43b4e655f2677adbe8195c54e16c2cf1691a43d7875b60b2db3d43ec91bb7ceb6980ba993424babca5b6df50f689df6b3249743c338100f1f1e4586e5e27b6d540427dba128f2ff842ff36bf77a91ea9db6cef48a54e278bed4edd0cd0c06693698dc8ab713c3aaf460f138d192a9c6e348a351d8d366d3710796d2ef905)))
(br 119
(br 159
(pk 6 23 0x1a6354eac44532c70299d8a84bcdbecc66393cbf2c43ceb0ffe2d371a5845dcc0aa2632d44f7c8725e0671c12b896ed1fcff0795c3babfe5d)
(br 86
(pk 8 34 0xcef45e82129ce24e66a518a8f7de51a79ffc75bd1f20b3ddaa71ec98b7d4e3687f1171448d2b1ae9354ea9bde53105e8b03ccade9dbbf1a88d5383a258e8f8d39ecc7bc3e986b9ea0b3c646ea2635d107faa47c85baeba69e098c827f1eaf21bbd616a41fcb5a2633b0d63858706ed394bfeb1a282ea7ac6e7a1881d10d082c75832ca99cd055306d5f48844f062ff925e6ca99ae5f751c505cac74072ebac9b3430ea12e6d327af7d8af31f6a63bad44721c79291feec769257bd0ce9cafe6ff87fe9e083a2c0fecfaf0ee60c4ff410b963dfb28ba9667ad3a094bed8e2193e5d5a39ae9109ea4c1c3c8aed)
(br 115
(pk 7 21 0x13b3b44bc995764a2f4c7b159bde52c24133f309ff6053fcbf36a97138e5cd0544da83e6751e942eac6bd8bbe212fb27cb36a9716915424951d660da563bedbe3489cff1afc4e2bf886a2397333ba8bf2968d5)
(br 85
(pk 5 10 0x1c65cf472d311805e5cb4c2d13e4c62734a0675)
(br 97
(pk 9 31 0xd75d03e3569b0a1175bd8eb10d32cc735cbf52a87c792967aa70fa27e6a781ef45e6507afe9587d53d1f614b161fc397d091dff72a2f14ca7297ebf9256fcd20f628d45a896154f33a5b1c6b89cdc0f661b83aa56558a06078b07dd29dff0e7fd7e063cc0943dfc35fae733cb4e5205dfd02b0727091c3e3b09d344129681f45bd97185a2063870af2b3fe47f192ebd60f3d69e5dd4a28c584eb1ea15a68f994bd26fe84fa788cec1c7b668933b0a9627638d294a569c2efe929d6633fe4f588518193d624c4eb44b0a4914cca97ea54e82b0e889ffb0aa216a953f1407bedfcbee392e2fc26eaa61545d427678d2321a5fa9e2324b09db3827d3702a4a7fa06b11a6a6a78f2a163924bf35cb3df2fe670ddfe350dc5ac5c627839465cd3d0fbd611c633ff33998a9705611d8d565c1)
(pk 8 34 0xcf0e27cb81f74bfac76eade523c87d54e7a5982ea78b47a0632e2c0fa1c239d81f70da0c40f0969c9735f98f90af086b85b3d4f65078f8ff769bc7267839394a27230b5cf7c97f5b4cc709c8acd74adfd6fb28cccf5a769990bcd332a6c5eb1118713dfda22925bd196f9db6a1d52b09d41d8513e840f52f19be4b073d16270e9fecf599a46fd6bb46c8a5c5e36158e8f9fe278f65914750e0f138d))))))
(br 105
(br 139
(pk 8 23 0x22a053ffe4ec7b44a5578aee7f3055e7f809db8b4d5a1e566d70a3c822bfc8e8efb4b3e3377fa54ead7f5c762062ea23e77dae24907437ab8c2c83ce5818915b563b0a1762b3d66826903a9483ccc994e8f1ed4ea2fe8d3b62a61589c92c2168f54e7a4b65f2f53b4b02ae376b382c0ad5c331569924ec0fa5ab5c6267156839d45fdad38b39fc92fd53a2b918a59dc60515e08464e15eaf2dc6f93aab4691d136263999a233c7b74b4f97351d3ae31a5eb7dbb52d6e4f)
(pk 8 29 0x388851367db1b23500877c8bedcc559e3a8826690eac41bda3f8b5850b469ad06932c2a951207c6a51ed42e3fb1f995aec4f0852d963d59b4e7fb7c0a8fb3c04edcd6f54e5796b6a1de30780209d11af9288283d5a3f82712c72dcb46a098b5441e3fab59e256a37f0e0da128fc8bde9ef5132fb2feeda651e64d875daae016464d96af5627f83c3a04568cbde2761182bd5f68f7354e6b9c6b72718fb632b159b28bc4354d444f136a2117056ae61f9138db5713aae1cc6b367a8e5fb0ac44f22af9a510f998458dba20c5b50b13bd36c3ff301f5985ccf44e73b35785ba875c21621ac5f25773650e43853bf82dfd5252bb32b7c4ccc7d60da2278ca72f6dc3b736dafe35c36be5c1))
(br 175
(br 146
(pk 8 28 0x7f650d628a5af1179cb51c63572bdfe4132c297e6293ce61c71d29385b96f45b1fde6d5ecac51389e348d4342d858487fed2fe0e2189e1771d85e33d7a96c099492a515d5e1bcfac2a8ec51d1c631876986bdee724d7aa73d2d8ff3a7383d883a52f18d257cb1fc144eb6cfe7fb9b4e49bd589ce3ac287f3530a8ae5c3df2e0e366062daba8e5f86b62e36295e9b25f4e0e813d36d9c690d0f5688a7176fa965b0b7621c0f2e348b64bdb3f92d638a2e86ab6ce4b16011a3fdc62dcb76b6ac5ad2599cc83678c18b6a34ab58a3b1e36c4f33b2798b72fec4b43351ca3e485d8bec925f94727850995b294d44e024bbd1ec990c49b696db6a1d0ad5be39d0f4d7b4c91a34f12fe1a0d8f3d0fa5fa75260d02bc63c9ce091e6a02a82ce2fb7)
(br 170
(pk 7 26 0x40c0ecb5bedab4161d1ab8f989c1ca40ae72cb579b62a8e2751b2435a71fdc6207b65292248284f1d36edd5b04af5f9b693176cc0b89c5db7028d63c17620cf30749f45ea3fd2fb45d0f05f1)
(br 137
(pk 8 24 0x1ff52867bfb4d852d428f7192f4761b747881bff8ca171cb17f827a6a454c8bba671c99065c7f24a456a70e1fdc605d8c71c79bf6f1c3aad769c61e50a5ca9e3ddb624ba09244f0b568751ea3854e81febd3a32ae0d0e7fb8c4f2081ffe3d1ab74e8cb0ed857c5525bfafc0f8515ec48296b722b73e89e32cead16f2e1b1e414538c2c3c11adeecb9c7953cdb7b8ecf0b22ac55ac28cd0bb624a5316fe493381b5f6456961682a171a8e51b8df684815cfa37a5caed32093c84870d195b9c7476c571d25f0aad0663e9756836a7518f768fb321f2b)
(br 155
(pk 8 21 0x2948ebc7f7acb1b7c713d3bcd7d2fd473a81c7f3fc91c64c6a387f0522adcea39b96ae72a8c467672178c1c6cb286b4e757ff1c57836ab9c6960e2948e4dbfea250e17ad3b7f259cf293cc729ea34af59d4ffb632926bdb63a651fe5c2ed7e146712d159973e9943b42490db48f2f8c7199d392ccf8503cb9a732f31d4475ba86fe61508d2bd157acfe4b4bb8cba11ed8bb884850d25cfe3fc39d7764efd8dfdceb0253f0986dc42ade39422bf32be9e3fd9c48e6e1b4067c60727924e61d5f6594aea6dd1cd3db95eb79738d7e339fe63077fc8551ceb850d38cfe1d718d9cac1dad)
(pk 9 31 0x5786b46524502808bd1e1d12cbb1e2780ed94649b4c0a81713f25a736c08143ab1e33184f50d123eb48f0f28f12bfb471dfca396b1296b45e0f04ae76998d6c5bc2b7a3d4a5776a592e1237eb73fda66303ea75b1238955a1a3913a8d6f651da0fca5b1be5ca9d48eb4f16a48e2bd8b29d5ee3a74cf6532815a9ce26d9625af19725d8ce2ff1690f11fdba78b76e07d99b623db662a65679fe63972c6bc47ada6d26454156eea4b31f186a4978c0884a5adbd1ece8688f5b31d699e84845c2553da67fab435627ae354f47122de8544f59e055a6cc46f498e40fb1f73b3efa48e897bced2f23d8c57319a92e4b0f755898e34cf12e5c5e4de2ec753c1af4c602a394caa3ad30ac7b7822ebeade36c3e5d5aa3a9e561c0175bd843e8a3caf6ce7a5295f58f2ead39c786871926a12b1d6c39cb96c3ce89c977a2d81508ff5d249d4cea27f0b)))))
(br 189
(br 91
(br 155
(pk 7 30 0x6fa06ae7f036ac5e6c2559b242e5cc7bfb7c4ea79bef917bcda3e16bf87029498e9234d78dc6d9b93caf6710cffcb18c97d3a5db962b33ff0a0af7f13c923499d0350f8dcf91b8b79b34f156f84a975e69c14744bb775097d3fca87cbab32913d9e4b34915c91252e4e57ed8461ceb46ad)
(pk 9 37 0x321683b6c2d070c52607e7bfe8484a0599075848ccb0ecf42fda16bfc196e84a05078317da1767b0e4a56bfbb235cea7f970d70b43cff67e14a30ca8c96f363740c9b96a1f5781529c6c8ff1526ffe365ea9597e4bbf8746e3fc2e1b25a77f9ee2b33d6a128703c9cb8e46b9ff1e7682e19accae21a3e52c2578e947ea395fc9e3de1283c6b9fd8c478b2947c727f83d47714e9979b02a5a970ce3ceae72902e278a9baf19702a9d24a95266aa798c5ea9caff78467f6159b3c89c2a7f705c3ea4d84350331bf3d41edb21aa6c0c5ea714e17463795eb50757fc28189792d1e6b9ffcf11097eea0978cb87f849030ce14ae2d29d3fd092d02a1fd8c3fc9db42d302cb44f67938f9ff8768c9683c5f113cd20977afc8792903e2cb50b9fea9c0a278d733a736d2e1a6bd74f368f8bcc6c228f8c79754b5a14cb88d266303e8c46ed36eafe0628f8145e635fcd2614381cfedba23e4cbd42d16236705f441c3bbe6140865a77abed42236f815318bc4ea20267b7))
(br 77
(pk 8 26 0x638227b0a5db86f231bf008df997bc0b7abf96f044e41932dcd94244c82ff20bfe692589483f209c79743425af197ca08e4464902becbfb178f2d40515e8f756540527a25f696509bfdb06abcd437e4bdb348130daff78f51f197ca0ab94affa30f4617a346a5f608c89ef92ff4a425ff34857af7f815f67cc7d18e9f2825d2bc691b4e8df98c06d785dfc0bd4f5091392446a3bec6f2d3d82db3a523b8ac2c4baf6336d24af27094ff7caa6f7875eaa9c5a84becba8f35c0dafed1fc8f138589f5a0f)
(br 155
(pk 8 31 0x1d434d10d70ac5ac56d50364bad8e1a5f80af3d6f29a9a8525570b47c9af620e654bf3ab1d364e93ebdd9010e853d5ebca23a0e812bc6a4a52c7bf81357db42e4e89e05249d5150eef9f20d7758ca85853aab948758e2780cdbeecbfcdb1ae72029fc0cfa30ac7f9d25cb6bdbe32278866543a52a11a58e75ff8a315cff8fe3cafe2759fca53a6ca6bd6e03376544724950b1db6dfa5018bad6e7f80cc435fd4a3996ad)
(br 146
(pk 6 18 0x792e859f2b7863ef5772a5fa060c7e48f2d0b658af8a84d881f3c324f5febc5a56edb9700a48755aed)
(br 84
(pk 9 33 0x4f7695d2c7b5e931a83d8e051397f13012d784ccbed189248571448bd7f63adcff5707dc5796ed07865ffe26310d4a7542ebfb1d29d09169214128250c5922d2ffbcd84cbeb8ac163ce7a20b7adb870dfee82de85a0e8f933e5da7c8b17a8b745a46cbed0b9257f37806d6d926ca5ff31e311b24bc28151b56e5731fbc135bb4efb4ac1e4f9728a5d7462894ff25a5f82b42492218dcd383dd4c2d11b2a57d81edd0bbfeb7e27cb86b2a51ad1c5dbbefb6150b9d40a7f8112e646abfa313fc22a6ef91696af551e58158b69a170655ff31e6157e7f80a8870beb4af6154a3644f5ba3d7f42e391a038b5ea274246cadd7d6281f3fd2cf543f227ab44c3d21abd42690ad27a96a85a68f8df8796ad2faa227f12bc6befb4038b2979b4984d29c6cadda71b924963542ed0c4f79bcaf053fd0b80afead57a3)
(pk 7 22 0xb7dfdf89372d44327bec0a3ad196e651f31b0874ff4b92e16612ffd8b9e8146e27d78313aab825ed6ffc851ab992d0aef90e3cade16993fdb6ddbe81b99f92bc76fca2a9f5ff495a602050e493fc370a02aff0b8056d3cb9ed7a9526bf81481968e5a6272fe2d3fc6924f91d15f6cdbdf5f44c18a1d538b479462dd3df92fd7d138176dafe495bf6113ebcfe09815dafbad))))))
(br 196
(br 77
(pk 7 26 0x1b926b6ef9095e8b7c6efd1515c467aba2d93947ea3d56e3e648781716eb41a647f295bca30d2e8d73183cf4b4393715e5aa347d4aa7adc0db70c53d19366307ab5e96c58aeb716947b64dbfe452dc5a3dbe3fbb41e267a8262ca4f7c7d8e35730296ecc819cfcd96e432483cc6271240b8860f8f0ebfe69)
(br 91
(pk 9 30 0x28a5c13fe48a75c296d092e8e3e2239c62796c0dab7364977bc25511a405425d7364b89e5d7f9ffd3925069a2e6cbaf913eb45b3d6889c5b027111cba97b7e4629703f6a8c796c813ab4ec29761711e9b1e588402ef7accc6818d21c6e02f9211cb53506a1e4c5e2b4cbfabfa3d438df1d6e2df1a84bacc6580bacfeca25b7def92d5c10fbf0c8b5bca59e27a0658d787452ae195acb8d21db637b4e195b02a2db1a84e2044edf719743c678240aa9eb3094eadb7a89c04693f92c97046172f126471a3579a4ad272bd74e3c658813ff8e4b2edb9ff9d03c9de31a4a5474b10dc70a71adcc6df1fd2eafa23880f9fe633e4c2a5c2f1ee6cc92f6fdbebf975456e3fba80f975715c74b49304df10f0318f094ff23d6a1d4202a798ddae303dc696fb5b8663d6c32e3d399e335a0e83ef95e7f24a50fd896a3cb8d1f1b80974252d1a4d7)
(pk 9 31 0x2bc5e0e8f8d97a8d68f8b4edf38812481446616897ef407af5725878f7b9f45cb89b10b4216b62911a84344e3cb8c9205dba0315017478814ff455f627078f56eb405f7e1294ab5bee35bb1b138bdeaa10e3d11d102e5b013226c793263edd7a85c98efdef3d02e1cb70252dd62f8e0bb7816d3a12fb7fdbfda76d102e690a3371a0f5d1f23251cb058fa364ff0781f63f6946160e29c7029e81ea3e141c3e850cad9a65d29d3ad0964baff207364ed07c2e08e5bfd5094ebfe49118d902e37a4efedd3889475b7f2e2fe2c6b7c1ca3c17467ff6d69c6ba0703f0a0497fb05a5d2edcdf1a55f4425d4ebd467f90aed21280ccb15a6c8a848e4057f6fab53aae5a13d2d6ebf97e8f638c82efcc7cb8f9af5725f74695682cba396eb7d42218bc92349ebed2c3c4cb79a707e484afb2b56c92390e63e0264f1993da5be3cba371a434d7)))
(pk 7 17 0x28e5f83c27e4ac51e51c753ab6a35983abf844c0cca756fca46ebf96cb84568cc9a4a5679fdc6c6f90a623c227948dd2e08ebc74649ab6e581199e3d39c6c2352f15f6fcba819fc961d34c120904cd11c69434d141ad36c7f5175))))))))
(br 170
(br 104
(br 165
(pk 9 33 0xbda72e7d63969bbb148adb3ee883d5ae37ca125f0701ebe04ca289bb6d66cf1ae19d58bc8dbec237b30dc9dd636e2aedea82963c4434e837b70dcd4372f5c96edb23008b0167dff42e1b9fcb95f3d95754a2e3f6515bc1df00a0f1b80bf756023a425537cb88860eff9ed3a7d8ed185fc91e8c9d274dedc0a5a9741f94326de767cc6e300c725ce0f26cb50ed1ac5ff7c98d9cbf8583919095f22aa6ed2de086eeeab2c1bdc944744e5cd1a8eed1dc3c83b6738be5944fe58b6edd49030d73bbe6fe6b1fdf640ea636a935d5f43ea3e084be4e93b087fb647f662dd55a332538833a7bcfeee5b9ab4cb702a3136e75f1afecca770111970336a5d849db3c4dc0566e8d86e8a31afabfb0b4f8a6731be45e3fa0d8a456e9bb99b4e82ab71a888dc4be4b5d28fedbf927c97481d12280b897d7d62a8d1982992117d9bdc80a4b5db10419794dd461bf13888e5ab4ef9228eed382ac7fe4128cbe02bf96b2da75caac0afb1d3242c96ba3f9dcbe1e718b902c70e35cbe229fc51e596c3b64b588fe33e29239ad72ab36bb6433455ba33520139c5948bc46a2fbed0d77c93bdafb33c74bc97f96b155d5af)
(br 153
(pk 8 24 0x25acb13b4c15a177383c2d5a7b12f9906bcee3902a176989df2ab3de02167df3b725bfc1f1f2acfe1dff37bda72c2d9eb9117382c2b094d4b7411fe88432e7ec42573cedcc3ec55fc219bb9caf163b82497eb209fc774d83d9bc7dbf44961e57c66a419e23cc34a5435e85d474b820f0b1c906adc63a1dcb1bfe6395156ca4da769bfe4292f6c47e59bf32fbcc8692e0ae4f66df193a48e6e4b5fc97ccbffc8dc970434f6e31d11502993fd0434f6f97188e1739d6ade8c7fabc15aa63b326fd10d4540fafe456fad315bcf4e3738addcfbf90795e57bb1969dc8ec3fd15cbd9ccee0f2471cccbb094771fc3aada2b9ca34e76af4240a233ff9ae5c6d30d25ae43cc969c09ec37b7a306f2b28e796e44892371acca1db24707d5e1)
(br 156
(pk 8 29 0xaa1d72a3a17569fedf1fd060ac1e01db1bb0bb53e57bba3ee2fb30db8c65fee4cbccee0be9555bc132c6640ec419f6c598def179ef848f93197e198df9becb13b467c57d0bfcc2d6a77016a86bff82eb7965b8d5da7f81f628e7193ba8eed7ca19d8b9f161213031fc81fd907725cbed8c8605c1209ba7ceee2ff9ccd7c1b150085925b702f1f30dc9049c15a0eac021a92e3e47c340fea3505b7972a079c05ffa048be4b8fff70b5961635026368d7ba3287ebae47177dad323fd24b0102edd41812fb5cb2a24976ec676be46f84fee071cf1702075f7daac86b96131fbca3270ab21870d3df84b524731a570674069b8cb0afe90db6a9b6ac761533eed609dd86f3bdec2c5039ddc5ea1bf1b93adcdadc955a6344b8faf86f07fdd19a9)
(br 177
(pk 4 7 0x5555add3e0f2fb7ce31d)
(br 141
(pk 5 21 0x7daf0d7db5ab5b7447f0243adf4fae41e55e33b9466e02e2354b)
(br 101
(pk 3 5 0x7fd85036d8fec9)
(br 146
(pk 7 27 0x18ee40b2f339db8ff8f9ecb79f7ac032c831642994e73d097bc65a6578d18c1c0fbfa3972a4e11f6d56fca7b823284b4d0311db20af92b7f7c276eb80ea06f9094d61c720336d9d8bdf6dd115dbc1d8fbfa07d8446c1d856fcf82310dbb7c67d0c448d12e771)
(br 161
(pk 6 15 0x3e5046e3ac93eea80b6e8199ed6b10ddfe3f9f7ff1b8a6dd090867f556f8174679e4558b2799556e5be151ab4c3b63fe5)
(br 106
(pk 7 27 0x4ee50e7386611733927ba44e11ff050accb0b913b5014c8c7eb2bc83eb1960bfe7fa8585ac8cfbe265b7b4d955ea2c305be7f82b197188da6e29f7ac14e4db1548e79659eb30d13fca31f31bb2bc69455e020e05d12cf160729e732938dd02be0173b92e4a21c34ec2deba3)
(pk 9 28 0x9d6e57adc4e3784ab7b253a0385c9dcf358873052864f3d8eb79ba4463397bf293abe0b1d7aebc4355bdec71ca56fb1171add42c20105233de5780bfbce58653523138e435025f11b054b6fd51579add6661d2adcd1c33f9d5a06dabe5c6054b45258755a277ac1c8a0bab760b1df8b5bf30291554cf7f9a7fb32911062e586f85eb770eff3c4e636152477f730fbcd8128cdefe61bffc8f8b05d7b1448f8549f6c533bde73b7214ed2c46270d22b7e7c3b8debf8b485b258a024547c37ab2fbe4370510f3d62328af47cdf99bfa0529cf10edc37a38e737f593a9f1d3eea9d9f6b7411fc8cc203c54ca455ac6ba3a751f2d211c93676623582e7bd676358b1ff22a4355cf1bdeb5885a91ccebc743fe9f3a21df0a3e45017c85a0d6252230d699db9f12afcafee34255a765f0d49ccb43eb164f33fd0b82b7ac852a9920810095b444ee3214ce6e734503cb23f6ee2d30d0ba3))))))))))
(br 106
(br 112
(pk 8 26 0xa27382718dc1432dfd39e94402df1fe0ade51ca0534fea077a45818df0ebe0cf079d1d7d0a677eb7b3cfebeafeca5f6281492454e9ebd724238e6af81cf85d2fb3cf58d7f64815a7ff86457c1df1d1a7677fc5edf51206375fcf67a11ffa36411f140f84c64fffb0ba043c1d64f1209d84c3a7af5a12bfb28e5ff511ef124a7c58e6bec2f5a3ee2055bd0933b25f6417fa7c1f5410b985a36ca705dfd0919e3ec70563fa32520ae4d1f629b9da7c3fc5473229232d1414553a85d7f3d9e8298ad3fd8a202a102566f51977eb7838594efb1c6ca2ab505fad7d19e8e1fccf927f98a456c9c2015ceb5d571b7)
(br 72
(pk 8 29 0x3cd1e7adab9d6e0cbd56e22edce0e5e57d3d6d4189178df63b655ba7dce327a7f3771467aaff891c09ab9bb398063f95ff1c8042b8257b9f18ecc98fa6411a652f3bf16450c9df383395ff47a3e5a9d858171786b4c8b460048d04d742423bd16f0d63888e423c172ac2324573877a8ed7f4fb9d5207da7339deafcb13a3faeb9d7f35b15b50567af576aad69cce627f0ce90a9e84c8ace33856b692f273647c95b519547ccbe3724add7d23322056b2dccf7f51dff0d941ad32e2aad10cee706e4aa0de5ce8ccd728ab9f1398a6e33182b5688a2ab97d8fe45555f4bef5678bd477161070f11fcd3a8cd3e5f33e09eaab15b57b)
(br 76
(pk 8 22 0x2ddd97c1d44f4017fc11d829c6f651a08a67a84a3d472b6a38c09ed04f4baca85c93a708cfbfe4ffd9143fd8d04f6bfbed036d51522bfed3a897d3e7f176dc6489a229becff5fdea3fabddb95664996f95fd825bf394504b57b1eafef8ba3fbeeb45f28db96fe3e22f87f7622fd878cacead0266b7a927291453769978accbfbe3fe198ce5faf07d52aa7d03650df6effade49415681f3b00878b)
(br 196
(pk 0 0 0x0)
(br 68
(pk 8 26 0x2b437ef4ba53ff0bbff762235ccab508f2c5f3f8f5a4d5059da29ff1bd125ab59f7f611fe836e145addb94495f08ead5fd5fbe22aaf973e5ba8dbef63fcf7c618675acedf6375bab57f4fdc9be1e57b7cff34e77c62eb196f5f19c268f47d151df1db93efb07a2a7b372de89257d231917f777e92847962772966cea22e0619e58832ea96e49652fef808bc4b1c8acddf85c0c5bc5912c65bdc9b8bef7b52583c666f5a4acf613de21d92d6ae2b69fbf34f3d848276c2399f4249fa241dd25afa3dc5c63b0f3099995ea25faa41b90095f05fe65014b0b3737d54395f7b1d)
(pk 8 27 0x732f8c641764eba68cf511c67be9ffdd39abc158d74249b116783ad65906fee6041c651f77ec222cf056736d3b6a7fd508c1c59c557d114b319fea3a757cfe339feffa2aaa3ffd845057045faaed69ef8ffe57a737fd46bfd11d88af9cf8ecf7883f977998d052db520ef85afa11cce45e312467e69f7100f18ce6ca857d0cfd9d8cb3ae33b7a9c6ba05cbe44caaf2742b23e2c8354771520f328ccbb658e9c65f0c8b1ba3ce376a3afea3714fbeee4119f1937f997c6ebe9fee31fdec51f3229e924f69290cf8878dd6328f4e34e03f94dd63823211a269e848ccad39b9ba2534ef5daf51ce09a7a33bf760f66009247ca0ae58cf3a3651f511944b8dfd228b07fd3bd8be2285c1079da7d477303))))))
(br 102
(br 105
(pk 7 26 0x5f96d351bd42d45c6ed33afbe298aff1277c35e8e46de657b59c77271f93d98aa2a991b0b19ab1adc42632365f2df22129277b46bfd8cf1e3154788d71467434eee316a0a8d2ccf3e16888b489d0b9da0f33eee4e37b478e7bf56531fee6fb33a3c6b90ca25f25cfbfb91b41508cead7138cb5fdbe73b92a71e2ce7567abd88d88f62fbd0f)
(br 109
(pk 5 23 0x51bec3c6a7f8684a0e7a491b815ff09a17712fbe4fba27b56889f33eab)
(br 145
(pk 7 23 0xed3d03edfaf1605258b4e968d5859e657a05e27385ca3fb3fc57d887946b7ee89b5176730781f62b757c37820bb93982e0e9c2d42d9cec837233995f4cb8adf1c95e0a85f8ac325a85f19058c5fab)
(pk 9 34 0xce07904cfa3adfb0177c1c2344af139fe29925da422edf77107ef0a57afb8c2e85d65b93fc239daa6176745ef78dd268a9253e0571e9c72bf917fc6a54f0b05daf52907f319ce2be664b916699741c087d62b410686f7c1630790a84b096a1376a8c51a6cc65a0b6177699ff761979b18dd46ba2e88bd796257f37363b59509164396398b796a3edd11f684e5892be0b776d5c6275128e9d72053be218f98b929f369dbe2d615cce0b6b3abfbd44e73fb099cd7ccbda4b3732d102ab4b9e34f9ba272ff125a0bd38947cf9c9f7728defe40dcc677902ec279b8254c3ddb2da65faf3dae5a7510e72ebd72df2628e86849fe736d383d6678571ab44bed3fd155c9d815cda76ff146c490bb2dc56f4374b755a63377d837e36244227448f2de6ebe7d727fb8df21067c6ef9fbd392e064fa594c77ed259dda70f3d804835e77ca76c7899cb42ff53fba38c5e5a6257853d3b6ad77d27c5bc16ede21b943ea56eb88b0975d2636e97cc306589d839e39515c9ef1406230ef86eef049ff914c4e69dd9fee60f08eb7974be352252f50b1971ab059bf04e6fb4f81f1914d8a0f71b8dcb4e17))))
(br 84
(br 105
(pk 9 36 0x578f5db2c6b9ed6edf7307853324e2f434ee5b8cee7b7d83d0572b73fc8619ce32c8766079978afc57814e32df64fdb92f98832c87925129b1413b39d2bd1e46cbf01514ec3313aa3b9b7f2443ab3d505f6b708c4d56118cadd1f09a56d31af1e525f9ec130fb787b8f96ff25667723e581421919eb58a9d783cf6b7737d8f7eae7712959c66358315780b8f347a257dceea2c299d5ebebde5e64ad38a4db289a39cefeb95bb1473d7cf95e091cc86351c82e8cc16f362ce8af7aadfee26d5b055656b88175f86be7df15a16f31aa331c97fdfa084cc7d251c655a739609f481f0f79efe739af7cbf8bfcdb641cf7fefb316e82686d3011cf7e23f9f3dbc74969ae7302e82848bd7206277e2b704eccd39a7a9d79cead19957bf4210cbee34f9dcecbf5c878b)
(br 95
(pk 8 23 0x15e5d23e761bd9db97c5e2f8bfba5a007257d7f69bec5e377a18ebd4203310ca4057f1cab5c631bb827696a77c4e27bdee4a7d5a23947aa4beefd6f699d80b985f6bd6aed2ad698efcc84bccf472b75d412ddc5cdd366f51bd188f45506495f1b88c26ca5bae9ce0a7fe418d2682bed78dd743566ad7da7ddae25abb85a23c687a53addeb2ffc6062e35d316b4d607d1d3a136f7d79b8d723e8cba46c046bafe76fa7506b7118bda663e618c3123d15a6df7356cf9c647f3651ae9d09bb53eaf760147acc466323eb42647aeb9ffe2bc0b83f9c922f39d1b1ba75cc6ba335f008368cbe298381e0f9da328cc34b78e72a8e0487d7bdfdd42a46b90676a3e93e70fa5f17f31e8e40fade3237699a9df132bb9ef26c6fdc657bb568e608b)
(pk 9 33 0x739836899d62b14c1dbbec4e7cbed360ac825339cb482265f628d769a7dda0f0b39d29af197dd1ab4ad7cc78f60e135fc3782675683dda5f7f81d5ed35150f88c92c90b169740bdb8b42d66f529236c77ad8556f305635dda9f2dcdc528f0509aa6ab14cb7c507f19f69f28e3deb24affff13a33c17ad29cb52f839acc9a21633db96ff284b4ddb5e5c9ae7dc796fc62d56bd07a1ef95aab506e607e48dc2dc7c42df99933e8a8d77a8f575a75e59dcafea3b897cf6ed2dd444c9d371ad49c5fe0fdf324a33b87b9be4b7b34195fc630b5f040fb78cee22d148f5b8e76fc70b89ddf35ae56e5d1baadf6a3413fd7d41a1747cc68f0532cd6a835164f357afa2beccdd8a35dda11fcca47d7bc6bafe391b838b0ee770bc628fb45abfc6bb397f339cfda35d8e59ad4c6fb7a719852ebb2bd46b94545a8affbec299da491fcc46050ec59ebef897207d7ce338dee38781)))
(br 105
(pk 0 0 0x0)
(br 115
(pk 6 17 0x3141fe6efd8ebe8d9112bc8deab938d74209bd79fe1b875fd0bafa3658ba77d80f5e0af7cdf133d8cea2f559b99238de7d47)
(pk 9 28 0xee7b20d7c83027db1d95d8e67f7dd13fc3fa74eeba73228b0370c488bc1d8e17d9b28af3fd081fbf088fe5d1b2c5d38460c03be012342e57a2becca65fb0295e6f3e16a3c11c79c3cec0b14d61ac21300b5ebaca9d0be137107afa233bd31827f22bd444fcd067f398f41f8ef8021e2fd7bfcfb0de8bb9c4371466ee60f1cb4c582da32151f7db0f68bc2794a38f01f92490d26da63927dc855fc2d74ed072e8bbbbf223174132145838bdceecc63b0b50839361c9d9da1ca5ef0d094cfcec511b3cf57c1f43be637af77960de8c0f9ac254e915f27a1adf070b31a3cbf7223e8cba11cec0fbd4251196a7adf512fbd8e63faf85a89ff561d8588c5a5ad7b9b740a47af924b373a32bf244e7bc3cbf28fed44eeab715c9ee7c731601796ec1cff6f814bf7399c7f139e9ed453e7731ae6b412fde02a1ca8a8cf8e319159e9d00fa5b202456733f2467dfe667be7fa732fc048b85329ce58b19d46c97cdc8ecc9e66b39fcdfc63f35a814f0aec052508e0edf1fdfd03e5f7c814158c76be637d382c96672998e31cb7bf286f8ccbf1ad6abfbbd79ed5aab83ff)))))))
(br 180
(br 155
(br 106
(br 145
(pk 8 23 0x19d2d554598eeb951238cfd83c7c1cba4b1d3fc0f5407965db717694231d60fdfceb9261da78cc1d07a249ef86b93ceb89f7972b31e5292dcca74a4edd5fcfa3ca56e54ff1ad09989fe5535fe8ffe324d95841cfe2de947565029af7cff64bfefb578cf7f03a294aaf3642d233d2f3039447f635f5f6af257842c9e0702becff57ab95476ac08d989756f97841cc6eb94831cb3526d43e5206dfeb8da773e9152b84714cfe7f51f657f92c75d9beaf31b293ba719f257d7fc8ac57d9fe3fd92e9e31c74aea3b1d55b9)
(br 163
(pk 8 25 0x1fd279ad3a3c8bd2b5f51394e7152df144ffdd285eea3a99414c8ce9f37d5ca61d03a9de2b31d68133b7b293195b42057acca641d7faa3398c1c88ce65fb26d3a0aca57531815870e83e0779bfaa162a8d5444df9f0cb3d785d3de6231cf8a5dab55e238cb3e7535afe3cab54a27a4a94e937fc9f07ab27f4e397acca8fdb89fab972ad1bd1ec27a941dce7c655ead45076abcc4eace07cf68aab44eb3e28cf4a4557f181cc9b2b1afec2893d3a996dd2e44b743132877ac26e311149fda544bd89375c1d958cf669e26562eb2c54a503f31ba4fc2ec2f73aa047cdad935e7f)
(br 172
(pk 7 19 0x5ba94c62f629f72c1fe252392f1b4995f18a5c229aabcbaecf671dc84955f302948671b7333dade93463be7dae54a934635a0cf854ec8aa4c6f3da47197352c498d72adc90ca31466c93d83ba52652b7df4197bc9cf2591cf6e66077693316e4d73146ba9402aa3cad18ee81293123bd92beb94ade4f)
(br 55
(pk 8 24 0x9d32728cff656bdb4eab228fe7f811b3a58ecfec6169972b9952e2a31d68c6cac9a5275f63a22bfc2d21fe94ff0ee9c350e31a9e6be8ceff8b1a75fd13cc0dac955dc89792a3995750882a973fc7f5684f9f2bcb48e713ff18d15964b750c96a569e7ae318c60fbde49725d6d393264b73a3cafe83cb19fbc9a974262b9383827fec7cebd69787cafeb91766524f4e275bc791a85a5f2a4ba9eeb81f5b8c9e89cdf82ad8ef0f8c795d71e916b1bf1ae8effb24ebba1aa9eeba3e89374c8d71bf2e8f79cb2b0ca93998cf445e351814ff7d8d75a52972bf26e5d63d05611a581f0b1bf5bd26ce11cff718a3969b32d69cfec23339fc37569395a8a4ea58fe29936212285bb0959aa24446bcb6efb39ab92e9b2dc391f761dab39)
(pk 9 32 0xca6719648621d27f4e26c395e1592c1f08e7a4b7f88a6fced682f96d3b7c4eab5fd2e7251dc92c588aad7b1fc318c6537fc6614dd9240a46c6ba381b48ad58d7ebc8e165d0d6fe88accd557df239691acdcffa2b119a5c44baf5bed72373199f23e484f6555a5591b5525ca64951c455a08eaf6fd251568a3fb8c3fcbadde863395d240555033a532919fdcb12f252eea036ce832f59313a99dff51cca915abd7f7188815c8e96ab4e8e9499556558c67fa54e8c72e29a587475ffaae31d09d42cba0718e33c909b34f96311e4892e0154db1a58385c87c3507650b195c9759f48c46a0e8faad72325d890e49b2e88c256525e3e2d4d4aea109f6f1d9e457048caba859ae47c72a64c7fdf73a71db85a77cdfa52bdfe45551d5989fe527f1fe7b2fe92a752e49ca4d858155c575d18d959257528fe0c47fa4d69199d49263975a4676f8925c8658eddadeb04797290e9d5ff2bd1433f1bfc299ff5637ede947fab8d6a5649d59445672b9ecba7f0ae53aa52cb7bcf3)))))
(br 133
(br 112
(pk 5 12 0x3f5e75016fa0d6f470ea955ea1017bcff278caab8d7d)
(br 146
(pk 8 24 0xe3a9f37dabc9dbfb0a03a5df23c886eb8ae552519d850d9275088cbec902b3b7d84d66302c522b6a3388e757daad288a1d113aa5df602df131e6833714bc76e732a8ea53afe4533a0ceb5b80d1cda9d9c63b5a013a5c6025f0877f6b2df25be011d579cc1c65f2fb6fb24f585ef11169aa52ed4556b529bb7d4334bba645c7f93ea3e2f095946af7b998de25d3ed2bec4c43b0ccfb7653c239de48a7af30dfc374b874ff7331efecb49fddba0e9af2a0746e6be6fb52dbe746ed2ab4af3737edf14e66fdb814b7023999aaa796e440913bce567386747043f796ec67a9751d8a6b55276be4a4f)
(pk 9 31 0xebba0d7d0759dc67369c92f19ef671950a3a1979a514bc6f60e824a9a3607676b4be9cdac57bad26a3297de3cd872f9ef986f5adf3289d8d9edbe3fe3e7b7f115c2f18f79a9edba6bc33a39b5d093c2bd5bcc9ea5c92743fc9fcdbe8950b24d7470524f5f27415257ac23a87c23fb276fe02a9726a844fff34903aaf7dffd85f24ed1888ff2197d7d6fe292b19dd75ca5d22d2f36d6a39ed06e346d0cd0a17494e6df6feb257d5fd4ac5614a62f9546bc2f34504978e955e74b249e0d49f54ab42579bf314caa8a2779a48c649fb1935fff2ad1d8a043b90b8625232958d653a7e653f7df63bbd86f84f495bcdaabe4ba19feec810b5bed7f1e58695ef44b16dc7722a1751d06b719421f556212f27b62b8dd43ace644f93fa92b9ce8149f5ea3a171f78a071127b7ddc533edf211d920558a5205324597)))
(br 139
(pk 8 30 0xa33e0ad5c3a32929ac9f231c97deb69ea80a4fd293c529211bf84f33cac9fa3837e9b961d73f264fffc9d7f9f21543a752d7feba563c8146b94aa9b617ff98036d2a593e15a2a45796b4055cc6f5fdeb61293fc3a95ba9cd5fc671808d4e794f7742b9d6754ad4a0395c6c36e1d7931103c7dcc64fbad3de5e5b9c89f297dc66e08ab4b9adc72759ce5e5972bcbfff427d0a25cfa22116feaf64e14c2e6ff42e036916b40557db8ce6621d5788fd974ff4483cb0f21acb5f2bc9d57751368fb0b1099c4f8735aa35924e6cfc6ecfb32947ec27aaf308fd72a9a984ccc75f9bfc7ff1995c64e4fa7dcf4c93d1aa6c1d52ffc9f2f1138dd52eb77b)
(br 113
(pk 0 0 0x0)
(br 115
(pk 9 29 0x7a6762b09cf74c50dd3eec96ac90df6afb29adf9f210b7db523346ca52ca25d0c6b255b49f3cc46fb2454ff55af22af240806955f280fb2a19737bc0774a1197adbe11c452ccebf8d5bae64b65dc77c2315d8baf3d8645783a9729ea889f67c261607767b5728fba03f7f6103169f9d5035def7b9407f08b4afefe948a3965cab529b945d823772cf6e6ea0c86ecebfd291590a9cd95f189ece72e8cc836b69ca596a39fd9f9587b0cbfdeb248ffaf3aaff4a961954eee8dc436d40f82b50a33494d63fe484772aaa73763be2b4e23c6558431947b8ae9d9880b8d846ad61bb3aa847e696f36f5845643fb6f8439f2df8d42d235f7cf375e6ffd9cd6f3b8b4bd8fbe73f3a1156be6967b3bcaa9ebd6f3611c04ce9f3e4ddbf7f22a7669f2aaadfaacf61afbfb50ca6a21b4ff22d276959ec9d323b3db74a64c46d9d09bd6caa863322a0c57f4bbcda330de752c2d27f66213419e9952dfefbd74734ef908d84e2a11d25af51d6fdeb016fab86e64b599d065abe554f422e134b1d95fd635fd829567b08e4c4dfaa773b656d4d66d52b8667cd0a0e942acddac379d6492eedbecaaa2252d1c35e5386bcf8a5ecaf8cc6755038a4f)
(br 112
(pk 9 34 0xaff7a75296a457ad7f46657455e6df7ccfbda9cd7cfbbe858d61f7243a4f0560ee2a74058306e0e83dfce5ef61338088bccfee2a337fdfe7341a946453629ad3a77df1acf24bc48c692f925c573fdf6a2091fcce5202bd262130560155dac77a50311360ac952bde32671389efbf909e97c209d5d7c77318fa1b81015ce8e8ce1d2986e8a13c235731812327f87467450b41f322af9649146e935e10cdad9f7e67f99d7d191146613c777fab8373fd1294080b06f924a25f7472df95dbef92bc15925f5fd7d42e453dbfea3a0dcdd445248e6afa74e9fef5be4e77f4ac158880acfe9d6fbe40544a37f051afec0562bd1edcdd4515f5780915f6cf5469f99a7af3b04f6bc9296fef9224149201df19d4a8a13dec3fd5295fe22be9d78ca554c1f4af44223a3deb89c7b2e6fbacc9d389f72be333ada7339d8afd713a5d2bca3ee8b2aa6eb8aeeb28b389c9e4af08fb57e609e952e95bed1992f7d448ae927f1f66fcb8393ce6d473faaea101514923ca27fe5173e39f)
(br 161
(pk 0 0 0x0)
(br 82
(pk 8 28 0x4e814a423760275ca1f4be491ab748ce56457d83b7f0fe6e9f18bf675418dc8ff39615cff1f7fa1fd06573fcf4df8732780a9311aba59cc1513ee6e4b636d4ea5d2567f0129cafe83e3b32f332cfe140479717f33273e9cfb95fda10df8fe5f67097768f949e9a8741581f0719338124e12398f86d118dee62b979a7fe81c2b398faec92b449fc9225b26a2a7f6ea7f49c05684988630acce76e72c6174f3e138b77af)
(br 81
(pk 8 32 0xaed3ce85e19512fca5defce9387c0f189d651c2843e0c4e2b9738ac9c9d46c35e9e53825cf636ce974bfa757274ba530bcfe6d4353ff641d49772333fd85ef2fa567bc7d3149e3783135b8db505649328e919eeb184f6d5ef0621d4a714dd91fd3125ca24f2b8a61f4a7e49704f7761639623314e743a3ff32958a2c4c594093ae6fb2482bc93299d951537725b202fb5fc032cca8a9cba3ea15fc5a47ff9648472924ba84f45af)
(br 66
(pk 2 1 0xaa57)
(br 97
(pk 9 32 0x1152c4337fa85ad6fc6a359fc9e16831af7cd39fe3ffc84f5fd141d298059c032c0368e9132be42d0611deb550ee14f93387f4ea5d2cdff9a519d6a19b7e17121174fe6ca9824a9a4f31acce35cb30da73622fb7c925424bdf7c914b96fa0eed4fea8925bef9c513b95d473a513d6fdb55f5153a915fb0759c2393a0aa14b557725d2e332330107d017f89c761cea22324dbd60ac1d637da5c0f8fe96833d123b24eac299c97cc052525c3805b5a55092e0f974f4c7941d2f3fae675bde07cbfd289e322eb194b2517aaa5bb87518b534b8f2b7afedf07dd29cd6277be74eb0393ddc0fbd57acabc6555f119cefc93a658ab7deb02b24238599f99cdbe048a8319cffa735cc28eebf9d86ace4bca2729a532ef99724277df2a614974a5f0524994894bce7c630266ac9276586a0a5d39bfc3fe9dda893bf63b9f28fc8056fceafba4a731d871dcbe9c8a8fa49056672767c8da84a4133e79a88a67ea805da9fc0e8665d056929481314065e52a64b98d4394cacebee7c99e8bd2741d2e961e5e954fe4e9a957de5d1e81f28fe353b4a750b19ca93665a5be9a725fdeff25a2a2ccbcddc3fe7423bd677295eb0571517eaa0cd9249297557)
(pk 3 3 0x18505aa9657))))))))))))
(br 125
(br 106
(pk 9 23 0x144444d9cfc63a9176808d44fcd2d5396cb739919aeed0eaf13924f45ea27527f98cfc6769ae07b7038128b8e4c96ba52ec7337a3226d74e3a3426e88cc9ae05545eb62a7ced257bb0563b57195f70e65c6c1afcffa3279915fc7322f5a8a49142b9a91545ebb71da94aec51aeb71175f40f75972594bc633cf8bd2e26b6ebc67a7fa335783da63795fcca2dd2257d4e2df689c5b5d14722ff8d76e26ce66aaf290ebe9d65ca2972d9d41e7fbedfd3395dd853bf98a39f695b54664f7d99d9229bfabecf8c65d7fd5e7fa5c84cf898eae34fa4d58f51178dd547072d5152ddac6e119d9a189ca26876e4f08d2484ab96eff6996e71baadbfe0ae5e75e61347cb9925b51c15b4cf51effbecae5ad69925f4b5a57699f0bdc61ef656912961dfd03e2b91466351ae1319359d553d5)
(br 94
(pk 8 24 0xce963e54b5ec957228472aeaa8ee642a025d2d9cc0aeac3c0f7b71a3c02bb9f35647f186fcce72d472d8088fc5b70ab57550f4a4b9ce3dd70136b457ce3326bd1e0f39b2bbe5ff1e443bef122a7c65f0791b2b9dd55923bd7809ae2287d582169d096f86eaec532a7646d1394d1c0435c1544b6b717c451b4646b9ef245f671158b56a2c23ca5683373bff2eb14e7b229cecb6b72dd9ca63d545b5119dccb494f1e7dc8f18a1e419ab838216d50908ea25b5bfab5781477b716e6b95dda7767016946719fb5cca54bc62bd9d2e5f3bcb866315dcae2fd525c1423a177695ece8f28f197435d2e575b25dec972dbecff41949dc93473fa22a9995552b8dcab8f0f2bcbf2c5b037d)
(br 104
(br 115
(pk 8 20 0x16ad398b89bde042570179b0e4564f9eda7c50d72b1a1bdb7cce1365437ef794a1cbc9d969e24a56540f976a7183809b5a579b7646a11c26964369e0cdcab9c239955bf31a8e48ec53ad26351ac043b2a7d3107b6b2f2a3d580486136f8f6aee732ab696e826dffebcdafe979210c6ee955810abada5d92f24c4855baa39112e353d03898096d26ae2bc62226eaf22bbdb0886b7e2d2c526265633)
(pk 9 33 0x3d8ee4e3900af6ec84895be352dbd62bb250b96a8ad5b7cab0845a4ff228aeee84afa4fd295ed72ef53d16a0f17ade6b7b2d93e75949eced5ac9a202abdbe0483e84a354af270e96115ebaf6f83cc6c951ca2634b9b8ef7f25e7c4565c1412e9957091dc9c9754ea2a1763b962ae940a0f6f9fe97557c01c8a5a84a21ab918ffd7f61ab4265c4ea2971993e76357f5eb0999c23a33498ca59fec90c9bf18192925d458edf8d7470c90cafaa736be25ca5631abd756ae894b6108b8a9cb8b482146638afae4bd4d6d235257941e8cebca9a12ffd1caf253e9d0b9155c8cc10f945127238e8d50e7d44e1caf02d2e3cfb8721551e251b4ca8d64375dea277f485cdd2d19b0e490971b253ea2cc48a973fdec75ded7798f6c935a94abc2355098d2c27f657b99b51ce5cb64bbbaa9febf84aa3569f0424bef9155cdab9fd9d7a390ab758a4c4ebb2a96443d5857f1bd1ab2d81))
(br 113
(pk 0 0 0x0)
(br 176
(pk 6 20 0x85c3cb925ef69bed92455da1212a896d6f561dd1b4392ef7d59ce6b8de50ff324b6e09d5316fb957924577ebc54c3c8b3e2be19bfc7796731ba5d0903fed92be99d4492da90c53)
(br 88
(pk 8 25 0x67a247bd923b091e6a2b87197adf6932e96c6e774b9ff5171a0f9945541f36a573da7edcaa4b0e5b2e8dd2e35c66df8f65f866768dd2e262af3df38c096eaa866637f9d753c25215ef1bc6a2373cbdbfe64b9b92f2645290285ebee54a3ce1c5faad37a9d89c932fbd0cf1945a7130af46fe19657a89c6a93673fa3c813148a97ed0890f2eed964bbb4ed6e0ccb91438b48ef2c04f35080b8cd7af)
(pk 9 42 0x768f2fbfa6a65506d3bd62f2146f3189d0bafec56f9dc7c94729573fe6483ebee289c33fdab4b0f3faed0924cbb4deaed509f20e968cde9ff5d5106eee3d0dc3bca73b0ec9a24bed138deae1b9ee51ba96be77e63b946ac532377d3142bbb931123825cec911993cc37ab5f48a1dfd13cb855bfec56487573b2265afa7fe562bff40f424925c6e52a124c99157f07bd44f1986595af1dcaeb64b924edcc57c59f23fec26c3a884ae6df22a7c43467547f89f7ccbaa73fc91c0fa4cbafeb4d0902a5bed440eed5c4c57afa7df6e68cd1ece3982f3b20b2e64e7f69f24afa48e1eaaa2f61cd5e896c0854f9b6a497c814e8871b2d3297336b5637bd5f63bd517dd9cc9c13877a2fbfe0a54d255cdadf43bffb380fccbf2c2ac3ab9d8997dbf8ffaff6d78f955b4da731bd5424902e27229cbbcd7f8f1ea1c096cf6d6398de6d4a2ba187765ef7a89c06bcf76e0bef98a8dc97c95bd7b2b7cf996fb7692f2219fe49714ceed03d54f914ba5b013d9aee3)))))))
(br 145
(br 143
(pk 8 24 0xd3ae79a3c67af0786684a503d16ac0fc509e7a7531948755e8a99dc68f19c281ad6ee6841dbb0b906e74471ab39ebd0b9fe492bf998c53571851e54205b947a173a926cec57495c6403ef79cd73fe0e7550cb038e2ab5703e23352ff5e1c7933b8c92df293187927de84c90f257ea71eebd3fd1e07b97374d50d70b07419fd9371a3c35c1f0a2bf5cff0f32cc607fab994bb)
(pk 9 26 0x3d5b1ac14ab0ff257561d6ca3ba7a1ad0aaae78ce3c285be3466aa2c5b231ebb0f6dc7a0a8a88c2c3a4dab92405bd0ec28d57d3a825ca3277d2bb905d53be23da30ed2b3aa856c23f09eda303f18dd94e675b76ecb0055b18dc616c2f3a33508a63726c0be2e30e8a6c5ab0eaa55a30f28a2b1896d56e328b1afa55d09cd9f4cb199bef53fcc6525b570791e2c3b0a224d51f7ab8d5f72a33b02edd7664c96e3736738cff7fc1e96237a89dc42c6f47ff457f4b2ae83d03ce9248a8a91f6777c6c50941e576f88c0f8c96e30a6a3749f19ce1e3234cdb35e34b7da0c1e7607e28f1d8ebb264ba89f986a0f42b65283a3c3adb7d95dbe0ac0f8dfb888ea86d96d6f0255e3cd0b08fa372baddbe7bc381f7aba464583e8388df6e6270283c6a337251c6aa1748de07c6e8f9fe8ab98e4254798c4e32ab94d7))
(br 115
(br 104
(br 70
(pk 8 26 0x887e6c276dd5ca56e2b0b1743772d47ee467fd08898e38cc4339cb5c995fd54971cecb6fe881e12f7919f339d6c0f84c22c13aa5d5cef972af37d2cee23afe67062f7b0da236efa1523332cb72ab695fdfd2156ea36aab0a56775c92fccba33f207731312e875e46c26672282b556b36c4be6932261b4f5097adef611babd7f3b9afec5d0d5ee62336f89877dbe57f3ba36ab9f25703b185aad294a35b2a22a9798dca2e6a50e735739b433d7b24c5d1a99329539cbd53c3eb8d091ba644bf33554eb63b11fbc352f25d27842e9aa4c585e65def69c3aa85da5b90066e63baeaaae4d41c9cf90d65decd7)
(pk 9 23 0x528fb62909a84440ac3be4fbaa6fb6dec4667b6fa3611d922289ab28e09a367b42579038d73db25db2524508ea38876fc2181ca6aced424bbbbe4a2f635f6a130703685685c1592a38471bef815d57cbdeed93e7d6219a737dea8465151ae77e32537c23bd635cceaa07773db2636ab906784917495babfbd621b6d954b2620ddf6aae32b9eb28ed509614576d7f7c9b6ca8108c6a3b68dac2c58660ad3886d638e488cc6b7accf29c4d097c945dd5c6bc533eed0ccfbf646bc2599dfc0e988976b35c64ab9125d950d750fbebc0ef446a273db5873d5f60547c6a779771847338656bd3a5d4a331ecee8a43355e115f7cfb97cca227e1995db532a6b7f7e457ec9727bf87cb9160567c876eb7ca2f6ecbe1f49898930ec6308703d1c5c7f44cee7ba11ec1ea984aa72929ae28b2a5c0a1d7f1afef0afbfcc517b0f68872a83dbf0389913840fcd31a5))
(br 106
(pk 8 24 0x1ecf426353431b9d6fb0dfc43883856267235ce6e6c8ace7198a355cc6f7f39c2e71053fc730a6ff6d498b14f5ec26d675126f7845d1b99cb662d125381d2ec64f89a75eb08bbecf411f4e0784d5826e71655e114356ea15eac6694c5c130b0e3354c25d08c1cd7b91a79e1f19e4a4bc6652a1233fe8d7117b08838d4b65d611b8cf4a1607973af3df0c5757b46611c6bc78ea29a331d59c26c531694d39b80bc411e75c9ec6cef915648ceeaa508a28dc268cc559744702ef94bc4c8b67b52bff8c25f24c8656c23b953d0ae45d8b7ce4eba8ee947742733282b971c8739e8c6749898ec5cb)
(br 88
(pk 7 24 0x1b815e666e52f44e972da8d8572050e2bb581c534472835c9db0c987aca77292d876e9dbed738a55fe9fe62f199ca2320ec2377b2e46b557b39b5fcafcc971ef999cff3b558f1ec6afea3dcd26af0389cf873ebb1df30e165d71bfadd339de598472a137f2a7c91dfd19731dc79ec775416ce03ee7725fcaee6392d87d3dae8f607f8cd7)
(pk 9 34 0x1de5c05233424444a7759a70e77138bd260cfc974c74546579d62794733a218f94673b968beca5d94b1dce47b0901ff7bfa4e9134e267de48eb35f884713a8ae575571ed092fba0fa64c247285c92934f85d22266b01322af45d92df2364262bbbe71d426a3675c8056fb2e865a89c2f8a19a173b29509dda708eaebf9cd946332e9c465063509cb9ac08e71c9424ed151b208eee64fd8eef5d0ab93b7f277e4988c6429da7ceb2e88e2847b229d7815def3bb2e94198ca5968b74ec4e8cd5396cee299752e6b39089d472051a89d72a9cb6cf5653c3e83a578435c77062e2f51cb7cb6ae2bd1ced72a333a59adfe57a88154722a0df6273fd846e35d725b4ff3023be130e3799d0918ddc657250d1864581f28c9caf8cdcd846bd50bb1555731bc78966b83a8aacf78caa736b34309b09e8dc678f3ba12e37b))))
(br 105
(br 161
(pk 8 26 0x9f97b4aec5c5711c6fd5a510ebf8d717b6ca5c22b67c4f614d6054056dab98b845e3a4793b988f5f0c41e7cb9bfc5fdf27f8c8f30f1e9c6dd147fd88fe573d317d45d4895173ed296adb7abfa2f329a89e3e3d68b9a43e3e818a8997b2a427b431a7636e313e3fa648e2fa8990c9a6aeea28b2915cfa2f698c8318fcaca13b0e51223a83bd288984f09eec23948ce1074eb1f4677)
(br 165
(pk 9 27 0x13df3460f5fd562731a128f3ab7ddae2b930b44a2f910a2c4e76e31d9db440b89e84719afba19b90151cd18174b1e2e68491dc5bec29455d8b3e5087af8166baa62789df6e3195cd6945be519f0fad303e32f913e6a1caf81f5cfbcaf6b3deb94b27857f7f68ebc66545189ed8ec75a30f0d4ae1f5cccd701509f46b473af945c73e96d303e35c1e3a44a10cd1a89795f19857badbe05111c9d57c2345c605d941e8cc5eee897142ec28889d45be27ae67c84f68f793d96bced4274e52b58773e3356e6651ed9daeb13b5e71a529466ab494d6db053b5d47707c44d294b42df578b37ca20a5c9aeedbf8e253450b9d872054bfe9d7d5af90533ebe4db3152c247113db28978beea7cf685f2c0f858be4e2135e5f7c9ef1614dd64b75253ed9b511029c8bfa73b2bfb4a68ce2eeae76be4c99f5fc0adb518f1d45a5ef6faac437c8787)
(pk 8 38 0x5ebe09be4ae7652fea1231b38ae92be0adbe2f916e936072f88925bfc7da615d5ea7a88e0515f89db5a214c8928155c4f615095791fad3b35e52b467ec1319d327e3e88665801b72ab889d5eb71afe05056df51d858868b4df6ed771c5da3bab5f3b9aae415c0a11dcd1e754f877a97e899658ae26d3075f6bb7335a30d322a14fb9b098ca5daca1ad5d4a05098747d11a92b9607c1947d1fe99f6c1e3b9fd5f270c68926deb4799d5a273437d9247223019b8b0a3e0f654fb8ddae5b6d37a9ae1ca3c8553c5a33)))
(br 95
(br 119
(pk 7 22 0x11319fe11c643906b69b2d81719989eaf7643c7223699745b25c38b175245bfb16c71a9c660e5d1c98f980b838be84e241ad975d8ae3931b4cbb4a0b1acf835dd32ee35385e0e39699753e16f40ac1291ed)
(br 175
(pk 8 24 0x649741a91546eca8cd49be6e661adfbade428f32e4b96fae2d8eaa37bd3f928ccb517abd963e47c3ba66db9a5d748fb8b2becce8f75cf7b42bf642fdb13011e5e333d6322958ba2c23d6c0a8bdcd6aed657ab09b72e2ed799cea0f711751f23ef5eac23e9ae02e85c6f43ae6612a2a35dcc3ebd45ebea9c5b39ab49cdd4b602b1ec29a845c758dfa4af45b35c42d095e7aa36dbfec2a3c1ee72b0b6f4be3e92b1d7b6fa2243e3323d6a7f892c25154eb8ab4ff22a5ebf76150a3f941aa473fddfa5c3565214a51fed045e568fa9c5b47b2bde2257cbb187)
(pk 9 43 0xdb1bf4acea632d4ae8c50b975360c40eaef2575b487af353fe5a42b36c8173581484bfc3a839709b2bf25090ac1083136cada40bafa5a875da83e2390c95e279ac3bd475ed9b6779751fe0aa3e4298dd91c91175242ffb07e525de87d5684da68f1b61c640bb311bf2fe0ad9c1ae5f5199ab4978aaa71121dc48a333455fd73347ade75bb2dd2ecada746037ea33ab0a3333a0dea398c58502eadca128d77bdbb3a132298c5ed3479ea7e4ceba8d7c7bc652ad88a93ee97f4437a88c7b7c92374255e6b2ba742788e197c94c7519fb23c9b7fdb657ed23cd70c847a528d75061d4b54d97d8847232571c79df6db425884ae12bb46625061d4ca0fae466533febae540e6be486bf643ac3b1cbb8da67cbb20330955ae32d4be8f9cf1e7a8fa487f4d8493eb9ceba49cac8f0e73f688f0ec634307327dbb51e8fb0a5646d4a4969d19fd05c5d31b0baef92faa60e578cd6d5384563ff1ec2848dc3bd475e66bfa95d909bffa336212d47284975f6933ef99a8deabfb0e49f7bf2e05c6fd1f0de7cc9a9c3ad12a9c7949975ccd7f6f8e5baa57665e566f9ae0540e5e07b199d06ad69e5e608f97357abfaa31bf62102a2f3387d47d0647b1a4f9974f4262c09bda1)))
(pk 7 20 0x12e8ccca5eb9419060f7b0eb6d1e2da5cbcd716929614188476d8ef443affb2f103af65a8d75cafe777ac3ecf87771419783dd8b6768f3dd68b99f07d19beed1aa4db6833b197c814ca8475683c4c9f0b48788a2605418213b847dedf46635d5a9367)))))))
(br 190
(br 155
(br 133
(br 81
(pk 7 29 0x52ac5ff733fda741aac98ceadd0b80cc5ff6a2d285cff07d8353ca4bab355b1c578b2e94869fea7b1cd49de6b717c14b7a1279cc0a04f94557bd5bcff599745a42c23b2948317fc04629cafb164aad8e574180cdcd6e85dd41f77c837fd66364aedf55b1d0b815f602b70acbe95c054a7f9150bb9add24897c82b73ad)
(pk 9 26 0xae5292ac5f67195c2bd58fbece31193d956e94e8334f5a07deae95ff3e40a7751d78ebc6aa053d41ab556ed2f97d94bffa757fac52f1ade8337c381445c22d5295c6279aeff90c0e3babb8d064949bfeaf31bfc5f02808e91f4eabcff7acb7df49a06111d2bf0aff83a53ebcff6ffc83ace57becff63886b742e92bba0d56e32996e221676833bb8d741605c20388ab87d518a6c71181584433a94a1722a0c3a7fcb807cd444c603ebaad38cba6405f5b0a61a308d85627511c7115e53ac4eaa8b42eb756b8d6f13ceac2f36f591f0231d1ba782e9475e51690e5b43eff40c918d64add58acd1e4ea7f69e5d3ad858d87595c6a40e2322a1724b094bfaa30288b1cea7fa0e5f994f05cb949eb0d981d8e1aca4906bac78de81f7db98f54b7c6ca5c5d22339486bb1c7d0708f0a364972229e64955af0be5332f3294ba06f58154ac93fd62775b9d55cb30b31c1fc22aaba94988a6c267718af8f56056c3ff1074a118b64b280af47a23f64e95e472e119e85ae83e8ef17b33ed486bb7434091163a8556b3c264887549f7f))
(br 139
(pk 7 16 0x4f8eb3d1115e9f947f94f37fcce60e232e5247c8c58f96cc5b88d2e5394b375da823aacb6f2bc45855a9586b8d745711975953e34f1f61b303a932a3f2e1aee8addf2e644d9936c252056ba7f89e1d2fab542e337)
(br 151
(pk 8 28 0x153899286e3319e9d2b0e8effe49059de58af7f638467f09b69c3a4916e6053b63e14a72966238964706452fe5fddfdd7835f28bd9890a3fa4c6a375b43af7f9949df74b319c21e4af1652feb99acc5e935b472c2c77a0ec4717bec6f11adf5ed3a171fc851eb1c26fde4928a96a1d1aa17615f676e63fb4e5395f33e0476e3f95eec6b946e528f91fc20716831d6f4c20ee6ee4f0b723f93b3bade376f8e52c3a32d7877f86a16231fd063c9e8b13ce51c8478ee6ea579f32cbe2d211d6d1c91)
(br 115
(pk 9 25 0x11ce8eba7888a6523f79af31b47c4f671ab9807d451f2140940dd61c2bcb730d291c99014bf01694a4052927f7e29f9221924b52fc88a513e3f8f9452638bb5e9f599122ca4091124e5b10f44f63ba6bc5eefc26a7a841d6d71b0cac25e497ea29592cd72d72accc92ea655fd2cdaba89ea502a6349814daa586b0ade5fac54f9f419a7e6350b38d249618bb3280b4e71bb24b7d2dfe38c3eeed24ee9ca2bf40d7f021f58ac1886f29cafdf013cd0cc3ad7d9988671bfc3d573fc7abf70da520ba52ebd6c269cdca613dbe05732b81986c8bf69dd42b15fb56fcb2fa29a4bba95e9ece93d8ea7974465240dcd8239d3ad6d769029e855c457eb274f25b6fb8862bd5c27e2e528b08ddb752b5b47961be94a376fd88173e3c84fd3a0c04436179b1b2b13bbd657fcc330090fb035f4a66d43ea95bfc603d7b0ada070ade863ca26cc92b7c537f8c5c386f4a830b2bd745e52a909f8427819ac57df99241b9690deda3973649743506cadd4add6ac5f8ce041d8b03f4a6fe9c777a0557009bcdfbf834339688af6f0a502853abb7dba95ade578879418898f7d669dbe95aad7f13d8b88adf84ca054c65f886650b9594b62dd3b69e7ccadf1abec2d879d5)
(pk 9 26 0x1a776b7f18fedf0b418dd95ccbfbd6a98889ebeb250cc0a39d5029e8dd5dbeda8060652ffc02bfce86f060fe57650b14f9bb85f3e4f95cff4915dcceef95998bef1d9bad5849aae62281bfec2a746e3a27d8e52931bddfa9e07c647f3fdcd95065d0282f279b83a05493ad59948fd834ce830e886fb1bb2cb224ee0153d94bb44bef5967064fa49fe16012e8588cbf179243bc6ad4b4284fd3df67fb4ef5acd0b8a82c4c7f08e52932ae994bf061a3fe3995d86b83e3c84a1bf7a32b7948d5421af84c7b323f2619054cbcc528ccdc2cd4dbd22651a11b2872cd945b18249ba7cee637a763780a266e990d4ac42b0b94cb542be53b7f52b1fc65264627c8c3a521187efc27c199575ce881feee9f1f511ce0c8c23e46efbf0706b83bb6e94dbc3781599371d8d0b01544340e0f8d4a7288fd98742cce9635dba5f4298e76e6616ba042ac7c090e1f405657197cb550b7d2ba79be13223d3f8f46984d4ec96572313e35c8cec6e351902b4b5b4388b1fbf29eb68d7b792d94ee5f59b7cecbf831ea9ecadd522f0fcb5d2faf)))))
(br 145
(br 146
(pk 8 30 0x29ebf7c94b1d78e5d1cac5cce3e5cc18dc378c5f498b0be27b8ad8e757f78fb6a759722c38dfb9b723e1785e955c5627f89edd27d418dd7207b7128ecde0befd6f0e4beb13c80b07b1c6e9b5b5264fa5d1abd3279c2fdc0aadad38fafd9ae90095fc282ddbbf5bc1a795738fb449bd60ec77f74ac795ff50af5f5b43ea4deae5c54f5bddfb74c6551a3c8b9b7c20f094ec7f233083e505f33999)
(br 153
(pk 5 15 0x3b1ab71a9362347cc67561559462d72b37351)
(br 156
(pk 7 22 0x585ac48c8b3fbdb79cb70b5f429c4dba96ea4b7c7318d40b3658e27d50e8323ee4163538b9e3eb953d06b7f52df292601e9baa1cc7cb460b05dcb287d5551e986fbac247c4b0e75658ab8931555c92526fe926a15fe0c2dd9ea0ea141b1b6eb2d1)
(pk 9 26 0x47a9e528cdce76a11919e3ec217dcf9f40f8cbec7f3389ec9233162bb1a0d1f6147875c7ea2fa0c2c370a7acb70e3ca3e832319c67af01ebc3a3596fb0d512b696342c251a6c6c9b8ce9726dd388387db928e170afeb08cb68b25796dc3bbe33c78afb68d6a8aaae11d1f1f2fe0d7adb8d5260542ea347dba8f5f81c6ab6a258eecb3131b74cfc6338d455a35b5a7638749b743c0e0d171980f1aec8cc1deafe85d123e13ea3eae2dcee33be6652f6485a12959a4481d5667318e5d944a9eaf6d05b7d4f27d02dc8b916b34eca46b740f15ca72664e39427bcafdcc68973371cac575b4178524a3d066e33ab1d7e2d8bacd09519a2446764fa670d7f5461f54f296e9938eeb24c07c381ebc1e96074aec4a472dd63bb21a02e99312498cdc3a83814f1fc9039b949a8bfe4926109bcb75c7ea18c59e57ce757aad7306f455b8ade494578cab5706cb6e936b9651e83d188c161e077605d1872db2896e87d47eda519a81d6d5c9363787d53c6aefd6fa11de39c7cc7f19ed))))
(br 125
(br 115
(pk 8 20 0x11aac0e1bab81c34934abf92626c2a9eaca7d9b2b9b9d7f2786ee6468827ea28aad5dd80513292fc6a1b8d5d15c6fabd1737a9db1cbaea7f8ee58eceb1e3b3b9ae2adebeceda72d5f26702b997e8f9f0570f5ee6d3a0c8abf88d84aff91117eea85ce7be2bf252d660d6bc6b914ef4a5d03d4e399d3988610dd8cabc44f15e11943c6d32a90391694a9e4c0eee4f3e5fe8f97)
(pk 9 32 0x4f2a8b30ebf4a053fc6e3bc2e338e3337c886fc25c69369c9e051a4f898ab452441d1557a65751245eed0f7d8f45e1e4a9e9eefe88a7088c0faf553f1bb43d5f08fb724a9d3617eee4d8146a4294f39c626512aea7aa5128d4eefdff736102bb6cca9fd4a22f873b8febba90bf479814ed238a8f658e6550e128bd7dc65f89e4554b09d54aec2f51078d73b61831ddbc1dd5de8cacc1ee6c92d40a351aec71176e508c28fc8c657a9e5662b784a6527996fa3b88eda32821f8cce657c91dd7908dd4ec3bfa119da12451e46a31f335c35de8bf32c66a4636938ccc6d2cd7c26f8bff9199bfabf9248aa293133743576323a9ae3c9ebfabe0eaeef436cbdcae662e1c885f999847250ccb5228ee2a6860e75c797af258ee5d3ec2a7b2a33194cade52cc4ec6e11c0bcd0bcb96a9f5f5a6633d03ead5a1c85117a8691554262aebd3f4437514bba915558df8e3ca2975d))
(br 115
(br 137
(pk 9 32 0x1d8bfaba334be57a1996cc8b5e06d0355d3f4a57ee8ce8ac7552a8a33f915ea50b4b64846363332a4560d52cf93c971e9da5f287276478865054851ca89246aa7639d5665d4bb8ef8e71b265288cedc503a1042a4f895194f76be809f3b1396333aa847a76a1662b7bbf74910f42c4622cc4ea5395f2a2633211d6d638713ecf1ee30239143bd685df26747bec92a2652204729c9285d155751b09d82995288d08cc39dbd7cb1c051a1be89fddfa514a1cec18a1764ba80e4286ab893440ab36147a4b7f71966a9e86a95d3bc5d9655bc5e3c8de11932d5ea526322a2c57d3924a24657c0ca217544ed17513a22aee3bf8a5bb6d22684739d712caa1b3057b3345446c94e91b6868acffa2cefee371298ae225fe8b8dba1b7d1eb886aa1f2962102af5652146f5fb93d42be8a68196daf7f46c8898e7c64873af1c495d14aaf295d506fb71bd0b2ebbab)
(br 139
(pk 7 19 0x1632e58cb039ba173fab6d4e14f1f89c774ba71b32fe0a65112499569c8a2997ec749b8cf97f7dbb3fc2276b31182b611d562890564e93c64a72a4ebc3e65d539eadac93fc3b1ced3e1b1e15c5d5148cb5ea16e92572fb479da586eeaf566933fd559c37e3)
(br 133
(pk 7 26 0xeb7335fbac4a4388cc62bd51ddd5ebece3ea8486709270314cf8ee0a670efc5031bc6a3263614fbb47b8c777cb7d3e5e1f0e5d3196a7509ece351e99424f9aa8f1178e94ff08f98ec7587748bcb544b99bd46ae347a7c35d9c923be57316b3)
(pk 9 27 0x8c223e9125734e298bfc4b9deafa763ac5eefc3eb0ba65627d637a91f11c043eca6c88facd7a451e1c371e5a755119d89f72bfa3794a4cc8f35f5398c6f4f9240aae2a77a4f1ebab08ae448ca86bc1c572784f50df4678c4dc1f44f662932d4edccd42efc6f0be9ffd32c7867e7d13ea8f4888fbffa948d09e13c399c4467050df7c37d39daa9d78c47e5462837f798a17a599b9669f5083889db24091bc46a794b9e17a8641fbf3899cae5318d06fb1bdbae6cb1f0cc7c6744771be39ce59ce3b1ddee38af76346e71d08b5228f178d4d723317d7f55454f137fa232231df893f1e932d4a7f1a3329071ae676b6a58d46b8b01f42fd5e6a1f5d931e51df1cf9bfbd2bc67d47b44f5e693225fdd859948c0fa44cfaa2efea31295b5ccd26c716aea230be731e945f8dc3ecac226626a7231bd67ce6605095665204ada010faa774a4a8cc96bc94aff5e69dcfa7545789a72f24f1163e515ea9f4e22c77ac25773b0e578ae579dc9efb0674fcde6d8e05ca1e79c4494eea3d933b418af5fde90a83967cbfc3b8fa026a711f10d67cd70c9ce0557a12f3658b2ada99606c90d64a3650b9d870568cd66635c83a58f97))))
(br 112
(pk 9 34 0x126df54e9f65a3c41e8cc1a27d28588c345e527fafee66056f9af03bb1c88b445347afbecb9df3e53e265c87944beca3507b38575293114d67cfa137cb7d129252b4eaf4949f8c56d5fc1e75e3142b31e56d39297ca3e0fa46a7ff47caba3da6062e32783e3d0a652afb728f6489edf07afb4d9414fbf3ad42ed127529531c71457f478733bfa2f95f1d4f65078298e2856d3aced5ee92963dc870d61698143af5b284c72fb47a899294ae1d3af323e2bd7c26f99f24a0aa786b7d95c62f07bbf735bc8857a20357c051cb1c3ada3c8cabb7c0fb4de91f222a7570d5fc6c94d8bd68f6101d1f7d8ca8bd59ade262b8aef74e5994c21f31d83446888fb437de870d29617ad1e9f53c72a2bf8b17f0b5b55c6423b9a19a747bf23bc45f8cea88322ee5d)
(br 134
(pk 6 19 0x8f9714aea7c5d11bb8bba6c24b871752f3a2efd9154f7a955f6265f8695e25960f02a4bfc86b91a85ff2299c342657af91f54130e55e37a3d7113c5e77654b8b32d1)
(br 105
(br 163
(pk 8 25 0x1a26fb1959b2a15853193ee5ff4c6444d3c958874b3753e63e7ce52fe0a1c576747837b4e20282baf17a941a45f6a39f731b51e9cfa1c2d43c4239c7b40f46e6ae116bd8547ca562050e8e59c67749d63c0ff2717c9e9d9cf666402bd7c8bdd2b17a9108eeaf85f8724afe8494be49898db5077cd81415bedeb33b09b59f11771fbca94bf448cbd69d08e64dfdda07b304ffbc4a1491b217bbb9bec44cf5a3d69bf795699c5f1ac97ad8426224c57f61409d7bfbdafb4f93c7ef22224cac66bca59f6143a052ffcf8c14f0afe8ae262b9b2f58f5a665f6c2191d0be855a220529df)
(br 173
(pk 7 23 0xbd5a40a88ea76500e2321dc94d4e2f8e95389abf1617ac2fbd0538e988a0eff0bfbd039eafab82c4c2984cbda6f591586bcc3be0b6717e3c15ddd4e2f0b3b46bb244676dd6fb2f1196bec49fd3610bf4b1e77960b2bd7c4a296a76484da6219dc9e13e35ee4ec5f5f9dc2d4f1cb4c26053fea76fafe1de32e4be8f02b7dc676ea0f)
(pk 9 32 0x5acd04fd54f17a3e520f0eaf98fbebf9850a9eda23ab9fe3fddb0a959fef958b7d5ae92d51f03e1f4851cb8c645ec6cef53f682f297d52c78162f769ddccecc8573b251f1662f284a23890853ba9f1c0b214c77627af9ae2143c3839599cf46478716232143b420702c737152aba258e1c9252bb02d4e7cc78095983c2b5f05fac2baf81f7f512e3568cbd74629439253e0f7ad5abfb7d885ccd4f656d5482f082dd44f0edc8ed0e519dcf87d3bb1deba62fea9ddb2839292e695bef5cfa3d8e27a12b3297b40a71af4b3a91f0b1cb7c0bc61ce20f83b7cabac53e5f8f94b5993b955f8ae5c61d1e497d99e8c5c8b59b2a5bb48fa9cc63917990722ddc1e02a3cd8715f1882b72632e4f2015b91f58e0eb4305b9f4797f40f6d04953bd46485390583bb058868497e9d7a1815e6c79a30a3161cc676c7b302e95c5a736a0a9679bc98f047ccd91d6d31acc70f8c972af0e0ba99851d3239d79276f3642d08a1162b91948f2923183a3e6d42ee546df27811cb3a11ae0e52b697d130159d24b7c35e945acd64bd58eea5f43d7de93e015daae41b4754b2183b1efb6e93eeca3cadf39ddc5f490bfdaa7c4f50b7d12851a7afe30791)))
(br 133
(pk 3 5 0x1797fcbb8753ea3)
(br 163
(pk 3 5 0x4484d951e32df)
(br 156
(pk 6 21 0x52afe477f759ac2afea5ca47917bd56d65e7a9c3a3e8c5942d43a3127a7c33c66756a8506fe85bb03bb936dd2e9944c7b264bc7)
(br 162
(pk 7 22 0x1d8260732545e8c2d6bcbd845fec98dc6837d81f885bb14aee3c8517c4c43a5607ed1de103c7bb216f909cb80557c8f0ef91788af082b6fb8c85320b7cb98d4baed779625a945ee32072d150f25f697ee635d4a3216135fdc667af02aed1e4283196ab17f492ec0545ec37d51be42e592f9981d363916b8e0d763bb077395b7c272e8a4ba1)
(pk 9 32 0xd422252ea94220aa4c129ae2f318be2cee9f0d3310d1184a35e85c601aa844693b197c7e42c165f2169e1dc5dfb82f282c852eb39421b91653248ae23b33a561b8faed197ad797f2fe63879ae5044e5942dead376a14323bca16c7979632cb73cfd192d977c2e8db3c44d9dd185a84460bed49cb259aead3246bb1c2d7c4a2c4e6794a5ba33460556b7d269f5b58ee2b7ca5cee662ad25d769ae5e7117c5f1aec3c45e932e9c5dd3f2c9f711306bc7c5e3741b1cea5d09d092d9c3b4a0d57a942c4684874ecebc6174359728cb19f31a4c46354a58a0d7c830b509ae1ae92f1cb0ec7bd18c6a7122a30b0628308d0b8f981bfca3246e75d1963c4e27251face25e3b849db1ef57ff9d6d3b78ca54af4717a39e70940f9fe8f02a73ffc3e86b4ce7ed1917b7ec5e6d9888ddfadea794bd57cb57328e2a773187))))))))))))
(br 70
(br 240
(br 145
(pk 9 33 0x6b88ccb7e732e27534dce6b83a4e1bd59067335d461d235c83535ddad9ba5a7392d8dbe5d36d1f02e35e335516b28b2cce75b3f85a3b5f47e8985c229e2c461d0284a8fa8b172ea0cb6b72dca78b29fc6c5cba3b8f9362d35c2d6338f4d5594c2e11c6edeb0b615569cb518177a22519bfa27498473cbbf32a35699c6ec8947cec17257463d2ce3e322751db449bd2e6daab6e9d6a23d57a7945da3a47c8ced77e3ac5968bf11f962fa45cbd65739dbbf35c31bdc22b85a4ce78fae8d04a8f82d5c6f66efc23a58c8de7f88cb63f86e64a7dc7f0ea5ed957b5852fc8ad8847cc05ca32fdb47f77ce23fcf19846aa6b992aaed11a568abbf08d6cc66a13ef1276336683505db58df3837e7958d71905d5a78643dc5e3e375888d4f3a94fe609412738fe9f4c5fbf2db66c2bac5b53cebb9166df5ff9c75d3d7ee0b4da331ff284655bb5cc6f896531b1b1fceb466c5a20feed71699d6b66fdcb2f482d94b4e9c21feff8ef9adb8abd6e1adca8d54179475553b55af9567f61b787)
(br 125
(br 115
(pk 8 21 0x35d060426e2df7eb78bc23ca6354e4a72232631bf1bc09ca4b2196d539dcb8ea225d635c066959d65cf553a9e221c5a10d2c69c64b93ddc0d3904653995d0052341cb88323ca7702a2f2daec5d271b83acc7954e2d53f98e6465d27ddf627214252d9d886a9d2e077fa12f63ab6c3c8d77aa9c17eeae8381deceb53c5db796ca7cf92b74d5e10684c8cf08381f398b60eb7e442e6eac922119f08c9ea9cad92a70f4f16d1)
(pk 9 34 0x6d633651e444ce9f635fc8a35cf611711b65cedff2de488aae38dfe37c515f9d57b64bdf553153cba7da64bf696caeff9e84cf61a4f1de9c5598dd22fa9d9222dd739ce9f46e9f41af8aeee5bcb65d4ba0d923cbfec25f1bd28ed7652af88cee4be7545f4b8f222676540dff5682b418467d7d62996aafe77a25f85fdd0728f38c75665ed257610658d2c5bff32afcba73d38693f4a5b25bfd5592d33bef8063cc658daa392e322b9d57b657236d691b629dcdf9f37f8ac23555327d7e7b39bfdff0d16a49442e88c0bedade1191739ed072e4b5b09a94ee2dfb7c814399af2da685d067fb7caebe91b5fc5d65c52fc0a735f7c9dc62f1d152aa671d5750777aa7afe225abfe236daa7a29635168d72b8144eed2887aee6e3aea701784bfe31f32a72706b538bdd907a6558bc5b6f5f01d6795ba3c844ed6f5fb80b876e865bf096f128f265da96f4fa832332865d637cc829d8bd091e4bf76f38ec447908e52d49cb68679b0d4e11be405cdd7f24bb6ac44bfa226553d11843b4e5a9d4c635c5ab78bc44b7bb7704ac23532d1179155676a9c0bbd97af))
(br 165
(br 115
(pk 8 28 0x59e4d753c3e9da332a8d1694f1ae2d0ea9c13e21c3541cb339d6231e40e6bbec97be63190178bf392cf2637c81701733940f26771698bbd87958829567bdb07bca478483eef59138cf613c4dbf54ea1baab2a242381f77ad669131a563d9ae5d559d62753cee161af262d28ceb0cd5559ec3ca70476d7f73aea73900b9941acc795fba5620c8d0959a8cd9891017772e87d3acec3d974edc56e2aa72770fa6b847262d156946909a7ee823875226b89f748e3f735812fee5cbad19a946b95aad8d9bb4fc2719ce1c6718c89dd7ef8b81e9e08f846489a9ce208e1349c4b6d7f3c9ce07959bf16d1)
(pk 9 31 0x37d4ae738cb85e97af3a9976c35764fbd88b1983b46191315eee1349b7d96886544b4634b990d070dc73625d59bb46ba4cc6e300bd7cf8be399736d5e8306235d262331b39629251fdf38341ffe44e989b68638afa5dd62d28eda11c212e35c588ab729868da6e32f9e41d721fe2b6072da0bab426233774ce2eb499c6345e651cae8eb8471ba9e4a7d4e6db18c90ebe830b7609be70eb3466136e8f21af262b99168693ecec34a1ae54c896ce21cedad08b4c9e1d1cb08686eba9f77960767ceee35602ba202baf13c4ee33e76495888bec0a7503ed947240ea3be44dc8cb44c9db2c0ef632889972553856c26b043463b9ed726b8f7198b42da958769c7c84bd96daf53d84ed328cc5a22b32bcd71d5737fe3057390e5924e630d11919bad53c7c8f817a324879b93b53c8fd15f18c4eb9650cac5561a75529e45e391d5d80e9b44d195e9f6dd132432eb2328c9b7f705c770f2674c33845d5))
(br 152
(pk 5 19 0x735f34f46373205d0909a4dba970d1c9dcbad37da89edff)
(br 115
(pk 8 29 0xa9e5c3a4cceb95186974232eae5eb5199d261a13071e4881dec1ed74755b2384e333869cc9f447b0d4f6467592d851f35d262708c6a3351a88c62c1c22231d61c726717a598c2385456c225b05c1673221135d2605f28b90e830d02e35e9e466e9517b3128465b00b8d58b8d797017b339328b53cca7908c23e75d0d25c882cbaa7869d784c2160f2b1747969c6e9353d66c2e33b872b61a2fdd16c3ccbbb552da05d2ba9c35ee4230d5865dec5b4660bacced7ee0579b4672e16273b9ec6e11d78381cf63917a3fa737f08aeeaa52bdfe3fda7e322816b62df1b385b633ac1986e55798bab36e9d858392f29c4eb93396cf61ae3a303ef39d879ebb096d9495bfa2227c66466f627d0ea9e899)
(pk 8 28 0x384c5868e5a62f8e5fd6ed3d721cf36d5922317ea713a3e05dda09dbca37b1ec344b64f2d35fcfed109566ca2f8b0e6243b299cde5ca817568fdd45dfd462dd738f2f584c89a34f147b4743d87655c94bdaf58b6d4e68603326deb19a30edbc24732bad660d6279c5e4db4c2dbae9e1c97b6953c985b8cce837f4ba54e34790472da0e11ea769a0c357e5bb1263ad95ce1c794bbb7483af66b8329607d6623649662ca353a3163612d50256f3af08a354ef7f616d2ee96113996549974aa267b510d55c662fe717d89b5b3eebc0666a1a8998c49d30757415b7c978cca33925c38ed7c3658eadfa20d45dfb16f4cc6ca61974992e26ec5b0edf2297d444e5fed8eded72a791))))))
(br 210
(br 146
(br 145
(pk 7 21 0x93e3a7adc257adcc77eaefd6f74af0fb9875f6e283419a56759d4792fac5a726b6259779b89d97c0a992dcfe53c6e3cb28d38cf5e65a0dc264b0bae3703e75829c7cc8467962e11f7e118d41864c79463611bbaee903e1a9371aec1)
(pk 9 27 0xc602bb1923e5d18865f2cb69dcee23db1326a61ddc5787ec3196b2e1f707f25cbb2f6cea7758c242ebb3db2b8f4c974af938a0a2b5477bec211cbb9c8ae32f8f241d39869ee2d37a9056dda417b0e82383545533e6f6d532fc97b152f30c2772f25f39753c3497c61131b1136fe6465b69e1fd0a17e10d3d3acb7baecac611f485e76758698cf30453dd68a41612ea333d30d3dc562f5915cff61fe12425cc8ab0b99a53bbaa2ffabb5a75e553d8151a86a4d29dc65f1d27a44e32fc7c5e7b1aa5611e144b9987d7f716f1d69f58a1f5ccc9b47c85419a948fbf08d4f6111dca8baecc23431f3b69e6d8aca79824bc25a772174e71969f9cb8bc6f34eb6b699c5a7394bce3e52bbaaae4397616f9b29db186a758b7b6633c9062e8dcb76f68613c72f6498d4ee2d5b554f689528bcd0de863350d6da22b920bd16d3c1e4f5d9ed4f8487234174c8de128851f472e66e30d5c9c6ed045eaa3c915298d89fd213e56094392356902b1213cf69e2ebde1b7))
(br 134
(pk 8 32 0x5d4f2dbd5a6a21a2276b68484dea05c238211e4834f20b5b4cbf2cc946d252db8a7b37eadce20a2ab6e7510d024fafc3fd695622cb7a1df1a5d776c2591eb9d96dc6fb53cdb8da7b0d2f8eb82ff93c0362f91d8c911289bcb9fd4f2f97e0dd36a2e9823d2fd99cc0ba9e5a2fd04687fd37a86ea254e081769fd8a2f40844e776bb5e3d69afe6b042028a8267bb67b32d99dea8265d3d16865237a9d87daf2fcb8be34af59c155569ee949755e24108e5c6496af95b1fd07986a06611f512e462619b316d22f475a4c4477ccf69e29fccb47b090d1fee6f647c263709e188274f37f6c5be64116b18c6f688c631c11b9445b4f7a9e81b7)
(br 206
(br 74
(pk 8 30 0xed628267e57f69d799d6d112e91f021175caad5a56ad4b365112f93db61dd7b4c0a1173fc4c76278dc796559abcbe1ab6ab58c376558814cb5ef45f57f694a131fcf4356336ede8316d3cdb17d8cb7a9f6e222ead5da69f2809e9ceb427fcacce41a3b2d5945d5ffe52e7a57d58658c02726dd6c1768e94ab15914f4823aff99c7a37068ea5d852635069684c46bc1dada329e31f34b8f7da2d6e4226fdbae8c7948a9ff4673ad599b6f4db057c96f62412facd627af951fffb48c65aaddcc4f39bd805af1316810c1823fc95a7f8efd87f3b37c886b8c042d5f0bac6c22304db73a32de0d7f966108a5a4a636d8a7047bed328d699968aac8ab293c51edafc1361b308bd58d523ef97159b76eb34b8fe027a6db191f5f209b84f835b)
(br 38
(pk 8 22 0x1947d660defcf62d2bc5a81318148a8ce6eea0429f964bd3b69daa28540876c7699c26dffc024f6558813df1fd0410aa6c53b5fce3752a627f12dcb376d846fcef2c96ca05d4f3ba8dc4eca64b5bd894f1e8161af0c44ba5653aac47916afea1f015176acea8fe97415d02ea792f95665bfb48a50fcf9b6752d9b8eb0609a5d84eb92d330bbf6d810b4df82c63b86f12cc0bd537872a222327b2de5dda51dda177336d92d74e3d31e4b74b09fb611a4cbf5641b969b8809b6b1aa33babb47d1d555a7a311caf6480afe11769c7f16adc14d95dfc108b9967c827f38cb694c2ea01e23abd9076c7b278b54147d85c5648e75224b599ed46af3208c96cba37613d4b1fcc5dbad)
(br 14
(pk 9 25 0xa7a7e09daed660ecb9d5ff13e8315962be0c19549e0ea0aabd12e8ad5e0858a29ae84f3f96d1e5ce5d5998d669eb09d40827f314edcaa023ab0fafc6522b7b9c0ba59791bf02a027af36b6ab4baa7a0640c2114f2566e52daccdccc040fb66f38b56d7f7529fdc174ac457842d28da5d2993f663bed236842528b69e4183a8ad1b49e16a7d6d6145714c261b36df21f1d81753dc51f3d098e5a65f418bcafca51ac925975a6ad0d411e4267a27ffcf6a388c9452f313dce45692b1566511a3d9f088f3943ff69da41c2c63d020d39e14f89e7a19ca2213768eab77b00ce5c3cafbbc5c7a024b90b88add5a71d5531b091b52d7714ab66661a3a787c5db3431b2a2b2624f0894f6104218a5dda5fdc0bb2987dce25f0b9dc648e6101b4886205d15bbfc90a3b3b7d8a05ddf89e3cc6d3f9c677f2dff3db99fedf62a87d2e278f325db)
(pk 9 27 0xce8196d112a6220c562b09f7ec23c8b4a53654755710de59ccbaefd4f6151d2f7e3695e5325a62578d4ec1182ba6332bd19ee5c4d39b88c79d85d4d57f1ca5c0ba4c462f6994f8da364edc4bf562e8bb53b69069431b8e097d561a17d1598cdc0904f61a7aa788d51d0dceaa55b5c52cf6aa063da9f15e41635c9b96dc4edc655cf9edda19aa71811d1d6df1473a555b8b09311b229c1972c225b8e36afb97930fba94ae75eabc90e68a7456a51239d46e971c5d7e4a53fc6d2959c535f8df8da3653e9597472a78f6447f3b9c7e48db5676f18a646d6f86f2c615d299f34f28d5aa8e83a836fadd565fa960623831b09ef9b7d72c925f895f8a0ee9cf9ed45671ab13162f7f073ce3c96c6ffe92e7caf3fadbff29572e2aaed1feb4f931a8c2696c955b8cab73c0c3f9e4bf3d94a3cc12076ea795e455aab25))))
(br 74
(pk 9 25 0xb932c282832e865ed6d49d53da896d6e971fc8ac156a59058c82759f2a32d5698f28796511e12be0cafed3e4040aae96d074f291f98b182e92fd992caa633ded3ad6e5d168d39acd8ab6a5c0b955ed8d9d648be15f85b05cdca2b377eb796cf42382076dee550cc530d5d2f98fb9b923ed883b684c7b5d4b2d56f550476f82ebb294504336f7596f5f17ee6db3c9b696e682e35fc6e5dc2768dcabcccaecaabf0535d6173a896c8a370297d6f4b2fc4fdb558bac55597e05c791bbe4c7dec6dc834f1ea0c19108db0cacb69762ee72ea0984650a8f219b7b187fcfe57c1e6b70d29e6e7b769cea96c87c629e5052c109758dba4c675804b44f11bb78dbf573e542d5f0c5b6ed8d05b1573f69ce6e1e56dd353c1a7b13c8db171b9d7847a48e25f98cee3d3c335f5f2ab16c2382c7dc754f13d8b918c408e5deaed0daf718b183279be27bb566261292e6e4ba0c97372ddecfe417689edf0176de95e23f61fe35040883151b8086aff2c8f9df9e497b754b345e95ada3ca5cedd2efddaf51184d8cd396a765b09446967b09e69ca7b61bfc8ebe952acdccc6bbfd)
(br 152
(pk 6 15 0xdf981719650d3d1bd2a43e1d06ae837fe9efb45b48ede2be31ff9fda780bb252cf4baa7a15)
(br 224
(pk 7 17 0x18c1bb3a0c83fe804eb15172f47fad3c97407ede278e7056e2f0d3d59975d36d53c8dfd5bba545267f40906f45e51d30ad3cc6281ade7f1033caf8f7669d34fbe83526eb11f3adda27adaff808e5df976dfa9566990533ca15)
(br 50
(pk 8 27 0xa9827df8fe8f8dcbb4448f5317f0a9533506c624a751765bb6c23a2f652b0fff43bcec2b87cc2b21f2db05943954c62e23815047ad90245ea796ccad9a54eda0fa6f13c7fada27abd2c1f72471d423d4c6f24c741c91d1873df8819ce532e1399e2e1aa4d74cbeb189139c739bc62c21f5475fcbf77e32b376b281089d8ed06a611e130f8098c8ddbc2f51adc23ab45de959a954f2d875ea630beda5f0bc468ade1a8bdd80c24a21ff8f4c8f92e8207d1f3d8c4b1833fa83a251a8e99043a02fe97e5f5b1460b65cf948332c279)
(pk 9 22 0x8339e530b8b8ceb925a9196da79a7aa73ed2ad124c68474c82c611f520b6c08ed45954a8fb08d4721f5c61ad30131ae8e6611c8fc99478b89b3524e9ef55b47969911bf7a4faa9849ee3528fef608cb992f56f1b87d38ac9bcaed089ed3c7b5475e2e7b7a946235fbe138f4d4a3d0263c6c7a6dbb588fe2df1ade7b6bab34bbd5c634fb609cb32517b11f33d2a79cc1739a28322f4b8eaf65bb737398dda71d89afe7b6fc54a78172da5ddae6c61baf8f24b25cdc1a1bc8ae8ebcc499bd786f92737b0dd2d6ca34f28b18f47902e232dbd5667697115f3f8b727abce72d7f8306f4f02ef53b11966ba8abae8377e3c810dc5d51df19d8aea350d13e469eb152847d29653f98265d5a83dbd2213c923eb34098dff823d19413ac45620d96a1f494eabfbb5b6b31e4c913abfd))))))))
(br 230
(br 192
(pk 9 29 0x559d566393175fbfe05ca56b193ad199ffc290409da5f9ae3d4bb89ff97b600d997c4452bb09aaab49b25f7e04eccc88ae608171ae932da3b198fae404344e46053968eea3da71bd9da13f538d6c76827f1048c7f3d96adb2cdd956b605c8cfd5c5db2f157188f6f44853adff77e8cdcc0b84d46352f82b9fcf93295b0afee42e2e13970eb8bb993ae45a3d7b06d98a257ffceb3fdcf1759c115ee7221b2c27029353cb7233393adff010f6bd8c020b80bd9ab4026441a7bfe22977f8a7c1e618f8d6c51bd419601ed3dc7ca790422e3455e2f51bd3fc77963bc2439277fceb29fcc75dc87f05c336629f44eaab1a49812dded3e9b86353d1f1c8debf8b49d6880944c99dea064917fe4b7df6dbfe7500a8e312dcdc2188d8c008c9d636dc6b262c4e65f381f0bf55362fbb08ca7bb35cb729e1a06e4031986bad8aa9b136531ca8dff011b9696e5b5149f31ebb509511edbae5dc767b2e3382663273d5c8f69e2308ce4e64339d50d14b720608b05af4ee3f99d035b477a5411bc117b725fdd9724be216d78ffccb12e409ae2bcc888d7632cc4c4bb7411fd093a8e65ce7ff1ed69ecafab83)
(br 196
(pk 9 25 0x1782d1332b3214267f8c7063502e2e9c80f9fe12b9d9993985b45dc491c9ae8f827263bc248c4723416834b8d5d82612bddb91f51a9945364b8253b3976812b32faa8684c5a4dcb07d1964865742cbe2d18c68dc62e652e5d1318b89d9918c9812a7bacafff8ba77649da4c0b86a7dea7b2b658ba4c255688d15997cb63716e4f3ab9abc6f2e75e9e118bbcd661a7b2ac4c6bc19fc57a8c4dd9b537fc759fc7fe31ab1d6921af6e47d530d4121a7641fabfe91753c5bd3e4c6e5d068b0945e7217d1f6306e9b27d32161797d24ef1716c22bea57fdccc5aa30b3d8be9b848129c93e98c229b1905c3947c253aecc01539965fab5c62fe8caa9b1fc06655fb3792ddeaaa774a5bd3c3366179ee12111905c2dff8bea5ab2191f2fab585025ea47cbc2659a4629e46312cd2d06fe3193a2f42471ae357aa7a88f50b11a5b8aadeaf8966bad946332cd763791f128f4b41b45c8cfbf08ccba493b362e4996cf58bbbf1905cdb0d42cc8be4991adac5dea83589aeaa7a8173b1a7196b181)
(br 178
(pk 7 20 0x3b47cb67f54e47dec7b715b769904e4caabe161cd3c890485e5b4cff70c8edecd4ab6618c645e04b1b391fc68f65a2d832469397220ff06661f1135396d67cc91c44090be90c8d5261aa7ba5660dfee25004b173908b1844dd12428f65e7fc6866cc2d4f23e1709b692384a61f7a1e8d1681)
(pk 9 29 0x6412a318951098e5ca904759941a94257624dea45dcaa8b981296c3e3ac2691772a462133d48bbb5c9239a84d99632a767d2afd45ea2e23e64b6bb053a88fe828f93ef5ceb919bca6d8c2609f7e4148e67d029c466a487d0a09c260543eab496c6609bc37f4bac027b6a6f171c9dbbf758c628b1bad7413d7572aa5f2e60bb4755b73335c5d053d1712877233d77eb68c77209174bc47e5dec135b4eb86b5d6337baee66e2e973238cc04d1863efe5c6e3bbbf9631a3e250c82596b60252fda18c8fa6f17733094b661f7a1bc8fbd2dc247a76cfa2e8b66645c26c8cc65a84a6863748b8c823bd392598c8533e8e4f47339230539ec09b36240e5eadf17214263fbbf4b3dfa91883fd17a89c722f6333e8cab5cd6d0dd54d718ee69e0d755ba5d6760bbd2967533e8254f48f26441a990998c6e1a81b957a8bcb449953bb558903e13487dea59a642b9a8bcb4cfaab4254545d1898e5620a88fe02c6d669d612c4a4ecdff7f7))))
(br 155
(pk 8 26 0xca07327bb79cd854971c93ee7933ebfe25d7242dbdd6efd6681246256a2e67d62eefedeb32d9e9ee8c1e6e547749240972a932d975189ec9c32230f32b3d5f4728cd95665e13ae469238e9b6a8be3619a22df946e2af49d545dc68c519f30d5262c1cee1a3bdb9ecb4e925f280661c5e7a5d35d98c7c6b93675b2b0ae7d09ab4ba5bc8c16e3321f434137b1fc138cddfacd31739d989e1f5272ea20e48eec5d07ee4604a5d5ac42e7d5bb6c2fbf30fa56b681d6c07e8ba3e6d9c88661545cb5ff89224324696753795547d2b08c643354ea7906a933c8b06e641c91d4a07a2f661e5f2aa759edc64acba2344d295eeb8524dd3923a4472bbe98be365993c27a582462e15b7e1)
(br 125
(pk 8 28 0x3ad7f99b61c72d33baa605c767bff1dd2f0325fec05e330175bcbef5a55685faf278ae3ccf86b8ec3e10175bdd465972d01cee7b2e4517ab5ea9f931d4ed5472d34f95e5e264f97c68ed74977b0ededa6f955769d78c35c1d6ce9399e688e635977aadefb214af273d9dfade0664f9c96c5b7541a89779ca9ceb2a73254ef61aae8b4343973899124493de8b7baebc13256ee89a76d9dbe52c46d8965c9294f244ba8736fc21d65c17b7)
(br 165
(pk 8 27 0x2c46895991f2e9d8d492cc42509b339438d4392f095ea0336156d191ac96d86587dff187e25f64adecb3523966c5fae3d82fced308d1f59a12877081cdb49b7df3accd0d4491da6c28cdd741982435650b6989f71a92b76f5614682d7c1ce2e176d25664d305c093c81af5d1f0b3ca45dccced8d97491d66b34c2c283adab325ffe2489d32de8c98a2aa074dbffced33daa72d16d1ffb694cf25702553236552d64ac44f0754eeb)
(pk 8 24 0x14602eb7ab4b67fb89477f7197c39461a262f8b0aee659af992cc682efe072a73344a9d477ea80baab7c7974a8974be250569996e25f3ad6686bb8ccaa1ac4c6207930b50d76aab08f25b766b85d2d9144eed5184dd82b6fa8817fb1a66864902e32c2e934e25940a12d1bd95397ee43d972b6b3519744a071ae5e038948c76790d658f6261dae985ec683c8d44d11844a7a87466a30d0b1ca884c7959c980661d199bc8a6a2f2b3437c53bae83324744acd47c5d758959ad12b937911f4acd7ae130859ae2deb6b37aa3ec5d47bf31725f33ac6bba4f202f6f08d751655995d6da9cc8b67b0705edc73bae2fdbd2e64ba4672b3d947296f137ce370d729ecbac2d1b9507545a7f68c4ab538120cd5769a184d474b0d0b5fd198dd2e42b4c1740dff2d)))))))
(br 60
(br 210
(br 134
(pk 8 24 0x2da8ac4be2f02e55cb947882ea5c5f2cc96d3eab174fea2ec32261a35c972d3d8c6a5014baac5a1a29a27bb734d53094e71e8f9314b22117fc6bac5e8ff0bb03e69f825b82147d519c3fa5b2c671c5111fece6e8665e57dccb7d2fc22e9296a1bbd9d885d1fccff3d8ddc4ce0f16bbe24e29791ff7d52bee2a4b47c1e8f1df1ba5a61a5b511132ad4f6d3ae96641014b8a9e9cd74d39ba8ba7fe16ed65f8ad50793777ecaaa73c71194aba1779bee19844bbd2115f9795f753cd71ce08e6d6e2658a35c358eab31d746749557472fc83548fbd8e78f94213bf105acb65d6398c5a79b141597e3b7fe946e1feacf677ece71df72fbf6e92f20fc9db)
(br 102
(pk 8 23 0xaa8f9eca4168d3de50f665d8b57dbe56c02762506b84732332afa6369d45c369923e342f2d61293ca9f04759da9e085540b94bd0d495ba57d325aa4c34f648e2d77e8c5746b0bad76696a63710246557b1497804ded3042a1f76bd40b970f81740df60f2e99487c3c8e62405d6c764193a7947128d6f6da3b47b8becb697517c995e8f6ac76206f95523629ae2aa1f22b0bae4f4b65d822a8bb2f6d62a3be51e6b91)
(br 78
(br 95
(pk 8 29 0x73610d741ca735d09bbf35f6f99ce0bfaa98838e3fffcf4832641fee34f9b6d8b6d02b7fc3134e8c26119698469b6a983135b38b71f923279f48ff80f306325399cf299990594f20fe9335c8adff2f8c6765b3ee0927d974904f3cc45c20f34f987cdfb6e3ba463c26507d16d7f2422e0acb33f86bb2a3f2653ce659b396a61f61c75b4c9922673e91d8ddb30d4cc3d91684220dda7c8b7d2fa2fa0a5d5376a2a92d7a7ec4ffb98fe8ff9398e792189ce3cd3371cf272915be83326bcc95e5d95f41091398b41e9f1177)
(pk 9 32 0x416b3f8cebe0626ec2134ba2af5a8c379f056bf806950b93162924b76531c9f2ccfe6ef52eae58d2e5c88b9ed15dfdb41831a0c09731e7b5bf31056fcf08c78a1316fccdc31c45da70d16b1a0dfe1ff6eed42ec28309b7c89cc92c116b150bd3f8cdb414fffcb7771c606fa06bb9bfc084d2eca8aa7ec45f88fe37ffc9565be9c67c91b9da2ac541ae48f9f013dbd64909bfea33bbe562a55f45bf604c0ab99ace5c456cd7c5a9f3dae45f3b5b39bb9b746b1610f08d7f425a602a25b4ba94b54f8dcb6ae4045ac65f7657d649da3e833bbe5ff58a8cfb8f7a419a7db5b9fee3451f2e6a504d84227fcb564920b19f2d92152aefa4553123e8a2d32d892ebec188aa5c189fd3eed2f925066e731ba5ce29d4a8db926f9cec5743b3f9ae18d56f53d249fced95928f975876c2af3eec5cbc9fd851e30c176acda66f2eac46b9171411c235d62a50d59cedda971fd065d1b9ad46b68f43c262d7cfd88ac3fa7c938a45ff8ffe4b8cbef582b3b8dd0641454fa8df2c28a739a0d92232e8be6b8eba233c128c4784a79681af))
(br 72
(pk 5 13 0xba6bad8d7be84ccee605860a5c9fab174b71d727b2a82e8971)
(br 30
(pk 8 38 0x1ed04e74a33b2a2d11016bce36914e03a727d65399b2c56b7c88b62042ce9f3b914ee308e84bd6ed61098693e82b4baa69f655fc8ba77c8b4458a735fac4eeb7af39b15a7fb2c53f7d09fbeb8dda37e2d4bbe6bcbf08e89197339edbfe5f410e2d296e13e209878e36b3bafab123611762a950658ca8fe85c5aca8925f35fdc41897971be5f65f8cadf75bf07aa6c555d58a9b653dc5fe2d114f9bc673ec3c5ac55592398c3b1ff040f196eeef90ffff328b445f2b33bcb03d2d4ae31fcbf2623dfff9ae85faf2fe7f163cf8dc54700879ce5c19152d4beafc5fb392fecf43fcb97d3e45078bb626177e968d95f06f954cb9a3b14d7)
(pk 9 26 0x319b86e1bb58174976d8c446cac79afe6dcf8ca88b86e977d34ebec182ed7df4d7531cf6e8e1685a7f1a9ed0b88afe832dd3f7dca4b2e8ee6e6b25ed9140372ed21173de28a5e64fa3d06132fac58eac1dd632d748ae6b538c63124abd3afe973728cf9cc45d25176e45b9be52d5473da59176ca5af5894b0655b9a4abee654f6b97ac8aa397c94eb1e341a7fb4ef9532d5a7e26d88d2dcea94739841e6c6ab0d51aeae4f65cad4476d3e1a7e69fdb5fd4677cab107fe696a9a7fb48c5359dd5396d38defa318c7454f3b8b5a72137d07d52d792e3ca5589ed5fc76e52f11745baeb6cdd7f42eed237d8ca5675ff98bab500f13988b88f158db6716a5cbe0c4922d2f59b77d08e9cdf11754c67a386fc4db062223735cbb34bec19daa7bd545469fab43e6f8dda7713ba5aa8292be5914f8e4b3c8bb6d0c82e02fca87f7b2151b2a78b445ad8506f5afb91be6a9c54be91b0173d65554abcd562f0f))))))
(br 230
(br 125
(pk 9 28 0xa3b72b2157189b825782ba1525e56bea10f3453e8cc8ac111e6739677fc6ec4568ace944bcac25411115f955d1ea3ccac5195d4f6e0d6a9d2f9a122ec795fb50baa47976a9e05dce945d4c4e6bf7624ffe4a4b8f2f96fa945d57bee0bceff8f9b245d82ffa5cf4b69f23ea9b61e3cbd8a788e8a4ce704ff0796d2e965d7fce76e7a9f40f3718d5e970622aa98884a84a9e11bd513bfa5af1c8afcce7be5fe0cba960f554fbb8c72e99d19bec8f1ebdf67a85cce18a9437495fe07ad8ffbec0c730f57afaed42a45418a2903c922b25c1e5f3fd6e8cdc78a4ba368e5093ff7cb69fe07e2ffc54dff7dc6fcbaccf6ed1ba172e9be1ebee73219cea61bf16df87a6eb376ed4af59bd4b67aed2be09484c35be63dfdf67b2eb59f73e233ff88e0654223cc852e9a754f6ee34fa0b1a2a7fc3c250453e9d6d6b39b3b141ea435f3099ed7dc8ad19e4863df5bbd1035bf63a5399ccf67745b53d5f757aa75288b953845dfebeed8bea554d8aa2dab8d7f3fcf41edfaa3fd2eb74254a35f35183ab)
(br 155
(pk 8 27 0x3b1af9edac4bf5fc446ebef1b153e442ca4f437a27fbb2134ba7d06c9df26c375886edf32b45065f9fe4a7a50c6eb043e31f30b5cd7835e631bfd7d628884cf52ea326d06725b956e70324a94caafadaa7fe408bc196db5062495fda73ac44f426c52290c778512fcd5e9f7cbe1f215765624d8368ab8a2e76eda95c446b76588595fccff0a725d456a5bdc9cc45c1f6fa732187ff33926d3eee52ac572e65fb0a4c4927735d4cdb7c9ffff36c86762616946b83466218efff2bb7c22e6fe4974c9a30c75f72390df9be7eca539f1c2e175d96eff8c683e62c92e4881f190d5351817b62f54cba836488bafaf99608da7db3d2dbd8a5b729f44d69628dfeb7e64b6d92971715ebce6db162bdc94592e696eb0d7ceac53e942ea673b105d9d5)
(br 115
(pk 8 32 0x36c8f32777b528dcb6165ab1f8c7bbee5cb1a5d7f7d95c25f6d62f7be9f578b96328a5cff3db4ebe9d6658e10d4d587b71992ba5c2d6319847885754ef754b93d9aee54419e58e16a7abceb958977faaa563dc7b25ca96944f6340baaa313a4c6e5d4b8986e7137d5f46568cd29c2d6556d15d4ac92fd031b8982d0daa0b9f28d5f2a2baad6d222ad1e3023efed9c7091ae6fbd40ba8d2e5b36ca7dc681a4c25111e49f4ba837b24dc6e47b8f7a4bcb0693f5ea216aa6322b7d80a96dfe47a5f32e42d2e4c4b5b3528bb8db9719919cb942228354eb6974d6554f99540cd6ab75abc650925a7da7764ca8de5fa8abc1b48f9725f1898ba1aada5cd72ab8d926b099476cba22774b9ebdbb)
(br 133
(pk 7 25 0xc62e9ea33b7aafe9f1ef18f49c7a3e852be6b5462d882e0b17a3ee3e935c2d46491388d2e5b2ebb27fa12e676351285fda8ec5f71bda9c256fa5cb6831b9771cce0f3b909528d499b6b17322819edff)
(br 165
(pk 8 27 0xb45d2feed627cf19640eacbff192f6caf4b2e957be1265d188e3bb2a113ac797c9ae7b258ee8dc5b6bee92956ff9d64dab66c4ee35c23a0c0ab8c3c0d47e5a8a4c26e32f827561aeee559b8ed952ac25529dded068a7fceb1e54605c758e40953e84587ca8a6c72495f095af8d7a58f015277d94553f1178a2138fbb17c09cf81724c7cedf6b119a34ad6da7b9994346232144e3923e5948bc4b4da84b495dfca250d1898bfb605c631ab8bb46619119ae2c16a3be0f3461288b1717bd8721e76ac49f849ecf93935a58311ae495fc1edfe3253a889ca4af4db1c5e2f9cbecda96a3311078d73dbb9c6a9df6a98315fc1ef935823d8d5d5)
(pk 9 26 0xb0bdcd8c2693110d1cc2c478d753e0b970582d7c368ce68fec89975d92da5c188691f35c8ad198bdc62252b190c17c5f3e2508311158b1c39294d71790c8d91e23df4e6229ce07b6c571118485728ec4b742a78177346635c44d7532fa6daba3c9881715d1b54ca9e94c645642a8ccbf9238a3fb4e344f52cc5e1371bb13953826668875df73e5ce8a58b41ec66da5c787152b3448641725742c2b539d63c89b2d11b108daa74da333431cbd435c71f5f08cf9d936be2d056e2198f4f85bcdda7f8643c59fae3b8c2d2772a63853865da277c82b07b8c771205ec4468ea8a9d4a331ae8f83d2c450bb9915da2d2d975031ba5ddc2d99395a3513bfd9467aaa700bbb5d8bc52af4602ff21791d2ac41edf3bbd8d6b10f6edb74a8fab045262e8d2fbb7c95526f93bf358b7c1a76968b16c34baf916b7cef0b97f7f8eff664d5a5c97830f2f6371285f64f30b2da85254984cba1bff))))))
(br 105
(br 88
(pk 9 29 0x27e5bcd95e239c538466f42e61b5666b35f76491bd4f51f54e16bee074539de518acde6f14f654e737cc2199047670cef37da520f9be67d39136d36a674b4165613baddf657a3d72679f74b9bcd9ae1252186b969ed54dd23cb094bed6d2bc86c9e6f147477f8e5e4ce449caa0bd69bd5539aee662a4a1c7f19dec2661b518925866b33db1b66b83bcdb25f2e33b96fcdc56719864cfa33c5233db71a8566ed7365432638f2628b7a82efd53a8808ee1d28d8e0eb14fb519d381d9f8c4e5525010493fd24fbb5ec9f8661af8419f6af4f61ddb20aa7523392d1f35e332a7b3be905c56e41a3513b9da4a4954d1c0e0d4e66fb66242a17dad0bd5e8098f93ee19d311f397647f63ee67d3d84da6ec95f5cdad9a215efd665b8ce6b8de1d715c929ebc76a343e514fb8f635d338c2ef367910ba288da4943921de610de6d7d5b4a31247520258e34f1ea791719f522ea2c8e8f85812efe242f811917bd58ea9d2c26524d83ada4b3a221b4dcc1aa87ccea7cda8e10c1f785e4a4ad53afbf4953b6b5357)
(br 72
(pk 7 34 0x69b6c666be042650a1716d197fb75141047456bc0fe6ae2d207e28aff63f9f7857199d0939fc92471a1df7ac54eaecbd217d5c855ac578cc4a716abdf2c549423aa75710d0916924cb2f24c4775339bda3ced384e60b995)
(br 58
(pk 5 15 0x4538fe1de6a9e7c3a767b10d19bcdafecefb28bbb8ce6af4fafedadb93f530798b47)
(br 40
(pk 5 15 0x37c59eced319a276d5316b1d4732df76d55390abe443)
(br 34
(pk 4 12 0xb1c50fdaa3b7d156d56d4669f11b35d6edb)
(br 106
(pk 8 21 0x2fa3386ba0b7e5a19a258e7b3fc8394b3efcdfa9df602bdfb76b1fc1e712874db524745430f993b77f53a43e51c8b891739c94347f21596a7c71ec2e563b4e390672b29b308c2c8ae51ae9704efce753c48a14d8a17ad3078f9072bbf449239971de6dea3b4f2b6665958112b48bd4eefce54f492f36af3b654ae8463c199e5d63ac2c7b0b9594f4ab9667587199b1492163c99cf60e5b5e55e98fbf48ec4da604ea7895747b0a1205efb83b47)
(pk 9 31 0xbf9cd470137c0259bbe271537f287ee4e6d64508e6717f79b4435e2285635fd896d6ff2bdf6771ff6e7a70da3bbff12495ee7d2a23fd4ef957287c7b3b652ba13ed4372af5702e21afbd4c2febee442436579b42e3cb4d44e21de1b423ae55e02a99ad5deb338b4953f942547866718cd8e07cf46c84dbeed94ff1339c658cb0afb0af42d39257f15f8d4c65a9a1733b7deb425f7da5252a76b0784ad5efe322bf9b1697da4bcce2af7d99deb35bb650a9c5ce8e0b8cc2be3a33517484a02822a7c7ca7b02f6d2073d35c0717efe1753ba5c612a3e3c8265fa142545f67b46682513d19ca715bbee8c1604ce35c8665210f98eec1efb33a58b490c57e951cd7136216e7917f0a52ae2d251e58d707e2824cb21b0aaf3587519c784903abdcdbea31e464ce4946c023a09fdaba5bd684aa605d8405dac2a7046423accd6aec5b90629c75beb954e7b4288d9fd1f150a3c55efb343466be8497b535738ef8d71fcd68f3da4bb5)))))))
(br 133
(pk 8 20 0x2ff05251973af5b4a173b95c64a2b8c0fada54a57db4786870425dbe6ecac4eef91b681f364f181f7c676fe10d6d4f6dd3e2bb6c357de231ecc0e571639c1ca50e496ef46efb2cdfe40dcd74e317ebc2f6a36f8dd8ae9239f1c185faf64adcbaff9c7ce3c63edad9bec90b5f6f97d5b05a471bdd7764b51a8f71dd2aee31959f10203fadea671a8f276e3acd84ba321a35c3c35cbe5b0094c10702ea11d)
(br 119
(pk 8 28 0x57bf8ddda35e959f73fc57758e5a62be9612ed252af24b29a9886a3b98729462e7d614a319b1cec4e3d5b5b5537325e58b5da5fe23b11b73b767dc72d3424af4bc22bd4ce37f9797c8870312e0cf92c1a0fc50369d843c0bfcd445794ea9a128db6b5ec252ed2d624b5e988973c8bb423a2c56e1daf65416abe5ffc2dcb0b5b823f1c2e2d9ea58697cf69f41450c75732c5506c254d85a66e0dc390a9d88d7d2070635ddfd2d7a8e3febe8f252c35efb6b3feff15c3d2d3e7f)
(br 161
(pk 6 22 0x2841ce6a4dbc22b894577684a8db9c71eb1418ae337d7fc48e5a9fe34fcf8d7d7fcfe5f23f3e24a8cc0eae42a21f302eefc5b9273f92061ea31b61ef585)
(br 175
(pk 9 28 0x1436ec541a4d1e0da57adefe2c59273a522a8d458b6e59b6ebf8cb713057f3b78221aa6ae718ae27c452ac6bdebfe5f0e9ffc605ddfb285b25037fc53cd62513d5fbbae3926d125151c7e843d52be36f8e3c5205c2c748f83594f32b1b5e3579ae71e10ba45611ae335e2ec12d9ea7ff1e38b15fe251698d5c46b84711b29ebfeb10d2fc6645405d6c38cf06042c78cd738abbb52e9fc297f11385638d93fd0bb25ccd661b741c1fb1150cae8f223290d38eccf435c59ffa30eb3cb1d7cffc1810f15c1e5bed824e3ab8f2a11aeca5d14c12965c4341b090633e632694efebf8ccb3e7f19d06dab8cd60c4ff823c954a54eaec5c5da115d4bd903167c929553caca53332fe2ed0d88b6a9f985d58998ccbfa3e52bec10477300f8e91ea75f295df9ad2eb6ac553a3e75a25da4d715f7d1d31c1e63e6b8644c8a0d05592ca0c44d978a5951fa30cfda4741ae23ed3ccca8f873bf02e535381c7250b3a4dea231e5151ae5fc4cb63fa3316e7dc445ca9ccc7257d6a62e3d08e3e133c80b64e5cfa35cc5c7d094328504aa4532648e54f1205c5cb)
(pk 8 27 0xb1a2c72c65d1989c97db27fb5f654e6b97435de86459d60491d8a891ab1d3e5bcbb4e85d92ed7df1258b1af190ed3b246f2477da174fb6d8f4601714b9692c4c0b25c8f984cf46e494fbec4ebe86a9506c51e86b312e94923b1df6db76659ce8e083fcb975da7a2d710d4f9634613518f2dd4aaf54c8fe67fcfe657e4964935a06ffa171397426fb7c9ce0b6caf3f92e3dfe4120b880cb629fef947a7c740e8cc346bbe47f495b61e4988d6e4b5bafe07c572d44b1e0b096e0c44cb78f03a0505f250cb4483a649f2d2dd5de806171ccdb965305ebf641119fe8f8cc2ebd35c73236102ef54b193f91223730e9465a834f8fe8ce88643d9c14d7c11635f2c26010e836f946ff19c3d92e385))))))))
(br 50
(br 210
(br 134
(pk 8 26 0x16213cddc6ad7ad8ac92894437e7b763ab4b77d8d46547319481a52495f3e4fd586e1e21283a56483c6e3c809dcce4935ab53e7257bfc426bd3e0f6486b81a98ee5b2fa8e996e3faa61fc9e7f8dc88021bdb9ed795f2b56ada57913ee7d47413dafc9719013be24baac04bac91151c6e7b7d97d3e0f718f08de4996951571aa1d99d674a9f112bc02ed6ed356d88eeba64af252a621ddbc79a66f2d1e6a048a7a1297cf6ecb63b2ef38f7262f425d247c6967eaca2ed12dba62ea5e564b33abcff738f5ed544f2214b1f8a9e455825b4ba8b4fbf1a76713d45d2bf9ac791108ec97da7c8ae2af07831ab105ecdf6c1aedba5748ce37e736cc8064a52cac37a994a4f19f255433945a65234f)
(br 146
(pk 9 35 0x2595e8258aedcbe27903b9022fd574a5c8f23e06721780c245f11aa9686e968a96c46aabee7900e9d2be4673b24b24f69606053db284ab9552be094b6e22fb22b7c8ddac451d817d84af911415caad8bb48b727a5a0d15494791099639e96dda6658f38ecd411692cf2c98188be53100694a522d78fead4b51cf63cbe444a5fb24a3d5709a7115053d97d43e3727ed96257d9a4c5b68f0f17d04b6974b1fc1eb77f96e02326c54af4972fc42deb7612bdb67f55a564753ca5b113cf65b7a4a53c94a5a0f40edf96dc2afee5bf22f9c50eec2e9a535ab41aa7cb07889724fa98af64f183d7e32811fe83f63faa9b76e47f107996588a968f6d963c427dbc7c2784219554dada65b1151c1e7747ae96297037ac61278e5728f978665ba5cb65ba0bbb88efc64bc1906e4b95f2cd19cdeda212bf4b529669bf38f6a85f2dbb3bbe50554aa462a3d0bcdc76b6ed11a0cf2209e58ac2f6ea1fcc9aaa9a094b2d9404441e7fbe451d9202e2efc46df97d7f2a72507abd54ff7c93cbfb691d80472a39cf53b69e8f71b0d1bb4c1a5b40aa904b464f2651b9745f1a91c974af084b5be7a78be4ba9aa911d)
(br 194
(pk 9 20 0x6d93d2569ceee2ed4f83c025f55b10f57d2e135b8562c6bc1ece359fc6d93d2533ac54f69d3f042788dc16d84da66e09acc3fc120cf992378dd7c0865c5b5eb9d06c25b2eacd2eca871e2b1b7fa52adb6c23f9138c7a35045d5ca0aa9152d15db17f8437afe834706a0856419fc4fd8e28efe0914b677f6693209909905b6453f826c32e0d9f253a12d33fdc51e631983a52fee36d9113e456ce957e199623d419f1901287fb46e5d2d3f91b33a8d6e5ff0b8c1e8f3b41e04bf3ecbfdba0a0c4fb12bd2384f71a6220e17197c5a3ffc8dc0f967d92e7667719fd1e01b74f8ee5a4525cef2e94018284bec279fcb72252af81e3fc791ff22d656063b845e8b313b70476d67c62dd7546340ff1f5b3264ba6c77849c6bfcb0dfa63daa2e811dd2f6d04c5e377dae5c546ed5555bd4b52da5d29cdf801677694ef936ea9b756b13b94b95066197196bcde0845a52946e04448fb138cb11baa58dbca5c55f75)
(br 224
(pk 7 20 0xe91a40e09037b4bd2c55065d57afe3740c9747adb6f22b494a5a9aacff6b0f25a1b8f36220c0c7aed54fb7b2311a236854d30486bb7d3cdb53f08e97e1e4ff3f9fd15aa764507bda598c7797a6103e5296ee1f4f9ec1314644fb300a0db4279ee0c418c556108ec0fa0d7ced2d30a3f4f86655a0d0313c3cd2b0a8b4bab37fa1e8fe9717f04bab325e17f63122abea2b34654f75)
(br 230
(pk 8 23 0x331f51af69ec5e0f3b1a8247c47c69e44fb320ad9eb261cf4802bdf96d564fa9f40d538660146c8c29a53b17ada4b6ad48e19c5c9714879acb70657acc1ebf03d3f9227c1f032472219e944f4b22b237b613c34053ff6d2d5e2068d879dfc103ef3f487f5b169b6458bae8967a9703d2d5ac59f59976c56d1157fa51e4c957c1883a5d39ac024f769154bdbb7e0379c463e8183cbf0abcf3e022d41193b4197edbc9a796d1dfd1519146a5f5caa68285cb90235f6589129e54c69fca57b2d97e11db370fe8f22e37b42e58dfc221eb92dddc778f91eec1f7558f75315e6f05093e57ffb2fe4a78241378a9c62d9fca4ce82ba03ea75436d6683531550fbd63f8a43cc67a5f8dcba045f1b9ddb6bf97410cb03cc546fc35b697e37a9c575)
(pk 8 26 0x798a9daab81db562768e9da91c44ba5292d4aab2f8fa391756df7b616e4921f8308d3c2282b72de5f28963afb3da4ac95891b72a819b8ed0e60dc3e5b74b9d4f1bd9877b6ae4ec27d5a4d91cc3e5b6cd219ff72d4be7b58a074720d7e2294f748725d4b91c120c0c8226e736d6e3c87d295cbd88a54defd43f8eb6eaaa331a580a9f1e125dc24aba65998cb38f209b91f0671e98a57468f4b353a1ab4bd512de2eb7936e92e90af50e48c7b0cc0df170c40f8f27f16d948af5a12bf7518dd1f615141378678f3d7333b934b208e4397a9311c3c847d31d475e2b77e5d74b10b9da66b34c9ec5c790e57e51d93b76d0b6c9b2bd64adcd74f20a5c82f46e3a44a207c377a02977a87fed53cb631))))))
(br 145
(br 133
(pk 7 26 0x11e22974643e815ea2fbd4982edf8c270fa34b7ca40d0438ea920b59d788fb7a38beb6ed09e6e296083aa6492fab88fab996bcff62b0a7193deaed32d9d536c0a5f6557ac5da372b96c85d247457029b915ea37adee91e51e521d3a81f58af8d95515edce327b146a9361467880fc46eb371b0abc0a35c3c5b652913bd44667fb)
(br 105
(pk 7 24 0x2e090450d787cae705af9b792575f1cbcd915624dacd8efb617a8146a0b677a06ab94ab1029d414ebe1bc2e0bb2d303fab0ba63e15c3adcc2aff1034e7d0eae5084f0f2b6115cf2c551d85a2070f23d1a2dea6b942c707b7857e267023cbaf38918bee2f4a9dfc6d55c14836efb4786bbab14b411fafa532ab135f8c8a834588d66bfb89fda277da3d1d8b0f)
(pk 9 24 0x47e2845654ea6535c9b76d2becae0c423818d190b8e9ea2f99474688c8a11e583c7a9792076396c385a170debc6457b732aa511688b719974b77f6cf9c5750cb718751d7f18e1f883537a53888e5d42e4b8f114f43cb7654963a340b598732a5e446d5da71742ebd3608e5ba815afe1d8251a885b8937da739c56b66bbeec4a3c20f26b8ca858eb35460eb794925c4a5ed648af51e2ae2bd5cff40c4e4947878be35c93164b5d59a892e8c35e086bfd8af1987b921ec4964b3fa4f0ba53597c1e17e5ab9b5c5db29437f5e3334183cea1d2178fbee4123f8c253fb086b86bc987d6511919a94a738cc9c67fa8e575fe0905154416be2ddbca522835e9c70b88acaa8835e97082d7e84c787cbea1f3f947f6cf963e6b94a4dea237ac2ce38f2490468ff16306ff6641a3943464151ab9033f90688b6c9650e0751bec923ff6885f8c3c0f2283a064958bed4423af8cc351907e241075f8abb)))
(br 125
(pk 8 22 0xe7aa2a1236be2d3b8dc5f1bd141ade5d2d81df2424dd069f9756d292e9ffb0475fc64bbfca38dd952eea3abd95e1e24a425199d694ceec6d78dec8ae98077b59bd68ce7eaed877bf826ceca529ba8ef93fd929f079ecc957819426de522b448ac941ade5d289b9edf64f08d44a2f4b65d038d3fc11d7979244e7b1cc109e0f64f39a524afbbe4e37f8a5db6738d963c37a22ff4a27d795ea269ce55c672be4a7c35ca9c38684c677a5d7c9d6584f1fe27b6ac5769371ae2328f2caf573aaa777b7)
(br 115
(pk 9 25 0x295426b8db32bae38127b2974adea172abee4c4f87d7dc6b956564bed99ca3cb4634b84529af25119e17f4c38f925282e33b11d435e948fed99c8fcb82058d3d8b55c3c8dcf6b93ba5ca4aee964db5ce14bd8683a3e96428d76125d4e03eb62d4bb29dc7747d6d50b2492f9588d45a134b5d04f8929d546549e062ae09f10688e21236592ea704f21c98b379c38f7198b4aa33cb13cd70d7c210d2eee6497553aa9df1c4faabdb1d4bd1ecb611d032e9c55dfe1aebf8bfbbd2922f923bf773718a6f623bcb962aaae64df70865b04e4c71ae370bab34acbc90d885ea7157086ecce2bb26aa5ce4ca98e52c9db09ec2755509ac52cabc42733bbb8d7329c37af324f9cf4a1316aba5d3f5e2bfcbb490a9310623b2187a1cee32fb0284c5bc44125c4df36265aa77175ec9ff363bb3278052788e35abd4aca8e932aaac950ac49fc608e57b2ace3bf17c678a10ad2e10af5e219fd2bd29ecf2168392b168315762a5cf6e375a21d59c46b69ac1d2e136d92c342650cf92497665109b3bb12c6f4b198bf874f84a8cfe4b17cd519cb4764b2ea5e95263b6735c1aeea1aff29f1b919e4bd867db2da4a6b4facc6ec9b929437b15caa9d8ebb6ff8f)
(br 155
(pk 7 24 0x73fe5c13d57d9152e9b7690cf2e53b8d5ebefb6a383ee9295d2eaa55a99dc71a5abf6d54ee2f5b52e0fbbb2a9a94fbb2a916c443284b11c9196c39b336d740e4e1ac237a30ffa371a7c46f612f6d5aa9b9564afbe136ea83ee818744313bb2b14f95d94ef0b9661bd09571d6d291e41d495895ceb7208cea0f546f1c90afb77ee9454f657d9b0a5d065d1bd1)
(br 133
(pk 6 29 0x1da843553b1d955efbaa2f1199c65f2e271e17a35498141ee987a33b8ed7dce2fd9814d506d6562954c9971c0a3c81f4ccec2f5667749a6cb65d4b93e16a33a86c789b7b)
(br 165
(pk 9 27 0x1621d66accb135c5a2bd88312f2f584724bedb502f17aa5ce79ce3a68487948a6c483c754e686c8eb3566589e526fb3b86b9c42839c8174235c35b5425c60e5d757628434a39fb13b85b2f9477457dc19af73a95c6931ae2d28d7c4e5b513bb386b868368f089b716994b25019b0c2e1754658af838c818b16bd198b5da4be4a7c989ac2e9ae9f0d7b11d87654bb0d2cb0ec78677513df2f63da8c3241ab5928f2ed28cc666134a72f9d5843a22859aeec4f964bd35f7db3b55e07a5466467957f212d632169147397d4725db3c49273fdb4d5cf6699ae0f067fb662288ce846b8cc7d9567b665b34d35106279628d636c0a0f1e395f71b4ceefb23f44765f51feb282d1da98790e95fb22fbd9fd07a32bc91ecdda865b7840e50ab4b141e1a42815162fc667b5203a8ced391ae662be6517824f742c507acea739c7b5759bb2526b1ceae8fd4d5390924a331388c7919698795086b881ce51e8cc3c9ae2c2ba94aea77ad2db451cf96684ab4b2925da55cce11c775afb32a27d7e3c6bbb5c67707b0b6f1c69823d1426bd3ef5867ed85920f1aeb36393c6d83cae2dc6bf8629cb40c5ec1de6cdab4339d94d763bad5)
(pk 9 22 0x5987153d18d2c67c12cb9429b28458b6a9dd9388b315746666b92e4d91f5383a85a6be7a81d36214e4badb2d81b1f922e868d7d3069e4b78b04cb7422dacc49dbe3929952e5d8cc35cbe6383a5c263528c6a7cbeb538cccc5f0d7a54bf651985c24768723f9c6fc462fa9148d1e40f19a4c0f42718d75d174bca12916651302e335196f0e2f978a8599cabd4edb47df2be2a777440f4254e0ea22c321e8cc6b826e8d5d44b41dd98717be459cba303688c1a2c158d734d1efb2ded0391e47bb13ceae75f4fb6c1eb30eb4d949c1a62c46668cbe16d112824839a1d19feed9553b4d090788d7f7c814a347d7ca34fc7bd9464fd13d9246b83f8ea8972976afb86ade5d33a8ce3a128dedf6ed44b625c26ed50bb510978e10b6d31c8dc46931386bb5f7c4ba0ad7f7181d7c5a7b30d177))))))))
(br 115
(br 176
(pk 7 23 0xb7cd1f2c34267adf13cf6b916affdb59a7757be58430d7a8b8d092d5b671a4bce06466bc891d2513edfafb84fa39ff56047ccb6b34732e9f62847ab39f1c0cbc8157dd473fd1e9642a35fb209a2abf1ed5)
(pk 9 26 0x39b8c9635883334bcd7f3d8cc971306606345bf8d3e1b2b57b37d8b7239d7bb95ff20d316bd0924bec1aee364ff731cda06a3b0d2be6ac7baa38f6cf6ca8bac675872f6457037c8f6caae43dc0dd9450952ff7103a551b6976955253f6481e283519d9834ab8cc094b85cc9e734667b0bbc6b93daaed9484fc2467ea4b131ed153babdda40585cd6d2aaf9229c6c8d75fa1538efb82613ce6ba13e0f8d559427aabd93ee619cbf21ec9e1a7f97ee35551771db9cb19536471d2afe9f1e4eb1ae81e284fab8666394606378dcf40446cc7abc255e4907199472a4dd2b78baa56124be46ea464f322708f24b0264aaca585d66de539dbc81c190329615bc9e46733154b5e7706f8e5a9d64f296a9136f09f969e253edabd3e6defafe084538e6d64f1b261c55996d8cc268f4b633daa93e64f32f0fe14195f2e376d89e77598b93d57efa3cedc683650d4946b12d9db51eacab0aca3bb84cb6d56330bdd29b629e6a28f3bcbd69f49492b351d85bfda43593cca9ec92c9029464abf914e57b092547151eaba70d64f559b6abfe811eac6fcca9dbd71c9213d57cc27cb09f55d76fc1b232f94b7f7e65e4ee73a3afba7c792d))
(br 82
(pk 7 26 0x962798ee5256da2b42eab297f4b537edaca8ce09f77f2dfa284c237b327d5a605c96342d592ad3b98e09a6457d869ec1f199ebb06992821286a0c6ea32d9ecb5f2bdcd1efb2d17d2cece704340fb903eadbe466b9fb2096a8812e5560f56a4cee13228172088decbeb697aa33f9)
(br 38
(pk 7 18 0x114e6e33bd2aa613e0d8a0f2a80ef8279dd14dc559ba0fb48a9d555a3c046f152e824aed079b1906a9dd532ad18dd072cc202f573f332a35c345a33337ea9ec03734a758883f244b8201b9114ed32dd9ec84ab6abd)
(br 134
(pk 7 19 0xbac9db551ba0d5a0f0d68adf13ebdf2a2a980606558f20cf8af9ffb1ed065c51425f28ab9fd9feaaeeed5504b64560f7c9776c18bd51e2d41c91b9e9b7953e08aef9cb82d2dd297506224570ccfb47a12bc89e417754e59b6bf)
(pk 9 27 0x47945ea285c9713d5a9ffb00687c2d7a37128ad6b6297d3e5b3ba7d1dc77168dde96f1b8100db4c7c5bdc743e7aecaaca802c22d11aacf6a8d627fd9958257ab4eee35d1cc4f6b5283c6ba12fb22b0d702525b36d0a974ab6d246ccac54bc8a5a39acdf35b14ecee5394dbb79f6ba5e427b2a3773654d1536f15f32c62b251e04c9411ae0c53e970eaa6427b25a8bc44252979a08681b4af35f24bff65530e89e333494456c664af9ce0ddcb03c03cfec0cf18107b7f4e4100f197d6d20991120b1dc9044f319ccd70561339ef86a1ea39417b1ae43a13168c88a0bede905a77b0452e08e4bf7191544ed0b9079a12ee3ecbba76498409f641df478475fdc65f0780bd1c704ee0264327ec048a719628f39f7fe86e5d229d92c6228988a36ac8320abfed2d46617b7a924eee68f2ffe6061f7b6f90525dfe5f9045a652fdb754ec0427f19f6bb4a0f00f7b01fb494034b0309ee33d97d477c845c55034a634ba07cc52fdc1882552794bf3154500617558f1ccbe635fc5a5da53ba0d8a35c8332d52d48d974ee4f9622ae6084c704fb0207aeb28d602ca0faa45756719dd5a967797ca7cca92f14890f6d91b528ec33)))))))))))))
(br 134
(br 115
(br 106
(br 161
(pk 9 24 0x3d118c3234248384237bbe24cbcce8f11fa8696511ad42795e2a890bc1700b88ef9ccd36f2958724593706bbe33a14b532a93bc1cdfc339f5ea3c5a4a84a6c0f9acd381daf98671f9ae3ce6e6c1fa6222a128fa1f19c64ae1893e03e3fda8260e3782739d39d504c6e94e23494066e6673d062979f8d44dfa9cd040fe11ac3f7f80fa5cec8a0c4651514d10df4e1ae4f04e7e14d15702e3d446f8b9ea998391eff1dd54a709f871414fd8b20a13a2351957a27e4f4be130bfc47bf9e02a1bc1ce434e10d605df0fced260fc6fd26762600d849e59d28692f37fd5860f44778d2c2dd64bfa22c55f7056458f3fc93127a4453ea5119d9e965d9571eb3d84d706916a573b3d840a3d767f82e344a7392176ff31fc35a70b529090e6f8fe7fb239ac0f85e10a1e1062ce077a61b35b)
(br 112
(pk 8 32 0x6f8dcf488798dc49931b257655fced0cc1c3fc54262997314ae6782b7bedace60b9be4f38dbef5a5d054f5bf22b6122132a0abe82da0b186b082b0471308bef94f7a0567b2efb079d1090de278a5dee76e91b5d7455b2b7b2ada14f9b0efa2a6f89e0a443f8093835efc1639d83b9c4e23542666eaa163542ef58a6d3817617184702f10477d8ee20513d3b8634ea54fa380a4173e33395c269755c91adc6c37dafea3b1c7f648382e086aaa126781715904f2e82ff192b60b828480adec31334c5fd73b74a435eed3ce7a23386b7545058eb34a1499dacf4ed3e22145459ce0bec67c9288dd9eb7e44cfc727c0a34dfaa71b7d646b178168e35e2b89fe69)
(br 105
(pk 7 21 0x30c131270c58d3adc4166f73cfd4a0190ae63cb09eb8d982cbcc3364a7abada3dc71eb0c889cc359bb07ee71a5097ac8a8f529da1761b09fee62735870bcc83f5907e528766ba9708bf83e048da17677d8bcff295877c5281118c9de7a4d964ec72df054f8c235bf66016fb0f309cf4988153f6f9eb10dfdc0351c8d9ac0adfc2e65975c1)
(br 175
(pk 7 22 0x52a58c92cb7841de6c9623b28b7a7308d27585e9c68ac325b0f88143794fc22633ac8ce69d6c4e37a7d7f454962c1fdf77122964698485b3fa0909972e296132509ee2456493e5322b4a22fd9ac1a3f61afba74b634d12cc34d18f209095b4554ac322f3)
(pk 9 24 0x591905e19d64fc3789f9e5909e1f9a44744630b229d684bd434c789c46597ac6a973e67909a7a7d6ca1c717e511330f7c88c6968f1a54a6b9bacd0b97e271bc341b85861b8125f88659e6ba25175809da9d2b3111a67e6f97ed3d1c63118668f9b25dfe2b8292caf92618682e59a7ca78caa91e5eb0459bf8dfc22786232af41a9f454582cd45237b9c64fe0d1320cb058046918f406da1c88c4e3d1a9f1bdcee686916a56159a128f35c44038e2081c30142c0aa25660235d6d2d4ff63888c97f1312b3e50af2c6b374f9fe050e33853df71b245304532d1e65227fa940b93eb2c217a3c5835c479d04d4ca34d998e7387029fe822316c8e1804b21ba2b448a53d6c3f9118dd71a70c71d18f1159762b28c24c37f86bd2817dd32b3d04b64e2b85a89165cc931b283a08ce2df60b062a386222f5999f2e11b370a6d6325720d2ef835451185939042d9e6563194544f4f77f3)))))
(br 111
(br 104
(pk 8 31 0xacf62ff3a7b79b37df377bcef1bca4c6ca34a88df0af0931598f72ef513859dc241be4815ce9495fec97236578da4b835cf7b47d42820e81afa52ca8cf5ba990566a2d396c0af368f99f981c7f1a88c7b5b110b28b194a2ae72f1ec5e235999553dce16271d3845e7745ef413df53293de37571163ef51a4b9455f88e6df629b91bb1209d6848ae0b9d41073d9dbd326a64ed980bd8b889c4c055f592b113bec69f58261a67218c909a8e65df73ace751503a1d88ecd32c35c39256f52e7bcf0d764cf7598b0cca2188278e3dad8e7cf4558841d394d4deb4bacc8ab33f78ce9632bf63ff322a5b7ad2f75be3f)
(pk 9 38 0xb10ce6e1b84f5566592620183a2a3f24c142e9314d85cc7f7c8532d7ad2e3d73962baaef85e55e0667abd5562e6378af440b8d2c22740db59d1446afc672ce5f9c34b4e16b342ea17c8b46b8389dccf46a935b52d8f1e33e3d2d55eb3d7614548d749bd1c9649284a0627733b117397e16c2f5978f7d121999c0bb0e2897498d284ac4537ac2e75bc6fbe16e64be9df35619ebc6cadac7731a8fe574514abc189362f7ab4e057db7d2e3650bbd6c277c420d51d78a451d6351502bb2aef91a47b2c3d96721690c5782cf7e799e1d1f64d57a67c16f8b401d89632616949bdce27248fc4ebae06114b59915f2df849096fafd2e13f16147898b1e673760adeb4b8de0e589fc4e7aa2c21aab5b00c5fdc86a26672b6545aa97964a8e4b895261bc8c6698a6c9d86b9c53831149db9a04a8ba5635d95da98a1f3c4901b7410cb564656ce3dbe451fa538b2bf17ac56d4ebfabe95cb62284b0877c7f37b))
(br 146
(br 104
(pk 8 32 0x16c4bca012f242bde1f0dba4b6719c6896ceec77eb293ed872e7c93afe0eb9367a126337cd48a2f2fe367464a40a5b0cb3bd04e1bce77c6072ffc6e68aaccedf2523201c3547788f9a45a3eeb95d0b814a4ddf60b232d46f3accf2719638a6cc5ec30eb974f00d2e57ad5434870726e343be75534994a06a5c26280a8d5985b9bb035dad906a54b599066937c68bd85a74996de8edbb2f04df25f3c0add73ade028730bb29025d71193b665a81ce66ab674b2a3d02b7cbc5f70d2845c235d97b)
(pk 9 30 0xe0b7a96dd3de931392434ec5e233bb7c3b7be9efee8f0fd86bcaa9657c92bdac59abd5d2d471bb0a3efa578dd1fba53d1ec2298595d7e2848c2c1d673fc329fc655520dc094f7a6300c7a1cec7cd527e3708cb66764e598ef089cff51ca7aba4a7a5e8304f865a0b69e378e4ecff6159aabb9cd4f3996936ca93193b8dd065f9d8b0bfd3ebd84ee772e094f7387efeee95bce9a118f9a0159b8f74034fcaf030a51677963b7d2786c569dcd23f857f2957ee76ea7e1a2d138c8063729e23d30f10fe5c4fdc5d2b7859decac8f86aaf7b74033fd0371a3c897f1e96aabede8bc6f74b9a5a9eb393183c11ba4dce76229baf65c8abe5d284bb80fa5d0917ef8579d96221183889df18e704f5f2376f888ca4cee967697418b0ef05fe7bf092f1ee39e1cf8ca125c8b7c64790de74a74267e3b73a7a8e34eeef5b0c355c163f5b02e3dbe572af645e5b1c9eacca5c229b697e81bd8c3aa77a8e4c4f597f3f17f924ec0c6ee307f2c8d8763fa9893031e2fdc68fb3111939a3cec5ef6e269))
(br 151
(br 109
(pk 5 16 0x141f494722899e6af5b41fe3afadd1665bde225fa067645)
(br 152
(pk 4 11 0x3be889cb67a597346bcf4e8e664fcc727b)
(br 103
(pk 7 26 0xf785be45ab8de3c966a5cd1187fbbe78b26a58d1c5905c57a528fa8ee22b6425d9863b911a815ea3bfca8f0b822b38e1379546fe3de464cb167a74ec22b6c32713a64b10e4f1095713d86a52963bde579bafe93967d8984f2fdbebfe10b3625fa884c0f263c89cb6e6b3c23845fdbd8e773f04689861ca40bb1d4a59ab)
(pk 9 41 0x3168a746b9423b954acef062f5b9dbe34f4414f7bdcf7358ab9953dfb533fd4ed866527af0b59b081751cf637e74a2199d7ca584c6af53b0b139ee78233a89214f4ec664c7b3b0288d1cafda847142df33d08e053ad0cd47740175b1bd479d51139d9ed8afa113d58b0cefde77ed3c12896def3b13bd58605d5e1c7b749dbde2246f9a2d9d8ebdfc24e96ecc6f947823f8d4f4bc89db510f3d493c6fb157d2c995262e7071e586276d4ed840bd7b59ccc259649bc0909e1e945b2c9925b230319688317ab6af78473aca3042c4ef5b0cf4ed84b6b17345bb3274ed66daac4a6bd4b3f37c1ab7dec22f4eb7486a22b6b133dd9f24e2b89c4c238f70c2c05c3bde11b3279dd142227558865255e10b3ddbca540ccf574554761b9d6657d8985da594b09017e655b3c1d0564192783ad9cd5f3f2590f1c4504c0ae6765b2146a5e5eb1c84f453dcf59905dc7327ef8ee5ac47e6537f0992b3e68484cc304b554cb30ebf15d472fd62527b2d89d66ff))))
(br 156
(br 81
(pk 8 22 0x58a8f1418b127c1039c55e5961a2349258b88b27e0a4ecb058698639b132bbe0b1f95e57ce91b2fc430fcca85b0d2d9c82df0b074be60cf3b8ad82bb9d421f9641d4f1af36e64dd16fa596c2ddce2777fb1f4d14e9448bae054e549c634d846da3c93b4f1df0845854f160cd15916c3829776fa7fd28375d3a930b31b0c11a4ddf79048fd17a73b7c4f8c1fc78714e08445094eb993d041c790fcb23496c92777b)
(pk 9 28 0x14ac5065f7c471b17389bd6ae0785d061c69427477c771f985fe5884c1f8ca557b39949e1dcbcca3472279149fd89254741bd053a2ec829d84eb17a8e7195fdef589c69762b9d9dcce21a12a39fe496171b88e41393054763b5714b95dc727fb8cc5efc7fc1924df65071a584ff13e4d47820e4be59c6c312c38c8061f98d5cec2667411dc19e8d2a38b1dc52c7e9e3ca84c61f89e52bb6eb0a5ad8a52db1d4f651d98e09932ef914ae2d93c2c5b22653495f86578769f98b6f614d8a8abd6c2411351c7745248aeec7a24ef868b71aa1ec347e2ff8d6d0b28fcafac508e4540c452cff0763aac79ef71d2b1c7938e8469110d73c1a120e492083b082b4e8295cf9f58a645098f71e0167ef5a3c25068981cf4ae2c9276f7d504f83be3df31d858882b424e29dcee60f2c760da9905e88b1c821dce0d774a74251ee612916bc53c6a7ef969d43e7594bc6220063515c22984c6576a3dc7bbf37c5b9bdf44a2777bc23becec2d06c71a5eb4be37f))
(pk 9 34 0x10954e5d97b3ac12fbc5204feeb267d1ce9a502ea93b1c3b35a7872ff02e18b8cac8fe3c8334b887b01aa5a01fde110de2aef59ad1ef56381751c693b179fe2bc99e809d786067248bcf2fd5c437adf62d5881d6529d26ab02c5a4540a757f559db155df6934a74fe940a758d27fc10cf0be975d42f7a9ecaa5628b4b2299ad5e89f27b5b6100cb71abce31edbe836b49a946783125de5a8deaa85d0906241eff1b3c3f03ed38bcae0e7b651055f0c5914930234ecf0b1f80914463cc33d9150756c730c9e01f0dbe674198d9458089ee74994a3c23469e0cc193f220e27b0df6b6559ecce8f017f85a070258b0c8b29dc71b9cb2b675b1def7359eb14e05c5a8f322de14123d866904f22323498d2682caeca4af2c6b08d1e670713caecf7be8a5d7f3032f7b1d4f29e36e839179ac52b1a422ef55b286b882dece302719ecb42671c302dede9250d22c0182e22b6a9493631ec4d84cf0e3da0de8727a4e02d3ceb15e3e3dc3638080bb081d873d629f9f33a02fd947cf4c6a163a9ec35b30f893c0a4d2f64f08b99e0aec8369e8f84f5b2fd124982517704fe677099e84f032c4fd5645fe51af37))))))
(br 109
(br 143
(pk 7 32 0x25808b1aecf4fbe467d3934021ceb2a8d1933f9a1eb021a2cd292903c77fd06597a4f9bc559fe71e9b97e0100cb52b6c6a6532232fd0b9d60c5c496ec4e3963f338a2ba69316488ce59389ecb1671c443c6782f8f3098165c34b89d9d6c72cb6a8f97f834b82de8de37b305f9a54f628b3b52d11ff508f2c55b45b8934ff3d02aad58163472f97b)
(br 105
(pk 5 21 0x1f2f62dc67da7424c50ef591492af3fdf6e6c71952a594b86026b)
(br 151
(pk 8 23 0xec732276dd02ecaf5cf967b7c99e0da4b05f3a888d8e5af7ac9f6f461969a7c975662369859d83afa6f5f72964a3d4ffe7acd585b8ad38e64d3648a71ed78145d81a94afdb2bcde31f98147e02914f63689a1ed14d79f7d0de0e5fb7465f65d35b6c454ac27605c51759f2c55bd73072ee184949dde7a965a3ffd22d33e3e22f784e88e76eb171cb3667f0772d6a758debfb0c7962b1d2650fe116948d7110e847e426275167f1)
(pk 8 29 0x664cbf7a9741e7335c4547e9fad339ecc5af117a97e81d1558ba7b4d16694fe830ce533e5a3b294f60f3fdf49f85c3485a94c69670d7f56d0534d40c697f41d0c22edb7a24acb9ce7561dbdebeb9cb2378a99628b28ffc4fd128f33b7a85808169b4a8a4f829fe03f9f62bfe364455a5a97e37a0c2c3aa502abe8fc81a5d81418150bb14f48aaf4244622ad1b89af67fbe653859e300d1e2064ec0a0e34fee2cac7b30c952bb7a88d4f26812281716840cec5aa6a51cf1bdec702ea7b75ea7ab2c22224d9b2bfea383d3f2c0e05116d8c8d25d7bd4f3383fa2e2161fecc4c2b4268a03483d08e525e62ffef58cd110eb1423a12493fc0aab1bbe78e183781a5b67fa39ea11aa4d6d4b9f11229d6371aea79e8cacc26c32eb1d06024d71fb))))
(br 112
(br 145
(pk 8 26 0xdf0d22ce78f2f55f1fd1235388d508dc07aff18e526072bbed4aaf53c6ea40f5d1c459181e7aec53d640f9e9d3d5b4138e18dfe6e3a22da0b0f084f933ff9b7d4a1d2b9cccec919cddf6570ed7927ea51391c634bfefb6182ec35e7f386967f106b88b389187f33bedc56c93c309ea83c0e83ade987f1af8c6ea52dae9c4b6356eb1d4f075fd450564f52cb1dc6a52daf9265f2db4c3a0f7fdf65738efef76c0acff5bd9515042232eb0cb61d1bb995c770ba0c7f20d54e81fc5eb7bcbe5905)
(br 125
(pk 9 29 0xd629cf0566353c692c81d75f6f59e8dddc614d5b5d92cc1185dd4f073ad8aff868d2f796deba2bfaa8495b611a4b2894e9ac4f6d58aa5424a50544bbc641c320c8ac341af08b9effbec27c9a7427875533d5c577f8172c9eb0dced31feb6225134ec3e75e0fdb11424b64934ded34ae1ba91a44d42468f7d1da9ce06236e61c4dd3b14e7ff398d45e272d93d62f50435b125cdce34b6ca58ab1a3c67376aa0f1a7511a4b2c531a099db6f9490ac7627131ccdfec69f3f58c60b3e3a56c6512da8b6268cb2add3b49b4d6d7ff1c2f04a6ef66119699dc54326fcc22212abd8f6f1ee5018915bdd60bc8a91144736f0c53446dbd9bc57513acec6f499489cf6c3cc7b045b3fd3ef5b0dcd044ea22f2cb2abca4381e52b7ae84d7ff996c7b0f3252683f224a9aa396ddce9dd26675c14b276117ac23da8c48444e169a25d3da8e7a5b057b609c3d3e070ac5a5f36f15dbe59117f8436de28ae273b3d13db55bccaa4adbaf36caebeb15f20557b5945c7bd739f49fe2be29d945eda626e11ffb6a46b7fdbaf598c72276f9dabc32f5ccc00ffe4f1ab1d261309417cf97)
(pk 9 35 0xe660d0e5783d7c5b3533faef52bcf787bd2bdad8616dcc0b88da673cf97a3d5f7a878ef867fabd465c167aa7bdee3a530cd216f970f7b1be97590633926fa5a6caa3a240b85759db13c9a45ccc7925d487adb2bace38ef0f7367b144f6f80cd94eb1bd8e270572e07f331e4a5ea64771287ba64dbd53f5e2dc9bde57e192ef53dd103c669e3bd08777a6b63b0cba37349fe830b122f551590ea854f4989ca586a5e213fb0d21a54bde22758471c4e76837361b899eb6a784f09be4e9f629af03e27b1cc2ff51db72f9ea784597e626c2e4ebd867b6e5df25f6ed789e29a170e9ed4fc50d509be2def014d25b7fcaf5919def2937c4f029eb4e7ca97bcc9af2757d4d3ed9c3b9e33919b6279e874b1526914abc69858eb63d67b6d1f1bc3a4299c4ccdc35950bd3ce93dac92ee62e7c4d33c2f9c18c77a5229a170b26b9f1c1092340a0d2f6389e453fc450f6108d7bd667f32bdcf8ccffb3e44f18ad38e73d4f5739edb24762e082d077c57e2124f73e77a605efe1d5)))
(br 106
(br 161
(pk 8 30 0x7fcfe6d9196622207de6c0a364ced31aa773f98e627a5cae1d05632a524c1fb6d566ad0d3bef53d0b2db14218b5e67364c1056c2a22df6499984d2be85904feeaeb20fea9094b88c15bd57f2fcf544b61caa2625f7c260a39d11fcce7a523913acc2cdc555157074b8dc0a5b730fc767c39e7bfe0ae097eda8587ec52db7d5b3f0d72e55451caccbaf52fc3f62b7cb6ad7f96f612c8fe61f296f8d27af569d546f0b0f03f69e89ac4e130ea95a69f9fe0f3d0e6ab0c681e974f93e3544b6d35f)
(br 105
(pk 8 34 0xc20bcf139cc1596908e2c3ebd59ecc4ad266607cf511d780a07d25f60288cd44e73590213b3c8ab539805cf7a81379cc2c6933b0a948af53d24e9cc2eb1799e3489cf49785baa445614b5794cf9df85d98671a81036a7e4d87e46cdda525d7bd657bd024c30998d7dcae32e69eef96a4b7593e5eb31bda713bef1461051b05ce223b94e1240fbcb297ac6ca176513acc158c8b0d5fc27c43d646c8acf00d47294950bf15fd926b5287e673d17091e9d8253fa2c5e491a83d4a271e58e7f892a43d160505c52ae0435d06bc35dd657cf84613bd2220e5e6e7035dabecc24bd2c8e465ce378884cca1a5ef5598149f8fcebdf164172c078af8b29d111959838fecf07afefb4fcd61fb244e7a3b13d3)
(br 175
(br 63
(pk 9 34 0x45867e0eb61bb3f0fb308e7daea122916f8f4c9fe57fc5bad27f86670993fa29d17544d29f1f6643bcf3143861c77fad6d8526217c31a8b25c67282f73610e8583b9c666b61f95c3d5ead1e49b5b6eb6a52934bb14c350965884a71cddcc53a75986723337acc3f57fc655e8a11c32ce4b838d716d75ea5211d95ff49b0e78d22ef1a7c272c5bc3c5996be3767e615234b0cba8902e9f1a28e7992afc267e9cd3f18d20d7fb4b8d25e4fc681aa6cc9ff6497590b39ad98e1aa7e1c1165c693528cabd95cd03b9ffdea82524938c9c97c205c0f6673a79673e2e899ccb6ffd11a4d3a7ca33f57ab5ff411a2cd5dcd070cfe52b0b3c641c3a61bd57f650724cd264e78fe5a9332996039a574e31a0d3862dce0f20838feeca946566baec2b63756d9fa671f10fe1a78d4aa785d106af8b60b81)
(br 91
(pk 8 23 0x179643c162fc3258fc9f88e75b24c9c730cde4febcc35afb08e798744ce9f7192cbeaf5132a17e194b8d98c130d4574231a46566a21699f4b3f99e71facad6b2fa94824e6628a1fd743a1ff0f4e3243d0996a1f31d64316122a5ca2f4a59ffc0fe2294cfac7acce99874e56844a659713389ea5614bbfe9d7af0ce3251432d6f4eb3deb4957f31b883da6590e3599c1fc67d8d79f3ece32d3056c61c30b73b4ca5ba5d139a6a1f5b192085974d241a20f0a65d6396d442c4f07b2a1ae34f131d4fa50d7c6a59297c0b81)
(pk 8 47 0xe2628699fa7df72ce2349f8989ff15f51c973d2f84c34b2a282ff8d2654a7cfe48baffa5d45046f0d013f8cf9f91423f193efb49888597c9239718697ecf05c61cb4171a7d7f35b4e32b5ee20a3ce1ada759336ea8566b9aeb806c702e594a71a4ef2bfabd98b294b9c446ab3319e974269f32a8484a4f9fda70d25924af804de4fd12bc695c054142d9e810b27ea511a29f3d623804de012d28da2186a3a849ac0553e523519111a48a24c12eaccb211e592ebf8c0ecf9065fd92c040a1e510ed6b38c51690d3c5ff619456ce382415f28ac8b605979f80de3a241ffbb48a6492ba2886848530228ec3e211e94056b16dc661899e8866b53d09ad15d067c67f19755a82c32da9e5907a8e6b4b95cff25)))
(br 91
(br 203
(pk 8 39 0xba2f0176491ab978cbec6f00d6f318441773afeb6ca6f88ed330ffeaf0740bf130c7eb252375fd3ae5d3c232647e840f6626b94f46c57a2c940e693ec6957ab48aa793d8475b0c9c32ce2dcf9c53e9283abc3f22d12580b99a52899f8c2da5d4a32230a7c5642ccecaffb7c5b2d2e66052927f457c191a98fed4a31b3abd861657bec9e0835cf76499b247914505279eb36399d5bff08ef904d22cd281705e6aa5c23747e571bd3f69a7d8ee752817071a548df834f25c8c619711e18c32f2dc67f08c3f97a12e25a9337189ee71383c1cb6078b05e19ceb229077192823c34a7f41703d7c1af8c5e981)
(pk 9 24 0xba57ef88f9fd5f44df571a7152730b3985fe0f0d35a05c838614c19622a79261ba960e9c96be0d32c592e9607af8d75bc2c44a67e2b4166929b094a9e46d9ea29f4ea4a057d94fa5e230c2e08fe53d64eb3181761388ff4496bed30259a9e0d7cf16c1ee3169f7d89cbac3511f944fe9f8895d3a5fcf172c0a5d0d3c69f1113a893a8a22b9f92fecca8fe525700d293c0b96221a57cae3f8699d4ffb4865564d6cf2b8d29d084a516439c7d69f928324f1a49de32fbeca545251fc3a6b59a37ce064442987e8fa92d73c253d74fa2352c96c5908e9cb045d75bca469662ca9fcb1bda63f8468bfe5e517fd948c34b3d74352c94b2b3c4f9fc6a12acc5e32697acff02796914d8e96697ac64b7058c8263c3069964b411f974b29f5128b3ada4b222fa36e2ff8e85ecf05c2f2c87fa2832e5141a5dd))
(pk 8 38 0xa7a888b3c5b3facca202b21f86f3e718e84c5b96fb619449f93e692cd4f1af06749fd68fb9f56abcb48cebe6fa7e0a016087389655ac2c90ea943f42464f45827f1619e8ccc5e82049d7f8036783bbf7da2a52bf9a4b305cd02e0b7affb9d2622128bd6667cb8ceb51ebad85a6179ff825f1cb4c2e7c9d8489bc703a84458469c30bc1b5c658c956cea7e4a0f504b32ea1f53c6909859a7863786b4e2e869ff105813592fecbf008280aff3392e056027fcb33afce9875a2ce742d2f44d9078824bd109b1d920e1a270fe7cff94374f95e4e9fca7e9c9997c2c64a7811c675659e1d569fe9f83f2924491fb252522df7)))))
(br 161
(pk 0 0 0x0)
(br 97
(br 151
(br 160
(pk 7 21 0x3adcdea599c48b7dfdb3b10e1e648adab746bea5982423cfde11d31bc234b2b84b8e19e692d747d9131f8bb8a991b783f359ba1297e5838de3fa7566ecf505c128d40b82577495a73b0c9da2a88bdeaf4a25a3ef9d854fb77a4ad3078feefc8add4b27488756f639e905d817cf)
(pk 9 31 0xd7cf2a7ff1975b9a4c1d6f2297fd2c77a8574ee7819afa2bcfccaa47982eca12d311b8b0cb30cbb6fb3c6b84cd8e13f3cd426769524b4d139677d0ffa70c85673f97a847867fc10c3f6681a7deab788d92fb1789df253970994353fb6a4d3b88cb4611fecdd92d4c6c911bd488227fb1027b24fec554dc5ff0fe1fea6ee2bce8ef9f0e9f60b9e5f8279ff099e52f7910339e4cf9b15ff6d46fcbf0729d35887fb308e69df7ea417a8880b9f3f19e9ab108e37bd516885a0b8ed741af944e9aec71a713e0bd57d424d6496387e9f4dcf3e4884f92acccf524effc02a92d3d61e6288d88f919f7a4ac529028b4cf35d034332077d6e84c7286be7a685e7bc889dcd9d3f9663be7c7c26e48c782497dbfe9d19169ba28457ce7af974df58992a50fcbf178b5367e1ae2d191bb9a1fbe58ad333d4997089b8e5feccc28a3bffc64e7fa83c5f7ad8812ceac58e524658445e0b81eff9ff5f3b8fe639784a17e9ddbd))
(br 146
(pk 9 33 0xc20a829c851a8de9373445a6a1f08ea78d20f31b4eb31d8021afbdded3a561aa9bb20d73c4fb9271fa86a1d66ecd3b189a77a62689d36df34e0deaf8ec5d53c4469599ffc6df2bb4cbc2f8d2964576f5e72af11efc8bbcd94df41bb8b1ab86618465fc1adee68d20183acd3f1bb294bd48acf0d3f85ef7fd8d3c32d1ecf8274d8f22f317255ccaa56dd13c3f0ee78c994e9a42ac4466517bde6909c49bdcf1a58e67a789a9627831063f93f31d63dcae6f7bbc679d6ef451e9d652e931bae5a53c570ea598c3f7a1a7e9dcf11a24797bf9a528d2f5914e452fdc637b9a275fceff529fd91e9efa98d1979d531d66f78d296ec738322ba5be76378745a9375c1c4e1a32b42634fc0ed3c379af5c30e792f590a271bc1831719257f639864f5531d9e2f451deec8371afc5fe29cda763b3c6eee9f3ae3a1341415b1d8a671fdc64fd51a13e9b4d41b0d8e27efe129e5fdde428deb787f30e1bd6018743f9a8390a46526793bd43ff197f53c0f8746e77838d0dfb0c342b3fce7bab119e4f94272d33d74cf5f399dec24905655052a8e954bfceac6592f8cebbb25a76da46146fde13d7911b5f9a40c1)
(br 157
(pk 5 18 0xa2f48bbf0bdcc3b256f31874ba2313a446907629de5c5ff96ee370122a7ef541)
(pk 9 29 0x2118b1a980964232c229af91179dcdff0f5f0fe83a2aaca67b15ff557d869ebbb8a08ec87525268ddef13ac548f6746f07e69732fca9bfe9dc22bd10dd92818d21d50915eb589dfd8899d08413d333df60b8cac7aae6c24d276589c8845139dadecaa7b3dea443f2bac88a1f836abef9e7c34b7c6ec502a428bc4e1afb4151015d1e803765c4c6a78cf9fa9b9a9119474c10b9d2c0b8c8fe594fd3a025d2d0c577c6c222748d40ddc239153f7aa3e0ea795df241f31dd64592f1bcec0b44fb9f7fc8396c71dc694e8ee346f914bc34598acf99c969d3720d357f1eb419a799cd062fddd3ec513d7f1be1165847963a4dd950924773f9c7f24eb18eff653d8f7d32a94fc9c4ed3c1bc5f4a27e17a83bfe00c684f4506835df8c199d07e653c1dea41e147cfe4fac8e3c5e7f44cfb8ee2682df5a74a720f9907da41cc657297fe39c1974af2c01aca7ddc119452aebfbb2c77bdce0d5288694a4d12c753d2c6955e25126b7cecf453e88dc977f2cc19052fbf20c6fc4824d1a34e5869df3836a89a6284bbe0ee2378ee08bcf7ac8ef4e9a451ffb89b9d7673b2341b5459e90bdffe73f5fb3))))
(br 145
(pk 7 27 0x1657cbf0f4ea1703cae6e07cb08e2cc1885f9847a57a9ce5a73079381ee742802fa6b60f4d15c740f4d81e345b740eeca505e7b14bf25ce8f29f96ae69337bd621a349aeeb81f84c344b1522ce51840ba9e591a4e5b226c8b8b4ac435fd7332fcec5e194f2f817678d2237333ac0a3561293b6fd5)
(br 105
(pk 8 30 0x8a2709f99621c34692a7a715c92530479f9352529f4711ba56fb145e1967669677f2580ce7e6c2f86877603e18d2bfb3c97ebd715c848471a56f0ec5117a88d3f3bd31cc3b86b34344e76ebbcdbd446daa7e3201b3cd7029a650b4c8a2b70c18f30564d5286a4ac51ae2c2360c4588cd2323b275fc59f565678163e2681b531d9f27e7677f583549d20ecab1738172d05e113f5f13)
(br 160
(pk 9 30 0x1dbd4344eec97e01763adade73cf650d13bdef553c8a941c87495def5b4e95a0d945ee300c1e4fc1f6f8cf35fc965b771ce583af8446953cbf762f938b001f31cb3c5a42b7c6401938b0d719dc9fa8e02f3a69eebfeb3359ab64fe954f3705b46c5884e1b4ed37bc6f65e65f5886889d9a78e0bb782ffb81c9d668067f79fbaeae4b07fd8a516f502b7dd77dd129e73a500d622ff1dff06cfc53e3fbaebbd44fc8db9c6a83178de07322debef02fde1a2753dd394f7b98e9233fa23a56fecf586b9816b51bc030d0e4a7ebbedea27348690777661130d1b02e349cd82169c9747262378689d454a3a08d871103fafbd3a27e960f5fdbe657705fd8fa991bfde5b3af9e7bc654affa885c7d6dc5c23d91dc1c0a4cd1f75c6f6791fd37aa867bcf7913b85e1d7c0e6a066c46a570e9116fec6f2fb28322c161fde3d6cbccef9e67b9fd7a4573b34a0e053adf6a3baeb1512d3de355167ade3797da6b6bfef552ee9efc70ffb6ce397c447eedd7aa7402a67b2ec7ac5b7def67b1b192fc8a3e57e45ea1d05e5c8f8af2efb42e052fbe595cdbe1d9f)
(pk 9 28 0x184a98385865ef7dd11a85f76345279734538476464eacd6c0ec39e0d52f39449c115b617353af794a944f2e0aca26f3f3b48f58f8b071ba9ea508b95c9a47ccbe46a05b9cef3d8aa576566492ce7562731d0583eb34be8775c0b83bf2b6236a4ece101c322cef63a4d6605d6df29d2682b2d49984734fde7fcbcb0a55f738f2c74b8348b964bc2e91b86936cc462702ea7bed3e1a73d7dca651327e0ee2b4e95a4fcad14c0661d24b15623534a94856103f2c5869ca4d03cb92f741331cc7deb03e3752bd658048b0e4d53dd711b0fbc7744a2115bfb1d8d6f84f0c34bde05c1c0f8c8b07a2a0b0ee78b69a08e461a6cc57a78af8a6d42d8effa0df74a527d9ebcf7ccb8977fc460f76cfca2da5f086a6f2cbf0d2f89d45dca7bfe1d071aeeba5deac52d))))))))))
(br 146
(br 115
(br 174
(br 145
(pk 9 27 0x1e78c3ef31d4d46f1c88c1cae3fad8bd05ef61578a54b633d0fab35fcb57bd05845e0e4f3de7f8fe6423271a43452f38d40fb311bf3ab7c4f3983cb12c3b1b09e9cf1e3786e18582b3181b4a57f50a2b2d6d6384a3919498ff07823f92d2602a1d1f638d542e698c9d8252347ac2923d30e0e78349c25e1875fc3e8fe93191c86942691391897865263613d59ee81c363f2b890595be6f82b8835e8e584826905f18349c8271a6ecc820510c9e18fbe1d67ce61b09eeed50bfbf8d51f42e752909e75e32fe18aa8aee3491078c9dba2f19309184f599a413c8c5e937f5ba3494aa98ca5493af33b26308b9d55492ff3de3fc2f8c1c698a8ea27b9cae633d0538dbecf6e8d2364ff028d4644e2342fc51f72297741cc363138e526e28f194b2d)
(br 155
(pk 8 28 0x23653046053fdd729c1a6e6b2fdb621a943f138342394e7252f18298bc690628a81592fb0d3ff6ee49d16a35a0c0aa594f956d286681915b7e291a1d79486b33b92f14b64f129f7cf4e6c988311694b199be5150fdb6c59f3de7a936623ae598b3e1f83549fea515ce5722d2db8ea61a44e92b964f2fc1a93d9ca4ae9f52e50fc9b25ed9ddde15f3c432622d27715661c9a4f7f5c0e1f8d3589dcd29aa09c731f557183116c38d252ec27dceb8622eb1bf178fe7f8b5121c920b70e3e7792f9a13cd2931c9d8d58eb3192d85a4e3aa938e0f9814f777cef3b47caa639dc35aa93c519a0e95b8c6c93135be572e619df4b0156293f3c27c1e1)
(br 152
(pk 5 14 0x1cdc68f2b9de07aa0daa71a46434777a15f997a1239)
(br 170
(pk 4 12 0x13a0bcc38e4a51e67499dcec4eb7e23)
(br 157
(pk 8 28 0x32857aaea2787fbe75529acbf02abc8a7faaf34f0f8aa087c75ca454adc7e414cf7e575f5caacb787c03f55793e5cc8ae315329bf2c3671778b6ec71dfb90e14dc55e0acaf96a3a064b279a7f59ac07453d29ef5cbbc8de63e13deef19ec70e4613dd99e6793f98e39e4288df6053fcc68197e76dd52adbb9b651ddccd13e76e6e21ce37237a0c8a335425ba998a571bb6d3e8fb4e453de1596c3e9d81b46684a77b392e3c029debc77d39cfb60fe3c5b76179d8dc9f35c523dde833f84568ff396a3347f6f9de2f070b5c8d)
(pk 9 34 0x1fd6f31ad8e33fd4cc6f1dcccfdf7bc8f8eb5b0e6789ee3062d818f32f274726f03bbc640e76461e87a0556c1b4b5fdbea11fcb5397bd15318bf9c1c6b286783681925944f21bd770e4f47f7bcef190d65a9c0e073d1dd8c77278cad81fdeca2316ea794e649db3812333734254b318ee757f1bf3c5e37730f5db88687287c6f7713ab77d45427c1876b7538f5a1bde77b2c2476bf703eb78dd064c57d2d43ebde0e8a86bcc6f19258d3bd8acb1e19b31cc77967f8c8dd6c5b45118eecdef6fabcef0d65299be8faa7bd492675888125a8151fc6f478ec731f7345e3bb78ffe6b31cdbeb6b78153277aa8b684bb84f263061ab1d42b6a2a3f8de07c648c64a75668a8fe2fe7551a3192c9e215ea3c387dd8ea9209eb635d90530fa321a3fa3d6f6c299d99a3a8ff3d94a4057dfba295df09c4345e6b3d7be83338eac9e338cf9c71e7be063aed8dfdb298ee642fca3ac9e5b7306d5e1facd2c58b6509e8e5dc2cb55fcfebbd26323d3f86b2acc0fdcd53e79dafa935fe3c5b0fca652c22327))))))
(br 94
(br 180
(br 30
(pk 7 19 0x33b4f8a628fc7b16454b8387b675cfc9cd1b5b4c78cf3ae211baf33bfa85c8a39737723cce9d57bfb2c025cef44eb9733d98e896ea5c7dfc00b6acf534b733bb0a758e9fb8fbc3ba90580b29efbcb639733dab822f44e1fa741c8db0b6af58cf2d8e9ff19b5db)
(br 206
(pk 8 23 0x22b21b7df25e4599e48fd16ca5a3dcce6cf59c5bb333bd2e82774a7730b7104273c9a381b90f27e1f073218dd9d2f25bbfd19205cceb2ccc5a53dbf2ccdec4a77116f2a6e8132e19755e5b3b3da5c33bb4b81f077cc78065aff8a02b3b3db3b8df27722b5fdccc71ef6a33bbdcc8a700d7fc91dcb4af08a39d84739b654b83a177c96e3c97cc6e5bf1bd78cf7f2dfee9a7c52ccf8d4c02e754d5e3df6930ae522e539f72145ea1374e4dd1a73ad9907ec971922f53215334675fcd38cfb6e354df2159d9de3d8ccb805bfcb38f981b2cce85c6696cf6db3bdf26e2bcde948db479d)
(pk 9 29 0x339546e3f47839752e1b86ea53d1690d059d95217ed2019ce67c9021f3e491c715e3f168da37f256669177341572080b9b8d1cc74150cc90fdfd087ef17a085f2a334670215771b9b8ce9472759f0822b6719c347e760ee54395751f9c04eeb664929c6e772f2ce5b3b4ba3cdba57339d1c9d1bb953b73179752f857f19bba36de89d22e16c250dcd2eaf4ea3dc68dae54457ba8d81fbd1dd6cc8a5670b14acadfcb7f84c33ada9b6668ca5c6ee6f99f8577a3d71a3d47cfb83a2a50ccb3a41c2e65786859d9df0cdd97168837a1621b0b8c0574b90161f138c231eb610e7e3227a98ee339ef766177010baf2db99078ce63f39c783fdb51e595457bbf2be7dc12e250d2c5a028f2e84f7241b334b93f76119d1db756c2f14e30cc7bd95e62dcb991ef6766fcb87b2e77ba3d023d969547ac2feee957b49dc131467cfbb8a3cff0874a1fada4ba46d63d1d2cbc91b19bca8c2a1c34eb6117a5c05042dbae54669cae29fb8aedd11f7a9)))
(pk 9 28 0xcaeb32cfc39019beba00e3d2e761f8bdcc30e591806fee391972a128bc9f9df047b2e41f31ebb3ac1cef508c8bd046f63f5d1ee33b9da0d749fb997548ef7b25bfb8bc26ea74c30eb34791bddf9745e3d3bb4e32c7178222e097422c7f3c20fac202a47a3f38bbf789f92c451e522fcaf46f095268a9d839ef5d61b9cf7dc85b953d8d3ae1a4e9dd74044ffaf867b2708cc38677555c80b9cc3ca63f2a970fc822d45c015d273df341a165a433374f4ef5177f70d5c9da5cc2f662e18e7d018b6470063cfbe74866a56d63b9d42cb124b39d3a63fbd22e94e2f7ae68ddcd4a8f010ee465dca9ece6948b4affa05eba45291c876da85bae2e749ae5c6aa27338a4db7ac53089ebc0356087a1d3f39cbc30de2f7b0fc7b6161bb1054a84453f14ff4689d5f54a8333953c22f50fbcf66d9976521f2361fb1522e9588868bb33ae3d6dbd6374b8bf8f629bc953e271a5afac72fd8a04bb221975dc3f22e545a16895b))
(br 190
(br 52
(pk 9 29 0xa9dcd49801a5af30f88af5457b90e54eba2ba5b9d72833fc0606013f97234961a71b92ebb0ff1e4fa96082f8c95aaafb849fcabf9167435557267730297906ab9666ec970d9f6ca8af7d3992ec3be1a5d1673866826d4097da505f196690c9e058ba450ee6ab80a0b9ced92dd61a1153aba937cdf71995548b3afb0293d2522bcda720cd85724bc9d94994c367411dd28595eee7f91410f1dfd03e77afe160ac7252021bc5cc219934a8491492bf9daa7aaae6f94a94430d8cec37d857af82933d7a74b90a8dc22ab8dc2382b7719e7cbc815cea368b4a1254eff19c8654fcc573bb9cb47b8ca60bb7f33914f41598c7f578660127d8de75d9276a9793990c9e4af1c9f29b4e4ee494b53b0a93e7946d433c2528ddcd95cf36a64ae5ce6e5e50cc9d218157d39b69ca52573024d254ccd)
(br 220
(pk 9 30 0x4e90466d4cab94ee97017a49b384fb915e0ba433cfc68430d14d7413d430d556d572dd4963681f1c3fae5d9cc2ec952f3f24aae7f8fedfbee8f30a8af5314d7908da9f84ae69f42e463666f43a9cee1086e6c7799b9e13d950bbbb030f204b749f4e868f5dc16ce05cedc8ceaa053f19c866d574573f9078c3fbb27587cc9d4b97406ff9e7364b13dbe6774a36c0c0b65017a3f976fb4a15694ef0c5ccfc253797add5b464a581b9e84499854d5e86b0b9ccaa24035b46548642befa9417c4aa043b1c9d236ed4650466e14182d941d86777193cc2a4e2eecc6f95c033b1e58f666121a2119c7ab971a2a1665479c972ba96ed252f394ed4fb5295d1e4fa8494d505f2a05ae76a84afbc3319ae6976e8fc54ebd2e01b08c8afc4351b47227f53b963a7cdaa7c435fc4ed7ab99d2cec3694a573637e96062b99a52a06ca994eeba4b8f11f2ebb48866303e37a58bc6e1667739ff193e8845f6955330d9c5e963257734b9d75f7334a58190abb4b951fd4e13d2530d2cbf95e0574cf53099dcbd553b9b50fe083d4be3536509ebadf37d109868a6fc130c1ce9b506a58c80873381de9dcecdac12a795b98cded24957dc9980652c28f3ef2e54669cdaf269)
(br 206
(pk 8 36 0xdf980bcd82d39f9218b8a53bd6aa454f806321a67e15fde6f7c854ecdffb37d7934e43236cb2a781837b48e753b9d10ce903928033b66c70e2c3a9cc3b32e9739e1a2fe6e04ee744330a760605da81a770b09f27e1872765c92e336b2f3c07c33b9dd983613ecccba648100ae63688b7f37f99530dca6c900f08df299d9c68a029d74c0e9429a91b5c21bcd006064534e0ae2e70cc26d6654c347940c5361aa8cacd7bb52e81a96c71fdea1996a631bc5e1632ed4210c0e3b6755296e48576aed23353b9b9a52971f867b09df4b3e02e331f99d83169cda87eb369ea601866838224a77712a7abb5174352456e6a36a1994b035f803d9cebecb95d3baa73b3ec6f865fd2d79da9037366fcf815cca406d4c64ef6ac6cbcafb8079ae54a47e6916d364cd)
(br 170
(pk 5 19 0x1b0a573ab79493c9fb9b024658db9a0d815ccff0fd1e223bccd)
(br 176
(pk 6 15 0x5b88bfaf4fa5a3d55ce7a1a7ee29767dceef481af2c2c913c27e2f0c3cbd0f2ec648a66d37263766c281ce97553)
(br 62
(pk 5 14 0xe359a0b29ddcd6f9752ec35b53ea9c643cf1)
(br 180
(pk 8 26 0x71843410f597faf4564f71cebb64a51b5da52cda4bc91b44f6f9b9de4cee6218fee35fcda56669284959c4fdab1bfe89d10d9c1f1e859dcedc658fbcd4f4a494bef4b8e8664e82dcd0fae7653bcaf7b255701e953a10833b2a8667fb8d2eaf3ca594aa71b53cb7d2ebfb9d28fc3d03ece0e1dea9daba3dcc52abbfa1f5cd268fc315e5c21e13fc579641e32f25c87581f674b1eabb8d070477cb95e574bc315c25736149915cfce97277d4ea1217c72983f528fe4ec95740e6127afe4fc86c730d7fefc671f8ff924fc973b53)
(pk 8 33 0x1c4fc3850c39d8bc5a4d86cdcd11b2a0cca3408efeada765aa59e5d6c6d42a9c599664f462a9cef2d4827f739dc3692337d2c3e99d6dc3498d437d0cbf40c5fc5ab9db9b3a4fd4827d4f2ec7005941df2bfaab3c28dae2964420dae45582b3192ce74231a8da9653296a6c92e6065cc940ebf93c82ee3d763d9705f354252073b24efe3fd4e33863dc8687d36933a4cef1aaa6967677f4330c0c767f50e192b3b0d5576950a5ca47e37e955c67e7da83255674fa5e122149492c62feada075a8361f9d93f59915bb48d39ce45df27a7c792d4109de674339b86c884375294c0f252f24ba994a4fc4fda8313fc8654fccb33f9531fc7e867e86075206bd35067c3078c30d85c62797e1a6d277b52bf35439f704fb90bea5b28dbb542518b9a49517029fee73b9d73529dc7f5d))))))))
(br 198
(br 109
(pk 6 23 0x33ced245031b2bea62ebb2ae4cd1f99d5383bccde55d2db013b2fcd2291a59e365edbae73b5cada3f6399c8848da4bfdc035557806592ba567dc1b)
(br 70
(pk 8 28 0x9fb98d4396dadb8a122f32939de02736aae4df7341b7f72db7425c30eb221291b44bfb836022f6507e70d3c138c093d8a3642d670df7dbae720bb877c15720b6dbae70ac6313b75ce445c95dd6dd26c070c6372ae76ead95339d7b746c9ad8a394fb6e5c2dbbcbcf20808362d3c8239e27c728fba52c03865e73d945e2327bbd04ee68649094030843f9e6e2c645e2711b29ce7eebe484f8186702015d55f597e4fdd725e7b9c4560319da872631117a3e4d806cf7af14963773858e71b0389f091c617ccf5d52d3489f9613b192c58db5b977133fd634bb1739e93172e79ee330d9c5aa98605d70aeb6a58c83bbad9d98d859c8325bce2d9e436923652fe94399bbfbe7aa6e973acd5575c691ca5dec893ac8d913b52ba95fdc5ac6ea7)
(br 152
(pk 5 17 0x74a9aa63074acff33f9cbaeb92f53a5b74b67b71b89dc69)
(br 62
(pk 7 21 0x116b2d8b6233f16d5d0ac6707e3222f3fcee32b69df04f61976cdc04377b2e80ce62386e681ff39716cf6ae3bf118c6e0e6df3764eba9c3bdb5e4a9b8b15be1f9098a8dd29c04efeb25dce7c4978df6056fa25ccbc91b4f97e1fa9)
(pk 9 34 0x99b28e419e61cc6c708c9cee769f006f636f1c1d6c972eaf7392e46c0378b90cb7cab1d3f119d83d90f3ffb97e43681c8d93677caa3e6774accc1de6ccc23b6b4a4adaffbe7a7e1cfac6e3b966339501ae5944613f399f8fb61a8fedf3d8721c3f8177eb69b60336f1c30f953de7b252d5e61f73837436fd7d5725c6557393180602dd5f4bf20cd267ed498aa6bc83b3da0ae5952f6d54c63df3b8b7c390ebeab9312fc74e7d4c3f810b1a4da44ad261f73d2cc63b49a56e7db192f246c036397e81931758bef8a1f91b52b9c033c81beb8c50173bae4e7b715267a4a019108a54a3c943c55f404cfa9803b6939b6387e5fb6a4c5baeb98bcff9a599904979f8ab9f255bf61966c0f6d532916faebe8064c5ba349125d865b738ee7f00cc5ddeb96530cb6d3915c42c1705da062ddf416277f47921539b2fd532f2be806ebada58689e69254c4beee84e1b00742736a733d5373b8d66a0dd750bd808a98f7093bd8e9623571923e72e7015b4b2a85cd75f6bd9)))))
(br 206
(br 186
(pk 0 0 0x0)
(br 92
(pk 2 1 0x72b2be9)
(br 188
(pk 4 10 0x7b6e910f09879549566e754c1b)
(br 76
(pk 6 27 0x37cd21a4ee14557233829dbecdfaabfa976c433bbe40c78aa684b989d335e8f00f1b9c67b3174724cd942c1dd2eba19886da836feb9c668d2b3779cdb6843c7)
(br 64
(pk 8 32 0x8a8385a95e6c349e13d5f8a7345114e44cc0924f9053ff3d039d0bef9e3b673c59e9d6d39339dc2a09e772dc4ffa398c277149eb93db4ee33fdccc3693ae6d3be507e6c09058100b8d1c9384cf29acc021a62cb22b89ec0af5afbb1f734823024552973c52e7675869a9da74196faeec80149499845df2e6772dcb5f75293c1b031e27fbb24314a7c815e8d21b9eecbae04acf9ca52fba0cdd8aa9ce7a75ca0a067186d4714dd93fc5ad6114cee3cf236f106cbe73deb056f3605456049cd885f3dc5da6df8a1f7bce4c453274d213d069f739cd8362993176996712d5fcd7920691e6cd2b339e06c215cb22907f20e5df88ebb093d725b3b7122acf1492678d2a5fb388282dec7f16ce95f7f027b3ceaffc6eced429c78cd)
(pk 9 27 0x19e611c9b8081c64ed7f59a5f37181d53ad86efb629a92ec97b399ccdd1401373789797062126fc4af1a0398fbf3cd8dd3ebfacc697a231ee5c3284831c201d6d2e6fcc657a61e7aa72db097fdd965cb096fd67aeaef9cd1db0c1cf54779b62b29e6d099f38c45c340441e75e7f97203c402e67bab9e79b57aab99140a13c09fe01e371064739ef427809fe365c4bc01e72c7b4faa8b48d1316b0599eff842f30870b55749846b1096a025b65b33296ced66aa7b31b9f3d28f361bb5e508e453fc27e11ec794b6f80836beec3cc7be698a27a2139915de30c9f723fd7dc64e68a65fb7633f9915f39e6ea8d39bbec158691466aae484fe24b0500ae2dfcf628f27f92e4c52f9b9b25db01cd249479d86fc632618dd1574b9a4cc61e516df41a965bec2ee101050c99d069f719db29d7cc76ff77e6914cef4b3d86729d601e6369765d29f52b9ac32337e5cdb3c8963572df3bcf6c8eca71b2856197a619f00788609dce9529ddcebc5d13c9d09e6911a3cff14deceb61a5d0753854eef6f1cdb3b9df39b6b60bc694b7383eeca5ace86f93e76a73ac348173495d93fc1b005849e4314cc31ec72d8f27376703))))))
(pk 9 28 0x31ce69b7325decdb3fb289f7a40e2393a5a4c2f3d04cf63ba5ce4654e2f7a0b1a6792e8297b65b3d85953cac5ae9393a553a8e7a678b50ce96385d982de3e79e4ed2aab9179b7cc2c8835cd55d95f822a9d43d2e282167a10e4a2994362a7eed35319f94ee74d53a6e4ed30936d4354cbf1e5ceeb0442c4e39e9526f8dfa9f1dd2e737e849f9e446e21cece7e4406dfd767b2dfd4e774fad84f91c0e767153fdc7a5d27eb60dacd04669ed423ca43e0312c7f5b1df912d84bc4228a11e97316ecc7bbebf8cd2662d9e4f73a26c037658b801adbfa441b2a73379a29552deb817b884a932939cb858ca1cef573dd72fc12b32cd745d84ae4db058b5497e13faef674baecab93db16a61e9ec5a96eb8242d6c5b3dae45a353a2597bb2cffae6f2a01f1a932865d0b7ac6eeb83548bd2c77b2c105dc96d3ae68157))))))
(br 109
(br 143
(pk 9 30 0xc57394f1a60cb1f78bfd4e9258c94a3ad8f4ca2a6573e7a94a57bd3105bb0f5df1124eaa3a9441fbcea9bb51ded8e75be616dbc7cbd05b9e1b4ae90345fbdb652afd8ee6834881f4e36c7ea397e19ffa1fadac71935ada52ce3f2f36afa502d3c176fca9ede33815d434bde2501fd4e5fd3cebcea8751ada8a653e063728f065bb31d5ef9719a3b1ded94f67f336eabaef92af13ae13ad9fe3a334f7d886fb79ce5c731d3fd2569d7f1baa886f94b6d5d2655032d0d819c9d6c5a964c7e42362d319ddec554e628733cd90b728ea0c403e63d589a4cbb51356f9729e2daa3abb29f66094ea26d3c680e37de7f29e77a84d233d3d856384f5e24bb0926ea3e7853364a7adb7f7ae27f853e616a9eea0d22ea89a1c0a3d52ac4360b3239c9b4f6299e64ea678b0758ad80a7f0a3b1838141ef49ab1193b71b9ba45b2c6d45338d34cfaa5c8b05e57a4b76e91a3d651ef390aaa63749d9fe25037eb950fbca18b1d876e8d47552c70f276347a9f705b0f9cc53db3de853dea7f3ba4a79d9c81c4916c539f6c97c673d89d9a4e63d77d7135cd6ecc41eeb3d72aa0e34bbf5894bde761aca17cd0d2cfb78103a761a349ea0f3dc65b7b)
(br 151
(pk 7 17 0x2df627526ae43dcd26da8ec221c6187c254e2c0f40cb6f59506589682b3de1b962de1b7b044baca4d16a25d47576f927731e40aa557a5b2949ddbcb7d4e06fae22fbc3bc658b9f84fe33c36169f1ea96111711d)
(br 159
(pk 9 29 0xef8c250a7260542d7d029db383b894b85629cdc6298154f77aa7111d7ae45413baf1321aad7ca7c3b7539c2fa6d3cedd755b49ce9f72625e73d2500c73c8a81b169fb652dbf2a701806c4a7a69b63692242c44a7d4f035bf5880653003e653e4ab13380b752467b3b9ad3077a85888a676fea7c9292aa7daba47554fd7963b3bc65620194a81816d6de14732b9e44f6946d16806fe91091b62ba912a1913ba3ca4a4c45374ac5d754eb7ff71c63ba78133435cb75d472fc0e128d3d3c18f1bb1b94f25d287e494d1d76a569d4cd12dd8dcbf7f792822eb6219c9a81d3c6f3e0bed3e2a6700cbf76f958a076f07e4d2949b2d313f8b7e7ba5d743338d150354e29acc2c65cdec52838138e4d62057c869ed5a2d50b1464453e3a0a9f33d979cf6d81e8d84eba44bb1e45340dd71d01f99ce59cea74944540da72d47f190d14c40e586c558fb62d44516bbc1c59cc3ce6c77fbedf267828e74b6fcbef136f1481afe9e0eed4c5335621b)
(pk 9 34 0x965283b9ff2daabc037bd0b8dc692694f459f29e347b7255bf89a0438c83d5a6d59ca799c9f34ac5db6602fe4734af613f2c92d3a0d7f5c83c048675569ef990b99a19f4ab10ff0c669fcc3069fe06730e86c010d5699c5b287f016514c1b3a9ac3a6756e1b74f6b9931ecab2c14315ef3d66a9d8eeb87fa7bde8194f7be5831067713d869de37b1695620c4ff2fcd685c66ab70d14457156ac46687469138deb33df693eb30789d5a0c47f3df3294367569d720781765d03973009f7d8c0dc43ad39a4a5456db08f6e4456f14938136041e950908ef97a1f9ad1513ade4b2dcf19d73661686c457b006c49a45115bcf6669ef2cc5b6cfde1bf4ebebfa02b6a0fcf33c75df8af7a2c083f3347f73459fbd6242b0b6c251abd5d75c9155a22e21d348c7cf2e8a66f233542e6a063488bae4e3d40c360ebd9cd1122ac52edeecb158751693076e8d5ce5c86e788b8ee6f51681138ec36b7a0c7fa79da7ba9f8c45fb))))
(br 133
(br 145
(br 101
(pk 5 16 0x692f8698c5f750289cf5f30eb1c6a323b0ee6b3df623)
(br 155
(pk 9 25 0xd22be064d55296756f2bcdc81ed8cd2b82966c62b8e8af1a8fb0a48c35e27b7d74054e874921aec9efaa6369c3f6de78394f115232e8dc230530a07d8e778bc663e53e0c932d253d3e93bb7843270d7b296ab7845c3f6dc0ca4236319d0b8e8cd2bf32faeaca32ad21172f834b0d783e57a496a33c7c33eb42fcd7f229d4af1a249bc8524ca60c37bb31b6c722c735fc9b0561afb3ab0bd6a5aa4e72af7c989e0e2c35d2dd02542522f2949c27c70c6522ffa5285d994feb82d4f49aa6aa7f87e6b731783c494fb7833e950bb9f562c900dcfde3550b1dcd6713ba840f1f0accc9f7858c6ebff4c7750d7637d1567070fcec0ab10d24afa14f6cea3a0b1ef16c963baeb7a2694cf273aac4bf1486d9e14e66353c2eda398ea7ea17498d7d00d84a4a1984a6f7abc8a0adeb2fc9269e3)
(br 183
(pk 3 4 0x378e7b0bd)
(pk 9 39 0xd2bdbe3bf1f526e2394e8db3419262d6f3de376f859ad85d289295bc9986d0b28347bcc59326d6f28689173a2fd096d299bfba20de9fd8fbd515869e71868f45939bea16129285d554ae030ef27fc6efced7c0327f85a6cab784f8313e39c61def459d924c6c22732ed9a41f4beff0d28905d3f984cd4f63a2aeff8dbeb78061d1b8f7d60dc239653fd0634abdcc145f6113a4dc59506376f9de4d41a578b321385a4c695d022fbc5d3cec658eb7b2869521a3c9fee6e97a8d5844e1c34f340beebc64d49a8e26e49124ff0a34b6e7466a9ec503e2790bb58bf090f5e144f5f370de0c02f8ddf7f4934ebf8dc7e718e9849b0eb2b1f7c1d8de3057ae6b784a339e0365ec98b3bcec7b4271938ef1ca50e3539ae9c70b8158a3257191d42bedf7f74fdef1a43ae6b095c1c4e34af3704f66ff2f02de8150ea949fbde508a5bfd3d62dfcf1cb6c066af2490a77afb6a12806e70faebb1c7786bb26c7653c5a7e7927e50ed6cc53d7fd5e8b3a56b3757e0b1eb3dd9ad6f14d4942cf27206cf5d734af348774f1d1dea78bfbd1f434763a1297e3ddf1bf2949c69c3c637166348be61ebe35f0fa1f89f0617c4f666a71bfcaf32cefb))))
(br 155
(br 75
(pk 8 27 0x535894dfced25e31efcf1efd3e38eb853fce32f08755beafa5275ac21facaea39be6eed23d4a72978c5afe373ba7edf7697ac37af20729fde2f1d46e4e7f9c6f6be10d29c1bd79d5e95cecf67fcb80abd60a735a4aa3afe973dabc1408f19cafc3ba5395cce493b6787ef7a9555355e05fb167c75a0b1bb3cea977dabd540a7fed99e4ed795bb66933c356187178c8ea4ef595f43e679a5669f9b66e5fe5cf64bc18c75bcc1df9815074f6499f91dfdc694b8062aa6b1caf976d9f3033bb8c88624c952b0a77b1d5a26d525cec8dd790703f795ae3493aef791b44b1d5a096289a0b81cff085f9259776503af1c9ad3f731a54f166be1b4a71e13e4eaff07ee60a57a48bf77126b5f753)
(br 105
(pk 6 17 0x13a750ea7eea21b6c8a97fdf9d295cd24d38e873f6afcf37cde4555cc2af2ff6a731ad4a49cf6d8d55e1d5f2b5f6ece6df050a521f18d3997fe457c5)
(pk 9 33 0x14f1033172193d6306a38a653d7eb7e3343f24b7cbef90538330d3c1d1285deb54d62a50fd8eb7abf980aa51a39fbd07c60d19b5a3bab9cca55890cbc8313bc64ae971b88a9ea98434d7527ec2a79c79fb67d95ceadbc50e95a0dd36955a0549aca7be9e1a4f3aafddd73b5fcadf91ef568c8df3cf7bacfd034b8776b5296af5be585031d0a53be79dacc030735a10f84717f18314b9d66f38df2320ab1d395cbf249846f5e0174fb610dcfec57bbafe759f24f2b8d25f2480a34bf4fc4dba83a722184fad6de280ee9d6f3ba5d157ac238dd472fedd0d5af788f99c60a6555f9e02b16c56b339ed97e4994e6298798d25fb6df6f92e80cdef24acc97af7f8ae8aa8e3740c5ec57dac5f29f814e7b639d793cb16d8e897c26f3a84f3905853db17929de84fc21ad3cbf27f5a17bd9cec4c24937f18ae2f3de9a348744dcf1bd5aee1a5fe71ab46ef80a2265d4f7bc15b7cfb40ca63724d9cbe30f3056929defbf90682a6b1553167852601ba46912f5e1a36494f7f10fde2335bd63951cce9fb7c9e13ede57b9a5dd55a7314f8cc53db1839d)))
(br 105
(pk 9 45 0x14a1d807ef26c729ff181b41584729e9285cd6d36109410a431aca5a838ba551cbf062f562bf87e34b6cff62bec7bc454e2c71bf8d572b49ce36f15f0c2bcf8e4572702abfb1d15425c6fb248deed15eb7e43df7f7ac3230459ef44e5762b4c6a19f7f7a4d2bb146aedd426de990785a83f16795d863791492299ac0fb8c9a86ef8e22d3ec3454036575ca5854f1bd8f6627da708b9d64b65eb26a5395d8ad3715fde8287117860f358cf3068d629cf0ef1c71e3ed56fd3a896f98ef9cf37dc7ae05fbd0ac536c57f7d3c57ec98edf019f29ba55bce29d4fc0a85b3cf7a6abce2aff926c3f0d6f814cd4e4fdd47503129fea1169e0fdd78d94e40a758eebdd70ae8a17b6062c2a539dbb2160fb8155fc40d26a287e9f81f703faf12da7e4920d051d48f9d54fc71e403599d623c622a53d78aec7579a784b2a7e0d497c94fde1b27afc8142d3615fde05df7a26def34814fde9fa74031a42ea767b7f9af839e27c87f3ead2b9fe6b3a9d6fb17d247aec46d38be570ddf1e8283c647cfe315f4dcc6f1d)
(br 91
(pk 5 16 0xbea5d706263598be6ec36144a9e833b4f637772eb7c3a9f)
(br 153
(pk 3 2 0x57b8c9fbb)
(br 157
(pk 6 26 0xf79a67e63529d4719334bbfbc0aad1ba7e12fd8889b031df4f37c39d4ad0fb93fc21fb6d097a1d05f5b3e7f93f1a6bc7a977c87e7f9d55e3702a129c45c193ece7b0d)
(br 111
(pk 4 9 0x1ededc4256511bd69c6a933e46977)
(br 165
(pk 9 37 0x2b94f7ab4d8512818d2b692f32a497657f27e466730bdb3c341c571cb4d7c2dc6295ebc55e10ce3da22e159eb37f40fadaf5a957d58f1249c71c9a671a74e1f97faf4241fb0a6e1ebfee21f13393df6df9f98e1ac2348bd2e4d236227781a9e2a71170a225e48df16fa94eeafef03cf199e77afa5cc6f0a3700ce25e71572b499f79c775035983584d2848ce925f82ba8eee27aa6ca374fcef2f588b5e5ebf9247b2309509fb9d388586871faafebe1fb7c9b44a8e3ce795f0917a5c9a2257bba9eea040d7eee374d3bcfd88d7f7adbed354cf9af02a67424921a1f858378c7bda6ca2331cea8432ebd4d8e218123cb3cbf5f3ec5ff19de445d4e3471169f0641aa6af19ac70fcce1adf3a8152b8aebef93afc634ebfc427d3c1b0907dc140a585f8d036149845d66fb9f84a75af0f98d6257178beaf05f78795093ebae0e2f3ad6d47d8e5711753aef67197359f63f6544a9e771c753acd42c29740cb5179ecea7744a9e229a2fe289de28195df677279ef16ec17fe363bed423495dbe8317fbc22e65529e7e5fbae8953c0a1df1774243fad13fa9c536eb9d3ae327f9ead6144888d281a9fb61d)
(pk 7 37 0xa51ef068bddbb23919a2183db6f95f56a5da764a75625fb1cc9d30b76f917fda94e37056c51ca95bead17c6f12123493852bfc7539ef0480e7bcd239698868313b8d7c797cc0c3bf7e125dedf73f3deee7cc49ef75110ea9e18d2ebe27358ddf675610b7c812890ea9e77cf)))))))))
(br 97
(br 155
(br 145
(pk 9 34 0x1fc7f8734e34ef1bacd260622c031399c9253def339335bdcd16b3c46dd3bc2d487f903c7275de4cd3fe6c2afa35bd64f5504f3676a35e2e13a8ba163a29e0a754542d14618a8586ef9842b052f3c29df84daa91ff4f34e3a399aae82b2146e611a569177f0589e9f9de529c6e050d3fc15bd68a8a9b3ff5b55f477a280a0f924a58a6919f7f73542030fa1d3aa9e92bd6cf1607c641dea77908e1ef830ea2a2f98ef37e5ffecf55083b3d4f1b88f0cf7b28d1df625299ea834e1b2bd465be0e1d33cdcbcc31de355caae7b60b7bd49d7114f865211d5a41f5de1a32ec678b20699bb240f258ea105bec23a0c1c356dda83a5aa56d95cea2f295d1de0eaa6f8d32bbb317f40d4f19cef9d4d73354dba5249bb39ed87483753983b6ced740a1a325310eaa6c54cd7d06bbc805bfd5137ef0cb136278f5c2a7985fe1389f660fcd2ec0f94fb68dc7ff31d6c48a73089f0a308d7aacd4f36cab48de07c07dff542ebb490d2b519d54febb960d17c61b84287d6780c58fec735bae352ba94a527398e948697647e9e0ebfc1c732703e0e86453bde235985b4f547be56b31a0d290ebde75dd5f)
(br 172
(pk 9 29 0x619fee3678fe27be481bde9a26c33133eb9fd2da711936324e868187bfd46bcc057b0639cbdf2199bc833fd8503e81a7d06f4d11c96e3249fe7adb1bae8ef13f6160f9e184de7b6dd61e97acc9b25c18470ba7ce92ef7afec325d1492e31df3fb50bc6ed397eda8d05be5a76fb8c9b2fd7f428eb0cb9fbc5e7bc6839bcb1d8c71c6d5289b96ea7333c358ec6eb9d59c9d3a44df2aeb8127792534eafb1d38c4d4575c9c674b7197e35edafe052ffcc14e4f9389f537541d06cbc5112c5c1b03a57acd6491fe9d27b6c16cf7534e3a35e280b54050e9ac9a0c485178d9fb206059fa5c59b6c6cb19c9fcbc3154d481e1f30bcebd733c34feec03f9e8314c658e9611df34f629c0ad2e948325e1885370b462978a86f6796913b9eff0dcea018d2c752bbcc7631d59e965f824cf278965e07c319f7c01b19d8c2ceafccfa5f79be139fe6325e294e78e94f1de11c18ddd4233a7f2949a05249b5c935afe9daa6f97e835d77)
(br 91
(pk 8 29 0x10626bbc8a243b2e0d8d43be19df9ea1195d62f734cec7499963eaa054ef0fa7f81cfe3bc1d07c441c23b6def0fac749a3f2c23f50be0c6fc9ba792d063f9fe0183a28c8ce7fa4d3eaa2f03a5b86658f8381b53ddcd3a5c924c4fe224ea28759688c0c01c19384e0bcf5d30cf79149bcf2d4ff178fec71d25aef16fcac73bdd73fc8b758c271697e65427a7a9230b4fd1f5bc17eaa10726c16b788d43885ca81258a0fa4a461ce9785f4f18f4e5a8c6e0c889c3f13c168a09c740900d129fb0ca43f31e79035f8b522a9ec940c3f4ff6c9d274bfde6907f53f4e179ff86818d25d76654190669b3)
(pk 9 30 0x32bae1f4b51bd8e7f74d16f79327b269e95eaf416e6cbe27e78f60c1e7de8318c3de5eb2f3199ca58ef73c4df532f4ca7329ed899529f9a4f85a14ca17ca7053a5677b319e3ad12f59d17e5c30460ceaeb938b4639ef6f88b1d2c7f0e6741bd465664d89c7ca6924eef4a4573af6653d3c0897c19a47705ed89cf593c75c8a9ee96db1c8db3d0cc2394abe2804f6f94ea7e7a5b1dd637acc69767bc2d14d3809253b3ccf9df7a25ea24fe69eb7e33e28b5eaccec69dd04d454bbd3aa94ae418b7794f67829d45c6fd7f1bdba42b9a22228b3b1a1d34e57266654ea7593ae547f647193bdfd06c3a26e2526317a54a1f9d23a75277a912691dc69969f96f779e3db12de81a8562679fcbee6bd52e0c3bdbdef4483a84a409735c69f1de5b28d2b11615d073a767c83aef3dc662afef7cb0ba792dba0dccf8a9b294b93e2ceba9e832154252f40bf144f9e765fa06a11a5dc77f7869b10330d5062275a85d73d4fdba3bfbc774f40cefec86aa7bb2f5b752c6e428fe833d1a51475bdea79d99dd90b1a6cc9d53d62a2e37eec90a276191452ec3a34ca319a5ea16fcf4d8d29f229243f4fc9cae3bec5861a52a7bb25b5300a85b2e7d5))))
(br 143
(br 156
(pk 7 22 0x1e81534c385b1c4502af57798a9b3ae1a5cf2f89eb7711575aa4b0d7bc7f761d7de5e17b7f98246926ce7125226baba4ce3be75ea95a9e3ddd1d4682ea82dd8508b3b26fbc699f8a7825cced54f7baf9c4d832740fef1e434cfb506962bb1c7274eb02ae917a9e836d47a525773178dea7bbeb81)
(br 165
(br 145
(pk 7 24 0x67853a7dcd9bf936843e0e861da703e07930799c4e490157bd267794f5fb6f8c0f43e292681446364ae9f44d6e92f8cdc55f79de34a065775e7e8314faa26669168b0a73ccf0e16ece20e0f6f9240a232929e5af51e542c7d319e97ce5a83b4fd61a503b1)
(pk 9 27 0x589eaecaa341ace3b4d13e8b031dbde95a5dd6638dc45974ac77538ec5be7b2427144d836f8eb2d12c46450b719953aa4dccdea0f763ab1c3aa78efb2937337cb1e793edf3d4349f87498c92e440341b7fdef5be45ab19d0ec5384b1f6a977335893338dd42c961fde892125a1dcba7adf9091d7c8645735498883bd6f916ac677b487754a99256d95d7f848b526f577be4fe01999e22371bf4ba068311bd5debf71330548ffadccc3a26fc8eb2ddd05b8dbe83771c6c6319da7470f806b681571194988deaef1d65af973307e720cd207ddea9f1365dccceeaa761baaf183a6ccf1c709aa229311875ea31fad3f2562dcccee0ebb39cedbe770e54d097a99cee236f877ae2296897c4d22a7168f8f2c7418b53e234da14634fcf916d53b2aa2863aa762c4fc42d5e21c3b16ee4fea626c5acf6fbd6db4257f1b9fc0565e5393f224d2cf3b33fde7bc889a686048c83d8b4f2c71c194d83039fc41bbddf4caaa79ce53dd79e52f584d75a2909e2348eb169eb579f93fd327))
(pk 8 30 0x1fe75d7e67a9d9f3c41589b3b31b15be0f41cb1789b2701c0f12ec4f9e373e45e778ae0e4e373f8ef3b63b146f1aa3e3b3bd8bea73273bc0ea73ae6314dda7deb79efda923b15d9335099e7f38ea8b4f7a062fededd678df9a3c954593af7859ad8a236797e699f86793b1a3ee240ddf6476cf33e9e8f82b4b6e95380c7936bef0b191bbac7799e679a4573fb4e324393648e34cfcce4fcb4cf7741d4e4b16dd73d4da60733d5c08532ff55531d0b467bb78b7c7f1aa0d63ef2a7b7e3be6e541fc9c12451a512a7b4c043aa42689dcaa56077738b1dd80fefcf4187611d125201b3d14d42f67fad4e73d30e85cb89b69a9eea01fde4b6335d4e81b9a34812ec80b4ceaa785b752b0e8d11)))
(br 151
(pk 9 34 0x3b8fe4b763165876f83c7f1a94bb23f77348afb4fdfdcf6393b6f2274deac215cdf1ff3c39c5dbfa03e4f5b457c727f857d8960f761b32fa9c4d40e768a83f78c341b4c1efeb1dea3fe7ade45616d6dfd4e6512f3c3a0c3e8b0387d63baefb7a9103f8769b29c4d5624d1114df6935fdd74ea7eae4e3b3df8e237be23738f216831181896ae351fdea93449dcb5ba33cb41aefbb2896137e7423f78ffe283168ed14f53bfb27c07e273ea7110181ad4d29d853f05640c3cc73f85fcc77df6516b3ea71132374ee58b5f6353149c74c31d95c44efcf178c949742dd426669c5f973c963ba661f4592dd803b11e4778e54c962c882d53f582deb83149d9cf7a8f2c72d0b4b159fd5397415815949adf00c1d67979ce779913393d3067de760f3a858bc5a890ff53a28090f25e75b3c3a819331df26f59ba0a9c5d83a4e1fcefc70bf283e8b258fedb07bd73fc21948b4d9e767f84bd)
(br 119
(pk 8 30 0x11953846c61d731bf651394e799e271694953e99d4381be68898b8407cb679a4326f18c4fa709c150693dcf63b0a14b7bb09ac52f077af3c577a6716905e9cbf1196d0b4cbe7be4bdd02f7cd4cf1697ad0a0b378a558efe3be4cf2737c5737fde1c9899531a747bf3e94dfb115d8aea54fb52fcfe678fe4bdd33ea65f89ce7ce44c53d7be179ffec3ddf69cc73fe133c8daa6be8d91bc4f7d99cd2215de3173dcc5769c693bcff7bdcc3bb18458c21d3b8af5be6a8569aa1c4e76497331bc5e160accf1d05e9df6c20e9a47586f899e7a0d929f9817cda72cd3fd8eb3f96e180d2ba4677916cb04584fef42ffb30cbfda87f2703c34e18b2597e174f291b9539913e0c2b9539fc691bf2cbf0c1706767cf113aa94f557517ee668a8de9ffbb3)
(br 107
(pk 8 31 0x2fe26a95d43f31aaac5252c5684e9cbf710783ec0c49a7b99bd11b9a220ef49b9aba040abb41af9611ad55888a9e2369c26b081e276b18bce2ec58e2f5548ad388cc652e69d4479dbe3bd54b40117cc3bcd20eec0bd4f7a907dc23cb6dd26d79c77a65b74e3deeffa7bc1250bde6f1df1162f7ae059efbc35d2d305f17ace8160b7a0585a6e9932fa96365fd025d774b89332f111dd3cc6c776b7ecc0e2db78043b73dde9311293d1ab08b198bda7bae348fe1a75d4f76812e96386d9938e6ef3deedc5a76fd4e9f)
(pk 8 31 0x1c4ea1d6163802b2da69fe182b5fdbae73d12ea8105d9b28d6f8143098ea71a4857a8f71c9980cdbe029841b4158d27a37e0334a758b1d944ddfc3964543c2c9b0d93bcb3aac72907781f7e788ba5cd37f08efa9c1ee73be21c1d8d0d394f4d0c92236eb4f0d3f06c04ef2f37cc8fb9f27038c80814ce6a0d387f23f88195cf5f6379694eb169c67fbc3f26a29de54efe164dab4a3e018ddd2e681f54e2f1de126d531a8b1eb08d02a320e0adbae7e21696f8289c2286bb677c8fed39304bc3508b3ad8e93734032975c0aba55389c5e4db7c64021fc5ce676eb2814b439dbaaa843ec740c5a4ee5e18bda73bc6a27e65d))))))
(br 103
(br 159
(br 145
(pk 7 23 0x217e7079fefee95ba53f26c38ec3bcf69ade1c65d32cef33c9c3bb7a580c4b751d04a71e799f26b683ca7b7c46c7357a23ea7bb61b4d0cc1b75dd2e713d08ec637cec750d3fd41be79e44c47675cf74a741f9a7186b3aec8cdf45bc779efea7f2c3a357abb2dd7331ba4c4269ef50eb0bc6271dbbc4b76038a84d9641bbdda1d6999f422c766849d9601ba58ee71e6cc75b1)
(br 120
(pk 7 23 0x4d3bc8976beb6c65254b7658a04e78366743a7a490d94d5f41e4eed8e7932503f169e4b8ff44ce99a2a7c929fa6f9455d97d914eb3e61267d4c66bbb1c53d53d2953e964a4adba10771dcf33dd8cd63a876a295dafcc926a5c9e3ec74b450d2d9a7eb1)
(pk 9 34 0x425a792a2f2c1cb4d3489f6ee750cc02b3bcc9db7803e6ba58ea17f70a2f92a3c4a123ad4d6d227b6d2562bfbade737abcd9dab96f0b24de868e5a6054b7c19bf8ae7135244d019ff3a2a6af0cc4d2de1c725f50bd7e4a2e1bbe5be4f276956d24eeda623d53ca7bbfd9e6d4f47ca9bab9981573bd6f929fccb7f18d466931ec8b3389494035bc4f10969cba7e38236f15ddc72a152bd5ca807d203a4d4f51730a44354295b955bc2277f4cb29f9f739f6cb7e988cd048b7cb2624d7ca19a758a3b9e21284e48dc8af553733b134693b2563b149d2793a031e5424ef350cc019d58aa9b9b9aa1f95bdd23bdb1d476597e3340fd399fd9dd114ad3d1361c65ba27814bf22aea1d0d1a92ffa425ddddf427d1e54230c593eef52b94f4d3d6eb9c357dcf433628765969ba01f42ae75c38d5ba1a5086bd760ac226ea50582421a68b67e34e44de591d22eb348a4faefd06c96e8971ecb0948812d30ea12eafb5bdd2890b433b11e8753165bb49be506373bf5c35d92a7cec769ba465120485a9498a9efbb339a0854dafadb963b778ef777648997cf59a4b018ae97d73ae66beea7)))
(br 111
(pk 7 29 0xa5cf739e9c5384a053ad85091a4090e4d0dc31843a7415bd4724902ab30ddf074875d71a56f0ea7fce193afe77873bd5990aae05662fcb7de6c340a2da51a57eaa4cf97333ac430b7a9346c9a19240a8067789c357f1a48c1ddd17866afeec7b0b83c6e97)
(br 151
(pk 8 22 0x7ce684d991350ac30e57638d40dfa98e1e9b3f32429949815eba62ba4717fb2193792f0c9f8b00a57c2859abb065d9dfeea70ec03f9fef965f81384c23a226a72d6eb9c07bb3b8b425617c8749c9f9137cae4dd4e22773b2a6eb0878ecf267ef1eff9043e7d87dc06dd34247be7e2537dde4778cfac522c75fdec70d9be3a7c8aea9a97de44d8b999638e63e99efbe858ba1e783e8e9332c4b45f0f37cdf4d168742d160f7707d84cb7a133beb0c3749888eeb134d9e5ac21f4d3df219a6a12f417cd9614bd2775)
(br 143
(br 156
(pk 7 15 0x3bc5a9e76eb837027ac58763888a9fde8374a90dc6805d75705653eac7c5e0adeb3fdda0f05ab82f8c35ba53f9c629a60e582cedbac7739482eaba91394d0d1a41bce04a24d3ed4f7d4e4e86c1cd4f5432ee1a81503f8c2507763d61c0f3a496d8b4cd2d885ba3222a1276c46963b8d2b1c9de9bd)
(br 162
(pk 8 18 0x3b41eb68d92b8157f7f78ec85fbd8eb7801d893ba427e6963eaef15e9e3b49f981b1976934bcf54bcf0d3ae9d05bd16a7686cb69c1b3df79d7ec897ef17b98c8d2b7e484954faccd53c1cf15a9eeb936f7877615debef2689b76df7c88e7f868de8fb1492e6e14379c91f1c9d82a2140af9b05647cef0c477cc167783baeb793816a85fde9c9d60f6fb981cdd091dd4c39b79da0a86e6903cbcd383c4feb77)
(pk 9 26 0x4d3a89bcd529dc348373f53c35aa27efe911485d5011d74c22de5b60df9cefe54669ef4d4ea5627eaa9d13db64774750563752aa6d3771d5d8394d02bd40a9eaa41f42862396f957d40a80ae381493761da62b9349c0bf794b7ffa2177469ddf1be5eb01f3de2c1b71bb89a1abb3373c16dd149b8e86a93190133f4ccf163abb3d64f2a9dd093661f2fdb6b18936a3abd73f0d5d806617de074fa0f33fe32760c23f3fb13b0e8dcef420d8084bd702df24502aa8b5bef506c21afd34392697e46def0280837620f02477335a74fc92db139a40505bb3bc172c1b17f1f04f54398f83dbed3773e42d423a0b67b8c1ef96fd0f99e8fb4ee307be5bedb23b95d3e81b4b2782780e79cecf962723e758b4d0d405ea0517fc98f81e9f4df69e87d5303696f5d337d9eee6fcaa17b6269c6047596db370160c2b81111b2c5553bebd3de80ee37331b812b6bd42541a3e2d1a54f21704a22cb76b4e0f3bcf3a7e76054446535b602b54a7aa8efde8336477eb7ad317858d)))
(br 119
(pk 9 30 0xd4df056d38d919698b47de6cefaa2f7cb8c1e11de9bfeb0188b095f32c34a76a64b557cb9dcd49bd65a69d2c18e142477cc126a8b638de12a4d7ee32f362d17bd68a73552703645b3019a434564b755a40fbe43e85fe6c15b7deb9a2a128b57eeb7a5fd8aa96217e45edf617d84af54f5bd1577ee64633c924289dda3646f22b09d845bee6a84d307d84bf7f5ef598b0d4161c5bccdba34d5498bc1a4a39abe44ee7639efe6677869a1074bf75d501f54e356f9182d29fb5eb1341dd9da5e0be95d92fc44ee4c557781f0fa11d260fa617f57094b537a7c856e619fbeaea3b74ef1694b3a1152886e6acc8669d598874f4d15ea653cd251d4a4f09b3a2d23cdfc93cbc3e2ccf036d29e6c1fe63bb1399ce758a16326768e866beaa6b1750939ee71e5155bc9aa11a56267ab8e9d7c32c0d2848b1d7bc49b7914c9a78cd39c94ff7d9cc9e51ec4b15f86f0c2d021862a50dbe4ef294ef5bd116154e0f4c8d2f90b2f455bcae967537)
(br 85
(pk 0 0 0x0)
(br 187
(pk 5 15 0x13d6e1b8df2df6381f1daee4c64461a2d6eb9cef07)
(pk 9 28 0x6f3a36726943351445a72486a7e9adb138d41a1d1a49dd3ba694f7bbc14e95ac4f934a7e52afdb61c4f541d2aa5870d92d9edf5291f0d8dd537bd86b44d77860f71bae01019481d0297f0b83d635b5aef6fb8c9b4a707838779c9424dc39632a98ad5ffb5be0f26dc60fa63bd424fb9491f1a587543726f8c1e55496d811deaa5aa54aa17f74add9191e4899d7bec455428381569db644aa978476cb29e05d9dac327160684e0458470df2333056d3bcdbd40adf0747e4c295de49551361c393524d570ce3762bed89c5b1dd723077f181830c3cf05380549244e959efc2762db6c71a67ef408516d6b7d841d8b546913c01a68f41506a94bf2167e0f01c69aba7142f788c066e95bd26e6aa72b1b806c252922686caddb15ba664aa4e0d2a7f6b08de357183cf5d8ba9c699dd4e4ff0c6d90c3987ef30c746e23e2c1ca58506230eb3c5a27348dbc30d877e1889a5df769fe35195fc1e07989fc2edaa13ce268d4358e93497747503e2a2740e023227a1588414e014cfde4e936a11958c48aa069e55d38076c0124a5a6a7e1b36f98aadfc327e9b4a49b0dd8b6393feb9d2764eedb3))))))))
(br 83
(pk 0 0 0x0)
(br 106
(br 143
(pk 8 29 0x3f97a286d4ed3b749675d2f7f8edd16bcd1900c251bd268ae71e5421aecd0dd90ed9c89eb8273459539db6a050e9fed3b9d94d0c271a690d27af601b0f653acbc2cf5d91bc36cc2f1fd05558fbe06d6682aac7214436d4f46f13a6c3273821a9f11214253d738feb659b99e96f4c1d449d8d46323266599c8683da6e720616050fd3f699dbd1d99a75d5cebe39d44e5b1c71f698c8dc1c36728bc2c4e3ae0b238989a5cc77424cd6f0ec59bb2dfd39cd2cc5a6351fc1e7fb98be24e32979a74641c7f0b2865ad82dfd2dacdd69e1d98c5e3702459979d256d5157374ade5b3bdfdc036ea7e79022deed1f266686ec936396d42511b280797b7ea7c52a71637b74f6d31e475bd97)
(br 111
(pk 8 30 0x3358e0189e75a177ac17df30b03b1a743f2b8150313c15a5c17adce1fce435163b94e4b848ede987ed53a280e27598bdf68bda20fde50aeec693ad05033d7f661e11b83f2724e2984de39e19862b8700c4585b55fd66ec69038b33d2e0815ced507f1ccb13a7f45972083936391a5853aaa7adaa0637814aabeb74f5d744b0ace95ec7b3160a5b98431fbb4eb4b8e882fbc2414b08e8abcd815ea457db0cb93a574b0e99df6419707294fe654668f70329e57843e4bc2eede64b8ff090747e61f3ef8ed7d99d866fa94ce932ba07ce59cc1cf6087a0e2f4b916587e7f0fe6e618b20d99cdec730e1637b4e374b89d86fb1aa4d427ba9d6c33aa8722c7fc33bceb2aa48797aca0ef681c2cb63740dbef62f2a9d9382749824b0fb8d)
(br 107
(pk 9 29 0xe61de1d40c0807d542757ac47ea96dd19a893a8595bd70e8060f3b5dfcc028a4ecfccfe694f3f86aa709ded6ce6446e8173a7e9d0d00c793d54e23667394ec229e7b56e7a856653c0774443584f47f54e77e982f0d94f69ba40a4d9d4ba0f6102c74a76d5a70d2148a223f9e89c39a6df3487f93c4ead3ac1d0c9b1c92431f33f804f6a7b3bd696429e82b19c691608a575088701f3c335d6246b19d6cf6a563b6a9fdbc690fe0e633d1a69e319ef09a6ba2493f751a06da71d0ce69c2418bb4b99de4ff0b5b22cb098bd739deeb9240a5f83cea1fa7e618a99eff0d41c0a7f87ea119ada806efcef25ba85a7eb6678efc90bb7879739deb6b7403449e99cde5df8a681adfa7e3af5d6f28459316d6948267bbc7463a8566b311e56d3de472efc2573c48d02d29c8315a5273099d740ea7b9c2cd27f5ba3af5ecc0bb)
(br 151
(pk 7 15 0x21983649ceb0812b7837945b07beddcb1db9bfc5b491d85c11d812ad912770b3d044e7f066f33999e7f614ea5753806d7786f51dee92e09877cf5148b644f229d046e365ec760f73116105)
(br 73
(pk 6 27 0x30c7363abb0386428703bd00dea1a285cdde99150d936dd199a757f36a2f0628a9fc763fb3cb22b19a07df39fd84b021c9b6e868cd3ab4edf7f81c146a7b)
(pk 9 30 0x8186dba94e057aa87cceb7b3c3d66a9c4f64915f6754ea7e928883beb358dd4a1ac3a5752813d7ad26372d9de7b17a5383bc3cf2b53a0269599d449d6e102985cee10773542221f95d9566eb0d303639546b0beb58e21815eb6fbd4ea27e1309b8d34f1420da53cec98ab48fe381f75cbacab7e94e01accfebfb7cc69fb0d294a3b635b0e5be02325a8ef38206c223ba63243f9c24c09a5988ec24c0a5b2c20512d97655f59a4ae2773c44aecc50b815ebdf14fdf2336b5a23fcc1c0fa4c46636797e180386851840954d2ff31464c5a795cefeca7b7caefbc73288502eb1d90a3bca0507dc2caef5dfc0e7288deabfb9a2f34b1c8a1675b0bd6158cf5fc06f0da61cc6b333c0f3414e91f23e64033fc9b679eb8207fa9cc39cf0c8facf4c4933f0da75a63761bb4fe6f529f042f7c3aeefd612bb483ee7791b20e2f1d81699fd6c497a95c666f580563eec64c75b53c0394caba55ed24e9783eee71274c6822b3a74ab04e529c1c2ccfc202f41ae6c330c3b4cc6dfa9e5815c860c4ef319ec534fcb7ce8139e17d9b2974b704aa2ca799a42e6e3be063381613a874460f27))))))
(br 143
(pk 7 28 0x1b505bbca7a4885dd0284a4d8ab4aba1815e6f4e0ad030fd536152cef2ff8c45373267e16a5e525c1bd3de0bcf821de4e14e5163a554fec4e309305c683169598c1dba0fe692fd62944f9e96a1249fe0198c2752718d2da2c27e6987c5e32ebbb02e0bd7cc9620a68ddeb638741dea179ebea7e275b1422ce794a4f5878c954697d2aced3c95ed44d831deb637b3)
(pk 9 34 0x53d87dd776497a33529d032fd346660f0fac53838bd3a3b8a9fe7ac774a4db31de3f294f6a6192f4b6cf76e6b1ca574dd550ac1ff3e3191b80ad1506866e691b719489b667792eb0aa6f59c6457acef271d2acc646ece26a0d67cc884761e1fb155658b6bb1c9336383b9a42a9e341a96dd7194ea9eec1585b08dc1c9c276a61ff1a58e853d66eca5cf5516c3f18bce6ba3b4d1fd8a5719418dce396df7ac1426d3c8c3bc2e85ef38dda76c47a53e565a0380db4a77cbc31848fd3d9e571bf0baa30d34cf7bd03c2a10739b2140ebabf97f0aca796a7e5b7ad8a268d7d833e7a75b54da50863a73442678fc77530c3c94d4fc5ab34197cb14b55fe27399fc53f1ce549cb69d0b0683e77914acf5439c294f16db46eafc9a16a4aa3f14acf5319f9807efa1c763a0d0572f8c1676e6936c60847f31c310a2c2352d53fc7f13e5)))))))))
(br 162
(br 174
(br 141
(pk 9 26 0xbe59a690c6344af3ccfca1c7b267189a857d0a7d9285360eb7693617185b4d45c0b87429465a6531b4cf4ce1fb6d8eb22f8ed6cc8ae2b84f8fbc714d50965ef618b2ecd23e438d2c50b636ecb2b8853b7e2d5f5ef2cc798677672c618916bbae4c7ab294f4331e1a52f16394a1f3d4261f638cadb250cbfb6619a2e63a75bc9c7de2fac96fd12690879203e4f14ab30f56326743fc6ce6593b7bfb244bfa0fcd26b511909869157fa745f52a48432ff138db48c71f8a6a52370cdbfb64951e5a3d0d50b3c64d676130684e88cf0d16be6749f7cd78593f4439c5452ce35fef08adf075f0d09a8b3c5b1b41ab936d1b85c0f563d77038e492e2febde59a357aa2493b3e7f4ebe62fcb17e17498ece7bb37c89454d30b9d5947e44de316956b6773f80b95e1d6e6a37c5fd0beae21be5cdb6b2349b6e6d147b8d47543f19a8196d7e2d9d9dd4464a357fb)
(br 156
(pk 8 25 0x23605c38d77dc6a3508f79d61d8d857f7d0f130cbc8f07eeb9435b4ceab74accac0f8a07897f50623f0defc728bdf26518b7f8675e242def0e23742691393e1a4345b1434cb7d93e85498f7bbc9b49d15189adb13d2cafc506262dc39b6a33ec7138d23796e267f096055f6b761478ff3f8683499862d45d8591568d817f7a7c6f63b143afe071861c0ba24739507d705eeb5b40a93369bde3785afeed841e0d374989ddc1b720b3231aca85d2b6a6cd0cb6c258e556b1b84ce32c9271a376435758ec1ce40e758da46e3792426632cfbcca59a2289c8d2a9648f9145bae7607ee4597183b9a8bde764b4d63c78270647b7cfe038eb2faadf4b512746a4d42c711b818ef513f8b3068faf5f)
(br 143
(pk 7 29 0x13ad6e28f54d3e0f10d92f952a061f935ef6365f84357160b9711a8bd5eae0f63755952d5d8d84730f8dd2531915cd5bd6475eda3cb7c0c4f3dee6c6d34582dd9b61b63813e876cd28d83464692c8b58e4ccda4509db9a4cc5ada27a7def36fb259639373ee2284319abf629d8ca582e0c823c7a88b7318f26ed3e1934c49fd2696a3276f7a3cfecf)
(pk 9 35 0x12624f3e768b2a5ada19624af4435ca97e05dd2d35bca2eb09e6f5b438371d7d33e8b801f0e3fb0ba56f1196dcc6b91e756d3b7d9dec7c31fd57f7ae467bb0aaf7cfa887d3119140f8defb4b130ed6d5476261b0ae1d72832dac8761c5b937bc3c0db6cc8ed449c0dadc26a25b03e79db9becb3467bd2dea770796c4e77b9509d08ec24e7c89cb9eb91a5973ec8aba6135b969d7cf72a61f41ba4fbe27de9a4ac6c1b7be89b646965b8fccfaa554fd19d29ab341e133db1a777a9d99e4e06ee436d339fc336d26bf10348fcd135bc8b4b251a1348262bdba8d458a832d8049d6e2393bc3e90aae48e05dd2895b499a3d1f1a031b791acaecbad5a351421bef0e50dcd266b6ab9c49f266b6b9b55031b87ebf172ca358462b765431251932e4ca0de844d59d4b4c4257ef574797f7d1e969543c7bd45dd22d231c6c5f90cef5711b6b719c43caf81b0aaac7bc6f645b326363f47ac87716a8d84b674d2c4a4ae3714786c59073be5b28cb5420d8c876113a8bb3ccec89349120f43712a2e6f2e5438b5e903966564ccc63affae6b78c3e6922b0b9a0d4acbc0e34c98279a4ca1ba124c3534d58c8b2b61a5ded8b))))
(br 190
(br 143
(br 141
(pk 9 37 0x7c0dda9fec97c8bebcaf27944979e1ea8066750a28c73ec97c88a5e37bb2375febcdafad262926b0b3f24d2946cd621de8abf1165c7790c45e6071db9924ff3babc0f9341f56b68314ba4d5c6455bd731a52f7c7655ab2fc8503978e4caa5c4373c71578e34ac82f2bbb1df2c0ba757f3b83d3edf7c9b53931de85e349ff19647644bbf3c2d65c595685264e8bcd255059a46594cbea9f92c17428ef0d296500cb2931a6881754f50b7659b6867cb9d2b93f892c57838e5672cc6ec1e9f58a94bf36ab2736ab3ba17ff8576397eed5677837b285d3a3b4bb317f8b98f1277658181a5ee311f179641eae2dcd15f1c4d05caa0daf07870ae2c1f7c9de63d71fa942c7cf1c684341cdc39b7bff0a5dfcfd3e7f83c9ae68910cd20dc577b3f8185e3bc73bb985812494fb7d9e0f2f72318bda75090a40d5745cd2492e0b8d2378695f549b7a9dd94af2765bb1910cfe5b47126b2924cee305cb33f1fccd388b121cb8f)
(br 151
(pk 8 25 0x1e08f2da739cfc6695f3a4281f94da93ce69a22afc3b5c95c772ebc852f25a4896cf7c95ebc5e07c4f05642b2b4f4a77066e492057a81f21595b569c1e1b17e1b5790ac73fcb2373296bf83c76c7570c856a23bcf18506dd65c9936ca7cf9f515d139e3b06eda30ab24cc57978e0198b0e331b93bc814b9ca9f2da2c0b84c6f048ae93c44e90a1c677ccf3b06c0902ea2163353af477c1877bd06df2773fc851fe834db7c1f2626a0e3c2fc4f0ff7d250172f7fc4319a2bd89d877d7a75252ba896a7a2f8192f2a7d067f)
(pk 9 40 0x96e2b9294bdff0eb2a8d636f95f438bdbe46dea8f936054920fb99d4754b9df0fc4f099472cc655a2770a60da30755d78a56a378a4bc5bfeae3486716f926d72ab1bdff513be3c37972428d17991543e789fab9b92dd8ee063b47aac8952aa05d721e0e2532287e0f31d54b17cc57579fc3b522907bd05372eb90a8489e779267e692365fa251e9f334256ae716d5958d871955a3cb529164aefaffa0c5e5f40615c6ff40d7f45a0c867199a25abbfacfbada1e0669458dc7f3781fe8619a0bb3c374b3bc658534acb1c0f4f9e93f77262b8bdeb1ba7e5fb8d2d1ee22b8786c0577b722787498c8d20196a379734a134b14a358caf492be886f289573701f8f33b15c341b3f464b2b978afff1ffb90d8f513562d06cf9d14b541db52ad17fcf4ab8e8331dea07a277653f955d98e37070b36a34c196a758bd44af3f2a86cdf967fd8e0daaa0697465c99a5b4645255fee893b47d5dff2876a3d33526591e9a40e19a7a641e8950fac4d6d48fdfc1e1b23695cdca27aa2526a2ae263d4e93c26ea9dd728fb953bc032d41b1a4b38e3bc873946e2f7a9db983e5f136a58cb8fb3)))
(br 137
(pk 8 29 0x26871950a0c35e89f13e00c9e35d929b759b4d1f9429ca6922a8465062c3ff1857a30f499740ed36388c9a1b8671a2514ff68357f7c81f26f1d356872bc5bd62780e36940552a2925f24eefcf96e6967a858e32ed38d14b25a7f8c34c697b3ec7a37d87a6532e1cfa894bd492fb57a5abb08de16a11a6cc1667194b7d81495dba8d463c1f541ff1d06e21126fabaff6ed302e16f51ca069fb0a4dcaa3249fe37bec8a8349bfe960dcecb8c767a4c38fef13ad8f2e492bc3657f6a3c973f9c4defb4b3b4d2e35107eaa497da3d3f1bc7f1971a599d03b730c7f76a588c53946f2bf4dff24e8c49e1c795e05d941dc5540fdad339d0c96a3c296e723de3511a07c185bb)
(br 117
(pk 5 10 0x1862d6e2e99166bbc6231ccef3b8ba2c71dc36840183e0697)
(br 173
(br 153
(pk 1 0 0x4b)
(br 141
(pk 8 24 0xf4cc5eb1d9f3fe25a97e2ba68ca4d12524fcd2ca71762ff0821bb5685a94721c770b8f67c5281ac499bd6c92fa10bb2a528ced5c457fd24b22185b7c7228f2f12bf8ccf2ce9cb039172ddc392be7c3bd09655fc1589f3ec2c2ab5a7a23bd7fe24fa95d89aee528e41cec436141ec73fcee75ac7d60b1b5765713cb29f9242ebe5d50b910cff269d94a297fc4cd124ee7f)
(pk 9 32 0x25ae5a600fc41581faa657a8f6bd0b8d5eb07b737d8c65a33f0795f2cc3c281d5a0f0dab8037f5dfa903cabe2ffa5b6a4501e962f2155b2f46922a6ab5cad196e0f3bcce7761aac64c630d5ebd031ea687e38bd5bcfcbfd5b90371e2c5a86eeee7d1bf72a0a75c88d46b340ac2526f30d2dff6119678d2c73d51b4c7f02e8f9314bb28f8caa71bfa4a8abff446ef5ab84f81a3c6cb8c1e13f7c570caafa36fb571b7dff6158ece4c42ac4a9cf2a89eefd26e2ffaacd22b9c579429caf32aab0bd6e3444f6158eff83d5aec455495d34b73386fbe51278d96155ae3269dce899e981d870ce30b88fa2c201b29e94bfee31bdbe0f02e7f07eff89aae8f05e1b7e58d3aaca230b1a503611b95ef43fa483110dff22bb95e0fcae63588dd4b28e5ff0295a5e5576c3079dd8e818ded3519b567b90fe8caf55e56631a8b17f1e5ab8ca2697a1ada05d851fd2d86c705aa80307ada34dcb0ac7510eb23d746c31fdbe1f83c9a772de8a3ccd9f)))
(br 170
(pk 8 27 0x383feec9b2e8fb5861dfb51ead55b903dbb4c461935e5197cb569dcaf7feacffdc84f52b711cf9cc7f334ede304fe1cb14deb5febd6e525f8cd2cee5c7be768dcde498ef6faacbdff56a3cecee33464b5a23ba4c64a5da7796a96516307478b0efc5f03ed2969dcc6446d32062dbe37aacee1f953e4d77e9632937fc4f719a6ef25ed4ed1952ab05bb81c0eeee37aaad9466ccfb8901eb5cfa8961466e49fa7c4f614652cf9b35cbd4ca2cbc7781f0d46dca24676a5b0dd9da1e0b6d40f3a1f5884ef512e7b497257aa7e8d8e6f82f2ce1b108cde6520b3b294afb465eae35c83d6e9f515af11ffb35d)
(br 103
(br 151
(pk 8 21 0x5707fdbaba5d8bd644806ee237a65bdb5ea2b93c0f4b0d8afccd307a69cfa0dbbfb9274ae5fb294a244f268878501474ad5850d948b58911adccdb9dd2c98afa27a7effa254a21b4d1ef577e4cc9ab906f1c5aa24bf4ad0ba7e019fe8f69c66ae4736758fff7e75948fa8c512b6879c577f135315bb1d3eecc732c49de0f0d5141b2153f36bdf99451cb12933b77e04ab49de74c3cc5eb31ee4b9f532a9cf)
(pk 9 28 0x26d9a7d56bbd6e2dff2ceda7fab962668155fcaa779bcb1b7fd5695815590580bd6e98df57519f95a449bf6f45df93695b0a054bc36977eaf55934afdf5130d64a3ea0557f5a8651cd9abe7f1c6501bbf74b4d3f5234e16f46ea108e7fb4d458505aca3d3f461368f18c30b22d9945640a8dca57d615ff13d8eee69992dc392b53f27f6d1bbd1fb92b5927eafa31d6523552e1585404b0a42937bf4489b4fbd594a5a6bfad459f25e32c7b9029d55fc01ada3551a127fd9a7c59d59d7acaa8aaec2b8c16669dd8e324d47f33981528cf55a4852c872a36fa12f5cac0a81715c06619b80ac484730d6e428dc9bdf842bbc4f1bf30d6b66bfa3c58ccb2ac5ab1c66b4d2f0d5a8f292fd6d26b0ae6a393066912c39db36386c771794a8bb31f3c7a2ac5acd269f7ac64eef53b570f))
(br 89
(pk 8 28 0x39e784fb752ae555ff25aaa7c4637679fc1b07c4b1b67c4b8c1ea2ed4fcca89eaaffae55ab6f7e269fb87f7363fbbbfaf7341ed3768fec5cb7894fdff3bfb9c70bcee4f96744ee329fbb6075652226bcf94d30d8e5d2cd587fed2deaae76a03bdd6b689f3ab989294d2cf1e3112cab8e9ff7e4b819bc9d6b6817078076d213a6ca7f5ebf03d2e2305629a953e1de952651ab5992f032bd1095e159ff6eed5ca7e5986cab2ff6f542765d9e95b29496412314e7f8b1af0acbc81f71f5ea3bcadc94e4de60fbb4c1b26d3fc31337affbb55a25edc9a77922987ce7d565ab912b94f92d341e40c4f9756b8dda2ced14cbb8d449fafc1bc292e7776a7d5a3fb0a0d934cd)
(pk 8 28 0x15e0a93eda97e9d5131d8f2539b07ada01bd50358964a43fafebc0b8b24397ff84fcb079ea8e797e8f269dfb4ed57975441f56e3194e79e2f3fc8502e0dab544f4b3ff4797e4d55d19ff01f9f2f3f15c3f07a064d3d4fb8ee45725f1edc4eb997ab4c6a52d5447f47965569fd99b56395ea8ef16f3e3f85393fdae64d9dab52c7b464b0f2747f2cbd566219dcaf2e4b83d3ea3553db90ed6f863b97225de1dbded13eaf55c676bb8cc43c1b3db9c709a775b9da3161597513d509de5cb0e2555cd567fcae3bd56775cc94ab3ff695eab5cce9735a51ae70a4b87e794673007b5a2774b8efaf4795f2c57ffab43d01dc95718b0a32b6a94539a7d1ec8e327725ee43ff697ed338ecccd0b))))))))
(br 198
(br 62
(pk 9 28 0x1462daecb24bb6ccb0a5fffa12497364dbf17c179f99c2ffacceec98ceb2e82b0dd678d84d624b3f6def81a78e7e972fceb33864e39fafce830c861bedcfdeb4497edf3497542335a06f77c40b9d6a133ab44cff83caedf3fd7d0fd3a5a07b8d2ef60dcb21e9d1916a24bf3dc18be34803130566b2b93cc38f06971ad7376a3d8a758b477adb2edf41fd9c57dd950ada325d0f098b4f671db7da8d3a5b4fc99dff5680fe3c671a7eb12792e2d5189eae7161bef7c3603cba0df227a8dc4be8949a851e2d5b0be7c5f178b46c95c1b5f4ce9d07f5a054fc5fdf3fcca7b3b7da7e0d93dc6831ed1eb67f3b4f6974eb9836789f665640f0fdfee304206d5d3e8189e6b1fddc34ac4db970fcff38bb0cdc869673bb8cc21bb08d92b97a5dd95b5ec1bf3542397ad2e32595b38c187b3225f6d625f9fe830b08e52037c9dd3e3f84f2d8c8717ece5709eecb3cc5f47edb0709c792e7b731ecb23f2db7)
(br 70
(pk 9 26 0x618cfe3fe03266ec1706df25a865b7857e1cd0c0600d3649ff47250cdbb6a5600dd72e4bc94019806b6b1b1388d8663975b8125b64fbf194ec5adc81f41bb464062c19db03f6a147100dfdd090b764db0ac506260c872867695e995cefd8506436019436155c3fff416572665fedf34772f8262d8754259fd6ee27781f01a8ba4aefd7d2bb0a5a803aab6bfb87f191e25db8ada1305df6fecf9ccc227c49365b93ead214bdff2dcfe9f986313256f6ca3214ee5f1196a6dbbaa570173b22709c9cc0f6e97322de98bf837b1dfaa8590a0bbb54608401ab969df8d62d55a94cac98600696aa2df65f9656e9f30fd651e213be2f5191b7946556b90425faddc69f13a8d6a231df85cb13bb49b5c98c270194784bc018b26e963907266be5d059b785ecdb3fef9e2260b13fed09f7e5a09ef70669)
(br 178
(pk 0 0 0x0)
(br 206
(pk 8 34 0xc776df6152d4d0cf60fe63edb8870992d7cf65b4b9b6a7bf33ee2cbc985533059692edb7582ced34adcf65b0e166b1b81f3ee8c5669a1a943489a5cc7df9ff4ccff98ad854dbb333aca5c554866d85a8e84dbc272affa620690eb354a9734365266ad2625e832d9d642e47059313432eb0cc66da665b3d90dae552e2f295b4eb50ff4758a76d9f7266c8ee5584989b4834bd81531bb56e13519748556297712d8b57dceb509480dd9)
(br 24
(pk 0 0 0x0)
(br 86
(pk 8 30 0x36c1bc774bfb3f1b858b57d7d5b591c959fd4acb52db68c4eb0d610dcfaebe9629db4fe392fea05d5a5286b6ac82c4e0313fb7fa616837266f86436be898a57d06dec00c77e1b00c431c803ab52bff8e4cc0d95fff2d8b5c472dbe6adb6fd7d7490a3ad8ea98e45b10fb2387003887dd9a13ae25f697c64031bc38dc8da940d8eb90dd2be50dfd1fc03520cf1134fadc00f6d4a5e40078e1c658a4cc86b335f56ee97665d8671a105fe2645852bec376a5d6665bd591bdf0533f2f3b7b03ad9d25a2905afffc095503e3565072a5ac3f05611cef11b7c1e371d992da5ab671d8554aad5b58601b4dea16b3fdc5e4579686c0323785)
(pk 8 39 0x18a033151e27a4a39699a4eb3d875dd872fa4dfd55a5639cb0b1bcedffa7cce326b26616edc6eb9176d62715c7b7ca9dcaacee6fdb82e0cd24fd5677fb09fa5f1c2cb6e34fbb5c9dd18adafb2154ad6fc34dbd99862edbb1dd59b48690d3b6030efff10cb43747bdf7e00c929ff4956e43099a684db62aa6d33daac64898dd2d56c347843936993331be4d27f065daed5b2b6b0da60b6dbb525325dac6695927e0ec509a84df236691684203690f8f6fc62b7f4262d00f9a62e10d2bf0d675a45c695b52c8dbed6e4bac85fc7e5573b65b93c34a4b10f84cf6494b3cd21516b0a621a56e589689eaf2fd4aa2ee68da58ec37d1ad7dec9cd1c79f77657f85)))))))
(br 206
(br 70
(br 170
(pk 9 26 0x17dafb546e3db24adbe2d389b3e0536e4cdb713738d993e710bf6c588ced45465de66da7d7e30edb9acd8dbe499b16066dab4a392818cacceff6a986ea2a334d9e2f613b619daee5d9657d50bdf788451db0b599bce2db1a4f3edb75630cb831692c962cec3506b87c64ff76b144f578abc42fc339d79dd99ccb55762018b318151f3bccec24b76cf02f29acce1a453b67b0e188c64c34496ba0b131daf9669ac6fc46428bcbec2a221806f4e2a3098dd5ac98b6407a3118c90a133d2f8bd87255582ddffe55b6cf5eca328c33c5c6c20d5f26d5136ad0367bfe373ddc8c36d8c88c6f06ae93c848b09ef63d85e486486084399284f4ba99fdc6c2785d1419f27bcf35843b133ccfdb58b1b4b41f336c2d7e2db70061a372ac4f1df39f0397e59dcf64f8f68b6e3fe36ccaf516998e0c5a7f)
(br 172
(pk 8 32 0x6eed1ddbe108d96144f62812ff915fdc5e760d9267f970ff44b3c325ce36e435fc1fe5c97b73bcff7f72eb4fb63b1fc4c7746715b19f2cefda3e437723b0d73d7f7106c4633545577a61c1df6cb598bc51767f21464ba76ad9fdd9e559fb73b68cb7b906c68b35c96c7f0181e5d7e12cbdcad989699c9b315692144cd9fccc1b0fa05c46eba8da6977a4b19619d66776b4d545e7a7683166f96e5b99e3629dbfead3fe7f3d36ca5abaa3bc1bb30cff69ac2833b65b0d552f2ffa12c42a9bb51f3b8fe7fbe44b80eac9aa52789a17d513dffa30366ddbae4b6bf7b)
(br 180
(pk 8 30 0x4d9fe3965214b61173a53e7784cb6a3b73289b27f2b6deb969593ff24cd851cbb70c51f6b2bd66d9615de56fbd6452d8cab5c6c29dd3e39269deed2f06a72778c92f5317a8cedc684d5ae45bbade92e766f0e05ced38adce556b91bd8634af0d1951af9daca5a711d37207c85615bead71add465b25f0c9776499c8769c97133d37c69ff2d0d8ef6d8bdcc4d13d30394b72f971294bda6db26cdbe60d69899dd5a41a6546b70bcb447545d25c2b25f6c0a32e6cc48a39619eb0ae3568851a778bc26764d28dbee2133d71f6b4cbeff8b6887797fb01726c09e0b815215f2a59707b70c88e6ddcaace3d338c4c17e9b2bd06a1b4d037ff2a8d7b)
(pk 9 22 0x930ee5c1a934fb31b306996d96ebf1df3069fcb71fd72b791c372fc64761aad2fd31699ce5ce68a074296ce2b30dc51d735d993c365790959bd04876c86f0a9ac1df6a54b1924764739c198556ffe0240e6f25d6d72a376a0c391a07167b7d96651f69eea8db0d92f6a35bbb701b390e4ff873dbb11ad40d81b76830b555b81f1be66473db0c465b4f85e9f7e4bb4c7b768ddf6971eedc2c7f2fb9b0c3562bb2f17d8c8f98d87885065cabd46b7618fe34fb6dffd33065669b6f9e858e664ed7d064bbd8f6d607734d07f1ecb0e077bff81f74305ef5461623318d4b68377fa617c3b4d0a1bc64f626266075185933654f9effc6ff71965cb45c87136f73e7b5596d6edf3f9cc36aa01fdb168b64db47dc3fb1b2d84213ebdafc314ef4629e838d446674989ef6723d4bc189f0e5ec863f8d3fe2363694e3789835546f1e979b67f49f688ad688f978708ecc42f3784ddb091dcaaf65a03))))
(br 178
(pk 0 0 0x0)
(br 86
(br 120
(pk 7 21 0xc97586d32f9edd73d7d9db3c1eb916ea32eb0deb21b7f985acf51ae48a7b3d764ee5cbef4a5b36a9a4be389e2bc595ecf49466bd6393d0b971696cbead3dffc5b194c3ed31c8776b751b4eaab93d508b6343dcf3b69acd5b591cc3ef64b8ef9af8ecaa1cfef9eefc354834a5b72d8b04d542dd99587bbee03db)
(pk 9 26 0x7f970e5e130d5cb89a198c72a32be896c5aeb9b6a9b2526eca6cc93936e5d86559ec9e6876e36cfeeb0376cb7762fcbbb689561e5b99d86ed6d9b6eebc9a1a73f8751abd53712ff33e553656f9dcf684b6ae66dbb21a9f1171ef2694dbd31e84cc9bd77c873433ac262d698697f2ff641aef2c433ab10c51abc564b8b6cbef4a599a2a592d37a4963b866db42e1dc33a32bd9c8a6dd58b40f7b71ffe78f616edb76f62dcf74fd8daa93d876d2b896fb613197646dbb29618d0e43da652b4def3eccc5b546d6a8b3bf0de1a1fcd3f12dbb61c77462869b28decefedc7aebfee2d2dceb2e8687d7d9627f529e9da8db6030f4648661807b65b1eaf8f5de3fbedb0c1ef6fb269b6b73f922efbff9da6a60d16e35eff684733fb9dfb0fa93433acdbd37617f6d0a1da969bd3bf937d836dc07774a7f71ddb52b58935f6f99703d99a7d23b5f8b71cffa53a8c34e2ed45a7259d9491f775c9b5e28c86a20e1aaf11d50ffda42dfb39bd8edc6dc73b711a8d2e1cbb3d947a6f588ae9d5435a67f1effe3dfb2dd6c76c95597b612f43eaaeba86bcf65b257c6a79e53))
(pk 9 24 0x2f03b4de935cc8aefc46972589aac6f3d81c8332b96d80c5a6dbfbd09b5c8e63ff44b925ff924035794dd91db9b23a7c0729a8af99cf7b64335e48feb943f27fd333f86d214c0614ffa5fb4fa432d0ac5fd7a2c3b1a31d965c97218700cfed0b23867299defe8bcec58365851e5abedf283589dcec34a67f87ef69f13edcff836dfbae07749edda16c2637f73ae032f125ffbd2dfbae988b3ebaf263a4a1ac2e926afc4cdd223fe86796a9ed4da92c064bc5648c3eeff1d251d806633d3dad4eb8ab93c74ccb764ae556febb5a6376dde197974dba3513d2143f17c5e921ada9eceed3ae4dbb72deacb73bb4c1c2d252f83fe30d379f69a43259854591c8530db97985db6c0fd277fa6074bbc3e3bc596fd6a63ff73a5ffcbca8ee652662c1f06618063bb33d2e88cf626c476edf17c46d0cdb33d113fff7f747e99b7da3dc19fc75f99dcc774baf5e5a69))))
(br 178
(pk 0 0 0x0)
(br 214
(br 86
(br 180
(pk 9 31 0xd9db0aad3bc7246cf47f2be5872a6a44d9de670fc26bcba492652696b1cab21946a873ecb8763a4c97cd5a3955e24331f453df92ff63b3d57b1726ce38ead0538e392195350d2b0e076396ddf8dfd23b130f76410d56079d3b9763b0aefdd90184ebef1b3efd4ee2685607ab17fb2390fe5c97135577e6411cf5c53a5b09b9bec9dab61d281c54eacfe9324a7cb2134b7d9cf896c77968a40f76aba3764aa2df1099916d469bed038776511bfb99656c74243fc6ccb8b9970a85aef97764c6c4cce7609d5b706f6d43be5637a8cb9d6932752b0188df7e7328b1e365193646f4e1cb4ffdc5a807924cc519faa3ac6fc5ca43bfbb64947aade94d636d372fcdb534f531144736c9bc5c4cdf229b4ea58a4277c26d2813f3b7e8f90aa9e1568661948389ffb909ec9d950c1bfa3424b5857b)
(br 184
(pk 7 21 0x168c9daca749733cd26139fc1b0993f7589bb95b865e8b79725f8d112b236bfb67689c1f8518ebe1afa8073e10c6f265dfa7f1731c8c2661fdd642a8cb8ee266efb4c2a9a2ddddc92f8527fdf803aa555bcf850c36a4293be6b977eb24fb6c5a5b711900d361cd39b60335b266c5137f2aadf2dcb4f5ec5b16b7c03098ee7fd9)
(pk 9 28 0x11ba22372e5ac2bb4bbf136be07c6d56b2b337f74fc32aa87d0fc54307aa193fb962b9a8b876d98d56eb0de16af9fc2d2de5c3625c365e06dfdd2e263d930b2a1ae872e977e32f616db4febfbb983bbf39bd836593add8fe8bc6fe2759db28fe0da4cf6efd6d270c9185b94d465a0df8f5f1e6edf24fddb54294a7ce596d429b6f57c14d7eccc1db7f99eaf8b54a1b3b52ea33396cbac37c8fe71276f9eab4ee13236b784a7c5f0657dccc86e952a7d8d88dbeb2b33adc56e91759a95b0c0f90ade5dfbfb96e76722fdb69b36deb1b0dbefffba92aada52e1b4f8536db997f660ca8da7d25b3e2b72e8de4d9d8de65c5a5b3243d720fbac88dacdda9700dceace6b3a5156f4ec265d61934652e55cfc7f5b803db1e806973be22d0fe76abed06f76c32cad90c1651b55935b60316adab35fdddfaa837d211b7765558eb76f9930f8e9d)))
(pk 8 28 0x185315cc937313d2c0630b67f2c903e6925e3675a5cab1cbec1900d72ed38f6c9fc95c56961c4b87767d8cadc7f71afc59875a88f0ea52ceac6f5b8c89ccee33b59451cc3b9a3489fbf38e7ea54538c3eec6d090676dcd5b4066592fd66f91b9d9fcaf7a85ca559cb47afe3877b711545da77559340fba5cd34e11de769289b34898694b1fd667b85473e68db01acc9ac9c2f66da6663945865d07bb5093484d84f5514b96586cceb1eac33d1c967564b8679ede398e6f266e6a8957da32ac9eb0a9d269dd45dfbac5d26697c24bdc8701edc5f61e6bdef8ec00c665cb53bf19597683f2c9d6ec738e19eddecb7192731f0adab60a7cd1c90a63654b099d64ccb27bd911e3906e69b77b614b2cb1e0c58e38bd5e655533ac10a7464969a773d9332d))
(br 180
(pk 9 34 0x1e947fe4d84335e91ca8b9d6c73a5481f137453a1f4974292f465177a31b2372eee1366fe372e6383e4fb92e0aa75744de69b78558651701f75b9a019365661529fee13c3f5ea98e5dea30feffba54756e6f6944b6c34e9dfbf1ce74eda26314c1f54389b1378ea127e0333934a1a2e00e7554c6cb4c6cc50edb56c93ee53da4e00c9fa2a16381d493ee3bf1b03e1fffe77618d3fe2364cc91cb7fcd06c399246c6934d0c5b26518b5cd5a2f61e9947b2075130f6dd911b4d2effa4c4c13c3ea9aa90aad521e89741e27638e4463da314a8d7c3902ae689b0d3a0064d6620553650dba180cd2b14375803c2ac3495cd3432744c732e1cb9a07db36e84a1b0c26c7636687265b807d939f49ac74bff713e97e92d0b74f285fa2e5b3b83ca5d92778e146da7c84e1872f9b6532efb4e9b61b136f4b7a36f96ed0c7ba63d00c1ea803ec9d29a69bfe35857b)
(br 122
(pk 5 18 0xecff700cd0cb62f59a56efceb21b983abc999642cbbf9d06f9aa2ec7)
(br 165
(pk 8 29 0x1ea5669769b9a10cb5265bbd81b0e2959284439f8277fd4b9a29b7317133b2f6b34b9340606a345a7b6d435aaaf2fd86b6f65ff24717accb21ec34be2d3bfb21c43406b6f6545f175683bfa7656548b3fe7fd4203b7e0d036e4ab0e64a1e845326e6837fa5b44c1af607b8a7e0303aced87215a1d2653019ec6aca16839ef0ab172df9eeda1b4e9ce862fcddb098b40a943d949b4dfd59964358da667fc39aaffae52c8db2ac56d591fd0cd2b30fafa9fb4ceee6bb4ff80d260d873fe591a2e43db81c4d2e2dc7)
(pk 9 31 0x1b5b8e5866f14978585f542675b8b1c3fafa58eb5b5ff5b936ab653bdc5d246c99b1b2861fc736dd6d7274b6d3a5e6d96e4d96bd20da9213c4e297a33a53a4e4b3aea9be1326d544e3bdedc5dac539398fe16e2394b3bae48db294ffc0612f6eb31fdda03553996dcddbc70e3fe4ba7fa5b69596d3ae6ab40f87712f85d10f6c7aafb7152aa63f9696d2a52125bd1e90781ea97e427d6053a32bdb09a199472caf4d3a544365be38a395ffc77839ec46b91ca564cc2d0a51a9a746846d4aaa958e32d880c46f1cee4cd6d0d79a06ee65d5474e3b9bb60fe8db23ada4cd7c46d0a73403630e9ca8d8b1b6a49c00ce5db7cdc305b1d6c3973400ffea42cde0bf01a36eb0ab01a9a21cb91a89b0b4389d48bc99aae8b82c6f16adacb3a29155496f6842d885cafadaad00d5eb7712716ab65cd6291703e5c731ddcef2db0cb1a251a2e4cd3bfdc1387f2fd5ac52b2e9dcd0f1d3ae9b32c7b2072cd3eb73188d2ce46ac98e073b78e237cd14bacbea66a31deda1dd2ec8b25a16cea4cf6a1d3))))))))))
(br 122
(br 170
(br 102
(pk 8 22 0x8f628c59d3b52ea6109d773676a48ab1e4325bb98704a5ef7390c6696503588bdbe824c410abc96e6df7abb516caa89eb123ee5924b9e767c55e60d9fa38f929a5f12885b04ba760246fec0609641b425f62f47b88a6b1293b6986b144e5d3db90ec0ae67dcb413eee4bb3a5caa66e73b140c3f47bb4899ee6df2493f55f6f62c4ce041b6fb8dcc0dbdaa898b9cb6289a5a4b9f0f)
(br 190
(pk 8 30 0xe71e831baa816f90b8197e23024be22f50cc999dbbf4546f5bd97b44cfd5075ec330cfff6bb8cac35c8bf8316b340190c4663248df96aeba8d858e2f820d01725af42e27ffc922286b7c6f04249517d89f3a22d523c873e12cec5a170564d0d6f9dd470c532fd7f75c0306bd0988c167a13c6f895e7386181961a8341164fafd7303569fe01e33baa9d7e2b2013b46716ffbbf11589cf292526d3a35cadef5099d9dc3ca4146bf4d4eae544bef53e17f327f0cb97701e07cfc5b2564ed0d97304cd38d852da74194886397c8032cc613025d2593bd9585f6b9a31ff81b4eb91bc92f98f5d)
(br 92
(pk 6 22 0x7fcccb7688cbaebc4a89ebfa049656d25190c9ab15f419e3e25424d2c8894d6f3d9dc45b917f3f)
(br 78
(pk 8 28 0x35628361af5c8b58dceb258a015173ed5fcce6f610e7d8a85c4d0f06d7e1d205f6bf5cc795ec5a985f8f07b36fafee708eb34ee37a87c01f316b4c77867a0f05c181b5d24bdb259a2af941bb58b86bced0785dc966ff27deffe20acca3598164ce8e58ee68534c5ce929241b47822d9915be6bffe7bda830a8b73cb016fb157f00c10b097e0b9fd789c97da7f8e983c60f3d92c2c460f3d821114180b8d471e494108de0db8c453f3daedbc12d635ebe396506d46fb613b07976244eb6961972ee82a27b51cfb21a7c9e3b675cebd956f39fa9ea8e46c43025f9638e2339ef8e4ee76a68ee1e2fc78df65afa211f2c0d1962a9a767caf613a5be27cfc5fbfd4727c3d8e46c431ca89251f8a20b2873ba8a25cd193d2d1f65ef63d9dcf41f07d7)
(pk 9 33 0x1ff7359ac302aa6375c27bb612cddcedfb4f93e26232ad158a8c5a1dd3506b358553629fe2356bed3e960ac53099eaac106f251dbec6e014db361888587cc8db535f7029660569a8d45878a14e089294e7dce0a7ff62bcd9ea12d35111bb436c401b3735f9540525095666fcb4141b98422daf15eec2d86df738e44f3bae84f7b02c8977e391797c05733ae769f37685372f65c8565c8783b82f576f33da7f0c0773a7c16470cbe0188ca7881eba5789dbc7fc9ec524afaf5b25c6e74b30f8aaabd7dd6fd6d2012e4cdb10428d8ff8b30081d9e9b4d7fc4676ca772e9ff0b11494ee0aab0cfb0433e2d8930d67a655a35ec551d927b9d2fd3f02d956692d976975d8422eb93bbecdd3e92a8d8acf11b4e24bf5f5a76489d467554b29ff1da81b7d987631e02e5a0d8a7f8a6670d613d2ff0c2f80936849dcb5613b2e7fe4922986f92997efb69f89f6ff636c576d984c46617b519745aa21379c156aa8f73e43)))))
(br 178
(br 102
(pk 8 22 0x1462682dd49728e3cb9773ab7c771aad1eefe3de21086c3b84354fb3155ee6a50867c1a4fbd19768b65807274b0d084237a0429a98785a29a953e32ed21fac87bdae34786d3a2f5c869e9243f7b2a9343c8f97619dc973de271f91ec5aaaad71fb0a6f916b15f73e3d2ccb2187bbee621826aae77f32a3347a6ed39c534d61fac4ab721a0f1ef69563c9d273d910027ac589084970d8a601cf08878f20499e96023c90ce6b29f5b)
(br 94
(br 101
(pk 8 26 0x245b1aa17a8c806febaec23bbd5bc969f911ba0905f2a329350a24761b7f56f16c8d85daf5e63b2d938b2325b2d16f3cb9fb165152ced76b623138d465da584f49ac42f567b74ce495886810999eb9070b10a6e0ac26c2494fcb2f67f445d77d8c88c32b6cf738b5a6c2020d27ef60ec75093403112cbd1d93f7a4e1ef3ede4bc4d182c1a7683199b3cb27f59cee22e2f446fb06d85ea13f7aa85b5927e077359022cca73af661663eccc58cfe84027b55263d59964c804b59ec27be3)
(br 141
(pk 7 25 0x2586d6d8a3dcf7a9fe37b099d3adf1793f67b0d79c6344e38c381038089f42c69fe32976573a37d8f44c272da33fc1597c4ec57da12e6761af362f098dc643f33b7c929d26bd8077a1a2cec921317b0accf68faa0b59e1397867377)
(pk 9 31 0x225fd17d4965d7611dc687e9658aebc267b62ac6ccf93b87efee5bb33309ed959213dd269fd1dbdbafc644bfb0ccb322fb3aeaf3bbec1b119db4c9a168dae752ce85a5ba31d75f2c89d260ef93d8f77f65739fd3dbb11118584cb196d364a95840951cfd6f00def18e592a73a774783663ffc5ef41c7a94e3962bfe0da3d622c593788a0b964d11b0e0dea2cc3a958adfc20cbd0946f61a3d06224e0b1e915b088c7bf83af96d867776268882f2fd62af5ff96196d8a3b874187edfd38ee4ce72d08fd81b130de832d88d8a2f4ea7e496f9ddee5c2f9d710dc6f4c65213479ed86cda67761adef78b447549f83677cf0258917ddade717387e2fc3167dec70391bae9d01d66b25f2feee378b25ec75c99d462cb4d6d621fb7c881cee4c59be63cc8ed3496765ff181b277d9660f545c8bf1e2cce3703cb178f20bca2305e18d44ec71902245c5ac55325c9d49439e4bf50c32d83ade4d0d8b75df6023259294e9680ebfc20b392fb228ca5cedc71e0e5fac40dbfd846e2f0fd06776fa753f5526bdf3)))
(pk 9 39 0x718641e7fd64efc5ea136167869ef070d761e8688cee93190997d2e22b1f7c4bb44e07115b169cded669f3343f06d552d4aaf2de7a04836aad32c8defee019331e4460befd4a9ff78cbd59e271dadf138a49ef9309868b47a01b0f9c0ec326aab4e67418105bc7fe1e9116fdbb4768bd0676d51ecb80bbf27eb2278a559e65b48c7a65260b61fa9cf9e2ffffde2d13d78229fb8d55f6f5fd7fd26efcb57a8de32025976b3c34862caa935c65f25de8696ee47376cf4bbdacc5f0042c17c4dc0a71ffbb4ce775c98dd7249dd9b4c7b2e2fabccac402bf1e899db84014b35b0b4e131bdd733a0cff24ac4ecef662367b4ddb8605f12fade23318cb9a01b3d62d376ad8047370dc66333a0c0372354b8b7bddab1193be6611a83d1864704bbf24b9a68e7664f222da5cb41ab0cbab58637b3c05262d73fb19eb90d99e97e6f60537aa5499d88ac5a74bb157faf05ad8de5f9edc67c3d9f03d9b15be49015cb99acc327becee322d3dd5899d02c465aa0c6f67b4d26a10997c453e9719f79255910cff62abc1b554b35a943f5bf8f)))
(br 190
(br 160
(br 151
(pk 7 27 0x2e52c351af3a93aee425655f45796a50dca63ab986c3a1d6af3a266ee2b919946af5b0c121f8bfa652678d81cb6e52f3d53e1d6eb7df677d125ae9ea0c69cf515e5f314c25e22fc18aea4c2bba0bb92e47e22cf8746d941fd82f97e1f53e0fca097a1536f8256d25af10fca3062f7712dd63c962f5d22117aa8c1c3b0447d05be8f5fd3e2cde1e91c7)
(pk 9 32 0x11f44a2a3cf5c97d4a373d705ff010d28de88c775d1ce8187eaf568874639fd6454fd4a2199dc65aabc6f678bd7c0795a0dfd92803c546ad4b08e835cce81d466a4ff0ca577510835fd786bc70477b2a7e6690466b8aaa58d595cfd930c6a962198dc6af47a0c669547e440fc3a0806223a39dd466a0a4a19aa1bb488a95483551cb24ae54a4b557728ceea249cf17c8be4b9450a6371cb0cc3ca64732910080dff1ecac53df9a7758094ccb95a92bcf519579871867bbe3554c0ebe451a25e57725a4f101d2ebc727526635062ff95eee37be59e458203d1a580fc70c437ac92a51bd44ba630fd06b4021481aa85c6687eb928c36495f741113990c755c519f271451a88681dc973c61cb92211370df297f6737c45743a0d83b54677a3d770f161143bc57f08e677c98ca41597d0933c090b1786bd2882a29111a97cc68ab9d8e84f9b07ab924cab4e21bd754ee650ecb7319e8c57fb156bc7e7306cb10c3b4a2bbec3a53040e5f8f9f))
(br 172
(pk 8 30 0x57c163600dce7aa70503a57fc4fe63bcdc9242c4b2a3c5ee2a316014de2f3b764c6ddd2d94644f0ea3dc65c5589a2410713206c3c708627f057edf49ab44f0eb8d55951ee202cf7a511ff5fc19f0ffe7f6a5a7e82ca3401d081d747506afc3c969f3b83a2ac37a925728fadeca168341209785e17f3af47914d6f9717e27e757a0f66a59bcbb4afbaa910a19995c725d2d7488350d6506dd41af41e418b208e809139e25c8aea9)
(br 176
(pk 9 30 0x33e89cc746e754fc3bc4de19dd503f398c6e1ce1f887e673bc0f9498c373c5eca5f160edc8c9cc6e33e8d799e5717a2c1638a21d62374fdc65f19a8199522abf7c83060b1302d94a5f2278dc669da1710cae050ea7c93065c83f60f05a7dbee3498e5958e32373bbed2d2fda410ba315c164b21a4e74b4cfd7e5c97a9afa42a4e99aa13a93a3a2a6d3970750bb86bf664a7e452902b7d53278ee2fe7e1e09e24bb103d9cecaf1dcc6c5cb7cbd6fb03ec5420974d86e327f4472676213b0d8328c761f9e7181aec72eb9def9215c6b10251fa34b9dfb417e8d9c4bf141bec9fc0dc68669a4ba627dbbac4df6571c4571aa0b0d41b3ee41135e5f83970faad0ea8d559e0ee38258a59dbe5d72bf3c67d797fbec94337da8c4f0fc9d679790d7ad2d4645574bb1c0860640c3c66cfbd03d9eaa374fa4a65453262490fdf681a0da751388ec789d679ddea8c3572e3415d)
(pk 8 30 0xa317e8936dd3b02bedc68f655c8ec0296aa9fbd7d92471e9dd49f821a3154210defc0ec68f225cd918a562fc4ba4862ff64e35199a3aa9288535f573e44fb42bc1e0545d7718bdeae4ed4613e20dd31e94aa22f16370d6eb4d73421d8b5d3b71cd3515cbb9467744b10886751bc0fb880a0df6cad30ea4c458fe6009657ce8977eaa02b5e1ce3a724804dc59d8defeb1b7658ed30dc3297cd8de33a45676528b648fba4a85deb229cdafa495143310cca8f56fc969dcc4f7fc3f51bed1e3367c09b86529abd4c73a46dff7643f296495c4edca5b0c721a041b3e4919a1dd5dd45a8c89070d5522d163c1))))
(br 102
(pk 8 30 0x3475c1e1b35a88a69f0fce71e52e298aea69c4f5ced73c1ef3dc772fbdf05fd5ad3a2137cade7f81464eb55cd4afbcfe2971eae8e60f4102b8e78112ffd3db750564651a5d07514b9551b7f4be1300c17df2a164a6e66b13c3f96b1143854710c3f2bb9ac4534b7d8b205c6a61caab8b71975468f4117d5a6b3fc640af971a8cba828f8a934ee371d7983ddafb0076251dda9fa51665c0c4eae64c5470d0100d9e6d4872c47dd4bba39aac79ebda581492fb3bb8a2ac5a9b9bb25b48428b65f0f88f75733bbb4b890ce6d1b4a9a2122b2625e466a8e6b14c855ba4d0d9680da9d5678864d4b6f91)
(br 94
(br 214
(pk 7 24 0x4fc0de103af9fd76b332b84fcc46415d03d10374232339d8983c5997bdb9a375ec1bcf2df95d9fce0dfb40dbd9da60b6a442fe974e6d4a5a073d84a5a231bae4beb3a98c70ebf2e98e0dbb39c9c5fcfc0d99a2fe08f7bacf17e7b1fa95640420217151c6dcd2dfd9a5bf75acd4db53d6fbe1f2b88644244027f7144646cbf73444886c4b14d)
(br 172
(pk 4 11 0x19e1b0dc109a19a45db562c4b1d42224d)
(br 222
(pk 8 27 0x2f8d824da3dcdda072f936e2048f1f4379c8b30de981b7b519c65d94655f6581c3602f44615ec458340d96d12cc4e167b236c554f6a00707ec82fb01e68a2be8b77e5f89dba7baab78beb6a032214762f504bab93da947b8a277f76ecfc1ae68f716217334b63aabb4be59bd07a5d46230fa1673f3522e3dcfdbbfd1daae334f647dcddc513695cc473c2a9dc6e352aab8b0f43e7e96335661c1b52a5ca37b05d4c6f3d60117040701d12885807fd6e9ba2fe7e4423567b7caeda9112ea2519ecef512f8313b88df157aa8062c6fe7215221678cd2d59)
(pk 9 27 0x4622d7f7ed22f5286b9526ac52e51019d97edd31ca32cb8f38bf2babc2d518788e4565c5fb920dc58e4e41bb1ef74c552e781a1eee03c369a4b0470dd88f40873fb7fa2a64baa61b25d658bfd31d7e1641b4bafac77abfbaa8089ceffacf6284c3cdaf6933d35cae2e478beb2aa77711665cede54ba024bc109b4cde0b50f5691bc5fce83a989c058e373bfeb3c2b4ac9cd8de7580a0b7595cd699d89ea61b1fd0da589d05caffc0b5f99a2ca211647e9fac798aaa21f58e892b8dc69dc1bb29bf5162ebe17e04c62709cee8bd4eb822fa5c9a2773a89d86c8547f4689c9b11c1ff30d4beb20d71bdb4ecc1d87d4b89d05cdfdc1bb3feaa6e6910935da6da0fd8acf73699ec2dcd5c97ea9a5d4a1c272abd80ff57cb7dff4b3babdc410b9aa52fcec4e1bb799e0191))))
(pk 9 35 0x5d21d2ea2fb3b7a8de227b2e4bc0486c2e439ec4565d7df6286a242fbaee64fced132eb692c659551baf568f43c551aee036f5d232d37a8889cf61a452caf2559f1eb5e23f67321d98b904d28e9af1106d6d2eba95356f5701e0da7eeb9155df652abdc62713c9aab3e4fe887bff55748cbefb451af9641ee34102227b26213ee443cf082ef4fa8c855da522e01b3c58bc17ca9531ad352936ebbd6bcff28d35ff07bedce7339bae6b23637b4dff4bd7ac946ba0d4b915a60d8580a25ff56d157294867b2d0835e774f859bf2dcd17e456f32bb52ec54fcb414d25ffe793f2fc3f56a4ab9ec4f5b488622a6b8f6a7341c2165eafb7f4267665018dc10cb372d5078dd722ccb9ff866f4a27a347a4e11508c8f49b5f69ae426a31e969dbfa1acf9f859510db3448ddcd518b59e045cacaa9dcbe974b192f23b2f590deada4ec3d59510d449dffc5adeafc47b8f))))))
(br 170
(br 102
(br 106
(br 112
(pk 6 22 0x13e5a58685c9dd335ae55e7fbd6e25251fb424ba03bea31de672215f4b2cf51df6020a0155e63d711bb3deb62bed46640b025d3fccfff0ba0492fb3d0f)
(br 196
(pk 6 20 0x593d619ed45eb1fb4ed60ffec0fdaf7dff3fbc53e967af5455df85b3d7d1f82107e8841fae9bc93ee695d3c98965c5037fe8e9d)
(br 92
(pk 6 21 0x27cce05869f4988bb4640a374549b69cb19fec01faa22933589d9c65c7a720a9e3332c975eb69dd884d52f1f6cfbe4101b93edec8a9ac88414c2d3bb2c8a755024f99a4b84f3)
(br 85
(pk 6 11 0xbfbfe02e67605150bdd8b346becb12c0c0c4fb3974de1472b99eddb3eb9df28d43e4eeff134e1e53)
(br 87
(pk 2 1 0x1bfff)
(br 120
(pk 7 21 0x4bc57fdc67b3b3a79a8465825f0d19985f727fded547b737662e9ce747bb2d460e0f5fc465aae46496ba7b1ecbc8fe376b4c2f763daf9d2b32b39bfed3afaaa673fe9271e29bc61a8ffcf465ffcbe26297c669feaf2ea099c51b39db8a125f96a20f3d99fc6e6c25950910f69)
(pk 9 34 0x1de5fe6bf92595548276655d69bb4a5c72d7d0239cb2e9947271dca172581824b415cd1c8aa17c31cc0d112e073e737b1ac6a5267abbe359ed95544959abe6fcf9bfcd5093ba737fe1f51948cddab883fd15924b2ce448773a2dcc57e1e9bfaed18de96658f43c7637d6ae4f7ff0055ea3672fa36a7dc49d3657d27eb41e30f3c67c4a9f05c4ecf5865984fdcde4ad010cf3bd2b9552904892ca05c6f3797fe848daa79edb571297fd67b489202ffe7f97f2c11bf07fa179147b0c4fbb59c45d8c9bf5a3d1470e7da60ad1f76839d8ca12f5abd4754a2a5e6c188b48470568fbd446bf84cbe03546a0effa1726d5e3335ca8c4ee34acec6789c61e05815813b57888be0943fc51537e120b1a949dffc1e37f8f695708553d297a8097f88b656e838c9fe6bd30018bc472c169c0cffa0bd60d773ee320afe1695bb4ff40d274624de903618b3fdc68a99999e0281845c46c2715c10b61bd68488b7d765828d59f11a3e92365856f08e4dbfe5d40d0bb4cec4e3333d5ca128f07b8c9da37bc501aa3167a7b11616993342496beed3fcbad3cebd64be20f71851ffc04bf950bb75be37b0a3da771bd6cea2b937)))))))
(br 141
(pk 8 24 0x1384fb539a8dedbe026d78cb7bb8683810b9e88daf17a91618e70147e2eff9eceef42f1f21f8c89f1f629acce02775c9ec352dbeffed6240221a269e4b51d1c62b0d111042af5c955d8398b4685c47afa8d5ec6d1252f50d2d17dc36b7df21b086fb13d47fe1378bb8ec46f9072fcb388123def28041b2c5a276187b47c67b075c834b1e27b5caf8894697f68f42e7377370125910c21a8d956fffa17314364b1682ee9086e7f79c5ff698d3b06dc98a27a172fa9a755a46cb57fdbe4906d8acab901f5969cece65e0855f8651c433b3387ee37fc5fe744aa331e3a4f5bde271a226f1a1738c79d92f0d72044d0de74594be68f13c3f62abc98a8a172217bd8b)
(br 111
(pk 8 35 0xcfb9be937385b99b4c5e6183f3a2d285cee257d13cdffb28c1338146aca819eba5a684bafbef5a1702e6ffd89cec8853593dee6ca4433ee8e51924ec343c2fe630f4e9b5633968b32db522546ab2f99c922733e0a88a6e64ed88de34c4d913bc507a88dee75373bdefb022428be0a7d17c5ef7b9d62f417c1efc0af0c9d11c5a4a77c82c56989d44a469cda605dcef7afab20425a7375e55becb3724eb7dea5a8d446c53b0b1d8d7adcd0b8384cb15f2b57f36461bee893bcfe428d5118dc8aa6a7a1759399693a9bc43daf4241ea99dcce05d86e751df6379ed0b843ab0de1ac551e7477c573ff0ebd51f805d7c1cf61ae97bc86b691b22262d5b88ce9a0f1365383f09aa70b93140dff8f)
(pk 9 38 0x148597d9446c69c0dba0ac72ca84ae810865b46dab7c5787b15eaa988d9e890561ae7ff84e5934ff569cd8a5f8f39dc9620a4a6b3cdcfc60b57a5393117b1b73df4ffb99b85f0205c787a25f22f69d7f09c2e42e51cb7a2f8a6279e93b0c5fa216bb92e0854c37a5ffc5a5902ef788def9cf5e7bd48bc5f36286c13ffe02c79cf8c9adf5683dec1be4c5946c8b5c8c910c491b02c298b515d3ac570404b24325e9ac459a3f362ce8217a9e1cb69d1eb951a8948430d93788e65d02a8b0c6e82e206ac1388c6ed340d4f5c9e80ad3bd9fe494ba3094ec5e9d6fabd046f55b8fd80bbbe2277c6e77979b08e4562f3febc8850baa6053be6b163614d536124ac4bbc6bfbee743f05d5ab608174b163866194cff1bda6325261fa88cec669cdb4eb937e8aac4fc5b562a3c881ac92e77cf357a3d2cef9e5f22514135ef9c41eb2d31681ad89632c1e6b71f30425258c169a12135fd4411b1ab1693b47339343f03e8d1eaf167a51a3d62f61a3b07a3699d7d020177b8adad5))))
(br 174
(br 152
(pk 5 20 0x2cf314c79347f8652a2ee5566b1b629acb2085ba81a8e98abcee92b891b2669d)
(br 106
(br 160
(pk 7 26 0x14966efe8ca4a05eb1bd0cc669ac1b1173402530892c04ec1be7286335cd2f00c788aa47fafc223f28f8e0fd4742ebfa4bcd095133947377d92e3ce79d23c69fe42e3f456518fce95812ad4b9a6498f2d332ad23a0643276de0b6529266075fb9d5556b7ef81c47e5a56ab7ac0a3785afe0fa39d9334337358eb794f1)
(br 46
(pk 8 36 0x19dc6299e84c1d94be9f179df44358e32ad1aa1706d3a22cb62ae4ec77ab4f52ea855f1d1279459ee7f6b780ee662cb9f115d80e18c913e894adec70d3d62a361de488d465f7194a883f1398ad4501a20196738187f2fab58ee285f4e1a717a33e292c3628f3fb14d5ae4dc47b3e89eab435469d3b62b893855e1a294a53b14520485139d873cd0ec7f44391b0407961e0fc26c50d011ad498c99bb5ce4da128f69b8bfcb93b55739ceace73a74bae52a173b9e50693c0775cc64f4546aa3719148d925f652aa8f3a714532563f021bf1b3)
(pk 9 39 0x7a525f97ee750b9ef8d4468abfa3222c71ee78a49e8fb8dba17648b76540dd28fd13f84f01ede888deb295c84d46e2e685da65f0539b7c5376b4d8a07ca9f29378063c17dc86ce75a5683b3d935469810b0e781b2b3d4204a40b441b55af026ad9d7329768d47f40d1e0233f66540c3cff19f3a03cef3a3c6711d5b2dea7309bb28ce7c65f24a8e51529f5b9d9fe4e3d0d64fcf2bc685aa9f72ce64e0db1dc4bf2061e7fc33039ea8abced5422051af34b398b39a91bf47a103a5b160650e38682ca40c10e45e3783dbc06f3f2cd5fd24aad8a7f814bf37e89c7ec1b09e7f27dd8e716047f85c334781d8b03288cd3b6723c4902cf111bccf3f9bf4413c8f5c266fafedc96e6d60111511be0e1861fd8fe67873b47f3199942058a1a7a3f097957dc56eab212268f39cb7ab0e9f2acadcaaf47b9891f1c96b571a3552563f0068eec9d4b35bfaf4330fb2a5622762f72a51fa5ceaf0fc5871a8cef5b936e629cafa4e763b29d38b0303c143319a63d0853b35c4a51bb3)))
(br 92
(pk 7 23 0x89eb3e64b3751aa86feb0999689e9570c21a625e4aa54c26431ba5a065fb9b7e7edcb319bef3afda107cc2386b4dda5e53e7bc6922fc3c1aee0b4d086aab3099fe96d36fbb49a0f01fb04308766cefb1bb1cf41e81934bf7bc9882e0dda7641f320c370c75c865967b9a7685f38b2bf3d2cfde74c489ced86a2063c22c0c6d2b69af)
(br 160
(pk 4 6 0x1071c2c1fce0722a3933)
(br 101
(pk 5 10 0xbe17032f213debde522191e2dd7023222d31bc8198ebf11f7b98b7e53e94d)
(br 104
(pk 8 23 0xab4e89b9f426dc9f637bcbe272de892fecab7ad32880f6e822362bed46ad92a3ef8eeff0fea21676277cacc05340e057d2753369c1b3fcee6efb54d92273b5102f13eee4d67da8b0d033b5bd941c7b2d67da1d366769ece8bf4626bc4ebaf9e8d84467877a859d89cbe64cb410125d990cb37dedf2291b0581f0caf770de7c7207b90952671ed02d357c4607a2f528bbb138e91a87825ca0fae77995635d9a9)
(br 66
(pk 7 27 0x96ed3d4ff1289bc35063d02670bf21c785ec3b927c46ac2214f891588d250a6be0273b96991b0bcf086645fe38e756b96f80b9afb27d4c16394dbecfba0d1b4bf1b48c98c44a1b74a48db124cc5ff38210a7256364ea36b87ecc962aafc7aad4608d5cf8cae417b3c380b9a46c92137d97f04f54b1bf0d61b1b413bd9f4a6aa6c5517)
(pk 9 32 0x135196e162303d181139dd8a44d108bd2bfec46cb3894ae08eb9d33a446499b9c09991e888cbf12e9698598661cf85ba544b9aa537d93f5634df60216e693373ceb9924e9b94790f3c81bef24e9b4844a7c6588c721a2707510a67f5cb3d46023d4cdd2fb08d584c14e24873aa1048c39d2be891f72f208e4915ba54466f1262b97da3c671b13f1232bf0721f1cb7ec6f957bc960d8e20b7b2df66769d0cc8fb97ea1ed10d5604b9a73e38ca363b57ea433dd78959a07cd65a8bcde58e83508dfcc3a4de77f359a07dbaa163a3e16e690a495189673868313a89124de84def2254bec8dc1044584c7292b4c1d4274e390da00bed8c61f74cb72ac77384d1e6d274bef252187d2139594aa859bf2d428d93a09c499a4add394b7ed60db1b2f2f7d9a693a1932f0c0a274fa8892e4d543319a46f886fbbdcc139fd813e36667b583661acdcdc57f51858ce04230464f6acc98f29f43))))))))
(br 190
(br 62
(br 141
(pk 7 23 0x4f4ec77d1b293586a23f9dd3efb568881e02e32f0d9f8c96a37adeefdeb650097a2d26f50697836253e44af8a6ccec7b8664be709123bd1ba202e3b32c351023d13e21e93308d13be29fb98070cb90e4f)
(br 111
(pk 6 16 0x37dea169b56fb02957ff5c8431f97e06c1e34783cad42e4526a745fc4c309ad41ff27b89796bf613edc7fb3)
(pk 9 28 0x1678c0b0c448a6708dca24598cd35caf9dcba3fbec0e111bf2cb0d441cddff17c1115176ec213dc47aab3716b72eb0c7a1ced067e1df8e7437818143f2aceeb94d20fd9c6e2b502f89254de603afe55a6bedc71b0fc32fbc9d9de278102227cedcb8c9213cbe13248bda73bbe55646cb3c41b02bb7568eeb95b9cf8bec0a417f9c534e24d3be1d880e9a928156ed3aa62781f113fe0610c4f1f82401b8a060d99e2440c6ef95f4777f618332c8be44b901ab40915676ca2f1927e6ffdc5bd0ce382fb37dc5dd1246c3f4c41bcff6a04f3716f939d6b084df6671fc3f3fd07fe7fcee58e526ab57d40c3f33afecc160238eac3f733b1de9db55c85bed94047021dea2213412fb7a0b2f2d427c413ff9c6b6cc368c01e361338d55a3fbd586d37dc78abb3059020350ade4cd2b0dd345b0b2bd4348f236ab4ad95e80bbb0bdff7341b1b5cb256f1c437b9613db338f5dc647dda70267e4947887fdc19598a57c09df7e1dcfc88ef3d518cc48be7f17c3638e51bfd83572ee1317219a302ab5689edf69c4506775d0f)))
(br 54
(br 52
(pk 5 22 0x773bf1b80e06a173ae42685c96ce8f16497dbb4b569ecd3553087ff295b814bf)
(br 98
(pk 8 27 0x1bbe5e83af0f9db0b8ad44b5319758613551fd04ee961a4533805aaf10d3ec0bd651bdeb8b80b0346015f24a36c9b8dc08bd3f29b4ef37c492f38639fdc93f5cbb029dc7f0eef4efeecc83f43045ee4829ae5250297f2594ddbc6cc3496ed8d806e73b88d920b92d6677c338cee3b96ba3b85e14c098ebd25833a49124361f83f8f0360bd5da84a8c22f4437394acc9227ae58e3f87e8f9f)
(br 141
(pk 7 22 0x27af82d65ceca0b964b77319cd024b3be1827449fafc1c96ec7a4b17aa8b7ad8e777a83d6cfd2d151b97e77b4dc56765931b0d5a020f660b0d56972f5441cbfa33385fb90be338cfa06095725aa4c46b37106e51eaf8f438cef5d119dd9453f864b4e80fafd3e457cb26ad7892cb8f)
(pk 9 29 0x4b00b1c5e0eca7ad7c77c48493d5a71f938cb4100ff1585b1b31ab4b57cb4c5f46715bdc80325fee5fdbead09fd9721b9f93a0a1dafc7e0b01111fd8e0ee34b8f2fe5ca75f632055af944a3c3f12c7ece048bea605dcb089e5fa3d144ec4aa6cfbbec5e770312d723797e05bf8a65fd735e1fb7da763bec263fab51e325fcbece2cae60ffc6332cb2c92ca3af16f92bcfe57ae60c5cc12f8cef97e4909ff657e989d2e57c5f13fe652c8fe057439c323e5f09f461c5cd1d69f2b78f05f19b8d39646f02ffc32ace5a2d954c3f7dffd7f1de3d7a2b537db4e048de3332f20e233bca505445eaf59db88805c8ac7b1c0ac2818a6348afb1fd7e4bf95693bbe2bd65f7722898791c696af9186a252a30ff2979140a76c77fc9e41e300a4fe33e25858dd8e32223f9254b8354ebc1b22addc5dc30e3d05441af46c89e963337ad6f1fb4e2f07e0aad114945351ae5097ca75f6e2292fd2c0a92b7c928f714ea2d5))))
(br 186
(pk 0 0 0x0)
(br 78
(br 234
(pk 8 28 0x1ddff73478f79d565aafe5f9de22d18c88b1d6f0cb86173fea7abb09f72e32f8342f16b23d489be5f04e7652fd12c30205978880d11873e2bc5c1513b9fe4ff18c96e4f61378f4341df6e6efc0e1bcef53d6e4f55a8de6dedf0982cbdd72bdf73eca379d9dc3c164263e0484a9f88be5ff28d65be2f1bcb506e527e889b7aaf805442d25f601b93b03e19dfb46360497edf5b8643c851c8100e184c6aa2c201821aba2756e02fb2d4851c89ee305c7aeaad44345e733761907d4e6b21eb058eab07f32cbaf94f5b93d0981f75f83)
(br 176
(pk 5 17 0xcb041d1f27d4784aa31969b24ecc75d39c1945c5b9d444541bd)
(br 117
(pk 6 19 0x89079353a77209b97e5a891ece61fa82105afd725938d45040572b746c32f58e278130fab)
(br 206
(pk 8 30 0xe32dc5a595fff3bb2a0915d727b18172a070a76213aeed72773bcb775ffb814eb5738e302031df0403d3663b07b3425059a84c778403447741c3146a2820426b35848cd39f0ffac40f5767df93132b108c97ced864331b0b9dcdc732b4d8e234ac644fb3ee6915885e86a827ac2341b9dcbe976657869e8b05bfacc46f0958eefd86c3725f967ccef2ccd93fe61c546ee65ff91ee993f0401b1c658557922327e89783bffecd598fe17afb8d46455c6044616450d00d1ed)
(br 52
(pk 8 24 0x274af39d97bf059e746a2828ac34a35fae4e66c88b7f25ffec4e37725a3d92e6378685b38cec7d3accc108eeb302401b3b3459cb5f319662607dcb0cb37a33d13bf825f9da4516fe759c7b29db0c3faea8a09dc51ac83125b23fa12bfb0c6ca88dee33b8bf98bab7b191fa738cffb9b19281e3b799df9467766c35e73218c692578cafcd38fea3636e724a5bee3cb3531029a09a31cbb32cfb4159da1083ebd458496263703fef7c49812c8e492055fc188de2f3b3bf3b3229ebd6be97e1ad399cffb71d9150787516538d756f1185966f45a83dcc2f7cc7be9cc2d14031c67f5b83c8a43012c8eef0dab)
(pk 9 28 0x4cc4198125ec700ca34cccb0476ba024585ecfb667fe561cd8de07dd74636791c8f6f21630663276164db34ad91cde5855a6b95783ce7736c92cc92ac486c914d0cd1b40fafa677f4de46404b9bab2f25c8dd46b342f04973a629bb592fe87fff510259ac3638d27ede1660fffbae833963726809ab0cb25b322ae56f119fd0b5bc46f52293cbc7737804265e77c02ce0bd0443558ded303fcf0c76cc979c8fa21a8d167ff5f44f1dc692d141646a33e0cb9d2682ffa6603ae9d915ea82b515ed0fae4f9bc0f23c7289db0cee27ae7b7bf0eb84faf190255e39363d19b9231ca9f3b9d7df20ceb9ecc7a37812c9652f11bd447ddb0ceef511b2b2547b56f00a311601f8a70cb3a63b34cfaa202eb935cc3f47b2499adeab10c0639d2c4601810b76bfec34159ab7812a2774fb7901fff1a9892ecd07bf41993572933b99c6f46267d19c65bc91497d70582483fd00f6843b78efa6419f04d92eddf25bd38addfe3a881fce77e371b))))))
(br 141
(pk 7 22 0x9a268a75e76f595f62045e19d3b7caa77af86bff005e93c599f2bfed86771de05c89337ab9c9302f59464347a897393c37517ab993eadecb843bbdb302e4cef865186954bcd4c35a8378fbae5fac82dd97f421f6fa7d85ccee5fdda8ffcb35113e26184744de61845f6f4c61a0259b9)
(br 111
(pk 6 15 0x5582c5e7a0bc8b4f5e9a22fdae4236e0f7d4bc36c46fa6afcdfb13bd12f5ea2326213614944fe222b5925abdc7fe0122c161d465f412c4471b09835af5c817fe67b3)
(br 173
(pk 0 0 0x0)
(br 183
(pk 2 2 0x2ea0cb)
(br 177
(pk 6 22 0x8317b8f355b9da6b93b737f465be3f99d55a720e171ae556b731936cc080e3be64db35caad7cb703f1c32dc4cf4bf)
(br 156
(pk 9 25 0x76c3419eb3b41f1611dc11168c165354cce719f82d8465467261dbae56661265aaa120533b7c090862d45e4a5ca5a0d8c4514d853485dbe27abcff318fe83ff89a6f0b3797c118d7cbac369838bf954659aefc08be642f80f8883327bfa04a4aed909f62999c564777f529f9506f16024cdf613d8cb257df45d3205779062681670e3622f05a6a8d6ecaef636084ef2c55858d78bed8d8efaf58ae4229a4be54ce714dcfdce13d0bb7d093fcb9e25f02aaffe6e41adc6f131c72c8ac02ca4b76df2592e36c180935309bc9e1bdc6b27fce55ff2791b14ebc37117ac5309a369bf2c76cf45c719fefb3b5b83b7dcc9e69ebc2629966ccc71975ce777322bed467a4ff9008df5496e91d9aacccee82132eae56a1a9071f1640b9c97dfa8b8de139295e4b7f816fa059bd06be80bfe58a4b2f1b23e008716cc416252660b37b9d94109da6dfc3bc0feb03eeb9336509a2406efcb1a33b2f2823920c9570f9dfb3a7e32bf)
(pk 7 22 0x41dbae47235552298dbe5ab9c0283863789706ee5f236acbfe61986f5aaa5b7c6fc9281718700cec72831bc678a8c58bc5d01a226e138a5b0c1c05ff0096a37e12a8d66b9c72eb8de77df8e2aa2e24c3d347c372f2be8b0e5)))))))))))
(br 78
(br 214
(br 117
(pk 6 21 0x23d860d98f271c8bcc610e8a74af19965916e46f62edc96f8641f51de523cc4b5de723c4c6e5f3d13cab0f)
(br 145
(pk 8 26 0xbee37a96a6323eba1330782e747815db83c2661d7d4227e1de8b13b73a672c5d03e581f567a8f63142ef6a0769c4b0ec6a99875e6fe12e51ee6ef295655925055093d727783d2cdc6d7d4726db0b297cd6ed1e615d27e4e47deadd863767b31684be738dde821d6465da73829ff193324b2b0deb611ba243f26b7d1eb702b9cf41e322d2ce48c62e8cb9c5e7bb61ce4d3303bd74e3bda9a7c26d927d39aac3f248156e8f6303cbc0e6e1bf7ab139ce7ab5d0dfd09a707f07281e23d98c78b81af39da844e2f287d5864cf43f26aac0b922d3283f0e5f412e83c644eb7b9ab346166a5b75976d6f93266378fe5f3b1383ddf97464b2467688cbeb71926d1)
(pk 9 27 0x1c56633b07b996a36ffbcfc61b32fae5bbf27312b4e4d3bceeb7519d8d5720f01984a1d2fbf20dbd666e774b25cf93f0f0df3f7b31fd4df93f8be2e9cc56d87dc455a85fb31ca08ef6c6e1c5babcf73f4552c6f29c5ac24c54fd8cc36f2cf988a773dc32f01ff69657db96aa99da08398d879461d7b9f68c2f724998031161230e5643a6cc47984672b9063af82b7db30e125b8983c41b95f3bf7af38c8e7e6c20f107989e0f09d7985e8c986f607bb8c6462fbd4f6125e39aff680e45b6b3617a9ec6e32e70dd7cf584bb42617e19bf7c23324f499bbf65df5195fda45a2769eb465a7685b867a378f57cf6a276238f0c246ab62aa66f1dcdfa127fb9c4f07578e63fa7e27b9d5694fbec354e4d1f2dce4db5a81ecd2c6db0b24b52c8df90a32e74277c738e070f26d1e76a35d)))
(br 206
(br 106
(pk 8 24 0x7d45c60e2cedf647ff41332e76997244220a5bc451f37c06f6006af16632f37c1b7d93caf01ed23c3ce3c23dbfc61021b2c8fe3817cd6e021a8484da63905bb1ee3cdfa2c7613fc0b86008700c979461f04bfb84c9b1973585ba59a5e6985e18881f1c51d58088e22b8d3efb02dc835ede80be605941b734e71a0539d5bec47d2f4d26c376df1d9bc7f0f79a1704fb0173d139a5db99384b70de358af627d4b5b915d)
(br 82
(pk 8 30 0x1247a2fd99240a2f69a7d8dcd1791f3e22be62369b24ba3dc2a3dc5d86597f5eab0f45ade4b5d0bad376b1e8ddaace7f6c94f804f4fe450f418f4b43fd10fe3bccbdf23c471147f28cf5a6237c8ff5e2d0ff4423a172e8fc5d2757dfe47bd83d961177c966ce714f5e5d7d84751deb6110cf68322b3e4f0083bec5a7dd12eb09bc05d79336151c4316cb7c87e7afe81f1fcf627a8aaf0c06cbb5e2d1197d4415914f5f61facd7ad854710cff7685d39baf0f7703608ef41c0dc7b0cbb720517962d845e0fcc672ce5cf83fbf9257a5f9942b17e2659e3d7c1)
(br 202
(pk 8 25 0x69c8725e6e9617c15105e01a0d9f37380ff34df27d08ec741a5912cc4c51e688dfca3c201244f61a132320873bf7325acc1c12c761c31cedfa3d8545860e131b39d73d9a51969cf4ca23d86e739683665ecad3076159a51236364147acd0426f1876ff1c165b3e5bf30810f03f87e2803cc027b8f57b14338b0f0df8d04acc160e0f61322563f2ce75632c69acc86023ba6b0e39465aba17b1cee2211735d4154d84b3ab3148c1c61fd34f966e1a891e831784decb35311631e5b16c8086091f58e392295b9a5c97d44f677bfb8cc78b5ce09d9bfd00689ec5a23ed)
(pk 8 29 0x69bec3f4f56b701ebccf85dd3ef81f1e0788692e4be4b7377696602ed9633977989f07b9a0dbb46e378b49677f36d48602df2622cab4f9dbb56296e6b9ebc34e5f61a09dd3ee6e3a0c8a16434b648434957a8bb6a9a3e71d7fca86e4fd785e9a7f89b965b8ca4f084d6713cff098c945f7cde415bad49f490bc962cf488f74c419f51fb034e4440e9b3fda65d51a31be9afb7b2fe837269a7d7e259fdbea3ed082a2b33394d85925daf58b1b1ba8debe636b662becc2d9446df2f847278145de673a2c32ce092404d5a8e61a59fc16ab7349223029ff6e61e997e0441a2e5d228cd78fe7be684925f602a2364cec57acbeb77184d56279eb958316ce84b25cf96e8fb3315ed8e5cf691ece1763c3c8f4d27c9e4357f2a3f))))
(br 176
(pk 3 5 0xfac5e0d8f45cc5db)
(pk 9 34 0x4eae92cbbff55837aeed9ff3990fb4db271b6ba1f8969defd4325230b71b611ff8f18d7d852c07c4c2fbd88e6ddc82f1b17f9c6fdbae9ceeea327c2fdbc70fe0efa363f377e32e96558cb5b80649a3e6fcd33511f738b7480635638bd64632e9182fd46f13b0811979817ce8c6f09a7ceec3da39c580628c5ae8ce4e772d36e59fe27a171abfe2d6555ae4ec6f00d6e0bdf3bb1c7f5d0997dda2f7aa7d843ff73255601db084ff93a1659748ec2d9c72dd3bd1f6f8bd876c0bffbedbd91f0763b080fdfcf9ed537af98db27b1ee60841f518cbc7adb87638de0bd32583bb3289b097416ee7bfee73073b81f3bc250bedc32fc0c81db17b7c01db4be2b2f84c961cee7f88c6e4163051cb61479ec2637edaeabdbe77d35f45d4b611bceed389deb5f45ef571a0c8a1e3d9d97cee824d8062f7aa85cd6a47a5b4cef863b9681eb22e97e6b1c99c1e2fe8cee37aacb70e73df0982117b0d04137b0c31f556395d174383c8adf0997c1b3bf82019ec5fb673b8c1c26df042778dc51837cd7ceec3412d163ff46079677ed46cf51ce0f5d169ce65945e2ce7862c938c3e7070bc9d8f3e1ffcef6c22f8bc4ec2c7343c6d0717))))
(br 194
(pk 0 0 0x0)
(br 70
(br 198
(br 161
(pk 6 21 0x146c9db0b11aa6d33b19569542eacdbb930b7f999ebeff9dcffcfac4cf42ec20347cbe5d7a9d88c676c5feb86fbe61220bf0e98e5dfb9d252799effad4c21383)
(pk 9 31 0x22e2a302f898c64de5940566a8dd71bc464f008e40fbafce7fce76575c9eba31ba47267ae8cfc31fdebce762f0e0bd9e07f0dc6b9552f98c04cfa3d3003124f636f502e2f23603002f50f8683df8ba824e125e245ceb201578bcb21092522b5f8bae3858772026318f75546f62b297e25e1f7e0705ca3765c9df180f88ae59decf018c3167626e8c8ac6dffe712cef209ce797e7605d092267bfe679cfaca300c127003eb8d5cccbf1ca8dce165e01058d65f10d4edccd549983b889c46ca5dc21743aabd4462f13806c2df28e5e98446316be02e58161a08962cbcb52e80337b7c01b5aced8ba2eb8efb0aabedff5fcce3f96403ab043c34130cde6b3b41a8c05ce1afa907fe272ed892c0fbcc9990a77825a89d8a763b0e593d7297eb11dd866f33c8c27af81eac37b919f0708370fc42f71a39f1632d1b57f6f9dcbe826b2e99c0331b8c976eaf2d175c696455fdea5f13a09d82dea2319616997906aa0dc55316ac44c7388bece7e22b5c62cd65f6fed9d8deeb89d653e130ec04ce225f9ae3e3731e19861c164f3feee71b961ed))
(br 106
(pk 9 25 0x104054579f92a32f9055459fe35cb3b0d7052c68d6972508dbe884a2c2ad3fc8a82bf06fe59adfd42e07c65d7495ced30215e2e8b18636b3da7cbe1ae08b30a3ecaad3ba38a6fb8f88c53709b24772c96e72505b1b8ffca2c2848fee21aff808d4cb2632d33bd0b84a76e70e3bd3eaa7fbedc4652fb46ff1add3eaad33db899c7f7db24ffab02cdd5a9f1181ebc51df51dba171fc7bc2f58d52cff279942c0fc566bae050d55358fe338932c73056e5b99e1c08de3de124dce1284dc596880f3fda1dffd6300afce2020eef0c9673ffda72295ea32f2be120261d11fc036eab2bf8cfff11090ead3d8cd5fdc66b71052b5957e56bed2c45ca34b2785379b679146e55b2b0edcc420a4fffc27a7d09f2c27f187f5baab8d2c4732845dac9f61c2e6183be07579546fc64c6e76216e96a9b5f7a2dc5868a3ca772da73db092d47f67de98fe11f934cdce49e78de494588d6eb91fdbe49d11dc1610239a5bed6eb957a66df65738384d86357f72d5d2c2c60472325e7915d)
(br 104
(pk 8 28 0x652e85eb911f960331bc0e05455b86aa2c33cbff87ff5b0873b7c31bcc673af03b2af9b6728771845c646a2f373fcc6042f9bdc8e3112d5072d7584e2ee613bd598602e6832e867f32bfeed55f638aac3bfeb903af80b9bcecb7e6e9611744b7f0386f2dcc37ff804e7945fc40fa77c9cd6afb55a3b33fedf00dc6632f80a88fec2b9d333c1602d646732e86e07dbe9296aab9e167a232fbd9c467afe848feb17d98c2cdcf4cb2ced46f5db934df613dab3eee67ce671511fc08dead0feb32ce8c5f0b30fbdaf376c4617bf23b9dfd8b3ddaa495fe39810bdf155eaf23d076f81f615131ab5570d3e7b308588cf435460ed301b9ed)
(br 113
(pk 5 19 0x30d47fb96f46e85d07623d0ba2636109814d655a33fc7f41679edc65d)
(br 98
(pk 8 28 0x179ba8ca64cd5547c2ca2367afe76e70b0a6046755a8e89667205cb5fd57892400d7d98e47f55636bf105a73fcce936192ddcbe4520d10dc2e7cbfd98b494d8d853a31ff9861cb7197d447faf02d754555deab3d28f1d3156c27751698fe6e225fb3cc8af37554fdc844374b03677c230705c6765f97f98bbce848bba75e3fa8e6f96920856133d20a8914f56043546482a2630219e0dce485e13678cb0cba2369a89d9314bfb09980f138e9b998cecd35f65072bde6c09653181f010d05613248de88a3beceb32be7c57ed68c22a3fb1eb4cc806e7b4018fecf09b4d09419e97e32fb1cd7e3739e4a7ee5b5557b)
(pk 8 26 0x10b0ca5a7dcdf35e4bd30a66685d71b37cae545a6dfc52bdfe25e1a172f807c62f998d0b9ce26057d9ce089bb9b33b1366ff305f11be7cb9d315ef48c37a27dabd042f84e58b193fd668cd358fe85ffe5d16d893e5f16a884d4725f12e805e92f4cff39cfe2d32509b7a0eb959bed0b817ff766b1eb4d7c1bc6c2113b338b48ff44c37f80f682113e372eac42dcffe47ddce219fed371a8e223e5c767c4e37269edca1faa0868cdf495c4431f3c5a7b125cf9cc892dace36e298e22ea9cc3133821bf81bc3f319a7fb4df6bf8e4341bf3e2c6c365f73e1335afcaaf67fc9f22a39747b7f9ad9e67ab))))))
(pk 9 27 0x897e2785f8fc17017618b44f3dd89d75897da60e525d22a8dc6a99314f9625acf8f01f728f419ddc682169fc02e0ed871298bbfe547e5f965620fd14165ac36e2e8581219cc771e73e323edc6b7fb151b07b2cb0c6fd7013cc86a2e05c10a4a227c3f9e58efd585cfd93d1e03da05addeb09d88453ed365295b4f311b0b3d0bbb41be2017ed1060223cc0356e3c6c50fce6e21e55b9addc5049f3f1f66e14a8c3d64d6131647f8f17cb4270227e8f0d9e27176d687eb277629ac1b0989e89160e495f676c53fcce1f814f786619ee7c47fdae40a5fa25df8fe0d8049eba5cc1ff96ecf5ca7c821da6ca8a9f295fd29d0969b156e2d1e411339914149f2307973c611a307e1599ec90983c99b8c4d8bc588cc272d333e3c499af3d04b506d6e8fa37b34c6782be148b17839720ff9a5399e7305a623df323889933f89467197b0838ffda0f66e3f388dffbb240b97e17b180ace8f5906e6b5cc11189da6452c987561bcca3ce3ed1add8113f824981519330ce49862c0ac7e7335a7e5fc7d8a47bb28ffe0747ad4275c8158b4161b09de7bcf5ddb)))))))
(br 178
(br 102
(br 145
(pk 7 27 0xcac536cb23347ad6893143ba5462cd88e2f58d936f57bf293459daed8476b6378979572f4669ad4752815ceb7bbf7bc9a590e3ded58e98075c9345bb5ea2f7a32bda3678dd8548f41dda6a07f303629b89de96c2fb9311e29c99437ac1dc46a4e2f93c7aad990ce4e2c8b6f8d4645e232904e1ebe0e73e9a24b407731667c3)
(br 160
(pk 7 25 0x1baabdb23c56b5a7dc697db4b7bffaa9953224786ba85faa3f01c45aceaa554d6c9653c40dffd6225a9fb6ebadeefdff51836c6d72ab1b91b58ce8cd1aa583dc6673db3cca8076fdbe1f9312db6c1db5558a60da751f70883ccfa300d2d3e5bfb0d3ff4217da5bfeb106cb41687e76ca1b463726285d72ecb6c292dfb7fc1b6d53a0e224300396aa2d379113ab8bfea54e81347)
(br 120
(pk 9 30 0x3b45fdb0e16f57f5846f678723d059c8f6bca7e473b6ec48de717fc4f7184fa3e7359b71ec2efda6340f263d277317f739136ffb4d68ab4e5cedbb207e66d995b16cf4891ead46f179db0999728c651e931bdbee3131136fd7cdc53e3454d38286e98943a51cf6e7430dbc60c41da71bbfc62ed8ddad4719f1ff227aa99e8fad1b74ae65e7196fe3c4ec33bda9cfece3df07873a58f973b81ff9fcdf265434e70902ab5bed6db7d83d8b723e55b4710dcc7fbb9affe528cea56f8bc2ceef9fe86afe2d83dff3bb7df312ea2d846f4f9e0f6fa6bd86e3bfa3b59d5b617ceeaf1a271373d861b3c4d35b7fdd956d28a33b3bda65f58ac188e5ff7b53d85ce5a83934fe8d19ef64eed715210c456db26bfe6b266f5ba526d4210131528f280676f7e278efe9545dfddd204bb2769172de7877e4de7812f7cc075b12d977c3892243e8476a5cff4b24943a9bedff086774be629a8e73095c60b1af3d6c3452ea1bbb97c8f978938a683c4daf2d)
(br 152
(pk 6 23 0xcf31b9dd5e5f13bec44bd89d530431ead4b0945f54c3af3b97d47717d99519affcf93eb697cf)
(pk 9 29 0xcf0fcefc47146da8cec22e352e6eb9cec893a26629536717b4d2ebf12278670d2fed8caa6c37bd5eeca7d2e2fffca62d86bde2f518c87b132e8ab0c1e75b117ce235da0b977bc6497cf13f286727c380616a12d9c5dd620b22f4cff7a864f8f7b53423cc9f2b5f22f5fcce771950adfd28c8889e1f99c92215c56d803b7fb52927f3c0843c5fc39ef5fdf2dfb2b3fb65e93f43e26c556f30d1e3472d35ca5924c561d89437c8bfc4c3df0897cfb8d46295bea13bbd5bf236130737d7d46e3ed079c5d8b1e83e133f9d513a76b7fb67773588855a6cf733bd50ce363c96b94d086a558a5fdf0b95e221ad3aac6f7fcb619f8d2e3561056bfb7d4619cf0997c05110d7197cb6b97aab1bf6dac25fe5e8dea7a4dcd559ea37ffec2ff12d8ddff76b984d2e931bc349c5b3341a73ebf9d5f633c7d52fbe5a750f947ff2da5c6e7771bd7302d4662a159f3fcc52f878be27eaa15fe912b608bbb42eff89e6b1b8bfcc21f18c5d3b7e3343665ca3552f993b95477464d9ddff47d6e79a609f3ff6750298a761affd1946669fe7771b9ce82d9e5b4d7b)))))
(br 174
(br 152
(pk 7 25 0x899f16e3860ea30172af50d22729d4eb97c1fb4055b06ca3b0f74738976bb82c046534cf31938f2143cdde7751c1b2cb4dbc805122d8b33fb276e9986eca8e6550cd923355f3e735647f06e4a734fc98b6590f05a9)
(br 143
(pk 8 27 0x1e437b42cd53a2902f526cb98fb2a0debde10ccf16f7d0817121c754490adb46f15f1232edd32e42cdb4998126a84a10f3343238247917b1bdb5083c65430fe39baab694313da64d5c8146f17b7d5e7bda652acb15133b3e679940f30a6324e2dab2feb3c21f653ee7358a6891bd06277a8f28fadf8e0a5d5e82c8d7b1e4d9ace3da37b4c02590e01271671c1a59325293dcedfa4c47c8fb90bf296d0e29770dcb7e04b54558eabce34ef275a6ca3ad51784cc6e900a66e703625228d43386c68b686dfdc53deef09d04f3cb2dab22c1b8d03e5322ca3cfe5c80c181281f5285dd9885f7467d286c4f1cf924c5cd1bb74790379eb7a0c4f3bd3ac645399df2c3244a1b0e05895da345ce3ac96f3bd9e4d326783b4de81cb33e679fc5cf3775b)
(br 169
(pk 5 13 0x1421b33c59c5e947f63fa745b3b3250ceee6aa0223)
(br 137
(pk 7 28 0xab7a5e17e1bed5e7547afe9d2fc279efb3e2c51d83acc9a757db152fb5eab347ada0d8dfa8414e2cec8959412b190a2f05fbdc5baed1a3b0b522742c7f0fa627d662cde3deed6f69b3f1c9f557d836cf3a8376c6f47b4dc4ee8d0657a7dc5f68f7ab1c3c6387c27be4cd3327123)
(br 179
(pk 9 33 0x77d9cea68c9db1f775dca8c5629ade094f404656f5b55307a7e942506c64ec7f5b9add7498058d9da3e6b2dbb5476659b0dda325b61f9d294efc26378fb84327c09636df9d277ae392cf09e9cee41e4f02c36a38e5727a0f4f98ac036e28f51d2aa67a5fa6745c18b3a4db6d9bb4f41e62cf8c56a2e53316ac6493ccd892cd8da43ec2ea0c8e9b3b1b4d606e1989de2378bc0694ed2d8de6bc930fa56d201335d730f899c7c4e86f08215876d3dc8e5ae516d9d449e94d43009e44d521f83927695561fa3c5371db53545d70fd9bae931fb83c4316db3334de4a5dab9519d96d3a9bcbd1433c89a356ff7855b9db8152c5e1f9ad5b8606d6c7f2ccc92fb40df1b1b0167ced4602edaeba3f2aaa3eab0d7696ceca5eed8b6b7e5b6cd6f61e38c7771b7c4592c64d6dbb72cc68c7ca042cf1edb563bcde2d87817b6f4eccb724b59d1821e1ae67cc76f2636a5640374a9ab7949d9da2ce949a435b4bf0255987fe791c5b7a1af6aadb6ed939b586bc8eab2fcb745ca3ad9d04a0db9a3d875e323aff92a2ea3ba81b77121fbfbc61fc7e71d4a5004124307945dd5d72861b0fc0ba2e4482466a7f240de3b1b65a1)
(pk 8 29 0x5bbb23722ada4c414e77ad8a69d715caac33836bfab56dc6596f540de983c64967f156b6b2ca2970ddc59ed7bc1e58d6d192c935944d17463fa6bb323ee5daf7b3c16b2dd026e98cbc0e59cc61f46a2d989720a81427f11bf0ede74f8b4d25d52d416ef28defab6e9dab64f9deb912bd4165e0bc86ee058eb722f02965bac7db2683e3e44a7d8f9506f45193e2d7202f4f7e5029e45d8d947ba8aa4d1f41a9))))))
(br 94
(br 95
(br 160
(pk 7 18 0x31c2fe3f2a32b351d531116d2eb14eb30a1f7a83c7c3178c806b7b4d6c88effd1cf1ddaa3a7e1652eec47adb1c78f66167634ffaf272bbe1a9daa191bdd287c47296fd62a554d673af510aac5ca8864ef7efebae37650d2d)
(pk 9 29 0x2a80f10d0e9d760624ee44d1b0ca54d31a8e9773b328d13b661cfc0db31fced0626327f443223b03f36ec6d75c0b89c26181b1a221fb9b2562778e7f5482d2e22460d0247f017311859dd2fda3de1dce6369bfadd0947f498bcee9775c4506c77aa8601b3c8bbc37a8c82b41beddaff87ec554da67758844db1df30df137e7477c669adb7f317a337cdcdb3f9120d225d86dc63fa0c9ab7c79cc9abe1de8f0e7604779eb60090d83546ece6456c33847f7bd9e1e711267e57b38a4456660858e2fc1963925b0f324dc5b0b6d5beff86c5f17ec4ccc02c72366478906dbedad98eb86e8e5185e786e76bb9d06a8416be52f3b0c1f6c17d476fc18b0deffe9cda8e3b45acdba0f8901c345a8c126de38a15fcf3b78ea8dfdb3de7bf887aab3d3b942dfce917bca1fc717b3e5cf783c355eee5294758b88c93eb1d9fda832c4dcdf9d0379cf787194bb772497cc497f50374264914d7a6530c347f47a5c0372ab78cad839da974d4fdeaebbfac7292d))
(br 77
(br 143
(pk 8 25 0x594cd429300dcd1a8b7388f5b7fd8e32db0dade47f281a9fc7f3c5c8ded0b6e68f3722479199eedd716fd416a4e60f2d1fccf7394888b70cdda3f86e77290d93912235fd9e22f5291683c4f541a2642e94ea55526d3a9f9145b3709bfe836fbd9559e057fc9b1b89c9a0d80dd9c78fe830dee4eeed6f955675e155953957a3f6c26c58dcf50f7aca1836fa3ca30502554fd0ba7529d0616b69b6050944accc75fa3f8ca359b7cc7020946b2594edcf0bf7bd)
(pk 9 32 0x3bb7125eb49818bb44812ca497b6ec27fabd097bc68fe7bf7c251b67b1a0337640a932d529c8a4db089d1e2632031db237c82cafdec263fc191e1eff8b4273ded2aacddc059230555aff6e2183650c920c422e8fb0a753f7fdbef7cc1e96d3378c031ba84e347d9b28b5e6762c7f286354989c0ac232230224dde3837ef99e35ff01028f6462d23f9bb70c7b718cf448cd8f7ad5616595e306e1424076c19b9effb1d6f55a74b29f98f99c6ff17ee332aab830f68f0576e59371cc041b7ded9ec15ef84461dbb7062a9bfe8480b0df205479fc3f80f699e3d59010f2dddc47f32d5b07fe31d814d1de67a7e0daa60f2bd64a49a9d1a10d1fff424ab84b727068456cc89bf22d16c5bcc7a269306862b62f9e3276df2cf0d8b937a9bb2c284bfe9d4fd563bc267dc78dd26c2490f1641b2d0217f8feb2bc64d016a9724424d424ff71a7fcdec2c8d719da3e0511bd52613f791ee6aa0f7bc269f965c7667307aab74ec76dfde81446c25b598581a3))
(br 41
(br 185
(pk 8 28 0x2cada86128d4a4ebe791e46ffb4d541b3b3aed390f8bfea3dd29cc1b4d01164b467ad8b46a524e678d49af5662f9cd6c972d1bcec977b1ee943fa6992221687935c5563c7a6fbd9ce5c1fea7c87e0fff8be07fa1eb9c5ae6b796d7c6f56c9d7ca593bc71ff7b009ecb2e716ad9eacc38c78fa0d26e23788dccec59b683debef2de7af551899be0f098fe3d4d39cb45fe2b5b8d19ef6a3c2110fe71db5ec3406edaf4b73d351ed533c3708977fc37663d0d130b6f6c27a1c3f83d6e5a2cd34098fef89)
(pk 9 31 0xc3011e9eec5650c1b556e25d3ef3f2df8fe430bf12a3886b6e495450c5e52df83c4c5f96fc108097f3a018717da61a3f83825ccee356559012465293ade76962b3d71e5ce139e80c00e3e2fedae2231bd8da25cdceeffde06d9b2a8fd43d0eec3e57fb4b79e1fbdb9f21f9358acae2836f8f4fee6a1f5bda6236789deab71e4b72e2d8b37787c20d22adcc21a1cee4c71aa3f8996e598dc30f6cddf8de277381eb6c2c36d9dd087abbcb276c30b91584397738dce30ac5bbf88a35f207d99b29662659db8fe615bf628dc8af7cb3a106e1cff1c9f96f2ea324814eee2f5b284d1e2199a1bf843fb6dcd6cec26839d078be0fef20c3ffbdb6df3deb79d9716defe225e19e393a4e9e9ec358f6e5b3bb307f5b3db0cf5bb1bf8e71adac4ecf6aa1af4b7f99f81c98cd7fa6f207fbcc36a43e42aaf71ade736c73faf78fdc120243835c63c763f73d11fac37a860246f5b0386696edba64b9d96cc6418fef463773108d0f1fde3b7bc39ec771ad38f83437ef9bf065b71c3592204f6e0d80b4ce73f37972a73ff56f55c744869496ef69d2d))
(br 68
(pk 8 22 0xfeb6a834540f3f8dd5cadfbd8aa03e7f23f75ec336f224fdc45fed998dd897f468f7279e0705ac5e8123ccfaa025a38c33b70ef3db863d015facc5544acd7e5bdfc4e2ceff6fc0ae1259e9913f64b9fcb6768bfe31396c7f02014bb8ccd16818827c6ab7cb3cf53f8cd4bbdce9547b37cc3979d10d1f6e133b14bc6ca7f2dc7e4ed197c9d023d87ed922e2d6186a43ebf88acdcaac4bf6de3826521a16c2acf00cc76d77cec108897e2dbc757fa290ef584dba516c2d4308dbd862d14626f63da2ab9973fa09bd96d86af54c130ac5a97b715405e375cffdcbd1cdafcab8eb12a878b41216aa9ecfe5fd720f3d8fff33f)
(br 176
(pk 9 23 0x9db37347957ef64db804edbd83dda0daa4d1147f8d8d51f095ba7797dd73de6594ed8ed337469536539b4bbd9665b0e63dbc770ff6a3db1c26c536f7bffac72dd88f7d8e153fb562d94936d350cabdf6ea745beb8256459a3edc13aa5b51db6fb6e8b2ec9b86559b52a6594e86f6356b6442478fd06c37bd94fe418396fbec34e92e7f3d84d85124d55230837bcff0cc8676edf71138f6db648f2c325c797aa2e71e9ade163df7bb4ab7ded5ccee7400fdf8e6398ddf70245f8fea862c66a2b2ade10a8245bfe8b71e7b926ed1c2351fae7f42fded30b7cceff631debb4b67f06404bdbb63cb90f0cdfb143f1e7f1170c97f58bcf9af03ddae6d351f8d88618defbb92d973ba1a77b28fdc433b825d725cb61ae33b5c63f1b5f7a99b63de37c8ff3a54f6a0b20c2dff41266ada61b5d75bd6fce6db563d5acc6d)
(pk 8 29 0x76f7e4e937aa24f99706c3c1ced6ea2eda97c59c6cee6f2836f91ea34d0b546a445e37b16468b204509ff09064497c4629ad90dcf2cbd03614bdac809db1bb787ca0deddb1ee277eb2761a03cfea451c4a696e4e41b7c2389d46f59dfd8084239f699f2e1931ef6fe915bef589add559cbd4ec37bf3b71b28eb277ede50677f6f3ecf66e02b6037fa5f77b59615bd7e1cb084dc651b8dcdec044d2d57ce8897b2db8cee1a02272ce9991ccabf41ade0276e6c6ddfbd7de31b9d2fdf67de54a71ff5666736c731ede0f0fd0cc1bdb))))))
(br 152
(pk 7 29 0x27a558836025b4b31a3c6a01bb25bc87c3354a974b9f890ff7eb23f7125738fdcb73ad6765cd8ee1e1deb60fb5eca13214ad01aaa8d1e0f018916d6f470e3b706e25d977ea3b7d5a9f8721df6134bbfe0f003b18f7b0fe3f16346b69ac3f5b809c5de5f3b83a919625ea3351e3c83cb2ec87e525bf3fae4ea947fc5c4bb273652eba8e1fa3f6a578dc6b1c9a9f)
(br 70
(br 206
(br 161
(pk 8 36 0xe61cf3d3b6c1c267acaf92d42e8df61b062b12fca3056d48a3d92869796fb0c92973ba7cc2d3358e5f2492fcff1bc0adb3178c2c461abfb7cbeb13bd50e5f6a9869fe764d9574cef5614ab645a367a7d3439a5cefcf056b311b14f5624bfd8697e7f86d3f7283035eb0b996d66833f9cce77242b0c7f654f9eacdf2fb559723fb2ada13328737f0cec16a3d28db33473f62dbd1f6b6d621573f92798437bece59f54e36f8281d2e677cb0aace3aaff0de5b007cd87623fe0c2fce506492d9ac6edb30ef9fecf618db7035d1a5c367754d927f8a7cc92f96f84d665f558154a8309f3e7bff)
(br 159
(pk 7 21 0x9bb36169a5c44e2977f966ef56bb53e5fd4ab73d1c85b4d8658efa32dfece20ead4fdc9f63d96a34a74fb0a6822b96da624d710061b038258da8f99da599dba69f1a56e14bbed2e4c3bc3616a341adeb95f06ab5cf3c19f6d6a5f1ba9585a673fc9fc215062cce3fa5bfad376803c2cf6e9d8c81)
(br 180
(pk 6 19 0x1daf5ba3dfdabe76b784aca42bd519adff05810941cbd77ce2375c3997748bc9b1bda6937361)
(br 198
(pk 4 7 0xb5769dc363f889d87)
(br 191
(pk 6 43 0x46fe199f5c56128df9b66cd1f7f731be4beab3b8d5cd3e0496ab973eb8d5a378709b108b179b63e82ce5d77341602ad6d8e70805ce4630fd1bb5ba1c99698ca35d80697)
(pk 9 30 0x5e0105e9b5cb0ab7437bc5197b9cb538814ec095c82e59340b31c8ef4598af16e3022f02bd589dd72761b0d4de010bed0e59eeb9a2f809de633babd723ded3b04cbeb155abd854097ff287206647f9a00afa7d04a6f6da8c5f769664d5c84a2f6153192f6c092f9a3d7739d5e96c2ae6dba8ca39f16ef5b6e6898b3242ffb8359ff78d1d96ab96e827a665e1326c0661527c13a304f9ce2db24fa018057c2f77c8e0be6642b774c163b63ea31ad3c231835ba0704a8b810e9ab5e8726f069fc0317bde02709100438cf309b2fbdef56e0d933071fc6f08e109cb80585ef69a7c5e12a5dba325f232fe6597732dc58f412e69331e898062f996984a0223830960d86bde02bdf022dd77340a1c7f3de6502e6358db71bc1627437ad32f06bb87a1dd8259700e11d804e477ad30d224bbde0212c18048b1fc5e37a0dcda6c212bde764607ed068fe3509b1b52bfe02e612eee18ca05c5669f3bbe52e012f32cc635a15cd1c8de1cce832cee5fd160d760ded01c0f19ceb41a2606dda974f88f4cb31cb9bec46447f3b4cbaea300fbf))))))
(br 190
(pk 9 32 0x111ea7ea31aa5c65ff50d884b5038b70e5aa5c6aa1a7cce0d8b03d7866b8e0c6f049788b50c08f4b9337fa6180c992eff1b50f54ed96015cf88feab1cdda3d03c4c69775d4601aad434f82c05c75e7f853aa11bf99c0f2d26e75f27e3d3344c7f4cd1906f6612b17419a8bb6affa7d2e5a8bdfdc441b0e4cc037393c279669f00afa5c1b1c8b5b84c66945f9181333eacf0b39fa5b8dfdd3ea519a02c8e36fee4f0fef45ef567a864cc0337910f0845d9fd09f3e34258b719fe7788b4c39dcc637a0c7f24bed56ed3b7f4af0dd2c0b7c44ee1bbb404033b0d6621b2bfe259979db56fb4188de8bf76e18f5945fe20dc311a8c923faac6f9f07a1a372253b912503cc716161839117c129f6987d0722497d8e4c6237abfb8f2e761965aa941b5c8bc6f00c7f970e41c4c025f4bc98f4ed59978de233b013207d7b9e2ac38221e8fbf4d)
(pk 8 26 0x7b24c58fe3cabd2561b3df26e2c090df859e356511bd43727518f615dbbb4efc09870c5f633b17e63593345be708986b72c2211c28554a006fe99a26112ca4d8dabc2372357a8bc4e2dafb0c0dc5bb5725f9c7ea232d554060ef6cf1ee0cb689cb204771167808f6635bc23b618889b585b164cd61e25f84c4e7b2582f7d6d2f88b889c9fa7d641b7364ed8b2116baf97)))
(br 198
(pk 8 27 0x52b207eb69fa5ce35b019497d861f7945160787efc5c65b049d79f9c67790c374ba624feac970fdc13b671da83f47f696e9fa3e3561a5dad65ef221bc4c3fc4b3d8856d140aa9b2bd42661a32d464a4720991db97cee47c61f52ed1c8896d6d2fdd8647f11970b55b8fc3f93d85633e4b8fe1e8f23c7f07b8c2d3f08d2e0f0b831621eb77197ab4364dcce3ec2e3c8aed4fcd6db1b9103f3d65ec5b1dade7e26384728f7bdc44e1c3244ada5232cab113870266836c7)
(br 62
(pk 8 24 0x16ab22d8628658824078add3e2786cf18b179ddda1c03fd0de6433f629131fc592367827ea37c5bb46851d9aac44343a5d3416ec2786c8106ca7e0446cc5e1b2026e134bf1baf9660c27b8edd9e08cfc6c89859c8e34ee55b38fe13e7c9fd684567118f04f26d997fe365678bcee018683a3ee4113707adcc8225f00cce111b3f3887836e4460e7685d9e774f97e8f011ffb441912cade5ca33b09fdbd)
(pk 8 27 0x650ce72eb8bfb43647e97286234d69bd77e0ecee67768066f2aab97aab5f7ab9ddf8df8e25a7ef923ea94604738d16ab5b86c9355627f1143597a970e28d8e1a9f5b50650f9d9f420dc29305a5c4d9f8594b7c4ff8af936d3073b4bbeceeb947a5f6b238f21f8cacf9924f17f06f553220b59fe28301179d9646efe845cee66c427787d1fc3b9fc73b80a0de93e791de7a4c5f81fb47f09add9e93970d7a88f0ca105f69ef2e71a8cf518598c1cd45e349b4997e3bb6806c737919114b80437bf618905892936acee714b8f2e74b38cfd29063f38c797e6738ffcc32f7a71558fe262683e112e47ec719fbed2c3f7393f4da3038582ebd1e1b059ea5c2667b73298ebfea3d6388b0d84b3726182d7dd82c0fc58763b0cb2c2ed195b81b3))))))))
(br 156
(br 117
(pk 8 30 0x32d36189cef1aa8b1cb677215f6963a8eb7252a69acc72187e4c4f793d565589c1274bf479150904431a7bcfe18f752dc51ef7c940266904829b6fc4d7f6fac761fbd56fb19a1324afedf56b144f09f6fdc6e25f5dd2cd60fd311fcdf0213ad35c6132df88d64427f5c5b992db8dc709db32c3afbd45fd0e744d63a741fd9990cdcab0ca58eeab27b8ce8cd62898b588655ba87e2fafd1f471347789befa563b0cb6a129262fb318fead599aadc4f78fd1fcc09bbb057e61f7afe9316d82a4f7d098d1eec761e6397db9e33b655999cdba8fefb6fab45fd79c7250fcee0fedf84799f3c48fa38be1e7f7ae47b18ec450423cceeaf9607b2a7ace85fa93f738d59431c644cd59)
(br 171
(pk 9 36 0xaaae3aedc384d1b4b32aab54c4361513c3f15e94d0ca1c6d0317889d5ce4cd6d0070c42b18998d03bbce26a9328b911d60f8d8059f40fca8833550e36934331b1b13d4a75267ef134eb1f0d60b9c651aa4cbe22c6e8f6d9d3de62b16e3293738991f825ca8b81fe8261a39fde4d4ad940df425613324e912dedf8656a42a4cb6e217cc81c8e8207c031fe92256e75a3ebeb6c66867fa021fa625bf40e3c3231b75287ef651b4f642841dd48fa3650dfd110df07de136296c363132396dd9a6b6bde8f15d6d1fb9ac044cc86db0bf75f7a74392b32410dfe9951891001710eed92f263519add6b752abae56d266ab117a1947db0fd1ea18c65e28f1eaf47cae2b9a88f1b1897e81943716d9bf56a52dfdb507a564017bc6f3b8e4b62f1aa4d6fd8da94ea129dbb28c5d28391f0899964850ef0e81bb2e912987941ba6fe9b76d178d60eca64931971c7945cc644a86caecba69471ca77a3e077717a4d472ca337d7d1f24a4c724d899d8e95f2866315c3fbc44873adef3bdd928bff79c1326b9576526e97bd18e10c3f2695ada1a130765821ca8cd4cc10915a5a064d231fe987ca9c4bb244232eab69d6db287421b)
(br 189
(br 63
(pk 8 27 0xd2310e6f964a2354859832c59ed28a141ab503e4728c787265ef0eae969efaddef47b171c4bdfc30980de2938eb76a3118b1c1b17870de20714f3248394a312d4c3eb356473972b50c1698b27207eb8536e4e079d2fe6fc39c8e3ab1fde17d663d26258ff5fe637e9d5599c7250c9a8950a4e8c270e5d695a594375d4637f8a0d51f13b6194a592ad0bdf4408758763e1)
(br 45
(pk 8 21 0xa58239034dd4a9613c528ac93a1ced86d36147b9bde29a2f569bed5e7575d2f740f861c904bc3545649f9d6120898a3cd7c641bdf518c37bd8e61ac8707ae526ed28af8be0d8d0699519449c1a07b7130c93176fbe21d6dc7276c75c905fe2781f7dc4b769d26348264e2b97643f33b149a1fd6abe89ebe249655ed641738196ec633905457c341b6f542cafc7b081)
(pk 9 23 0x1ba2fcacae8c469beb68721445420d3209945d69704ea5298489a5dd2369289f8d804538aecb094314dcea1be8beec07c3f78633a8d50accc838a4c5122227b87c1a3fe3897045e5f31ab53e0f06f100f5c1c75a915c894aea07718f5906c87fa217c13bb8ee8068c75a1445a6130703e193aa3ef196113946af735b873a739a6222df078367ca3e273d35c9ddda276191f4564dc499595dd65250def0a68db8b1b24815b9dc1d8ae97bde86e38ec2e750853893aa45d98891ca4229f8b86d2bba98f7d50ba4a196d3d931be4236537f98e9893b8a0d891290373207052c0eeec21351b0c81e2b88e1f0528b142632822761a2482b73b8d6d91040a8a4c75a1191c63e630e31e2825a36991f2761618344c1a06c7dcc590e9704edc4a1a309b08ef86ff1058e536d2c9872b73834d6ad6283dd68f4b0992f082842aa1b)))
(br 81
(pk 9 35 0x3f84d28b0c9356e2eb94d728f266754bfe8c33ab6517e717c09053a41be85e631fc6ada4122fb0985f84c2640d829884435457d013adb8be9273a0427ce00afe9906e435c3dd148fe29dd1964777389dd564d19110e1fc5ec36380b08cfbc1a517738af89a0464c6968f20935cabb5a6e3848f6722a8fb924e8c22c1271be9a26c30d95ad376b744e358d90d55dfd16c8d58c6dd73bfb4422ce51522dd1ae40e33d15caf834ab2264e62757add45dc0e3574c15916f047f4b638d4644513045754d5176dadd5673ce8bec632aef4b5684d864ef10d5311a01e6114449242a4d5a8f4f8d5bdc9a7d318f1482ee62d19c40438cc496047f569bb44ef82775cb15c4c6d361e11d69d270fe21a590302334036fcae754e92e0b098c1d6c8255a2b9836883789cf0d7231d18ee7dd598f4a96632f8c6c7672573afeae56c63b0cd938ba55cc6748d7dafa96673ecca89d33a04822661cbe4ef35cb1d435909aa1179d79d5a96f793632c2e64d2f6d89ead2baccc7ee2194a856d266e555b23549a560e3927dc9b74966081f4cef098724e13127d108b05dc5f8ef9d2cbe58e754be2413be2b0c371f)
(pk 9 25 0x14c163a2add8a7506d2a3cb696c373fa8c96eb6e916e58896a8f0d20b09fd42937387fa22de98344d87ba1c8b67f416150afa62b0347293dd5fcb63fba4832d1e0f69b9c5cee9ba9ae68f5f1384dfeb145ee74586041cc741374c7c205725bbb986265ff7834041cefc43a89e088265ef2911ab619068ca55f6e8b6ef699efa25297834a5457716f8946565fd0658b6a3ce0d6acbec2e9583c7f14ca444a550c02d2cb1a757758ae50ea671b6cea3f00addc5b65b915f92db61f9d63c51741e65b3bceed671019d0eb26e8bc9983da6e77100fbc4ac38cacbb31c773b321ce9d7f3319300f3bdec316f4ce3a2638ea0f02a4a277134a6676d8d256079d6b257724b3ef996c5ed37156d18ecb6a31e00dbf269cd049a335d4c3e32f7b6e841fd2d1eb6f7a8b14341aceb93baf88a261b)))))
(br 141
(br 171
(br 120
(pk 7 24 0x636db897bd6677ae34b2147aec4e4db4dcc2fbd3189cb676642ddc8738812b4aaf68c7152b9cea85b3db2442739d475ccde44e234548aa4ad71bd6e6a331d1b69d41e27b2965030731a8cae6711bd6f94b3b7313d79cc649249789654526af018f611da8898eedb578bc0492e3862494838da4793bdc6e27ac338e24b6772ae28ea8d95f252d)
(pk 9 36 0xee520fe71bf02ae6afdd264db0d29d42249699d3af58c98ca116d7aa6d37a5b1eafb6d95cc2f8e55ae369c467703e3bf15596c5fa9179ad03222d2bc7e57d2b6c393187edf2fc5a75b6c354be22f74a12d303e34dfca318b40c59cee3ab2195649b2dce16bd69d56b962c78a6891e5685ebe1a96b3c639671d31c41f1a38913917e3d64115344e696e319a1388753a890cb1d18a5dce351996ca59c7dead178b4ef2387cee67430d4e29987234ed3be2f1365b922c894f78e8c8e4492ab3238d72a95991cb4ee2f1c3e91742d92982f1a2d110a70d5c45a14f8d467748b829c2522812f14e112bc6b8cce4c43f3b643169c641119fee2b7c352d42e4b8f3de5e8842cbfae71e5123551b8d10b9f45e5a9dc72a151d48298d069a9db264329b114532d0f24414ea3b3ebd0a1576f92789d422af1d5c89e1f97ef59ad4aab6db9a3cc6a3875451aab6dbe77aad86b969a4c5af5c65f39d6c396d2ad54ecf198d2c5aac9493acfe739e897345c68b3d249e52a978b25a0d324db989ce75b618130d57095e2fbd3bc1e84b28caad1e276189828789349b5caf87eab02a81bd3ab9a7586c52d808cbb))
(br 189
(pk 7 31 0xe528f2d4729306c675f69a85cc9b17fd4df628697ada356385fa3f22331c9c1b4677148ae4e5a1399172af63a3c5a1f0c1ae252f51bb14ee44df297649b1fc85699dec71ca844492f78ca4d46e21b2c32510eec962dfb0a5654408034708ad3b16e1836dd13)
(br 180
(br 172
(pk 5 17 0x39cae7c63e31bd855a6c6c5bb972a079326dba777151bb2273d)
(br 165
(br 243
(pk 6 14 0x933bc6a9671a7c392d42ec0a81cbd72320777388fe0776be3b26e8c2d9df46342ba6bb2892d)
(br 33
(pk 8 24 0x11e3239fdf6b6aa6eaf8c8eb72d5a0ee332ab647d128d51728abecfa1a8035b2b62f3b9c70db722e13514435176445570fdb65308b85b075c98a73b88abef3629aabbc943e0e2f2d956889e8f30c5e0f5650ed94b7250f95dde7c4b6197def55ddf3a1bb6592387c71d15681516c38b4be71016dab49b961d16880b887efb47b6c22e7790b5d54779d0ddb35427770ee1ee4132f048ecd0b9cbeec9f61adf8422e5dc92054b9e3013df5e3ae8b6c5f2da88e1fe22aa2a89dd72fb03e3c22ea38ff3e7bc1e5872e76ebfaec9363577988350ecc4641f8d1c3f466488804384caba2aa64ae57cc97664d18471e78ac9f06c5a0c4ca99c92577655b2e202f7ab5f6aa2f8eb1de943ab42782756aef7a2943e1316bb6410b2572a33a936238ef6d33)
(br 3
(pk 8 29 0xe32f95d2c021d4664722077716c2d5f39cf2054bff6462ba89e44ab771d47e0fc3ce2a2ae2b83ccf47c3685766346e3db7159451e4d3b8bc0a81e8cdc0ea1f2bd7db69371089dead6d95cbe2d28f61d12bfe451cc5d85a5e39d9f4368c0e0ac2d913a0721c481ce2b5f63f3806df8beaedb02aa34cd14ce8652a5abd47c41eab29be5f6224cceeb913c299dd7227d0f94bce1aa9543efb63813b66628da2bbb1172240eeb67431dd5627bbc8ec4748b8b7f4bba2d251c2e8f2bd1e763f2bd72917113bc9330244f0fc2392556558f1fd367de7431c43f47b6e7d7f26c44eeab3bd720211dcef367797d9aceae2b26637ed909fa526abdcedb5f7cc4d6279d50b65c564cde6c21)
(pk 8 28 0x1445e04b6ca35626cb26c5f7655d18e30dbb8ef276040d8bc092ddc867ec57b7c3a88bea81ceeab1fdf6a15c82d09abdc6ce86e726d7251c3387c4dd18bd545385b21deef2af5fc0914c1c0f2d46ab3b1dc472bcfe3bae78df6abc561fd2cf2079a29a85d1ead02a9642b0cb90e070752b6cf79376fdd1fc36a1776cd503d1c7f3889bee7ca270f821259b8c83cd106c1e4c5f2d1861cd44d4d8b99f2f11e444d961a5f7d8b56c4b2fc499df6fe925bae2d373bb293761aaad86753b076996ddc2b872d8ddef1939d168f31))))
(pk 8 32 0x2945f450b4d5a74d64dab455b15d96fd2f18ddf22fba87f24a7d57cc1157e27f4264f8722edd11aa170ef26dd2ad286a1a2ec99cd6892b86c1e68d189bf65109b755e4da8c6a9307b8d8ead43319a32ab8f0ae1c085a3526c5ed35918ee41e6845e356389dd8a57dab57263513388be51ee22d9f0fa0d80e18be1aee739dbb2391363c4607c7974b749b3bcead349b89dd4632132f80868ee5b2ce3294ebcead7cae4be9f7347b7d424d0e7381734758c477f49cf8e42a4c6472d324b749b9647f64ce765dcc759169134616a3c6ff89c75606bcd872c1c8956027f28c3a918ffb038d4ca8d5b)))
(br 137
(pk 6 20 0xf79fd8aad3b6ebec76f4abc7441d3e4fe1a3d6f03b8d3edb232512286c0eaa9f5bc224e3d1a236e8cd58b4228b4353ecb)
(br 190
(pk 7 23 0xa3561cbe969f5d257a6c7b72071e8da3088389e4d10d2551f430b6e3ae544095177ab78bdd26d23d631d63dea17bb0681c929443e3c81786c0db7d457dcd422f9fc32c749a3c4414e63d3289e40dd1bec7799651872881008360f154fa6ec20757a3c6f0171c3)
(pk 9 36 0x5b46a637377974a7c851fc254fa591bc4de3834bca3462d7d8d37b2ce702ebe494a695d095683d4a631aa4d5e2f248251aa2117053a3ca30d5126a3d144d3f9c6ac32d39642bec1aa205ccdce2775fd269f1fd1e7a16f320a77398c7922b9a521b326a8fe27da1498696f1697af805ce89389f45b157a84e46510bccbb04dd10bea32ca7d2f16ae464eee66e0dd34f84a237a9dee84e1ad316a89c52dba1d4d190cb6f981bb92dff68a81b16c7aacdb3f809dad9c45e08a5ec6b27314ac8de6b5f2b62a63c78747377cb1187a8fb6a75c47aeead1edc88a6f2acafcc3a738a8f22f5b1ea8869487446ddaa458444943266a15b58a3ca59ea7d26be55e3da34ac4d3774ae4ee73a88eea2b950cec023f8f276a2c51dbda2e22f574cea1983fad9e9dc45d2988772d86efa2f9dd565b1a6497e95adf84772d0a1d1aa1c2c911ebba84253b1dfd9561c03ad8de6724a7d6f8dc89e21b01c3))))))
(br 111
(br 160
(br 52
(pk 8 26 0x681c0f25a51c5f6e78da590dc60569dbe5bf654350848fbeb899f757256ee942196fcae1c18d4f9cecb9b2060de28fd311b45a86075231baad3028deebb1ca4c6e4a5b6e9dcb42ba8d6f4b0416b4c22afa91438296373b87a36e4ed5c50f24a50d75dba6f3fd1bc94e39952bd2e065316e69a8c8afb3daa0db93b575f51e219dcce0fa38a5043aa4592bfa1cab915f39bc9cd82fb255d32862ba925705f756217e2fb417f5573a1c55c6a0b4ca4b6d395f2c746f9578b98c7e6c437aced5d0cc21a2afa559d3b83dc655677d82e0ade3740d1ebf)
(pk 9 35 0x3bdb0747f5032fd287f2ea8fceb3b02bfab923eeaf3a6acda57dcab0846ae2df3fae99d2777492db4df572f2654e932b45c0d63195a3fae551db7e55a976f9cdb820da6dfa90ae29b9a75b74e63f7be21f291fb96fdcd90ab251ec75f4961f8eb6c88ae29566dbf525a029abae548ca917147dbf495032075618f036eae585545d66abc10baf6fca9916fa4aab71292ff381129a315f58dbfaddb7f3a2741a3bcf24b2b896edf95f9ce6ca45304cf2d2fd2815ead4dfd29b7ebee85cca90a9cd88aac6e81afa9d7d8e97dec83a737b691cbf39becb679bb724b2aacbf2dfc783c0f55d38be3a079bcb7fbedb0bfd53b570757d1ea56d97e0f7df1294abb6a151d622df28bb2a5fb9b1c55ceed3adab94797c3f6da5e98eb526780da0d3d1b90d72673b92db6be0fd492557ce40c89f61e73827de534dce5f94ef95dc71ca50697d867a9637d56999d7d40cee5b4714aa984674a9a969dbe675f51e2bcba394ae6d8e2ad1c46099512e8fb65f87eb78b543))
(br 180
(br 155
(pk 8 28 0xca573bd8847f73a29a75d3665e6994764ccb8626fa44d271370b81dd62192636965f783a17b29113a17649d6b73795657d51bd124e8ea8edb10c9a2635374682f5b919611688f6adcdef168d4274a0ead86a63bdc23d51610ea946a1b4661077630db89c22e1d5a8445cd49845c30fdcd26b72db4eecaf7730b6d2c9a8c5d21f95c26ef15f849adf69cc3ab1d36d8526b79dc6f578730b9aad3ba4c617793bd11b0d6dfde7bc68b)
(br 85
(pk 5 17 0x77cd8b44fccf55a4962aac1ecaaab92e5dd854a3da33b)
(br 125
(pk 8 28 0xd1b6793243f52a6c75db8674d8fa231a3c9b4288b1b6d8d96abf727ddd903e96a502ac728c4f4845fd2868972add4b1c8157bc8550a4cbc4626b9bb8b70e6a0dca1169f4c08e493c89a54b24934971e10f6cdb2699a6deeb15ca86a1f936562b4396ea32b4b6296dba58ac92b76eb18d1ee994aef8661a8bb227091f117c83dcc9c6f05ef5b140a1f8e1f078de73db873bd42ca93139db0b4c4ce703ad8157c7ad32d)
(br 175
(pk 5 16 0x259e89b86b70998f9d725b39f104dde55a2a10ec51bc4ed3)
(br 115
(pk 8 32 0x146c5110446d1289bf039bc2381d44370c1a234261c5413f936d9d5dcc5a462898aeceaf6f8cd4331fb087036845dd902a3334543f4ebe512e61281f1bd423657f5c99cb502a8d469433a3613118b49cd8587ec77c84ac2a3735cc99860d0eb685c0d165b19ae71109c780e5bc36ea4c26c277a8c9d7b2c3ad5c6f1ca12218587ea539e5b98133aeac6f1d7551f424726ff34b6eb29a9f211550fd8abf8702a96dd657a8da07779ce4d85721b886eb87e49e552b0d106c2e4f027864e30dd2965b16272d)
(pk 9 37 0x388a3da6ca072dd19cd7ca557a69ef3b98729c9b733bd4239e742c5e27911c8f74d4739adef8ef844513310839920e397bdd77640489b9a2f72a027254a8fa2eec81547228bdc7ce772859f52b6471e499b7462bbc87e62d2924a3b65189a3d92df18abfc786d7a39c3a3ea1f1ca844e1fa951e21bcda8edd64e5094634fa4797cde4781c6a3913bd6218752c3f24b6d1ea37aa5730945e37a852b65cc56f089183b1511ea523f4e5ff6c920bab2b788af423c539d9055348926f4b7e88d40f89a5f0e26f184c4e231a64925db2053e48dc944055196a0f3bb9a5b7c0fc48d54a13d3613e4261362d5bbe0508b6d2b1bf17baee728652c21f324143f2749e74e539dc94a9aaf37e5870763c15c5a2b7ffa7155915be390945e10e8b2adfae5bb4237c6a228f26c5b09bc051ae998aef87545f5188bde3cb0cee075b16cf74c5f27611bf1c7a3b27aaf162726eab7594ee0ea396ccabaea32d0b5461393))))))
(br 190
(pk 8 29 0x1ce63099351ead4b959e8bf8b03ead71d104f24a2db20a70c565aa3107adae936c8151788c6f77b742b8b028de1d4784c464dab2acfe55ca27d5255a3cef4b29d32addcbfadee4694315c34e73c8da51e550151af4e7b69d8fe0dd306d17498da863886aadce762376eaeb6bac64a3636956adae92f16d3ca92da27a8b94fa196e8f961c4b1ae2ad2d5f637d19c4354206f116e60ed796a2f1bda60d96b7af8298b4ac3e8d542c6c98ade3bcde651aa28f9da8c5f04fe8de5aa567397ce91a826329612d51b5be4c739d0fc0b55df0fcf285d46b90af5426f5a066d94537fecc38fa3c186aeed93aca6a30d2f872f48ac98d564aa627f101c5e9f594fe0f77d03af4795e5866aad949df434795f034bb720dbc88e7653d2fa3693614111c7)
(br 210
(pk 8 29 0x6516ca6a54d3181463770887addbee647a9653f91ff623f6f2d722916e3d7c3fa752ea8754639eda02b2651c7d72c33bb2808e45ea348fd0b9a759cf955a1d7db0c9ba25ba8a92b4bfc439d3ea3eaf556391d316ee34fa0da3be5ba8cbde8ce1a8f94b4cef1787f13488363e8f292dc9f56e6b930ddd941ffd8745b963da31451e7f5f16fcff5562ba1f044ff6f1571ef97d96a96e6c7655bd6f15612dd844ca20d5b9f756e635094dd926fe18f71c2f9d075e1915130e2546c774e506e3a6f0bc9b9308ad9cd653ad8f6f82499c51eb77ab7a06892d309ebb)
(pk 9 29 0x229ba5885c35b8eb043c73acdca23608a306a8456fc891ac750b4e2191bc9013aabfb8cab6d286890fa5abe41e5f4b1149a09def4ee37b98b02e8b0ca23757a5a076ee62ae888c2db64e6be8aef9542f8b628157a9de4d17b9a52a1f36c93eb1dea4c6eab7da2ae6ebf123d05b6775cb9bed6e5a98ceb9ee48756c717a3d1a1c3dba4cb516f4c999d62d91b08f22f3b85a8c2f49899a6353e8c31a0fd23d2707f0d4fa95a4c9a33518d101c27d8acc62f095e9346f11b4dd23fd528c54559fede3ec3584cfa81bdca16eeb7127d0389924b6fb266937a39875b9fcc36f50ce2af13834582145446d31bc5e377349ade5b1ecb5f30c014de8a8c684c461fd7cc33783a1a1bc9a5677c11934518aa96a3788c25df034fe938a875adc9b1cbd46227731bd86822c11a25f09b0dcf88e2e6443a3d1ab62ddbffb3a3995c9a2cec88d1e522f6399521bae0b771fcb4e205bb7a8c726d91c3e37a4d46243b28598b6d9d63bb)))))
(br 106
(br 171
(br 160
(pk 7 24 0x35923a8e337b2b7ada5bf28d704c60e25d1fa52b1b2d63350bab52c23a2a44281895b5d1dc5ce221f8e9ce1fdf431fa1ce8356bab3faa4e61d6d65fcea8657236992ae525599ab6a752b4b73afacaea209abb)
(pk 9 26 0xb70ebaa04869de84a3c66adde95624557a7f57cc8ec36e1a32015b3fadf9610e081d0799a68298ce93a619375506fa712d93a7360ff6563d5b8f70c7a9b4ac27d92dfa42f92b1aad01feb8dd293a25172fc12bfa9304f381c0ec3be223acc8bf29867b5620ff5c5d9762b7891e5cf128604b6e6272a943a230aefb8d0bb08de1f8cf1ee6aa9589c4fb8688e184554af46dc4ad856dd86266f8ce720e0d70d7faa73898b7268f137432c5b0368dba4dde074b259156c9cddea3126a84c4e5bd1288172bd22d8b76e64b92d95d5adf2d55e732349956c50240aa85fd2b96ae92d9a96e923ac08689203860d1acb2e4e935073acef6139825bb09d99642b4c05465b5131a3cf5c41e93779e11179251aa4753d71c34552b47914df5b0e3da3579541e5973cc1e07e300b9abe61e50689956881dcd5bc26feb9d856d9376403bef2631edcadee6b0d1703b9c35d60ee7b29be2673a3421d66e0ed5523b2a2f42ec38afbd2d938a4be643ad15575177ad9ebea56498048d9cca920176455140c49ec52acb1877dde03dcad9557c35e30d821b))
(br 157
(pk 6 16 0x8c8acbf0e98c50adf3559ce88abb7132ade9ceaae4e60542f0488e70728b233d6c7f3d21472a2b95528c120dbc8fca441b0e2dbb)
(br 181
(pk 8 22 0x3f87cb4457aacf5b44606e8ca2cf132acb1ce5fa3c647fd4a32f83613271a99f8e32b903d8eaab97a9de8fab464263f8d54671e376653b4b55995d2a3c8edd1fd5515737a8d44ecf1902552c8cadac7014b1ac22b658bf1e95a95264298c73c7022f99613d12b8fb1d847911286428c9e870368fbb1fcc8e7756558d5b23c22b2a5498cae5f6271e5847f03d58367784d55945b776f)
(br 191
(pk 9 26 0x748cffe8d44eadce020d9472b1c5e7655a27da2ed7267836c774ae4ec38ad3be8e17a8a20556b93b11a3e4e09b9d6d02a39748d4c60d9d88a7abe17f99fc5fc70897ae5ebba079633d18cade3bec8fe0e96131a95d8d9de39115087ffee78efc71858f72f4e69db786ea5d22ad49de764e0141d5a779e4c58a2997e965a94b1c4f942363cd1193389d8e2f3bc768a359dec713b2b16e52c75657a1b3285f5657ef9be45748bcde67815c83aed2d6f63eec13746708feeb2d586ff9ce31556c9cf1f6e3194cbf45d2c72dcbc1cb90d88d46274b1a1eadd02df7d9de961286b079b0986acab1a4139c0aac74e6354ad423cb08fec755dbc390897b0a896ef4c656c8d19c361126d85de39811aa879e73ad33c1b015430e33b75be7781f3dfd1151afe67f123d7c0d83879f75a028db95b)
(br 201
(pk 7 24 0xbe7af31917b8aacf50eb21d095eab29d64727d1790ae2a32716e081ee4f56f86d51fea40e27023fc361386b6c98e821a0f942c8ee786771ab49b17a56b233cb2341b9890aa5b72f8a6091fea27dfb011040777283744277647d042564717b7c221a5f8151e67d52fa7d06cec4ca2778c839951f3ad65c4261a57494ed6d44a8b8fffeae42120e1)
(br 186
(pk 7 16 0x2ac0d8d04a3fd5738fb89ce048a9de1b3b2fa06e872d13fa6a06cc86e1e4378e19dbb4617c1558bf441bbbc94cdd450dc5312942ed55e8f4c7928718e77afb7d56f51e90af50e0bc8d13b0fdd8efe80b9a50e0b897e570cfbae71155866abafa32eab20eaca668c71bc117b9a23beeeb8e1)
(pk 9 24 0xe7f03a53823a49ce3edcbf0c7560a0741568ff54ad90eafd11d79467d147d1b1c13e2329619e8a0aa83c392dd14cf1e46e94f06b64250e83b941d1b9178c1d960eaab23a5af8dd8fb6956b72db460fe264ae6b404945e3e4faca1ce3877a7184d8eca6faf91f6ee20e971501e3c0ef57f5c9de5f0d07ab456bd82731d399925ea3734850d7a9e8cf6f2c0121d0ba2a1a39062968fb73fad83596e731aad95541c7fb78e7ce73c74547b9aea5b4d1cc7ad90bf7562b376da11c3a56ca096c3aa38d2e1f4c4a2825f03a5ad862071558d56a3a2b74ad738f0e8ea5b765cd5b5d23af3a0a8e1d69dba188335d5cd5ae6caae6ad4c53e945d8f6f2883a12af7db743a96aa83be64b9a8e9d6156eb7c3a6e94c75ab4973cd39a78394c90d13a21f49466b743a299eb2a8ec7e26f8d690f839971cc7cc1dab5f463fe8d673c92adcf1c0abe8fdf9ce71fba43f3a51c838e0f54aabf36959)))))))
(br 101
(br 137
(pk 5 13 0x19af22f5c6f51183b0a2aab17c5aaa3c1b)
(br 172
(pk 1 0 0xb9)
(br 159
(pk 8 27 0x39b4e5910d5cb7dc62f5913cd5c46f0d7a96a429cc365ce9ade2288bb87e1c0ed371814dc0d8e8ee118f69cc8171f2639e5d181c2b87b975d1e2cba8c8103a1b5097234648f22776725fd8530ea681c04793ac9aa14998eac073bc0b1e7f19c451fead2cd3771780a0c1b7a63bb258758f592fd4237b889e7d8ea4ce2ee4d1911e44feb93b06c041ac62f313ba2d)
(pk 9 33 0x4351bcc61c81cb71ab45e836f946343e96a51b3b28b139de1be17a28b13f30d07f54cec7044589dcd1c868a58d29d2b17aaba84eaa96ef398e9030d8f655f0468d0328f887556acc70b1b296aba60b010d3214857164902b1d25aa3940e8cb431dcb2b4d5ee6f5bbac85fbafb01a16778e4e72717a58b5baeafb57b8c6565121b0b24e32fb3bd56e33f87222f139d7c4e632aca649028d45ac73887e490d0934650c645b7c5a958457d641a5205506a1168cb8f74e755e99de773886c8fca0d4be33347baa4a57196983b88b406588a7f3dff633ccf5f5fdc6ea522d6f97e05af9258e356eb9c0947a651e57c814eefbaa28c0aab4cbde86474b28d438b555253bc6473aa1b46dd5589d658ea14484ea4aa44593f972eee37d9183b86c8a22816e9def4e356e62f118cbed2d72a3931c5efa807c931e0c6a2f7ab95bd9e16058163a0d5a27815030ea3d264d7daac5f422c80938cbb))))
(br 171
(br 86
(br 120
(pk 8 27 0xb711a3ec33bc68f41ddca332f5be4ca5a1308cee77be6096cbe4501b65805d8af06db915f6ea54a71b23ac548af951518b9a57caf84ca3975448e1c804f587e9178b5465b895b4bde5575e6006e7999c9af5a5bde0d178b418a12bfa584ca5cdeb54dd5032d8dcee430433d2976553b77bc9e3ba596d6e7352a5a8c4ea27aa1aa92010046afcd613514e8cd4944326b282652aaa126a8be45a334d67575b3d2cbe5b3c8aac322b25eb425031cdbb4d46272be88c9afdf1edc97cb65290cef14b913eb42bdddcd471257cb39a8fb481b10ff2a0863951a52973bb4a59e4b9f792d791d)
(br 160
(pk 8 24 0x2200e1c54a1872f8157ac5e012597dd7cdf2e21ae51d57ea30e3aa8dbd79d80da02a406d03f13bc7c297a6596e68276923a8fc1d79a772adcf4de5d947cb45f3ba281cb902019d3b9dd1c432bc056f946a5f3abe4ce0c44e77c13b9d8c3ecaa43a83ed3bd22835a301392bee4b9326df7c352922a17178bf5e776f9d806fe078ff12fe73522fe53e2a5229d526a892df578c9724312408055f2cb63ba29db183f1487e634148f5a3d2da1c44ea67318048a633aefabc85e08a1a919a819dd5954be963b947aa5fea64b2a7557cca6789538228eeb5e45a4b218eb1f96d0dab46d3b2a6ab5255911d)
(br 190
(pk 9 25 0x1be02e2967ac8676eca8cbe554e9dd2b0fcaabf3b0888ef48fd108af52495a89258cb94101370862673a912404c901cf00b9b3ac092910c66a6bbb3dce778886bd6131b8e4037f7c806595e92296e5034b5f0b5b7a25c8e9728a2563f4b3a90d5a30d730545341ed55f2a874b25e18d394d4aa2af22a68b75fbb81ca4bea535126b4ec6789e482323bd411bdcfa5f2d43a964464b9be706cac958106b7d2bc6ceceb17ba4a475a394827709a8c81dbaa6419dab216560546f47c95ad495db99f5fd5bdd910a0e05495f3a84be2f1a7603e19a872a1a309a4c1a83349d17492c26a18c8cfecc101aa1012997e50b3e84d5627934edbc9431b46a32821d286eb1c5862953408bd360879eee4ad24e2ef20dcb28b79592b765ef389590e7413a22574abf46d275d78d80e7920991aa4c35cea51b)
(pk 9 28 0x735bb885bb9243fc4863ad7e16e7dcaae64d896296f44ec218994221d4fb20496e0261f168247285c9b3bc6a822f7a8f9a184a758c84c75e28eb8d9acb76f96d46968202752fd4a4be628bd2ff11ec2e41ad2dc9f45c738de541eb9c73c5465596ad732f871e898c350c436f397f28f4bc35e92dc8c7ac630fc98f49c7a4b0e64717a444622386ee319c40ade4720bb9d0889bd95297908f48a33ae24d462e6ef1271b56c89bce036a9434126d8a8dae6ebfe87a534ac06d4b4d2d955925ac5e5441a52daa6c510dcdc5d4a1a320add1b6ac4d5b87ead450a9c4a958db9a4c38bc4e559c8c839f90d47d5aad922735b424771253556054ef73738bc4e33c5a6316dd9f72696fbe26712daf80f568c71c316d34c382a32d3539ce9892145aecb4ccefe8e74d1a0f236889b931389ab6320570408c31689f2b19139365b1340ab5eb3394aee779568d563bc10989b425be37012d8b64f4bb737d2d54c3e673baa845a5f39582a30f0b805a6e7619044cb6ef3c517eca9))))
(pk 9 31 0x2f30d5f2cb668675b730eb48b61b24b8d5a5f39d871e4b77e792c4a15a70d8873c0f99cef4797c7d0366f5180f1e7533a8c04dbb8ae564054c807c3b77151b8d1f561eb843e0d8a684bde5f87010fefb8dd9296215c8530fd12c4296df3229ab0206c095c92b166e408bd9ea324e98e2590128637abd6e1da733b0948bd5a5f1acca872802be110156ac938736054678bd6af51b4ead5b94a0403c6710189296ac024e4786b463f01dd5f2493587f4227d5258ef870611653b84fb7a228a243e8df9ee95194b2bde27036f787d6fa0d2d9408cc98b796597f5860d8ee3bf0e24ab46618128e59ca5280addc54675525a5176012ee11db91413eddde1df12235641939be45325be520d492d6f15074b426c1a2aecb637e2bd5a70cb2271bf13d6eca11d59481f021aafab4890874a5b297b251c9e22750cf4752b28a642e356fff4041b1d09e32a2e02c25fbac1d30c3fbc222fe760cf789a1b2ca954dcc1))
(pk 9 29 0x9c3f964dc2ac9a7554f3d4608d4be1f8e849a2afb728e98a68c6fadc8a8344238de1d19519feb9651aadec70e2ca8fa84577c746557bb95e7f5b96e3f3a89e578eab4ca2f7aea8ef8e051b87c303b7d54b7a27da74a545ca21d6e75b1e084f46415f2883aaa5f076e60973466f9a83aee5cd69fee37a1ac8592e43aad45d0313d91cbf02935fd6ec132d66997d252fc53053ab5564d839de128d50bbed46aa32b95bd9586f58f0ee6baf47a0ab46a32cab91391e59e361c18b2c3719dc4f2b5c6325ff5bec6e14c778823aca3ef7a4a61abbec64cea68a7c43a67419498c3f551fc9208f0ebd26128cb8c4d8271a9a3d472c2716e6aad7d84a773bc3ea88bc4f0d78a8c27dcb4c4f9e679930c61f5c0a924251aa06f569cb9d559d7824e8e9f65f9c6ea573ec740e67698989d63ca98ecb590b2b77ad42b694956fd032fdbb1e4b23eddd572ab41835b))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2.result
