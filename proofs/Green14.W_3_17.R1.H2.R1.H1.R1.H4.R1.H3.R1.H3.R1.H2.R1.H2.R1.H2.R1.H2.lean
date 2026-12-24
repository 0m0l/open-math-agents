import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2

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

private def cellTable : Nat := 0x4002b6000ae7d9f58001f4003b2001f30000e80000c00448f7bdd001053daf61f07acf8bd5000ef3d2f41f279e00170799e53e6f24002c4f1bc47d1e18006640036a001d0779dd3beee400138edbb500042800449d875cecbad000bc8006a400190e9ba50007f3a2e81d473ceab9c781cd80031c000aa00046729c9800159c871e0010c719c58002a9c470ce5b850004c8002c1c06fe001526f9bd382de400362001ef001048000e9b86dcdcb6d000f580088400438d9b650000d800059b06bcd8b5d0002035ad61b46acdab55000f2800129a869cd4b4c6e9a5800559a468e000bc689a18004f40037e0010e6799d33ece4002dccdb3468199376cc1cc65e000b7000b68002b19464ccab25000668003c4000ba0001f0001280002c004560000462989316c418c61cc6b0d000ff30ac24000c8c1b046398131ec0400232000785f97d2febe1905ecc8af500050800329785de0018b000b42eaba1765ccbcae5000718006e40039a001c45b96d2deb64001c8b5ad45c169800254001f0b3acd000b32cab216858e000d1000462c2b040011200053000332baae15e56e0012e569592beac4001d6000a4559552aeaa16254cb8aa4659518006cc0033ca7a9d0005f29aa64001da001bd0008f292a4400120a3a8c52945296a240027e000f700074282a01424fe0003d000188008393c4ee000384e93927a9c4003c49ba6d0003826a9a40035c99a650005c2629813e4bca1a5d000548006092c4ae000b5000c22529412a49e0017d000ce24a924002c200148489212469012647c96a3d000438007d4000648da35000f32328c4000c48ba2c471158006840034889a24451118005040012487a1c4410d8004cc0031885a15000bb2128410c41e002270010a20a8240002a00228409012068040042e000283f8fd1fe7e40040e002023e8f91f67c40009c7b9ed000221ea7a40022c799e50003f1e2784001a4779dd000a71da7640018a000f43a8e98000b40005c739cd000fc1ca72400098719c5000351c2704000d86f9bd000c31ba6e0e836c759b4418d923a6c15035e001730003d8006dc000d0699a4350d11aa6840034e001aa338cd800650cc32c679950002c8001440004e000190000818a624000120021f00003182604004585f97c308bd1865e0c62ee0003e2e8b918e5c0c82de000722d8b58006b0b42ce000a62c8b18002ec001445795c2c0ad192564001820008b00041152540aa29e0009f0007d14a520a628e0017b000d1800708a027c5093d0006713a4e0a226c55935000cb8003809825e0014c258958000d4003c049925000ee122484003d04791d000f68007c4000560020c22889116444003f84390c2308511a424003a60013820881106404001a83f8fd000b50fa3e0941ee001430004d0f23c40028e001c70002d0ea3a0761ce001741c8710ee384002ca0014b000470da3606e1ac378d41e869132344001020006e198658006386418e00021001080c2304003ec2f8bd000e70ba2e40009200037000fd0b22c05a15c2d8ad000c80aa2a40012c298a418851800604001b02789c1404d80030c002bc25895000ac8005704811c2488c130458006ec0008421885000ea082204000ec1f87d000c907a1e4001b41d875000e5800768380de000600d83580017c00046002230010d062184004320000e0b82d05e1640001a000000a8298000482809c1584d0010904a1203208e00205001000421002207e000740781d0660e03406e0019a06819800624002fc0b82c060150720a4001e600110048118003701003e000b3000eb8007200c02e001c0028098004d80801c0680c038050260204400c3380435801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x24200500000000000000000000000000000000, 0x40059440a80000040000000000000000000000000) ∧
    ClosedState 279 (0x1020200500000000000000000000000000000000, 0x4005d440a00000000000000000000000000000000) ∧
    ClosedState 279 (0x20300500000000000000000000000000000000, 0x4105d440a00000000000000000000000000000000) ∧
    ClosedState 279 (0x4020200501000000000000000000000000000000, 0x4105d540a00000000000000000000000000000000) :=
⟨(br 122
(br 135
(br 123
(pk 8 37 0x1d60cfe8fda9beab128e6153544d1c83c5d9d534ee86a8e9a3ba8aa27dda6010751a1445126a92c7aee1731da39bed781c361be6a69838a93098e79dd0abf804361f55a13510a9aa154677aa991c8eb3a1fccad57ece227698050af27e494553b8eaaf5587ed3153c4a25d1dc3a053c8f8e0f69bc751362a4b6ba4a5c1e13eed67ba7914351afbae65532fc86d25de2537c7755bb424af279331c66cb571a98ff72fcf5e51f957cdc7ba094c4a390966eeb3e53a2717e8527c773aee0e2a1b0ea0914cc5fbe6fcb2cc70cb7cf7f5e39ab53a4f7b78ee532bdca37d54ebcdc4aab769ca19c7f1cef66c320773b8c1fb94ca5d053a195771d5625f708f9cd44837c112a74ae63ac8493c0ff777c9329feeaf183fe3cfceeb941e5133c661d2387)
(br 117
(pk 8 30 0x26d7b563c830ecdf69dca37df9eb55996584cbf1dcc766ebb0c793cd1383766eafa7dbd1cd2246e50ae824d253e276bb94cad51f0cbd419926f369df971badf445f994fc4c18e593ce47cfe361f9fb6941269269398d7943e98e0df384eb5f233c0f26fd0cf6bcedb39c052278a8925d6e7328767f23e9e7e5055a0a306a8e5e93c6d569c43afd1c7cf7d3ddcbf3064f76a4c6d0ebadca577cfb41b632e9ea27331a4c88f89351f8cc8ce51715ac6fda7d3548225265e1cbd639895567299f71aef10eb4e6de1717ffe3549e63cff6a1ef2ab85647d9b394d49cab6389147dca32269f6335dc222792195d3947fce2f6b)
(br 113
(br 193
(pk 7 26 0x69ad393c8d41d245d643acd3f9758f15899ca1e63cfdfeab2ae1466cd50076aa47ec79caf182628f36fc8d542aefacd2190511f1927abfd678975561d1ab7d27c0aad14bc67f0938aadfe3afd4e58f492177a159aa660cd776c5d56a355b6971f8750a47da5d469df808a402714b80db61d7f95)
(br 139
(pk 8 35 0x29e53f395f6678f5ef8ac1e262a5c9a40a5f8646c12359f1fb8c38ccd91a5abd4a6744835914cca306e33741296b5f3ace3235d34c50569d337705c563363bfc1737e578cac9066394daa755c0b8dab999ed41bbdbd64830794dfe8abb8498e3a7dd4f2a86d0b9d6a57329f7883d656991d8253aeb2b82f96df02fd66f8bf1d62eff6acb298742625de63e3c19e5359213dbe1266e8f928e582ffab1a8258f19df8fc4a92024975)
(pk 8 26 0x1642bad2ee2e7f06d5bde92d412175dc99065d3e8e6d9e183337d13f7bf0e7bf8afa263fcb90466dfa29aa7023313051f654bddb0fb053f8ffd42209bbd053ebd52ffcad1f6b3d635457ef51c9fc223d4b8fd267c3f2b91f2a9defe77bc614331346a4cd1d6537fbaa4565c4a2fc35a6e09605a62fc1e3f13088f67c09526a8a4369735ec71283c5f85c6a8f423046a022ef342412dae6bca171e1484ae6d34fb1f2e1377b4d7315a58c9aa0c913e89c117e122a46c7ddc2a118a8b8bf63d23d6f7ca6ab37c731295a391297494d84f26f55dd960f0933d0a9d66e2ebb56a7d4a0956c73376a2fccdc6a9563cc09360a153accb4775d266e05ccfeb06606c6fa26ade8e439f515acf1c9e33a01d9efe0edf3cdd56a451c9b4fa71e5)))
(br 105
(pk 9 26 0x1de150bf5ab5a847da6a83559b24ee83ccf128bf271af2e90938bfd05b7a3906b98ac6abb4816d8d37361f7dea24e1ab2e769cd89c14a75435424d6973e08cabf51a3c466a82de9cd89dbcc05379ce83c7d839e4efa3ca379ff82e15b4e1d80bd64893a4b35a964d50cbf827354e62509173171ddd647cc72b506f984fb3143547d09cbf1f66aef5509c482f77db014fe5d7cc4a69d4cf9b2e8e1aa55897584f65fe8cce74bd6683d4786e446ee5c0aa54f8fe3417f89a19bd74ceebf69f52e7987e29d6a259fe30962e6a8d4adca139a83c4aaba6e3dd27283d643c67da80a563d306cf521aa4fb4cb2d4a80cdf97e12e541378cfc782b92eb6589665e766f94cdbc6d09fb45c3d9f0a64e037d81e5f90605cbd2983c9eee09cd58a0d5924dbf6c7d9dab3972cb17ebb9b7b4f1e1e49d3edeb500dfe241203693ec1e1ee91949e4f936f0de53c79366b3e82412138bb51aa8269c963c7a56bec824bde769ab3cbcb21ad9f98a979936f51ea5c02a5d04362a56bc4c755a920aa8a6d45f89752f56ff470a7655af5ed3ced9bd3555a2c90782bf3ff14de5d0482f1e512ee5baab55562ba94408aa541e63bfdca8c6a0eb97b557a58ff7)
(pk 8 29 0x3374e99e055b43a331574bdd5f77bad5678c0e38e6941898d519483ee4b72e3e4922b3d615aeea6e92ff7e5bf3978ea4e5205184f9d9ba205c7375ef8ad3e3f1bd64537753027278f38a49953e408ac2e4638f294894a6555cc8fc5323c91f4945155fddeab7591995ee72098f137d4bbcd64578c8f9f199ed3959be58c766e5f8af8151fdf8ccb3eecf743bffd506eb9954fc57ba57c360e6760763eb9e8ed79af23e2bbaa57dba6432a6392ee2b13a7da3b5eb99ba653582fca195219535371dcc7418af8b9810faf3c4d9d94daf2bd720bf682e81497e45f84b506c2609692d159dfb4709bb57be793c6638efd6f75ee8edea6072ef246bca1dc24d575)))))
(br 139
(br 123
(br 158
(pk 8 33 0x4e09b787d17ee5095f471bff58e5af347351d6b9d60e75ce9d7dec4cacd3fdd46b5a0d9d6ac6212cd6bb5eb241fbe0da983710a7f06e2e12ae0bbecf98792e26aa10a2e6ced5caf7da57f9f60f56f5f1c27aa8ec135f1f2d70387d01efa37bfc7f1b166088906b59a5ddf9ef19e55df5ce2ad795df65687854c5cecd96514cf49752a8abad1b4fe378a9e57d2afb9915441e3bad25aff7ed)
(pk 9 33 0x323e240b5fd65726c8c4e2fcf9beb38bdbd7329906650abb9022e57a74339b8aef71f9065319a745ff1da8ee6f98e124f1d6cb2638c21647ac8cf8d93f45eddd7369c5fa29c74eb370db2d775d545f5176a532ee4a75890c9cc17454f3f2df0cfbb108cc8e6f7d562531c2e9d2bbbccd4d93c27fc12aa48a8fad1fcffcdd94ef751d43cf7429d649fae702a9a3f4e9949df77fbb4e7ad078e67567844df89524ff1209751cdc72abb4c71c7bb95737d28c5d67db9c737b9be4f7be252b8443ff1ceb31d7d6fc7f419c63ee741b6f88cc75dd3c2ba35117f8c98889e2589c70dc4ff72bc573faa8f5411551d8b848a79ab12ac5118ae5fd58feabdd57b412edad09ec4c74556bdf71d5724530fe0e115b55a1d80f7369c667062ed7955f97b8e63d558d62894d6d28adbbc9337dfbb4df3275e5))
(br 96
(pk 0 0 0x0)
(br 109
(br 120
(pk 8 24 0x831e2e30ebf6c977272ef9d8a84ee2029f99dddf1c6c086441bc54c53031fd3ede91b9c0671f28e3b99655f2997e59390aaa59e02d37488e45602bc4e5f99c615512e9f65c9ca4c7aa452853677913bb8bbbd5e73b0aff59a78e075ddf833e36a5369c853b977638d1e444c6ce56fbf8cd9aaa8a44c72224b972cb1315159dd24dd9e11f23e0bd6d54794cdf32f4e028d954771fd8e6952973f6ba7591f60c7282f38a5cebd38e47ce4eb0fc9cebe5bba31717436eb6fc26df20aa906231d0df1b535dc2224351b375cba507464066f8ee39bdf1f894a68501)
(pk 8 30 0x1e6f717389fce56381b63c490638f47411e8742fd18d794fb09efe46172c733b251533647223b8bf06ccd8934ad12947c8acf0889b77b950b8f0a4147d170258fef01697ac82173abdc1b092682e3e99b05d44265163e8f0380ec738e4a6e8e6be18f81c5e754cf729b9824aad2959e466c9b09bfad54b8f4fb29171cd9d8fc4a9f5cdbd537e537449e5290f554c2ddc927744ab26ea777e63fbc63dfd77089f66794f58a6098bc2a32ca4ba97729fb924a97738879c7f29bab99494ccee9b8ac8c4b14260249d288cbbbca73c96fd8a9667c9b13a48b3a71e23c54dc69f491eb2ca580dc0a91ae36533f31efcf28e34575bdcfe536fc835cd7ba0723ebaa1b7a3455cd44bbebaafc1ae68af8c9d7bbacfebbfa466d545da99))
(br 120
(pk 7 22 0x1c9190628e71b4e037cc71ad1827c8e0c74fb172eaee6382e3623e6456ff56807d20744b3b1ea83d66ebf35f47c20f4ddc9df6f11f57d55f8e56577299e2fc1adc8ee1dabc050ee5d47d9b31c3904a3e36d46ba5)
(br 108
(pk 8 23 0x7594b34f2ad5cc477553faf132bea720d3ad2b727b8d8832bb208facdae2d434f65f96b2456b529e55583c176f841ddc94492bb7da4369d75bbce0d9d919cc51f7da703d93ea9027a260522cd450891a7d1cce20f129d5cabba98a4eb15d93880514b28c4a1107878b5d2a9b905beba06d3ed2d97b92c1eab1cdef895ba69455dcf27f8b9f65c8fb13679efb4e07920b814f96b8f)
(pk 9 30 0xad0a9d6245fbfd4aee11078e67c8e4ebc785405c8fbfce3df8e47fd6411b2790624137708fa97df7847c486e2b5a51581da53fde0138cf23d3ec7edf05e488f81ca4bd177cd93d7641aeed9c17917ff58e60dcdf00a4ad538d1804a34dbe63f5dcfb37d3e4181d04229f52573ef1d18f13ef8df00a988c29eb0ed247ba5252ee0f09ff9f63f291292eff77853fe11388ad224a83248c2b2b84e94c7a9d5807053afdd8e11f06eafaca7d2449a50794f58fccf2b9194ed1c0ef7dd46ac7aa84f2bce3134123ea42956bdc719dd5118e5298157c24d3145c604c7c48e6790d8c0d694e5f95ae22bea64d59ee57233f18a3ada79089f671ab57d415cdf23dc7e8a4a12b9918e86fa9f98261f2d9e5c4d1f11f77249461b5dc17573c8e3a51f8578bc534bdd4ead3e727b84aa82ed43be5))))))
(br 123
(br 163
(pk 8 26 0x5915eae287243bfd07dcebbb86fcd2aeb4f7af995ca68eea0f120447a6386c73ce075781bf9b56b52c98f1cc79c49685438ac4bdddae4b1383c7a11204f88e63e24ce7357ecae7c6e39ee77ce28a450dbae3ce3c9b215cf9654ddbff3cc7b7c1ceee4a2be73302cede7b4eeb0780d17951b9937ea6ed39f125896c8eb8f6bc3e84dd7371df920ccb2cc71dcaf279beab1d8a6833a76538d26c9be1f48372a7d9dbcf65a2a37758ee2fc9e1257f686e8971ce0c721d8df0dd54322b50a391362e3ddc732b71e66c13caab2bdda15e7d5737)
(br 109
(pk 9 29 0xc85c1e69129e8ebbbd43f75bd4257717439778a1aaeb8f2ee8ae2250c90e3269c5cd51febef533c6f8921fac6d01f28e5355f61be246d702037aaee3794d15d68c3df4b0963cbae38eeef1be480eea31e1dea795dc061133c3debd30d508dbe793ed59c770899ebbc92b249be531ab0a728df759335b7a75bc927dc0e5305ceead1bf3a490dd7757dc7391ee1b5dc4a3ba74722b69b8e4f31e37b7c26480d8c9314a6aafabbb8efe1aa1b8a455322f58240c451979e4d770957cdf858202ee58a87411cda39720992f74f4fa377b7ab4eabb954938f06e53cb09edec38095a912eabec8cf25368e82bdd3e6c1c529063cc280eb26f08319913cbcc29ea8e5c75df5eeae671f51c7951bbe26b150cdd524629755f675b02531734e5b9eb71cf237a086ebe06dd45771d7bab98b86e26e7426de8a9ac2e8aad123b955a8038dbe22312a6b2dde6f9d4cf1dc9e1f4aaad0898f15c5129f604c5015dcfcc905c4d64e61abad7c8bef94cbf0073f9e565776de0ddaf4fbd4531b374e39e55f6bd653e378a91aee5979e071b639d61bdb7996a6bf2bef30a136787d20df4ebad09b6a6ea4547ce95aaa01128bb8bb947363ef7c79b2a3f1e3ad3646242235737)
(pk 9 32 0x14795b25152e357750e0bb943c6d7a9e5fe032e994057680e6bde55278ff49326a123b8beda3de0df683699052e8af9f9922b75974cc11834f078ed6bf78f3f8144e49e529bb59625092798e392af1c593203413955472873b92ebfd97dcbb8db0a3dc1eaa5d02a1fe60e9a97275095942975defd9c4d7d33dcd5463a995dae54175aac0a2af1c4a079d1c65569a14469eab352bddae38d46bee7ba45fe69939a9dcb94f8f1eb99eea61a9bca60e5dd243caa6f9920fcd5c13f691b9473592ba1c87ab1297e4c4132fce6e125578f452c9185fac33ca9d2795443e3c06070f1a9c9149427a6cee4248c066a93e739492b23f4d999f63f814ed82222313832d5d403e3cc7b4775aee2b01990fe65ce556a1abde71cd467b46a66ff1fed39af39d44ee381e533f47ee7d8c7f78883799823f8474c7fba8095)))
(br 99
(br 121
(br 155
(pk 7 27 0x626aa5df94f597b9d7f74c0b677be071f1eb83737f563b845db6236188947c4685911fea50b1b839ab0d91f5dc9117ff48eb47db66fc38a55a4dabceb10757c72a892df326de3c1b191ee1b1bd1825480cbd3027da15fb2209ff298a838c8f580c55fa55195c9fe40b8c3253ae31f652c7d938c097e190dcd32431467dab5cf1bb5)
(br 159
(pk 7 22 0x1b1158d3cf566f3aeef7db3879beb1158ffcb9149d66a9904f1c8abb951aebb5ce2a312dea758b89cb90cdcda8c63baa9d6096fb675d9c65557973192991b1ff93ad159a604c6ff63caa4b2bd1f7e89456ce47dc71dd766eb1e6a2959afbdf669811cca6bb8a954bf18f84fb3b3c526df937cd9d72457aa75abcc084a8fae6399574a7b8a84d4b8ec785fdddef859e15a5ab)
(pk 9 28 0x21e2f582fa36a5763b93e2abe264d8bfb2399be57aac7a20c52509c9076aa5dc244e46e9225223bacaeecb2aaa53f70a0d8c95637018bbfc559abbf5213fb80fae69d8cab8724e94125f8c6ff2a8cc50e389eb3d15a23acc9963b7baee63155937b2197cc4c6f31aeee2031030e028cbf275ddf0dd7c3207533ee9d60e71bf2bba37495d8ee830de033ac06a4c6495e62bdc6f704c6eff69552aeec19eab27aa47c814fa128ddf904dcc7e36ff34adafa4aef754122e63701d89baa2e2a922fc9c41ebb54652271cdbd5cc7a2ad2a30b82aec772795e1b75a37b2ab25bfdaef7c4adf8a4d5658bf43a7c4c6bffb4b2505f610e4a1389e6aaee2e5dcc86aaefea2fc10227f5298bb5157fdbf05c6243e586dc72eaee78fa8a52980c47ffc48818a03e95192d3e82852f0fbb2138f34a43b14fa9713ae69f21cc6e398113ae62b4946e4a2a69548a6088ba5bb905fe5e09ec8ed226949f27a6537be49326941c8dcf14b8b8c78f11)))
(br 169
(pk 7 26 0x4a1737c5456cb454917e29bba36fcea6309118914d8c8acb96ac7c7afd05eee8a5225014d5eb149aeb844969f136921712de8943f35524969f7f844d2a89c5074cad5305c6a9304819242e4e31b29a57d84ed36afd8721d9e5df1e9d42bdf)
(br 85
(pk 5 11 0x1fa630e8da3b8fc8a13a04789c8f51a8f0d5170895adf0d555)
(br 96
(pk 5 20 0x4b7993994c1b5d770d837ad038b3274c4cadf7d29ef7d00a377be1769298d5)
(br 90
(pk 8 35 0x249a536c9721c4cbf493fe94dbda44f3a142946853021dabe279119e7f136bf51ebbe6045646872fd96077ff3bf453a60dc016964a44ca06fa4e7758dd6812bef3cf9b6d2a1d258c490db5f9452247cbfc78c7f321d5c2bc49d2b1e09db47f9c3b0e644e7ff14cf81cea0e75ecb995aee04f1158914ddc4eff1cd3e91691f826481cae46638dfdcdb092a14936cec7d22d34281d966306e9f1563d4c490133c57df1cfee977cdb39443fe1549836ce8adb17ef9ab5ee8c4654278f2ba7d044e2e1efb67d8440e391834b8aa44fb0ba9119fa1427ffce7b94c904b537d4538b4d0a9201057cc3a931503e94131b5d3e27355c7)
(br 72
(pk 7 21 0x13c8c367f4e854524c06154d86a8a45c64368c46c7ee8506df7291aa4f5f404381beed8fd3beea596c7a143f3eea5a8a9fdf219b67b063ddbf2bdfe00b6efaa50e072e99856cbb569a158f7f99ff318f324f306123906ebdd2cc6e1b5ccdfd297d017dd22857ce0f3b8e55)
(br 117
(pk 6 23 0x2fa63edb592e4578f98128892ceced2469106cdb2fda85fa2c6e1364c7e0a359f06e66fbe071ea267aa3d7fa0ed8bf5802623bc92984724d5)
(br 109
(br 188
(pk 4 7 0x47da892a8f4fb491a99)
(br 156
(pk 6 15 0xda4e0ba629cba949259a720cc9b7ae137505d1b9c9b6c613eb099f863db8a36e2c288bb78f)
(br 108
(pk 7 27 0x52ebbb8b95f2ef9722ab3d66e9a4041d3fc642aa90af12447c6c8775c75bd5678f9b0bf59ba91d3ab5ee1d6ba37155cd365d08efa1d7e32e5df1f83b28dd77baa593be0e1b148ad3703a41b5d4dcbd5deca44adf96a492502e52db6a92f7c7a256fe28fba59077e48fb5706036d5a6716ba48944e27674a34ece1569514cf3e2ea917e5ef8e63517491fe3c1705f1edf)
(pk 9 31 0x15a0378f98c97b6557e8fcfaad2a576cb3360b957e41b011dd8f1a573948ee63db1380bedf3bf6d713a9a13b18cd777ec50e8274c5694e3e8dc8f966285d6888f8a94b4cb913ac935dc26fb1dd76d4cb6ce1785149a64c222a7dc887aed895698d771ccfaa2ce276cecb1e804d5238f1f8d748130e98d1fdb05df6bb9d436d73f8fda483590089d9fd6206373362b7f545f93cf72251add50e8447a35607aceb39acbeeb671a8d802a3e2fd15a57b954499e85375b6755dc36b2d9c9ae6097ad060dc540965e98cdb5452a8ba32c9b627df1498f91eda9835beb7ad9d0abbac86c830951bf3d6013ab5def94da5048a3e605a86c8337fac26faac794d47ab41bb4af7d1bbf20db7ec794da52bbfaa0536d5a46ea5f9bab9895ee8e6be0e44c913c08fc8b2d77291769aca151aed8feb00a37299d5aef7d25a507))))
(pk 9 28 0x64463325a63f4d81bcb92ecf3ed77088f50080e6a80c25fee04fb4d8fe96bb98ca88e29770655a3f695cca6a6ed4068bee0a31e6bee7b8b98d1b84cbf1d6544bfd0a0ba6cdfdb36ccc3909efc39848bd4bd937c541709198e55e00499aa7d85ecbf2398bf5d848ee0babc173d2791f7599b14375bb609efe48567e35f98d7492464d5140611658bf0bff825246a8a9a7fd961115aeeb542e7f160c6d891aa2a110ba6c7fa6850264524350732129aa2fc4dbf6032cb51aa2fc5ccea85ffd1a90b47ad9a3543a39f737caf389ee5422ff429f67f829f06c330706caf6f3674496df8156e41b81df92e4cdb7c20cbeb512f99f646265cbeeb671d6084ce453fe594b2c8985cb50dbaaee3baecfb1e8acf81c03e3cc85f9cfac279286ac78ad02251f036df5da2aee751dc9f2437e8a47c567f20c9eff41127441bf586d730bfb2bb8f5240e7dc6fa5)))))))))
(br 101
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(br 155
(pk 9 34 0x7aa372e46aa444d6bdaf56274b9f15cc567533da5a3b344acaecdf19ec4aa294e71d9cea6073594b8da6568e963f310e6cf3e30e7c74ec96dbdf374e78a4653322788fa74494cf267ae62b59311aa1d8c4c8a63bb8fb66923ecb298eebdd5cc3b8a0eeec94091fb35cef7c0f9267994c0a3e2c8964b7eeb3219d28eb196951bf58f6209739aa3113db871881d633a2947dc7492a838c07bf5371b5fe37995c72ea8d10d8acff07b2d201b3cebe71cf658121f3491294b13a3732396a7b9d55f1d6753759b671ef7cd7531ac6e3dccce98e66eaa3b95e7be8f93d9618c397e3ac98c9be2b03929eeeb5a27523e36975a50ecaf2a890c864938f1dcc7d72aa159b93dbf35463d5994ab0a7593a2e4dd51ce324cf7be9d12a28d54bdfb1e25f58d63742990957c770277e66f373dd5e694f31c4eb5750df3b8e0d51d649a94a37136245fb12374892b3706b924c6f17e7183c4a5333cd4af42e93882664fd5613cd2721ceb6d919a8da4cdd14e28761d191a84be6beada521d4e8ccd63bb3731db793ceb37a1412ea7ba9c11f6a6f8bf62638ee4f1c84b37d27ba37d288f94eacaf3282bf9a50c8fd247319b48d5f7ed)
(br 121
(pk 7 24 0x32d29375a2b7ebb9fda71bf73b8ed5774553d97be251c8df15354c71dc5f8e6149aa53b1e7ab5569b7b7e019938dfe19d292d8c1aac62429356ec2914a6c4e454613ffb18274a36995c76b89a0b9d3c1ce1c651f2bc1711f8aad31cdf2995a53b5e6f8cb1b1f63def82763cbf3ba32ebe38d57fb5d77ab)
(pk 9 31 0x152b673cee4a61b7be3bb3b63c562ce8ad9c5cf556ac89633fde41d6b5dc8bd675955a8c6f44f9b263d50bbcf128d4acdd04deadf12a9def9d77746efc82989b7d49aa29ff321aa15174609b529079ba4b15a28f5fe4b895cc8bef918e51f1b38b99e719a9ac4c0ec535429fac2bea76a9cf3f9023d13258aec95f6e9aef899dfbe7068dceb0c0b5b38f1aa253263c9b1aa3d69cc71dd7712a2aed4ceb4512096637e8b39dd538ee7186c9ececd62e129d63df90e91b7d88c41514a67b7dedee512bfd8fabe4b896cec6316a15c7aee466b04933672bc9d47d9b14bf04a37312c8d44d179cb2c6b69beff3271e94caed1774526c813e2277f894dd3231bf4cfc7848d531cb9898644535f5ece35456c45c33ef904c67746e75dd8c7991cc257d45ed05cca6052e9f4736951f0262e1270628e2b7e5a9947311fd2894a65f825bf0e25c64af23e2e196b43b1e2931b1e652bca3cad713a377fb4a7503a5f8a9d58f1337def9e21d9442e8abb918d512697b5c7ab)))))))))
(br 117
(br 163
(br 120
(pk 8 26 0xcf19f3e7f86628b3eeed7a8f0891b6c4e1f41e75a8f2fc4ec8bc4a1984d9e243dac837658ee3999ec647c79835af7cc8fafa638cc0e3baad9b133b98b027eeb851647d04670c1a250930ecb6c6d51e6356bf82651b262d34173986640434ec67181dedf7451db093b96189b8735ca45834c8059a3dffd987eec8d0e49ab479accb37772bb43aab191ad7131dd05f97cc5b23e3cdea5d3fb5e036eb342db183757)
(br 174
(br 192
(pk 8 21 0x37c5b77b35ea3b63e6331c333c2dab8345b0d8bf56b5e6257d730cff8c1e6ea63af8df144835ac6012fa5b310d0698fa9eb153c7530e4ab4065cbeeabe6b0fa605a82657779de020fac080279b2cd6ea6f93dc216c9b15fbe600d1e1e62216dbe632bb6cc0fa86bfb900e683ee1f58c6dd3f60c7af7519bdcf557d56b87adafd7f187d573d24df3be0f316dafeb2e9ec621df1af5c33afdc01cd0dff7f5d6914c75f9f2b5d64fbb9ec77d864d93f165cc66576f893fb6ac628e989874d663e77cffa95aca4f24bbc624f26b1f1bfea6b45ae4624f8208a09fd8f9815cc9e477722a0e58c434043dd6bdd5b0e804d6c3145eecb2363cded)
(pk 8 23 0x2f0d925e97da3c5e2880934cd2666bd95c1e17edd0a24dbb89e27898bc77cb798944361f7b5187982f26c97098b0def9d5065dcae4feb003a6cdc7d770d9f126976580c1a119f232e45e51f513ffb0efae481044effd822dd0af5f8fe570d804079a27da230097e5b97512435d1783337cf11f58461371f4f97e0467c9fa8ffef83e29ee4f8b0bbaf55a635cd153cb9619d49b28ed8020bf266307ab48d3cc718d6c0f573d4bc2f7b86d5af6df0633cdefb2c067b77b375f8118a4f31b9451bb9251bac36047f6ff1cb94d6bbab59a27019362f51edb3cc9af53747625c9a27ebfa941d80617e5ca5dbd6193677ca28a2ded8bdeacf))
(br 108
(br 166
(pk 8 27 0x7abbf415392dae2d3f8a7706a6e3d5d38aecbdbd86072c8737f03a0b0da60366a0cd3119b5c4afcf8ada9dbe69dae6fbd5d68a5d66b6c8f965fc519f03b4df124a2d77604b2ee800ce6d30db5eb496927175869acafbaafa6220eef64d3964b3a72cb8bacb2c0a2d680c8fe69197dc37b09a4e36c7abbf2defcddd7d18765ec7b9f0e7478a7f50a7bb9edca1f514692e8c2349b29f774cd712c9306ff97d4907177b3a67d89f3b39db66318df24fbf8fef453e93fa6262e4731a4fb0256bbab993eeb57cfb773dafdb6ff456180ccad3135cc0e1d52df9db3c13794b98b9da6eb3f88f347f9f335f62cfb91bada6f6708d30deacd711380869d144c68055a2d56cbebd92f165709f69d6361cf0cc345b7ec89fcf)
(pk 9 28 0xf7f8e6d7e76f1391fbb84ca368b4d6c35de2c8b8a927b839ef8c5a6dd9f424fbbfcc48ce6025dc5e69d8c6b6522ff675728c7afc3983d9e92f9b1a0dd39a7d56fb99ee531ae8062be698dc48a14a73808798dfc56b34cdf731a2c06012eb4ebec7915fde7934b3177b3071cda62733cb7977adea1ef80eee0f709bec33f93e2c4fb628abedb13a48cae2c795fd34533c146ef16462b259d44e67a2bb9ecd4f9be921eeb7b0cd61d6c5b1384dc5a631b53d7d0d12b7a711ae9afb613c5b2ef05a7619d62994cd8e6bebd827805e45b8a39bacea347925e48b626276b8689270dd60137494e0c0e7dd2ee3986d3cc3419771a56c7d0353c7b1db4e1b3f63e9fd86c631c91b3e1808837513c58fdbddfedb2b977033186b4f14cd8e62e4b39063dc05748afe27928f77e038a3bf3be0a3ee734b273ca25ccf87a004a73d9cc221ee6b4e419ee567f12d8e49fb9f7abadbe22fa9ef9a00eb61b5a0d4537d8c34f5aed0dbad9a56deeb1bddec35fbdf4279cc073be3cdddcf9b451cc8375c7d9))
(br 84
(pk 8 29 0x5dcbbf792d96cec836187d0c7f72c37792d770db5dec4c7b57279fc570dd6c6263c787b6a0e2d80432db909b9ad8f778c6e22883898d19d8d7795c1c6110138fab672880c7aa367647d3e63e96d9d3ebdfef0bfe53ea9cb660f8aad9be5bc53d91e64f18dfd5b59a7d8ac7c4c5f95a1b9ebeee5178afc9b3edfffb0072cfdbd8f2b3cd0f6960e6ce3c9794f7713d6647cc083cdf2de975ddefed9284d0d5adc2e731ec629f0c624dafc8c9e0f13bdfb27523e9f39966db0683b1f7beace0dc965bd9653dd7a89ccf7f8bfab)
(br 204
(pk 8 26 0x3f75bcd336be3a23b18de8b4e48c71661b1dee7b7b0231cfaf53ab94b3659ac3927c5529676733b79259da5f91f2dedfaecea731f357774cd25bd551d86ff3918d16753743c639891f6189bd4eae528939965e3d1fcaee1739f55731e8bd24eabb6580d8f17e3925ddc096f611923ccfe396db1b9dca2f6bf7ab3c3a324b39a7741a798c6cf7aa2c711d83717e036d83c8f99abb875406ef16d76e52f37f13a91faf804731406fb4eebb96f3892da6cd078e5963d17f3eb3)
(br 210
(pk 9 35 0xed04d88d805ce06fb45f9bae51abb2ce19721f193fb62c131b9f3ab470c718d6c77b201739866333deae51a768fc1d91a013cc0f66edb7e7535d04d60f491afd5a3adcf63eb99721dde0c5fa7eeea70c7619957d27b85edce1303a632e477b27fbf189b7ea724ebbf22b8db4773b85ca34edc7ceb6e483def6f189adb97cdb5f8edefc64dcece26e173b946974edfba76bf81f8fbf2d780453cfab631f78c78f3ab47418f7ed56ce8805ce62757746a5945bd804aead89af573bbcfedf388e43bc35967f6b89e486cc713b2df8f577374fc6b9b6ce23905dfec6373725af3fd9773db6fc86dcee138b7e3d5dcdd1cc581bb38fbd5a39d53efd523e07d1dd4ed3868bdbc836fd8f83eb7cf54d3ae4ed2fd73388e4cdbf26cfaed7e0fb3e4b63c069d153c592d733d563ddec7ce27747266df96bdb914e4e3d2368e7523fe784b5677bc9354f9bad737df906f5e594596f6fc4c7773989be59313a26eb7e3bb9cafee0153bd47a76ddcfd513cae7925a49069f3836fcb79bef566e3e49c7aeda391f22edcb94eb5f1ba53b0245a4d9829f6c220f232ba7c4d35f6ab67f5d805ce47cdf3a8e437)
(br 216
(pk 7 28 0x57656661a0e2a2dca20eee66dedefcb7e1b2ce3eb9ab61dbdcc083c726d93ecc6abb97e755396586392e5661a5b15cb316e716d8f3fbbc72b372b7c595386e7ae8e37516f533da76596f3beec813026fbf2453f170a2dededf98153b1f1abeccd33e7d16cfd933349c5ee517ebb8e4ea0f9f22d1f)
(br 222
(pk 8 29 0x6ea5d9afd8993df9c3238a6047ac7c53dcc6acb5d93eee0763c3b2c9aaee4daeebe29da73a2fc918bce22763e4f0ed72590f1cb95a38d74fb318cb647c63569891f279f5440d7c63cd15f63619f8cfb0759e99373eabf54f0631b026683964affed5b3eab34e3f9b167f6cd56da67f3ecf064d1eddd16469e0cfaa61fee7d18c3c18ecfed9afcb4723fee57c1ecd739f8ce899476391d9a37772c92c95bdeaf8e4fe3becabe39f759b95be750564f8a6e9b7b4723e27c0314fb26da6cd0189d4e6058f32ee65dd726f8bc73eadb)
(pk 9 25 0x2ac56ddd7ccba45db38cfe1a0f18e3ddebbfcd8e4f063f183c721b893770098bbc348f9f8ceb165b9b33a2314fadcb9da383cd992b34f8f5bf3fb1bf2d71a995ae62823b81dce5756dbf5386ad3b19faabbaccb793c6cc7a296f2d837957627a3e75afbdbc592c9ad7ce2f53f89fde77dd8b6c67e32ca4ddc63e73a23972b0c25c9b33a8ec2d988687d1dc3b0769ed1c1458d9764ee4798ee594f18c760dc1e6324638d58d5f3b92ca78ee2dab6a7336ecb2bb8eeef18cb6dfbf2d787d2ee9e0dd761d86ac6b363d7716ebe196cb34c73ba1f5762dace7d31ebb56dce1e8117753b1e0106e1db4716fd4632bab6ef7cdae6357e363ebaa7c41e8b336fc8fc61b8b61dacf0c723f5794ea833dc7444d019447b77abeff1efedea56e3c5ec63a22677fbabee723e03cd0ae5b06ed1eb4dbc36c6c34591f29c5e67dd52c9b6576363de883a2afbdb191975def59f4620259ad8b2f61e7f1cb9566df1646b5f375b67d5178dd8b63d8d664959dddede5dce42b6cb18b62f5f5ee1a7748f8056623e72ca14ec62dacce323e010dc568a76a5763cdbc3e8bd8cfeb31cb7c3e2d48c3b7f8e45fea59f29d581)))))))))
(br 169
(pk 9 36 0x102137eb5678b4bcd52bdf26ca2ef7f9adbd4514e7d4589a9271394a224269f8d15ecc5e8e52647d1a7c66ff35a2849288a0766e6b3edfef7ca6f9a7d38898b49b28bf5de3f1a2233cc6a95bd4966e7928bf53e8c8487866fb44cd5b39f63f79e3d15b2c0ed7eeb29b37c79bd18cd59e2507bbdec250dc062086bdf76b5c3ad257c943c4ce6e4d3e8f10f23e19466313430cc8398d74b3390901e671e06ffa17472d53ec502f774fa2507bdf1ea2d3e18c4c9678deaeb5f9e42e0b87324a6a69e407bbb3c9f5f6758c819bd4626f28cf3df3f7523ce50c80c258f1f82465abb48f047d59cbbdba11f1217a241c8b99e6b25a28727e33767bc8b417717ea7da9fa7a9f417450f1e6ac1222346a4d8f7be03f51a8f4727d89b373d8ad321282b2cf24f3d89a5733c5cea8dd169266f8f19bb52b99e7ef52711f038eebb65a4aee533536f568ff4c630cc0766c1afd874c69e48936918cad27048f09123c9bc84f916b977e62449cbac4637b09c6e03cca35f3319ec2505d4cbf53e6132448f792e9ed1bbd44e63390c8c7f6fd199767c92e51c856ea911e6c7d96d7e6ebf6178a1c8a5571fbbcd5)
(br 160
(br 135
(pk 9 33 0x3fdca5d0190786ab353ed771fbadbd66e66ef95691a4ababe2d99a3f1c7a44d375f44067b83dfe3f738da6eb5847ee0316df45cedbc696e94734a880f328d5f70103d74c8ee88f4bd9ce2fc5b3abe89f19e2b6bf2ad56d47b9426d6fe156c35dd4d3a8da64ca4cd641ad0fa7f0e8ee12c0663b95fe251ddac1ddf76bc349568ee7879ef4d17f9e8b5fab499a5448d5ce237feead96f354279baec722db9cf300664a21280a73298ee61d59d499c472bb16c75193c9abae0183c01b59f83b9abfe3740ebb288b6ebc33fc9a469e13328e4ba2d9a5fefa1e20379759c4ba07289f6110091999a7e619db3373e89ee7e0e48a980e4a03af457de89abb8d61e3337401510ced86a977f73d55cc2f15ca1d5adce3f35489fe2e3fe6e2ef5b4fade9ac02f76bf004cdb6643f7ba7d490e8d566e39269ee0f4508f2bc8d1ca358c41ad98d2ef9b6dee089e45b388d53f8b8053e904c3279e44a913f453aaeed2db263acfcf719b4996b2ef9bb1)
(br 155
(pk 8 22 0x7b917867da5c8c0e1cd8917766a8b611fba7c4a49c345323553d86253da3731cb7bbd765b4739aa9e7fdd96f17e8b1a2d916c6441925116349e57c64227335406774722fd15deca22cafc91e8bf2577b7c3cff84b144664a2f7cc7ac7f19cdc9146e6faadfe922d924ca5c5f80ce3fb11819398d517e3df713fbc9b1f1c9f6dea5c5b38bf55b3de68bb620f20c77458bf669baff778f3d625d59180cb7b1eea57d9bb509e7f039fb32702e2450f28f624c339b80ffa269bacd56cf6333f)
(br 97
(pk 5 12 0x3cef467371aaeb457f83d9a3693175ec1bbdcdf)
(br 120
(pk 3 5 0xbaca3926347e33)
(pk 9 29 0x117dc0e60577eb0e5c5c2325d019be8dfb28bf494d4d60062fd1bf6fd7a26b2e806c08b8d7341be2e514682fdb35c3de6d85ffc098d46de80ce2ef00bd68b37c06ef4b9c5fb28a7c959ae1259acdbff3982fef8c09c42fca4fa0afd76531a4c1bfa237b14e2b34f7ff38648318bfd1cd24afde12a2a0bf59bbd2582fca9f359aa1fe9712ed9b65ea784e08379c82f3ee5711bf8db515d388f3fa39728af24d61e3f88c0d9355bac1e466bca34df395dd1b5048a111b4d6c5fb3df7a279e78d417900ccce5ad2b4341ffa0d35ff837bc7f2377f38c48dc3c1bb34df01f0803e1137ed24bbd6708977fd25a2847c2ff2589a481c5a9e45bfc4d6b0e671359ba1aa60dc78068bca0d33177466f97afd92d8f4fa09ac6b928afd62317eb85fed4c846c714f3406c786ad69abe6ef199158bad6c17e53f713d1401cb4689ad7b0ccbe63680ffa19820f245fe6b1680a1e4da371b5059af23f86dbe27fec3b7a6c367c183cd6759681568a0fb9d6190b8d6bdfb27be63699506ac1af61e60dcdd51e33444d1b4f6fd83ad6ae13e70c8994d8f7cc5fba83138de49be6711c9f61103069e77a7e9984a172ad4d1d6cebef3f)))))
(br 166
(br 120
(pk 9 40 0x46b2ff19b9c6264052e63ab42ee5318ba7eeafd1fa91f3ed4577c3b7e4f52b1df3e42ba3cf6de863671ead0cdcc3be63ae4d9f2c799f32b3c467c4f94f99e4ce21fae732d9f54f98bf206cbf46b997a47ce20233d4c17e268e4426018b3ac8f3b0bf318cffd19e8d968b6f53e5323ffe3186786debfdae011189c89d68f987da242fc27946817a16fb22b5dae6cb2e4f3ebb398167a45caff1ea91fd389f2ff26353ecdbb8cf3f0e7679fd161d1ff0d5f3298c6633d1f299862446e22bff88cfc27c2e51a23ec4773915ac40c24499fdbd134f6345133738bac4f247dac466b3c938ba02e187c19d6f12676f190db7a0d80ad1693d974f52e66cffb655f658494d161d4f9c4fb13510fdbd7fb489b58d1e73405cff3b47c17edbcc31a5d5dc27f931c69eb7cb5e5deb482367e89cd27e8b01999c66557034799f7f96f01a08044bdbeb02866c7e70ca31ed05223f37c35ea41bb2ee366b15a1aebbbb4a44727f639051f3aceec43f13bf5b6be9ba3bea3c06177ef948f)
(br 108
(br 192
(pk 9 30 0x451361aee973d5733d67d1f7267fa7bbdc8b4c6a946bde9e40a7ab3c6b137f668fd16bc97453a89958d7d5cd9e3e47d38a441d6b45a49da6b488cf1b3f7dccc0e3f127f498d1fb174fa7b29daf31aa53a9eecf19b7ba65aa4be17f8f72e6928b7081d2ef7511a2de4cb94612269fed6f25b5e971670d1375862bf703ae6060db846519b5efe0766b0c676e8abed37e99e461a33077f5c2636ebe136ccf235673f9f1b7c0e29cafdced7094cdf73b5ecd41618fa69a0bd808c7a8f4ba2d0436b981a28964cc646231aa9473490c5edeecf669fc48fbf08cfffad123c262ee9af03bacba570068d6ab9d3e4b7ec27fecd1f2cf3b789ab688d6f75fb8f9333fdee3f1a00bf876f1a0128fe826c44d7eb9cca573f9fa666d0a2628dcf7d0fdac263e2075a1f96835eeb6118f3fe02f5668e6267f19f77494585c7e3abf19af48cd67a09443acf931ea9f14b27dced25d3ab5904d60a0d63d06759ba011d59ecd328e0fdf5c26f7107a70c3cc6d3de0b9cd398a4505fe656309bba5d36dad16cd098ec6318c6f58348331417599803a43990786b780e1df4b14e7d9a5bcac8f)
(pk 8 27 0xfc4c6044789c028f570dc4b794e758d2bbb6b647c06d2134ba37f71c5ecf55dd9e2e3f3ee53b4eff56cfb3f9ec353e29d9e2b699f471011164c2d31bf402357d709ac28a37eb35bd14e7fee51699fd7d2eb4ef561b342e711b4c341622d26237b86f0806b61e4fccf7b036c4678d37516cd09fbd68cf15b2657319ea91f6f55a8c799c67b66bba237b947e698c06759f9dd23e7b33c9c264162335dca2b9a49dd06df48fb5e03569759a099f85c8d2587ee2decf23ceb177d4cf237094d7346ed37f922028b49d273))
(br 174
(br 159
(pk 8 22 0x1a70991a8a298f9336fb217e8f89ccf7546e172be3e83e89bab4b2c7eb18d167aa1d9acc0831ebed3a2cbf1aad7282e638dc3e8f78b47cd7a0fb4eb3b5ac4d223441341af86ceb4b89b5e8df5c1767906b9974fe33df8f6116c7b7dd2222fddaf1594cba82b29173936f99d91f08b9cb8988391458911a37d889906dfd92291b7a6789c0626d78ecc7d2226f11c26b1380c03d6910d874832ea0a3731d161d9be7b6bc7d23775c3)
(pk 8 25 0x3f53ebfcfefdb4ae692de98cb2664fb2e57728fc6ab42e45100d91591f6f5afdeaff4fb368f679be0313989644c8dc4cca92a3fb4727b73974ed35d5f3b7ad9ecd3b4989a2738b9d44621ba4632be4d2263ec59a8b383690da4a3e06f69ae02d2654585cf6fcea6323f863ac9ab47d19e068ffb7bc02a3da516651c8f37b999960bae6cd77b4d9e3309c5738ec1300b3c3e98e9156b5fa8f135cedf126c85ccf73bb5fc0d3da8ab87ff70d73d6d1947b5862cb6bd5a4c7efd0984d1f69cc5af19fb9067bd7cc772b9cc68ab21a13752cb4b94cf69c4e6bf0c6b3f2ea0b9c667b0298cc463f153e6f85ccf7ea3e1e6ca3dec9946c5d3d98dfe1b6195d1f58d7248f1d600b7f64f131c69be6b1391f06d7d9a63569fd5be1))
(br 72
(pk 6 20 0x1b7c20cf3b3e2f765b94961f40e7b1fafc7eeb9d96581c83492bee28dfb41b0b91e57c04f6f7445937c3391a6f8971aadf38a77675)
(br 97
(pk 7 24 0xeb17739faea9e8981199e4bcdbd358a3a7d23dcad37f82e03e190675eb988145acf3b7dc789fdc263de35bba5dcc339aeabdc9cb25746ee53f89ddea60d7b0c3678e426ae5bca7174fad7596f8779e3eb64fb494589da6cd01)
(br 96
(br 57
(pk 5 13 0x17416ba29acc6cd81d1586c7cc7b669b6d5f7b05e3762a3cf747cba57)
(br 109
(pk 9 24 0xd869972cb1b577793db3c7e3da35393e1ffaa0b1e925eab64c3363b208f7f06d86788da6fa09ed4e2e17e53a4a2c59267e272b613b3fa31e761191e2e6b9656f4b063f753aeecf779eebe6d88f3d96f6f47bb5c9d901d1aa767905c5dede61b5ca7f1bba61d199eefa12c985cdb53b58c6d73f84cd7771e3ca0bc6f5a026e8eb94e7b07469adb6ad9af5a3f199d919ec6c7cf7f9b7284facd384face27b4172bfa373be067643acf3ad8c025363e92827e30f729cf65bd255a27a764ef710ea5c53b1a314c2e968dd3e8b34dac4e1d17881d8fa7dfb367bb85c78b189cadd346ffa172fd25b5cb377678989c2efae0763e93a65bd2e29daf23ec636a2c4e8ce245d6cfd6db1f069aec8c0eb8cdd67346f5f5125c6d9e7135a8a08fc4d1356c07658623d1647d3efd72a370f7f5702c6717ebf68ddca593f3f8f1266b11e2e0a71b64feada09ac7e8b7eb951bcfa272c80c5)
(pk 8 32 0xeb47cf667ab60161bbd648c2606b97173c815ae2647c5f94c8c638a8dfd76c7e8b8736be52a5ff04f6c47bf77a19afaffef145c4af918ceb6177d5455a539751ede8f33d17fa291f46e929f17e075343a0c62e5c94e5dfa1faa22e7303a4a37bfe30ea9e22657ee66059e2491e7b93728364d06e51bbc0ade8b4f67e14ecf19ffabba29fb7d53aaadbfcd633cfcb24ce33e81e45a8a288fa28ef4caef67b1b1f458c6538f33e5fefba1d3b7b5d18f145b1f29a7ff44c23cfec8bad6e546ead8bae2830a6cf3f7fcc68a8b07d23c53dddca592b7d6268c2fab7d91b5cc23e7d1b87ea681d1447bdbdca31a04e276f18d18c76b1d673db2b6f62f8624d90cc65d913f5fd3f5cd987bd23134e27efed1b808d)))
(pk 8 24 0x6372ab6e71c9946789bdf0c1e76dc21f5240f5f47c0e6b64d655ca75f4ae3f4fa444c26727abb781d14a953e3f3f9e4512e44fd4e7f770a3e34060dad836b473edb58538d01ab5ee8af630d9ec49156cba6b6d80d64df3108eb618e62a27c9fdc29f1f9ad5b3d8e4afb85b66b791ae70cd5c463f58a5f6ce354a390186bafda2ad80afe820de73c41aae7bf7538d839fb78a6f5fdf81c8a367c6ad1facab657ef18b6c8f81d864fd612e34c6f546fd72b4cd60dc062730d5b7ec8fb1710ae67835fc66beab46deb3aff26186e638eb69c351ff71be3623f148f)))))))
(br 178
(br 155
(br 121
(pk 8 28 0xef3acb65355ae6bb4fa48d51dcf282d275ae8e41e653ac4a75895cd965c9752e5da307d61af74769f04c91dc30c4feeac7230d18794c689eeb6cef7daf6194e0dc7755a7da527dcb2f50ea9a5cb1f17e3d4bbf44e110183c8c8116ddc814b869e4b326d91a3e23f8f04bdacbf6d7bdf493f4d507e192c36fc1866b7994c3533adc6f73bcc955f63c92643209db3f724db2316f79ff018c346fdbf5889a9e6dbfeec12848cd8f491aef2d959d768f9fa51ffe7b2204a78b67b1e9e42227018ee0f4b974eb46536955b1cab04b670e2c46235d98faed783745986663babe92ab04bad1f29c6637)
(br 109
(pk 7 22 0x769a4cf63d1989a3ac93b92626814dd11e9161bd48cfcd24e690ebc98f9ec4d4163c26247b56c34fc824ef7fb463c4fe86a86e13ec91a45bf7ebcf76badea8dcc8f5463f0307fdaa61f89dfa5113089d63f8dc947eecc584d18304fe9323db0fdfabae9a759f866245370d4c7253495b6cf)
(pk 9 35 0xc1c102b1e97493c98e6de5d7a8e4a6253faadd60f7d15347e1d0cf3918752665b9c7e121e3966bd45f81f8f2ebbc931b8f3d613ff0c899d51e908f3f6db11eef32875fa3f3343c22464c727596d5b6f3196fe32ff5370164819354078670e488f75262e59e3aa339f6c4df70c96c72ad9e61dd23f745974bd61bf59afd84447b6ca62516efa19e23de409d28cba49c7afaad88fbc4d6d927f5441edd5372111c93ca25dd2db09f3afaadef4619fef2117511e2d9ed5f2999e2527bbdb7f3079d26add8f76d86cb9496194e8b46e7bedbeb0fa3aeb83726328f88f8db26f563ceea7d079068dc8f99ed3fccc06ab9b7f1193f9f9e577c72972f5e79722fca625266783c67daaa687cf4bcae67529959db3b7a75c31038f095f6c957160cd11284af23c979a7dd34d299f55163f461831d076fa8b7eccf7bb7aed3482c6e13fa22ac7e4f0befedd4d5261ab6abb464fdfb8944fdec934a7d07c89ea77291db29a4d19e4b048d5f50fdfe4a25bb931ca68dcb33e91e70fce6ff4db69331234d73aed3e238dd8f11b74c7fbe5ccf5526ca2c5912a61e6d264a6f68e6cd50148ccc8ddea55b3dda32537b80a66911efece7692681db23d1abb60cc4fea88d)))
(br 159
(pk 9 28 0x72a2ff5642e13052eb9c3599036f44d231d5fb5919a88cd262682fc989aebfc42613e5ed397e63fd565299ef7d162fdf3bb98cb20bd9195584b18d563e0f13739f3e53e44dfe26b049df22c2e2519a7d3584fe852ff916b3772ee1ee658d8f9ee44d52b9c2eded948967fdfa7e9aa269ac1e1aafdf2bc8a232125d5676110dbfc5dda8f8debdd76268c68fa897ae77faeee5133e518d04b9dcb04195591f5dc259e288ea446a9ac7aa2223268cfd9dfe1754acd3bafd03a35ceba63c0caf938da82f6738f7633dec8b4f97ea2c6abfc6afa36aefde04f3ec593e8d5266782dfecf72d741131397ab56c8c3fd8904acaee59fe2d6093aa444d23ec7d771345f785101ff12e43a3ad45e42225137d12f51b1126e7f118fd7dc77dfaa95bd1380c5b411185d1f37af27eee631dd96437165fbea6a8f7124c02364fe269acb97ef59d64c48f5888deec3ab2ce686ac59862725aa3b1e4194cc803b377e1)
(pk 9 35 0x3ccd11f0f23ce2bbf28fc23ce505cb797d5fa72b740a35045b739d4f747cf7534f85a65a4984781847a7dff3dec8fde5b99ee4ebb19847873ca0dca67723d0a532bbacb11ac344d5cdfb597ea881e17335ca5d2635a88b2c49c264b2423c4ebbbfdeccd59317ec06f3e2c310931a7d458249a88fc11e50e77a72bf86d31b9d47b7a7566b943c0635fe3deab2de8fca62517e9f23cb2f6cf0b967b7a26988985323cc89de41aff1ce6ced7fe920d7ebc9eb2e0d5d23c23c4b340eff9ba5d113d8ad8b87823ff77a3c934e53fc6c6e2b81e23ce592911ae7319ed16b39611e6b09bf8f2e3c1127c995cfe546e7e3ca4e908179510a5137f131aedf332de49c1ebc9751b9fd59d965145a5c83247e6615f9263729384d3f395ba7eec9ed16c4d50eb3c8d06ebb250b8a5318fddad2a3c644d6f447a30c6bbb35fe033de3dfa63cfc4e47de3c8c8138f0f691344e62eb5d8b6033191fe1)))
(br 155
(br 140
(pk 6 29 0x67b5f893170bf5960dc0e961d7dd3e5bd3287f624cf8fb4ba82393f61af69118f7827ddaf04e937c0f6781c1babe31cfeff5cc1e3d3c8d84dd5c22517ee7b2bb)
(br 112
(pk 7 19 0x133f8cd567d56f4ee5b3bf4731340e0dcc4f26b83acb1a55a586dee09baffa3f21b1b8f2afbc7f0dcc78ee1377fecc76f4c092d88a71ebddde40d7c051257eecd5076cf1cf4b7a7c6fc90253aef83fd395bdf3f25bd2c8f868b5ec37babe790399)
(pk 9 31 0x1aa351625698745a3f4f8b259323d4f8d5bdaf09b1d960ec7e241a0a70bdaec4f47df337d5682ef04a4d16f053292defb5c567f3213c7815a70d1b213cc8395f13ce0cc815d114ef60dc279955bdf028ec59323603d4fda55bb72c03d3df92de2b3236f257ec362fda77699e74472df06cee107b4770399e393bac41bb1ced0d0ecab1d19965441e679be25be97def1a3990d068386c7731f9c1dd7c65bcce900f22056976dd91f05ea78fdde0569b9d3ed247ca24c4e0f7e99e27dc3f7e8798753e3f544fd1db23f1a3b54516651cb3c53bf9fb5624544941b8331a4f5596c744248dbe095929cf2fd88c3aab7e9f18372c4e6a837e10391daac789e65933c14680a667f1060e0ed75ee0dcdfd21648c76797e81c687ef483be10ebf46849aa106624b5dbdf5d560a7b83ac5765ded3496c1b9be4c2635d6f2799efc83713ce7ee418ee83c7e257b09ec6b67132708344fe11f9fcf9e9bdefbde1be251fc3)))
(br 135
(pk 8 23 0x2af2c96f766aece2ea47c345bcc85c2709d440a7727d844bcdc0b7acd637ecf76f8277566fe8bdbb9971e6b6bdef9beed23e1d31c739aa34c6710785c66358889ffc31b1123599494188ca6dfee70d088b627079c499f84a139f6f7dacca711f8485d5be531e4dfae718ec62fccabbb7a733ab341a5dd204fb5ede6045b23ebb038370be3fdf2c8cb34562fee61239098ec1b569f2d50f129e59e7ba3)
(br 183
(pk 7 21 0xcf693197a7f18c7e73764e33a8e3072cef522cd0cf09ace11f972517eb9caea8e1f4ee5da6a89105792b6e138d1b98da57402b8545646a9cd98fa3cba639c2f270b5be6d2f6659c35b467b939c2c37686ed3)
(pk 9 27 0x566b0ceaa24d83be6fa445b27d91b4eabbb85889ec670ff9a66797aab7bbfccc6926fe571ca4c5eb95fe7da6d1b844b976a2ca22fd96bb9ca398b86a8923e4dafc39d93b93ed3e89b7d522ed52cb023f5df3b46329d77af964767f6bf46ec3172cbf19da0e744bd6f48cf29f17a4a31b949e252de745734f9e48ccb3c686a8af76bb956cf0dcd61cc5dc69ee27990cb7ceb671e72bec1399e13d96444c7acb35c40e651f7c795c66604fb70aac345cab39069897291729453ed33db85fae73ab0c484e773fddac6bf6b253c8720976b9589d4d3ab190e8cdfee11b4f68ced2befe0d0fda6307ca38d5d36e77cc7f826506e1834a503a9b3697469a79c932b46b273ecf132b0df31f9777a7e936750e664aefd99435e44b7b0b4723135fe8881a9b0b9ec220d3cffcef1eef24eee784544ff138670f8459c32beb78eecb76994eae5466ad6c76bbcb793ca239458bf5dcf93fb10d236937d562bb948cdf5dc5c0d579464acd244fd3e3df3542ecd1f9471eff12d7731cc4fee53eca2d26f71fa659124d)))))))))
(br 112
(br 156
(br 135
(pk 9 35 0x78d5c0760f5b2b9fce88aedd3fefa72f39dc31419c72c552bb2f7e4ecb85fd6ab1fdfe93de493165a595b12d2630987900597a4cbe739d8873c6b338a7dc298cf9bbcebcb3c4f2f731a91e8fb098e9c44df3acc63a5ff878ff33abeab614662689e6715cdeeb69883d51c623ad5f9ecf1458f629493e54c7fa676cb3ec9b299c79415fe979fb178a32e62cb1994892cc137f65b0e29484b955c9716c559531ca4fb07bfcd3734e8d6734897baefe26b94a65ece676f24bebf35c0093448a57f11ccf2bbecb4b2be3657c83070762b20ec95f5ccbd3ecf2850d1591dca4666372877072a9d155b4ecb0decae70dbf8f8314aaf2469fa62ff09e28de00b594954f763073b20a759acaaab09b446bb322dec63ef069ade2e533b299985b0ef679f6c117ebfc36653eda457c986dfa34419eac5966db97728bce74295efd3ad886c1b98da5ca2f9f65a4855255f00acc1eec29b2cf6d2638ef64c6eb558bdae126dbfa4a319)
(br 101
(pk 5 19 0x8cc53e11f3a97583cd6797ea28bc24b2c60e9fd4e31271e37b31e647eff0d)
(br 123
(pk 9 27 0xffaf82aef267bd7038b3fe7b00fe9f6970531b15649b56fb823963ec3c138a977e938f3f94fc116235bf87757c0880477141db3b2b074e631efb6fce365b4cd32a699bcb73ebe831060e95476d786cf669b16181df1083fcb1c15e3cf8bdfef920038f3eda6f77286f27926e94d3e03333fd96538b3dbc7e5307717f4f338c564d8440a72d7c821eb29f1f8d7fa9b81dbf63c9917bc0163c3ea75ea9f458deff3594c4e4d85164ee8cfd1fa5548e3c7e7c55f35d5a5515c9ef65925ac62bd3f54cffd30ffcf23123bc25e74747f1da7d0a1a2f3da7417bbbdbf63c6eb9fe0d13d60957835ec8adfe1857b1d4c39e5a593e412e626cb1b1479273dbbcfb229e822f11df0a0e1dc71a0dde63c90c6289d25de7baf806d38781dafa7596eb6fdde7b13a5914a88529e5c58518a49fd659d179eaf927944925ef92628a796eb37ea70e8f89f8ad91063ba4a378c0de547c5caef8a677f953739506913ec7a7ffb9ec26e0d551caf89f914ac0e7e41ef76bd4d13d50d9f13f278df67c63f591ce494c3994e2f1e539ac8d3e647fa4b0caa4eb15d52bf59c538ac7155060f7b8aa2c8cdd778cb3bb3)
(br 139
(pk 9 26 0x1ce6653de06e3a710375326c4d1fdf60f9d14af75695455e70cfbe095a525117accca3bbdd862678ba21e2c63b03e49e3d0a2f291fae704c90a62fd81c1e52e575918fc4d47bd4d63320de41b0afddf9097cdd6552bc92f6c35f4fb20c7e26effd0660b2f5c7bd2116090475d64b9d69104fcc972e3ccbdc7b3fdf4b4921691522b30d85fa41e38991392f9b01892fec613193f82f739fbc8eac3db1c77af8313315562a1231693f43dca7f32c90c8af5964740fb31eb0a135e47a1ce2c0f117ec9282789367b32bf639a7dfa1125b2ec8bccab19169d157d99655891dd767e0d98da586655594cfb6bacdebde49453197965767946497291f39de039931c635f2bdbf1dc8b76ad6932876ab263412e343b9980caa9d3d80a5e7f1323cbab3e26359156966363926be31e76428bc8dcea67394d25640696d59e4aa7b0fab27f1323cb31d0632a7)
(pk 9 31 0x41779148a67ce0d8fa77bc4efd7067df86124694a7c778a120f240e83c7f78ee497d9ac49fdd34f93f16c4bd1f6c798f6df7baec9de1c73b15bd850f925a1426e36a4f781c771d8370c04db553bc3748960335968026df7b4bdcdb52f67b96515484b19eaf2124fb668fce26b0b468341c3e9175a5aa40b345a4b8a025536fdcc6eb7a80cdb16c2e3cc834658f2f4fb6680cf26316f29647d9dddb35914c8440a9f34bd9eaa6123fff0c7f41fb11dcfb38d9a021d8f5db7f0077e3afbca67b4b8ff9cc67919b33dc7f99690c8d06bcabe13123baec04a2cb0cd993b86497b0ee12821a9f7fb2cf2a4b2c6f9bf43c0136c92ef3edb66dc59d0efee8538b95895462c64e8ec3fbbc04fb72b7e557b94cc93a7e497918e929dfe4e1a731f046a7c925a16a7d968b2b140e5249ff3fcc8022b45a4459c733fa145b03ed801291bae7d924858a8b1377cb90bb399600879494cfb7280c7ef24e8fc9c924b0189cf2f629d998dfb560ccc4f8903643e9e2afb6ca715bdcf66397a26313bacd56d70919462f)))))
(br 108
(br 198
(br 134
(pk 5 18 0x1df1cc1af3647ebb93b22f70db0da4aa14c5bc66da372988bc56299f)
(br 66
(pk 7 24 0x4e0e1abbedb4b994e88b40ab6876ad6b95b539ec3d93b5cb94fab6b22d0d5ff1a0ccf3dbff256da3ad1328755a13a3296db9c7b2d1306f627b1a59633be5ccf29f4ed40d1377e5023c91637df106f7cf89f1967a7e527de3)
(pk 9 30 0x26542a67bd5220e375f63d34ef543aa7c478d0233e5cff6b1f972e522ecc8b2f7e4b3b63ee9df0a2f0146b0dee1df744ee9bcd8d93f77c1c2f7aa15fe4f8df832cab68553bd46b3d5b3bcfcb9b2917e8bcd656ca885ad88f738bda41d1b2e4549b34169377467ab6f10375b970190a4e25c4f0bb673a30cf0e0d8d9489df7e43629e9bba3a719e262a3f2e43aa41922dd0189cf89b716fc9dd59e3cb213596ebf23022b4889c367eb98dd79215f16692c278f2cfe0dee6787ef54a73980ee70ac8f7f89c5e052cab99ed21a63169ec7e53ceb522db677b9c6ed6c4e6336decaef7696a3f62b64aed1de329c5e1ae9d9e1391e34f65195be5053a7179df5df4ebde7c2bbdda8d82f45e9d3a0f0fa464194ff91e340bdf61fcd8ad99e27488b9db3f19e4b28c3be4c36fc8b92a56dddd3ae6f74ec507e16b5c687e9f23ccf5cda8f4f191a9b83d542f13ab214ab0a7abd78a7d71df7fc60e428fc1f3a6be8e1b1cc26f66b98c48316e190bf900fb39552e271f83ccf3ca3729155ccb913bb3ed9812b10256e459a3f30267e3c0bcaca6e77cf2aafc7ef9b1cc26f66b9a7ca4cf7aa17fbe2a9f8cf1899720f3ca37159dd20ce8a98c529b9e98fb377)))
(br 160
(pk 8 37 0x8b23cf1b672f50aff6943aa11233cb8bfca2526ad791a2d86035b3459aafb4abaa1b2bfb39551bddc3c66fc680c7dff99b6e4f6528bbb8054e2329912eeafa74e0d22c7a14982716f8855418a9498140814ec08c0ffefd3af3ce28deee41a45a713204f8878a761a44f5ef8d50aff0b6ee621a2465634bbf9f085419813d563d57776f368b5df0dabef7c963f69e49cd55f823daaee56cca7f3dd5a2c8ccd2b716ab0f1b03770ff676e9afd25564c53cf81bb5d5f25a05effe0c0ea6edb)
(br 210
(br 188
(pk 3 3 0x694818512d9f77)
(br 140
(pk 5 10 0x9e9f4a0134e69a5cecdfb3da60f1f1464b59)
(br 158
(pk 8 25 0x4ed2ff8d4a9fcebf70373c7a50a7b7b7e3e3368d902d72b868557d56bf4f1bac4cb4d2b19a7622b7fe4f64d39649cb9139734e7a15e8e130f24c69e453a547af77e4c0b5fb75a389cc7daff4a2d1e347ccd597dc87562cff150d7fc35166074e45ece6bf26d1c3aa3d678cf5df1df1ac5b671e9acfcd2ddc1bb164eac353e35aff695581ba4f1fcd9063bae2267453a3ff7e41a05221d5106cd73958ff0fadc9)
(br 206
(pk 6 21 0xa47e7e0eb6272de67b4a444c74bd7d11a51af88315bda71aad19be8b348f0340477cb6ca48a7fc877cac913baaad434434f05ae18b947def8a7ab)
(br 196
(pk 7 26 0x9226ca775d90d0efeb9feb7f3bbcb7b4e5c8adfa3182e054836ef3d91f199c1b4e690aaa23c31491cb8c5c4625953a6008d65946c46f031248f106b786bdd056aab8d313028ac8f359f8f2624e7fbf51682cd70227159c50ac669c8b1a5a231bbfeb98cc20f4f166fcf6a7067a76fff062b18955eee0c3fc349adb5079e315)
(br 194
(pk 6 35 0x2765c09f7afd8f89a2bbefd3899e3f29cc09ad2445d5ddcf8d64dcfaacb9eace59016686962d59ca751e604faacb9e355951e7d56bb1f7066b49f6f3d524fbe495c8ef916dd208d17aae60f0eab3b)
(br 153
(pk 6 23 0x41bb9a773b2e78fdfeb7aee4097d6e9a58d2e271ab3c62eb0db5e27f9b16f827be9462a7169f36623bec3ad868801c7c55770789c75b513b5d499ed2a08445aad902b99eea7dfd91ebdf)
(br 204
(pk 6 29 0x34a738799ef76931bf67bee7bbc35faff14a08934e227bb8260aa3c77caa11139c40682b92ee47b5f823ccf38b0e4cebd4559a3f59359ba01)
(pk 9 39 0x1bf56cd280429eb6622d33d3a697ac7aa291686a9d5bf9b14eb87abbfcd2b4ada9eee296e8ff4d91e1f36ffd388f1bdeed2b5d777abf8318e18d3e3ea3cbd0b4d3bda9c06cd5ddfeef35f91e83b2556a34b0af181f3716a7d28f70d3188f6ac3ff5f6caef955ea7d5389812a077de0dafcfe41adca9daeb73c362db29713bbc47aeed5d62f5f114e7c7cf0f0765afff061dface7137ecf6767d50ea9334bb382bf75516fc199ef55dcafa91d6a70fad3afa69eb4d669ddf5bdf89b23da89ec9c4f8ae459302d41aa7b98d7e136eaacf06c7e2db399ee0c8108f3bcfeeb5dd86a3c6f7ba2ccf18c10b4ab675df5cc26e742aee6eb6729da587fe27b273e94ff78caab784c697b9e6ea75a436379c5ff770f08f15b7f80fd44dfb14ed66e8aaefd92a9f54f1b67079f8dd1a54d11e629b2fabd694a27c4835dd163d5d7eb989b67b26bfd76187544e40b470d2c4ade73c6261ad9ec955a3b4ab78a4fce27441e85463f06fc86f4e8b0047ab646f7fab6a73a29d3898163e33cfcb30a555df5cc2f5acfdcbbf4b913919e40538954c0919ea8784dcd2167436af8adde49773d)))))))))
(br 192
(br 82
(pk 7 25 0x682d5223d5b237aa9a3c4dd1813be1d0dbaa5e86bbe93a4e2df8309f3bef8d344ad1b0ddbe8dd41e7634e2b75df455eab539cc48149014ae831baad09a77c050175bc60d7aa15b3b5dc1e1b3c68545a9a26e8ef62833d55116e3cdd7dd2f45a1b5dd59d9d89d56a2af7c6ebd5779b673c6d2ae640aef8f496935f0b73cf8b74f55d606b12956bf6f6f63cbd16ae677ca6e36d4db2af7e44a7)
(br 58
(pk 6 18 0xbbb4e1973ebe837fdb1311ed9c7e9285f7c57d8809bf538db638632e7a174e28d6e2977a6e0d7aa20dba2b)
(br 66
(pk 8 28 0x3baf6f715bce7b5d5eb33b173d675bbeeaeb8fc1e9cb4be8efbe8a44fad16f8aee2ad28a7bad3b746c1b3d57a94aee67b4a1bdf11ef5ef72e5aeeb29e7dab671f1b99e31a51a3ced93ed46fff6361d87ca0f5c4e2755b0eccf45b52065c856ddf47c4fc7106e5c4e8cf70d26bdd29c3775ff071453c95df1e83ee7ad735eeefd4dc814faefbdf29d2d5a8b24837a80c3e89c8acf5df3757d6998c378fdb6ef199480c030dad0e99e33cb477e9d8d2ed406dae9d2ed34e8745abdd5ce7c67a9c1b1bffc11fafee310d874c652ae131d9b62a7b06fb92da62d29fac620d8375dee1dab5d6d577cca8c2777c295af731e71146bdc8329de336c8a6777fc6d4966e9e3bb8d62d6f)
(br 182
(pk 8 25 0x37ac1a6bae8253b1694d296a0c2d63107ce32fcd9d75b3ac8313735cfe8c173d79de3c23cc75e37e1b14cd84dce2463f08fff78c3294d123c59d87bf24469fcf68dd48ac2d310c7bc6a34fe7b139e31bd06f9b5bc46e53efcfec786e1cfee78d5ad21bbf37faed31bf73c53f9ec6f0fad29146e830b7efd48b7a3428833771e2b3e6c83538ec3499efceb056bb6732ab4565bc6c6ac37060835396f15be6dad371bac38b)
(br 134
(pk 8 30 0x12c42804f7a7523f6dae646f703405ee23c7e4636d577c7a0f3c62b13be26b8d6dcf172d38d3a15b657ef718fec6c6f3dd9b557ef88c5f363e8d3b5df10334fff145b9f1496546bfb787d1d8f18b73e2efdf181a4b7bfb7b831b6f89e38b3dc334931f6f7795c47e19a703a1a2d6a83a43e847df401538fc7b60f3c627458b3aef8f4574dcd389b878c36099401231bf4986478d3be6d6d32b6c66fc19f1afa40ae6cdaabf7f34e59d3a357b34e3b17574ea6e2d204221a9f490ec14450d829ddf95d77c56831146aef8f4962b3df6d0a3c96918ef8a1371f9fcf6829f42f385a6678fac758f7eb6b87d7faeac5df88a5cfecc08deace2cebbe3d15c90edce8bb26e69c2a0106afababa70ea8f48bd47e69fac01c35ccbd7f8355d9ad463a61d8011adf968343c2bb631e713896f184df3b)
(br 98
(pk 5 12 0x69d9d8bd62dd4969506d7b49edfee20c8f3488f56def4dcae1b)
(pk 9 28 0x8b04fada575407147e92adbddf74366d8ac4eeb358fd241a0f1dd7b367374360374b146f41bbe14856b1dd15c912468e9a51bf6ce7cd7c46e950adeaafa06f4bea91d39a720d9e1baf1b4a923d25ab677ab7a77b9eaff8342b20bad067aa0ee91f9d11f1f9b3d6fba74897d1df1eab3d026e8dd3c62b204ae276bb6cd3ad86ffe7617bee02bdb4b3b489a57aa2a5304bd20df4efdb00af682a71f1652b4c58c47e9c3bef6f1fdf8c0a343bee895d3a7cd8c5ceaddfb5efdc8c5f18ced4e8a297c47aa47dd514ffd50fa6fcf8d57e5d57441e6f7ef11eae3c63f9edc97541ff3efcfe29eebdab6b7d649293eedd511e561a43e94ab38ad05ea823d074e7b3f8755af89bfaafc2b7dcaf747c9f1ab3ae61f457f74babf83f6f3a20dc6cd3811eee86f4ef7625737ffefbbae1df63e9f0edf834588bd7754d7d6ec9b89769328fc4c3befe29774428dad9bf3d8de9d3ab26e5a31676570286fadab434a5ee463dcaff746cadb8334e1afc1a2c36706ad5ccb4d391e19ce8adaedd39dd67591e5b9e63e9f7c4ef8519e47a4a447e3cecee93e7b11ef127dd106a9c528b495ee9c1dfeb5735e37805a4fecd5cc4cf2fd0ec7e922aa6899e1f8f1f42bd5147f8dfa67dd50f8e9f5d6e5169d2d41b5)))))))
(pk 8 39 0x4907945737ebd406e515f4b78c0f7fa5c96fdb9492a734aa2265517c2b3b77bdcf6eb82712f32e4f22724b3c8523cd1c0deb771671df30d1f1ca96d6bbe079e9cb9a03cf1c951e49b9bfcf8c8fbd4d6bbe7c59d8f406cd910bc7a271b924fc553e6e82b921cef187ddd2eef7288f067b11448f1fde315bb9f1178d1b3cfa7111f9d847e69ca78cfc8dccf2378511e57d56c3493d8051ba53ca0c56b66fd0a3ee7dbc23e7dafd1ba459d8ad2c0991e2696f85668bffc23d568b6ec52140dbb95f133dfb98a1447c58ab8b2b6768dcd7b611fa62f43f5ce29c4a7153dbdc633ed28cfef11e6eb6dfe2b01)))))
(br 174
(br 89
(pk 8 24 0x918a33169b6638ef8acd7f06ce9de4c63ddc7e3c48f8b40400bfa2b12cbe6cf16fc836bd9ae569bdc3b5b0bd1402dbfdeb4961954ffa571d3a3786ec54ebf498bd07e934bbd09a88a648931fa2ca84ffc7f272969878f9fbc5e4bf29fb773d82a56e756814266339fbe9d518e74264577215ef22978f9e51e385291ae3c91fc694cc54f11a3fe19ed7771ce38546a744e7ebc64d83cf7c993a850de4bfeb61496edd59bf13bf97289da65213013f76c5e7c85ba50b69bd59f758e3f86ed247c3fab61d9d7b86d88f18ecabae57)
(br 90
(pk 9 33 0x11fd28bfdb3d94b979cc0b2c02cf1491e5e8ded263ef18bc2dc55ee9a59f4893e9656cfc17b4a8bff46920dbd19517e4b159c65d8f1322ed8fc678098fa443ff7d0619f2ebd2b522018dc33695833f2cd8a78fce14a7c5516377f1061d36fd7214033a3f89b18f2e3fe76b8146cd773a2ca20123e9d78c5220f4a2d1e713156797a6b6d9e32319bc4e71ce0a8dec5e0da4baf48de23edb24b3ccda2c67cf9b79c1aee8dc36d2788837f7cd8c6bc2b1ee53c5d69f3d91f17b6ca7f437e19ae4516e53b275e5cd7ace49e39ae36db35d49fd5638a5e200bd8cd860d9837f3acf67068b1bd8fb6df33367ea9d13c433e771cfec34184ccf396ee5e478d144f14548b2c5e927f35977523dd6c2f496956defae25e2fec7f49c7c7e42bc61265da5759e33ba2fc5e49d2cf3d8fd8fa6c8a45adb2c0627288bdc40672ecf1afd87f19f97d7f32a2cac1bdb6c3389ada53c7145ed31b4ca7743a9d6956c9867edb2d153e2f42916480c4e26ad8de1d329b73a3f159edeed3fd2d)
(br 84
(br 192
(pk 9 27 0x6f7b8d9816908f2687589a77aa01bfe44e7fea995c7106ae37e4c02f7ad0c405ec450138c0aad3fbfcf1329bf30237ec6bfce20d5cf7de1bcc6b65f4639f27d8a2906ff1365b3c3356c4cf626d47b8e5202baa2ac71edf8b50c4c7e28b395ead69005afbf09b620deb91ead9ae4c1b5bcd3e598ed45b4600e3c6214b1ef6b9fc8af62bef61b511ecde452a08f53fd51a76b89dc7627bbe853226393af663eb4af39e2b8e026b0b6e7263106f9cf6d71398fade15f7c57ee6bbbc66fc76cef27cafbf5b456f7c344f618fb157dabfcd6d5f89d06c78833dab74dc9f56d8e0096f4a63da578c632d057fd23dbd08f973ddac220cc8f4578c2d9aca88336caff876f306c454fcdb054cc8f0ec4d48dff7e3cd719e936cc4d31427fe78d8f6798fa3694135fe6de5bc8365b8fde7443443b3f95f9c23decaf86c3ff7fcfee7c8cc7b622a8516da4ca42abef1b1ec64b876d2c79e7b2e74fe5a0e88f06cde2d79e6787fae2b7f9eeb618cf91b1e1ed8808e6fe620dac6de4c20d024b3d535b1e91167352a33cc6b631bfc4d23137bfa5638d)
(pk 9 41 0x9700549e31489dfe337bb948f659e7b3b63e562dbdf005efd283c47879814993f3a1d8d68e2b1411e340e9eb4dc569f4e20323d96c44e379967d5b1ccadcbb51dc979ec4d71c54f5426a4c62d08f1798cf5455e327f941793698a96c31262fc1b95cf6110789dc71516b4d5bf7d8ffd0985b7bf176c9f6042fcd42a520f8acec222726d7204d97009483c2226f3cc701c565bfd1aa5056a92b6af15b489cbb4dca013d88f17ede9e317cf93e1b8ad899e39715ce84c273a2b6754b972bd7df1affb4771c55b6354546cf0688f0c739ff33ac7c9f5732b4e11eb790bef9ce23f4716867b5ad8cfe38a9305f932d93aff2b06bd53027beb94b1fc9706fbecf2909e8e2a4fb8aa5397f431df8ab0215db36d722bbb8c7c6898bc8d8f65bfc11e6b158bd96031393611293f95e15cacd69cf8a80dfd8be7cd58e7eb024283f6349b7af73d9e33c67e2b4972a9456d317fbe7e63cafb51dc88f1180af56211f5b13805a90ac783dc401cec23c47df8cb8a4f188f9d19deff2c559b149b0351ab88af1ff8af7716f0f1ff98ecb57262de2bdb91))
(pk 8 23 0x4e8b64904798ddf25e27f0fa655506e39ccda50d169dee7b3f9ad91bf63245575e00b4a91592d1afbaa73ade1b5f3dcc6d2867de11f3bc70e80455a3a756d08f520f17b9423de30fac78d08f3f80d51c3eb3c1bbfc8da5d701a3ad335b9cb78ef9a8cdef64b3af31b8e5568fb61ceaf2df8f98ed3b470d33def8b62c49352598edf8cf789ec7ed2016bd179dae471b847a2daf77a3749c3))))
(pk 0 0 0x0))))
(br 167
(br 92
(br 123
(br 108
(pk 8 26 0x1ee1a1fb4e6ed929b56944f851aff95f7b92374081f7bad755966ee0de513b0e285becf68d5168b527c934e4f3dd6fd1c27e8edf038378683454cc1b771e49da8344feb1df374d51e3e522f4a310386b849f245bfb426013885c6eb55eebfca7147695d89fc6fc31f462493576fbb85a505594681b934658537586aa14dc746e0e1fddcdf1cba3a79eaaa68ef901df88f8da26e84fa3f0cbb9d6d4a9ee5639fdffcd1cde29a0433d286fe1450cc7eff37e4df094c6f1ad7b3)
(pk 9 29 0x1312539e42bedf73c9445df93c42145d27b46ada7699a45665719436ac774a8b79bae548a4849aad291785555f12bad641fb28eecd1cbb5865706f2b5daf03974f67746d698773730c72bb8bf3c6d294ee50e81db399e8ab25775a79be2f4f2bbadeeb5675dcba368ee0e2b06e6e94dae6783eb973716f7c61f18bb51fc35571bcbbd65e8d56b8cc5bfdd5f6951ba4b0d8e2787e3b64d372876d10d7471dc0eaf894bab21f4dd2996f3ac749fc72a835594bfab95c2016babed2f5a154e49145a8cf26b26eb0caa241c62ea78a591fc973370abe92533c614f5015477b8a51bc6a8d165a914e28dc8a38ddc5c15fd5694130b94c174cf7fba35c36b85f81f94b3246e9aa7289b7c3a1aaaa37dca8a8566e8b491aa2b1cd59cdd2aaef8f851f9b33cf18748aaa267dcb5c483fd90e8fda9870a450de51aad2adfdac431e13d8a55ee83737d56355a6b68da1d2b8b7f6bfc0e652bfbc17394fbbc736713575350ae13dd832144f594c3b3ac373aebe7b778cfab335ee5355394aa6a92ecd3db8e33f9737e7))
(br 121
(br 108
(pk 8 24 0x1ee3fd17dc8adbb54c6cd6ad3bacf7c300fee9e6bddc5b1385cfc57d0b2df1e6dbf0a5eb450e7771bfeb596b7d151d1f72ee37dd6d49e358dc6a8a86a97802ba5307097f76a6fda21ada2c7de1a89b4d245eb30197d25ef54a7937c1e7f66fa512e1749cecd4baa8e5531aee27d1dde173f89acc4a0f1abd68514a450ba0555fbf06f746e7ba9875a6da81da5567f20439ddfe6c596add165aae83987d3e3eb1f36d691981d5a7f0c4a5a8e5d25c4dd3ceb15ad46aa37ef6da141eab298093e9ab6daeca05d66654f132d8d)
(pk 9 39 0x1a5b73b8e552fafc8bf6db9cbabb71cfe5386fd4df0fbc3312fc81c8ac77b85b1d8eee3916ec68fe1fd65d98cd53acd5f60b66a63ef6d89b483dfe5d73aeca76f9b671dae69d63e860c3ae280acc6a8d150bf781ca768e04a0245fe22bd63576c0bdf5b6df0d5759cc355f66de691f4f0d53517a4a29f6534289cdf7902ac6ff2aed91f3c98b9c5bc6834b67580bd8316ae75f5d60729ece99648ddd692452fd1634df5a2b329c1e0366aa568e39b4cf27d81f4a7398cc35d8b68dd6898ec968fbb470a9aa27b0cf1073c8e8eb5a25db7c5d73bff787d1bf5f1fcd503b473c86e05c7cc5c068dc5ff7c5694c75dd9ad31ccf2596a015dece69447da52aa48a9e460ceebbc537dc7ab244b68de29dd5b4fe6561b675dc1eff57d7359a49f6d3668741b94c3b1ccc73537c6aad1695f4a70391f5d954f3ae350fe342edb6f40f65a4062723e55e9576e771f37))
(br 135
(pk 7 22 0xad2bc8fafaf98de67954644dde3baee6ad2e3aeced2a2ec5bc4ecfbb948a59bbf9be1f8b6ae0106777863c67133cf5eb56b4c02c3322baefbc3558d881709491aaaf98ebb98cf6c5a4ba0f7f95c3f390eda3a786ff4cb8bd2d8a9d605d7a9e574dcb10cb0675b3c093556663b473530667bc635635dc04dcc9fc1baebe6ad1c99edbe5e73b7dc32632f)
(br 90
(pk 6 17 0xa711fe531e281b2e1dd2795e47fdb16cdf0b6024bae917bc12f63184e29e366e2acf1aa3daee679c2daded7)
(br 113
(pk 8 25 0xbac3d5b38fb3577d7345996a2fc7275b6c49de75996f9d6631a318c955fb01b34a4df3541a5700e6e5df66e77055f732b306e3cc39928bf096e9ee173f86a159b8d4e4f7db1dde439dd8eb1a7584b55b44fb30984b376c17fd66369b6c941af23bc4e94678cfeb0978c1a7ad92989aecd506af79d606ad0e955a3b48f931bc675b02be97dd39d63e991fcc79bcb817972b99bd7cdf694975392f2402c73d9b61ea9fd67598c6675e95b62b67bdb38f331c0131bacf678c3440eafb7ed29bf9b99e5cc6ddf53d0ab30b94c4d1703146fc91d764d518dba05d497deb321ab765b5dc08b352e0f6980c5d0ad25303874c44c4a3559b84c659e66efe097377904c56955adbe5)
(br 101
(pk 6 28 0x34aef04e181da3875bf1dcc3bba441bca8dd8835fd6d27bf2ff3571c4a728f333f371e3eb38e6451c53392a86a5366b4c1e3bb1d4ddbf278e5c72a8954ef7)
(br 94
(pk 7 34 0x17d2ec6aee8dcc7728f36bcee8de63623b8a3ada1d5d8d5df7df46a8a39fc8fb5d7746ee51e6feaada1d1bcc70501de20d7e2190d455b41eb212746f742de93ad755af71b4ca697b71dfed1c72550eca7)
(pk 9 34 0x8a171529cf25b0fe6f8d509216c83caf2d8aade0726f2d8668a35c705d4ea63ca48bf71cf62acf0b67f320bddc33c6439e2a6506ed2d7d24668a127b6a68e3a0d1cfbc16c35e41bb8e6e8e6bb9a9beed29c241eef49d22442fd9f9ba2da507a3e769aebc393f9dc090baf77b57305c98952214d972df4728bb7e6fab586eb323c4bf06fccc19dba62f151da2649ecb3a51a7dad21d3c89464b7809cadd3aecc530739435639fc6f3ba526fafa07175dc0b66318dfca02e9069f9a474fc5e3035e44cee9ec3a3ff98d567a5019a5126909d721424d4f6cf569d60275e9e6e1e3cdc3f7298dda075bda614ade1b64028dd86fc9ba3bbac24d51eac6d3568cbbc918a330e8dab3db2be008c7ea3d98d9ee51ae980c1bb7da31b7c4e01b88374a2553b101b6fa0745b341e2a0bb3c625f84b5c0231d978d5a2f2ce9472db0af6303bd8d6cc2df5f17afae50d1095b40e651e6d2145889afa6569678d6181f58d1fcddde3135466ed455d36c0074ec86a29b6c6d2b97b5a44bee758d9c526765d671f3b6bf63e77bddaeeb8a17e5b33b9277402357b467e6f760486bb5e355))))))))
(br 97
(br 135
(pk 8 31 0x7789a9b8cd6a9020dc67839ec5bcac5f91f5df594c4ab9814535dd0a1cec9555a2623eef3faeea52c95a295d49a38650aa5141fca3acb78b8cf6f9c8d3d9452b94c724095ebb33da84ccf12278c85eb8f472bb94e547eac72bd44c5ca6ab1545a4895360545fac9356c7e70e8b2a4ae2bc9b16f32bb89c3a63b532867958631551495ccfe3aec62bbd715c4802bbb676b9517a626a8204cf39fd2ec33e456cf3735d9bb8e0f2e9959af772954cf19ed164d5630d52f)
(br 139
(pk 9 30 0x22e59d6641aeb02bf98ed78c724af038991f2c95a8f8b20dc0e1d321f36fe0fc731ceb192d8eec4630a6c6c323ed5cacf1c662379c88b5d71ce3bc8eeb24c1e6a6e3b2bdd6341f9b8f69e2de325d2bdee2eaa9c1b8e4f32a9c1923e652db8e1a05330f12da4aee12eb278f33f161be67b5686d5bfc2c8c4e6cdc6aa8fdd5dc53e512a2a48a66a93c624c773d672f02598b52145d6e3f7078cd8b7b8cd52e774da598a4b6e511014a3822026434c7091abf3d94dfee33ec51d968a120f17f561b5cacf1cacf39e734e5dd713c242d8b799354e0d0af733cd48f8e4e71a5571daebb994ffde13d64b61da49f8ab4351672ae6cec02058aff078dae391f24b4e47c6d039fc9e0567954642da9cdf2ebdc636a3bb5ddfda11f1be6a64f6639d65be71e61a656b89d86851bcfeed57)
(pk 9 39 0x738dd39d7561aa56f59dfd67f5f5a3c2834042acf7cd5a356ac6f0140ebe9b4eea782bd677139d7ae75ae9d7c70ea373287385d3c5b522746ed72cfac7e7f99b4703871f78f9eb46e3789da9e4caab13c2df3b47328ca2ef59a83c6b5d9a02336a645355bcc875ae8d33ccae3be62716d4e00b1c28fcac30b78e7d65e8951bb940a65618741bb2c5b09558eed1ca73ba0f71cf267a3e71c34e4e13bc546835cf528bbb39a92456638ee336584837354fc6774bd33c72aa7380ebe955c729d7732991cb0daeabf725c2fa9e07ef0bebaec8b7a0c4c0e20e17bd51c2b2e77b3ccf3874f22746e2f3af5caa3931dca6561b7c6a71c65a954bc237865743542404bd1c85b678d005548fe6e198ebe74f0099ed1c3dd3833523e790fad7bb0cc7f0e63bdaa4d9279a73546ab79dde734faebb89dca8dccb0cef2d9d6243a7581ce4ebbb22f37623118e6e2d831eacb6325bf9c4ef6076b23acb7de3bb8e06ae99e13ac9d566f8ab9b91f5db47279e5ee5e8cccf3d8e58c759c99e07491aa5d7cd5c331dcfe6387f31cb6a4f7eb46ee55ddc738c6d2bb37ed)))
(br 82
(br 123
(pk 9 28 0x2efe346abac6f1dcdc31e48a9a8bbe19e25d2dee5b31270c1b96f31cf19aad38cc596bc738e6a639741b9befe1aaa734f5cc33bb4a33cd54c8debe1df37622cf377b195c2af15ccfab05c6aada651bdae6de1fabb4a1a1d95eabef1e33942578dee1d837376cc7b72b7c7b313540f5dcbf24b3c354a854f1d92cf08f3a51c5a9eea631638e33b96678cd4f63555e33dc278dbf7295f9bf39257d31c5635564a6f566a3705cbf458a8c4aee551e1f59a3f7bb519bbc66a34d8b94a7eb6bd1692cd46ecf0d56e91b9ae94c3ef2bfb40cde4ab94dd13cefbf8a2da62b9bfcac56d3e5de3375a3732bdc54346f2ee79369cbfc42bd7e02b743b660b83c56532b89d64fc35456ef73b35d606a7d98085746e83237b227d299e3c8ace4a8351e175900a5e482e38f4dc4dfcd8acca6f8686feb36fb276a4d7c91fd8a7660b93aee8dcebe519ec08c437376a698fcf3ae49459f543f0a5fe233de6ee129aaa3c2ad2cb92404ef7b85d667f61bf241b51def8b7cb3d7df99)
(br 121
(pk 8 22 0x9e7cbf726f329aee6a0dcafef5d8ee65026c4ca3695e6387d3c6ce18a8bda56b8b647c3c96cba2f4946e657b8eebb71c8faacabd7278d005ea17758605d62ed59b9de0166a37458acd51670c0a6adf8adbe2fbd7ce37cddd28e38faf21aaca14e9ed7f73bd7d3bc7fb7cddc371c7a653ca929c5e1aab5322cc36a0f694bacdccae73caadee53bb9a530d746f0d7f0f360115b67bc376cc8e71bac43e94e63868b764fe0dab7b)
(br 99
(pk 7 25 0x3d4bd2cd3ceb5260cb79aa5ef386ac6e310dc77014761aaaf3c4eb3123c2fdfccf23e2cc4f5bd962fc55a757fad5a6795c1b8ee6a578b8579aaa63fc973be5f5be176940212a3e6ff355a9e14a47da80bede532b951eee5d322f471b365ab4f19ec6a95c54fed294eac5962357b433cd417e3257b5e533fb5b25734cfc0247f9d862776f1c5ed7)
(br 90
(pk 7 20 0x3670d34bef77394b96fb36980db612cfa85790c975a53c67b2b98e1d9df0cb7c2d809d63c62e8ff397765994f79bbb43be244a7ce64c765a4bb4b78bd9b9e4d52eed366e5345995ea8dd9ed7)
(pk 9 30 0x758943dd7dab3454773ad1f19679e20145b4a2f2948acf373943072fc7e704f9d9e6fd8e57bb4d2d47191c7620123e7362acd1d2cc037d39dddcdce77b698f52ddb46d7f1fdca192d8bcc7698051b9bc31cb65d1dcaf71ccc627680a9ced66fae650cb4cba67b5f0c7392b0ccd977fad7765a374594e2fc720d73974fed36d94e0f1c8eec317329ed3c09b7937cb36a3f4b84a024b81f389cc98e395b46f69dae3b95e0be199434f7ee197da32d32d8f6f7299e7488f1b94fea73b4ee69b1cb3db1ea911bc34f22f69f3b65f58f1e6a373295e16f0c69b146ef66a8e7295c77f17cc7e5798e47d963b93dae27618684dcf6b7e92c49e7b694b633da8c5fda6ae15d65a56d804f8b4c5667aee6af76b8bf4946e91599744ac6ec7f0d50eb9c8f96cc76594c1f8bd95dd1673c96b8ee578f1acd6994599da2e925b128c7f89f23f0b678ec8cab41747d5c32d44978cd59e73acb0ccaff0794caf76950c99fc71e35d39454636647cde1e3e77b2ee33fb566cd2bc8f995ca329961e6e3ad862db8e2532976c95f766bfb9d6cdcbc8f)))))
(br 123
(pk 9 22 0x30c4ff27cb5075caeb78c683c795e9eae3dcc351a54ee8dad781d27d35fb0deae0d529c68a83cfc5eaaddad78f3e5068bf1e94ecf075cb243578d4d1f8de25545733c6ae987b79331ead4e285b24966fa52c81211f77d32ee7e697dcbb8e8275cd2ade7baaf69776787e2bf69bfd3eb13c41f1e445529dbe3acff371366784e1795882e0a9aaa73142acdeeefe107ee50b9ecb78ab8fbdfb4e5eb458f4ed1d81755538274a0fa93861bc94bbf0c519bf1cdf2b9f2330ecaf669546aaac71da8d52789a68e555bda57efdc8545e53db85dfce2cc7ab2d39c2b278d4ea668ec5da1ad2a483f6ff0da386883d737fd6b54562769b941bc7bb82aa06ef1470930e9367b4ba2b7e1aa294057b9bc027b539c76189875e30dfda76b1014a759e9423f949726ccefdccaed72e8e33b1aa1797495677baadc2bb936353c538379aa4caa269baf50df143402d30e7a55bc3f157eda61bf4a7cb5ef70765c5bf37174ccd3bad9b8d3116f2af38546ffb99bb10509b2bbba7175b3761efc2c9bf0d9b986e21bc261925c47e8ad28a97a4e13795a99)
(br 96
(pk 6 22 0x29c92d3f29ca9e497117ed296c02cb56e99a868954f5009c413a6d1d8ee38ee3dbcb6ad728ee1f59df5915ec3cfdc3369c6e003a6a7199e31cddd0fd8fe6e66f770b63ac43b)
(br 121
(pk 8 24 0xd759efc6a8976a631aa0f2981f7732092d832a499648f8f1270a171570cd2ade136b3f737e63ae47c835472a8b62ff6c552cae97991f31695c0898ee37b5dce36fccd3270c7a575bd9f9191a1d8146d0ce9c1b7af6c6f1645dec5d8ddee634f36f5c05035ae39e337e4b6af22fccdb6f82e7705c3558d662632378375ee9bead6dbdf0cf737c36d11d66b86d90e89cc848555e7b57c776a1be651f068d51b46f0ba6a66fa120ddb66f8bf5515586bbb5cd296eafbc6a35d2ae6d1c1e8b1a991aab36d89f37)
(br 113
(pk 8 25 0xc4394defc23d6f1558c0d0093135f447e6afd98fdc975dc73597ccc66324314529facb608f778da8522dddf326634905007341a193815345db7ab2c77996a196223cefcd3d8730131c337713fe602a5f372ccb6758cbf66a95079852667848d51e648ddf9a7d11fca2afdc327af5aaca9de5b2c9aae50933098045b729d6341e3cce58a009988fad37fd633ef06e9da60d13fbc24d52a8da5d71c3f195bcdf1c7b212d40177b8e0ddaf15568b63356559c9bf2de2dbe7a38c4b7bf2d1daf1ddc7cdc2dab9de3323c62ef051ea8a359b98a7de5e55580514568b1ddaf2798c6692ad13fdca73ed9ad32aa14df19793da90b3ef2296cd516552cc92b87d71d9b8d004c8d5ecafaad4fa5)
(pk 9 36 0x8f85b155ca3556634df694b6d7a48551f34a47caaba31d8bc6c62ee295bc69dd3219265a26d0281a675c770c5ca1d8ded5a709e381a25a5156589afb1475b2cc7090ec69548f998aa452d9beb349191ab860ea780f0d493ba5b6bf13565ae1d02b0c6d71d5c19758cc699586cd33c9e526f95c4fbc63db05527b4e5bd8de36dbbd7d1bdec37d585785b2a8abb9a9ec5fb8e9242a783d3577e3de588532b249659ab860ba3e61955afc4d1e6e3d98bac427db6300d26df29247cd4aaf1b8e369fb7b1ef5e05636dd3432bf64a2de942dbf6ae26a700833cafa39ec4d374798745564b65d135f5de31ed91e0f20133d898e47c79572bd879b8ccdf450ec0d00b1293266e246aaac1aac7bcf65383cfc13c5c565517e923b84b4a652995ec355a9779eccf3cb2dc75dd5adb35d318caed3f7))))))))
(br 159
(pk 0 0 0x0)
(br 172
(br 97
(br 135
(pk 8 27 0x10a25c75980e1982790d1c90a25c66f8fcbb95699abbc6a19efedf4f8e60f3c83362e2b4e8cd930d81cab0a64858b13c78ccd9b4c32ae3028533ead4904d3b51c8eed35db1f6403ce03bef66f9da395c79bdbcc720c1b86c1566c4cca2cf2a59d89c565535427d59a8ca7d3c677227e50a88264ef7f137cd4a758f00aec719c98e121d20d89659a6fb97b427a44d56517434ee9e41e419be2b33cd58deed7)
(br 118
(pk 4 10 0x63c02c323ee3875ae5737dcee1)
(br 139
(br 104
(pk 5 17 0x3dc4c03ceef1dd86639061d1bcf67f31994347285)
(br 78
(pk 6 28 0x590bd2decd9929cb2d46a7989f66794e791f1c99e1b1ddcaa4ae0cf7fbb1e19a6a74a6b1f9dae7f2ce1995da85)
(pk 9 35 0x14e8b329d165fcd63f85214f35dd4d01cc3b239931a81674c30f015f8986f6ef1776ae56762f39d1cc1e2b718965bd159d8ada3895efbbc0e022f13dbfb334eefc782b3c875865bca73ec22270793ecb18f23f0b8459a7e33dbbc9a0b94e8b6bc53928e62b7281cd532392d2c9ec5b12b2d77278d31c10b656f31b0c4d4e87a6a8b67b0d1cc9ef732c78d85a2477041a9669a76a65091a8d35e5d0d99472cb17bdf09728d56301c689683363453f93c5e011aae5638644f6353bdc77ed0b781d8f00bb4caf76198cb59a390b799354bbb3c7e63b2c1a4d09047cb6146a8e41e9d32bee86c3b76a9dafc772eec30cf2b35ee6398ccafba706d7e2fc7212664f0cebbfddf560987e4b22c0b64b7993c9f8d39ea5141b55fb89ff7426cf13f6713fbc771732de822b3db34c8f307a754d6ce295ea286c771f9aa2e62f8f05a35829e51451c9869f8d6d0ef94bb98f679c8ef4f120b80a5b63f397769c8335597b995862fc02bdcca9c2b4f845145eb355bdf0781f8f12b198ecb1dc6a8486e0cfbab80daa79c52fe7b32d75dd3a0dc05c323e391dc3a126388338dcbdaf731b1)))
(pk 8 31 0xdfb369e9f350dafa390e91baa8ee73a9e156ab1e4198e9d76bf6d71f8aa1907e5328bd860d57f3baef03bfd3cd59d959cd5bec7990d8ee47d0a397be9d091de9e5523e5d42aca74596acec66c078e7fba5a158f321abef9149e24ab1566a84b36379c047bcef8570bdcc8cccf1c849beca7bb1c774b22a072d23e39097be9dc305393ddd09e702a14727bceb0c3a41b101bce263701e7331676cb457bec78ee63a37ed012155c31fee027f7395c2e13c702aa7c4c4b9dfe0d3273e5956c7011fecc2e852de6552c7867944e558ce181e2cd9aa5399e9d61a909625709e32a557c2cd2d8641eb26a3bbdf7cc258c39c5b323bb86d7e739340ae10931ce71a6546e0216c1cab1d0b9f8c2d9cb8e637b))))
(br 118
(pk 5 22 0x57293c667b169b1e3919e34ca8dd23644a01668768a29e76942b9aa3a11e9e1aa5ae1)
(br 87
(br 123
(br 108
(pk 9 26 0x12e8563da6134543a02570d815ae37aac27c21a2204e36bc138cb0a711bce61d9a54292a7883f7c344718e3694569735c2d59f8eee63d9d99b71c36f6f6b868896c838c99f6270d3cddc02b79a98f5dd546fcd2a7b28fd3e82552de6b9a1a846141c85596940a82fcb7c1e0de1e6f84e0f4f35ec8d1f1e566ba9c1739d4e0531e0e368548f13c3cd50c1a78d3e6fb415a56eeb8e539cda81f7704defda636a7d77351299e73d29656f3b49eab2a94e6fbdf5dcb7b4a0794e6f5989737dc1e62b047c41ccf6980e4de944face0bfe4fdcedf91532874836763f13b4da529556d71b4f6df2a9f91060e6f217df2095ba55bc0396f2667fb804d28de39b512fc29f0392fa51fbd2c5aee6949c85111be54379f8737d10f1ed9e1ccdfb301c04fd1bdbf428046d0d17e40e5bcd553873edc306afe80e03ddc0a6afdc29f6098e70a3361f1c777dc85a68b4478f1bdf0d302a6b3c852684d95a5e5)
(pk 9 32 0x2a8624d96c79811e9da968a1b6223cd5e5396ad166bb2bbc62d1d77278aa36652b99e5dc3fdc378cf3426d8b471e94eb3079e59a2afbf1c26393b614f971d146f3caee1b3559a2ddef19da3559a547287d6bbdccdaac8b4a0db95dead71dbf2ea2a441bfbda50d2ac37ee623541a63ca9d5538eed57123dd5a1b3dd5955de6a8262538a76387de7003a7f2a296f4886d89dad31253aee7b778ee6acd20f1ccb5f072c4d7d58de5739d4e652506a84dd776b868ab4a706e7bb1c4d71dbf62071dd9a56d5995c60de4dde17489ecaeb329c34f2258dc1aaf733cc08a83d552241ab03c6a9ed3e9c50a1af238e69561abbaa3fbe0d419eed737b4aef57c3dfe6d51eac94e346e78c76072247735bf7a54285c4adf8d52dec79aa44ca3509328db36c8c557c2394057b9e45d89ca79b4a126055a37aac3b3d9944b5f5ae39199cf5a7bbc968f784e143937aac3965695541a64ccf0883c6d2eaad55665bc0a071bd049e853d8b8954e394c7336be87d558de6055a538767b32a7b8dc214ec5ca571b5946edf1de4b8a9c222bbb945c26fb05c9c170f1ab3c025f5ec712686afbe391cbafc69dfdae383cceefbce8e126b8f5a37f4aaa1caba081d644aabc3))
(br 121
(pk 6 18 0x769ebb992ca9078d1c8ac5cb52aebe07fb9be3182967de317b869322ebf1c554ab598986e07)
(br 113
(pk 8 28 0x1de7784a906af79e427fb992086bf671ad0e46a95832a6c8bf7be16c48278e0277ddc2e7789956359e48c50fa7b8caa8aa1be50553cd9ed1da516c0a0dc0ef7639ee35424772a86c5b389ab8e833a29cde39dd3a20ddaf68e393cbf72252b98e42aa8aacd166f9efde6aaf86d64c53b1b8d29a85dfb93ca45663b879aa87d68e358c327177956312c8ca7ccf4b97aa49a8f2ebbc670a15548fc342ed452f2352a29cd1574cc60dc78e6cc6bbecd199ad8f159c49b3ec266b6688b4c5514aa39354091bca0123c4f0b23f2799458e55f3998cd52e2d33c5f817dd1bbdf2de3baee694959a6385d3aa7064ccaa7cbe6195580bbc0e177b)
(br 101
(pk 6 22 0x62ed1aa554b63f68482edf05e44719963d3ad3078e34e83da6c78fdf31927015959a34f3423c69bce5d2aacf63c6b2c629f0cb676f7b8ef7)
(br 106
(pk 5 15 0x3191e1a0f0cb3d9ac34e96dee0ddda310132b8eab)
(br 104
(pk 5 16 0x6ba70ebc61d895efbdc4ccafc81cc85d3a1aab)
(pk 9 40 0xc431c646a93d4b3b489c50a71876253291f5282a8ea6bf436be8ee8dc3a47ce26399e3cc72074e8d011bc6b6991f1c9c4cf12e95ef85c63772efdecd7283b861ab5f078c746ec79a9c41e3f33d8647defb35777285c9cd319728da33328eec323e1dfb8d2a3761a46c85ddef600eef7195b864f2c8e85aad2eb34f6ef3583da57be35517b4539df86ad078d5695cacd80fbb89e3ce51a64777b8f331ccaafbc6196f85ad280d337ecc79a953132fdcbe661d68cd9e6b314e1b8e4caf18de37d1f0dbdd3ad798e0557c77630911e002ed1c98e19d6b13da8f158c54e1732a923e8559b1e09e5318de2d54f3598c719bc62e51b18cccdbc1ead7794e29d1f18cb43ccc60757d22011a198699e6de718a5f61d48b1c5398f1a3b2cdec37c6ab19ac9eb31e6e56578c1352d7b8139b7d11bdfb5f5668ad30ecdf07a444e6b3d99456743220bbc553eb31347a3424726b5b46d19a7482f19cd994123b528a77b184f4c52d3452709f1e67804ed1aa33d4a44d6821b194e9be9f44fca76a3e7b23c78c076fdde76f1a324fc318f3db9447bc647dde82071318fdb9a769e31900bbcca1de94b6318d287997aa716b1aeee502bb4e0c7263bbde31306e0711ef7ab)))))))
(br 123
(pk 9 30 0x383c8bb1e734531ef8ab3b3b2ef86f731ebbb341709a37761bdf66feb5eaa1ec1bc75541132b89ed5b41a7235ef738aa3786d586653869ab8e8dd86ef1d8278455208929d57ae3b44d7c089c7e7ab250ed6b8376fc4a9162736196f32b35c3641d8699daab0c5fb351baee5771d3c33d88b22f61491fd1dd8bdc5c4f57de4c33ed5c3c933ec4ec784b477b9effaad3b5e33543ef94da09011cad10f29b7c8c4ae47987de27e6987c20f3daacca8ddbe27aeee1310eb7e9ef6f06e1a2a6e15fbbb35956f451f556128383ea8977f7c4f2b1ce159a9f46d1949426ef6f1aa1a2ab6fc1e4da7daef7d4decc39ef3663eb439aa89ff915df180d6506e7c9ecc6be37bf22b6fca2ad2ab53e6fb4df165be7bfbf67656a795ab7aee2782eb7bdf551be0e16fb2e30d07fd3aa9f731f87ec5ef8f7f1e6d13c95ae9fb309e6ab362fb8b2fc8d506e7bbe2254b81dbf37c732142685709e35b5a5054f8237eccaa597c6edc30681d4f33bfcb106bc69f37c45826f8fd6f045817b8f778c8f353e32a83e9ee6a9c434f8d3e55ad1f1f6f299)
(br 135
(pk 7 22 0x57d4ab41ab7aee6335395740a2700991c8545b1aa3b96fab31ce38e564c624331e3632fa649e37aac767298c745598d5c27a9e706e2a63b7ce5ed395225e0d51a32adeab6bd9ae71dcd5c703aeead2bf78326331c3a5b3c6bb805deed62f7)
(br 139
(pk 8 25 0x1e58e2a9ef6b8edede20a78b4c8c6b79ee1ad4770c95ff7070b456ee03f280e1ae5ab05b1ac73941438cc98dcbc73bc2ac6ca1c4a50a39b4eb26a630296f1bcc86e0747e333d8deef32050d7cdaf1dcc73284ce95a8f95a47c6f0d7fa75ee05c30d52de1a1d16f42f29cfdebbb0c247731cc6c4292b396dc673b199e31f2aac67a3e2f18d8ec37e9953ad76f8c66245f7274d5139e4f60555994355c1231d8898c95786cd6bc0e52f756b8e6a3bf69ceb29f586acee3aeea7)
(pk 8 36 0x1ca5b0b7da592bee53ba52b27133a548867351b8c4d4b79dd1bf0c2d8e91f16f16c6f23e4f63094e429d2ab83f1a1e191ed8938f6df0c9e41eaf8e43acd1e6653d948658f846a54dfb843771ce1093bcb756179a8b8e11ad3729aa457d31c2eadf722b4a1d12876ab70a9c32aa0906bffd9cbc767d58cfb27d8fd66071a7b150e9a825be0dc26679c6a53aacc71dd0ac7ce8d500756a78db07dd2e418ad71c6ba13f9dededf2b5aaa3b4e650fa378b4b789f4d55a0fe11c2caa468e153866477194491f3843799627baa8ef910fabe91f2a8de62f98b4fb1dcd424ba1102b0c747219ab31c6a06fcf1b8651b3a73bd8c37e8746f1e6e1127b63cc7312d8c4a4566571d1b8ee6a55ed0cf6a1aa701)))))))
(br 163
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 97
(br 182
(br 139
(pk 9 34 0xea41e3f3c8b32d55c16bab4b38b01469ec85c78520e4c823f3dace18ef32d678a729c501cde429e4f61a7d8add6d43fef7b992ab8e0a767b9453ce83d0ab4456c798990d558de3965b18bf7f88f2b855a7895c7eb7b94d16297289a2c56ff3c80e530f3599b3259baccdef9ff8f31ecf2af2c0f8ab22fc322d0384dcc71dcaf0db8ed4eb39e739c490a028ba453e4181cc9fd4b3b56bdf0e6273f91eab01d4c324a6b669f367e5344c73ce71cc47a26f7c1723d659e378c0a7cbf2cb9dec521cda958cf110782b3f1a8ccb8bf13299ac220f558d10615b3acc587e2bccaa422cd658982ecf2c97ec7def8d59dcfaac4a53079ad16f212e1435632aa9459ac2229e733b3f158c60e8389b9c68bf39734790fb30a4cff811332a868903586478c5542b326b6583dffaf9b8f6322d08acdae4f0788f014d59b8381f8f017bcae5545092f)
(pk 8 37 0x1d6abe74f8fdef9e58f178bf150e632d4cdc4b8e137cc31728959a9458671ecb455585264259e2fda62a1edbf32d45e5cca64f71c7345f68a64e2deeb2e8bf5a97be791c9ea573f17e5312aad2e110795b662f191d6d4a6f7ddaab158c0eba5d9e358b0cc48d9ec85f1e75f28d19eaa2ed740e330457598ae720533df3092de4cb2542bfadb45731cfe3f0e5659dbc81c5ebb151969f1c6a851ab95549c526793e33c5d64d633ca3bd44cc71f89ca9bb50a8931e7a71c4ecc8316c45d1fce5568b09698af8f3d4cc07147321a8b8bf678d4ba54679a3bffcf9f37053668a6a378bfeb13c4b4c1ff3e3c4e2f76994aad7ef23c320bf59d647acdfe127f66ec61972a9cedf7))
(br 135
(pk 8 31 0x166974f972cb17e828a3ff28acebf7df36f41b6794c1eb223e4f12090145b4ccdc7867a3e7f6a166f1a93db94cf3874ca2b8c9ae825719989b7834e5c71dc6ab377d631758347304b35715f95480dbc636a38aa7f6baecd729299f89ada69f5d95498fec58e188caeda8bc9c59da2c780866008d63c1e47c77547f99d63557179e3311367839626d18b8e0a0375fd5048f9e31971c029f19b4c0aca32bd9ca67acf3466d0a522fd6424deb53c6e50059e8b1ae3c31fd69f3933c39e557e7cdce53377295da964f18bf52f7c540266e5e0f2cc505e7caa1da2d9a33da21433eb355d91f0c6156664fc7ce2f32955afde2099f9b9a95caa6f99bc5aac9e328b86f7)
(pk 9 36 0x4f324f0d3d577b8e7bb329def9ba8dc7263f389f2259a9914bf658acb38b0cd922f6866bf9eecd86d715bb5646ae6e1509d9e3c1a2404f2169e795fe0d850a79da8bc17130b6322fc822d8ee1b1e8ac9e2e0b9c7668a09355499d9a9c7d6012ccd5ed86f7116cceb32e525c53e500b2c729f2bc26538a2fd642456457ab505d9ea4337e31a8a4c9beeb09591aa4f00cef384e99e7676b2122b6b9fcca2f33dfe6bde2cd0a2eab4e8bf07b4b6ce113cb1cdd162b075a8bc79d729ccf7d9ca7b66e3427d9868bf1366b3b768fe191a9de51ed97ce59f794dd547f47c33645232568b214489e5e14d64c9e5868acd3f18e4f6125565b51a91f67bdcb5e335c9d01619c193c8f87459968ad16c7a14d45e707de6f988c7b6ec75a2835e3b325b2c56d34fbfc73d99aa5597e47dc70d55545bb424f5c79af767b054073717b943ccdd5c311716d3eb28b09099aad33d9adfe67b1ebb078bcaeef27)))
(br 123
(br 109
(pk 8 33 0x10aed702b2de90bfb1a118a429cc8a7a368226f394941705c25e32fc3949c5354561317f8f1380cd67d93623c26f205e2b3c67ddd16136cf1bc06548553a3704ef26ce7a97e53acb0c99ba3cacb0ced3bea66047f6f9cb8f8563745823d8e592653911e5ac0dd39be64b2913c8f25f99ebba378a1209f284b0d55a922411cad45c5f8f54d12b1f097be7da443e9329d1baee554f89c223574c2a020e8077945c9abb5cd77a84dbff28f4dd5dd3e26d3ed664171e3bba7c4432538a132531ebb844c72a7e845be128758d4db4739873f7cbba9977cdcf7e4423ed5186675cb7bc8d60bc53544d84d3e373ad4e0d01b3)
(pk 9 31 0xf215c7aa82449e6eed1a2d4b8370d3a71814f63c939be03456a1ff3703bdc6bcad54fbf62a2d4e9eca70e8dad78d537c4ad761d9802eb6793c0cf3733c1e257e46ab4d16c7b5ca745792789c0eae0d7f4b3ff169062ccdd4c2b6fa7cb79303dea80e2259e3c4e7584a3aeccf319609c634829e3fe689e57c33e346e1d3d84db5138958697f72ccd4cad645ed793dd54057ba281cccf7d300827662b68eed7fb1e6a86ed9aee7aa9112bb4aa279aa9f2ce2bdf1596f592a63c1b159e647f2be34f7fdc93c0e85ef0c8a93657c7f32d3beeb4cee9ac540636b51958e15971dcb34f4e84875af04454cf353329caf2adeeaa27e38411c9e5362d267be70ab551a0f1ae6fca5dc2e398fef28a0b9059bb34f68af23df39f666e2fc067d9edaf5df71c2ffb29ba983b61b1da8af8d4e876cd618ff1f4c94e578f8c56bddeb78eed730d3c6adf18e654ebbdaed79bee7ab18fda3dccaa9ee14c72714bb51a02f024f454ef28c33276aaac8ad9b9aa278d5123ca0b0c47bb44dae4b803fd9fc9ee582641e9d06b59d715de55851a834cb375dd16cf0e623dea55e3))
(br 135
(pk 8 36 0x13eccd75bc245e01e0b9cfd39e45e316f678ee5545936d40f5f374fb55844d6531e5fc1e850927a7c772a8bc54cfbb91f0cccfbb09e3c2d8d5770bf1770212c78441e9f23eed5f7375da5ca44bca149372a0aeff33ad6602340a1d1e36993c2ef6f2a875663266e429abc636874cdf4c78dc6bb73967e7d60d2f09b3ccdde205de31a931780d3e2fc336667a92cc058817b3d3e91458cddad912b471a126faad665539dfce31ff8e06f2a3e5da787504e40b625666abb0bf58656fef3371799ec7936579544eef31ceb2dbd8fe7bcd0685ccdda91f192bd1631b366954feabc319b80a62f173b34a5776f4667b17745a7cca34e43925b3698e71a62314db5e1cddd9a5799586fc81caad466e1739e504d4b3c624e16fbc37a3eae59f7)
(pk 9 32 0x2ec2d8ca0f3a76cc5fac9679b8662cf62b1cb159bbbd76b22a79158038f005ed772a95ed345b3c8a24e2098dff06c299bb51ecde04c5bda805feb68d3db0c9e070e8c7f71896c7247c17e39543b12b4d16cf37d66a70c9761280aee7969865aa2d9e45b31bcf65a352f186c5ce679a9e4aa779661abee7914f29f7ce02968c49efe16dec175f4d66e80516b3350b65c54a6f71a16d9e3daa86a9780b866433fe16b9c491f3af8e0c8d3fbbccf16c26ac2291448d56ce6b759ed89fadd09808a8bdfe5b4e9b3f7955af71dee3bf6833354cf3573dd966a719eb7f7282253fa373c3378be67e2d773a746d2ccf865ac5b97f5309394d63ac46af61d8bd5629b3dfecd32b0c82739bbc60b5764f1cd3e2fd16cdc2565fef1bf586f98de8dcfff73db4d8f728785bd88bc5fbdf16d169f7b8e53a45e514d5ab8e53566b0dfc9e2daca7c6ab4d8f097f8d59e3147caa4d845bd35aac1e391795dde7b27)))))))))))),
(br 123
(br 140
(br 151
(br 117
(pk 7 25 0xd5029f6bbf8a5ce26e97a117aac9645c79e1134627d361e68c6d2c93464d6e1ff05c2c3fa301cfc043b78ba884d2c1d0594dea1fb5416b92cbd35e584d3e6b0585c7e561c8affe014b8ee4b0bb2c161e14a1c93f968c56ad32c875ee04f92f09a4f9c9acf945844960f7aaca5c162f1080b2e29da8b2bccaad0e9fd145c9dcc70b9aa5ca61945a32d)
(pk 9 33 0x237fb7e827aafc9d13e47369c3ee7c0b998bc6f4614ba73af0c4d8d0fe082f2e59936a2a234f972b27aa3be91096cce89f23985df9408a8f6d6fc5e8a7a07c0fd982ae2a6a3533dc352583d51d162f69dbbf92db04b6ab8f941bb5861b5b8fc63f5ab5be1228c95142c56720dbad76180e8175b47058f515da5bd68f10bc13ac6c46feba3fd4ddec3411facd3cef193df0caf174ccf111ab87e1787e0806c195f1fbb5140e7f192a4102d75669e230ea08d03ef93ddde2b2794cd60f42bf514c1a0cb88a5cc94a9a855364b43426fe743e4a9a96f66cb1742f9d2e7d9749b3e2a3de79be5c89457d3d16570f9079c0e84af535bf3facdde6fd1815aec34ea7d647a1bd781a5725213bedc9ecb0fcbc164b45338791332b9c7a5359321a5e9adfedf92c0f9795e2ef6acc1a0fc5bf41e27c515a0b5ecb01c1f4143c201caf17987af6a8b593746eb7c6a773bd0884a85e6ed342fd73bcfb4b2be366fd64686a850d9f45898fc5e408ce641dffcf46a1ea9898fc67b7079b72119cf1ff458f4963fb303eb7350b14cca0bf78fd1ba882fdbdc36e73588b971a4bdbba844070f3ec7a452a5b9f754ec88b64bc3325768cecb2d))
(br 160
(br 127
(pk 7 20 0x8b1f84b945eff438555e03231e9a80e5b7476bbdc7eeb3950b5e1b484df579c61d0d572d50f152b7bbbc3ae557c66463d35458fc25d457edda737c87571b3f6711984c37ca3f4f95e2897c216e565e4d8a7c2398a875bf2117aff6a330e71608a59d6b73f3fd3f143983c3f07c548a2da7e53f22b259e99)
(pk 9 29 0x10e0f3129bfc562a07a121c5624a3d7a13485c22bfa07f161c53fd3ec5632077522fa9161db395e1d96e360a09fd4f857732dd4cf27e95049f8c5ca9fee78f3ea19f7ee17396e2a57422b3c114cfb09ba73d8b0c2ba7676a68ab5dcf43986d7a177b5fba884b72f458fcea39a28554df969c67322107261d4075bbf932f40a7b0988afa7d8bc66ad70b7c198bdd4fdb730cf42687570162c870949994f8c7345991e465f612838247e33039f67970a2dfc1363fe412a63cf268b0a963c81e1fd88917bfc0edf8ce3356869eedd22e1214f12c561d32a453e8af727d4c24127e07a10964c1cf63308b840c5170864a8093e4b7e864ab4e3f093c44dd7c2a3f031987f1425a7c2498547efe788cdd4f6d4039ba1a650ef77dd70bf215531cbd6dfbddbcd81df750bfc730eaf21297b84530ea4406e17fa7c4cc8fda9a714d6edd8b1099cb73d0aa793e2070c7ed1dfe39b4e6fa440e9cf27eba3))
(br 166
(pk 9 27 0xbca8242afb7e875271f254649f5d70bf82baf5bbc930acea35ec4550c2af5416120615093cbb4656ee101855f72e1ae5eda04938c53637b9d6e2a327e457b10c098a0913432710ff609d5c7cca1d6f4e2ff327fbeced7904d8a38b8499ec5e542a4da165c13433f058855c4ba1218bd6e07132b96e85138875ec4a95de7b5b9746c1343da06d8d6b845d7092d0a0b1cc3a717fbf63f1326d2e9f320ecc56d8a061f1af271f84e1f2b947fb8fe32f62f870677e3403155b4ba1a1287010a9c24efda7cae752f5de62ff0e8bc5d1bc27e1388dd7ad4a2f5d7861b65c6e9331f759293ffe29a5d3e774fb92a1bbc23a708bc5559dfec33d513d9cc922579f82f3d505c0c1d59f12e4d12506dc194cc8eed9c17bd5c32bff207d0eb6712abadc3375135c28110b0c485e7101addde63be398c9896e4a3fd36dd2047e3ab1c0f893fdeb221617989ea66512f406b98ae409361f299478de13ffe312b8b5f87f2e179518b0fe65b5d462fe07c811329ae64da5c5474268fc06d7e313745ca21d7cc4fdd0d1a5d22cb138956ec3778da17cfa315be65e84a15042f3f0eab5ee0325a2b9dfa6b2d)
(br 169
(br 174
(pk 7 19 0x31f2106d0c0fc14e81f1a1e8868cf96bf8715dedbd068514f6186a1151bfd4155107db88f846712c867e2890e7b112375168848c46bd1530c727a338fc22061feb88679ee043e4b08a1c34984cb7f5fd)
(br 178
(pk 6 17 0x268a9e42f647a1a3387aea87729667c3387a03b698a587a5a09ece58850e27d78d7c383e361684d2a173f)
(br 108
(pk 6 17 0x744b7275483099eff21f79ed359367b70da1c5a3f2b0b5863f137502c4a874f8fc5a46b32237c3633bad864b21df8553c77c5d128576d3bcb48dbf3d)
(pk 9 31 0x6593e0e93f1606ef1969f2b2735ffe00d97e7902ed4f89a5443bf0f8565a076ef425e6d7e2a7b4f89d185a05b3b16a31ebfc546bf40f27d65fa112b7d13cbf6963c91addbf16aef8f4e319bbd164b35ed6f535e167e03f2c8d3eff2599cf3c7daf5de4b42acbf47e65ebcdfbaabe4c7bf645611dba7a0856163e55ce23d7fe981f3bc74227da181f7681c460f899f240baddb64c711a792dfa27a184f461587caf5df30d5c817292dfa43422e188f6f5b53c0c812bcf88f5bf57c3e658d3d80696ef4f9bfc23756e3608368f96aeff1388f5cb2c4d7a6e168efaf0b5f268fbf35d3ffa1707aba46163ca107f967c95ccb3d7f9474c3d93b1d5f34d0e1c6ce3d374e8908fa21b2f0c0fb74e8b56d38cf93d8c468c43fb396f5a3b3ac86875729a2ace42cd83b8edefa7cf657568f5d75f1f320d6e3b758f41ccb93dd0f4eb431e6cf8d3ffb905d627a3f137be2b1bdd67440fa3af740afcd0ebc03f6e16fd1bc35af3d80f862a9d578165b9870eaf135681c77597e90daf4eefc3b8867b87fc9b381daf1d60eb7873da749f7e46837f4ce218af7787c5a77be70e9f1ec8867729d76e362183e21ebc420ec37e5aead0db7c0be125))))
(pk 9 23 0x9f31728c9ff0e044fc970187b2c0f9c0b581f11573f9402270450e4c7b6bd4c2187db497511232e1f844f83c3efd3104899ff5e7b13411510092fc26b139e71f01f08f287a1d994363339134a227159ec6f2180406e15d35f6413d78c85c2987d7614e5429681e114b8f74365a10d3ecf72506804064f12bdffcf71b045156efd8b2bc4e10b5bfc164d379ed09cd86ce243822085c58f6222127768681ec43e0b89a3d10fb9889de79f61a1b7694f848207c8b2e73691311700ff671bf4365376adc3dd312511d465a64c172cff99c7fa98667b3ab0c9f43be97d7c6189bc7d2fbfb5b82e1d6384266af1d4980b71597ee4c74f9e4f8cdbc4caf134689f593db5ed9d528954dd68b0072caf09a17c20e99d1824463eac531090de869d04a6d08ce1b10db81d16ed13659f802ff195bf395)))))
(br 161
(br 139
(br 127
(pk 8 32 0x94589c7e6b25e2acc8d08985c0e457f569f21d66e11444770bdea8525eeb691e8b08f6b3f8d6f9229c8167e66e824c2f4634362103b829e056bf687dc1230ec16ba1789b65194666b5b44e7114ab78a750d974a26707e4fb28d5509e4d16141b4549179fd2e3f1389a26853212fdcdae0c84de67503be61d389bed7b7aeb0493daf3935892727713ccc51d722be4270a0e98eba0e53d67c090a644f55099f925aeac5038fdc08849a41dedb996161b3ec1b3687da152dbd38a5c2422270442d362298326ce4167d9fd0a1b411a29a362212309f6adc365514cc84df6f54f9eb2223b32f4b31135851261109aac505c96c08b74b3d0442c428a2476a88da67684bc4d85dee3e46c957)
(br 167
(pk 6 16 0x4c3988d9972512e61953262e19b709a4c882baf494bc5317cf924264af74f938c4ab96073cbd9cb794e2cb73f0bc48df75)
(pk 9 30 0x8a28fe4983b302347f2709f6896660de06dc1bfb16706fb81125070188a7e03cb2cc845aa6899bae76ce1d1b4069d7d9fae30457303bf603139f66e8ba448a247dbe47f6b17a2c4784c1aed5347f47d8b784b1d7e314f773c478bd2227828fc83b1e6402bb9e4e28479afff51522ee78bdaf3e49e111c869955c23c72651f608fe8d26842db8d0dce87f7d8b4479976e4e76b37658751413428d1cb13e4cbbd7b90aa72dcb73ec8fe72dccf2409edc4d86d7e05088fdb7336d9c1b4cbec7d31c1b1a718ef24aaed69cca037bd68224296e72a3cfb26411327144f46b8b2744cbc6225ea9f01bb90cd8247362530d97a26bdc0d113f4724e08afce088f3769fc4e2666c0e64823fb19d1f6bcc6bf7f0c91ead29dda656f8cf25ead380d360b1272d0a26d247a492ae3cc7c5bb9e6eb9d3a29498648f27c9b11e6b19fa864445378abe49b30c9785e93ae7e8904efe11193f0a62993b9b13dd12cf1cb188dc8ff3e8677a0de041acb1cf34e5341313309d69f20882f7377269c8f0443392f2c7a3e84c2f244f1426060260fe89c645e1d51df7f10fad3a147af501a7d157a34f1425a61d488f4fe7e99717d464114b17ad68b05df62f0b75)))
(br 160
(pk 9 27 0xd94d7f2a56b374075354729c843fb732877e1c4426c2d1ab9889e8fee318b5a45737ec4d374734ea090a1d3e0f3a889c6fb0f77ad3bd5ee06c29029f7abf41b03634c974cae719caa877ec9256725b10b94dea224314929b136fb06296a6d31cc6ce7b0ef55bc870f24a2d811163d4b4eb3b7cd1568ab43608db83ca61ffa8a6fb0e4a2850794d3a07217aadc692b4e18714afce9f6c5163d6fc9b53714e4adddcf7a81cdf752615649d41e4790a250321c01c949992f4663f374b7a7d19253e2dd4c98924b5288f69c06f514d6e8c421671afd194156a1d7a2f4460edd0fd537adb93e5e9e80d2c82f984d4d3ef507836c4dd69cb7bf75c381254611a7bf54cccfdba92449787aa5bd4f540f02850ce0a259ec521f1f039337cb90fdea9b21f7a25becd7f25227a9729f37d4cdd2f4245d0ce4b0ecc0be8b4e1766e72423fba9bf4d95c8aaa3a8352cc4fb215110ece19d242e641cc13f14c53270a226bf8b16ea6299969d1857532f0c97a128a1e1f)
(br 169
(pk 8 25 0xf0f9adf37ec57e9f461992a8491e5120ba8da430ced741c4dfd173bd37a23f5f84df508f539e996ed2abf6420fbe47a8e2f5129f7e8789a5108f29b2c0fa7e1db38a57e8887a9f9f423d4ede9f78f823c486b6729e48113ed7498295741286b688f4f8185711f3ef3d52b1e8a87492701e353a55212d0360f8b922343ab729c574211131383c573275168a617621f2aeba12c38a642b72dcc86a1c47944b7838a6251315d0e48b70351e0fbb4243a75438689c58060fe58350e5c90e644a26cb3101cfa3)
(pk 8 26 0x4c9d110444d74478223d3b4721cc3909957426f908f69cda09270f49a850f9bf215bb0d053a338e5da718f9870d92ffaf729ae66234096737e8fe329945de6cb6f50a176b29d5a47db421127e119b644223028c9b29da6a21187ce4390bd46cb51f70c49dcd88da7fb022250fc09f21f15385214a26bf128aed31547413e468aa1a3b61e8f56bdda6077ec8f11b4df6089f823fa26da6f77ecd7ebaa68f4725381c34fb6b049f63253a29443d110d11fbd02226745332f671362882ab4672a95c7f63c3713c4fa6887c8c26d3dda977be8633a669efc0febc7f14d1bb3446bf256bdac15c96c7ab4a7205528c81ce2c74cd685ee79b38d454e9392096587a1f28fd9c4c57e850f0aa46220503b7afd568ce4227078661cdd7a82c3a5d73a747a5a03))))
(br 112
(br 217
(br 178
(pk 9 24 0x6211e29888d40cbcf91327cd58f01fe806179e9f28b35bf4cc19959710daf3101023e7433ef0d9f85055a855ee27ffce1311e1192098d2143bfcd4fc714b047a1c98fc62734e7a7c2ecb28854052e56bdf9c0f8fcbc3f25ff4730b9e82fdfb5cfe219d43e187e4bb50300eda2432f98de3f7aefc4718e1643352a02254694d3a3cd9c6f712b681179e3f7a90ca6d795330cd6989af7f0cb2885deeb686c3bdf9bcede2387c3f154fb2c2e0fada5e790bc4c6a4087a171961a6e522718595044fc3f794f85f1662ad0170fefd6d12066bc344e16081f94c8e791bff50e0f8dd6afd5a23a73c62d61cf702871107ffe4d09a89041f85189eb9c62156b23c2a6607c7e0615012fa5380a630423ffcc39cf6fc635a5b88ff7936619618aa5c1f997f3ba178ac10d9085fe7bf4b2a61f8b954179d350bc0d0a02ffa01088a8ceaffe4f1535661cf59179acf9238579cfdf72d)
(br 166
(pk 9 25 0x33f79d625561ebce2850b97aad1fecc967927c55ea4dfcfb2f4f156beeb7eff4be9966da152d0cd19862d153f0cc0c051f92eee9e2b21ab7779f8aa3b7ed7973ff738ac0646470c4aa2e3f150f847135df38b1e42cb159f60507dfe3f233cb0d0496172f07e77e9b28cb0e26df21a3334e2b75addfe3386cf8add3623df4dfa19efc6c26232b2e4b81bd37c98dee85633152f414b74386b7ec76e9f115b8163c1f19adcc719cf17584726c7e367bb13eda700bba18e8d0afd69b0c7e5a6bd5280e967f91fbadc5aeb15e702ec39f63dfefd2f1bf2ab686f15b3004b42b247f04c8ca00feb9d05fead1797a25ca89bfc5e340a3f07c06462407ca8b4e27941178060f9fb3b57d5a4b488062b64173e49b25a4457de61523124fff87fbd358ef179fcca6b1723863ec869f6fc9091ff437f64688e79439f6460216568aa1b5b43e51274548f7b9fc23ccdce19be4d6136e727fe07e5c038505ffa474905dfef2738084dee788f31dc0edf9e56d0c79efa5507c471bc409897b0d18afebc2655fe15464b3f098df8991df4c45e9701ab568f786c7fd78ee31e70deaa63ef201d343)
(br 158
(pk 7 22 0x82fd59059f6ff0482498d068990c0ae7569fcc476790ca344c5653459f2e73f91d0e744d7a106db45b4365573953fa1cc55a37bcf534c82e5323a5c0a37b7af3ce2511f80cfe542625246679f706a58fd17b9c06169d1dc6f19a147e12cb492a96847116170b07c6898664a9a45bf44cbc8236d7b9c23fb835542a25e306c1655d3)
(br 174
(pk 7 18 0x4782a2efd267c492023f0d669937f7fab447d997a7ebc60365882862123caf5bb0cbd0d6bb2d245a3f2f3f61ce79708a445603358f41efa8b98fbd125ff457845edf043dff6f4aab50e16497fa3)
(br 194
(pk 9 24 0x17169662cbc4722e76f4f90bcfc3993697411e904b5647f2411cec8b4217ff92c8b013f4f89a873ec2e8b2f5fececd7888b4037977992c2c01952f72ccb49fd00c7f97a32f5640279089dd5b92d2e92fd23c2af57b83e0b6b00c8e1442bc8f4f1088a80b97fd01f0b2f1dd7c8579c2d870bcaa424fe1a1805f7f3a327cfc8e6594c34f93f936970cc588e4b3b215b92c47261785e17bc8e724793d7b84ca8579c4dfe9effa96e0611efd8535e6615010a91cef7ba33bdee239ac967f156e8fe330885d088cd72f0fd99fa0197addce3f6f42259f55cca67eb592e3f595cd966b3fa2ca6549f17930a8bd19de56978c71a6b7b993f42f5b90a3b3209f6111f9ac34854b51e91568bc54716c1418366bc3608fc5ac31dd8e56723359c6d7eb85f9725e3)
(pk 8 28 0x6b74813c62d26d66792580c2ffd0c8be1c437ec290ef8cfae642538fd7f0bdce43e1a08b4c8c7e7ec89fbea0a185e975990da6114b1183e6b25accf2870d4ea0845a7fe2e0cde5fe2f17a0f8a94e2f65c2b64f90d9925885b3fa377ee85e17bc6975991e9e2c0d5bff8a876426b4ba44ffef8d72444d1a5c78c454e4bfbe7be872423c0c8c5a970385c5e1aa6aef94d7ca7c47ea8b54a6b14fbd29950bcfcd79208fe82ebd2593e6ba32605ac92cd6794597aad438093e03852144ba2e15e5fa78bd4479f64d844d717a165e49d302cf907caa7f2889bf4a63f2a7afb8668de3cb))))))
(br 231
(br 166
(pk 9 23 0x2afd3585c23bf406fb310fb2afe7fc508ed7c28c4812f2c8a9fc812585ea500bfbfe83615ce531998cf80e5c1ee5caa7c6f0b939fa167977b8deaf8cc1a54f67a27b939682efd009fc7314c9e1c2a1527921bc92c4971a242ba627c0b7954ab212af8cc2e06408069b35e473f82f142a732a59735f0a921f1fc56cc2acfbdc1f4906f9dfd7f93a5c0a3eabfd3e1b6b413283e242702849794783e9212e213bec06f27fd4ba083faf028c0b88bcaadc31cc8e7861a03cd94f737cf8270dde628754bfa619785e0a17b59862a6b7f99508579ecc32adc3e194fadfdcaa579086c7f975a22f3edce3de7d8f019f623d887f0fc10ede1f7187ea9c24c71dc0e82a8eff86167493c89b4badd310cfd3221a74a8da59c3a4bf20a5330407cce993ab7451206fd343191782e54f904c903f15650fde1911f9f7e4c0f8e0c5d6e7b27cc8e2bbe2b922d146d53ec09d3cb80c27fe27188cca86f6980c4e5126897591bca8584c36f78661f4382cbc7789a44f1328b9fc1f23a3)
(br 158
(pk 8 27 0x1f25c45ea0f0b2992e866382ef200e08441ed5f9cd9f2a6c5181512a63e1217374971610c4a280c98e2f533105cea695699f25303a2cf48a131211039ec67fa20c536824e2d78080b413c516d7219507805e79446d298f482064704887c0aa3d4d1985a2c470d38945fa3d2995137d85f7fcef238684797133fbf4a8813d1b466624bb2093c68a4e150902cfb0292dbd29848181f09331393a3b89b52857fa14a4cef62289b4ffd32f05e32c1039541f78c1799159e89f2605abf26ce6c774e9373bf478fcf850f40b11c34f97ea2d64a654a20713a145e5a6981c4d3d86844fb09c11fd2a3d08a4e26e378d2e13969454d18101079fa2d2f2740dc4fde7b1683b1a0109ff9a65e9724ef0d11c228a7b87)
(br 178
(pk 8 31 0x82b22607dadce211329a8f79ea692c0647008867a15330789c5b4050300e7dde674564772987dfa379785ec43c83ffeb2e71ebe4089ebf808ffddfa2c56712a2f19534a73a20f0b94c6b7c81f6d3f49e496d25c38333bbfabe89aad07ca262ef31b5cea69ac222bf02c543c43af567132589d0e5345cb96e1a4b2185055c08440a620f38b9cfd8545931986bb70d3d896661b12d4c73134ffa683d39f24330fd98a606fe2736de84a7c3e171cca27c8dae05ee975ccc4f2260283e2f85598269724f57f0bd249c17b891c922f28a143c36b29ea2a1781b815ccf2b3493e5ee621cf11c4e4d13e259b674c69a00c2f9de3)
(br 174
(pk 7 22 0x2cfd265e0b0dadd5f0fb9cf697098d07a17ee1e8293e976b1accc30222fe7ebe225e08d6220107c910c2f3884f4dfab757e495e0dd735909baff05a582f1729b4d7a0aa5c3e7e8d6b85e4c2f4bd4a7f289acf897a4bf503e7f0889a489de3125ee8b0bad5569ec662d6f5ef92c7a9d0183c03fb663f909e37fa3)
(br 198
(pk 8 27 0x30c4d8b2545e8d6e1b3e82d9c0615fd0a8b92ca80d5a1ae05736f547847791e6be9447a0f198330f9f621f024b5670cc5bdf6b88b79036ce59fd2f0af3db4b2465a7798471783e033c869978c21ac95970a939fefd57dae237c931ae1513439fd30bda6d73eed96b15a4c8df74df27fdf69c9fbe986bdd1718e46a70cbc4179114e3e84ebe119bcaf3f6740fbd9acd7d3738b5067ea13f40507cac5ae70b91e3e0de8ccc07f4e7a1937e2ecc181170883c55a715faa38ded9c79a307c46472181ef2273ba4b41699adfafe3bdbe378273321c4cbc2b1bdf1790c918aa5e9a29f4c78cff2ad3825dff7c336641978f0dfe0dc7f3357cca3bbee84fa6f7cb329df95b4a2a68e7ae7be1e963c617959b395b209cb697958f4f8a1c9)
(pk 9 24 0x1e9f61dc2e5e2749130ab3b208bc2c6e92c54cdce2764d7490088e260f1f216529242f6bd973ff86b922a23fe84dfb6637f5e08eb2962659c91396654627b0d413eddef1877eb7f248fb5983d1626dd41a5acde79950e034f8df0fbdc37de32675ba2179e9fe5479b04fbd0436a38df2d3bf5e07d54932e59a0cc864472f56626638bcf61b4607c7f1024727d18767d89dfb6d359fe470e2397215fa6b262b3adbfeb549b4b89defa0ac9812392178a803248d0e5a4f875422267f2f4d6d9cf65142bf89e566922778c59d4707c4d6d2cde35cdea03590782c1e97acd173e976e1527c5ebaadeaa563e0b413c9f63d6769131cd67f91dba7fa5bdbc51268549430b9bc60f2af3daf7799f627459027c9fdfa4bb5a14851791d0e260e3d7797b9fd176605ac9fd665a151789d6626ef34611f7a1a1))))))
(br 224
(br 166
(pk 8 32 0xff2b404fe9323c8a424e0cbfa4fd47b0137e342bce09051e6db5f24924a8bd0a6600cb9142455a61f0bc34b457c1f8a470a9c4f7f507daf3ed52a484e997a6b738efa445605453e4982a4d2217259f215927d938c0857ffabbf3e5b8ad90f2c4fb0d013dc35a5e9cb916141a5a77a290af2011323bf80b81dafd3eff15857f147f2a6bf154d95f1f7f5ce4c26478bcf119806cc14de46d759f2ef0e8afcefd311d25fc25fe268bd18f20f9de4705c5e8d2e4ba1094885404968a1608f2a19a37ba7463ce791e5acb22b24464d4508d893a4797a5c622bfa1bc37f7bbccd7b10eef90deaa424e318509c240407c4b0d2c8a4743)
(br 158
(pk 8 23 0xf297173fe44bd05dc4731e3fd0086944324c4e2b2980f9538bf477c827f3f46908ef9309b5e0ddf9e84ffc481c0107c1f0e09afd5f5ce16fb09989ffdea3dfa7b139fc3577c57ead288efbbcd149764fd38ac967fc2e071dc6d7392e840b552c9323871260307c6f7fbcf5aa7e935cea6c2816717f8cc4efd1f18a1a07e14eb26fc8df07299146d2b10c4a1c77ceb12f0987c9b139f7de791580ef613ff0be747c9dcbeb11f7af450672b642f3d188082e010f3ee9f2014e994b433c38831f21e2634430d551f100a1bb7d0e556bc4c9)
(br 178
(pk 8 27 0x104151d424153a7c1202b2530d1586f4bc2a1c4c4e01f9215b223c8247439342423dee4cf3fe1e447a682d222b594f8b4f19249cf9c29b46633c2947893c56880d5a0109889ecd5f91e7f5df078cc63fef8544b5e2d07a450e78dafe4878e165c26a48a84939eaa60959b813f804f2137439ec220f5df4249513fc7991c122a864b8832e112a53a1c1e718deff4285fe8fd79088041e2729c547a7e8dbfe032183724cff1207e1c4b42968e07fc0585b33f4a7428989673592dffd221bc5c4b8721c96b099effe2a0324878c6143d0be720927e6792185c84830e49ef0e786d12c6d0dace1ecf87a253e87a16870d87c79138440607ec8b5ecb293af0470f01bd7811dbcde1eb12f)
(pk 9 36 0x26823dc4cf186c5c350e0287d8f9ad6e1e3264e23ab39909cbabe3ceb8f49f0bdc50af73e57335a18f23c97aa567540619d9ca90e267c4175b45a0307c2fe9f94b0b393e6427fa9cf1dcd64bff118a65ed76754f8b673f97a6b91ce7263d0ff2f4739efe2015d53eaab3b3b3ba1d7798e68203739ac2f230f320bc8de4bd35bed2231171af1f3fcdf3d1c5fc0ba37f14f97a013599d981f03e5e273c62d1985c8dce9785022b7b34bfe85efd233b82e0bfbcaabaa39bddbacecf911d0c0f9665e2d1ea59fab709dfa2f4b1f7731afc9ff8f5af04edca8e28c2d3ed0ad79189c048724adbf0b43f89ae735944089e7fa010b95b7ebbe33b34ba1059a613823d07805fa03375ea42ff055170d0b03626abfa710995925062a380845094cfd098dff1fe172205b1ca21089ff5c60590c0ca80f90a185c0f925e8a2c4f6ff2f04c9671855f84c2ec0b3b1fc6a95de62bf1e837fd5a3be78cf60107fe80cdd773c1fb30be1c61c94624167ace530b90c7324a596e4bbaa29a4a9cb7ceaa9aaf9ac92775b9e29ddf0d8979d88685223be3fcbc4dce5ba9b4ca72125ca92d226b6ebdf2dfac2f11cf5bf05d9))))
(br 203
(br 103
(pk 8 29 0xc09a7009e42e5e9044859a9c62bf2594c35cb9e8844d6144788afa251972390a4c850905804d6799fa1e870488f453d16cef3c57bec0e79288c94c4cd4a8afc972e1143ac83cf18e9149a150f8d7fdff3f5fe010790614fb1e848ad3ead5134666bb3048f1fe8a8544d80859ffc6133e7ec8ac88a24ac2326ef1a7e2c28250a4cc3ff30da9f86f3885cf19810e6912142b67079e359adde0ca223ac898f425965e94d18d53e173dfec7ad13ec2e3d7cd1416875915fbf4bd0911e59fac3264fa1f2f)
(br 99
(pk 8 32 0x837f451fbfd733dc8f36aa38fe5439e7e8a9c5364bdb41fbf5ffee2ad61fbc4788386f9d194cc3dd026fe3d5f4dee310ef423c8cd6a3df613111fc6d7e855f2b29725acd1466de9c7f31188fdd442a46274eda22ca3e709c382304465e6582c5496b6acd14a22bf26c479fc6e79ac82f44146b1505817147e65bec0e0897acc0382d8146f18d4a21a82c6f4f8e918d54ca8dcf1abe2133682223c8c0e26718de373c57e1b170bccc1d78c2197a5855fc23da7ae2885cc8577a08f0b858c9dbc6e7979b08addbd25ece0ed912e17142a6a0946973c63d1033f228a8065e6b31e2bbd2734d14d3059559018a5236b8bffc25c50fe7ecc094eb2c4d018ccaa7f456a27168b1e3a465446271bd3ae04067e78d667fd35f21f)
(br 106
(pk 7 18 0x1e309de5962a3f19219183eff1986d37b4ed72746d68e9d6d3c62ab303eca1b2d123031191cb3d70eed33dcff8d76fe19a757c1dd735dbe3b93724e37a7509a76fca714fae8a3335dff9c8afd2df70b4bc2a0f9193afef1)
(pk 9 30 0x7994f847b709138fda602c7bee4bdbb9de78b5a6cb0defb2989c25fe549734fdc6c12f7b31ad98a83c2e8bee4b06f7e63adc82834b8df5bbfae6129d6593a82d713a5da7535af73a12dc87f31fc674c35f7c7931ee54cc0b7bb4c3a7d8ee9f08b2dfa3d02c0b3d3ed976eb2530d8993b8f0389de30cc7fb70e793bf314e5c78ff5bd2dcde5138c378d9f27eb5c289f23c387b8147a2be7176989df35341e3f19b2c337f88e5438fdde3094654a877022a1d211bc4c86193f38c8cbc3f253ceb4ee278c4eb88ffede128abcd86fa6ede9ac7ffd1fcf332b4c9d029fda75b4748ce30f1bf8542c2bbd35ffa3f27e528364c6f592156e134de0882f9bf20a23ce33f9d16991a18e239e698b30d1230909b8eefe076514e123b909b5fe1b4a70b08f0eedc7f215b9bed343db4368286d4310e0fb88505c120a98bc473c423b2875bf0e78a76988eb36b9d13c605effdcc733860ceb86cfc551d0ed317b4e788ee57a08517a2455357c45533b80b7a3ae32357f2320a28cabef7b31e3698efbd2da41d3079e36fc26829ad4d57de36e2369b2864fe1b43a08e9f21f))))
(br 196
(br 91
(pk 8 23 0x1b436eb63d048aaf191be3446f838d50ceb3da134f866760cfee96b0c76410d2cd362d4fb0c7acbdf8c30b12076873a04c5af836dfb56762b19c54f1a7c7a8a65963c7ae45127f0677e928663c246880bdfe18071b01d0da729c7a8b5f09b4b993f8cda738d86822d11ed76f8298f69cef6f84a98f6434105b5c353e8a1aefd8f014ac7a8215d34f94d2e6433994e7ef454f94caf69c32346d35fae4706969de530d0395efba7c43b15e18a60b78c6fa13f6cc6a2b21ac89c91146fa1a5edc8867f8c434259e1b4ed78ef8966c6b1f89c276a0f44ff817a6698393a4c27136583c7edd27c8e0ac25efffd987e3d63c4ff4ff4b88e3389ec824d4f1b1eb32d4b)
(br 49
(pk 8 28 0x35d8b0d5f09450593a23e9b986863fb8c620a1cf3e6f91fcf909da28a2a2f7f88e363fd66082cf9353211c26c61c15626661d681d4e934156885f21cf329bc458205b13d0c46c0eff25994849d821f04d2da612199f65a1d6613b53f0c9af2cf0d5f3503824ce3fba27cb15b4a75693a1b2f12d864171bc724b2619902968840e71bfdbf69c83758f50eb681466328223f390e0907bfc553e3a3f1390c5a2f32b9d18b33a82af0bcff0f9e31bcaf1f8b5a76b86c8d5426c166de46fdd714a2bde23c58ab4662bd54620f9185cf5b4660b3799b35c147ce9ca754b47bf5f336d38141c64531788da8b5bf4e8d8a6fae4b3116a2e18f1bf43f123d0dac9c41de1824aa73d6d237f10a7e9f80589ae0e0b1fccc3787e08d)
(br 63
(pk 9 28 0x639ec96df820c758e1ada2d1f65eff1ed09af213e337c25fedf8b75cca24b5c5a9f63dede30f1828bc379326e4f8d8b5e099642326a26c7be4de8fb058f4173f78cf95902944c5e3039a8cce6ff016f68d0a1791e6f4de01131ed377d10663b5cdbc39e653e486a384678da77b198ce261bcc9bed37586cd68f34ec7acd73491337cc5fedf9081f9c6188908045a653fb9fe6698c4755f759fcf919ada122d329e373d684207456bc1239ae821f01dfe922f6fc1f758c505ab9c84f63ffcd8f56c385425bf37c0a37908755a1cf1307d5e4f94c223d058acd3c784f7316735f9635fd05e8c5c07cdffe234fac91c238bdae3daf966285724533f5ad98fe2442f1924647e3fe7e85a7d51c255f451fc5ca80ebe9ec66d7051e88cc6fafad70f817fa2ce28e59cb09b25660503c1ef24857fc7f85438992416a8e873524d9fea7c660f885184bcb3502cd62bfd667e1f802162420c1626c14288f028de2d1e37b2bc366be1978d)
(br 77
(pk 8 24 0xaa0fce9fc39ebebe6c0ed399b1bc96c307dfeaf85d152e1246547e1592ad248fd3f6607c252c82d402f6038d8f66a5308b0c4dbf37cc81f41209512e799b2387f6b6180454361cf231bdf319a8e10bd81ce21721a15fe0113493f84cf191e3c6d61fca90c96b28adf8da537c791c23b504d274c061578d146d5981cd34bb53fdc43691cd338a30ace8d70a0b9987c1c19b43e78eb7bc2769be19a8b4640ead20bd8f6f93f8f682461f1fcde0a1187c07ef8705d64927e1308c2bcf29924f53e13ff0fd26cd6d24a2890743e7f8fdc42d6a1523c4f94d0b6aa8f0907c4cbd3c68c452a3f238d)
(br 35
(br 245
(pk 9 27 0xe077af038e6840beb7b3e4b22399317385e350ca9ace0b0c8308ffa15a3c3f7c8820e3a05bc7de29cf882c5612339e320c120e82df29bdf29c270e98b0d09f234d05beb36aa8f5a220ffaae719cab8357c7b0f1b7ca67320c162b09c8624146183787e0f7814c7208e8ccf943b9d5f75d4708e0f90608e3a5551c658fdf855bf599f2af918d00fa1fbc4d0a3f23b277bf72c78e1accaf9bf242b2709e29af3c67f4943accc7a9918fdec0a1313ae1bcaf8d490df479be3fd4761856471edf21578cb4431dd7b07cdf73aa9967d8fc7a2b4531c24477fa1cd67cbe8cce7623783ed334d662d49070f183c3ef6c784d6678cf25e3c6b3591afd4b07b077a24182daf1b4ef37a0954791edde5e1a12a619b5c5aa684bfd04749f535a6f93be1c0da1f37a18d49b9c437f0c92c7f660741c072f1b4f95347e792381a660fbc6428e89782c24f2b33c6c5ba3890d15256d0fcb49f03ffe541bfa018de388fac42a2d110fd24252c263f3d83f4d1fce2823fb31e3e79d)
(br 273
(pk 8 22 0x115de26172a871e50aa532c542a479f1698597a025ec1566f9048242fbcc87323fc4b1e713ff4daf192ab9c46fe9f43196efc7ace09960e1a6432b8f65aa3c909b0d5f2abbcfe4305a4b531efffd06837fcd9dde5e0b95618b384e4315246aacea70beefbdf273da623f2cff1545238e27b64b2b6be6490f9acf2358d3f48e03cfacd2c77b4e0e63f5c7f41abe3daa848aa6a0f85878c74fe6e79670e07dae13bf991fd65be02d0accf217196211c7b37968473f9ef9c0f8de6304d3359a76a05388bcf215b1e0e3e79c7cb11b9ed7a1b747c43a270197afd3c9fad70e9e3e7884338a2e3758f658485c98f88583a1708a1855fc0730d883e3303e863c7ce3d8d09a483e076bd675c8f9d)
(pk 9 29 0xc78f20f9918f1e333bdb2f5cd71e33237918d0901f7e3e21ad7421bc6a65dd01c0fa4a5ccba21dd731c4e66d2edfb3dd0e78da826ba102a9ba481d061981f37a18d77b1afde84bbe0e43af82f7b0dc30a86968358659192f8703e46fd11e79169f2f99de6a6f6f8f7ce08f1d30c15689f20f8e883abe1ae7413c6c4cb1ec342d666af98c76bb100a35e4efaf90628ccef072186e7a08cc3e1e30d83ede3512c0b640e2716accf2f906fef5855663207dec4e26437e9df156524b35b52c1b86fe1b4345e78c1f73aa84c0307c34f88afc2c2bfe05e580f84fe79f606172f1e34b85e14cbfd0fc620f9ef5e010d5b5a8129b3f4fc7a9cf3c6c083f1a5a7ed9939eff921f6863c954529d25644b9e78d66fd16a997d416b927fcd423c6806a77dd3cacc0b1789c2e857f9fcf66a11f6d3cacdfbd6598383a5a59814a63b4b9d084fd1b75d652e0061f6f9c1c102a1c36855f3ce457447c8d13c61bde0d35058af0cf247)))
(br 245
(br 7
(pk 9 29 0x9a273c89989192cdd59a10294d7b4f8f646240f99c45424b0dcb0b4d7bd838250c1a0b2581c277e3c612b35a2d7a7c0a0941b2c0e7ef7866d42a9212c442c1df80a31d74308e63ce0d2d0987ef184c4ac8b50ce8eb6a3391a1da67f27448d83a4eb11bc4e3f2bc3f330d9a8d54d215475a2621f39d3a4737fa63d968ef3f168da3c6aef75868ac7a826ba59fcc8fbaa66be59150886d42479310bc36bd4d134cdacbf4a66bde4ea29c1914cd080fceb1c1ad743b2ca67060a1a27e838248a8486f6ff9b06f41bf84377ebe7444e6b917bcc4ce35323e4b409a6b2c8ad4a63ae0a17b3ac7b07d31f212623db565a4ab467ce75b7e928af7caf99c246cd78ab2def908482f0ce62bc1116917faad77b15fbf35dfc4c2d4fce8f1430c709d713a76a3807ce351b1fc4f0d5400c3e0f827cadae72d123a8f79e5927137a6fd1585cb314276a7e9a9302e9a4b32c16f1904167a7f1fe1433a9b240b09a1a289049ecb4130f8f)
(pk 8 19 0x17aff38a1f2c470fdf293f44331a11f7a1f8dc84e1b97906b9b27c427e3c6964da143e39dc505886d04f3a769a0688e8d24564b08a89de6b8d210d94caa36b1e5e7bfa613acc322e9f0caf406d9c6a96423c78f1e72c3f0b6f40b120bfbc470d85edf3fa1b75fa09e3da67fbf42ed459c2fcb3df92498b6477434247fe987c4c8d4d05cbcfe39ffc5a7f23531fbf46605dbedf84b1ecb604c78b6495))
(pk 8 21 0x8202f78bc03070c082ac8d22c38345ffe3d969ae7b2a3c669fbcf9c8277ebb10c9be78caf43e18fd316057d5686acbf8031397b0cb27e1fd35fae701cb52dcf7315429e33fbe63f7e80f04355a2f169e41f239de19c56cb493cc13bdec337746fbf9045e1b863c7ce41018dfc36265a494c247f333bd8bfdce54d7afb8305d8f18fd799d4dd5f0d41467038688cd4dc7a2bd60160b9dd6d76181dbe450189158d9deaa4395e0b779a0855ed66138490aca5c5a0b3d95ed49615ff3fc7ecb1a3515550a85d0551c1e3f0d213ba3683e7923b741e40cbd04f90bccc07e71f67e7f83e542f134bf79af6b9fd8135ffa6bcf191cb455a19a13c88e0561efc2b2be976654a022d9d)))))))
(br 151
(pk 8 23 0x5d3e6bff9ff141f7b81fbcbf86a32182a84dd593ed0e46164281c6bff4b0aaa623c319dd6cec7e1a0b3208d4dd633909adbe8b42b7e8acec967fb5efd3f497148c2fbc23e74e86a0bf59d9ac7e2198eb99f5559dbf676eb19def82ffcf45cd06e62b1dcc71670b0c70b1a3d2992eb3168a54a2792137e4c59fd0325864b47f8f118acf23d1543ececdd1fd986b97237f8fc8a06230faccb34b15b5)
(br 139
(pk 8 34 0x104a7797031406b2a3c170705d36afa2c1f23855aaa68cc3ae722b582eb9bf5067c227d84e563f628cdbd3589aaf8c9f61d039be8b3f7b88d053af73d88a4fbc3a113ecbd1e40c85b278e59967ad334e334f9509bfd09d2c48e231c84773f29c47864687e2e1352c2acbe587f161563ff43217850225407a620c2a1f4f8f58f0b98e328b75abead15f92df6659c55f15fa9abbe792f51856c858ad31d3aaf8654e4e038dbbc4b3f048a73f6040971b9b098d14e26fd85099521496ef3094b8fd7188f4e93c50cd1c906fbc8df462e03088fc24118b04628277ed3b3)
(br 181
(pk 9 26 0x15b2d15ef89a451217535163d0491eb3008fd3e7e888a7450fc042cabef8fdee2688c85de78acfb4f94d160b42cd71e27599149837f4c79e8532b2120e585d3e8b1364d660f444484da9a64e04b1e4c23fa6f31e05a49f2244781d0c55fac83ed8ed5961ec52983f0f8934dfae723c7d939162c6aa24b9364c0b6b0aecc63ec83818a6a98a6b20b389ba334f9bd1834ecb74229b61a7c56c7d25fa34d954ef724c517d8253a29549cd5f9f67e2f9aa3837f78774c4e77408aa5fd820526136cc8c3b899f6c784a740a791e69f45009c55283f4d0ded626f9ffc00def85d3632530293048098f11137167e8fa7d924f45a9f07d971f807321f5f46fefa1f5184ddf4064ba303e3ea7cf2ceaa1864afa3d9c0d0f95f5cc0464d42e8b7f9e4fb14e4794d463d4f8671e161335236fc26cd81)
(pk 8 28 0x32de486f7d8f20bf44ab3bcf31f4d1ea5c35fe4b1932dad0a8b4f9fe2263ec80c160889c8b13a7c064c23d4524ff3f113944d6269cd9d165a1409ff138cb5d0b3eb28b1ea5c770f8b30fdb429d9bcc5248844acdfe85010de0b3ec061f80968dd4f84a304d170eb5e8b4173ae6de94d2697008640c77138b4858f08f125985c1f4b9ba9f5cdac79cb7e864fc0fd91cdb5fb7a6b25a0a182cac63e2e922761b7a26b2cde9fbf4df8903e16192882e08bd7fa58261f8a38db412019f8044dac4662232700c98076d25a5de4233f1a008fc2f660cbee4c37fe9dec485ce3b8cc797f5ccc35302f2caa26c6c6304ff7b3f5ac0213971ba274c13b596b5)))))))))
(br 196
(br 77
(br 117
(pk 7 21 0xfab4f6369f6de919c4684a7cdd05bd596426bc2268b4e1d3125e404b3fd3841f4911ead7edee33b7b7d11927842416ef3327e29a68a22131aa33f1ea4dac4fa9b5cf359ff6623011acda7f91ec782d145a47)
(br 127
(pk 8 24 0x22d6157fe99a751ce2aa1ae9a30169b97274da66c0a331f20d13406abc21dd6b1989a07598508c36ff89a1aaa1d57025ff095aa6cff1129816810a91cba6fcef170889bac546f27a331f0a0220a2a9e7c6852989b2403bbcaa144bae157fc51be5312bbcf882c474298fc59f32b217ff19a9a3d4b9ad25ef82cba57450188e856595e78c252c3786fdfc13fc058880676c1a8e2b2e4cda2b2c2e41131205cb88f232a2321a2aa3b53bcf1c29ae2b660b9ac2564f1a2ab88bfe96844b3e4724f094ff6a063588b2cb39227c0cba16211201c51ade334dfe2a8c412b3a6b88cca29b492717f918d4288d24f192c22826667)
(br 122
(pk 6 18 0x3bc1621d78ff23db443da9d0db0c2e26c273ed47bff80422ed3e4e30b8fe6f4f1aae8d4487e6bd0c2a49ee57551fe47ad01c012ba611f37)
(pk 9 36 0xb32799d31f92c99745a3d456f4f1298534f63daf2e888a711ef782b68556f3deb41b0b25ea78d96698f1b4cf66b3f16a7da8d333c2088182d7e83f7694c68378d5bdef953525a164b2c041592241603982c906d4732033570a7d1425afff0541f958dbf53aed5df12b7e554bc92053ef7da735064f199b6bcbb256f658492c179b8269e3f070aa226709eb6b5e5d69c92aafa7b1b45537be6cb19c2bee033c60bef00e4cd30d092c991ec92ea7d146623cf1ab8648e420fd6f279ec673c67743a3695d9b97a2de4c92a8e0575f0bbc638a844af1c9e3b212658f22e3c8fdabbc7a137ed4c2b240a273c5d2e2b5908899f2a697f1acc9b198da976ff8453925bc796a159dd3f32073dfb1e815de7ef18367ca6af4398050a5eb2c2c247b9e37ec9868fd5dfc191365848fc16cddde576a33e981914ca86ceebfb5d86e2260508a7d9b89f327ee10fd5d4d7f91c3be5e92e2b1b4c72f44cc8aea6ff2decb1e8563be169fb54912e550219d74f9ee2b9f8dae13dbb4b7b4f7ba7b8fd3eef152f4ce0e8ceaf1a8a88ee14966c3f659a88e5eb5f3704780c2e4caf3367b198fd9be983a3))))
(br 91
(br 101
(pk 8 27 0x2cceb19c99a384c1da80edbc23f0c7206d8a795e1c9fd543546eb5382469d6fd84c1198ee7a764b5833c9f7c9cf42028e8ffda62b38c4e6b0b9303cfc71b151ed9c164b134f7ce0ba48cf96204369f7eb0c4da163d6d2e82c1e4709fe7465d13425ea23a8837148c5c4aa3c669f5905be6c7b2cbad3119f89a127b7e9661e272cc511c92888c6c384725a7c7e1b31d14ba7ce0ada6213c78967a099226d3c2391b9c4e12df13d5407c3431188dfdce4b019adfaf188409fadfee27edac4d363f1dd59219bc1b604ff4388e9e75abc3f1a1b55442337ccaf4f86d0e0737fbc8a59f586c248657954f4d787f6678da393d247a1b821f)
(br 206
(pk 7 26 0x7f270bbfc490f66cb5909d0fa6097b1e82628d6478430b88f121e212d098182cff5991c0515a75e33292ef01a7ca25ebf61a57a9ae1299ad0e0d12b688f2743d8f0844ff87fa6414969c7a4c3286239a7661f)
(br 56
(pk 8 29 0xb2570da70cd97a89c47079ac663f05c1d3284429e38112a48e5187ca7be6d31fb8c5bcefe8a21129f7eb1eff37e3504ebc465568a108e3ffbc6f2a7935854fcd5f24b9b41946120a26cfe511bdfa033c83c2ba38e40ec4632446ba24a309ed176dac34311bfd04a773859dec3b33d8647f423430dfcdf2de8c7f4f31f42c7bfcbd0905bf55ab34501f09dec35782e673fc4f92495bd8f16a7c4e7e0cac4d25c567ef51ec69c34562d5105de4727b4661cf88f59b507e8d250c166182c4c384e6b1a85cfc3f2a35e11e92f148138487fe1286a79ff8f10ce11a167680fdf04d79f11bff4c4221efcaf05b8448a27b873b42ed1dae875d0c8de13241b661f)
(pk 9 28 0x21c4e62421cc7e9f139accac8bbe3f3996f13a0b472a230f09a0792353f8abd7f4b22711c252a9ed5fa4d88f132f49e1b6587e9365ef96f1ba1e031511d3e07a4d987e7b478b78fc1f41726e3cd972fd7a83c4ea3ebe13c5208c1a13db4e36b4d86ed2defd2bc3bff03e493c63687018b47a23bff1e63c7e3d49124f8b48ac3870b4e81527eb1909f470586c33861336a086b0586470cc90da5d628727f9d0c26fb45311eef5373023d1b3bdaf431890c76598fc1c26ad11eb3d34e9247e437cdbf039ad7d76bfd6d0d4e8cd3cf61a3a7a375f39daaf01f841a4f53886ef01f847e8afc195e6affc315e1a160c769c6fb5debe94e9d5b5c233438da2d2bd86fe3c61f1be174068cdfd96ce79070b346976a3592250fec9048e15498a3631dfc231b13e4e198fa0902bbe230c9bbd44e9f530f92b078fc1623a4acc361c6b0d2980c1e3d3c6238a835462a731b5bc1fb529a183389cb7c90d159e37ab67413c847c57588efba43b50590c078f0c7baa29d0e6ea0efca661a78c70711bfd6f3cd80fff9196f4390d3eb31feb9905))))
(br 84
(br 127
(br 110
(pk 8 20 0x4e5c8441e1ef3c2e27357ccbc6ba3c3bf2de335857f9ae272e878e5a789b57131473d8e68c409e3a6827460e1195fd48e129ebaeffb31fc8c4e56138d4bdfb7f82c470ea9a1787e3c081c78d1384fb3876f190dfb42bfc571441b207973f722e4799bf6a35da4f2185e561593892c874512f59918fc63dede40b2b09273e288c16ffe1069ecb92e944067cacc9a63eb2cd8f2e1326fc1d3bab6a7a1907b4128a97170bcd64795)
(pk 9 29 0xb3a65d138f3039e4222a76f09ac72abf78d890e1e43c531e2ad38d50d150448ed6a6f0bced15acb11aa188e2a8c86815aa26df936974f8baf1b4e7f7a81c471bcd50447da7200d1a5c353e4b11cf1a2b7e1c8d40d8e1c891abb4deae79f91435ec6d1184904bd6d6bdbf0e574f118eb80fa6670874f2f1f9ae540682430b1dd1b5ae824133ff87e339ac566a071b4869f0188e2f77c280a076bd6416ff13a09ec628d6d6fc47e10fc78cf64ec7844564f078a84e2adfffa1c34070d85071276a2b535fe3f5700c8e09fbc36572f02ed42b272b9eddcf5d511c5e117f83c556559c8105a32ca2a8f4b919e9ea2f00e28a8f67c7b2b9747edf90c3687234f83657ae37e437c8da5737c5559c162b2053e219bdae4a646a3f0b8ab1f416b848f44b667087aaeaf))
(br 93
(pk 6 29 0x3edf24f4318ebacb5371981d6d354f8b5de0519d66d794e57bb58623d5a78cf65711cade70d)
(br 117
(pk 8 24 0x6817a309288d358cb462f238f9970c8689f0fa84733218f55a0b894475df2789e23e59ac4c968ac7bf600e98f6c826461111f6402fd078f53e8a12c51a32f5b4d6a6ab44bd3169ea562de7a31e28c448f37321b84a6f86188bd190d150615de77e0917e3c1a23c5e4c19b523819cbf67317edde3d1511311dc21dab4af68e3e77f960a29b8d4c8295e424f7e8cecc1fd98d44e8c5a1b1fc9f57cb1e836cb7cc969e233e65e3989c4d7d5bd5a231c89d04f663ab4b793d061f9acb9fe2f211091ddfc22be989e42c58f07)
(br 122
(pk 8 26 0xf2363969cdf20dde2abe8ad88558ab38753c725731d3e853b9ed498d50a9f11e4d016087231824bb2dfadad7bfdea071742a13a311fde269e4460ed78272f573bc25aada1fd779c37c14215c45df9af79e508f35925cad8f0ac12e8156d258f53e47568d313405622bd96aff5693e0e259e9ffc64a82231ebd57441c501c8eb68c7d79afdf98f0585dbe1986f57421ff1e2b31daf0395321bc26afda23015abf061ca788eb6b7e1907c3)
(pk 9 29 0x6189dbf6a3395c0e7ed98f46a4a35130dcb0d4d7781d66255bc6a56ff4f8b5ce151234da84f68d46ac42392e176b6456210872c167b79590773108edfe9f31c5e1d0f20177bb7845e1d7fa79532c9e399ab4d3e5e95c6d0cd93cd81ad69b8c4ae1b11ed320dbf3cc2ef9be65ae3969c6c84ccd770887bc25c30db9621a68257f2d769021086c77d65afc29e57698754dc5fea708e5da2a0b8abbdbf619c45ed71bdcf09e3f9561b11685a160d908df986f4203598ad4d136ce5ed477ed6d198dad317867dcf1e6775bf7cd96e15bc3257338ede538145a579a95c36369edfe393c7ce139fe4a3f0883c23f2c7315081250cb5428ce1173b4f642e2b8d4c97a39be6b2538ce40ddf0967c3542b78814f96f63f663d53cae6ae131190db1f2b0713dce19074f82c7b1a571673119cf41b0842fd44a3)))))
(br 117
(pk 7 18 0x42e1090d0593c9e710691d1b4c1b663d06a983bef08e842f35e135efa43070fe289ecb2bac8496f31df33e32eb4c5abeb5f243b468e519edbf59974a7410db5f4dc277e83dfe2f1f82cae7b4549322980e4d09fb9e23cb778bbfa27a181da3b232c768449d7ed2cc8da89e16121362b1)
(pk 9 30 0x412b394c85539920836656f3373f8d33bdf837e63fc50638e4f641a9eeb5d6d2b3be34f7be9d038ec62241a3f8de625bced125554325a13d8906538e4af778c41d3a12550cbd8ff9b836341a3b3f0565bc5e7b20ccab59bbe6d795e1ae129d3e4084955a862b7bdf29d6d2e9e36fc832783c478b78acee95e7e2df94ef98e4837f828c5af20d6d2e88f0766e1a9d097aa7c472aab853328500a2bdf69b8456129d4b05908ed3bc73ca3c844cf6f559993c6390d66e1b56f11cd5fc6bf68f44a5e9743ac4ae29a047332791f88ed38da27bf8b472575df15b5c62c70ad39e0ef1f2bacd08a724d38acc5a8feb79ec62342def20d4fcdc3c999f070f23ff08941623c5e2d312de5554622518d4be8ec03189cc63cea5df3093fbbe086304ab5c41bbffc37f5e7f5470d9c8ad55ed1062f3fbb472ae1dfbcdae93c1c119799b68553b9b95a37efc474307f79769541cf0b1fc8e15ab8573701e4a345cb)))))
(br 203
(br 84
(br 117
(pk 8 24 0xfdfe34e117b671df128da514609dab2c3e17a9c2fd3144f4e11ca8f2bc1f384daa8e437e8bc124793c98e1d300e55f85e17d7f5e7e91b84172f11e3300be40897adc43af73adbf3023bf3d10d8da23c4e3304be427b69e5c27080c51c22b934107d3ed49b7e82c1d23fdc11ffed3235aa5bd86bed34260da308be6769b42ffd05bdc4780574259793f96795cd2ef704e3c4c57eff0f0bd64ba82ef4bbdc8df30089cd6d795e7f2d17b9d0456d9d5f6aacea685ffe4d9ac7a17a7adc6fd186d5f535442fcb11e012596d0f0bcb4e062b1e47)
(br 114
(pk 7 21 0xeabe0b5b97cc7afd16fb87d1dc71c11753c19c11b1f2016bc5a36975f6231fbf46d6bca7534ba37b2837b4209bc3fa623b716e3f7b8bd05da366394ed795f3dc6c46f183c4763c1c32355c0e8bc3f3a27836aebe95e39414ebe6b7e7)
(br 113
(pk 7 21 0x1967fa14623c02cb4fb51383c46547e23153d09c28492c578585629ac0f1f84be67ba29308c8e547f11da77780c1e8aa2451f50a13b74316f0d9fc23db865a84e7c241dc525d987e2fa47a31199b5e23f76b8da2d29de3)
(br 93
(pk 2 2 0x5a3ee7f)
(br 110
(pk 9 25 0x3f918bc5b825fd19ee86230d33aafcaafcb42fcabf1fc8637a9bc13dc6623072de8213a186b7eae21b5e1a070cd186def4bb4c971db444303d1d910fddab84f2c782d641ef7c465e4f0d3c62392c072bbbd64f193c3494a759a2d7c2189dab3b5b95e6771477c4766676237f6985de303551c7999090e878f196e5482d472d37b8f30e8deaf898da0d570b5ac5fc09f8153f82b6b5e1cf3e46d2e87466433fbbd957ee1278ec0eabe123f3c68d957e8a35d5f097f8d1bdc23ccd6d37eb2afcab7e826a11d0d943c953c685059ac5e232398764ef3f453dc90215430dbeea6e2da68bd114fc2c33465102c9a23e11191c03df9ac0195ff016252c3f31e549c511b427462a0300ce4bc2fd30812b3be08956a9fe962e4962b01a8f19adc4d99f75143486d478c21930971f6a036cef7c162383ec506e237fa0d928905c21a5e37cf552c4b2ba2d98478c995da4f3cc6a0e12916cf5ebe1f85e55169a1f)
(pk 9 28 0x4f97b5e3be398fc0281cf9460397906655a2820ac6cf8bdc549966bed7afa778981c37e9a0b7e5d0dfaf436a63cf41bc987d0ea8441e4082c97f63f31deebe9ac54162f6ceaf8b3b5e0325ae60f1e895e33856e2f078ab1e47159c967c9fdfa9f15267b9fabe3982654fd9f12b506c5ecc0afcfe0abe11ed13f906d7b8628fe0391abb5d05957eafa9c638fc3a65128ace88f42fb69ae5a07e2f1b07959bd5f20e9c3f8d8bdfaaafc3ade9dbd2ef901e4d2d8f1a3bc34945e277b83c251bc6cba4b4563d3cc79c3fe37b4c6d06de302d2c8a5e1791938367c41b7f667b88c78c9cd6251073eaed38aeca5d37faf19784057f55fc26cfdc22f1a7fb47069f8bbc26b6985c5eede2bbfc864b2ea28bf816a63c63adc5e375c3e01c15fe5d21ab394e3f05f6ee123c30af864f2b01fdc25d1cefd716d343f1794ebeadc1a4709bb0c9e5d0e867de6396eaed788c3bee4b63d6f))))))
(br 91
(br 167
(pk 8 30 0x7e16a94b91df39d0c5a9705f4e512f419494fce32042b2d0fde34bbf6f21e6cd4c0e9fb9c3cc3ed0aff9fb0339e7c1d73ade270a3cefd930fcda02e0b91e661b4b83dfea94a97a3389a391680dce26e2b20b81c1f593c89e58712ab24301c5e8bbf65165b67150590d3e2de7094ef9e4ffa691c715361c150580c1e9f32b25bc77dfe2765909e785a60867f17711e33688e26b2ca2389543bfc5ce5c4a431538aa5168a60627e73f26ce2e1b6fd3e257ff0817fdbc84d96b54a21d1daffc27957c2692d914e6ebfd968702afc5c4d16bc8ceb73815757f4c738b90da633adc23895c5640612d7c2bfe160ef85b1f29cc331ca75b9583a2e5c884b45cd95980cfda9964369898fdcee11e89)
(br 127
(pk 8 30 0x4b9505a09f94c258f26dfb4bbc602fbf0b0f03eda1bd7564092a7a20909f84854f4bac70dea3d6a89aa694c7a9f63dc2397900b3f8a77c31cab58724dabc1512971df3c89a535935cb03d4482478d49f6b1e33f09b2e63e54a257ac939142ad4981e3f8714d2a4703c4c4e033bcfc4d35b848705535ae238cff90463990d876071ca746bdaef10891ac38cdc251d782e2a806ef5b4f45bd2e4cac9fda86f1235be84f81134216e91ed70988fff099df659442aaf43e989b0c8da453fff0e87f3e25890875e08ccd7e1b3)
(pk 8 28 0x6a542a85fa6f26d5ef86f5393c37a10774e2a8906a5907b4fc191bfe15b5dc61f96efe4e2a9ff6e1e3f76f2e1913070327e174b89cf1bc86b2c24ce25f7fc2e71444e268fc5aff534ba4d8f41f0e190316ffe1239a7436aa97a74436827f8d019661e1a6d5af26b3c7cf185c3683cff15ae970e8cc8f21c338d210388f16ada3d2eb2caa4db5e791a95019e3c79a60dbc6e7288f54d6580c1e23ec8fd354baca6e5c2b6974d6cb7f88fb70b057fc8e3fc64a95568a09fe47198dab2619f96d050a8fde46a3f273fc3c096b0e11c0c2a120311ed611d7435122a032ef38641923a161bfc250e5559350b43)))
(pk 9 31 0x17d1953205bf1c994af461d83c7987471fcc571a1b090ca785e168a29c3ab686c72719adde6d15f373be5dfa13720a641e2f8266e053c93c0ed31b4e30de0ddb99208e88d5cfc233c83c98165b41d65fa37845705ccbf5152e2ba7ac82c8e03837254b3213f1ae58243c7a150b02c1d791479e437931a9b49b329f0a85be635cb0d0942f0885e32f4fd9e35726e4674d18216a0f64e1198a1e45c65fb35a0a9afd07a291c36fe11f3a06fe40ebb4a6257ec3dd28acced79088f24e9f09078fccb2678c36328d7f3f7a606e11ff2ae2b978aebd46a6e9d550575ba9bbb4d62abe874c80fde057ccfe23b69f17be12df9bc9e4111aa91c3cdcea181b45e0e473bc57b6874cb2ba311bf8d0fd4e3f4bd14fea6e9e5d69847d782f1a0d23a2977842bda876d30e9fdde6b2e95c5ed78593e1f89178da238ae8cfed32e8e7812fe2323a109edebf3965b45ea30e8b46b5e350721df42627078bd147eff2b9987)))
(br 210
(br 98
(br 117
(pk 8 24 0x269f1a7b0b8d1fa2c4e9f1290d1813fb9eda96f320b1c2250d6a3ddf84c34ee7b891ee8c7bb34f09b90dc6fcc537e4fde10e784dc20e7fb5a9a27418648f3f20dc44133f7e82c244e8a3ba9ad7f5924d44e0d47963f784028ade9ac4e82369ec23de3cf0a5d3324b45b2dae233f136768efa379e4e31c7e026b11e9f1ac50909b133f1108fa8e11ffa231a0b62230641c987d3598fd57eb2f982d9da9a2d42598ae7e014bac8f44f2ba3144cb2c6d01c1ba10042c5a47)
(pk 9 27 0x1f6530e8fc95bfbc9964efd3374f3deb4f66aaa05590feaaaf24551bc41270d131c66ca66aad3f4efa9daeed0de831a81784ad13f73c7b011bf82cecd46e4991aa4a2acca6c53e07e568a7c5ef8eecb3193167e8bd0fe2635daab255a053d88f3101892cc24442a1169b5e1223ced1bfe1f153005fc1b9b9a99b0964a63b5e3d159f837168c56f428eecb0711c16421160f4d13dbbc833282993073d98eb3e11c8ae4f4228d34e1ff66e591a23966427e554f8475e8c4627e5d5b407ef7b9959b9ec341907e16595425ae3a0db5dd6ff1fa7c247acb70b7ecdcca5528f1e99d3058b3730fad30c9e6c7a25459648e759df01f2c3cf0aa89e11c1c1bb2c798e5a7f9386cc23ab84ef189e070cb52bbe678c77658e6480f9b878f08d08e5cd0954fcdfac8142c24559f0688e78caa11ecaf5fd181bbdcd788c370b9f6014f80c220b62029fca81b9af5307217ac37e6e1c91c13da3fdbe3f1eb5ecedd62382dbf129943))
(br 167
(pk 9 28 0x6a25d4dc4cc2a99e72e61d3799df0952b82f64b2165f4a79614ff6cea9f545d172dea3ce8b7ea689b6a4c553c89929ae01499bcb7a5f4c2a15a94cb2bae66a4d9310cb7ece0b5df6045bc5525699e86a574e1bc6bfb5ced389a3be2bf12b8b4d652e4e2989181032c9cd84a122b7ecb7933747ad380c4ebd1544db1d2e1d539b7ec7938d6457ed7929730f89ce20381855812e677c6b96123d534fc0b14da87f96a6836f24bb1d644a125e82f25e30c854989d6426bd168cebbe1b8b1d6b37d1bbda1acb2de2612039f0c9f455c5925927b91ace7bf6b54d75513686150b1abc80a2e031fa2c6ecf9fb09952153091e56fff14c4d951eb4e173f6f22f62c063f5df14da9c27ec9a2c7ffe6baa8554f5bc5a199fb305c4a870395d64f2031313516ff3fcda374792b2b80c4db52ce5b4e4f7f9f8e2bd065c42ea6191f80ca2ed02bbc7751ebbe2a3694cb7b2cae71a688426da8f92575996b8fe547c9f8b7cf83f7cff826f7fcc2f49945b3a7d5c16128ee4f05a18da21aa80c5bce47)
(br 127
(pk 8 25 0xb6b82d565c6702fbc7a07218639a95136fcc87226324a1f8565c5c2b163f72f15da350ff7e9631f2a54a4c968a3076dff2d1151f9de24f6e11e9e3921f8f18957054d5089a1711e78ca292e105508902f4d5b0423c9b8717292531a818cd158f807c219871ea2c250412ab660c939f07e6bd140d669f37c9619ae8061605a7ada65dad38369fbc63b90c24141717648067e4f0ea82657fde7a74244932ae76aa867ef3fcd426ae51709eddaad0da4c10df3e218b4393905bf0cf089aff09a6c3f396f466217b5b4478d0163a829d20bffbce2ed2b8da331f9fe42d50e47)
(pk 9 31 0x6a272f58f6594c7a9f4ba2c151f85c9b84a26ab33c624ee5655a3236d71dddad79745a78c451b1dc5ab3790ab9dc08b52efda9a821aa61f89c9a130d8e87f1927de0d3cf08648ae3339ce098ab846f79778db2c24d434a7df82afd1bf99da09dfd14deaa3119ad0f2545d32193f430df931bc672a3d09259745aad659206eb4377a13151f89a1709ff0864cf1b8484aaad030a8052b24ba478258320a6f2678dfa3e0ea567ba0db8caa5d5a3241329adaae7af75689c6be8e44d16a0bbe49384b29defc9071e77a3ff080cb3339dffe2ad6b9c874c970f1aa9f86b84caf65a20e97aed9f452591c0ce2465963b9096f15b4eed3fd721fe3c23dab4ca29726b6ad13d89c27fd2ce7c5327e2bb5963b909a9458f4b91cba1396c3863c8ea3d3e3bb9ca8ce553d9886b8442d63cbf85dbd458b5966a12d33c63f0b))))
(br 117
(pk 7 19 0x26fbf717e1411fbc8f4168ab697424d6a3dbd2da341e61a827efd6fcfeff11044b441b335773c4d21ac9f6250bb2c16975472e91e4f02aebb5bf3c8c75ed35f4791341029c80bde089929aaeb68c448ae79868725d2d2f067dc27b599d9e6ae1fa15f4feef0d1e544b6808a3c247)
(br 122
(pk 7 23 0x2b423c223f09a338c0a791760b7e6f0deae17ebc9e390de0e237c66a550de5ebebbc16137d844574c7e2ba0e47e2ba8caa8a3dd35bf446379c6bebba2e846b404a0dad472b60b12b44791fb8c4d5fa0218e655af777adc724706f274bd5737)
(br 167
(pk 8 26 0xa511ebe8e4798fc5a3c9e3174f1acc478f30727ddd62150b06f3c89596d34f82d0bc278c247e2d7f0f314c1c6c7f14cbac4371c24c85239b39e33e35b566c18b4ca03b79aa386c7e420dcafef0c81c9a0b81f3706f0b11eaa188b8b57a02f85732f52469a61be4b372bcaa3cc4d5987991c24a278d5daf1bd4d0db1014c9f1886dc57a8e0b6fcd78ec32ba02f788e78c637d188d06934798af9b954379502c8f0ae0eb711e1ddb4552d2f)
(pk 9 28 0x3beb3088f4dfc51a8abdc94ff01092bc721797959f991754e9d2bdee17c583f45933d129ab9175a76fe80a246a8462330a45f09661109211fada2d17b86286bf324c6fc9b4c1472f984a756dff01cf42d1a0d7882665162a9d65848bf373f4f18599b80db904f25b81d16f72e84b2d3a4c3fcdd5a131a23c2e93851e9142c02fe15c6aa8053f8886ada9d014fe71c13283425665e94c5f9b8b36278d5c2b850bc2217bc75a1670a8a8b1b3ec2e3d088bc5af27b8a86b2cd5af1fc49745ade989e42fad5514d0465de168d0135c05326b1897907377e94ef70ca66b4d71a59890beda41016fc5b6e3c9367df0840ac96e65964c5ecdc2e2ba6192df4ce35b5f34eb5e072affc909fa68b4c984dc94eb7a2d59312a031e30d1111e0b9705393ca666cc3f2178d64855d179ef3a195570adad78b41647))))))))))
(br 139
(br 127
(br 112
(br 110
(pk 8 21 0x3d4deb0215fec24af3f8ae3ba9b341366092bf1895c7b0366c5337dc452947e7d82d65969632e08bdcba60eca7f368397a6167da44e24b198170b08a945824227e22e090a66717bc5298117a9ad167f1b4ae3c828557668547e8b2926198da8c09cba2d2c567ac523b303dd3ae2bc19d6244c7e45848a628cd138c7e26288d825fde3885e1783f79fc1e26c5e7b1981dac4be5e98eb7b57955ee5b9fc16340d7da5f948f)
(br 103
(pk 9 29 0x22863999f95e2a23de573288553615de839b2cfc442bf719243f8a5363ea39262c25eacd0c0e5a305ecc3fbb09b7a94cb31124519eb9611f76665763c259a2ae20e9147e1708bd52e514584b5930991fec26cf37a9c43c3f1de544596157dbd47fb322c7e1d592badc161e492704191dc36b72d14a7b2b3eb88a8331e650a173322979b288aa2b37785c9b138219d4708f429449b57c244cb3ae4bfd87c663ff72b77a2ef7a858d382c0b2bf9102d81198f31faece3428e816c7849ae567126c663217408528eebb336824ec2ab978fb267d99524c57345a5c169b90d95e14647a5ba9848673ed7332bdd56974b0b5f8c053f1bb903a3ea88b78519559f6be9f06f53c49b3b92895ccaf75e605d36fe0b4ce7ba2dcb43751d040e99cfe28ef914d149fcecfb0b99b058bcc4a5c1f7f645ff11791e19c1dab039f682b7bbe5)
(br 82
(pk 8 30 0x4e97d13ef0775afeabad56f70ae4edc571785ab7bc4ecd078a27730a302cb2605b10fd188eccb333aadee5667ba9d204c77589b8afc17ab85fde0513ac76233699df5af72bd73fd9de626045b1b4fe23d56f720dbfcd966cb17b893a2bf7efcef1fdbee315c6c2d6b9c6399063d2bcf93a2612dd5d5f0d9dc17e5acdec3b98e57a0bddbfd38ef57729c6ec9d27df9576586c817baacf6ef1029625fdd1e62c3fadd73136e8fda0d5ec8ef38cbcd67b595df25b085e17d472b150fdbfa0dde4b7ddb301eae7189a33bf4ea635c36560eb7c7e057cdb4edf8b4c8294a9f2531385f0a77c585e6d05c54c9de364e878b48562ab728aff709da6f78f)
(pk 9 30 0x1952c15f94b062716dec1837f656f83e82820decfe0f1ec8f778fa1d72b1036fa89cf13102bfd472c9686cf53b78b49d05719a616fbcab561f606834fad30e8daab14a788d37726108936f669a887e2bfa8b8f7d65e17add564e497f27d1617aba907722db9beeb699025e9f424fe52d3859a6f529b1e044565e018c7170b1f412364e9e6adf360fb16a8e5292d3aeca8aab70dab5161f6d3037b138571f730bcdbc4e3f5cce28af56986dc7aacf2513c499c619a20b00cf52b089535ee67ecf42f294d704be5bd38b2cfc0b7d8afc59c510193017eafe2752e4a2c1b4bd68ae6cb15fb7a8b1840d244dc6019e0ccc05a2dcca6a4277f624a63f04ac978afc59c924d221d9eb561812b8f0d8b826c782cbc56716b85f15fb3f145ad5493e55fbc17ab97a971539b5aa1dac9eb6e794582c52944a403d31f9e22d69ce355878b713a4ceb5cf13f8688a51067e2b7525cd4452f6493b9162caed3b11947e0ccfe295c4d699b39782f562bbc5ae5b80c1e5766148c546df9608b30a85a4b941e7889e09ec4b339e4fe23d565735a77dc62eb14a66c7e1dbdcc7558b463a599))))
(br 161
(br 103
(br 178
(pk 8 26 0x3277dc0a73dfc4363f0e9799fc937cdf525d8fb59445e4b8f95dae61dbf18a3b490885443a823f1109a63ea36e3b4de63cc9095cca5d410e9f228e4c5bb06ed1a7ba4789a256f5e2720ec42642bf9745b1f773e143784d08e43ebb45c2bf1955099e2325d25864458828e6f3e4220a4920cb8f56e1bab03fcec7a22711938cbcd47b7af533b0b959c4bea6f42877769cd95eab6966aec2f3c7eb38c62c6eb5fa2cde6bf56702a0c1d113f89763a333e3f1cb92ecaf526673b5564182d6e3d5fe30cbf82284aa392d)
(pk 8 28 0x29a2671f2466b74125ebf32f5d221905773c4d04d4ecc799f18f32cb410289a2e3caf5bd09b2cd63be3d29b1e220a399212f42eeb1ea30b6cdc85f756e338f4225e91b743599d85ea10931685ce6cf219eccfdfab6745aefa48f4fe7e1552ec2622425e3c7a71232f57319b3424cdcf21d5cc0e0281d9b316be58f2a63e5f063e609165b2abf723f0b6643f19421ffaa78e232823e7d5fc44c722d4f97823cb6211741311ebd42216c491916645eae07db5e6e8b4b9e4872c65888b6b98f522bbef56f4fe328b3c91e16178cb5e9ac8577d2e39ae6917a9291b67428134f0929a5c589eb9b7a97359f60ddb3afa8b6698e272426922d7a9ade53e3fbb))
(br 118
(pk 6 21 0x7d93e9f652b749ef5ed5b97e4f58263e76c905fda254d8f6da20c1c41973e4dc741f8839328e20c0e3cdeeb6902fc9c56e452bf19c9bbd5b7ab9c623d9bbac6721)
(br 125
(pk 5 18 0x31f198453eb7a273ca4c518f92b1e674abe696133bd710dcc3f91a1b706d33b89a42c9b)
(br 109
(pk 8 28 0x7e31b229ae1b338a6658f3b7b8c78e9c5280e9e2914b8ca3898392ce0c9b38a973cf833f13757d6b9b478be437c6c15f302e675a272553b40f6e0ce61d32985b8a0b7ccee0eeed3919daf0382dd6a3cdf5473b44cde7d9549e84ed3b5962549058774e08422633d282dbc03bdbc36b553e55338736e82c18855c7116c2e0bc513d09a4da0b0b664ae0f3339c56e3603f5b58843320a17e56a85b9937358c8a55268e6f2b866f942864ae0e3902bf828e670ce0eeb01c3cedc0a37bac9867baa147b982c436abf2550d95d04feba698fc920edac7e718929663e9a7acc3fa98baef8f33e25dcc3f5517433792513cc865da36458934c2f37)
(pk 9 24 0x18f074f69dae4b058ba5227b8c27190713ca39da32799eacb1475f9bcd84611322ebf7d10386e2e83730c281f6281c7a91308a38c37d6e88aa7dccb1489c5279c99c16c1ee601dea4daf6e329742ea7838e468e67456b9e614c1cdf6bdae0394701d74cd80fee64453be1b86d11e6f9bab69941b848ecb44ba1266dee0dfb45db7422eadce337dea0b11ead3c4364f0384f436d0a43b7db671b4dbc7a393c55afeeb55b3782076b1985ffb12dba108f12c7a296e4cb7df874ed5bbf2c7b025687d598945e8a278f8ed07ab117b44c6ced0fa64c7c2d932bf36f1964785ca68a12f74b3b648f48a853ec8d47b2c4d6e03aeab522927f109937ab8f166e1721773c36ad2094ae95c177edda69427126cf97cfd468eed21f53e515f3568e7dbc33fb9c184f0595d050874bbf9b8cef98faaa1936f0b68a1b19ed176dc7a924d0771c714f8336f3cb4c6426ba67187df31e12ad7bfd10e49466c365707299fd6eb9936714105)))))
(br 175
(br 166
(pk 8 27 0xceab8ccbc504ca3bbad3a050cc566e214885e90ce8a323631e04435f33760c197d9220b5bb5ca3995f9154e882179bbdd74d269c650907b53a60dd61b32bddfc198b984eb0b1dbccfde2e8cd3a137377b275fb214a386caa657bbbc058cfec4ecd42b8df915491e65a69173644c9b017a67c8c4ecd428a95515dd274338aae9b4425c98bbc8deadfaef9fce33d471e92d0cd832d538cfb4b2cc6e463a28fc4b674ef5aa9d310b16416bbe4b45779a14968e6de60cf61b4ec1131ec8554cbcdcfc0b02c274ab8333fbb35e07168b9b2408b233999f01cc2b25ca5886dcefbb17abb82374642483570c8f9ef758fcc09ed3abbe9f0b1778f8fe2867455512c179b978c18fd9b9f6ceaabe9cf3fa45af10efc19cc8d8f23b34c9039eeaab2bbd3)
(br 110
(pk 8 26 0xc7ed4f3bd06d727997de5e40bdfb20a7de5ec213bc96466fbd9a6720b49e632cbd05f36b82fdee30a6d6fef71acb9eb0bcfcfa2b99361714de4bd46235cc2e7f75a09ace61f3de7f179ac2c4691358bcc905a55f2898e579722bcbedc336619519728b591e564fc964d94c7b77978d25e8dab77b9ed77cba8c9a0f22d65ac338cb4939285b81858cc0bb559a383b30fc44c7dac6b26b28b138be28535c8cad23ba095e552e9f6b316c94f662399e4fef7d312cb930bdc4e7f2f52e26c2e71a73c8cbd079ac7e16779166e6cc26fb78167be9312313b7184275ef689)
(pk 9 27 0xd2b30c614926597a6ccbef32ec9d76e17cf8fc2e6972449a5de7b7b824ce572ea3136c20daaf69fb4f9e96e924a1fc52493e2f3cb2ad7a1d86ced9d2f0b7a609613bd767e3593c8cbd4fa5cf41fc66b575f479b5cc5a76e2317994bb9b8271dccecdc2f69a58679154aab03c48c58e19edcca59ef2b86f48bb0bfb4bb82aed38e59b99bb1778c5c6d330a9e6e92b2cb5f4e6da660c36ef2ce08fdea36a747aeb328d6ae617f13d053e623398566aa35966678a4c12161788cb948a2d3e921b6ba2b4eaced1c9addee648a335baec65660b179689e15ec71658e9e5df5941a984b5770627ce7bbdbf3373b9f98a14f1f41134477594511eca3ee4ddcb0774f7c45cc0e5b0b0ca0bcdcaeef193176aa826e6e3ccffc69f0ea876615586d14167b2b95edf9deca5512058fcf6d335aef8c906706655580e6292d27905bfaa1d89e26e325b0f58e098a55efd647766c29992aa74b4d25793c0e1e84a0eb296278d8ee910fa9deb7b9246b4565e957c8a7efd89e5e4fb0954dd0778a3611a78bd77d3e0f0dacc1ccb37c0f649fd312c9d4f326717)))
(br 91
(pk 8 25 0x17603bb45874253e2b0b9fe29dd1b48aaed32ed19ba512deb4bbc795ed20b599eba57d6fdd6cb48848942e40b5078b70b59079ae287e6a413595971a6d2d7f60acfd2f9a11eaf22e3c970b81c547e7198307b3b35ac938f53f38da74885c5607337becd1619b48cbad66ef534ee8da3d5aa6cd24e779546846fda77b95980caed7e3b9186c3b1eaa80a170acfc5e968a94596159f25a2c5e891c53615de9a596b38ac785eb8ce24e1b4923fd21e3cb586d0fda9474c19a31927acb1ed3358afec66a5da8193e031c66d35cb4a2155e6c9b22a048a241217230f258d4b9b230e5965a49cc7f1e6b09d3fd415460b8cb563e3d65aefa494d13d928f4b119c54d1eacd7a234f090f567151659cf8b549f1e496b03fc7d2ed74ce667)
(br 84
(br 164
(pk 7 26 0xdffb91569a12895e5d11eb247ea63885227aebe08cfbc3b68ef6f5b47a1d2f0f9ef07209dd0a0f2abfb705bf511eaead0d34237fa9833fa141eb69dd1f8cc3a1ad1c72055ba786f16cae1d03ab5af3bff2b73217e90bc346663ab5f4479814af692d12c4265ec33629d)
(br 203
(pk 8 30 0xfc68de1bc966d0b6641e789744e0531eef351993c7a46fdab82d9bc478746d28b8c27d79962fd2194ae840cef3b9a391abc45ef3f8ded36bc772bda4bd309e4ae2a2707c11fcbc9b1b4344df3f11ebf21d8df0479875f368e071dcc72bc4e0f1986749682e4103ab8775613c6b67bdaf118832f571e605150d039ffb4452db1e2f1b22a9a3d6584bb49637842343c36d24f0edb84e32c78bcd42745b453e094b198d594529afed4bb5c84129bdf23b7a6c0663c64b56e057cc2d5d338646d02b5cca19d75f33fa0bbcaf3a0bd67bc73229f87ef88d7b49b0bde21fece5c8948a3f354b2774cbd05e343c8af213cbd18676e27bb)
(pk 8 23 0x690496ce24d92c1fdcec83f6ba60b96aef87e22359f0444d8a0e84878649c3fbb358d4aa5e149c42227796d9151f89ef61392866fe1afbc498fd20bd58176765fda04b5cca7b1abe93dda579d09b1e70ac4151f8d4f85cc44a7a1c45e8519da31c7828b284432e5c89a7c8da6054eb502e78bcfe34ae624f1b59860c798d559bf59d24b8fa9f138720a710e4987e178d9d37e27a38b40d9d5ff18dad1da6ab1bf5c368674c6c1ad3ed1ac7e547b1bd088a6f7684dc85235d0d6b8a89596126f8d58e237b211e87d626791)))
(pk 9 32 0xdd06e2b53f358f69b0afec7eccdc55a235d1eacdd3e333f7f0d509383c6ab7d30fc987e229f9a918aca635fbb30b406aa7ec4e8a6a26a683cd6ae3c896c21bc85a9749e1f9ac511e030fdec7f571384e592dc92acd4333396966216aaa7aacc2b592f524f30f3534fa2c922e6b0fe28d6d30f321f91accaef7c7a531383d166b07d2298feedc603152e9f23798326c779bf4cef554501267d37b1e62abba184bcb471b4cb6178585e6d17b0a6fc93ae6b97a7c1b81403f50bcb4f28b0bc2cc7caab45b03b2daced56974df66b4c6f3313e408e671b0b4c06768b69e19cd75c2dfa8672d058e9a677e916c8f1a5da070d80ad361339756655458a9ec5e2d1e4562d58d342fe34f7c119aaa2af5cdc09844e4733384c9b01acc22f217cf9fcd504168a19ca8b447b5e74050ead53f9753a6b17ab9224b0be7c0a107da399d3bcb516462d8de82d3bb2492c971784dcdc5c2797891cd3eb54856f6282f33a105d3ed617950de11e5ee6f04425a11a78ce4b2ba29ff342f51accae7f452d8d6531))))))
(br 112
(br 125
(br 167
(pk 7 25 0xc6323f0eb9c1ed2f55cd3e2a3c9b7064cd920f11d3e5ea98d09234dd63874b7077bae765d6df956636f8b703990eb9cdf6fdee3bdf49f03eb916b2842989c7e1eeb9456f29f5cc1f965cdea9f03b081e42b997a7d858c37633469ed253e1d1794c482b14e645e12df0382cf6cb0d1a5fc5357a102f670b3d932f7e159dc092b04e5b08796319eb0a7560b238b832f267)
(br 177
(pk 8 28 0x114f929cb9a29161566d38d3babe8ce45520d053dded162a0ceb78a0f5dc90aa4aecdf0ed6e7d984bca40a717ed22554eb3aad7fca7b17b1f56707916dcdf35beeaed1756210b01d99a3f749d77556172b1ecc84b8a1cf0eb494e1fcac1f2576616387a25ecb0145ebbef9b38c2ebb5ce4b94af59838d72f03ac70b22c922bba52cb2445ef60afedccacdef04717badc569f66ae6f9814f665a298609482c3a3389)
(br 172
(pk 9 26 0x69cc38517d5acbf59a1d2b076e89a4370bd8d5f02b1582173e3c7991fc64d38ee0731dec17f718f9daa3df4d2c7fdd34efc170bcd3938abf59a568318c5669e472c83760ff51caedc9129a8f6931acb2ca5f36795d83fdf0aee60bc2f636982afa74498f014ad96ad2cea3aed222b4fd91ab59147e3cc8e7a7274481eb232220780864fe540f2f1a2ac4eb98a922a6f212190f03efa1d049062e1e9c4441bca0be6c50e659838c99cab318ceb70758751c5ba59dc1dd5611535cc67718974dc532a3dbbdec81e3bb023f81cb73b84466be1df5c27fd18d563faca5b4b5f4e55abe67bb6e2ab29169d9b145b8eea65935844021a0f48875faa68f5ca9625e761dabe9cf12d03f3669d6e1ddc6fd7cda0c33adf7e0a4fe277e81d7a8b35feed58b38976eb26319dcb96a7)
(pk 9 34 0x30bf4d63eca80406797bae615172167605534d6d38f31a7c7736e0089258594d5a017220594af7d734f8acab4ab5fa4b1ebd51516530f03ecc427905d3ac36935bf516055b908596665480bfba9008767d8ac0f22950b538f7c78690867f40b0f19d6e40948173ef50083869df6a424e2d9d3ea2b7a2f40d4d5d92cf21a537aa44039602c3c0b1252713b91ebcf3eca6222cccd160f65e68f64e2b60814fc96ffb19538f24d39b5aa29e9a3edc457b4a1138d61efd09b33635d8c6f931e270703cb985f7e7aa656598f7d9fc638b184fe32bcb3772bb3f7f636145aa9f07832169f1a543897c5874a6179e4477a83c5c0f155381e3223bf8562a220685fe854043d85a931e4e3d816642fcb37caf0d8142f658d0731f767ec2f1a84cb0bc0bfb29b70f65e1ab74b9fc3a63ccc5000ceb089dfa1d7f318f2cb538bc47348796e79b14e648b29c1433c796f4dc32b73f126ce2c7be61b20c73c56417c8a699be99645718ca2c19becbc471a0d5bdd9960d2f290283c28be955b9488e8bee17b5d8f318c9eccecdb2e5))))
(br 135
(br 103
(pk 8 30 0xb44cbf51988e9115b0c57e0f85358459a3d1e4a916323d6fd86d27f133659793fae39ca80acc02625728c29acee522f5388cd51cc600e907a2dce789ed9aa94223d155982e2b948aad0b9f442e294e6d6a9f623898e6ff5fb3fb289b2b06cc8113cd831e6ccc465690118c3dce7b15195eaf7ce2010f3fd3ecfd2392c1ed27ea2d6a83cdd314e92ce30a112291617942e5c04795fa6b134ecb9fa1e2a05f3874f6788ccae2f1232cee32e72b86c63be0d9a2596c2683703ac8ce9dae55efc2bf00a44a8977309acd7329881f9b29cf76e2f4a77630b9448d7ffa00b58459a00bb9e57669e4e24d642bf2a0ecb714fe25e7f120436576b8784ba8efc90617fec25bf2baedee97739eca512d6a94c64367b6f59a114e89a657edce631783dbf6971c9)
(pk 9 26 0x1840e157b75ac80e03924995902f7cdd00e9d05850ef6886f997edeec36b98559c3a8c6e859a78a1dfad8aac4b09c90aecedcfd03ad13db4daed22dc160fce03c28bd17bc9ddf966ec7bb7d3a1b1bf25fadf866af2a891848d6e5b97def3db48580e8308317b23be911cec24c5e797e89715565561e5994379b1385c7a2dd472b2be56d47fba59fcd951d5bf91baaf0ac8e56f58a42c2606ae6305b61c29161352d3ef5b4ca60c45a2c2ab9a624f9f3af514e2017ab4c9b618ccae2b3ec4401f76680b8a52b44f9359f6cb130f3e6f130dc61dcf7d5d4c572725dec73cb83cf9ce9aefe7796c66651ffd497c33d5f6542dbacbce7195efde573d9c67abfaef85764112ba98ae1e5e8bd18f97b9c18f303adafd9b3ce9f6d71995cd62fe5424514c4b4eb7d6f24f9a17b8df0898e2f0eaac7aad2bcd2b2ca7b0b14d995fe52c83dee19a146320c7274b131586395b5c87f613e5b94164603d1a4b02dfa28a40c2b23ab96eeb4e8cd24eea7))
(br 113
(br 108
(pk 8 19 0x6f94b953a3dd592e7742b92d23d938fc4d6637d498fe52ac106d18150b82523f237dd7584dd1434466ead5ff71be37dd6e520c16d769c6dbeb1e7d92e26472efa914b6f1f839240a9f1fa2cdd20d667183c8ca77e20df9599f1b7e31e66efaab31b4e9c1752fbad718f159369289ec0623b4c832982e5759bf8a63c2c23b5edeb58dbf5649f77cd8e6a6ed71367d83d2c7e495215e760b20dcaeb2ba74f68aa7)
(br 136
(pk 8 28 0x10869526cd6f76959668983649188e7b568d3c11f91aec6c531bf7352747bdbf2a884ee2b7bca47e9f230713871ade5027bc36551391d7c1a2946d008ee4b0789c7eb252cb01c342dcaf6feb32c429d01bacaac89c24a40e923b97abf704a641bb0fc8e01d4b4d3ecd4b0170436295a92cb1494a1bcb6e0fe74cb450b24bbc169f158969c6fa3107d61a2e1494608eef7150e7be61b20bdbac3a3324fec93642a0b1a0d0f63)
(pk 9 31 0x9364af25898accb49b722d49968504a7118b8ef010194e52cb1e8a557c2b576f89f5765af4d2f12a380eaf3a15bbecc41bdc8c8437945395d3e82e56375aac9d07477226f3ead9a558b87ee34b06b196e3e95f298fcc74e2dd8a0c62843f0309a4f788516f5290f0e65419c925e5ac88e213df1f8d59bb8a06873175915c50387d24b195c831f172c590baf1e07faf0524aad2ad0dcbdd9756eb4e9e2172ac3c976325c0d7649332492406cc2a8325d3a85ea9f3e626a3d5f2993926dc63e525c0fb352578a46241f85fbd5a3d69c17465ea7c7a2560f25c03533a1988cab955ac62fa1a3d235b94efd9503d5884ef0b8ac4b8c9fb2088afcaf1d2dcb23a4247034a9dc7af7a592e51d322df61f2a48d16126308b953e0ec9f291f48cef333bca55b9dfbd2762e5c97d30a949197ad338cf1ab394a5167a59145811d29a461e22eadde97960bb3b63e4b05f8112cc69d2692e8417330ee0ba1eb05d8956e365916170efbcb982e26a74ee7a2074862771d25d96efb78a7cc2a2254aa3d3eb7a1169b2c783919710bbd222d804aa4b2b8adf64b9eb4bf63d8d3f6c78f0b)))
(br 105
(br 124
(pk 8 22 0xadb816865d4dcc738c35164585214996e8c2a4e15979fb1be972405b7c84e61566add1bf2fe7895d2221f70b764b32632218a4b0b6d3c9165163325e144e2acb68dfc8bfd0887f9264ededf248697a981b2fca34f2e03df8667a83da62a5216d19dd13a28df4b7f0cf7ee511fb9ec332f018fe17adf1734fdcf89dd7288c9a7b0b37eaf964935fac8c9dbd4c82dd2b926dd1416e56fc2d9c195435a53ad7bad14ca0fbbf42b948cf657cb1a6dff7ad)
(br 110
(pk 8 32 0x758d3951ab734e0b3e4af3b949d73ad2df95c0ba2acd0a8b7f6fcaf042a0b6fea50435a7bc9d774653f9a4a74c5357a74da0d34e5c44774f925c2d9ac7817a657690f20b5e57b8c2a52f11ebde8257adc0d17f1da8f03b852702f94b72947f71847e622b2dfa06ef33f9e52269e9cc7d93024b38c56cd2996716277b0d51ed29d7580c22f98ad7348e3d14fb97789ad359949ec37ed13799ec0bf6f06ebbc7c6f8a5a61d86c12bcaeaf8d15b8a423964b83cf17cf7e16dc64ba58fe4e0ef944882f626610d2f0161ef51509198274c4e9b97786996e55271fb8f6f06fa71fcacdf092bbbdee59df967f74cbeb72a3)
(br 89
(pk 9 33 0x18f3f41262eb45c7b949d188d0969b08ff3e38d945fc92c2596604dd7cd5a72a2e9c062e090f08851e5524cca1d6c7ac8bc2fec7f7294a26ca58f9785e30b8c350bde3e6f7c25fc06bb08861b7ad7ed5c728c544341ecb593c9318faec35f9ad54aeb2f7ede242959cbcf2fd958772110ba449b1e60f659a62456b22f3c933d21435ef8ac6e8972c58578b859641234f227292a2bcf982eddec2ab7c56e50df268a8b6bdde2a3dc782cf664c7fb80f0b7ccc7c0c6116e58bf70a0b85b2c6542a910b164e4ef2bf9689340ff703e85bd82a37bc102b9950b13d310adf22c54a6b26f89c5685c7999722a2c625397158495c63fb17bdeccde6d5a8a0377c4811584824abf6913d84f3afe2adfc790d4283deeb3089e691135f752c112f0ff3a25a74485fafc4d09950bff6f1048ac8b51c1f6e185afd66df3d8f740f569edde718f1d322ebf135fb1594a7ed5c25959bf645322881262fc7990b71dab7b8c2771811db5e06ffb2755d67df0771d9df566fddc9)
(pk 8 33 0x5e7689833e0d3adf9dbc9373b90883c0bc7c7309d98f5e5fd395f88663632ddc5158ca651d0f3976fc16ad488cb1f22e3d3a712bf2299839ec19688d9ee4d3a6c1d0f0c62d9c282bf8ae325ea387f262b396be53078e6118b34ecb15a47f614629948bfd0883c567a135dbdd968b66844656f64c78ee5426650e6369f121bccc79466fd8a82de205d94bc2f7b0a94d396dd6fe76f3dbc9961605efc6512e51fccaed19bf19b3cc1bac9f061dd95a719048dc9))))
(br 110
(pk 7 23 0x409e57f15ad1078ab493aa4153f0b619c6368a425ecae2963ec93a4ee5b4ec33585cae36c28fe8c71b4fb85b91772bf826dc8caf66ee8a57cd9f8c1e1cf5a2a8e26be9e27195da5ae1c73aeb7e8cdfc75b8d2d76f76bda78a0fdec3b1e6512bbdd658f13bf5ca26851fdaf72b4e6fbf6832314bf30a816a4f78a575a2b23d9f6fe4bd472cc986d850fc68223f466be9ef)
(br 103
(pk 8 27 0x35d6e59eebe6c837ec7f973947e0a00b064dc816ec056b9833e4fe7181c0b1c7aeede008d9ae7f0de749b93fd4725c1d6b9fbf7bc1d1cf3bce21f8ea3105af6e5dfe52306e60c820a77934fdbbc798e6910138cf916da70dda21373ad3919c63eff44dbfbc4ae2dcee41ed3c29de24fb234585ce35115cfb7785c0eb73ac0a3b7b5c7e3a69ebef763cee670fc6755f0edee155d2c020f2747455ee42c10d157c93fb383038d7852b31e0f6ea7c639eaccfb0aa9a9b9af6e5f5142c260f8b231af6e7e19bd99)
(pk 9 36 0xa5ebdce33fbf2df7cd874c29d20c3b05bad147f639a74b6593a7cbdc36fd233b871464ee5b5d6e1327214fc546f8eeb369d76cb925bfec9d11b5d5d8e02bdddf8f1ae65de3bea3cdbcae162b88d0afe9de50a64d6eef520e3f46cc712c1448a6d313a772741dd61f28bbee3c062eef083bee59de8c9d12f67ec8a2e1d82c36576913525b9170945459cdad5153dbcfcf93949c0dd2c7db89443f017eb495c6f8dbe6da77f5a21994a0fe740a4ea98783f9d1d0ff3a1d9f20f14a369f6b2d769d6886caefbad3d67e23e43b0db0603a36fe4195c42bfdbb0c6d2de74c8533f87674fb2dc76575a27e205c1568999836bfcce50cc91815668ac83ee3c16d3e984cfe65849f2bb699fad118ff30d169c1b6fb4b8c4bacc4f3a922bf63d642bf7f302f9b05d2c3440e38e9decc79487f6e7b69fbc1)))))))
(br 167
(br 125
(br 136
(pk 7 23 0x841e051667e9291198d1de8436056fab4ee8da0552f73bd0a483cfb1e86a4597ce3edfcbb38c42d7b477b9508b96e5e65bbd9a070bbbccef6ab317ab481491e86f49a4745db94a4161d0976dbb0facf70d37bdecd73922c717a7d5a1d0d958c7553d87f079db5a7b3f1428f70c2e52eb029dfce6e86b94c9863217ab)
(br 164
(pk 6 27 0x3dc5c53a5221d1fa7dce1ed483995d663b3b15adc223d0d4cadcaa2c422f45c49732d82a648e0397835de25489862d893ec59f2c072f5cef77595ecb29bbe5baaaac910f)
(br 174
(pk 0 0 0x0)
(br 108
(pk 8 19 0xee74a2d6f2117834abbc2a929660f1b6e21153984235f2374556e562dff904aa70f45c5639c9768e317bd60f15bb5caad071fc84f6c70c6565e9a7bd16071b068cc52677a648341dde61db9ca520f769c4f91bdde841a52472b5ca0a30ccc53b194adca9ca631d2dcef07e718cedd21d729dadf396fa31c1c33b7618d965a4bd4c0e87971e97b77855545ed685e4f95332d50d894555afd8fc14ceddef6f57cf934d69b79831bc1c07693d955b3874cdadf9c6318ca8fc2e9f128bc6b5)
(pk 8 30 0x1ea23b4e71bb50a45ee215e967d6fd9dd17b94f6538741a1a234aaa3b2daf568de21e549038c7ee7b1086f788434fcf55936885dd18c74fc8aa48ee0710e5bdcf66903a457d32af4ee8da60c7ea70fc3c2db6f01cee97a2394dbbf829caf7f1ddd6c659ed6bd5a2f2dd66923d7594fa43a179bc5bb8bac4af9b7e302c6fd995cbee69d7029ec3ca107332dd9623f38f759157cc7fef1cadcb234dbdce38cb2b57dc721db5c345ee7331ff81422c966b38bdce535df435f18cee35d732f5083a7c3ad4df98eb777bacb79a8d840dbdd97637bdcf6075bb4d59540bfbd6e337a97a7175bdc2e910cfb4ed0e88e7de91ed6ec631b5cfb7886653a44c64b641e67)))))
(br 135
(pk 9 33 0x1899908e4539d672c96185bcb7aa44a4ccf65d6fcca3b8498cd4855c0bf98c63b7b82cca424f0b6f662d78eec6050c9b457ae87436d2f71c81cc2ed72881577f2acaef73dbb56d1bcbd05b94ca2f15c874ddf394c63b8f44a122f658de0b1ccf8625b7cc3b32a7d6a86575a76de7a8e7bc5385b7bbbc0e658310bdc2453e6878640e2a193327db8f62dafad1c72cb6b909fb5717bb5eeb730bbc3ad2aa350cd8c5b2113c1eecbb309961243d6079b2c25ab08440e15f928ae84a65dd9014f4cd71b713c72c08844dd7a734b8c5b2a9ec2af52ab4ed2b69ed666e83d2516172781c7a53778d8c322036d548aadc7a4d9a7d4d24ce229422e838fdb8dd79a7b321ea9e5bcdd1dcaf7cd3e392a8b9084b2cc3ca3af2cd4541e928b1294f671aac8eb17cb4583ce29112859d6263a039c60bab04abd13779c632c62a9a3d695f38718641662cb06e3cf48e4afe75340771178da2b0e8de557698e653db0f37)
(br 113
(br 102
(pk 7 30 0x5db515f8e419dd6d5e792aecbd4faf3d2fea3f6d577c65722e46cdd2de11094f596cdc9ea4cb3f07a4852cdebb22ef35c4575d9eddeab123527a98bde50c2ba309cac9ed095a3921630472a631f8c61e93b3861f518548441e3d145c42cad279597627b19eac2ef30781657ee507d6056631c9394fc76f238d)
(br 82
(pk 8 24 0x6457393d8c24f0ad64c864943f59e68761d0967d1cb2fdc5769922f5f60a51500aec7fee75faf7a2c5bc2045dbd6a2a2d856cb2d773e047ef0cb529c3bee578b616759962b9a1e0797abb2df565925b56ce3e111ef665c5b1aa045e9dcf54f10f59de25bb067b2b78815dfb32c85a4a2c19cb7a045b058e6ef39f13c1725193d096ac423389a7f2d48c23f1ab9498876d9c167984a4f19e53d545de26ac990d2b8b9af44eb2cb134929439a5da8da7b1098fb7cb7aac333ebbea41977868dae33305eb7c6d32b255adebb2b8ee6a81078f5ef5589c1e2ad3b97670b6f70115fe6729c85beac425becb3622f947479a9816f56a79ab8c16a737)
(pk 8 26 0x1def738cf529137b22b6bc4ca72ca134fae64b36d65964cc5739668672b86e1893ccb7ebb1dc6ac7de9f0cb50cb02fdb4e3baedbf31fb837347573dcbb573913c686712367b86d323a318c615f7327786e0deb9dbc79b7344cd95a91050e8a51d88314a7e6e2c9c6673cc6a42dfabe176d7ddbe35713ec528af172ec7255211d8f320cf7d1c4c9f1a351d610654954859b858676707bd2037d3a387641af4473dc2d96396ce2abb0dab0f7309a7f7257b516c9e1a33b20dcefcb1e6539a5975635bb0ec1a54c64205eb09e1b02a91330a2c922427961cece66ef914a2f58df3e5)))
(br 120
(pk 8 32 0x1886a540d3cc621b16f55b94a4a9a79b1b0c48b1951b5e414bcb17ab67128f8ca4b636b0cca815b43cc2bd8cc32a357d1c8ee3f3ba36fe425fc1bee7be60ac92347755b0ddaa8efeb70917bb9ebd134fc4dbc2e653637f1ca782ac63976a7d6d6189a379941baeab45e82832638efca0e3c8af27953ba2f2f47e238deed0281dec278bd0571b673e0c5626b341bb0cca7e227ae86bd74812b56317b0cdfade7d4789a3f9bf17179949ed3ea4f83814b77b06c885866952bd6d1a36bb9e4f18937cc7e5eb4837568e5da0503878169fd7)
(br 164
(pk 6 22 0xbaa95e3d20586d1cd5224f069914ea4fb37f5631f58f73ee29d5c63de3c8e8fc03c7363cb3511ca5ae91028cbdcafa56e07)
(br 105
(br 118
(pk 4 7 0x1e1c8db2d9d59d7577c1b860db72ab)
(br 96
(pk 4 12 0xdd94fade64df1dcb6556590bdcd4bab7)
(br 94
(pk 6 20 0xcc35fd963389aa75bb0cd272ef68e1a5e50948cbdd645eef09f50854e1e60c3390bd8ee571733929778d83588a94f2b2a75472a85c32532e5b3954adde0f7ccc5963995)
(pk 9 30 0xd0cde4ef30662de5986e36dcb7e3564ddb3568b95e6fbd5576886f0f758bd522a273dbf84c51f2466c9ae6b33835375317991572c1ff4f689baf516fcb1dc66653de90722a657f1937d5659c3251be32fc4b6039658663671bcb7e33abe0f12a9bbbd5a7b2de5b592bd5636f742dab848e0cb98afda73d97a9f0db257328ee276a2bdb833b2defe35561d95e60cdf7ccf665568e5960f2b96c36550cb5095be8e5930cc40dc06ef3a71fccbac5e34af2cf78e47f7b51e7e22bda4f66659af8e35ebe615e66ca310f2d965a8495d083f997bb7dd6054ca5cdd7f3d0ce760f1beb3198bd7a9215375a8feee8677e652bdf306ecb09430dfccbac1e25c7c1bb2d0810b7d4ccbc315a48a5abf89466c9bf25f498372b0ccbaf14cd4e3af9af19b422db48537f57bdd5f1d83d0eccadfb2c35eef2f9d58322aafb4717b0c68da397cd5af73d855741eaa0cd9338baae6686757b753854273d454c95e2e16fe615650e2f366150f0ac89738b1737f12d930c324e579a45d65f332b51ffdc59b4732c42d95f5f178c7078e649255c2153bdbcc355302d7a9baaf2c7c6771fedf67))))
(pk 8 23 0x3ed763ed842da980e358619bc8744c367daf351e7c9f8c0a7b5355c7d9486c3b5d14c6eddece290e81fbc3944c2ef21abe955666de60d4d15537f0ce1fafab70dc9b79831bcba1b735d9c54db23f6671e8986876d38aca60b7a7b4fe736bb534e2bd094693bafe1d3482bacb61fb501f0c3456b7323b91f947b061af3c84817794c6d0ed6e7f2972fb85e8acce7cf47036d456cbed0ced27994c543b3bc69fcd286443f0f)))))))
(br 172
(br 97
(br 113
(pk 8 31 0x2e6960c8b8b4b725cc320e4e9f577d3aa56e69da8a7cd06e089e6392ad5c561aa64129d3104462b5c4f610a6e30105371ae6644789596b70d8b60dc9371c95d3e8f37dd6ba73c67b23f1c61ecdc141c36744271d9566737d3eadcede7d84ad732017cc25bed7426e571ca91c6393cc3f8a6106e38ec864e336871fef346f31a4c6f85cd43682d38ce3b985ae2b2bfb87d86fdd394c8ac77459f8898fcd402b707ece2dec8b61f62e6ad74e81cc87ddcd16de89b8d8f698ac35b398517bd4d)
(br 125
(pk 8 35 0xa68d6141e3d4563c3193804b9179acfb0883cc8a56f729afc36bf0ce765a3174eb9a9b2c1b8ee190cf2adc8eecbab03d5b446a4e1373241a9ba70d130a2b3b55b9573658efda2df6e0a653a76761a229d590664730c92a2b5f8374ebb59630c83530d128fda81d6ee553bdf1658fee85bccc583594415bcd7bc25ee728cc796517a1457e01293dd0a1952ee4337d8021e76c58c7de67069da324e6b08914fced7dbbc632f008bd912cb2adc0af70447e2f00a14ce5661a74feab7294bbdf75ee65d7)
(pk 8 33 0x2db18c7da6a6faad6e9d66e4e89d4f5a2a4660f76ae864edd3b47274ee25cf66aac3ceddfcd1d9b878d92d8d1fc539bc10b6178d6505bec96da39ab5eab7ccdf5b93cc25dad0b26735637cd05aead291c835fc370b6f61ad94e84434cdf79da3cf2b341e273d8ee19524780d632de182e61f704f4b3ca146d11e7b0d7be3ccca638b7e69168314cce6e2de6763cb2d456f777985860e0ce19d73026f906ed0d896243aaf7f373371d8cb533fbc997647702ea67a00ce8776599ced8b52d9c6f314716d163b98e8a23c1e018553588523d636e38fbc79cedee0ce855352ec5ab0cc32b328285b08f1937ca67f45addafd7355a915b34cac37b8de1aae0116f948a3beeb0c66baab45279e4f6c6d1ccd95d05ae051fb2dafcca6fcb63b8375bb940ea7)))
(br 102
(br 161
(pk 8 27 0x3370c97f192ff2a5760af7d9aab1bcf2fd329307d7d865f8c26e77109b1c6582f69cf1405f70b366e22cb7e9dca15da37995ee63c123ce719c9e37b18bc0fa23c937e720ce7522bbeccaf731c6f18fb586335a02968c42447b347acb1bdeead452bbf9fa82267e97905844f8a11ffc4b3e71c9058c26fe4132b5d863b96f65898f4cdd8de4e73f2ccb44f2de641d1f99c68fc45af9b2ccaa6a5c1bb5f98c4d3aa7)
(pk 8 34 0x379049a0f3e997466111542b1b3709c661151ffa7d855e40e6227845fae7658ee6b19a8f008fc69a6bb3298abafa2ba16cdee37e4bbb29acd5cf3b966ecb3ec7e1e157b6b8143b6b40fef9efa0d9be18c62711efeef16810226c7fa13595de31bb9197dc63b554d358fce21bbb09c579c56053d9f54ff143799a340ee706dd92cc5da66bb93ec8377bddfb0299c2d7edee8a265773989915fb9b9c0a555f38e57d31dda73fcc770efaecd8c7372e45dfd3f18c3864cb988f7f18826eda863939d5687211e5382d1dda0eff9e73b95aaab156318aed6640c29da5d3f814798fcd6bea08efacc0e2ed8e75940566e6a64f60fc9a9f7ce4c02fd19198f59b61f7bdc31f4d66672ccb548cdccdda64d15f316b183cfb138c8ce5e3195a33a918cde1692c6bb586a7))
(br 91
(pk 6 22 0xed61bb2e8e588c468ee4f273f9c339fd77de5703e0aad3a4b91e1f199d8c2d6a0acce0e73d68b33f8d9ce7ead39ff6977695c9623c34c8c44795c6731b1c16ddb29aea7)
(br 87
(br 101
(pk 5 18 0x7316b66f29be66c1c074b39595dead559b796c1e6308f911dcb3865d06e9d)
(br 109
(pk 8 25 0xc61b017b463a68b941c94b1cf609489e457da0fa06ec612f8cdbc4bbe84c2efd0911e2515868e2976659848779d48bb7b9e2de1b15d1e3946c24f623d22df3b9e06d8c259631a5ebf2de6e610b6773d3ab78acc66412320520d7d6bbb426a66a54319318c6ec8d4638f58fe5768adde0e13208e41917e50ee6e0291f04244a7743ac797a0f7ec7efd69906d1dc62eb89da16c5e8f15868cdc983aabf15274f6c61ed94f12d8f72c5)
(pk 8 38 0x3d8689c5bd86cb6bf3d89cdf559654e1b076725b06b51dd8c835b5aeed3830ee31998fc1b8676b8318f6d0089d56be8da7743a09c7757d56f25d2f4d6d7e31df6f6319f6768de1a64020f9b9599689abe419be3bb4cba917be12409c62bf7ecaa14027dafa706ed3d89df311f041bc3d47b4d688cc4e31c6806b40d3dd26c61d1ac351ea69ada63f15f89d5a5b0083d226bfab6bbb4f36bc19a7b3ecc95078ee5d7ec4eed6bf38353a78298d2a39769c19ef3705586ab278b50a53b18fc57e3cd225d0abece0cf601650a61db5c4cb7b7e4fc36bc34d7bf79babf3a3b42e26becef28c616befbce508b6691ecbe5192ebf4529a8a8fc0235de0f5f4f626538380e631e6266fafa8209d92db5ed711e3baac367b150966e29b374f522e9be82beacc553a52d7b5c0e318d86e05)))
(pk 8 26 0x15a1aa60dcdc6f0931c7fcaf98143a33949753c6434532d8eeace2eddf05cb7b95a3869e867c793ae5e7623939c26678a7386ab8ab27bf794aeb233a28e6ec455df28344b37591963fb40289fb4f8cdf69df92de973edf31e93dae9d2ee18e366ee77b0a6c35dbf4b7a90cc6b1e23fbcbb3f47ec339b63dbd15534e2fda5cf2c412c71bc35a879052b394ae39769ec798d7bd879a1cd05ded79dd1b40ad329728b61d55b292e051db86cd1dc1e3f30d85de9d17b95ae355f1b5af3bd4986e5196b96c52f629338679cb47916c246b7e639760be6ab0e8e47eccc64798e4de7c63b905bed1c7b6a351bec4ce06feac914de1b9167416e0968c75e07b09f3572782d8de763)))))
(br 120
(pk 8 29 0x7f524db4dda1157c1e1fcf27e254b97332533597432353f0ed5280abd0b9f6351e45cbd29bf85d53fd18e36a425930f2dcc73d0a5fc1ec6297cb1033cb6ed726df31985cd54a59f2633ec1e2791d52b670df383b09e793fe50d97a6a8b1798ce452163fb29c62758df93fd68250a6a47827db9e49b97343b9e77b6187a97b49ba17c2a740a2a7190b8631bc81dae618bc8f192617458e6e703279b73f59936cd32bd44798ca25e85d161b299ac5fca91058d)
(br 177
(br 125
(pk 9 33 0xf61b028d41caf14f6b3b388654e3b8ac2472cb3bd0887dc43f33292efd52d9c5456772273c92daaefa7cd666cc73ec22cb07bacef6b9adce0f31dd65390d9914bc03e975993395617059c5733ecaa33ca39749dea433fbbe669651e508f97d836aa1bdee743273bdf4bbd96653950aac762740f74a3afa0df9509abbd05562f157383c2bd6f71a22a10389456ab3534a965bdc43de19538a995fc14df4f6fe66ca71dd4dc55f9329f8daf2bcfc4e2f9bb4aaf70d1caaddf86658141e82e73dbbcb94fa2c96b26b3bd48bd66afbf46416639c4df0915857f9618a96c8535bb0cbbcd4e28211329f8bf6579830c7cd75a7c240961b3058bc6a771a03768451ac3762cc682be6291902ce86b9a7212fd4a79c1a9d0782c8b77ee334cbd864a554cd275abd50a053388abb32df6e7191a0522f69546710a9c790b1c457e240676a9e5b7)
(pk 9 37 0xb836794589597caed01bb9bf47a6e867b3525b3ec3465a7d179566dc1b7134c6129699ac55ef97236255903a2c7376295989158338295577dfaef696a06f8a2513a7d8414c7bb458ac25fa4f6b8c9e2be80b0a113ecb71a392a81c71b3c33adcab30d2a8ac4e63be43941769f6fd5d879a5766e96f69898f4e5125dfccfb6187661b5c7a9f09ef599d62e256592c5639910b7b499b6a274f93d962d9c433b1d04561a8b0ed86f616d76eb3dbbd082e6d333b51b410ed6e41e51e469083d87ee450b26e40a276f4020f06c0a219d135239056653a39706d9c1735611ef3721627549c61b8684f8d8154f79ee540f1d274646a37d63dc17a4520a6a007bc6fa8e330835a9f61d2cdecd29e2b9a0941b53a5ae66d764f7becd1ea7d165bd9611cac1c1282cb7e909ab04b2e53eb9d98d0282cf60f2082cd57ba7e35d86c6af69d57c85dea5962bb7097031476ce2a1d38a9ade9c6fd9e2d4566939b34340226272e422bbe9f3583d1635f5b2072222902c50d37f4be6eb068587452644d14a2ad9b1424539608b89081d1afc625fcc526452176e0855ea7dc7180c3b47835f27df2f384285e514859833d8aacc25fc5e65))
(br 169
(pk 6 24 0xaf5279b2788f4156b18c66536f6189c6f0d9d72837d4612b88f7a9dfbb2ecaaa3906f981c0ad769779546467)
(br 183
(pk 5 19 0xc7f9c539f5253b4d6456cd17301cb8ac6f0289359c54d2e4967961b2c549fbb)
(pk 9 35 0x7593cc46f01955a5defd8ce23b342564fb00bf9615680c9e5711c0a25f287239051e6c2d706d5c9ef5fcf385299cbb7e32b73462ba2d175f3bb436829b927accb2eebec5d28e35184d44f8a6ebd56596706206eceb7db5c40d7f9fbc309e6aa3dbcf3e2f3ce8c74916ad49e45dfd3e605853f2579831dd65a472b35470ecaa3cd9aa425b38ac706dd593676a28f5a7e342bd452bafd76988ce796304b6fd9a31258759628fcef7c7925f34cfca73851d7d0d816ecd7ea42cf9abbc24f50115c57e88efd8d3341a97316994cc080f9ca856aad767067df3954dd6b9ad49cfea7583879ce8746f09f48a6c9e49e13c2b5db56169658de55558939dd67d8a3b671589d89ea0241fd39ca8cd6a350a478526314349e1b2e565ae071515848c5aacdbf2ab3447b1c2a31a09832ebd43a238a8c6354d14f2bbd7dbb35815aeca39b3d43941eb6103bb46f4e8c3efafa0518c754d0e74dde5735b970c306a5ca6531c52ba728d7e8de73839e423caa13f8150d6ab983b850eb18155a555995df92781d4e310389de739eb4feef39df6b256d5a90d618defd428acc73c8a9099)))))))))
(br 135
(br 117
(br 155
(pk 9 33 0xe6d0c119fdb4824be369fecaab22ed9f8905831aaf4ffc785f8b348be7227233883c99a4eb24926a4f5ba5c248d6a8446e87995fe3916c6db309bf8b76961fbbf20716d6635fdd960f03bf2af8441646ff75491d2481d67ce07bd97449668b9873924ecd9622933d12e2cba9f2f92748cd7ba7ecc9a334be5d32ada9f38fec16c48940ecb7aa7d279d6417dfb0bef24ce2b6975a4cdb2d448d9b49905f451e82649dcbf6cd513ca44799f5dfe817d44668b2db38ee7367eff629c4bad2b2114ba2c1e650b39ffc69ea3d5647524129fbfd8a1d523fb3eb2350de6845968b22d9b7a32bde49bf0f2f9fb3af384eec68160f5aba48c1bda7ba113df4598cd7ecbe4ffebb629f26539e2c8b96bb6f42fb9ca6251ce4925c5fe4fd9691a7d89c8ccc123dc8abd5aab29760ce61d3f56634753309c893e4e0f048ebfa26c91232518910f02de7488bfbfb620d7de283dfb191c47cedc65ae914f994ea710dfdff9fef645bf885f64319ad6c9fe755b9094c4a7be739f1e0283dcfa4cd1165a5c3d196fdc52fa090995528759db1f6fd6d739f6b28b388586aea4e47)
(br 179
(br 167
(pk 8 27 0x15c865ede95cc67f7395f8a7e8b344f205fc4c6a2490f10207c9644c7dde68be5cf7a85f3e1495fade6681f495cd4b674fbd5a99a9f5b894e50f8f3fc8d397998ba14d4a1a7c4dd9459a5a886f139d656a9c57d396cf7629179d62fd24c26894250faca44912f72b08660f3d257e717ce2b54f50f83c48e31307cac3097e58a5ca0f98dea97157e1786453a9374c65bdd61783ed463b207ed514b0ae85e566755fc4fb43d98d225e3fe934ff14b872e227e194b1)
(pk 9 29 0x298697534a9b2412607ca6acb24b916fcbc267304cb26bff63f3faf0f2a56f2ad672cb39a69257ab34e30b9e596ed7f99bced9c98fe33d51356abf4e20712b513e4d0c3181f9f75b6755bf2072f5d0a67cc5fe09cf87c0e250becaad16fb1fccd574598cba63e7db12fb1edb18f917cf65bb4ea421f22e9bbf23eea503f2a5d24e72156978da39a459a79ffafa21b92f311d7d697a95ad629e72631ccd6d3d527c3e17ae879a793e91051cbc9ee77e97548a76eca48e22e97905a88e627cdfa4c31edeb40f8bcba7db1f22206495a22db87f943306eb5d421a09c724d53ed2e535fab4bcf9e3c921ef50cffc52bac649e77a25961aad3e35b7459ea85ffe927204e48c71e39b9dea537a28b75b0c4a3997bb04d973db1f739d630b5d207d5cd286632289b892e6bb547133658ab750d626a9a91fd881d505d24e78d8798150c31e927247d1290fbe6deaa52198d8643ca6d89febfc5f4589))
(br 187
(br 51
(pk 8 26 0xad3cd88cd17344fc4568b63d7d4b83e36875abf0c6a4e2e6c633110c15f36b8c6c19785edbdea7ec306c68fdc5988aa517aed86d398874c18c1fb9e24dbd565acd38bcbe089f8afa1cf7ccc5a75d8a5306631e6715470e9ae5f7b8d2aca422f5593d44fe854a35ea125f32814c47e896abb293ba36865561305641f23db0f46b3baa48e2cd36788f44827c91c34c7fb26e5ac63a3cfd98c354bf45e9799f61b99f1dbc3a56b1ec65e2f7e635fbd17f17e9acbd1ccae391ac8e222cc6eb0a2ce7bf8bf44861ad0e78be6b618c88e0a7ec471e8be17dfb3ccd605f51cd8bd185e1fff22bfc47e7)
(br 43
(pk 8 24 0x5680aff0d31d98736c7760dab06fa99eeebc78bf8fe570f8c51948d6537d748aee23c7f486fd31c504a6c5f3fda987af37e470cbeaf910ade137ff3e9710bfc3cff458b491362fb6ecc120f7fdd949649f434607a48beff3594b4ec305096afa7dc5211aed65b38acc273a49b319e2db2cd9617295d91f9cc33118df3ad0b9c67fc8bf55cf3ea936772a3d7d358633e40e75619ad51d56f11a0f95e392923692f)
(br 59
(pk 9 32 0x252cee6c33fd835f43afa2517a9acf83768e8b8c5cffd865f47cffcf331d9be8861ff3d115e8a89162e3376e482fbe5ac68f929d506ef99798ee7555bd7f6fa251319af5e184696717e78637361cf35afa3695bcf76cb26e4d6f98be1e598e3126b0f8720fb0c3acb1ea2c1e51a8e7ec4b15944b963d16d62f83e171af6dea27adc64bd769c6f517df44a21763cc6810c782ff8e4ca7e241aa3bd46d0eb0d5c12fee716e9a3dc610bf67fb14d73feeb46b0f83ffc39e8b7ab2df457d2885e7cff20c5489dc8be1cf2897a630be34bb8b5f42e92cbfd0dfa7b5c771ac32cebc3a410f31e0a489c9d61a645b3e64181d56d7b72106ba89e32fc8ef7d3583e5e319fdee114fbf463c785d1451128b1cd883cc27bdf0daff1aed6e7c119b6714ca7d9bb0456dfdbb1e253afecd6368d63a7b8d63b4d20a11ac680eb35da479c1e17ceae735a7e2ffc8bb6fa2be9b6a2cb0b91cfd2dcea6318c69d7865beecfd3fc68ac5e245eb10344a89b39724a5dbf649b62e244731dd4d0eb5f9d4d6c320fb868358c5fff12b6dce17b365b52cc63323a97bf88c5798e492fea68495a7f6a7fabafa7b87c8661658ea1e31faa3)
(br 67
(pk 8 27 0x4f5d8acb94bb5d167f73aace7523504295efb9fe1e7139ca45f2381e63a683588cb125e0d7f9446abd129c42ee739c354972298b179861f661097e905f3ba710e89768dabb04c138d4d079fcbbe7310bdce53079c4f72fd985fa5f0621aec0e3b95e399d51436a911c5282f9e7ee2ec8fced710f0c17a5e1fa4fe0a912f7ed3e5121ac85dfa8a8b18c48e65e83bb632a96bcfdbf15d98814473f86eb1bf565abf17ce2fa25116dda0714b1215dc117b4d16635ffce17e911)
(pk 9 27 0x4d9fe44f724da9a43d6d2512e44acb179885d2e9f15cd39a8c462797e1825ce4369593085ce66198828a8e3447a7d4578b3d42fb9ffcc62836483cc5e35ea05308b6435f54d55919fcae42ca55836ffabaa39954d6bd8f45909c4fe17692395a30877b77ecd6539f212cdc611b559fc69053c1b865739ddd02988da0d03ac90dea09926ba4d28d4832967b9ff4b93cbe9f30aecde66d8f3632cd162e017fd169f0ba5d76424718d5ce23fc1608c61e3e0d4904743435a90cbfb0bed65714aad02947b9b2182474776ec60d8d04b9ff1dd7c9ff3edb76f13e3727548a8f3cf124fb5b1e975915b2c6b8b20b18245dbd4d8ee8eeb06d798d2e4d977053ffa0931a9a390ebcf5d8a6085f4171afa174b825b3869976c822f91c639f07fa8b30fd23fcc56ef668a2dabf5f4a366970d0785f69dace6dda71194d7761d7eb494c90bd6a2b94436736cd92655d848e3d7248e8ae1dff2edfeee85ff51465c630f2930b4a3f7)))))
(br 203
(br 83
(pk 9 34 0x5c2cb95ccd6bb12bf548b90f8f5cd9799e8bcf7be970f48a4a425bdac9f5cdf61ce8f48b3b1ad84b90a4f53ed39854d768b93e166bf4529d7d63ef7d9da9a1e85e58d6fe25e69f5f4367038fb3b120f485aff794567107a13ca2697a717e9f6db11209ad0c14ff4fb690ba7dfc5497a7107ccc129f115478efa96dcb994fb299ca2253b3b38b671585d4d7e9c084bca6b096a382edb9732a9ad9c97537e8ac8a539f089e8666b4339647f6184643d115243199ad9d894e2fd15ef425d48ef89a2548ae6a68476c1f6762b6965a7dfb5109417649f07cdd1348322b54e6c91fd27d44a72cc5058ace2a684b52c9b6c7dacb794d96714b85cfbc786ad65f0e6cc0b9c7df2996a7464dcd4ca1b92ac3e39b335cc7bfe54548756a8bea69c51976823321bf416513515fe680ba5f95faa4971eaf36762fad55345671230f)
(pk 9 29 0x1a4d7ea4f435e91cba5b786e5c57cd3083de534b9d6a81e5cc2573887b1e049739726d9db1fe5309c42e6b289cba59a05879cb8f1a0791c23d3457999563307dce424303867af38a9bfe29b20cd481effc5128e67aa5c9360579e4748ad56f4a2790e9ac1ea6a7d969773dd85cf9e9f3ff0cc7a1a2a9a7fa7c69c42ecd096a22b2cf54d359aa7cbe17a660f9943a0f7f9cf768c121e7ca7965702fa2512bbf67ad7028126afcf54c124579b3fdc4821992b2d9ac61facb52796531a0b6e5cff1d15f273d4b676195e772cb3d4b874bcdac1914ff9e82cca0f9160b35ae1dd78866bffcf25f0d61f17c0ffee9a618f57d1e61eb59367892f9a1d198bf3e7f8fffd89ab54e2a68759a538be2b6ba5e2d90afca8c464fad6cd30874563363c5217a4820c782de6ff31965adc0b57ea47146a6b6c0f8903f9a4ffe8256e5799505dab2a6b35bd232897cffc7b51fab6a95f5fe4605659443c6694d675aa5b5ace219d1e2f84a16457a2d7b2de78ac8b8f0769a9707b5cb20f5359a9735e903c5c833e47f7))
(br 211
(br 83
(pk 8 25 0xf9241078cc4586434f822b25992912f03f2e1f216bb1f63dee63288c90c662b488949fb2dd03c25db121ddb6e5072ccbe08b95f603fb62ffd9b633159f69f597e81d24e6491292645ee39acd180f92465109cb0491b512564a27dbbccbcd232e2cc535fa2af459fec734891a2dcc9371114d72596e9272c61bed258fb53f7b60bc37e50b96a2f64b5d2e8ae5fd3943c356dcdc8916ed4537becd0bc9a19a04376585eb7acc24dd0eab94cb59fd0754d5cbce232c9eb087a6e9935f9bac0cfa9)
(pk 8 25 0xf4bc2f46fe26b1cd2ec7ac8cb2db609be52e7dce5112319864c6cd48929cadb123297c901e358e6d222917b9c989ec5f5917b6e29662f590e51b2e7c121ae4fba1824328da88a348e32fe87203b9dfb73094f9ce22792f794e57ba993e5e10c46488c34c6d251cfb39f2cfdb9c3d2f3339c1ce5fdd7e24a99024b2e5de61ccfbf516c860f95a4c74786676f17994111a630e79dd209471b547fd11729f32b2c51d8fbf5141f3c9f6d419e9b44fc41e34c97ec5e65e6a736630e4f3ca4307c628dfa28ee311b6f6da9166fd88e0d21e717a9a227139c221e69b4453ee04596a65c637b3ec394fae6e765aec7b6a48c91598cea399c52f640f2f8a7f5b7f3))
(br 219
(br 91
(pk 8 25 0x8a18cefa9a821e41cd1cc0f66b94647317c7a2bb34f85f61ff924169ffa27119a73218953eff4666b51b3c935fd3fc337141488944d33795f453e972892e59a6dacc5a4ff7b3942c6b12ed88b762ffebc9fe0b65758f2e56e7a73cb7a5dca6f31e6a959a2bf2bb598d3e51416931fd897479622a7d733d07c4f5ac15967b91dbf3476f0f1acf830f9566b5d8c6967e505b666d2ba6509af266d91cd9fed6fd83e656b8d0c39f6adb72bf2ff558bb77fa66aca35213e5f31f8b35450bf64b3826190dd99a39928731d3f6bd16fb3873459ed3451f66e3fe5165a447fb6cb966acb2c164b3d0d2f44d6ba91ac3c6ba48b0f9172e47)
(pk 8 27 0x30c69cd308798c16fd925a9946e966fb1357f1aea90c0e8b089fb3ec2c240b3ef6cd5f972fdc907964fb088f4b96db58340b039eaec87f92cb2815e66d4965c895ef82ec93d250425f94529ff4d7e096d99a7cd756a4123de52cbf73ebb6bcc2597d97a052f303844a75271676ab2cd35661232d493e5e9458f633d2cc88bb916594878fcb18efa09f6cee49a794c32f978f445948b49725e611204cd48bd6966cfad5728ad73534e22f43d2e8c6aeb0b9824b6afd7f1aea844e6d1464ee83cbd558da02ff6354857e63a9a2b45ad54b845acca1aa95aa7107a09667cbc6bdb04ba48aae4f492fbb6127cedc0706e1e3740b67ca1f))
(pk 8 26 0x167173456177e9afff797d121872ebf6bd733d2e5abf6bb59163b9f143e5d8f1e4dd0b22890f536913f64b070952e0b15b1e12fdcb3f49a62466ab25103bd5ebf0794e0735f9bf8366b9b5efd8730b9b37e8eef2fcd9f3705a709215d3f62ee9d22253c85d6682ca18d041e7a5cb94662f7f61a79719074bb4633f6196bec197795a4658233bb02ce56e89a0712a180fc1fa2179b58e663134bd6bbf6319e5fb07fcff1294ec81a61fed96a0b7ebf1cd04f4bcd83d4b7fb2c84f440e0fe047c1b8d647025d3d43356bab826a8a3521adfb26ecdfa512f8bb257cd22d751e2043c39c53fc9b5979e25058e62e512e40b972cdab2c7fa5dad65054b1e47)))))))
(br 127
(br 112
(br 99
(br 137
(pk 8 31 0x1a8e67117a16280c9b2bf64260bd38d4ad25162053ea63d6591449fe3285daa4f8b9bfdb195be65906d35b46d5594cdf6dac96c8a2b2e0c4b71447ae845b5a9be2b658485c849c36351aa3571fe6a2b4b9f8af756d129f65a2cdf4911d0ab32bc16027fe2acb5d0af51aab4b12dae0e35e84afb386ba36a2b8b8df11b5df8f440c53dc4e2b03a58d42d2e2b846ae8315c5cfc57baf737e7c236bb6038d9b7568637c0edfb4daf3d99)
(br 179
(pk 7 25 0x374d69227ff2d6d49b15b2c9b670ba1406514bacaad6a85206711588e9227fe7aa3150fbff357ee42e262a9d23276d1492f05666ff0b95ef52b8988eab1565a746f070bdfe127f9b4546f7a9eb3b7d1e3b67a9194a48a8bc9a3549cd)
(pk 9 30 0xff9d36f1c42f15ff4fade9493af5266d275f06b54d71a1a97febbecb0ba14a49b29889193ed90385faecd2c91fa9f2deb6c2f033314d1425bcc0454ccc6d6b8a82f244d8335ee614c686d269d06df50b80dfee27cb7b3e0bc55a80365ff0673e0b292bce88a8366bf76a98314a589b07216d86bf103352d45e4d9ec7abfe8b08b7a2b06e594c27242e421cc5e52117ec66240e293d0bd3ebd53ede9f2062a6bd89bfdb6b00ebb0d08b5e5e8559a4918e6db7ba2c741d97119ac27fe6fdf883b6a9fe06139d1af6c2235bc436b89ffea1ac74fc46f4e9e24196c2f55a2a58feff7aa167c11ffc8d5e9a258c33e1d08aaca60bfac3a921137caaab1ccff534314c6e78761b475245c53b5425b7cbeefc65560340b3dd1a76bc8caf37aadf8860d94fe621376fcf9359f8aaddbdfd512d56137ba593f82d089f35beaa5493f8d80660dec2444d25366b2956955660314d85a8ca963542117bfae492fa7f2b2e6fc96237fb50705c36ff29902327b594f9e97d05bfd65765bd3)))
(pk 9 33 0x3b7e050dbac4b6a28e9f46d1bc334eb1275be3dabc9d1d37e29636e3da15f464fe5703a0397d5c6ad60ddf41b2f2115dfc37849fc221721259c6f7dd62de980eaf1e3a71e2ca557fa74981203eb6b984179d69c5e5697c4b6f5b4646d65a4ab8bcc5a74191824de56abc334ebd93b7d18afa36298d7d6bdd2bde20e28d5d3a0e18bc4a8ff3dacce9891fcc5738c548cc508834eafa077f1f9122b6ee55d939148a6f8ee074979e8b234baec96124e1b32a7d7a8f77d13658a38746f19219feac624e85f7ec0d51d4df9aa5134dcb4e378a3a7d06d832accbd4f9bf90995ca78ed9a66d9c42fb50e90a9bf31972bd77a064986d734bacb7a1d37e51cae620b2f8bcd765849c45e6de76f19ab5d9ed3a7f5b466e51a03955aebdd7f8ee6f97d60dbf6d93adb7dd0e7aec3b6e17d5c17d5c4bb6a12fba72cf94570386c77150e99421e57f0edae32b70ef5619bd88ac1dd8df7))
(br 120
(pk 8 28 0x98dfda4ada4626a9a2f9dd191b5a62f0ebc5a427c117352db3f7ea4fad46f63835b6ca238bc542335cdd9c2f156f433a43a57814770b5d015af2a9c5b62982060eb4a0b8c5708c9b4a4a08bd8f156384938baf52bed7a5c77029754dd99ab31ebfc061a392d84c5ed3696f43979190580d88c40a4b6ce036b82c862932575684dc627175b78725b5d85e36743f8246d8b5c57fc9e21cdb5a701eb43a378b6bb0d28e69cd4660b3138dae66cba2b38ab43abb1bcfe1170548df9824aa0515748c813bf3c9b794c4f9244ae9e8a5825e2bbea3d59d762563d1635a71743424f29f6cc5cd48b60d393c4a3827e61397f299aff7b)
(br 122
(br 110
(pk 8 31 0x25fb9e4dd288eed226094f3088e7f69c6ac7154b9d6df328bcd3a900da609543b7cc7260c0df5cd734c132f69047434d3da4df42975a75d9a70dcd3b56534fb9eed3a30bbafda973ff1e02f324a8bbf0b3dd2e06eca2e121fc772e9bcc3457d651d8cad35d84877045dc17ccdfa79d103914a8ac8c2bae5d31e03a9d3eb1ac245f306715f4ba2a55695b5f34127ef3dcc775db8aef745e5)
(pk 9 26 0x1de7bcebb5a39dec192e3a1b1efa56dd71749c9f69490ac836b042eb7f6e0ddaf5b53a1d77ab86ff69fc4edb6fc774520dede3cd0a20c56ed9d39827ce9beb6b5c56cd0eb1defbbcaf22c78a648cf827a62f389a5de4a5d02e28791b2a234f8bb51ffde5d6905b6d0a7f91c5f8f0acb82a2f29b291857ddbe7685c55b67ba3408972431da85c472b83cdf2cc527ffc5392409265c9f0bcd1a86ba4d62a262ff5a5d642e8a40a14d324d25e2500f1e4fdea7a7591b4ca354b0b8a73e553afdd2e17a7e28f4ef6f9ee4a0394d0203bc5f910213f5ab82d482eab83ceb416331b40af5d2d457ff6da76dc4ff7ab463c927c8e3d6fcffced3a4b453bf4e0b3df1e7f82c7ad323154f8aface664dfb47690d9753a9f1747624ef1483cd6cd6fcc1a8f1e6fdc41ae866cdbe64f0e8148ac74eab5f9bb3dca525056ebb6dbe62fe5))
(br 118
(pk 9 31 0x17974b908945af5cdef9ba578f5489c27cb12a748c2f2d9a62ce314b1c3a69f711c1b240a0dbacd6dc089644a035340a271510b5836dffc3a0d654f8efeb29895afa8bda420b75960f4fa5e7360d5e94482088bffff6774826d1ae90f4d5ac3d56b5beda91fe34296dc6d458d5c53e051396ed642ed3f1547569dd6926927ec54d636a4a15daa6cb8114283cd62a2f4e8d06f6ab44eb6d0a6b25f5848da0ddf8af784b411acad2579eb3e03138164628d2f7827a86b7ece317dc4da46bc834a6044033f62637fc4e19b895f041ad7146a361986f68ebef2d80d8b048c55eeca595991e93baa69ffa61ee345b333c5a6034bbce68f720d58ded2790f4ee57edc07ef7e6921ee9c19a47d768d0283aca9f44e0ed08b7ca213aca40deb0e95e960edbefc24ff820db20e5967466949acaf1dc37de774798746f55ab504659d7ccb64e834b6e33ac71e969c36f9ab45b1bd3a4e052dc8a36ff51a2d9e2f7e54f)
(br 110
(br 161
(pk 5 13 0x69a28651be661676a6add5f3af7a6f8efb5e55972dfdcb7614fa2712412f)
(br 175
(pk 8 23 0x6bcbfbc3b3131caf2a8bbda2bf5add144c2742bd514176ab9898f5f3dfb42b285e4ba432f7973b7381eb3516cb9138da5322ed92e4c1e63e5e136b1220bacca6b0cbde9b93c97a28e97d206fb2dc06db82b70d7f83c5e2eeb8eca63997bb1678b355f39b09dad2e60c5bb219278cbdaef7595cd7ff461bfa45b309e4a865ef7b9bfd24f09e41984f07de5c919f6c7caf2a929ef6ef7cd7f589796697f09d3)
(pk 9 25 0x7b84b53c944aa5793c12c22c987bdbf45849e41654ebb682bc486f79d11f54d1c8740633ea3beb3141a2aa6bbc4e6545a148d7412652335106340e2ae31ee248c54ca556382af7f5ed0abd9885748bcef074a88c9d6d11ab8d72a232f76b2d14af3e4ba7b0bb292cc7c3b658bc4cd4aad79be617b8c1858917424720917f7c13ac6d1923152fa3a15d78ca0719bf889d77cd65e77c120afa3b2bcabbf3fc5e02315ef95c77cd6745bd0789b2c57ac162468650d2e85fdfa0f79c66383c4e35edd322131395cf6f76bcc2cb0c76a55a41d0b3491c22857f3dcba2703aa391a9a2ad36e3d427fec7bf6331298424a255ef3d9ac26f27d83c2246622fd3208732a7f75a2896267bf79be9765b49fc48542c01e9238473c999acdf9ead3a6172dca9a42cef4609019193b51ac5fdbcd)))
(pk 8 32 0x4f8ab4cefb3658b2c7f799b8fedf7c55686c4adad36583cc799eb29b16850aa3334f311a155c571c8ab1cdbed0abd845124657eb273ac4e851b7ff91cf5414ea2c8c8b6676ab88ecf7537276f68ef6f1e60503ab4c7033bda66b37cf657658489e484c6423271286bf60b42bfce2ae2a7746d0eb7a0369b8cef5f4ee9fdb660c1e379ec576b0d3bf4c7251c5ef99882427a611e9b134d7ab33c9de659677869e44e621966c24c72f20858ab4f5cc2f6232b3598a758ccd337e09955e1ac98d64e41ef57520d75b7adb5340ed323768cab45e1cd9a0a4f284e23b4e1db7a7b31018fe721d4ebe6ef55))))))
(br 113
(br 112
(br 155
(pk 8 27 0x4f8d584ab2c96123d088d42c61855989725160fd27cb6c99afa4f88cd5281ce20f6cecb4287b2a4092c2ccb5e84dacd2c24fdd93e7a132d8d78b663f2ad56707c577ae661921ff49f2423d25b2c5bb23455bf85f2a36a7486329b054d62f9f6d49c2700e4f24b30ab31505918edfb6a3c26f98f54d15059184406ae7ef412136ab2853ec8d24a8f7d038d497a60f0fbae204062b3e2a3c91afde3d05a4c5117bda4774f9526c096a97fb0f714b625854362576349f0993a481cf60f08b2c347a2b02316cd16d6c44fa9a2b8a25984b7b2a9522a3dea71079effc648601aeda82d6a8165f599365d96cb22a4e15839f647)
(br 99
(br 151
(pk 7 25 0x735595ffbbb8aa69be3aeed15a8be7f14818d76cb9acc5a5c5dc5853ad09774dcb98b84fa42d902173ed64a5164db6cdf22cf950df9a86933f8be171ec5b31abfc2c6f9f9ab690b8692c85665605b08568b2eec90cc20b07)
(br 109
(pk 8 20 0x422309a2cf85606d45b25a5c6b0a1dbd1b5c55760e151a22ae64dbddb099c457e0300d449cd6c8d4988d4d52b6745accaed31ba26a9aa3d9da447a971512358a088d0d51859666a138bb614d1b6c7d09a5bb91082e0e0b4513e55c082d2552b50aef42647a62d868d5af4baec9b0b92e276c97fb36c8a4c240605da93a2dac4092c464eb28b10c29642c1713195dcb84ecc7a924505a2c2fb6598d0d51accaedb06891b25c16275983a9)
(pk 9 27 0x1028c9f43592a6f42cd7b9a4596d40bb58a03055add8f46abb128b186146bb54b05c4dac236a12976ba2eccbec9d2717fb6c0e3cf4f82cd6b77db533f50ed2273692b559a5354a7a99a9f5d8e686b9adc6a249c5b46494b09f6d1619889bf09d1a105f2c4212ab42aec06b30384e05db4fcb82e3d67da92c42cb854914f6c5b7bf645f65cd629b6465759844960b4fa29e88cfb35844544e1702e7d5656c959ad11e8b68bfe3f203cbbfc07d7ad4fac8b645ed8af57cdf25addd61d8f576ab6905357efdbecf1217a8449a915f5b4fe306af03ace9cededb308612a05edacbcf4f93ed50ab3d72cc0e3a3e5577d0d7ae4fd95f44ffc14aaf75ac9d1490d15d96cb26e57b4a5c358ab69b7eb92d2556cb03efcb2bb1b1a491185cd7213502fa884449b16caab5de6271aa5915248e140e05ed84c0c1a0bff2b)))
(br 179
(pk 8 20 0x15f5a62f10b9a664aad38ee1b22d587f1b28e1e3af7b09952e66a2a47023df4eea48abc45f19ff803593fbc4860e35119ec1d3a6bc8e237f11891475731820d18c55a4ceb2fa49ec36d74806e97a457eff6f406b769aec54a4f131bac7f23a12dc8478bfa5d165b89592a8b74257a32748d16af9e257df4715f53a856bd6a495bfe3f839a4c46c6a497f7b35ebb2388794c7f3)
(pk 9 33 0x69acc4718895995f635a1d0b966aad78aa779d38cf9bf8d55cb7599a6b702bc41cb3275491aec25aebe8ee2963d64eef40572ed8f9b142759e2571a37f6e572a84b2c3a1aaf0f97f15e0b3e95ad7a4acc56647886a74843ad79dbc77632b5f36da7d6f4344330f5954c669991b0ad253e8da1d3fb2c0e43ab168932bcae1a7f08a7d0293b645f69b94ad0d3fa75a6e5f9834a78108e39ebe84d36464291b6cd6c5bd6de0c40e4c36368ff5aa5fe6f88e6de0dab2b76d7d06cc908eede8774e03596036ce174b9081d16c422db59bfc5bacfe6471899232624df7a432742d563fb196549536dfe4d844e28b15b2dca170923598be2a42660cc4dc6d5f5aed3805eb9f8906719be7442e336bd3ac50b9748f121b68548c975923bd84c4b69b35db2c26246642b0b4c47059091826f4c98251a4b5156bb190280c98ffa48c860b19ada239ecab94a3885074bb12340ebe930795c16ff291b5ca9d1993a1cf5a21d4b98c148da56df5))))
(br 161
(pk 7 23 0x249e2923d36f2ea5c920e573082d97733481d16cb468a2efa9a45b5581c8caecdce453076866de7886574b9891ba7a1ea58732e4b8580703610464b2d145c1f613731ea2bd596976fd6704ba46abb737a01d69764fb6a59d93671148d)
(br 105
(pk 8 31 0x4dae62f873d8f3e5961745a49c52e7fae76673656ed8c2361e25fef289309d924bf9743f8afe29aaecf61849db974a854cc2d858d0189c8624d4a6a3d7ec0a2780a379bc4d3bf8d1611138ee56cdcdb96886b34adfdbf834f30dd1b561b4b951e8b73656ad102845f23c4b64dea2ae4ae8a86a8627330f42c21a292dea0bfd8aed9245b8d194eac90db6f55a24db78d3c14f90c4e3616e1b92b3f31387364fb60b01bd4565c335a21acb356bc5b5d95fdea4b72baacfeef14b4726c5b139a3eafce6ce26676f147460a934bbbc8da6d780cba4313a1)
(br 84
(pk 9 33 0xcd214a9ef9ab6ed4d4f9141bd584f9a7f9e60f36a3d27be6b9b2c495ba6350703c61122a3b0b7ebb1a5ca7c07ad7cecc03fe588f114aef316ce2b36f1473f8e43a0a13bd76c0511ca8bb270d97a66b2c4db6fd80cf88e6b932ed527a5c6a2b65fe0f00651271708152162d8a44c2e573f8e73e27d8a6c5d875aade34add4899e80b1352242a9f0b8b60f27d982e692a568c2fa4eb56d413f8cc3535e90bbfd84542a9e789750a1d57c0ad2d47f8c553e3cdbf269333c49b1e82c3a4f06e308b9c5050a29ff2ec67b7de699d09c27a479b558d4cd5c48d93edea97278e66d9e83c54ff0b23b5e3bc72851e6d1c5439332e9fd48a53c2e9d6bd043dd3f3122d376820e35da40ed4733213849a59a4cf9ffe3c0cda95d49836fc9b6b972b74e8e697058984b1e8415cd2782c2e12fc92c4735b6dfe85212b430549f9a1b0189916ccd2d44edb0689ff84ff7ff91c2a6a0e598a96cff3209caa313c1366c4354609dfb4d6d4223851744e358a85f4bfc8a279537e5b2bd0a42340e8d2642bfc241ad7f3ea5f)
(pk 9 34 0x12d3cae5e87c4bb125bc1e57b36bfb755b495c115e8ee69bb69c916c98ae175d20f73c4d1501835a577ea2ee484e596fb602575407ab4b928502fa6ae2579e03271a64c2efb25d7317a4cf47f5b8947b64920bb6cf4c865b626035dc58ff3e4213c9acffc4f9fe3576424da82c10e935c1c32d4c1f797a34a7ae8ef43f3144ee3fd98855e0595f373bce45b1aaccba11b72cada3916caf778726aff5a1025e98ab47766ed6ed562b83bb0966fe362f569262b7bffd1872ab0e5f35dfe4ae052bcf8b2cbb62d314d203dd881494579e4b08b4e916968f561ae9d72af5e6b9fcccf12ed74ae69f37085b6ff1dd57df6e6d8abd24c844af511889e7c297dace7ee295a33ff4f16abe24099014242d0c32774ad2ace4fe2a219a7ba4e1cf3f1a155abba47f19559985dd26157c5b6b9fc4cae3669238935af1055fccdd0df916d5bf32ad9bdd853139308a2da461460b45134ae6a42391901b6d89bd1ae3)))))
(br 109
(br 112
(br 187
(br 166
(pk 8 26 0x4ebbcdf9f31bdde7bacae4f9dda703908830286cc60df7adeec3bb6f29cd70db5e615b95da700891efaf5db8c2f3e41d011a00437fb4d0490653e186bff51464a79d2a179485dfc4d6c379e3994c9b54a1253a9b660f73bd65892b1acfb299810b8029d854f8cb0cf21deb45ef997af72917a51cbb2a35ab8aefc45761b8c8ab29217159c62f152fe93f27e4bcae8c09b837a79f6936f1e37d27cee4f8086673c4d84a59c628e3c4c1fcceb1fce3d769dee401f71fa13af529af4d038d3aea70a805089b3c552ab8a74f804840ed386f321386618bd9f17d2401b2a6a3d3)
(pk 8 23 0x45b2c542b17cd6717e83da724c22de49252cae52b2ace85139d11f2d37d2172e28604aa2b7485d78c278dd9fa6b14a30d458aa12ccf4318062bf516274b9197a492fed81deccac4e6132d09796649462a7913864bcdd2cce89e4ae5619be926c9248f6c17a5b0cae0f488d30909024b844b346d9c5564f229e49847a2e49088ac524a2ddbf42f1959b5cc33e1b5a42ef9964bd3e32778bde7a7c75fa4f9391c2a985b1af99d076cc7cfbeb86f6336edd1647662f30a9a8b0e9198d6ef135d366d9387edcf6c6c2f368369d056911508ba7c9f0f2fa6bd985c0a6e89d2c0ddf74c0dd7c32b89))
(br 155
(pk 7 21 0x2c68930b2ca71925aed167924848797ad36dacd3e0ae4b59a64e850ac1f24254be9f258adbd12368754d24a9c924b6b0cc4fa493645353e9dd30a4eddc5248ab5ce7e9a4596a6b0d15a53a050d2f456dbb2594b34bed66bb4291b5)
(br 99
(pk 8 22 0x23178aa7d1fc9dbd018d7b440ba4d243478d7d31390fcc6f9e8bca4a8f5abe8f56e43a6b30eaec1c38889642cc6057ea4fecd397320f2c2423d36a5f45e1f50884d6ec926a53f311d98d7499871591392c06112911ad53092cbdfa7f69045accdf635c3e949acccdbd66b44336bb62ccccd67c8664e59db2124891ebf4ac34c06b28da8d72d6aa4547acc7b3e0fe842e66b34fb49a8f6283690b6d830ecb80db0d26c9ed0a17155f44ed4d79f3d31983a28490a8456b32ec874b6e7412bb06e49765e69c7586346adb3ed96fd8f42e511782c420656a30be8f59b4c2f1ae9acc960e21230de90ab7a271791b4a7cc6d311083b31a5f)
(pk 9 26 0xb2f12ce749d7ccfddb94da9665b092776c9deb69cb2db1b3f65c1cdaa5db63a599a918cb5e6de3badd8c4194e2a02e1e92dd5c6bdab6da52eeb7b037b6539ec1bd220e7c78e18d4c95c5c052b7e67b3e73ad78752e57fac1cf9a5c8c5f11f5add09d660d165276f26c669f16c770e8de6fb0cf9b4db964c8c6365728e1ac1cf8c3f8be554e61ce8c3765992daf7ba2f776c4976dbc2a425714ee3d234a9be80b2a9213a66581471950b8c1cba324a2c56425d8e2072eb21e359ff73488c06d5bd7e9acc3cb249cc854b18d487454d4f24dd6f5fa614f8bcf7a60cc9179a947249a5a95118bfaf34c51dc4d21ae92f14e48a8e8bc4ac14e5e93a6289d3fb53f46c46ae635bb0d16242a2fed8fb3adadd82fb5e3fa35315bac96b735ed5760e294ea104b6e5c6becb4db634d4e4aec927f125942498b2ed3f0a4e98e5c758d944c68ca7570c2d576fd2a755a76e4e9aadd86d33ccb229ff463972311978a7d353f3270fec61252c30e977528d))))
(br 137
(pk 8 23 0xcdae27244c9669f8616d66c62451fb84faf0554e01b99221efd694efed5f779fc733183c64c727c51d19f1aed81bb37e906cb03b5eed8b63c29cbdfa9f278aadc2c2a3c5b3121667f6f44e5b192363358bc9e23917c853adcc654965c83c7246114fbbd8f1384acf4c0a65bd34515631995dae1b03bb42afb8c8ac8864a735658cdae57461931e918cf4249ed7c908ca95c9e8a4b4b844b7fd4883c066bcbd16db0963d0b37)
(br 167
(pk 8 27 0x1d159a4bac25960b15d4e59bb3f76e618b67b1b43ad705ac94e3b0bc16cbcc93cc20b2bae6a44f30616ccdfc139996a8e6ed47bbcfc403a40dd901d09dabd0e94e57193f976c722695dfb8537663488ac2b2b9a9fc6c6416179f15c6737063ddb0cbbeb0bb5c13af55d480e640b5db184a7cf601dae390ebc463f996c4f077c9d9191e8ad96d9dd66a0b3084a9a717f0aefeb705b7a6101a12faf161a9758ad3eb7a3787406cb56954c67b35690d9cc02177fc4d481534e2d7b2573f8c9658c17de10aec732993d96571352129ff70cac9fc4c4ed9c5e011ffe6632abbcc21b2782c253e7b9113c6737d31a70da6610660f76b76de2b4cb4e12cb491dc36420b3095c5b66eb70f)
(br 110
(pk 2 1 0x2f29)
(br 84
(pk 5 21 0x35b2857be035347a2a2f659fc772bb49b783cfdd312c1e3d5c8ac25ae9f)
(pk 9 38 0xc783861c9abe6fb57d077ee078d120b367e4de1d076df139ee0ebe0deecfe3f840a9bb13bf69f15e9879b6f47148480434dd7e89d0a0ddb4f191aab80a31c69ff371dd2a29c02a9cfe1d1786d47309dcbb357ea7c772deaf848ad167f192b8db5c19d30e8d6f704d965512a9d3e8cb377be9973bb1b46b3334ff425136a12d3d5a577b9812eedcc2248b6b8459b93453ef47f3d05bd32a3ff7a902769dd8cc34bbb33fdbb4edb51e2741a77452dec7b2c996cbb2a3d34e24dbc3bb041e369d11569df3f720ef4f6ef63105ae55d31577b1e5bcf64f099104ebc29dd8ab3b2ec9c2f54f4cbb6a2b63c2db3712ef1e89eeff713c046e497666cbcd60f1d8dea6874ae531ddae63bdc568a1964f19c11dcaf6ed7194515bbe48f8d76db6af3c632a744f93bd765b14e7a0134ce6910b929d6ef77becb008acc72422fe7e81a2c63e3cc309fed230a7bf3ed782ec9663a2cb2de2551e1135928b05a5c7a39018ab0c02ef13eec7fd7bdc1c4f6b866c249c271109ca8bd0a0f209320e9d14273213fd804c2192ab37d70a3bdc6c5da94527b5da715b1cf7ef9204b4c3927920f36f1e80d655c4f059fdf31585df753ec603bf7867bbde9))))))
(br 103
(br 137
(br 91
(pk 7 29 0x1a800a7d9a9765b6f158a6b1452ffa6db5e7d19a7ca8ccf2cd48a2c2e651abe4e88ac967b5bb2c789ecf4476d85acae60756655330589e1ba965fd049e572e9f75bf150db5cb795d053ec79099)
(br 116
(pk 7 26 0x490077e008f52ecb3c4b912faefdf3089fa4dda32d9d64f20044c9003bfcd2a1981cf26680e188bfb0077fb610627bf9f187bf3918c1bcc717bc64c73bc04f6f0d95c59fac8bfe1931947228258fe6557ecd008de9d2b8b39c8831d44e1d9879eb85004c36fce8bb5053bfefd82d967523826eab32f)
(pk 9 35 0x26421fd0972114b9ac4a1745bac5e923dd2b30c31d5986f59d7c85a7bcf63b88bdefd19bc44526f90f7fd53e555adb428bc8a92c31134b0d4cb9a586cebfc81c1bfd0d416b3ea8525be40ef78a3ae6074924a99f93bdf2249eb97d77a486c77593c82c0edeb4ce8660e99b7fa75de0719ebd5b4dbefd2ed9cf269ec9c4e35f4a840f7bf734229d0a87854f471ab09b2a7711c2ad20f9237f2586f3c814f9317d4eefd56f11a725890d8373e3d3d908d6dd66be09fed57b625c59163499cfc29ae15128b61d9809aedfafa64b3490957750bd74570b9e2e9d4f94fbad3a07096ded22bcae0942b72e81c9b27a0a0d560753a4f2e8088e8b419714e3ad5bac32dbd053a4f17858a7c315cba9f4bb0da4660b28e05bfbb58e074770583b93ab210d9e27b1a69d5ef30636f1dccd906beabeca0095f273a4535df27d54881c6641d984f0dd49e7f76977e67cc452adde5397a911dd71ea74d456cb12fae7b4f86da7fd29d53309b5d366ff0cd3992bba97554f512ffab3451d508ee82b24c1373128327b75ab69619de16214f3f855758c7f39)))
(br 112
(br 101
(pk 3 2 0x76b7493)
(br 187
(pk 9 26 0x16c2463fd03afa9f045cf936972a16c4fe878bbd8c03fb3f41c1df72bd94788d8de10b1bf8c84b8b6631b8812110496ff46f2f18c2fdfd587731acd16126de522fd2290ee5694e938d3a579fc2f6de710d81c2fb3029c7407f5f24d867dcf16569c3e594de17d5eb82bfa2f0ee18c636f3186d8652bb126be792f357e9726d3e8d649815cd8657f42f1571005fc6a65bf3b93c4a7f40e1d98eef56be66f338b4e4dc9061d3cceb636195e321bab36c3abe9488a9f2994febf83d0a71513dc0eff0a41cbc25157d3e577660f31131a2804dec18245e3e43ebfc743600e9c1d37aeda5ac598f3736510b6bbfdb7e16ea3aace2072a3d695663569f89c5dea8e1b2116e757d1fb56fba12bb3e43ba0d5aa8eef3f5945b1d136099f2f192ac241277efc75fb38acc2f6529d71fc5e6f0fffa3b7bd475ac4915fd9cda2cd4d3a75de0f150efa9aefe07d4a5dd998c5fa6d1)
(pk 9 32 0x336db4f9a739979b14734ef5c094cf727aa6cfb07aecf50d21625817ed3ef3cd387a746576025422cd3f62c63efdbf40e32556d5d94c8e2691457eec1d65e90145c286403667ba141e8b6900b5847710cbefca7b9aeb9f7845c0a90a83bea7a866d1520f14f29e4776302cf26b2af53eca61111c65851fdf3527abbed50ae592d8628fa429efb6bdcb6b065b7f48a1ea94f54f8b90b1632ed8553e7a389adfa633ec96531e84456f554bfe18d15fc4479f4d67d9fd52bd5e21fa6bffef11c1e3efd4f9ed8d77a29d2cb4b9eb0b776455fb8d74acdec7b18f6c5b728f7bd1aa6c9f54ad13e61e7d853f28535366db2b6ec1e1da94d3994442a526ba4306771aa5ca8fd8a2433bb3d83a409fb2eca25daeccef350aa9d96ad45a17480c9164a444b22d82ea526c40af32f)))
(pk 9 29 0x9665104278f3696f11cb36328e904c7ee60c8b5f25cf98a2736c7045465d242b88e49b4fbdcd6c230ff56ec655bc82fe14c131976b9459fd6898326c54b79af349fd715882c63377e451c1b8a56fda4c7823cd9b1bc722f6b9acc1875ef861eec37665599c454d62f1b27d545264d1d4e3b90a7926bbed5de915778775c857cdc72ed33099e60f3376b0bb9bc5bfd48c2571b35c5d134f15455934abbb4771fc4c246cbb26b1c657137abb4514b1ccb265dc8fe8a5fa09b2f7bb5765b0482dc11e6b544d6badaa3cae7e89523d1519872cae309bbc7408a79e4bc5266eda2b5d3a79047f45be5104c29d279069d536f0edbfb8596dc12de3bb4e2dddbbcfbbda27953d877091b6319504f2ff0789b48abf45ee531857bcc863b31b65b1216d8e3d0249bbd4adaab4884f35a5ee6f575540785548bdcadb5d7b8b62e998371ddf3658e54f2441f51536d0a5366d9babf6e1b76bdccd42a7cfc4a7be924de711efed6a89ab6a74798cc0de6e2a3cda40e7dded191954e5155c89ead634f6abe7f192454e5135bbd96ab1dce609dbaa875645b010aa2a0a1)))
(br 101
(br 151
(pk 7 25 0xb13937e5de2f99d9f9264e610fe4e2e8b083ef0b7bbb5973e20c26ffd7d34ff3d09c281627538e56e35d23f5abff1e186cd03bdc16a5fa86ef65a9a3d0b844568a352745a15747fa1a141639778ac4ed205e6f5617c0e5b08b3553991dffef742a29e4a5d4b7cdc66d2392ed98865d07a9a8b428b6ff05a1)
(br 175
(br 73
(pk 7 26 0x231ac4e3503a334d944ed4df1cc96b551425ca53037538c1b3a8298c1bed68e823186a5378a4e995496b4504533fc8dda4b7d9a93a280625af55a19cab7139c8ca77a33ed0832ff47ee347051c9ee85dd10f371d4b7417ecc0aadda0a39d22ad0c05bacca3cdaa496f76992dd08e4af06e8b302ba30dd48c814f96f16caae57eb374132b492575ee633d)
(pk 9 32 0x11b18cbc49613a95a384c8c1cb7b95ae75abc7ca7a4a086343ed396741d58504c6f103bb6dc461300d196f02bc55283cd6829de04fd54a3c5c6fe3a8c863fd93359fd3a2bf7e9473dd1d486579a68d867f5508de2125b1e254afeede0e7aa3bfcaa753b794479ad1729fe268db78fb1bcc39fa631a300f2cffb6848ea5b0e6756108c0d543ae9adc5b072710c8c61991b4feed1e2c62d9b7a8f26fa271a750aca69bfd52918d6063afedc08eac62da747a51ef2081dd6b75a27234c82c686ef5d35e29da6fd4f84bab94c6ab3ff817a8ea19e5466fda69d3adb9febccaa29f473f672821dd35ffc90d3757effc723cd94466b6bcba12e521a0a1066dc69ffba96f414f93a8649329dd698e6ac379e9a7cfe8c98a23cdc7ee0eba6f7496a69a7c8d25ca65049e5bc7512ab2096c2df69058cad392b6dc6c19037b753906171381b8cbe59638da398e6507add096f27866da29dae723ab7c3edaf58eb21435b82d25960e23197b851e7ce6cb9067ad95167e2a8e0f5b8fb08b58fd9477bb8c924e4c3221dbd5867b749a47a9231d6d129e596393c4fe12fd61aabf2ed2096f37))
(br 73
(pk 6 17 0x9dfa69769464b375984a4b35eeedd2035997c3bad20b65a9cf4d372a11edf6653f66f318b6ef23)
(pk 9 34 0x24acfba1b2cd2ea0b42bfce53c93909f63edaacc271d5a8451642c782d0a78a8f7edfab32f87fd96b17cca7dbf68b05b9566061ce6eef318b6465b84b7f9ac572586493249d7bd4223ccf9241f150d1649b30639286c37aa2d15665f04305d9d9d53e2b2ed36f6b954437cbbdbf4fa3087a6ff45b0c5f79e46f53ca7c436a4e31e860ecb0ff4b3c9fdabdf0d51c92cc44d37a938f4568b056d449fe3c5e5fb0b8a3b2e280e2abc43dd441d9cf201ca3b4e4bbd146fba96c466a16e4adce4fd03b4d14ff4b15b57524b1c9dbdd7789b633acee03abc63e8e698d93c3aefedd8f0eaafa2a9d5556127fa298ef7c255f68e718ac7737c0e2f88fad160f63cc24f423a91eb88ce492b785f829f228d441ff613a896180d3e7885c0a4f9c68c5f0e5bf63ecd03bf65563c569d35bf505ff250fdc234911b8cdf1a939471d68fdc7f1d558cb27b709f1e7bbd43dda4939211250c48d428eeac2599ac52cd262f485b56bb4724955335f39b872277f94e0f39b38adc03bad98b645ab0ad19a41ed7aac86ff1cc93f2ef5566e42617ec2931a99bc95d))))
(br 169
(br 116
(pk 4 12 0x84a5d51a4a2899f2ed1968ead41)
(br 122
(br 161
(pk 4 7 0x14e174f84a4a758f816173d)
(br 67
(pk 8 26 0x1492a29a9a78f7e975d60b6ce2b6112e9aab51e0b8913c174b92129484c5c03c79aa2938d5d43df26c33e59175480663f4c56ab27618499856539e8a741fc84c269fdf8afc6993410184c9ed1f1f0509a0e18669f574ff7c8037b954a2bf6f5e483f927cf99cf139e06ef199e80a823d93fb0944e5255cf899b3fe4ea428cef1fbda11fd84b4709d3d247a544ff688da8abad619d5de094f75aa5023055280ba3fe4032a413793fda4c75278489d05862e7e505741763cd4babdd33099e8962523092e84a2e3d9228ffc80a666a59273f26aba639a724790f6fc7e819e628f34d5384cba01c14281)
(pk 8 26 0xba24b0dd6915dd2ef1bcf13c8069f5c09553a76f26cd5fef7f65a27789c577aff27c2bde0f0bd1e1ee8335daebbd4947b8cde89cef13b509e4d68dfe8e242715428cb22ea9db793a14a59dbc9b61ebf413e45e6eb46de3a63ff60158764a768ed2fdd1e796afd94fd83c543dd36f389485c9b4faec0f78bfcf2ad3d9177bf456921712949025e69f3f6add7ec31e663dc6056900bc9b844c795641add7ef13b9105e2dd3a97675279085d24fd86fde3c5498f76f773cefd23abce984da4e3c3c76d69a705860f306d2aa2055ad1e8f15bda2ef1ec36bf378c33e427929ec986a3c1e5553422ff26dfa76cf950ac2e252334f57eee7ac8a98fff270a3aad86ef696de20b47ad32ce93)))
(pk 7 30 0x164b2d7f68b51585db3aa52f47b72a9c96a3c0cf2ab30bf5864f0f4609688294e4cb7d1dda006462ad351ec32de66fdb22661208593d767ca1085153e378149f46ebde329d44f24213de932019f3264d918d9a3e3c4246aa05565d40cf409c06551eaddd67e29f330598748de71294124d6be61b5d)))
(br 175
(br 122
(pk 9 23 0x9a7cbb971cdd4a0f34c79ff86e54792fde073f4c1e53a0a7f7a7d1b9b94ef13fe861ff93233b67d053afd6f47a9737abbfb24bc8a6136a464b4b9b783c27a61349c83fee50304f4cd346fd4b84d272acfd532368eed309a85d745d6de2ebb9014bbde1b9f479243d445d09ca8dbc155613932ac2ec95386dd651c27f744f0894eeb650a727b4e3bc975b3517b4ed097ddef17508d42ced9f24be7ca15c3d204edbfdea032efbcff7ea73cf43d0b0067bcad25df46c34f93a1b7cc3b1dd6e56d7c27fc84fd6c377b509df339b619ff14c36a1f4ef55ed17213a29feca133ff4124de0ae9f23d104d7f7e3e0fee9079a25aa0a1e85870752f28bbf98bb165ca952f3724bbb934ee525d74d473cedef2280d2e842e8e7fa825eafe029e24c538da5d1471e89e925c05db2a1e25df99fda5562a979f0cd3ee5150909ffa3f7)
(pk 8 37 0x3b609ba0dc4ed35aeb597e8da1cf37edc4edbb4cc1bf594dbc22d1deadb38cf92319263299b4ed78ee0f1924777ee7bbf8fe5bfba12b48cb610a79ffbcc319aa9d6f705b5e92ad13088d74887ee885b675fcc9c053073e194144edfa3167fcf5ca7bb6da7970da2b7e6ca7f538bb25d68ee0b0911e58a3bd5de77a12dba81e7254e2a0ce9b282ab6d9e2f9b2cb7337e41661455d1d56475db2de2527add05da9713691b))
(br 181
(pk 9 28 0x6a4532b36fc2453c93c82cfc5a39547709d25fc6a6ab20a0f017b47a112613fa9946bbf0d54f8609a4e2b8a09d4efdb0ccaf9bf2ba1f28c5c5bb5127cf7a75bb67c53858a7350330ffd0c6ce8b248d647ade80dfe0b2d8c355a48c33e7bebad3b7e4f094316d660bef30c2dbbdff6c5905769545b4893c65ea68efe57acce32eb6c6c539953eff6fc5b6d9f8be67cc2c32b5ef6bc77751760a6da12e9e25517c65da11a15381692460f02cde29c25361cf0e85c0309745af13fb453ae80a8b761dcda7a8a70782e16db9766e9c5ba9cc76a05a17fa18a734e5dec079db2ed1d0c6c29d152e36bbda7437faec4fa7f7e85ce6defa44169707a6c4f2511e5975150997165b9dc25db0defc4313239f0c96e853ef99e56ff70c80b53a32ee48d427029ab7ea700a97edef1f774fa38d3beecb89a125c4e250c2709da94e3ffb80bf34eba846867b09d4e7905f59689d6cec75d39be253082d76d5f75173e4e89c1a724980d0dea0ab3190d909ec169e232189be8a7cf2035d885aacc25f3c31a8d53f6442f2b7e9)
(br 83
(pk 0 0 0x0)
(br 73
(pk 4 10 0x14e6a429f05bf6b3018f59a65)
(br 187
(br 85
(pk 8 32 0xd25e6c56d21205452f351efe27108c914d192cb24e38cea9a3b74ff6c34fa19aff52293e1c1ddb4e089d22f5431e84919da5f019db4dff3b45c2b3217cc38a5b0b7d1ef57f147c927ed977165dba84602a9845a516488c944b6f8b65bdbf04dffbf8944e25bd164938eb9641f736f618f54d01a2db6d7a9c4953aec1f1d3a0bb649d7767f893b67cebc31cd95a1824ff5dece9d4f85cebf90ced98632438a3feec9c2b7fd0c4ab73a8ad144ed2036dbcb2da8db1115a2d053ef51d7fda49ef70d83d76410d955b76e28a3b3)
(pk 8 33 0x2728e0cb765e89c8cb91582ad11b4e30ea7417d7a538c9e4f9e9e5c32e8fbf14e51c513bb350e4e99da369f7a84eea190909f671596f65b510c1476fe4a9dfc76848974dde6a9f1595e1b7592674ed175995464eac26680a4eef59a9adbc050d1e4a184fcc3ca6f862365b1e0f094259c58796a92b3535fb32c50a7ff079853e9221462317b25fe8a4b1e98f7f8935eab3dcac8942e2b49237eb4fb612c480ca2fbad9c56614213ae6c5f28c948bd493da01b090bf5fb0bcb875fe5256ed789824520b59f4317a0f6d96f458e7927487543a601f8f55a7c78ff92e8d0cc1a2c054fbfdb3ba8d4fdc1b7bb014a7b334703e0873c64e37698ed257b7e8b69acc6fdc5b))
(pk 5 23 0x5a27724efda7cea91702cb09ea545b0cf68a9f566037a844160df29946542cd)))))))))))))
(br 127
(br 91
(br 114
(br 178
(br 175
(pk 7 27 0x19a96dea7ddc81577cdd3c53af50bb1f0dc96e8497b2272ec07fe4f8bb65ff73669cca32ff3d05c87cd2ca13b7fcb55dd3fdc63689c66be20b36e69d1b5567185c974ee9138f16b7690abc7a269f6f8b1ba7fb2bf2351a3f267fb5c36fca781a7727a26b28bdb02e35b63cdb5c5a7ed5478e97690adf946ab75d86d3adfaac84d6d7349dcd25a8b0dcf36bf27fa780313c1dbef)
(pk 9 28 0x358034bff6b8b43615389ad3e9e59d959a8074d63c6b9f36ecd651659e3e92599322c3c0f15699701e1796659b4924e20ed99a4e6681899ad3e019e40ab2a6a5d3ed3fb5138159b1e1e9fba6f2ec7c2a4700c81ff3c93e4d0033d07a0497b627102206cd2e4c0b4b8f4d6273ca893e13960fdab6ecfa97d09e1d0482bd35c16e3014f6fc90e77b71040ccc82b30bff8a23780c775b814997d6bce9566457898d015fe0f131589d4d3a26b59a7ddb753c46619e93512939c4f27364b3b911dfb08f2e3dff84e9a39099f825ff030b4772e86cf6321a6f1ad2eca63e16d9420c93bcf7ed3e1d0188f1663e3f0b02e16135abfe7a3d48e3767d161a336666825769605152053a369de3d6b3fd54efa686b9b7bc4d27769ae84430fb6731a5b785ad7870e65c646d099445cb716fee42d7061305098d058376c079664d2469bc4de5))
(br 136
(pk 8 34 0x7b9d72e4ff2b0298eb75904f4e0817472e5bcf9fe777fb5ca255535ea239ecf2bbe5cacc2e78ac942e638ee25c96dc77c1eb29fcd04d1939d41eed88e733fdbd25ecc25d7278ee52d39acfc35caf3b69d2e91079489e49a42569a9a1726b689de7a7c474b08e4616e5148d24d1adc960d6992492737cd3aa89fb7ed0fda3269e2934e4f79a73a497b1bc067a91c1ea96f42f2c078d09e36bef3c3a9d43aada45d76b4e4cb7a6b5e3d89ba8aa82b7cb21c4f1a2af6b4b5eca2dc35489abcdb5b9d15590556e0ddad793fbc13b72359b5e8449ea0726dfe7fa042e924fb346b4d9324938269b7686b34f6f1336b398faddea26ffc24f12eb4ff61f8c74627379eaffbe96613b669b1f591389bb74fa92fa6bc65d37c6b6bab5)
(br 164
(pk 8 24 0x1ba71a7dea934959ac3a89ef33ad023b9de64a292bf27adc2d3de3c0f638d625db19a5cf2d77d3ea452c7149f8ad8f35a8f489e5a7fb20b6c25213db1eaf31cf8c560ee90313648e3c4a1714fecef0bb1e9123db158caa803070b4f54603b248e58953e1709007a4a865ede1af8d6e09751d48c775b8375534a04912aed853a76938efad46f46b12a465c632bbeb99747a79ef3204121ea68c08e8276c6b3e2bc5da6c78ac4a8b4b00765bf6bcea1a3d3d43c3fc7c8c77ddecb3784a31da5053e730b92c6ab736f25a8f1f98e06578aa91c78d48cac01b5125343c6b4f154253eb71dcc7258ff7e15129e9fbdbff1a54d0ad0885adea547245c39642efda0e3cd70b74a3199de3323ff0aed9a5a91c755bb5caad7b7a32d22de5)
(br 174
(pk 5 15 0x1758e1d1b5229d45bbdda496521416586daf15)
(br 108
(pk 8 29 0x2eb49c181d2499bed2e044e5148bfd6e41e552b0ac5c815df1ad9a2c352b9f2efe763744dc92d327d4bcf019edf59c1e6923b6c91ab45a59af334ac05b2ab0ac5dae497c615cf9544745e3e0399baed7aef84dd16ab537756fc5f4a8847e1d076da9a6fc0da6355d3fd025575acd3eab5372a53cb6cba276f82948e519705cf051abd9fe9635924a25dbedfb5e36a2c54f40d2a522702bdbcf6929e5f54ddd6071f8747acecb6b74471c1d99746f09baef9277e77afadf1b407d28b1b06fd36bcd67456a902f57ec9b6fcf6515f55613352a550a879276c03151bc4c9c5d23925b7178f19d9289cd6924b4f98eed1e84bb64fe5)
(pk 8 30 0x1c61d43bab6c4ce88d46b5e29df924942b638f6df2ae743cc1c69a1c0a9111ce8b5e26d58f1b7685a9663e849287669ec0af6f38f4a48a644e2662b2493a9a0f28867b62e9500d5f48bfc4e3683db6d7b1caf0b62c7fa496aa9330789c339f28a2cd3961992a9a2684aaf1546779193248547edbd7d2bc4d163a36ff6ff49171dea4f419939de571e276eda45a2a4647b23362d73094bd19ffb4c1aef66c93bdb7fb3fc35a78f2ed2c3e392496df963fc8e17f51ada6db1f98e2ac9529e598fdb392db6511989cea928b0bafa3d31cb31e932a8da1b63d6ed22de5))))))
(br 112
(br 117
(pk 8 25 0x145af24cc16cd5341e7b7ccf2b335e0925760bd338c47357f8a3fb1ec9a699fb94eb03dd33b6b4eef3d12daca32a3558f46d102885af0ed56f983daeeb774fc9903dec46ff0cf2e9976122bf28d7e51a325b7bcd3be9a68cb6d9a99fb3f266d3984776596e2416d76982e84b6bd866cb0549145292d713a2df5ca579ca6b078d568f6d7b31afca82367edd6844738cfe5a2cd24b514473cc0b0f61f15ae326a92f52129ad3a30d199c67f72b6dbd131d)
(br 99
(pk 9 28 0x3c465291bf7ffe75b8c3ab20edb876450dc1d8d522a8a1d11c4e42d387637a9d5b683b2b8de29ffb32db2eb6b7c3a3f4f80d15a72bc3b1bcb72395dd61609c4b0817ae2bacdae650e8766111c0b37ebe0a74031bdac3f6dba23068cbdd209b6edede81afa462943a3f0ab048657493599406276d85295c36beefc8a55424fa327c4dc3fb36b84faf5222b799bccc30646d79be9a01d58a203236fceb2dd8454a2b39f0e98f308ccded9cfcbacc8b20646123f41973f8062a17a65b46f28837c5df81d5a578ededb214e8fc8e4536fb301c03db36c2c84a2d76f32c82da84cd42567a61093b5d969205b50ead10d9255d19af560dfbf1a5f27dbf27d2596d9ca2d79849a2c9657866ccae28c56b8a237a74fe549d7fb5e6b1ae988d0da26bc2b575b42b6ce204aaed0938ff2a461d9c6174e91c1f9993fa6ff5221b7037381d79bfeb35c7606eeb595b9877a2991c3a05a5c7eff1519ace9c137f566d)
(pk 9 33 0x69ec56369dd14a7917c7b23336d8df566a070e90a0a28ed243ae511c8c1dd9aec6bd6a6b4c61ab0472db15effc61db05bf99d0eedf0b41c824c2d5781abec503d7c8a07759a6668469bdd6db81d421afe1681d05a6d79c19be4275aaf7e7bd70528685af61691c7b16a37cc7b3356a76dc1af8c2d5510b7c217bd31eebe053f99a7738c2e745af6b859562f9e2e55f40e821d2114a378da05969ed940ec129a289909fc8d5f03b0d17b16b6c854dcd426e410763d76af9be3b9fd6e4e3b685c75bda4bdf4889e99955a745af6bd92186c412a94a3fca530a75aea642d7869c6ae0386de0eaeab15c6db69446de346bf5d9956b6aa89d0d53516cf755665dfc5074c7bad5fe6cf9b016571f7ba0ed8f2b1c186dbfbe9ae5710f1e9631faf4dcb6954abc7b5ef61b5bf2b9578f69d68ab7b1b4aa60dca97130ea75bf038c18db701daf6f9914b6daf3c9fdfe2944da6168e8be3699487a7)))
(br 110
(br 102
(pk 8 26 0x2b984690c97e4de0bdf11d145ca05160dff6d9a66a616d88e8a35870b21f95661672eed8752410b7b4773cc32edb0eb3336df8a86c6e31ccd95c34c36e4b30584fcc82872b21c1a17a39f314e9b47789da5780da4f9bc40f2d11c4ced463cdca3a0595c0e23a28efde1bf2ee4dd5f1e60759b4cba15e8e05efcf17299063a1c370e81dda6fedcb2da70463fdd04d990c3b98ed44112cd8ac65a39e6c6a5119a061ab6b2e2836ae98328ece7f9df0aabd0eef1736a332bf4c466f315522e91ccd02ca56981dea7f2d34f9436914cb944a331dcf65d28f57698ad04f114968fff3b3eb)
(br 117
(pk 7 16 0x2eabacca599935e73bf7e0c51d482c329e78b4e48f78ac1c8b9d96894a6d8eb8a24b3460b3ad48248cef8ae8a1ba89a65a2db7547211c5b6a945146451c5612cef484f07417b05de79771596c78ad4d11b08b41666b48e4f6db6a233c74ec96447f8341335ab6c8b760fdfe2e7a2d15f3279df3eebdb4d9d88ee509ed)
(br 108
(pk 8 27 0x3d4d6d3258f33c4813083c915275df46de262b153c4c240be335cfba0edd2454d8f2fb6d1ad4437a3738dda0f7f94cae788fdaed796dc7b7ec74597d259ac17258fd2ec763da6167b7b7e4b1df1f94c0e9e1c2a2542a8bb6c511a2ca6ff05a29748e039bf31cafd65315b5e8b6bf3e37b783baf6637e47d65b4a8beef0e9d66f0aa78d04e526a358b65da23acdaf7b15c17ca0182c4d68a2995c9b807ae5d02de22a2696d369aea4277b72e9)
(pk 9 32 0xf72454892cd3e5f68c2df3eeb5204d39be6a566bc544e8b45638a55c771be3fc7ae6bdb93b474d38afdbec85b5af78acdbd8f1285d14ba551e2d7e911ebf1837f0e9ede6f894fed7b1fae638ee57437dded0bbcf1e6cfe6be998eaf85cf5db79b6bd6e48ab2e89a6d7b0631cb4f8d042bf6f060f1fed57d146d0d3d984ae638b50448eecd9af0b0d3d71686e3e2a5c85c8c24f728b2becd95f437cd9a7745f7477f7e16d6ded3af0703f290b57c776ba73c46cb176bc03d9c0b8b08f8f29bb44fbcbd3c835073bec27c663f147fb6c8d16d9c72fdc9ba1d63c33d7e9c25071a76eb7c34f6fd736dfc8acb12fbe187eea042ce161357b237c2aaabea297a3cda73cc263b5e24371de8d6d11d04ba7f5db5e076fd3c4f35dc67b16b4c3ba3964b396af0ae0e7c62b0945b334c390de867f27afa3680f8f593a26fc7443465da92eccc1615d3ef246da6bab9740b2795f5e292d2bc1df82573798dad315b671287467662bcd7dbcf7d641e5))))
(br 117
(br 108
(pk 7 18 0x2ea7c911c2b7b7facdae14a8c0f66923f0affc2947ef54f6db1c921cc4ef551c7b95bf03af6929b334d3fca45a84a6a1663cff7beb0ee91c9f27728f37ab6e283a17452fa4ee138dfedfbd479b4db64dacdca4d0fda43f46359f2dd3e4a5bf284d1660ccafc92cf301c2cb73d13e25fcb832da26e6bab38e67c47992d6e6b53394969e24b507e9a9)
(br 102
(pk 9 24 0x167e6ae568e8a2949e2e5ca275905b6c5a05bf226ff53041fbadde0b27a92bf76afacbbccc9e1d31c5704f10fc9ca220a9db3fe49fe47394a5f98d2e53b91aac24239693cba337daa6aef3429476f07a9a294e23ccb6f2fcd5c3646e16b4fe6cd0e91b85a5ecee5a3666dd61a522d823e0c6c8ccc1b1ee8707049bfba168af470f5830760a36ccd74e688a2522d33133830d84ecda398302c6e292ef29645306be20a91ca79c9b91b89d44de64f0dbc4726e826b02b954ab85d28e726fded33b902a7d11c4c8c72529c2d37b6687226d3ee12eac15212a29aacc8e76bf6239693ecd35465df159af6c8ddfe7e3c4ba7b02a49febb2ec10ee7cd96b6c27f22095c6e5674f5e65914b082f4c2d0f383ca79bd7e591aa311938f725c9b89e7e66ff8d6528f7f37edb645e56989d1e452882dda6a453f69e0b0a3aeb4aad499ad246f67a91c350b8dcfc88e0b3b9fb0fc26ec56ebb30dbf48cd5a1d11c6def6ed7086619a9822920db4f6c19047e5296d6d8b557fb699da52ba1ddb6290fe56197)
(pk 8 30 0xb64b853e0b09879362bd9bfc1bca2711cd4295dde14fff5b7b5aa48c74645ab22968de657eed57ca16fcc1614adbc61be8dbc1d6672fe4af0f319879d7caf38cfe05590386c1bab93ee53b9ea266ab33dc9182d3e975d513ddc95efc9f8e895d76d7accaf6592cba2e968ee5dd584ddf9eb175fe71815dd066e555e9c254fd752306118fd3c6caf598b40aab391dd183ed7b0fc8c755ad32ee0976ab5b4d7466bab9947741058b5a7de3b7e9)))
(br 125
(pk 6 25 0xd38bb1304728b09e4bbdd63f728ef6e71b4e9d558e1529d558d8afc81c2e2b30b5cfe0b)
(br 95
(pk 0 0 0x0)
(br 118
(pk 8 32 0x4f8664f68e6aae60dbf591c89e772bd5a19f5a08ca3b07633ef347433ac6cd1ddd01ddf4d072a41e4605039e4cbc2411d0f1ef25c6ff7b7e378d8e15237a2ff9e5653e3f236588eb335f52686676f1bcf151f9a37c3bbe99aef66c0e01d5ead570afde1b83bd1c7799abe3906e071a1e6c0df7ff9be5e83c7e6b51e1a97334c714a0dcccfdca7f5904a6a6afa60cd6368fcee8cd1b8391a36570509767e785705ab10c3072e1b31e099b57caf68e331d2095c9eba0ee76dc1bd3156eb1349e971fa0c53f183ccacd1144ead68a0ab9c6d30ef28aeef1dc3609b8eda61d69c57abd207704cd1a0ed3c0c9bf588755f9c61d55ab465ef17674cd1370774b4dafed)
(br 190
(pk 0 0 0x0)
(br 90
(pk 7 30 0x124adbf567259f949db4f8fc658b36f1e15d98c721ff9a5bab44e1ad3c42732be33479d0bbc3d6491483ab84ce27c56d56a7cca92bdde51c19bfae3b790dafda75df4c8e41d1aef1dda709)
(pk 9 39 0xd7657e44e35c798ed7a1a28fdbabdd459dad735fbcad6606789de03fe548dd63d44fc87f07e15b4da5a23ee83ad1436bc143b5a8156d63c97c3b61a9be8a52df8cb8fe1d1c63f48fc1e46db450a53fc575daf3753e51079b60fb44a784d34b0b34e2946d1ee476233b74eb98ed1d5409bf692eca2401b281cfe63b4e259576c4ed74f3494df4330cf48da7f3901d8e5da9b68e6fe5d689d1550dba4659f25814a5aed7ce84301566d30ecdf6a9dd76bc0e4feb0dfeb81c9ea58f1a01da7499d5a24f06a0eeb27bb7b937e134df4e1ed00dbe1aada64e10776b4c66beb4eeb5217f6cafada3452e32fa3a0dc52ae8d2ad2e96d9d5ee9906eff7681c72295de1d0db72dc3dcfe56e1d1b4ffaff7c10ba7c624be3d1d66b7e148a29c36d27b6dda10df1f788ebe869bcb70de6378da295a9a38df14ff6f9a5dea4d1e49909d3c6fc15716e56adbc2a6e32b7c6aa7ba7ff345664befc36e99daba21e90a5051a8d34c5d69a93fafa3f9b4a60db6b1c69639beb36d9d1759c1b7ebe86eb89b01e3cb455c03e9ada4f2b9bcc8e5046c7a9b53a0ef5cc73b8d26794af))))))))))
(br 99
(br 140
(br 178
(pk 9 30 0xabff2b8e5d6ed70cf93c85623b8cacc0dff1ba4eec2b6fd082213ff8b31f6b859fe63f3ed4711830e934eb34227b359f1058f625eacb970c4e4f6b552e36c39fbb6d67773dc0accd47e5e61766ae6075d499f128959f2c165b43a0b433fdc426a61fcfa3aef52e1ae143c12ec7e5a02c4906cc59ddc3bb50a3ac492e5a0975cf9eaba9d1d50c97bb6a3586c586bbb0580d16b33aa12e7641dd3e1b766aed2127ff9fe4fb5f92c27f67f88a2c832e6bb8327ecb57e63e6d13447e6b2625a7d2e2dcb521670a1105ef49dff4f8f142cfa259789635b881885088fecd0fae6bf6864a64f215d92d1697389310e3370a7d01d9bd90443d75d10e5904d50ecd7f93e9fdb48e3675aa715917c2261076562797b7e8542baafcb5caf0d81b12ea41018beac75318720849ab3b59758eeed9f17784262faa85e2f89ac909913edf992d27)
(br 166
(br 136
(pk 8 27 0x349befba1d569a70734a5bad6e7a9dcc082f77c27b9994ae09d09ee1c2f5d09c06379f6656b18cf8c46c5d1741c6d4b9ed0fc29d08e7c697d192e87f662f0ccfa744223274fa1b06018061ce9598fd6d429fedc35c3ae10fa972cb5df0b94dda2f3624273796f3e091a9d70c11ac136d09c06a6a74d7af049f87ea4164fab518fdd6dcdd43f20976dcb97686d5ae16bd961aaf9be1705816a424772d)
(pk 9 28 0x6e93b6727d38a6d6198d9f76dc3a20df94b8bbac810b5a5ea56231a0b86b5c8126cb14909729d358ac34812541179a7213f367622375094fa1c7e5485dd65d1f8ae7c908914d884fa41bae6b89f84fc9680f0e3b80eebed4b209b399ff0cdd396bfcea0ddaf1ddda8240a7cc48554cb14b58ac6fdacfc3f00dac9577c91b99a48df97dd2b84ab45c1fb5b0641ff1ea8da75c462e81b1109dc464282d2aa0b894ba647f99290fbc205c1d969105d54244ad79685897762317874362535b488c91d3fdd1f88c5c46812b8a613a0dd4d7195aedd3ecd3bd59f0baa8c9d3ee043a2f05dc49f6b34bec9fa68fcd3cb96d2340be25c904641babe1d81c3629bd53aa8f5349fff2e47ff9106d9edc2f12a9badcae4297204cdb81255faef93e0e2bfe4361d9d4ac2b4b0c86f1f40e577e5c3d625c2e8cba167595f75768901c5d0d99b57edc7769d229f01da7752b8ebf9bb05dbd234b8bbe78cdc08e49b174d3e905a909c839d2e67e2ed6711d35b6358bd3e4da5c3a5705819a7fba35bac4b143))
(br 151
(pk 7 23 0x1acbc2d095caf598673e4fdda74a6ff15cd764b24b30aecaf0edbf57da71305ba846ea3a93eb96e5bb0d58a69f7f36c5eff20d93067f3085cf412dd8d887b4bb29a78170b7f95d3eaa14d0b7eb37f82dae3d35a7cc82e9938d66bb15b7d97c22a9ff6d7690a5c60d19c65110c893f9a12930ef65561eed93eba217f93a8f3a93c9f139ac7aa60b43)
(br 160
(pk 6 21 0xeb3f422d1dd3a438d0964547916a62f12ed792d8fb7e5775a1120957aac3f4169dbf4580c4d563b95c573e2117b4e123b95c6588a7561c6c2d5514c25d5c21794eec5aa569fff)
(pk 9 33 0x532090938902ffb4eb34224f2b988a6d60b09c8cda3a94cf4aa09890bc8ad56bac87ecd6842c17757d11329e59b777c464b1b5ef93de794c7a43b98b413762788d89055784fda0b849549fb0956ae9279adc20b3aaaffc5237ffd76123e2ea7f3592e7c171ac4e35cf8dfe1522d3ab6705c288d6424b57490d3a4b358982d044ea3dfe7e70bfd732bdf97be2659256d9fc4f0b8b14cacd79050cae7b38c365d257cbbccc0a1c35e79184e775b9fb9d751e37d0f3e4fa589f251d077d45ae135d3c25620eba9761d51ee116bd49e753d1c4032bbbe2f367ab08d6969f416fce1d705c2c536e2d3d11e8c38972c12cf8ee4fa1b673abf720b210e8c2252710c4a2e294b7a93d0215861759f311090d8377983af449e20cfa1d16d7efc4be10d10eedfe10d3c0efac10d31a947521bb5fe8c5a24bc4889cf96e27d067d54337e97424b6ce216125dd10feb38835bbe327cac946bcffe5a7119cc521bab753a54c1a7a0d9181d3c03a127c58a76c2d128599)))))
(br 112
(br 122
(br 90
(pk 7 24 0x124f94ec134f8f24dc529e27f7ccd33f6a4cd6d11c826f2342df55a22c15b50a1723018a6a5478fd59f105cd8be4ffe28e0d838077fb7e7f11dc4ffb725238c13e768adaca45d70544afa17af8bb82cd6fd2ea6e035345f35abe66c03ad6b9b795a4c47db)
(br 118
(pk 8 28 0x9f13369f251451980ca4aef9a4c1107ada8d4dfa3c6fdb4e0c83fd509b813d66f8d125f6c4fb7e9b93e51ccdabe05f04a2cd1477cd5b8f994651d19ada0e8184df16d9d6a48ccdb061bed393235b524de3888e266b1fa48bc3f2175a15be0da96d86f57da99b270747c5a8458f4291b6c669d293365749df8414fa9b3b4bacab4221b40b1e593e2dd075bf1f9816cee88760ef58a4e64b3f2df336af8a4224f97b1e1370b9e66c366fc881b9a80c7e66c5325be2c78e6d66894e9c97f7c973d07)
(br 153
(pk 8 22 0x1836fc9857fc369b7023f5975b5593e239bdf4889b120b82cd0067f299e25444112698f1cd82f7e6f3569bc2aa6cc226b347337c7e0b08cf8c25529b677be91d706cbaa2eff6ce398fd187a8471e032aa21f157c812984b54b1025f49bf64f8180e8c7e12cdadf8e9790496334969b6aff926bbac138f9be57d754df1cdefff909688b8242e227447fb51ccdfdf824fc7ab24344eb46a463c9827fcde6b680c8d2e150b31f9f493d)
(pk 9 27 0x758de136fa418dafbab453a1d2b8c2926a2aff2fb1406570d18220bfc5c34481214538a75ef8f4a45f47e24094b2877ac664bce9d7b61a2522f198de6a8a7137a3b69df306f8f9b63454dc9d1d3e3044882555a034ba74668a4e4ec9df869da8fc489d126f97a14126fff9c41a2ca3d158d46ca73e5f4c86f8661d0e6df919b7cc7c373e2f9388da25f38206efe211d8c886be29151b50aaf8764db28fef8cd3ba2ad2baa97d63c1c926bae151a9be9111c0d5a4fdf4531701d7d213063a0a81e68061ddb19840b52585d2edb1fa2b1e4e13c9288360ab7c36be9ac11bf3a5f4de2423c2806ace7361d0594791c36925e1f9b6da3e4357cd1e1d076dab55b603b6dbeff0af3e3e4a38499b5f40ee9cda1a25557c7cd376d877f740ccdeff088bc0e83d735c2e8460cf40960e5cff5d54904fe45577c731ead5dfa3))))
(br 178
(br 174
(pk 8 23 0x16d05c095e9d3bcd661cc0b4bff3812692224b0b0e89abe57198564b3f534d60daacb67131031040c30c13f950d3589cb8c79325b81198d682710317007feeb5b95eab0ea7d15a73cf17a85e7c17c0f2c33b4f9c6b3bfcd53e8761d031e85cbc571c67ea952eb4455969d368552e130e84c17eb055ab692d3e622f3332b866f6de8da6b43a8905fe2f9fc56b5466c7c7e32e1d8e39a736211b4af0ecf6ae7934c4cd3755cf3589bd45f4fa8b2c9c0b2999b7320931bb3eb54d6154c4f7a725c76651b4b76b6a1349c6a5ea451058be4139b7e170be4cca4103359d662845cc9c7afd998754d29db)
(pk 9 28 0x4106daacd761d97dafb5ca64e8de13742db9a72fa552baec52aa5828309e1cb759b1ef61a1ba06847f80ecc54fc54d2a89f6c4f97a5d7d0a52a37a14c1aa53d88e330d1d0443f9728ae6c787e01d9370b25ce6d7363d169f6082bbf92018fda81dd716c17b65aafe01c292c3dd937270ff0548ff1380c55acf806f6f6d6fcf4b69ab58afabc36eb195077617eb4afcbbab1b53f66408acd61d29adc0ed4b54582ddd9e8a42c032fb1e3c190bfd3e6a546b36816ff1f91c037a8f4a6117be9f46d04f74e25e088cd7f9f8f41607b385f1e9ac11292f511a94908fe14ab20d8f5d9ac5b2135db18f822988c92da974594947c9270fd77d4d458da2714a14073f641129cbfba5da5c568b0812edf2dfa9a6fff20ed89c2044e7cbac7375f419557d1b53e9fc378ea5c7e1fceb2ca8d75f47ee042e1d92d0a7e21d16cfe6f0d8d36d0a274395d4d6bab46d49513fd0a3f6b2750e1728a14ff653fc0c8bdbab2fa5720b29763f6d9fd9756a498a8e5f35388d5d10db6c3a2db1))
(br 136
(br 153
(pk 7 27 0x144452e7d525caa9a6b0dadacb4f9a8917f1cba9b25fb1c0851129b7593199ac360738bdf59f524b289a14d672cc7daa905e22f6378532f036682642d45e522e15091e9a92c2c17c1493527c2c6a522f1bd252d6aa5cfc48cf8133e366e8f596035b93ebd90aa5462932d4c731bd9a9725e4bdf5692644260e2942350b18a3d7)
(pk 9 26 0x1d6420cd088ead7595df27dd1b3eeb28547f05ae4f918843682524ed711dc638ccd8f9469265359fdf180d897c9555f215b837ae09b507299799ac7ca0cbd473eea0ce93e5e099b79ec484cdbd447a37a488ccc554d11eb84e74514e8189b57c13372922a27595348da72f04b8c7066f8d8a64714d6b3e4ed6ebc1fdf26b51e714e8a528abe66c6f5b893eeb281c36d71a37c4c345255a964fb6a47eeb3c46f5681c071a09d3a1cca7b1b547a149dd75df3586d9f148afa835ae8cfd8fc8d5a9f331dbc0ed386d2413123f19a4ad58241272fab06f4ce0abe9d0ec6f569edd6461d7c92cb45945eb76bb0609d04a8f50e49db6b98f0b0aff3436ce90e7e850ac162e139232ea4122a9556b5ee61394cf856715cd8f42a1d272ca94a53e3412cb461e99a17158f45f65b3b7ec8c482d0ad753406bbeb9a7cb3947ab406fdb7a13bec031b925f6c93ae8201ce8edea4d6d47dd2f15f94c8f6d))
(br 164
(pk 9 30 0xf56e8fd9a375ac486b4e8903233d47ebbe076bf45ac80f3aa275aebe4fa893bb6ff32c0c7afda9a7f97c4ac9aeb2f067d8276cfba512b04d1e2bc75463eaa97358372c640eeb6bb1e731eca2b2095795f82940cfcd700c7d3f9e26520467555f035526d4df537a59d3e6218f88b2e0a8f146a3a9a7e2088e827d6fa3685ce08904b5a93d47a3962b7360e9965f4654fd8bed719aef81da609a0697204ab8f5347e6b77982a259aff63cfb6984459ee60987158358a1453b6154722ad1a691779b5e3f42e3d6e6b2585c8d3ecb7ec2bea5940949782f2cc1033365c4da5ca99a813ec17a39f70209cb0aed83f122a3ecc56e133ecb2fb6440978aa8d49225500d2263ea44918afc973215f8392e8125cb39892dd6d73999b5a569055496d314cf9ea5e306c403eb176a0adf7436ff8dcf00f6c1d7ca7cab356e4b15f83a8c036a47)
(br 192
(pk 8 30 0x3580cff0bc4caebdd17d4d35f5a719f0e89b3f0bb557c15b7f3b04ca66b294bb53fc3a114eb7a261a6b9f2a6bd0a2c01bd75f967a9ac5434662ce42cb7fdb8576cd7924f937fef53138959e481d7d0b80da9eca49f2f0765c4e2d85eae35b714d32e89d6841affa2c4ff7463de6667abfd222bf3f3d47aaa7968c6a5311cd6f7d2c2f353fc2ad52e1b413c4df3a3af16d7d0b86f5745a1413d7921799bd71e7ecd6a69075ef57f037236bc546f9925abe7a0cc4b6ea085fae40adda839b3c5bbfe2f0b8fdbd65a7ca8f426a603dd33ff6b88335faefe33ecb523fc99968e4820f5d6ed4df0d8d61c0e422d8f42f5f0fd24dd54a7b157f08d4c5e22f7f4c09ab978af34e663f52924b1e9f18a866d47837aa63faccb33bdfbb)
(pk 8 32 0x59abb7c84bc5f13893ec0e33876d39a78516e5b49d5c5e33b4e1d80d7d0eb5011ff135f044a42e9f179f8b36a470da3f42cb825671609c4b4f241f88899ad2e7b5b5274c3f37e1d9fd74b231bed75b4a940c4e1beaeb989c48af25b65ba32b3a24589f5e1bf6607ab0af03ab3ae68511d2d1641919aa486dafbb34dae9154a49bab9e269edbd3ece8944662b6fc5e034589d56857fb6c476bd778f1503a37d5da68b27df292c786f60d2cdea0c4b4086d1b3d90ad788e352a8b3e2cd291f91a7e5c7bb70da467f49150d8de3f27096529f2463403258bca2850e95491527c447088685766375184e6b1517c5ea623fe20d9f27cfca95bfae06cbfb65b42fc78545f67323f9a62f12af8ca7dbd232988c5f2497db02e96a43f5b953d13eaef5093529cb))))))
(br 84
(br 175
(pk 9 23 0x96b3dcd3a08c285c17c8a14104eb2462a87fdb665b084e642532fd52c4625ffaefa5dc0923767a32ec95c7e176d996c24b31f3d2e6f8944e63127858c1aec3dcb4b8b4117aaf3c555f02d089ca2916db590e4ea79fe1e6cbd089776822d1e9732de986c55b6da4ff3d23873f95c545d320318a185e846f4cdf30d8993eec176e1736e33665d9bdb75985b0b9f01ab3ff76f3c3e6ccf8cc7e264deec83314390c656e83a41b172c85e5cd2825a4e90b4988593ab72ecb7565da746766386ecbb2d8bdda42e585cae5da115e164327c7ac437167fc5b018c98977e78067a0b16acf6e289e0b3f85dda7a9fdaf1982d09c3b65c919058406f76862157150bc16467b3a22ac4433110fb67cdb9d08a22dbc7d3e2a6b3f97246570596cf5145146627b619b5b3454ae9f4eb4938909b431199acc31179ad08380b1304b3572ccda18aeb7e393da08cf8407314088da61b0e319d2298b876c54d35cc243e8aa090c46d321c890f6837c0e41a9ba7644cadc0787d215d08cb48ee9f157e75e2e8c7cb465dfeb7691abab14344b925d6e269d4f86d0c4327152bff917396d7ddb5)
(br 203
(br 116
(pk 7 20 0x1fe12156f7fecf487e5f151689a2103df97669fc1d90e6a2ed8a2c8a8acaf26cb90bff93b2cdf9bf4b09d92f231a4f96f6cece0dbbf3fcbe261d7f137d0477c648f6c7f904499b00cfc64ff15ae3b00715ae5b9d2cb6ced31df37e5e091db6d642cb319aecdf1f1a79ac5e5723191b)
(pk 9 31 0x3e9c4b65455995cbad78166b8f093792c77c07d328826ccb32d15cbcba15c9c5ab72f7c259625d795f489fec9048c5ad7acce3f982216a6904dfacc5a1d7aa27140193afe328916cc82409799832d47e35436584ac82d165c36be883a54de7ae32a28489c7ebaab54fb1bf8af9951af026fda6863be2f7c6258bc55ae6f30bd1aabf53711f6974df8e84faf04f021392ebe159711bfe9a15d34f420e995045a8ab33b81f19fcde33662f278e4a2cb0592e0b46228bc3a4f26cb965efc164624973be19071ad90bcb50a7dda346a4b1b473288ad4d0b9be5f41c5aa6e1ad793f495eab31e36083d74b8cc3a170db7ed454ede511ea280c5ad78369e07e10cda4395d219ae6f258f556258bcb4331b096593edc37e5eff4b30873ae5f4a50382672d40ddbc10cf6cca14aae30a6c2945e4e5b9a9c0ab93646d39b4d7452d873e6b709c2a13b57ce0a184e5c3c5bd55bf2030d93887053a6645871149c4f6c378da876d9953cdbb30f92ccde3927995da5d15658be28d0971564367c43178a86a315f122f2dbb))
(br 189
(pk 8 26 0x6ff4d66071388e35c75fe8c08c1256d827665d4bc54235d25bfe403975e3c25f4ee57aadda214f1a88f965910efc775b92c7acb4f90cd43504af690b0f96a36353d93cf96dd687cd996fa4ba1ca311a889cf70e15b85a63bb2c4e465a1bc96d2ad2bd563d0d93c860b234f8b4c2e1123503ac914684442032396f3e3d2897221a336ecc4308955684a9ecb0550c49b65b760165fff698f8c5f1589cfc548d7632db10f14bb2a9e06efc9e848b6447965b)
(pk 8 28 0x9f0e127fe3c1da58d5ecdf1506c1c2b765d8ab28347e1625efc33574f811bb03c106abcbbab06cba5f0be07432ecb5f3059c61a2eb89893cde61b92aa68e315e092c349b2f1bcc9827ff3683b478544c25ac2a7e12cbe1463cbdfe820e1ae5e06d44bdd9985e05ff85c56c7a14d46609c96ecba572591cc7c471a93a9a412a358e86b8a23b889ed85a3f178cd18db018f92728f262a7ccbc4b5e25d34e8a5c2fd722e3db3a156427465f59a10cd56579d1bf2593b2ed42211b5271197c813842c6a563d04ed5fe1a3d1582dafc798459d2423d8a13a5e1ad67cc7a282cc52e4b1eed81b8f2d1a8adc3660dbfe2f59b6c4d3e2b0ad18fca84da115b1e270da799))))
(br 77
(br 196
(pk 9 28 0x1aaefcd483204e0c364da5c26e6fcf3635bdd32f7c41b4e2af7c5657c798f15859dacd8aa24434f1556d1d9da35af0cbee9a6aad7acc353e460b21ce62190697496d91a29026f8682daeb8176f8a94be69f1ac03292e5a72f6685c3a856db50884968af964fd59562b81fb6ecd3690ec36bb6be0859918ea8e676951f4dfdb91576ccd8175f073df993b464be37cef95f7be552d1be24451f74e07dd3954ae2f84b5da82f819b7217bf41c7f5e2295c3994cce3e2e78df4120afba477cd3da17d557616ebc12660efc11137e9e3b1075e2d4b9fecd87317f489f765763ced178882f2d5d02c5ed38ef97518f3e0aecd48c985216cb0ba5d916d4d9a75cd72f4ba142aa48aedfdc95f4b0de64ba8612edab4505ae66cdf59b2c2e0e841901b6dea5a3302f076bcb466be9aff311b7c0382455351c32d765efc03239f46ab29b0e69e5954b2e6b9190b2ec21480ea3cf9f74cdd7296bc59cbacb094fa16262ca792e6a2d326bc515b2d5669dae4fed0afdaf07092c81d2e4c1f67cd7611be7acd8a424ff16c537d3e4565b08c3248364441be6f1f596dfaac4fd70d1e93e0b309dacd8396d658b9ff7649129667)
(br 117
(pk 6 19 0x34dac1b8f52c47ae05969a62d3b9f3ab19c0dcb69f2293c6c4f25dd9783383b5edea4a2c11849766a44ded8b6c53688ead)
(br 189
(pk 9 23 0x72d41125f4d0864de84f6854d6a2aa95aa19b32a214f1091d161499904747a1c97f6c5513648976b3e69a30d6aafd80f0564b442109a6d447157e6ba32789a48ac4d1cdee88c5f48a55c0935a15951ed33504d988e92279306b9bd095526e130326e9a08cf8967a6bab9effc2d0b748d88c325743ad104b25ab3192e91a13ff49a53c726b0e85297d3eed0d8d068482a86dab365a49195eec714159209337e5f6986a8b7f8ffc521b7d967496d65876ec7d848fb6b665905848ab4c067d8b4f611a697f8c2f951284949674aec52c2fda306c248c22bb927f87a8c0301ebed42b4d159fe6a4653b61dc6c33bb11a797724d793c49ae16f0667132ab365948689a57453fc556626d33fc1348d85597763eda69e59bfda666ad104ab884c8e191982cdf137ecaed34611c1ba28a8b4f74d04d1437156b0aa29ad6623d21c931d0ee527105bfd566fb7ea69ac8c36ad1593f6c76f00c163be93ed965714a4f153fac8689a7f8e5369259edab4be5b)
(pk 9 32 0x689df55bdf16ae61db5c659624f75542d14431df4f208b455ea8aac221fe40be3e8a0b412d9a7f313c1b999f316cf566691ddaeed0ec3bf04682685043b96be63345b21df16c2d890ec34ba4605968c886c9eaaccbcd3240d154bc4a7c2fb32ca30abf2ce9a48f40d15a27f80c3bd36baa9d143109685a9d27b6c8514cb06308d38bd8342d2307dafc93d560e190cdae7f06e078209dfaccaa923d5593f5e0399d56fd0ab8ce350b4c9fcc257451dcdb2d86848d8342fd78766fbb4d621d325824f524775586c130bd84ce0e5701c66554b990bcd78b5acda1788555ae077dd7e4ae33530f8e0b5c770d92ce88c95d565b9dfa19660b10b7f14a8e53592f6996c16eda2f7dd19a7d7c5cdf45eaa2916da216e6dd13447aaf9ff917f225a2ab96dd7936659331f922c97b4da6d10d1044b97fa7d0c19c5b3bb))))
(br 56
(br 166
(pk 8 29 0xb45a6575c0abe294e160ce1b69da3e8c6fa69df8da4096e6639123aed3c39a776a190e7721fe6450ba1d27f27b04ab30e0e3750e36b7e1dfb46d99b4e9f5ee990ee161dff2196f9edf31883a0cbddd78b307573f3040edda8137da7bb076ed1bec4481d8ee62597f31f8a59cb20b097550f4e408956e7b6bcd27b69868910d5f5b95d66d78e6c7d967f3083a1048980e2ba4c26ba30bc9c3bf14b703fe42ad72d0ef59c919f00d3e8a2f138aa0f680fa6593267)
(br 178
(pk 7 18 0xd1c8b6216deecc46486ed068b9160b4f1fcb9eba11ea4d1f9b437a1bdbb4e432176836c9985ae0c0b1eb585b413f722d86bf26b2795da7bb0ce77218c976b343fe5d906ad3e7f3d95dc227218b642ed3749e24b72e8ccfe3b90c645b213127976d6121e8b42dae4127b61682e7a9f406f3c240b3f2f)
(pk 9 27 0x1ae8da6d7ebbe03459028421d24e6982d78c234ff139adbf41871ae87f91f94f490d1f9d3b74b10d9842832d2f767c4b594fabc4bab05e4eb75672b3fe0c2e78b5043eacc5ddfa7cce2bcfe592ce995d569e5b04c0d59fd406fd92cbcda151645b58d62ff3ec9fc2f235bddf00d5c7a8ce8d844bab1bdd730969ea7aad5b2f44553e3124477d746b874f85e5b0b1362d25aad04b54ce9f3fe99a7272c2e8ceb34b37a92b27b69c1a9f96659dd561eedd8460e7cb72d2b89e5b2a382f964f7095db6df4890cf457349655e9e599f34a043e89ef5440fdd2b3fe4337e6be05efba4a967a5cd0c4b20c86832265c91774e21edaceec2f750f6eaf09bb4b7ed7b85243b02dbe627f16e275d1fbe641b4cdf0ed3c4fd38c7b449706ae4f89eecdb0593d24e33061a3969a7d965b2dd0c611af6d732321a1121ba2d92f49f1bf23395cd7bd93cd35d6d99)))
(br 196
(pk 7 19 0x20a10b6b9fa293aaf558df1b34a7916ecbea18bec16baec4e4db6ccc21398b49f3f4e9836b99349ea7f0e274fc66ff3696a90b1107d466ae26590ba06b26589bea7a895aa605f20905bfd023d007fe264a01a78d53a3d59bbe0bacc504a890e2ea113ccaac348d76a65e0cdebae21daaff09658361caf55aed07842e53ec48676c38b5febbd3)
(br 224
(pk 7 18 0x2097da2d21b3f8c837af2b85e6d69968b1209993cd32d98f8b64b21dd85b699044f1bd2213069f0197841b7cc8b9cfdddb432412df088d3e4f14cb96a4b7f84e48a9af699ead92893f146a17ae7fa29fe8a5edb3fc99152cbb31696a69278a3731734894927)
(br 210
(pk 7 17 0x5b5ba57d668a451bd722e932eece135dc2d30576cb1fe684c969e1f90d6497ef96d123528a28588ba4f53f3dfa94f7c7ffb22bfdef930b63f26ca69e0b3f68a7a9fd7c598d1fb0616cc46af5424164319e1c7c2e58564864fd332c249cf9db05bf27b5e2d34f5c9f510488da8dacc0b3b67e28ed63c26692c4f5332f88788daab13cb642870b8b4ffa49b1327)
(br 28
(pk 8 24 0x27d7cdfb5154f84be61f4af81a73c4f3e56d4e8dac19c20355bfc647637eae789995f59d33d609c2ff05ac89bb65b5966105ac876327a4fdd885764fb14334dfe8a0b69e325d7bfc22f22a19ad4a4159c913daf15038dcf5cc2596db13eed249c16c67a8e9d0d19310bcda35333e6842b8cf7633356fc423b2ecb7044233e99f921d70b6368ce3f6bc6621efc85064594c545ce9a78f54f89af08842c578b6ab311390daf2e908978335e0727b844fed2bc427710ab8c196c3393d146aa665567e5ef82c6737f1486e11e93ebe2bc13faa7dd9762d897d53b515af1dc3e9893cbdd9f16cf8d3a21430fcce9)
(pk 9 30 0x12c864213aa4f3395cdd12c4bf2675436fc95ec20b3e7147073a0d986ac9d6bcc8af2782c24e889d153a1ac18f895e3397ba85563b848165b418df1be6ea98ee5913a7973920bd706c6fc121b843332624215092d8068b19938a64b69d24168baf5f06cdf2b9063390ddb7633ebbdf2bc775372993daf7e4ae2d9af5b93be74460c5cf35cc884423ea0d1442ed194301f7e06b07b619cd4d3af0cec4ae531dc873a5969923067a16eac071063ebf2d76fc860b0cc5491be7a4faf886ed126bbf2692d16d05bf5df09218d85a871e89e67210d3509bb184cb41abe7aa0b1093df12fad5da32ab15f826736c2d2f8a658b66b3a193d13caf7622d3d76365d90cae5d138913aaf55bb43b3f906a5231390cc465af3c4789c84dc847883b5ccc2a594f0382c242dce88677d2acd17d5))))))))))
(br 179
(br 59
(br 140
(pk 9 40 0x1ea8a6b17c66851f85c967959236d83c6f3f9559d8eed72781c36b756b4f6a7c27d42e5429e8a7db60f1dc8d6fda86f3c0ecbcd6369d13f8fda4ee85dc26de33078a3b958886dc8d734e074221b1d143b3f8b322574abe41bf2230de55ec27f0efc424a13f48da257e4f6366935836ba0f3dbb589a4baa567b4b1a4aa7db61b03ab6dcc86f156bf7dd0972ab45e5d417e41babe9f6fc4f2754836bc772bdae1db8c7ff090c664621e938fac2b0e15ebd71f669ac7eb6beeb57befc85db6eb415bb2c24af1dcb469d0842f6656e1b6faec43ab0fd162f4b44c85bf6bcaf0d84aec7b46e53fb6ce337dd427d91179acfb6a7914ee648d7c2e9f70a2d643694498b7d247077af1abf85a4653750fc5f5623411dd3e4a233d8d8465e2394db66aff3fa114d6628d2c2463ac512bb87)
(br 112
(pk 7 24 0x5e421b2bc8c6f37d5a6243bff5e29918fdca64e5097f0fd0e2f49130d98c10c84bfdf266a1c677e24a595e7d89bd4e372b6c8c6f0dbfeac079aedaaa0edef65e4710ed65e96db943948a39d106e6b56876338e62d38daf69c866f90bac775586eecb68b4a8ae5f)
(br 161
(pk 7 27 0x148e3622f3f183da7ed79e2e9ad8f3c8de4c4def848958f79ecd0b9dd570ed6dd2be8b9988fc4d246f7beae0f824fa7e314707db8bbaeeb1044bb5fc5df5775848bdbf63da7132d8ed43235527c2df6894c817523226a15ae9f6ce7926c6f338926779e53610cd26bccf3d9a5531375ad0a269ea853517a2b54bd490907c5248d714929b870abda173f8fcaf34db9365a13db)
(br 84
(pk 8 22 0x5e692a13ff1f90e5a19e7db60cece37a32dc490e192f7fb6c5425dad78b4f7c2d267278c74370a08489ab4bae4ddb6ed7c85b5f34abc5ba1e09fef61546842e7fcd45e41423546adbb1a86c87ed3d8fdfcff8504a4bf507aefae6826b08ed2d4f3f1e17c504f7988fb4af42bfc8742cfab8d28c4b63cbcf632251f9fd150a5b0d7495ecb23091689e84f6822b84b486d3e6bda1da83e1bb0cd58ffd29cf57caf6dbb4856e71b9377cdae2d33a9)
(pk 8 23 0x2d21a49b3953678a0915261fbec192b642b162fb6c5de109ff8245c6b3e39b155d84899546670bd95c5f1fa3032a7a576a63233b52bd164238e1471977da5e3b4af03908cee309494b122bbd23cc4a4c36f92fe69095df08d41325ac63969245ef65d85edd8b5eaa62a6b258ce8a25b209e670ecdf558cb8d6d1685ec45ec2a7d3db857d463ec4f6c34b1c63a132cb450910aa8fe5b37c6b33b375586bd24c33dd8dbf6f4e31c43308eeb33e572589f7ddd85c71c527c9442671f6f6dbff1e79f6b25e2f4265e5db548ad5497a9650a9f4651e91ab58a9965adb09a15fc4692f6131acf8a908b5b6327f3d929a4db6b127684b7e3046b327b66e6234e642576bbc25d90ddae1153d9aa086742709938db7fecda9)))))
(br 51
(br 140
(pk 8 29 0x4e856b79f69759d5a88e264e951cc96e543232bc84f61adbeb8ba9e218b558f65a598ae101b2a4e969f75d67c627a5a8add29d5538436df590d286d45cd3560bcb5ec4b3f3ad641e07463e5c2051b7fcd284b6baedc9d2317a78036a39a29c52e3f35a8f2986aba549e75620b90c59a7942ddb320039d6a329f1306c5dca46867f988ee7f0bb96b4af10eacf635e17be0daddef95e3b9ec1c2bb6694270fe494d26396211c50dcad22d708915a8c7756f3e8a33168655a3681c7716e93df56b4e75ab1d7f2697f2b5f969233169c6e1cd287bb)
(br 112
(pk 7 25 0x9d2745cb70b4fe64e3070c8655cee8be2f5b956a43b15d5652e3b44b7bbbb07097585daf1ae06667447168d7b5169bcd7bd93aaf0b4f6fe3dd58b79d0916ca5762d19df506d38d7814f6645f5b984ce08e1db53daada75508632123386f5ebeb11af099d23295d8a8b76c5e852f6d657199c67f0ccb61c7c8de7bcd1886f43abf28773da1)
(br 161
(pk 7 21 0x702ef34f9de60a3f148391826e32bf0cf77a55a3585ceb42cd5715c2e9b15c9a26d8f3fa2b8b4e45378a6bb9215e489248738a2e83aac232790ce1daf54bf22eab86db689e2695fb349b7cc12fe3fe9d5b0e758ced38de2942bb2d2dc92c46fdb)
(br 175
(pk 9 31 0x86d56afc675d3f8ccba62d22d891fea3aac0ec7d6436551936fcf1529be9c0629a28544b1f4f81d65edac338d6d5718e33d90e64aa9227fe0cf4968c7310999c26862d16d0adb9d18a14339357c5a43d634a4aa380dad0ab24671adaae19c85960ce96a552189a4b6c2bf870ce24fe2a492d1aea3e69a62c27e917509366926557cc4f3542bf96d1ab5ab93ba76d82de92195484f444ffdcd8d464cdc9e62ae33b4e4fa5826679d34e4ea7d8a18c23532ab2bd6e4b3ec9e8b59f3c532d83b5521cd4b45719fcc9f0b5a85c4af6693101877d619d644c9b16add0e5569f2cc7c333f14bc34829fdad51cd3aaad518ec57d0189655335b466e363369eb690b4eab5d0cb4886dfadffc213cbc6b35e5f0e6385ff95b56a8cdff80ed5b6692d15e74d2865bf5b4e2d90be6e1bb348653d6e050dc8ba5ea8eb68b6871b797485b6a8ed63faa806662ee9c35e8ebeb6c5b35e66422ef0a1da775b121c9bff0cce81b4ca1c5b3fe97190ee12115dc7762e9685b43fccf3)
(pk 8 30 0x10e1935308d572bb279085f4856862ea596e338936f08ed27b17dfc6b495dab9a485a716c676bcdbd2e2a7ca1cfe4c926adb21135bc500db38be295aa2a15641bff0d5a3ae99cff2a4619c4c89a75c05597b2ce58c27713a674f13dfc62d20e69b72bc2f2d18a10d40eb717b5cc1b4e05216dbfccb2cc7849f63c770d8da2f91add56398bcd685092bc9e62cb30ab91424b610f4ddf5823b4b55f5fedb132155)))))
(br 43
(br 140
(pk 8 22 0x69234fbe60520df9568b55f1d42f2d4b848fcfe5d21d1b4bd9be3faa8a8d7af3f102abedb2915178481c3b55cea180ee75d75dd64f10848ab5c864f2a9f2c5765595f2a50f6d9f70e9d1085fefbc90c43bb0895a5d85275fc61550c30e9d08a141e2f625da7db965a784b454fe56aa92da4beda2d1c2bb72046bd629d5843d20e56930b76c6ac46aab872dc7cb5132355b95b6698721ded74550289ab5d6076d9d56eafb7c690742693f8bc6d5698302badea0f20df9199898fc2313da799)
(br 112
(pk 8 24 0x1480daeb99b412b5be36b2c245b7cc7f3b95ed38ff33419f659d100ec85b14475f6742f0f05a32a5f8cab36a48ab8a24abcd0bd3f0e59197c90466fef604af30787efb1911c7ec7c76f2f9d2da2e52b2066bfe62fa2c7727441ff83b345b55e1e8bf13fd37d623c3925f4439e073df6b7c89fd7bd8a23223bfab8fb4390ee37ccf9276bee56690e77bb3acf68c4955db2ec5aeb7cc8d09ae16bdacb7e3cdea338490a1dd60cdedb60f6bbd43f878200edaae3d91c0522d5eec2dcd1f61781aeeb47b2b992da412d7f23b704b9d7cb1)
(pk 9 26 0x568c88e1c9f7f35cf65a10bd99c55a0b1c5b0b5ec861f638d79979160612cd35ab9fc2690848b53a1d973b5748694f71b3556268a557cc2d77ccd65d5b9ecce5d90f09a74e0293c5b1689909adb68721d74fe357b45709910eb716cbc24d6425b99c5a2eedf844b7f15cc8f7a722cffb544d2d545196badd090d0a26e10ced64dcae90affa59b52622dcaf0e9f219f27a8be36a7c0eb7322abb0675d8b7eb3a1aab8ae5e1d8ce2fa0adc1433e1065ae762a1d94faaadc0a1c4dc2b7779a1577a4af95dfc17d7decfc9c2658356988877b21c0333b15b43babba46b5a4391ce31367fc39cd98ab9a4c21db86080edab1e46650c85db076fe2198aad5a239be4f03bfdb62acb092bcf6d33a70ddc8806ad05f5729259907957a721ffcb7bb1a974ce3fede6f580a1c70e6f90f6d5715ccc9b95d016fa1d81e5707156aef922fe61b6b4fed70ce8723625da18f54385c0ee32d8c50fa70bb0ef98e3d24337cfe128410e903b1e9664425a18aeedf2883c249728bef54890ab9f8da7197ccd3bf8ce794e866e570bfd8fa9316955)))
(br 83
(br 140
(pk 8 35 0x27cbdca463b8cc567755a43ed95eb696f641e309b4f9429165a031bcf6718776df49be7f69dc2178afdb9a78720d647d8bbcf6109891f36a8621f585425fd08c4835518fb8c2e9e5aa2a9f0198c57e46dc38981dda914585eac10f4efba36a2c9e27a5ca01a1149f67ca144d4783f848cd393cf9454290f672a89f6e2956d0dbf245ada1b38adc837e5ca4f7f559c2542f7b057a5b3aad9da1df92aa2cc70bdf6eb72adcb45f1c5a4de7e5afda700563b8c0eb70eccd9ff48e6553d906e127b121f6cc81935b50ed0c5485b71a91c532a562d72aa9658c6282e9e7f0bfb6353784a2e749d69bb)
(br 106
(pk 5 14 0xcf662e119da76daadde67753a1fcfb0bb1cfc8ece5db55ae6a46a47210f3ed)
(br 161
(pk 7 24 0x4cdf23129dadd3350212df76e070babbdf69ced12eb309168a254fa7d7599078aefedb1099ba5b110968bb4f4916a7dae61455d53891ad56d8a50933846c436bbfc813240e0f38cfe17ab32b7311353e27ddbb9e612baac372179a92f27f3b095aa716f42d9207b6dac8a135cf27c9807f5e3e9257e0430a946cd87)
(pk 9 31 0xd23b39b5dbb45a42b74395cf65eb9846874fa5ebd1f67081cb8d4fbde97f8d440b99ab32dac03695da7d05da6a2b8a63d960199d2e46ab16aec8614730676a4f2f90a17c5efb4fa4c7ffc90485da6a546af525aec2e15c7aadf912233509b0e23ed86f2125894ee80d96268a8219dd6d452b375d8b4f619e137a930e496b11bac25da826a5f6de687d8ea8cd8e33eae97d995b4c28a0dfe4f63eda48d25158e3ecda168cee6cae7f4bb519b01b58d7343bacd7da1214c73300ddacd19df943979bcf27aca48af762d093fc104919cd95e7b3ec62aeb77680c5a2bddad532d6aa1d7e5d9ba32bbe17a984ea51cc9603458b349506ae325a9a73c8515648caf1345a16e613358cdda4339b5aa33a74067f134e3ab03664874f18dccaf01bb576abe118aec077f278b56eed2170b49e603f8c75576422f6acd76bec7d9307d996a42e6d14d62d188955918af58647db15979e5743b57e73621ae6cb30ac95f3e31e1184b448984bd64c7493398fb5865fcfc89172dc124b01a758eda9))))
(pk 9 35 0x1af1c5ec433f8be935d6757704826f274b4ff2059b8b6bb27bb484fe62379c623bd4cc714e989485c52bb59b9fdaf0191aaceeab871af4750f7f9d666a3c7b2d1d6b4c53e7e2b54ae7f87458757b07fdb5ec8b56065e671a97a8777e5a751e4f622a57bcf19c79aadeacddda55d7a286ac7ae742a62e6d9d8abbf1d5181e7d9c6ae21318b22969ff24573f116c39782bb543c8a7c472451aec2524fcab1a8e2314fbabed14065ead555dfc63ab8c627985aa61b47993475872755c61521bfd4aa7305e8a92c4532da7de7b6c2f4b65e642db17759f6553aadc2dd58261c87199eae24246dbbb1056ec5f060db0efc48a1e3f16f28e30b82e3bb5ca23687637bacc48a6a24848c55d4fe3cd9baacbe7a989fd0fc220906ddd5bf68e5babc0a30ebcdf0fdfc3bfe487d3bac614219a1d153e9ded0d8f6a6eaa43eb90f5a213787e2f4eb12781b623b93dd66f9fc2ea6e37b7eb6aad6e420833a333fc6ad3fb9b55431af9d35eea5111c5484be31e50ffea7690bb78f31bc366bd8a1f84752107a306eee37)))))
(br 83
(br 140
(br 219
(pk 9 31 0x10c83234fbe6510450a3a0be09fc36528ff66c4af03b4bee8ae162be6ada4f6fc7135236dacc55d61ddd9a5769f336348a02a0abd5834e65baa872552315b341e6381dbf37d149fae7b157845a0a67c831bcf6d47ab20b67601958c78b06cbc53058bc6f3d8786f260d9a4f697d669d6d6f8638d13d1c0db6db9a5195c9f6215e7d14560b4312d3c4f4235db320ce907609ec6a3435daa1aa84c142fb73855edbed007715b5736761d0faeb3fab8d7ea6dcc4162132d72ab6f940be7c255f458cedc566ad79fd147d8a5570885e8c16979acffca76be4769989a2b1a1d15e828a3b9fce46109729b42f659a8ad142c6bcbdec83c2096dd0537228e2b51fa4b6adc6c5b5a94cf67c833aafdb6260f158a7c21d1a39967490991da6abb9f5aa2b096d82c528e5ca4283a70747cf0b941a66713ba368e4f683f9085841e1a7c94867aed386cf68a070d56fae418e664b73bb187)
(br 211
(pk 7 22 0xcb11a18c3047a5eb55965bad9aced4d9f7be0cc3d98d52c564e94ed93cb70b094d45508d6ec29326a30c3ab5765a11c38c82f944f0ae08a61dc2bb4fb948c48464b0a1e22599e570a09ecaa4f219098bb53a6a238acc7d4d8527ca8842cab2facc5)
(br 187
(pk 8 29 0x208da982cd17aac7737daf03a1a2968fe402dda7897f75a715c695456b10d99564f157cae8afba4f306cd1cc2fd62af08c5fce1df83ba45bcfb4e3786c1d1897dc368b6c349e6456dd90c7db11a2412d133da2b9fc86530bca42246b28b0bf6b4e4f19421a90c6fa58de1b32f7caf348df6e8256f69c3149e57d700f76b73085c9e2f6b954679420db92df6cd2985caa05709d6d4248d3e217f456be586212ab3286b8576d2d390bf2cd3746a6549da2e20544561844869ab976c2b8b0c906dcbc8bd9cf535388e6d7e49bb948dae174594aac36bb039c8a4525f64191a2b76849ac535c1379f21729ca83028ee78ab43a2b5787)
(pk 8 35 0x7cc38da2f8723091cb6cd5485c54715cc0d3a21cf628f5b7b25b81fb401ab998a42cbb1adb8dadf82de2d78dbb74369cb7ad0bd3cbb1b1bc11293082c875ba7cc7daacd2c5461462bf6d046f278d0f46cfea5e23b6d4d14a11428a91b34c1aa8a576ad2790ce34eb4e55d24e8682dcafe1961e43bcf523788e035990f14dff527a74575c3793a6d18ea26ddbb9453526f81e46b71517b6c16064f325b90e5e4394caf2aa90934e06bb3d516c824de0b568ad2a81db6ed333a6dc12d0a6d5ec1aa1aa9bf4f08e1cfe03568ede7f7682eda01b7ce24f1bcc8644b0a8b0911ddf0832088bcb55ab4db8d58e354b28f8a865ba786882fa1cf96e7765b10171795ca5140d76b33f86c16fdca698721cc4450a22c10791c0e81ed9b3a3394ca1))))
(br 161
(br 219
(pk 8 22 0x8a7a92629253724c799540e132f75ab83eadd08875c7db0841bc4c2f523293ec6612672e61669dda66d253e3399108860bfb6c14704a7a58c89632d7d21d8647d13c1cc08de191b34b08255c254584e291b6742c45a59a2b4a2db3908856e4c8d764f7695cb9db8443626d7bf3fb69c675d8f957217f127a084cfb1e84978a6b456fa5489e16dbed8fd88a8f6d91ae6cd388da4d03961d2d7b4edb1359b81dae32451b27b187)
(br 164
(pk 6 16 0x17c7c5e7249b89a555cc64fecdcfb4bfa99bb68b0f46727cfb0e45d731a5b8ecf53255311690a9)
(br 211
(pk 7 25 0x12461f5676712cc9b3426dd0378563c93b6d9c392daa5d637a1df1be61d99b6b8676eed3b93d5968535db452870f3296e721ce90e474683aab43c13df1bc5a85389c62683db6ab1c6a4ce55867d26d10ff369f0cfa727dc608934cd8dec47725b934276aac508752c206f2519b60f14d48cdc9429be4562647c5efb34d63390b1eb31907)
(br 187
(pk 8 21 0x5353ca699d9a5505282dd8c9fd0f241e19f54fbdf0ced7e3d27944d69f8b12f6cdd095fd161d50b90997e7b4c43ef9a64a29d99767a27fe45cf2fac652c65a4be29f7be6716e3d5d85d22f3d2c4d1573cf44a2974fa043ddb524110bd4f5536627b3621399efd73c2bd993c15da381d2b72bbf34d0f1573cce4f193f95caa7a5999b769546f412bd58b7339554d38b2cae79ccf9afcdd14a533f95cd7fe7c287bb60757d32a9a1b851dba718a502956ed574380a9e0ddb1adc4b73690dd871338774cfa45287d6b93d6e7f2b867420d990cff90e415b6a3142b8e453ea1b4f34f1dccf84a64bc34efc356e1f4c43b21cb1086e7a9e81466e4acc6433b2caa4142299963eed336a6bf3143ddb05c1c8b8f61)
(pk 8 26 0x730e548da51231bd661cad50dd214dbdccaaed14e6e1cc116aecb30e51a11910ab8ab2a8efb5cc28a1b5ba90ff1c382e659a2d1ebf88a24a6fe2974fbb90654902f3d2e5c9af3e2d309962ea3db3a456630dcd8f668defb32c9e1cc51bcae253f9ad2f9d8d6469166a8f4b9f649b8b5c4170f4c7d7afe27d894a6b554919c46f0f12b5db484a62688a5526f8d6730d12e4873ee44132ed9cbd30874870f1bd688338de34860b5ce2a3cfe26bcd23db)))))
(br 175
(br 187
(pk 9 27 0x6bf4ee585c3bd2afa5902610cf14d635990ca19fc4e99cb44158867550ca118b062598bf8b35569233c385e6d3b53fc2384cb96ab34991b486fccb87daf5a6f54f9fcc2d398a28452e437090bf25582083850ec5e439660c812d182610e4fe174fbad5f0ed5640a098e43c26b191a12eec36e14b9fc7fd3896c4aa6121184c4ce3499c71a15dd93f28634425b14faec8234650e7746263e93494722d3c2f33a73c418360b6fac0520d5673608c1d5f8353e27d5b588633aa89e6b3f834cafa433130cb867699d18110d0e60d66788ce96bb18609b4114f973a76e3cf6a854bb3455321f73fa6db559968c364fa183597649f531c7f911c91a9099bb33ad3a570d5b9dd1b5a551c5e0dc2f66cf72cb253accb59928889129f9e0366876355c93fea114b81d68bf21ab349638cde7cc701b6c9e42ab4908972536b065673e0308bf24f6dc5d7)
(br 219
(pk 8 22 0xa73e6159a493c241663f14ab824dca587e36d3ed8f90bfaa1a2824fc58b4e61340b2342fecca43f0816e14205b58cb4cfdb34870b42b4c852c359295581208f40c8bdb730b573411cdedeb54aa852e42f7d9739f1e63d2349cb18eb9bbcd0ab32e7da25492e7175c35b359b94e7cc2055fcfb1d39e63eca2a22cf93edd65adc845e9119ec85cb287766d6e5a20cc098fd370ec146127d0cc74554b77c0cf64c732cfaa53b584f58a1da047d9afa4dd21f1f34c350e5e63fea1da28e696151af4b2c157f3e8a12030b6ef0fa80cae425314d9469f5decdf9df3f8dcc57fd8f7bd0978135d89af39e01b0634818299b962a8c5cc96a1ea5e8a80cb753769560a2fec4d00c2c6d328b9d7db)
(br 159
(pk 6 20 0x5bc39e9fc7990caacdc8464b376b36b96e1cc10318b8cca2d0a98ce9643beb907a2ef4ee96d8b)
(br 211
(pk 7 19 0xb223e1450bd461c88a7454c49a19d845b99cc74ce18520a18fb0ec2c5cd4cc834555417a55632654e9f60759429194c87e101f4c47dacb39bfd81638d0e435b895dba4cad342218737658e611c66514b39af53f61666be2217ee5c71abe23d376aecf76d34a7c1ce93dbe46e85bd59b19bcb429a4f633438cb28670ce3645bb0ca1836dc1b5f42908af5b5)
(pk 9 24 0x3fb5579f32252792d5632a98ce2bedc7a2be58d4650bec724b19b68ce431dc0b424f29b49c6059ead10f72c5c7dfbe2b82d8f90d735d8ce42b729aac4832b76ba62995f32556934da59674058f4e5abf7be322e5f65e3ed96058938c13f932aad76d32ec7d992584adc7239cf80a974f86d7632913d25fdf1f69717a98616ab9109fc449f1c92c38673487dbe2e6d14399f27cbc7dbc45ad432fe4f1eb57ef7c48f9e3d0bb203b0be96b9cada55e9b84caf995d198fac894a6b327fb5a75db4c3c0b0cfa53a53592ec7619c1666cdc8cf6ed4288784d264edd302dac5a2673295ee1769153cf72422d2056d5598f94c869f59320965cb8650b450ec86aa2e0b67cc7c864216461a225e6eb70b56dc2ec797086649fb745094166c1dadc33c3d62bdd80bc7d6e1b66b5d9b99cd219f3730aed6f9602cdcf0cbe6cb503)))))
(br 84
(pk 9 26 0x5f07bdf0ea8487606ab02e147a7d8d6e62e4a8ac7d93a07b60987048f46a5c2a85110ca303c39944a80c8c2ae2d30f6cc8b0a658a918640c24bc592f456b3e96d51e46c78b966614125996253e7f76968b50beecaafc9eed5d88e862ece61c4327a115263559156bacc9619e102cb4328627dd816fe0bedaac0f8732cd40b0f2176a1d642ddb8b9a0bc2473359f4d77b38d6676f11c2fc298a7468e64859a06ae2783c8c460f128769b6c0b02c3cd5652f16dc690b11c0a9f559addae13521d3ee146b321aec825432fe03ccce89eb7db05c649a6da104b49198f231442cd4ce07d9816640fe12283eec475cf11a292cd79a2311151a2743db65a21ab9ede43efc3e8f43b0d815566b99388073a435d90f6e266b815561b769093cd3057672194e9b44399e12edbf6b90687147e6058281f04ede079df35133ec696e1942bb03e1c87612d2ff5)
(pk 8 24 0x32d1282e961216a776c60cbb9743930c85a067f6daec8e046146416426a1207570485f4c16888640db6b690226432a048182c038a2adecf93e0327ca85d189f5995ac96716971443cd60c7b32b268722c5c2a24678226e1768caec850ec7d64b3976bc525c95963292e77c3643156ceb2e04fea95ae7d8c726828ad405eba0ed84582e04472bb48959697266a03094b0650b2adb352d02216263f656033db525b2d0e9f4b88e0fde824034b9f6d4fda316e986995918990d8e574e7857f6a826c77198176c9cd31)))))
(br 187
(br 51
(br 140
(pk 7 24 0x9e72b8c9e4278b5f49adfefc9c41e291a21b4aad66d75732f7c424fb76bd9612083fc81d5c5756b4876afafa0d1db722e6886ede6997306df8ee657090dd826f84ce9cab15ca4cb5e578e5a56e430e0d8ee1d2595d9d81caa236ad7aec1b9655892bcdf215bba9c2d3bac864f34c396e247f4269d7b1)
(br 112
(pk 8 27 0x59aed739d2beab1959378d219dd3f95e0b9fc6f57037b523322d8ee57b4c0c5672f17dcad36dd6996f100ca515c341bae5dd69aef115eccff6e10b1464af308d019dd6999c20d5c3554ab1bc674e2b8125f1bc79bf22b3a0d373c3351c5471b56d39547ee76b4eeb957d699fdf2358ee8fc8da93a357d6db4ea6be0569c35168a2b3758f06c480afe75ebcede78b9432670d125b2c339fcee20da65b5b95d888315c1c02b12b80e65173ad39af78afad327555caab368ae5517da6368641c3a579fcf155b4ebe8dee5650695cfed795eb71375626de26be98af5a658706a1)
(br 117
(pk 7 19 0x6d13c16f2dfc344c76ba90cef134ce4d36e3fabab4bb1d22d15b65330671d1e27ff830a2a7df239e538c529fd7d31183e13c478e91a359a4e4a5b79ad7d2ff06c68eeab2b8fe9eb706b4c9e1b390d055b93cae4fa9f375adb635ff138c57a3f9405a8e238f91d136f15683ad39a0d06f29afa4d7369e41a9e5756874fe3fe6b6f813cc4f490906e572366b6c0e053c46765)
(br 161
(pk 8 28 0xbb5da58bda3b4c773ca7994c2328a2ba189bad1bc4310c1d880e66e374e0290fdf10cfcddb4e650dcabbe8c4e469990deb349a4c20ed3abe32be8ded71c8c4d7e3a34d7706670cb3759bf89f07599496c32614216c0efa4ce2dc55689ec55f35d84fe69430f42d83ab8aeca3499d08a74dba69873e7afa9f57c1a64d26e9bcc2ad34bf8c3af2b867b30ce8c3395d8f1dc5b0ce9d58c5a4af6e310ded3a68619c1a392db4e1b2bab4d287a3872d36506736adcaed386a13cc1a4b4583c2e3d21908c972d79846d568e4a4ca7fdb)
(br 175
(pk 8 28 0x2af2c6a7a443643d2425514a696de34e5b10dc83ccdc8b96427e69029c9a6fa7740f369a594c18d517fcd27f218ce983602e955f085e4f8b61933e918bba19c64da9734f098318e9da219c6556252984b4cb96b09e5e3f66e1b5dabe433f8caae3fe98c9acc79d0f305b2f32788cba669bf8d4fc536b34b3679e53e10934ab8e49d1a37d5e27886a61265cdc6a570d128d11d6aefcb4e43708929e66ac1297a5c3c4de69fa5a602b53099c12cfcd7e5e468a5b306d3cb1068a9d590d0d9952ed393e6770b4c87763f8320fa508394f306e1045fcae42ab8f9f92370b5e16f49d68635d335e1ba71fd547203b29093a67d72ec05d2df9835f53a1db5caa31390d0860ad7e11dc7099eb211f667b7)
(pk 8 26 0x4ebfc8c676584b6c0563d66f274673686f7f2bc654f13f3714a234fc295ad3aa8ae7a1675643663ab46f57cfe60cc5ae721950a63a486cd8656b9362f23320db17189b1bd0a395a2cb6b9578459338de342599eec3f19d08cdd3c26ccf595435ae62ae38437a12aeb89e57215db2c24aa1a5b09eae17d0be4e12b94a1e3a4ce459361926d08e57633a58eb37b06453072f9a31e35eb204ffcdc961fe9ccbdf096595e2baab34075644d2671191cc9c5960e972b4b6db1c86496436d9a4e48a5b4ba78ad91bb2743f32c42bc8a11aecda943a9769caf0d8ca8cf724d908178457b703))))))
(br 75
(br 140
(pk 6 20 0x154fe3bb2c10e0e9b70d9e0b94c1f6a16b9a5af62d36e3b81d5aafac875af0d949c19ae35a77e4c4ca7f5dc38aa428717)
(br 161
(pk 8 22 0x5595551c1b9b834b6ed215693d4d19434338f21a9e5b210f5fcaaed06db8f3d3c3737d20cfe78f53ecdd5f21edcfe55493f130704d76bba21a29f68e6fbc505b605306af9c1bf21ab73fb10bdebaf04f92b9bac67374847a9f45a146a32ad24318721797a9ba9f14cb60f0be999646290799c96d798ff686c41cbab27d544666e44ab8503de4cb2f1574d1e99b0dc503915afdea0fb308f5fc92af1ec218f0ba7f376276a143)
(br 175
(pk 8 27 0xc4b63f4f75afad78ee57afe357c5284aef494d3ee11c225091b5c52b4dafed308829e658719416d8b8caf7063b50bf90c4f69cdc16d8ce8cac70b63621ad114aaf996fe3f179e2d7217085ca7e6e339857f198aa9da6b96c6884b2abf16caa9e1a2ed0db4e3b9c18a56b99c867fab0e34f5471b57657aac36eb32ad1fc89e8ad25566e5da1917b6d719c0e3b909fcfcb12ae74d3b260edc698a3d3f8d448ca87b322b5d9b14a34bf9f8fe4578cf88467438a51e63d4ea49893ecb645b8cfa4fe694f14a60d7a2750f66c202b8437563f8a7aed569f2f13da518d)
(pk 8 31 0xf8e919fd72d2eb453e78876716bb379121b4d7baaf9830d9367f1e4d343694bb6c839a3393ae21a241d73f8870a42aa559bd94cdff27dd69b706765b8568a1644e219d855f0d98326d3ed7718c23d69328153ed73fc389242ca877e53e66d6f76126ec7a174299b1bde782e2797a6d16278912f4e66b50cf66cafc89f2e30cf8cafe342ab2c3648ca472d8422d8d697fe197fea5102aa5673f3f82df08fcac63b067030ed700e73c1e978a6216c9e16ccad75b8c24f4587351a19e9a0cfeb66033493eeddad7b4cc4d26987e1568ab27adfd4de0df22846916c770e9c576ed2170b6daf17b4fd4c304f543069afa4d746d36bcb3e122ddbb4d72d9ae8478a09bd2e6943cd2cd0a42b77feb))))
(br 102
(pk 9 32 0x1c2094235a6461b520d3cd39e4d9bf4f758358318e869f1b40a6b887acc8ff0aad06aeb40a6e48d39e4daadbf66f9a6f3f1148cd94d562f1b41e52a7c866f81c6f534d6d36942936adbb334d2848d5f55814774faeddd3ad9adf8dead211dd34a120dda6e4fc58eae699a734ce375ef93c798498308907f26b0d4591b115c74820db04d45e4f0eab437ae1c6229547439449fb3496587465ffa63f8d0de52872befcd30dea8e36ac6257368578237ddba85240b1c6d2369768766dd6a73c469b42988755475696fdae4323191d486c5d6288da1d2bbaeac6b1b61c430a43a6c4fab8ab5783760965a78c49eab0d558dc27cff046918a5569f8874672eccbcdc67d2054906b58fc6c1b4c3e3d3620d292ba14796e8c8fc756121accd6fb0683e2c5dc53fb4d57f92ec35aea691815a6432a9ac64944b0c9fd48ee61070948b9626ece1c87dbe5)
(br 212
(br 117
(pk 7 24 0x1f2ff6fc0aae781cfc4dbd4b9efd8bcde60e78f91f21e7f4daa3bb79c6ae4151144a56b81d571b48d08ce096992d3e27f2b10491ba145279aaefb44d966fe57379aec687599ca26d6698909bcc35640a69b8f48c78ede737ca7d04f27191aa57edbd65)
(br 103
(pk 8 25 0x66eed13a73095d59c253e05329f28dcaa1b6bbac33b348c2fdba4ed1d884d4dfcf8f58f3f102993b4edd28dca8fe13c086f3e464fb76a6c79e427e31bc1be934cf95df91af5988ca6746f0a093529876e1b313c338146f75afa7cabe1d95608a75eac090ecfe2aea19d0b5c6b3e8523599acaeed66e66e5e55c6e6ff8432ca528a5fe6a2ad241e56afd640ee176b4e4f9f6ca2db81213e49b3595cfc62fbb)
(pk 9 30 0x7f1a4425b5265046f7e4d7ad57c3b14fe9f6bcd6d1c0a368dead0ea458f0b953ae43621bd5e46e364155598d31befcd26fc3a650a9f06eaf9fc829b35c6caaca316f8648caf0dbdf27a9a3d2a995f9090d6ca5b59ab87a994f9be5b69bf2f7d66d7b7fca049a57ad9ce5d7b16fc43557fb4cd37915735c276a0b29a4c8df2b63f37395a5af0386da6411f6aceae5476fbcf4f0a541433950475ef83b5afcb4e8deecc7803a796d3e0ddafa4df59b2c2457422bc15df588ba433ead5fa73d648b8f48a7caa4d8a6faab38f53e46d36bd66db039be93ca21416157c4b63f5c3974b8df96bd5f37cd1facd621cd0db5c3a65adcb28de7fe2953cce0ce984accee9c651547297f87641b6cca42bb2a9fc57d7b7e82eb750fb3390c5e9b970272879acfc4bd0431cf6bf71a97f85b6fceb0766e72c17f90c07327c85b293cd51d372ae3fcaec78ab8cd69f43b3baca07994a551d372eb294d2fe63f5cd26519d545dc17692da715b7ed73f8cc6e38f4db675ab)))
(br 190
(pk 8 29 0x14a4ab9845479ab46f59094515b4ed73f9145752922b092d9fb4faf42de69566fb1fd63b7d5d6ca2291b1e4db8d3eb5ce54534a9490f3398313c5255b08a99cfeb3a616c6bf6a975a1184e52b9b5245e69b2927b436a2b134ca57eca2cd870a48d09446f3fa14553ecdc4bd3e13847b787f2aa85e52469f72b7ebb1e9563715c84bd751e7a90eac22f17caed3afa55ab0bca53527cde2a2789492ac5b66f0a38c61524d964de9f51827a9e51542a28688de2941e2797915f8eec513fc38d)
(br 80
(pk 9 23 0x2288add322349cdce16a2b1ac6e318722e3c84d24241876506fac9356456fd5655329499c078cec4df6fc77212bd56ea1dcd471a314cad9bbb55628c3852a79efa163c6e93d8f299abb56e796e7a355b4b7a7c9f8c5e54689e52e51fa492cd33e6e90f8f4531e9f5995c6ee5452f4d60ef499b955dd1c75a411a6965394740d99b306d5a1c410ea7d55a4dc9b3ec0f8756a9d57cef442b3698feeb59a4e90dd530ded28a28a3562886d161cab66eed594fb73c0f3ecbcce3599dd56874bc873f9a7a484ea5506e29339a6acda394b6b24f0e84b32864233896c6146932db0d2bc8459997f1953eeb1bfb49e874921e2b1fc37f8cb30658e33a3753727ca7b4d3296ac793d158b7e76a12a9b7907fcaf5587f531cc331b995ca2ad5b1e4f9af596e508ebd387d22dcf4fc515bdf17814363b93c2b7191852b50efda8213d1e6ec78773ad59670e36b9e31c9f3375312c3665f6df895145619311a0cb1cc4b60d25d9994cdd3c4f1d04b33a7acebc796684f7d668a6a671948236ac4f9193daf214d944c4d61c314625a1d5766df90b1ed7b4dd5f1)
(pk 9 24 0xd24fbca728d1a63a1a852d9a6b5c23f1efc1aae698761d1b4a30441d2dbccd06c1ff15dc2197e329f51d7ffc62f36ee9224b8534a914b139474ea1bc6905558f27d443c3ab948d5dc252650d4d8aed7e3f714639be0b5e460d7a8777e1bf1e3d4fd2c07a8e294465f14a886615a603f0b4e29620d2299c33b3776c12b98b4f9407d9b1e8510ba79525a6752db8c55db1830c8298b344afba4fefc6b05ef93f56412b0e8eded30e27da99c19296a12578955633a08eebbeb0979a5b3d4a4533f1455891ddafd764255312919dd4155d44aef1e534ea9f5991b4cc40ebb18e6e63c3667218cf2b2c3890ca1b371bcd26533867a6e41b84756f8338962095527c69da8dc64ea03c3a11d4439a466f96ced438da23f546e7711c28655633995a43549ea2baf6ec339be575d90c843b3b536028e8674fbacc8877e66e6e876a16c1bd65dd5e3c02d9b5edb5340ebb37c8cd3a7cb5cf1a24f)))))))
(br 75
(br 211
(br 140
(pk 6 21 0x2c83c243657ca58460dec3a1a37dba75f969c9e430590e2d42b96283aaa3e4d4e21a7b659d16227f0bb435ed44a9acb2334f29c5e792ee89bedfbac59d36e69b30d5da1)
(br 161
(pk 8 24 0xd22112ce0cc22da912ad0ea7d9a1e7e5e3fae19cde5cd0d0a0b358f50b573871a43412a973ed559c6298436ab6b874f2356d6bd9a0446d9a09c4845ab54bd699343772d3e85210c234fce2ad0e8de0f4604468354c91da33a1d6e71706970d3b519ada52588d3148442c2d79c4d62d1afe1ecc717d126ccec7a14d20794c51219ce22d924f836c28c57e6e4527edd0cb70b0dc8acddb04dd96851fbf26f86d5a1d57d9a6b1bc7ac790c9e6107)
(br 175
(pk 8 20 0x2a90692b233bacc4e32890b343383734a6436bafa55115c69fed05b659d335fecdb342c96bb0cf14a61db3721917b432e6fae4d16d66d06dc5933f589d8a43abd219851f3556db77433acc0e27934fdaed5fb7311b4f61a0f32c39eacd0d85e63182670e552ded50ce718d0349e830ec186743bd9150e1e33477da2182f370683eacb99a86ce9f8c25bff977d66ba780db685768b645426912b2cb06c907a3737349736dc50d5504b134bfc856d6bd642f8429ff8a28c6eb521acc23425331f496fbf4f9649e5b18b090f561b27d544163ce884439d03aec39ecdd94d2b3e1d3)
(pk 8 29 0x4449ecbd37cc24335bb524343a2382c836e9707ac8167e32b565e685b66c5bb483e2acb2c471dda74293c8cd45b66f763d93c25fe306ca3989435a60f420f61b66d266c4a1fc9355935bd47328b2f341ed32387035950aab1fb3771811550464ce90a464fff8ff8a08c96da5dae7f998f89f9247ed5979a199a594b43f096bb2d3e0f23f3c383ab9d00c1e3f4eb8cb73d86c9e1aae7ada71b1f38895960f6b91c399cf50782fffe6a158f6590a0b3f0935c6accb70fdfe2dbb4843ac79a82db386e05e593c5f289a40c33bd85f9142c52dd0cb34886d049e37867d22d21b85845c81e4745b2108ceed8a6111f6facd343b1))))
(br 172
(pk 0 0 0x0)
(br 203
(br 103
(pk 8 28 0xb255a37233af2df30f2371722cf8740a533282ffe2313c3dc2af9ea5c4a178b449fb089727e10e22ab09389942d96c51e5190a5f947903f95fcffdb117fc7e1717990f2acb588d1b9ae8a7feb6a14795769759159abfdb62f9c5966b34a3cd32c9e657090b0884ca2f16c367f17ca62d4eaadc24b5db37b302d15da91128a6aed0d159038bda427a379e125b7e66b9bb2825cdf5c76db67c1755308d6e57f0b7d63294c2db5d3e74d36e30d98afb2b5cce13cffd2cb7632d9576771980e29b1cd5a73877e1d9060daab5c7759139fa51acc32e6f760eeddd66b8cccef121dd6d3b4a75da4f3f954d7338cd7756245950a9)
(br 110
(pk 8 31 0x454ff83f490d662f82d9aafb5f040ed1c7734bf9361dab76aa45f389ad5f0188ed305cb91b8e91b9bdd6db0c243759f2cd82df9e46385881b2a69f76ec13af69882170e2cc16f81c31eddfcff0596ced1d2dc5f69d64dfc21a6cb52cdb6c0ed794c3acd38f5c17f596829d30eed69acc6f668b5d67e21addaf698b4c2eb038bd67ca5b5a612c7cb396a6b6d1b80c5376411d17c4721fac6f4f0bed29704b6f35875a6eb3f88e071bd9adb59b959463b94e565550b676f2b352e251b56e2b25da89e472a9364396acdd68c2bc0eb714d911b09141f9a72d343296c3a2398e9fa453af394b457d9b5dd667)
(pk 9 38 0x91416bc530ba5d1434597049b4facd39eab2bc67081c7caf65ae62b0b8769726db722ca690f231faabfaa4168ed398466d7fdd09f9b8b5608fcd48c0ec7d9667cd076ec19d9486b72cd7f559b98e3638cc70e829c49d0775f66db83a19d5e1db5e0ef68f1ab69cc2cd817431574875f969e37086aa770878f8be975959b6c1e3f33671adca75cd2bb2d08129aeda3a29181d7db769d9b93c7738c3a9132c38839a04f9d0facaa466aa29b2cec4f4d81c1bed34eb8ac65238a59b0eb6c530e2d3896c29db81cf163e616ba3766e0b1affe4b298158f4b82d3c63f07b42905aaed8663b14e98beb235870f74e30acafa434566c8dc74b305a5c2e2f9ac5a12653fe37cd148a6096ce3e101f4f119b33b782df9af2d3f15346e79f2be814332db4e4badeacd28619fb4773875c40b2984b74f34897d2163b8a51986daf5dbb5ae4f6990dc23adbeb0a6bac2c9e2e43ce2cb076cdda7066961168a533a3769abe4319b6c8ab3e13783311d547169b2a370b7a4cdcfcdbed3362d75a1dfccdc4f09ea45edf8b81c7757cd236330eacdda67233c8b4c27f2da86d73b6e64176b4edce24d8dedbe5)))
(pk 9 23 0x34d082c8671886c2379886671979ace21b2abb46f6506cf79a79ecd6a0eb1246be48eb9d6c26719aaa43cdc6e837a17edb6bb28c5b73accb1fa2ca64d8946f41456de691c2f65a7cc7d3e37ff8b639bf68b07a14c45f35594b817849f0f38faaaedae23b6e742138c1157849b0292d2ec7daeeb2deec3396ce33166e9db305a29a91a7cc23376add5486d72dd096e7b5d817847b0590df31ddf903b376bd9b10f582abd99bacce11aa914942e4b09658140eeb21aeeac421065b33b4c86415baa89e434bd580b16d6422ca1b19ade7416d3d04f310adf5c3390fac655d82e907d212371866dba5d645b82423f8cd626ed9da35d0b8c718b885be16d8317246d47734bd95471b5cce38f6cf3facd36e34dbb1d8a92dcaa691770b7e6f875d6ab11d962f13dec411ccaba5c259d7a29d13e422eb6fd0886cc627b464e8296e9d219aa45666545bb154b637))))
(br 67
(br 195
(br 140
(pk 8 26 0x2edc4862a2f0583782cb158ae3dc10d994df19ba9ab6c2e7190476df8d78be831061dc833baac11060a4b116830704dcf61655db8d517bf1c76dd42b8af5705bfbb69cbb4f68f3a0be070ee7457bb0ebf2d393dbf37c2ff742985c36f3dd53ee688be6f8cce314a4f1550d83149b6b34538a8f65abe437568e4f5d93a0e4eb514b2e2ba17580ed0f5e294e30b875d64642c41d9af62159d5b9196d9f02aafb457d70cb6109428f51645b20b69e75d65a199886caaa3d5a0f45acd0aff195be7a8e82c0abbe1)
(br 121
(pk 5 16 0x4131915db7e2d4b86d3e052bc5b42f5905542fb705b37)
(br 112
(pk 8 27 0x2f599043376fb68bd69968a380e2d2942db6ea6a4ae14deda8f68457ad34cde55b28f37ec2941d362f538c573d608e8d5be3f120d6e6a422d218cc3bd637ce32b8d80a24bf148b3e5b9f96f65165bfec1f042f31f33910cc126182e245af83ba0d0cc7ce33ec3a7cab83a6bca838fb0c359cbc8e2085cb816b98f47eb2b7d33fc4b3ecbd485e0583a2d1e05948e25f961794c285357b303f7b2cd7c2c251552bcf4294cc229db90c0ed546f1ffa9c61d2bb5083d7ab42547adc1e852922df19af073e51566c674292a906ad8fb2ce8ce8aedf02876578ae362ab50e8c25aeb1bc0f69bfca60ccee815693b221b0ceac0b657580f5f02cc2e895c3b81ca6eb6af63a263ef9230e95d8908b854b6ffb2351e4eb88b60b3ec524d535ae421ddb)
(pk 8 33 0x595599ab5cae8a530bac8149629463e2e2b93a03abbb42573656596db66a68e375962efeaaf7573769066ad7339dd35cfda6a4ed66c0ad952d76fc0e84426f0ec7b076c72bb119bb6c2eaa423a34e74a63d57d2e8aca173ba6fbdbc344c55547ada2943a0525876071dc6f6baac850c0b909a86ca61daadb60769a92d10588459948657a9ed4e98eaed30eaad5a378b5c60529f34ddfb34cf52e9f622f8e68ad738d5a65109bc1b4320c97121d35d2ee8916cc3b20b4cb6b6b7e2d55bd7ac4e8fd16af760b5ed51c799886775aec77212cd9b3d95608a5106ae29ab568de1db7))))
(br 103
(pk 8 25 0x4a08e551113ed65fb389848c7eff21c5678338bfc2e3f5939b38c0f76f0593e9799dbd18514693772b37337b33ecca5e2da055f86e7c5d656ed73ecbd736dbfd7617bfeccdb97157fbb541cc3bcf8bae66fcc7c4c38ea531293d733283624f479159dbf41138f8fe7a7d96c3cc89736dc5bb12ceabb5bd9f284883c4a41e3eb2675373eca6bb3f876841e61cfbfdaace6d64662f2ac5c844bb33f05c332565a3522305e26bb4ae9f124bbfecc4a599fac8e34666e3609873f63fbb5217f0b505bf6d75b876b5556bb822942a940a656ce8a5314a2f0e8bee11443a8c22712a088fb2f46ee538c4a17c3916ec852eb69a8719fe1d053ab2b3275a9ca0bbaed956dbbb27d550ccca82c2381f9b42a4ab46e12d)
(br 125
(pk 5 13 0x13e94acd776f04aa59db3f8de7185fc2e523)
(br 161
(pk 7 22 0x11ab81e5e053f1134b9c8892f2bd143b5b47e3afcb99eb4e1c57055f45e6661b2a84b079be27b8c8c855c2357ed02979bac5d48b72f1d2e6a21f45b78cdf95738b296fb62a909d4a2b30eafad31986c9eb77f09a6f)
(pk 9 36 0x2096eb6abba8af221b2374369c572d9fe3fbb66e338787cab93451719769e57d6e1d9be5519d664f4228ed8abda462abaa2f05a13ec77598aa7c8d647a15430d81d56b5551cdf66e4399c4ea28a86c0ab304c20738c3b69c6737d5f547756b90e6398416fcb3718e672a9be3b857c17521b5c86dcf11227aaf8447d13f1a7c66fb15ee3825da10785e62eff09b7609b35ccbb3c55f6a35b5412bb426bc2f1f2d50497845ae9e5d83c2e0bb238d1ab93a288bcbcd3e93551dabf2315199b4421c7049cf875710cdc9547193c5422972aadd7984afb15c3cfc555d8afaaba96ecde9a90ea0b6d8ab9b93d6e42ab0fe1cb3d33c54944d3a68e32a710ec5f7f1ae3fefdc09452e05872a90c5b2169c6738836ea7e22f8cda6528241d5055c3d447e6a26b4c22462a718e83a93cfc5c6658bdf62a979e99768416db525dcb8fb1111c71a313cb6abcfa1f6aa543aca07637216d8ab5cfecdc5b19cea6f03d0fc208edb7fa113414aeedda705af6fc0a7569c77559943b0e9d16c36464feb)))))
(pk 0 0 0x0))))))))
(br 151
(br 125
(br 83
(pk 0 0 0x0)
(br 167
(pk 8 24 0x7cc32b2a4e217439ecf9f39a9f328ef6ed693c9382c3a93c58020a6b89c0cca1f3717b378a95653e2b6593aece37680442f3c27cc7419daa01788e728e7936f61b2dda19bd955bd1c40cf17ceb4697b390fc49c728b14a3798366875c24d0842c6516790bb847260ff6008c9aa1516738596e8b15b23495268166159429f889a5ea1d16f114b6f165fb4b926ea4bcdb38ad9bc25bbec2a51c7276a7dceb20b7121c5cb6ef468b24e43a939d4cb2556d37c06393fb34f21499b9ed576854a35f44f70e7399c166f37110b9cda0cc2dea9f29987f615586ac14ca99db8ea14c3f38e56eed19cf3348cf160a9e4068b7e4a260cdbdeb6ab57e611df70076a9856475a3d5a5e6f52f)
(br 207
(pk 4 9 0xb30b0ec30101adc01b31556b7a2f)
(pk 9 39 0x293c8ad148ae20b8bd167f70885851cc807c080602f7d9a05fdca59a1e0883dfa6a342acd9f4190bbf55f273f40d3ebb66868749b08a7d30aac541ea600fde2c13bdb9f6c8b0054d984e9f407bd1fb144ebfa901b1e4529464026b0ebac6755b34c20f15f534804f24daa57021d36f35b7aad3b92908a2c060f39b8503fb2ceabe1a7cb575a7d1ea280456bb19309e58f01634c7934a8441af7cd2280c4d79e320167559da9a71309e4223d1587456dc1e63e2c3e5fc02330a3f4a4222a0b45a9a339ddf9ed8db9d0083f7a292705c2a067932bf6f55d97d90d61e1fc1e75d344d2f338c7af98081451ce26b8a00434b77af3b5088a3660f1ab59a5eb2ea4537725e6251cc026928eb698318666017e5fcdbd51cee8da71be6824bfa83d48612e6cc977cca2d451b726c97f52119147e70e9e4f7b544d38a9a2b08d4a13eace6c5459ad528f49b0be3c45bd41e02f103c7b83d643734e25e6118a6b70217392dca5666af610239b2172f1ad680d8a7217a95998464f2821d568c21fbd0197f5cd9ad41e39971345e2b702255d866f2610f2d72c26aca09c426bd179ead3c59b142f8b4f9384e7bdb87))))
(br 121
(br 137
(pk 8 29 0x5d1a00b28caf621f981407390ca736e0cdfb9a276966f5a1932be5ce19459d67ea0f05da89d16a95f37f778d4b71b45b3dffbf4ed423bffdf27f804df215991993fc3c4626216a8adb0193859c565fd62a9fde44da472c4f0ffefb3558989ff44d28a9a198da8c3683b48cc9dbd32bd47af9b49c6055b90a9b89ab40e6f04ed5a4b7ac92d04349eba77818ba0ba30b02c4f967fb79804ff7b208c9089d6659ff89a1e29fe1e13923961670d5d2f2ac46fef3863bdfb553f8f57d0d5feaa66ad68e6fc68fec70ca78e5d64ff685e96231ee5865670e76ebcefd21780cf55c0a8f5341efd6bdda8b1e8ad960e3b5fd081eed7b13cd4b36f86df356bacfe392143be4b335e704f1a64868a0b3f52c5f566688dfde637)
(br 122
(pk 8 37 0x20991543509a352650e9f4f2b721fe6328ca738b9d222b7be3992c4aee7aa567637a1d56b25e9ad8fa2bf44db6c79393e1efe19a6ea680c06a06f93ec73128047acd37c1e26ff25dccca1d6eabd2739ced3a0aad7461b5277cdfaa68f41edb1782d8f0dbfc564f07154ff4f5b5b66dbfd044e9f0dd58e375b7c6ff69f9cd3b70c4fe048ddd69675db8fcbadfb59353c4cd6d5ce1c5e19b3603bf9149983a1b0706e7d6d1785ee3336e0437e1b504a71a90e8bddadb61badbe19db9963fbc6fbb4f2b7390ba2715a2894837ccdf1cbb749549eb70f95db98cd08077fd0495f34b89c71c53fedccd8f9f5add152e1d9c6bdd2ea08dad381b5364f906ed4720286e1c1bcd06deb0ea0e1836c3899c685357cf6cc3fdef078bdda4263b1e65bb)
(br 117
(pk 8 32 0x2450da167b65b5fbcfb04fbb00b6c5e0f6f4bd0edbd92ed968b63db62f676d7aac9c3c6deb43df6f1e613b1cef693da37cc7338ccb1dbde9ed269eb5ccf20713cacc763cb6595db2cf2718c97a0f2619fa846672213c6e651188c15fe8b010bbadb62f359c60f568e8aac14b388fd4abb44cbb98cdaff1afe33dcb6cf831b9ea8e7d9c52e6f3118a6c8083dd76d059ffd16ca0e396e8bd9863255a79fdb7b34b6adccb3d390520bde51c46b29f17ef46b007fde207fccfc9641dfb4fa2932a3802676609a305833324fb31cf021c9fe970146e6385eeba914da2327f457cf48b90049e0d9cff89a35a6d9a513ed2e4f9e2cdb3658cb8f3ff6c4f2f079f9af91dd8d01c7946b77ed767d89a1)
(pk 9 30 0x18e7386fec53b980e55fedfc25d27fd927f2c4e698a7fbbd144ed4f2597a89d4d6e9f5ccd4a716c6ad78f4a664b7193366603adfb59baac3ff78b66a33a4aa42a4ebe04d22d9723d0b84afffb3d7673ad6e7989e649e42a11bc6d535fda442d4a01018dfc08bd169f7fab41db73f2aa2ce2b6586e185b7b0bb659b9ec3484aa2cefde68d9f3b594f93eaa5bc174f21159ec59d8e61bf67aa409f13ad08147a4f594f8b39ed971b8fdffa5d9a2f0b8da09ae634f55229f5aacd4ba91bc560316765be67b6519ad46a031ab37cecdd558b8b76b647a0ba78aa325e7a96c39959085df51eb7e7b7790adc59c9412a17bca42e43fe12c5858fd9fbef738dee04fe7cadd9b955a9fb4f1e96f3bc0ef98d57556b766e7e5559ae72dea67b39cb39ce56361fc859a8b69130081d649fda32b779461cc6f9861bd6823cc82c730eb478b0c8c6edc1a72ed1d600a7dbbb56d0e8bce3653bccc5cc6ae8b67921bb))))
(br 117
(br 99
(br 118
(br 122
(pk 8 24 0xff28b52338d37226eca7d478e6ab76a2c88448b9a7fed9cea64f866c95f97bff87775ac88142d46a7ea4359f3e74fbffac0566edc294093c7ab25ca4436829f4514b8defab83d3084494ff52ca017adee438f0c7d3e71b5f92cd627252de2aca45497904ff9f0292c1fb5135479ba4e4f9793ea6972dec96e8cfba20df1ab8076a3b918bcff259ab4eeb9ffc8f7ff28f27db8dc358bd026f7ac6bdb1dc0e6def73067193c4fffc3)
(pk 9 25 0x7a2709e27d93f14b7029116733ff5df5994d2e1f8089c9412b5a5dfc5ef825ffb20122c9c4f3f2e523529662b86dc313ff94403b38331f95ece3c3f590d358f5bd00945d73ecb076f19d9a6678d9138a3b3805a76a28ab452661f8d5f4f125d3d6aa311833b3feb3711d7ce338337b89acdff54a112f365b1e27577d128c11645952cb38d8fe74f7b8151ba089ef16ce75d20caaeeb0e469e27b9138af5289b64529e752471e5e0e43f1e7014894d863335ff9a8d72e0089b9d969782711fedd353f14d914b4acc440120ffe3c51f2e4ba92709b9d652eb542b88a93589ce22683aa4f9e876c33f3ff1e0a358989c23b663c7bc1ff7598f97619676ce2cbed0e4115208d4a277025f14971364a11228e5a54d38b35221a4c59c5e3e5f6b265ae465cfa312e8ca49c97229ff021f9e8a5442f25c9a9b6d8f61))
(br 160
(pk 8 21 0x1d4f90223dfd84f53171f85725198b6db45a5d23731f1205a8a69f0b8f7fd2c51ffb389acb912a5cd5732b057ea4538b7fa7cf063f7aa1f20a783977f89b7a2566a7cbcda9573c783269fb2f8f9358899aa6b48672e3f279fb2fa8f0880823b613213696ef714533fda89684b39151b99b0dbacdd1cc57e4f3c18b386b3f1cc675aa1d55df20494b91494d5ad26ecf87f22db15b086615b0a3)
(br 167
(pk 8 26 0x369aa94884ca7ddaf6f42ce4e8b1a958a67a3a26d13c94ff7c8676e7be9534775dfb251ff92ddee52b545bb5e73fd3c842286353f1a90c849e5739b7e42ea945621c8b672f0f584ed25d4899b3c6eeb2ce69f2dead530e58f7ff27d360128b2c26a90b30c8113a7cea5129488dec6ecd5f4a27f29e58837c8c22e8b0585364b92f354acb28a9a7f138867ed9c57409fe1654a2e33b502c4ca4d40b3385c5b04597bf4373)
(pk 9 25 0xcf7e7bdb8da5b8398634830bcee7fe3c02db0ff430b9280b14a67d83dff29b176c278f09eb8b7ce03b1f0410ffc164ac7b81133de285c025f1fe7a7db6ce27dd17167668db4787fa59e8da7b31ef9293f0bca72cc78bd84530b8fc5edfb1fe78375485b1f2e260710be45b3dce7fc3e9fc9e610d13ccc338b067fe6d4b8b9f3d9651ed61123766bade7a2bdcd6cb4b858222e351ad9668944b530880bfe071a9ce7b043d2d92e7ea40514c6e7187fbd30b813a9f65fa48b06d0c6b8f2716d219ddda3fc97528102d36111fa2cb6979a4aea62659de85ea36e16da5da75488cc59dd116e6e94ff22688568af542e8b113dd01138fcc32f14c1c53579bd7548bf7356d79f21cca7961ff59ca4c326a69ac6b516f4512fb2132f9721722939ce269f4b91285e5c514365b506b2fb7619f))))
(br 103
(br 155
(pk 7 36 0x5953e7977ff64af3062b2e496ff67639bdf488f5eefcb2e7ff65eaac4a669358f39c2d5f5aa5132a2c227fac9fc9e60d8f668947a6526691d0f43cb26ae20ceda4f70227ddb1ed77b98fa3c64cd8b3fbcf659f92e0db3b5d93dee753f0781cb945973329139d4ce72b14af4e238b50c967b307f666a0f2f9730e34f4fab9f3b812f36ce8b39f2d6ab491664722f84a7ebb05a3)
(br 175
(pk 8 29 0x14a5703c0e4d4527b5dfb15f87755aecf32bca8e66bf8df33917ae30227abccb6bf13ec9fe727e5c5727ea2b87aa9b355ce41619d4a7728b0cf9cf7a49f39c9dcc57f025d85e4f393ed2e4bf38c89b2f7a5d93d84d22f6b0bc8c9ead6f5f33fa5c0b19d203bda2cd3689470737ce8a052628e26d985988c502bb42e572e596268cac9aa5c8cfcff4b97245bfc0ad779ebb2c9b8a66109c539bdc956b951e2cd16a502a7d7a936f3cef89b93d5e7ce12baec8ebe77acf9ce5739ecdab2c4ddb4ef326d3e7e13d6e7ab2df859e881fcfa5313494161724dcd596205c697147668e435e79f61a3f7)
(br 187
(pk 6 19 0x9f052fbf024a9b0bae630cfa5e65f38b4a37ecd61c9f9ef158f057d3fe6b2373946ec323969309ad144d9fd98721e45ed917f3)
(br 118
(pk 6 17 0x8d3e6acb329c41b329f8978f0b93f3545b31365e57c7e57051372e1f879c81ea21451b6d162cd23ff9aa5)
(br 62
(pk 7 30 0xefbbfc798ccfeca49b8cad47346a95c089adb07aaca2c7a2914d5dc8a3f830ee4e6da36c9b7fbb9788a3be628acc8d9b9360f2789bcb0e75ccb3d55b1f39e03e92adf895646b36da2c585eaf)
(pk 9 32 0x6f43f4672cd1fa440a5732ab9e5c9368b59129cffb2d8f059fed445395e6176d83ce707a88bc396963c5ecb3d16da283fd4b3f98ab7aa8d1e2cce4a27a979efb60e7d5bd46619f87e2f31ffb93df363fee85be1983029cbe67ed444de3c4dbd58596f8c577dd02e9022b3ff17ac96dd246de9949b4084aff6597985ccadb45acc7e961f3b6faaccb67a6f46a2e25359f6976685e8c471655c51367e2ca6ffcdee99f166617bb5d1649b9f7fe0f65b6c5e6af99e8a8f0e7cf1867af3cc1be66a5376f187eaa2653dc3925659a8bcede55a892f161ca4dcfb462dad59617b4ea66556b4cf8de9e9a926eced65ce71b491b2cfb6da5c1ef99445e170c3f742f9f353ed2e69658be8c9f7e2656dfa8f1075dbe2dee44d8725edb2332af36f33dea50a26b9f4bcc467e6acd38c03e923392ac2979e6e4ca7e204a2bb3352ad1fbbfda474ffdb3dfe62f7b08c9e4f978eecb392f33fea53ffe63d4bc3db6457bd99662f3f02feaf77cc9373fa8f6d9f65e6e0566a9515a87b91a98455f35fa979b8154a7e2db511462c4f7027b6591a2c9b0fc4dffbf6f522b589e6387b6fdc3f3de90fc3d8a1ec5985b622fb846cc9a23519f5d1))))))
(br 91
(br 167
(pk 9 27 0x854da719d763d1dcc20b2b93ca3ec8ac33164be5f38d4be17cdbce3cd1a9c63a3928f7125e9a0084d95d1e7e46ef500928b266d3fe15cbe7898e33bb52e71145b384f7332610cf6453b3059ce564f65804f23fe95343a0e83ad47768e4f3f27c0e799011c8a786269ec28fa41639b1354ffeb8427b2fad514a3d4b89a3d89c5f170092f1600d349fe732cf27e1fa916ea6864fa21d73b7a2cfe5aaff3f10c9c6145aeca73e567792505f27739ec16b217f0c279f3c89bfc330115d49f27f8e9ce532e54a7ea6b53cd87e34cfb9a7fd4a69a6879b061c99a269408143fbe973fa29f0b87fb549c57009984ea45ecb9fe4c2694899369f1384f6afa8e04f653a5f4451ce3774a20cc04a2267b7d1710ae72ad76a2d6d1fbfc649f5ecf57c996025f1c66b92abebb02a5c7e39f4afa98f53e4fe589e51c33e93f8f633d5885d442274f814e077e64205816bce73)
(br 160
(pk 8 26 0x4bb5ae6b76183db38b90538a9aff12ca62c4b3922e28a2bd0bd254d8a2f14535a08fc1e2bf3754d2e49b038965d22c7c9714d2def84ce61d53586823f8b3df511149ab9ee0547a9a4daff19c47e9107ff83312972816b529d61ec5619e33e7f9584c27fe5f03cbcd47b81668e4bd288cca69f1598626335cd17fdb6f22945826a59b15b6d722f383c61253fcce429127da8a63d355c8f6563d8e4be07cb8f7e2bf6cd48a9a823ddcc8bfe4bc5866964126524da7cfe7d04f8a5e9ae69484f0745a99a586b7676cd251356a9fe69266de26bc96e252f8439a6617dcea24fd1e713fc3c532e3a94bf64fd1e61ffa45165c9f8089b078d6e7079720503d799fbe045c9f87b47a91986b52a21fb74524d17cf62b57)
(br 118
(pk 8 30 0xe7525670ca4dce911383d9aa426d6b54e21335a6c39e044d84a733f09a2bd69a73fccf52eaa9139acf449a73b4808738f04f14b93c83d3f47ff8a65d9657cae2e58121b4e78bb4eb42d46b7743a3314e90969a2399d12f4e241cd73a441eeb4fff94cf251008ae5bfdd0949873e055283c4d288052260c0a865bbac6702aa5306719dc83dce51b257dd405293fca626a697acdf520d4a8b27d9f3fcfc4f012ddb79833b938c53ce0f8ad3b2d2e7fed9e9a7c3)
(pk 9 24 0xf4dd2376194dba8f2e426569122808672b98356751e7b454f6bb1ffe971486b3d9f59a2b008582f85f9e072c33dff147009fc1e4f2e456a3daef3d2ea629cb32c5c133584aa46b4db352e7aed0bed8533d5a25ba58146714ab8afcecb078978f02d9be799b2ed776fa9864b1fa9a4cee522c79aa2d643346a57a93ed73c7a9e9dcaa5268f7478f10af0dae03fe22cf42c1e809993e8fdacf51729a1763cd68acb0f015166b972acff7ce7d3b938d6451c02427f0f4c83c3de70f49829ff9e81d644a863f53a46a4375b3b63ef57be7185c1e8ab28b5aa264e01ba95726c72357b1f8d49cd23b809058e00565fe28936a3f322b8d4ac1786ed229acff522714b5535163f69568021e2651b702609eeb749b1cc5307ff14fbcd8613d7e009f96e532b3fcbe00cbbb42e3c93bd6ace7cb9f))))
(pk 9 26 0x30cc25e975cd8f2709e7db62f8f41c7a55a727573b5cae0e3fc67028be8b05b1e3f39ab0b252429755f9ec781c9f2c27e9064f26136f71ada03d1e4e13d6a6e518b709d19967e0b2dd495cd20a827213ce23f273d14dcacdf328edb17d7987e6deff0bc8c07d273c08537128a2a08d4bc7e6b07a5d8f7fb6ea53e47361e516c78b3d905b1f3adae0b4697d234859e8a5ff5633dd7cabcbf8d7d5388c9b965e94f08efadbc523f7f9d57332fcce714d8ecb5bcf86ebc95eaf8149e6b93f4d98791c1bb97cfd107e8c3f526a2713d67fc0b9f116f3660e11c5a7dae82714ba6e4656d599161e273ca8808d7ba914f49e5f4168cab33acc4f32612bd5a29351f92cf28a6b412bd5a4e57fcf385da514e27935b3451c5611573d163d1f83f416935a9b314878f1e049f273d8fe317d3ee759272b9d55a255343a3f692f4e7368e3788e727f509d49f28d8f1fb52166913ffb262b459667a7907a3b9a0597ca6cb8d24d4d0c97c4427a90b65f46458f6d502ca5ce1e23cb389965cd083dda75159f89c35d227c78084f6de1b0088f0da4d2571387b1e72febb))))
(br 113
(br 140
(pk 9 34 0x5fe7fc2bcf152ecc3731eab39f8906beaad77d3eff20c5ef01d5cef325bbfb472a9a4acb34f3f13c82fea677bfeb4b77b348b8a4d39fa75b385d14dd6a0387e9703bdcfb0b9a95fa4efd7936277f825efbb306697b421c67dfe170181cd79beb2562a2bd98bb3fcbb509c2bb259c7f5e882a6421b2b8fc0e8b2ccacb35db52a82b8ab3569a95f485c5498538a3fab14c9fb725daacc7e64535b9eba93e15a5966c2b22aba128a85ca4d466ff2dd66423d2bdaf2eaec9e3325a9ed8af960f42b2b2e6a163ec7a9f2ba5c9f75876db4b92e4e40a9ad787576d42a3d79ea695c2252164f3fcd628fe6a5619a289406cedfe97852dd764f4fd927dfe7e1289f7d80e4ffc9e5dbfe297669c1d3eb69a5ba8a706d46cffe8b56354f93fe793cf552e29d1eab019386aa5ffb67f959fe7fa7d16ec9e7a7f8584db685534e28203bf8d6fafd8cc9e3d1582c271577bd0c4f89585a77e5ee9121184ac612a17458a64314f76a0799c9e332b82d9634976ba7d66196dc592c9f171b64a4c6fbff7e29a2e29b62aff421e0c944dfeb217159f829a6c4dff272e63f2589cff430595da817965f)
(br 112
(br 99
(pk 9 28 0x1fe867fd9451cd4dd6df8a635e792c14e2acff947df00434fe41a5cf6527e7d80c6104566ee142143ad7b4f3f7621ff9ad362053e2dd4f1f17cfe7d93e7ebbe4b4b80c8c29a93f8b38db9966857122967fe2c59ff45b7c8569018fe8daf12d5c07432deccc25614d662fc51fa5d2215c29198508547e4b03a44566f8222613bb3884c049bff35df6970abf98429bea19445dc57e5f32af7e613f9e8079f1598616085cd480c984e5f3ed2e5b992fa566fed8835289c069f237588c99027c5b3aad147a29a5b7e2e27ce66b7f85c9685296bc2c6afd18068a6f5f65321bdc0a2f8767ce2a68adb601a457d359f93ffee04513e6d480c7300b812709c8c5c3f2861a32177fa314f81359309d2c5745005fe6483b302c56d390adc3483d21390a789c4d6d27d80c73da70e84ee895ee0434364b7f8340227234bdb9d67e6f9a7077ac53fc8fce886d7ceb3fecb4e531cd6e6fb5ef56eda804d4196e5e0c363d37dd620ee67d8da2b2a37da435ead9352bff9140c26ec9c4363d0ec0226fac8ab2d4224b30dd86b176c3f26df109a4da99fe7f998b36eac8a4b9ec973fa180435f300cbe542c55df43544ff131ec7ba2f8f)
(pk 9 25 0x9e757af6236de1d0f96a0220de235f50ee967e7e6c7b1cf0c9671f2df0ef4ddbf34a10ad7329a142bfe46ad216d9ab7f6e05bfcb6ceb08e2271f3d792c2ef64e808142732df8384529b6c06ad36f3fdb8b39f228ef7560586404036aff34fcf1e1f914cb1edb29fecfba0096dfba15d592cdbcf1167b73f88d7a57005843dd1471a276cc8c06d22a42df8fe32d36e7ec648756a6e6903615fd858f260ec29c0f667e268b4557c7ab375ebcfbba43446f89b8a76a538385d4dce8abe8ab22f84dda54ccb4e6934b5551be69b37f1fe02c0f6ca23685da71ed3d5914ae77066f6dfe17c7805f3676c7cd47e82b2b37b14c7fc78d27c347e788db3baa874c7d376bcdf593090d04d4aed25637e37c16356fd4ef909b9bfd755991ad371b48b1d1e6074a5eb693d8f5a70d1dc568ceb43ee15a3f4ba93e50a36b5e5789c061b0ea74d48629f657bb))
(br 175
(br 122
(pk 8 29 0x46fd8fc549e274bb1f2e577dee6bef5677592c7a555ba2864a663e29cfaec27bd452c889ee541ea5b3651e4fdffe237f16e8f4711aadef93d7d1e95ccdbacabd1d2e555b92d1455742e99539fe46b7152052e841eae4f7ffdb2be3f3ee7e5ba419d7a42974e645ea125c9b25a089d4e3b8e0d54138064db67ff71e7c08b28d3e813ddded2fc81c772059b3f36e01c1d9dc78a0c847aae89d76fde5eb4b5f76d44638dab6c55fe9fcdc199f21702cdcdb218a0f150b)
(br 167
(br 56
(pk 8 24 0x299f63f0b976cadca9a9a4336436e67793c644ce6c4e015aaab7c5c09a7f67aac8fc3b35f73bcb76aae5929df44344dc0a147e5aa408447e970386dcdfc266e8bb1f5673ec57e9f5227a42bb00844f9cfac8ce2df6e57dee075aa5390b5cf732911fb57b98b7dd9ff3e4d89e02b24a19d6e32b2f72d5016a03aac6417b9aed649d7a0776e571cc5bfbc6484fe5cc98b78bb0817b2fd9799abd4fddcc4f2c1d81cb36e59408f556cdc9e53bfc5b0b)
(pk 8 21 0xb7174ad927d5e9eceffc8641c32d1dfc195bc9e4faf566173d02e1d8d612df2cef5baac7a162de0a7641cfebbea201cb967d4773fe39b9f00c57e9f139f16afc9419c66c80dfb219f4170c83b09653e163f9f89e33be69f131bbf914ab25381aea94ca705b4ef9a7c33f90c9e8370ecb783867010d5e8d49e072b82ec23f3fa7c16191df589e53cb04abd16f204f43233aef48fdaf5aea705be8936ff65bbc7f57ee5d9a4ffb2592a1dbe6b7936056b95cd77ed6a975a38d8a24e199f0736b8769f0df7176ecf71b15fe60d80977657a1372c65daa160cbfb089e2128aef808df8443641996fbe69f13c53737641621779ec348116710216cdda8bd3d2cdd9649fef5bcef4fe5825338cb0839969f7b9727ee3))
(pk 8 30 0xf0a77def2beb3016ec777cc68c9f32e9f377828cf597704ae0319b03e9069e675805dd25d3e037ef2d3a77a092c01b744cf89e2d4dedb815560f4f8d49ef72e59b8d0cec277ade59a7cb74b63eb24a0952cc24f5d9ee52e35f73d551e0f59018393e83cfb54adea5c060d8b0a3bc4e172cfcef02afb5a79e1107a7d5669320103acbd8020cde5cf8b38f37e4c235ae9440794cc0db96fb301eeb9f56a0bf6e6c996e36192171972270b33376e4d73199eaab3b50a6cb3edefae62759b7971a8ecb3f73be8f4594efe2a25985c0bf8a5cbd3753e8fcb3530edbf167591e60379e7daac1b768b276e4b8b9737b7b9c6cb29cf43cc4fb60b)))
(br 91
(br 210
(pk 8 25 0x9e02bb09928fc968627d3d2f922a617ecc2a565d94a37d765be7c134be2e13ca71dc942e36aeec8a94bef7fe1f908a8556f4126c4ebb8b0fc0c822fcb8a2fe33b2c00cce97f8994e4d9743abb6a278f5ff153fd0c06152663e2e4af9a7c2fd91ffde914f9f13d84d204c80c1cd1dfc3e2695bc5c439f5df69c77347bb2a90a9964ef0b956acacb39613665a85751213d8d00e5612bbc5cd36880e846632d701caed4070efcc5e8cd9e9729101a2ca2b35ee84a35e79f119efcb3966746136862cff808ce21d58a53e6f65d2880d167fc789cf2a0bbfdde4ab215b592e5e9e8078f0ac04333e23cb27e282f164b00e085916271514a3f8597576339ec43550d35db)
(pk 8 29 0x464cbcd3ef3d4d6ce35717be13b24f805dca5c06235115857660d89552ac94cc2ab2792c563d131b504bcdfe2e029daa88ba9a1a7146fe7fb588c9f432acb0980cfe978a352bce9ae6a3d35a292c333e8223437fa742c1b4be2713019aed8161ef8bfc4cc25ea9af51ad955902134da7c9fb31acb82e56219e96f2ca9966fecb0c9affebbe27018fde781d3257b52f4322e1e8c9a5a99c6933958ae271b108adfc30f7cf93f9614a177fa99aeb34b8bd9f0bb2ead18d4596a86b34b3cf19c78863d8a1563d3e4b357fb2d149f010b1363f2f47a26944efd5f9fc06b34f85d47b2c16970071e8a0bb52f87e9f3519d76c78a82e75b7228b))
(pk 8 25 0x6ae2ebb534d61b25c9dc9b8444cfe128084e4d37996e4257009b40b8a094be1e4d87f21ad5536289a51359f61706d1c28d6741a33b32ef4fa313fded3765da150d143c4a5197a8f356b2caf0b8bed2d76a77a285cda10cca9c294343636a14ce5d91914a8ce8417da82e76446a5cc2e329f46f677804968aa6e6126c22deaec36cb0b89c4f1e0585cd76c2795972ace6abb2b87ed66da5a7c2b2a0f5b90abb151e8062d9896434f9022f8442fa6c4300d686d5bc4d902205a96f19c2e8c0a1ae1403ea30bd8869f27ff)))))
(pk 9 32 0x11bfc16233d450d8045e2dcceba0f558e8995bf0595ca74155807ab338163383dae8aba5981d0e68167aa3610e4390099c6f214512955fb083c5fa42de5b34adbf559ba5bcb929d644c5bc5d16537eb1ecb002cd3faafd62916ccd28af6233790bbc613f09ff8bca86467078fdfeef004b6aa779ff6e02a33d4bc2b77223420951eb84e2d56059752d2e6ce8bf3c25db8dc324e78bbea7fe905d1bbd962a36725159f4ce651fe177cc77ca6072563c969707b816dbcf658fcd51b9300ace44eb1e92d15bf4eb2dde7cd944e7cfd0de659981cfebebd504aed25bc301514edef99855f1928a2d3e3f1e0cbcc7215b9de6d89c11f9843a2fab0f4561527ea55a305c4f49ec37b8f2329c9bcd676f3cbd4b9ac220f190ab8863de0c2c1eafa2c97653a5907fe8777444c847e0229bfc3255147f663fd66b70700aca2b48ced5d4744ba46f98fd560115b2cd4ab45351aed514774fa2bb32ac2c0b465737e64469d59dbba8fcbaa7da73b97595eaf9948442e895dda82f639f7)))))
(br 155
(br 103
(br 137
(br 160
(br 140
(pk 7 38 0x4e1b671ccdd4fa3bebbeced8f8f4570e4210fc21b939b0abf6afd3e926e419dc8931332e49b7a92e260962ea9138b7a6b4f9b7167e88b9d9ab981cfd2a9d1efbab6de4fd3cbf986c209a5b35bd159ac1df0ae6794ea7915549f3212a3)
(pk 9 29 0x2a39bf4c2077be5c9f8964a51298eb2a4b2897a24f2651598f8b7160afc67af8453b026a038fca5848fdbd09be46533cd8735c8e487ea3dc6653db3dd35f0cf9b325786cf4439be61c71f099aba1921f3dd5f6ac79b7210e333ea196b1c264ab4e9df721d86194bef3073d3b0d54eb2598157c645b4eaa3b106cab3dd86f7d77c64b7c3c92e655ea6b0ca1d19737aaacd6fd19eb13f35a74f8fcaa429d35911ae96d3908ef0ff3477dcc4a587d229522e9c125627a3eb12e7c3f2f5156fde63bc76c083f1315f70b9e9f4834fadeaf9c150d96c643e81d862ce61234f9e4566a8b4920ca662f70ed56b72a9955a913787a24b92cdd7728b088f4f8bcf04a88377bd798e8afdfc44d4f8733df267edb2f42bf9d21f7a77b5896f277874dbf343ba5cddab04c48c4fd9adbb78a7a8831eafaa89881c54776f4f2bbe6b0f9261d43a8f0889a69d7a4971b7a6b3cc54f851974fa712f4e35df302de9e4d6c34fb548b347ffa1f9975))
(br 166
(pk 8 30 0x7721467d9ba4c4d6132bf26cf29f4bd1cdb6460b7694ce2cb12bf44f90283039665c16552dfde538eb9622ba94fd663a4973bf3bd09883eba223e139cf9b77ae874ce3d5d5e791b846738d9dbe51b81bef2e59ba4b7334ce4a73919f27946ea677b37b4a9ce73c5317f1759af3ddadfc39e79ae74870cc4d9a1387328afc75af86c7cb2d0894b9df9e277a1c969112b2d042c727ecebb419b3b4ba4a8bdc72ba13e731f4bae6711590a7d12b2c75cd2e4a6ed2a2e654565ca7cbd259444ab765a499cb44bac421f0cf677263faa8e7451b909bf2a01b98e1fe8abdcf157c72ba43f6a4784ced9a1b489729f1ca75dacb19d24966b93d219d86df82ce242e725dd427c219d727e4acfd254948ed8ea7cb353666a1dfc4f93ee2b9bf8a8b1f3112bd5189)
(br 172
(pk 8 28 0xba2e9563a20f094655bf84a8aff8d96b72d7edebf6772395969cf3af870e326b3bca8baaa6b94e7f55efc4612f97384f3f8957d454bbf46ddf4de6261c7e6b15118556f3209618e5b78fe33bf778feabee20cfd8dee896c4533a53a338d22b349ae4c2bef57eacdbc498b7a6b19c13ab19c8a5cd22338936fdf9bf71c7866550d81cd6e8877897c454c5f277d931ef255b08acfa4c83a4bd5ce98f092681313570e45049cc1f963e2876babe41876772375)
(br 159
(pk 6 26 0x73abb987d7be42a9456fc9d45bf7f7ee62d8f475623e4aca6ab61930a3730f144cc264a91123ab0c662255b0b7a792ad0ee7cd8a5c91aca2d2e85)
(br 178
(pk 8 26 0x154b975fc44d3f92dfb5589607f9ee365a5dd5e4727fd25d218530c1e79e112e2457f42bce2d9eaa743867627ae69ac79e4bdcff45615f7d229d0ad594e3b99f28f87658a2bd190af3415694fe6bc99d92856d60b655863e2ea65c3826371732b9a63ed61e6764fe9850b02b5679e25868716dfc5730b42b353efd2afbcc96627e7eb3455642a7e1d29a1f7a7ecc52e2204a7c57ac2592e30e99f36f853cf1907fe45564d7f7751d589a70c40c3894a65baf497cd3df5ccf425893f46e4c9f07bf2e1317e8444d1bbdc7a1e958b)
(pk 9 39 0x66a3709fea3b8de8dc7ae71d44b34fc630b34ce1bcfcd63c18969ef7e9811f87512d2072b1c5ad9d98b0c9e53b9c5b0adde67185224a38ddf065d43c19ead8e6fd9d8f6e61583d891931c8c7eea3d9112b0c5b29f34770b154f7325398f339099dade46613a86fcf049de5b7f19ac26e8fceafdb1f2de0f5544bf44db58b3db96e2557d755736763998e42911e8fcb78cb1fb38079dc9d4b7991d71eb9bc1899fcc4845b1e8ce5be6bcbb4339fbde3d35b34d25691f7c91668b663a373cae45b85bad9a6b1f9fdce2db0cb7ae63d128af691315f78ce8dddb648dc07985fb79e7f29c33dccb9cd12815b396f173645b466b1378f1f8deed4b845fb9676aadce251946ea6542b591eb1ef71351e113594dfa79238b11bb0ceb33956ea57ae619d6f16ca8572c05db9f855c32266b2daccb8b4392c267c75a385))))))
(br 117
(br 160
(pk 9 29 0xff094221d1697a0f4f9dca37259d62c0de286bf6d91dccb97f1357021cff995cd8b3814f24d2e3c8e7247f1813cfabf19b16a3c225ebfd14d5bd3239b3352c0abb493a9f9a49a5f46a6619c6e26b37f46bbc8244f3f3549029ba96d9c662684cc87e2697a1233de8dc87ec37e5735d91b7a9722b2a3719fd119a45999dcb5fa2fe8c9e4734892324e23cc534666934268aced22336b83c759246ebe706625aa88114f8afcc086e4b91ea44fd24cd1728a5db1cb7897cd122666c8897529fa37b99cea613515443f3f8c1eff228d78a7e330dc9f8897a5cd8967d11dc669ef76684a8c1e2d4f914b624a7df57a094fcc8451eebf352796f2984897512eed99ad13d8989bfa7e47e894f97b2e8b490f494831937467029183c4c79b9cb39fa29c9795206cfea5aeeb3f8d755f16c52eab72789994e6f3fd078f31c9cd89897ee4fb7478bc8a8ffb6a9f88743fb44f619053f49ac48b0940dc5eeda28bd252e4f7fa6a4da917bfececdb92273d3c3c33713fdfb224b9a8a629925ce635c655692d1c5b0d87657ed8743cd952eff1c986621bb49751b873bb0f3713dc14f791264912a3e1)
(br 166
(pk 9 28 0xf5266e972aff08f30cdc089a9b2d2270858ac57ecd0a5e4f6bbec78ba165c92d962b6761265e681f4824f52f7f56f06565b57e7366e81449315f89acd193cac8e894a3ffc7ed4abe0eaa9bddf931357ffa6059665b4931e6cec1e6a4397e89f089228e84ffc596e89bc8a4967c6d9314d143313fa9112972ff14bcb2cfdcd13479dd8db66cbbfed505d6fc3609d7590e895a49ae715961fb12b2eb65931ddbf29dfccd3305ad5e71ea25c491099233545eadb676c7c245230c6d5f306cb4b8a765a7dcd676c7d9094948fec56255aa268a6f2712d04d1939b488fe364cc4a972f365b35bd2a5d2597953b3bdca72bd5f3b7afa5e6db3179ebbec7dc0b2c4adeb9dea9728daa7fb88f44652ee7669e4e24c52fe4facd0b39c1f7859b98b811289357e5cc4bf8aef8e6656ce5c94c56251314ffa4a5d6a89a7aae05766232795ea3)
(br 172
(pk 8 22 0x144fc4221b81cca3cc0adb5471341e26f7fd65a444f263326db6d73f4483cb753acf087a0f1d2eca8e4cfc792f422d9ce13c9331cfe26a307fafce135d84d183c057bd2325dbfc4cfd127e87b9ce21febf6d81c5b09b6f5c3bbfac918cba8b2ea3ca36d9687e9eb2d67848cc713f48e15312eb8a7479763ad907f384be77f2e6e72d0b7dcc4d96fa2399f84cbd7eb49a5fd960f028914c8cca9)
(br 201
(pk 0 0 0x0)
(br 190
(pk 6 24 0x33429cd2dd4cb81d2279e1738bb64979f08918942c6ea44fe9f44a113c8fd899b161d676bb6f4a6c7816a2260f)
(pk 9 40 0x51f731251773d1b9d4ee41ee0422cd7e51661fe9e4789fec355bf58f2ef0dd9c22599b862691679253b96f7f4798a2e1c79c20a1e7fd16773a463c48787a281694e783cee4668b351b92c99e9f961845a59aab1e679d73fc7bbf9b77336f298959a0f3d55d8919a451b82f9c7085995b3bbca60ddafcee5bd198444c0b04d1ffa26cb8139cfff134c4dd12cf8165a13e0514e6ca72bc737a9811dd5f1949ed8c1c59440e05194f35a27b1ec4c3c8b226de687314425fa7a41be6a8e7feafd6d250c1fef9e37fc3ae55bf84ffd26825096bf51e5dbe64cf6097f79e0f6b9452c9b16f9c335de9088cd3849628b64d96f1c83c227f7919013cf9a04f0fe85915a4a6255470296f134a773b844d740b130f7f44d038c83cb7bd4fe12539f2e6db2d384133e39b1f3a81c7adb6931d77c963b9dcab3aecb794c5a11668989a5ccb82505aedfebbeb989a534ff38a7c2ef46a4094b4f8ac4d4faf3d6d4ba459a11078b4fba0886e44bfdbd41b90f39b54a0593fddbd22e6bf44d1232ed2e44cc71dd496f04e3c3b9ffbb03895167e7f9cea65bcf2334b825468be134fec5367556d8a69cecff9179e2d0b76c5d624fa58bbfa692b3fc3c3d1d094fd8f05d9))))))
(br 125
(br 167
(pk 8 28 0x1cda7d837cccc59a2a8e7cf9a27e255bb5de7ef50ff812af26a5c8a7fb26c22cb4fa5d3727e20fee653b260d7d308a55b4cb0b5215de8a67ccc1951c6a56d1ca897312195d9d56eef3094c9335a48b790938ada4d1d652bbef659de7e8b0ec25227527d1f84b3457d525bd29aaf9c3494dee054dc9f8f0260c7e543c0b078fcf316ec229b21954c5691327a94ca49427d60cca2aeb1ea5d4894e261af342cf92e53a4331627d485848543f843cc5848f307bac615952bd)
(pk 8 26 0x6a15058ecb314b30455aadd5638ce20a294b4592e565557cc9579659293d0892edeb49c5179a065a998adefaac51f2f0a8b1eb7ad64133b6b0f14d98669d1257f9c3212e764d94e3d2e4e2913367c2a25162b59558c2075b8b7cd38deec348860dc69f752a7a2349530bdc24a5f216cb0ae14fdda5316645bb7cadfbdc2290b79a74ea4c8ee8a30e1987f31c2a5a516dcd2ed7f064a8ee5eb1e5c8450a12cb451c83d54d3848d4b2d60f1e84a0a961b1c0da2b498f7633561adfc53a5163d1589a71658eeab31d86a737ac33f949f8d2a6c797a128a618d97981cf8a744d192d9c2b7f706dee6148f3815a0cc9a43c7a238fed3a223f214972a127126885331347ed61c67fab093565ace1866e619523ff3bac9))
(br 121
(br 167
(pk 8 27 0x51195e587c9bb2df442bde5e6debf882a539f4e6e5c5316779327ff63cffa143213caf49567b26ff0c331bf78d73731c52c30cc6eed9b91aad51e70f6c3e4c93ddac277b4f761757693deb797630adf560abd58525798d863990e8d97fbd5a4c27137e65cef7ef66e63b7e5bc84de6614959129d169dcf3ebdd96eb6956db4efab18eef1d2bc3256d9388a626549f91179e924fec3526ef2de4291ff1855e3e25e63dd22c2c6a3d15b37638c30ae33b59baacb2a632f50598fb60e6589164c3225129a2c4f8dc9fed058f42596c34966e1e5b43f76d9f4647d2f37f8677e77877d6ad30dd6e7ab079ecff1d07452b2957ee7a84ed9d6fdd473f7da4faefbbb7)
(pk 8 26 0x73efc616fd499bd5bdcf27fe1bb41f5663df8a250ea986d4c3ff375bf61388a61eaf98652397398ef7ab6595f1376208e549953d6459a9322ad48a98767162ef0e14612ed498e42790eb0c67486c9e5bdbf6584852f6979906ca1dbc9bb2dd9f88ca27f68e669325e6df906cb9b907866e9eb2ca72693d7cc5b748383db3deab145de328a617cd0ae30c7bc71bb41259e4c27b0ceac833f7372ec1ccdd3d9671e185bd7767ee618e8f2e761bf514c4aaf72d122a9dd8a76606ec3409afbf2ccc986128af7195df78e766c66f7308cd5876de4a37))
(br 77
(pk 0 0 0x0)
(br 113
(br 120
(pk 4 8 0x16ecde6db8cd2c07460b2bc363f)
(br 102
(pk 8 22 0x17457efc770edb6d1cfc918a82d3eb2cb6f5b677a11feb80398be6964f3f130ac876cb267cfbcfc6b6c104b0f26123305988162bf2a59b586a7f3d4fd0acb3127146f7344e7cbb1ae4d85b63303a7c57fc65a359965a95bfe3060e77fa9fe1e351b13eecd1cee3feda9eb0074b7ecc2cb21374fe4c77458f56577d4cab3fdf5567f4f8768235af37ee40ead2aebe236047e5f76fbc337defc4fc604efc74268b6641bb75353741bb4a145666ffa2c6a2412faa7c269b8c23adb5589e0e7faab2d645498cc171b8c24168e9e29ac91ebaef8ee6bb7e158ec3a7b22d5bac9)
(pk 9 28 0xa9182694d96db2d9751425489f666a16e487f04eb613ac1ddfc88810735fdc61416ce2dabf7601f4a0a7c3f0dc5b57caf4b35c9b421afa77e6a5120df95698b2c4c532cd72b64663d1b75f1b04d677fd66bc937e35d3a337e3fb337e0cdbe37f7595ff75370fbaebe964cc9b1368d0866b3071022b26d24430496c7abfb38af10e90b1086dd110b2c3657dab0914855adb3e48c3b25a481eedd4091fab55f6fdb6ff42b1e0aa5bf6fe789b79c0a957c981f68ab59eeb4873c667ee7d9715d4a64f077052774b27b1fee7ec4bf8fda475268ac91669e2a0b4fb7e0e0935ca42d19046cff4fa144a1d9493646d25470b5515aeb265d5b47233389363b81c7eaf91ddd58165d88d49ad666ba4bd13d022955f26cb3d737fee27f49301d2cef6ba2b2c96f3d0584d3242d8e99c35215d8f5963305987bc5637)))
(pk 8 21 0x2cc4583bdf14d41347467474f98a9f63ca226ab7bc49de1d7f1de7ffb197520db94c331e637874b766c29e6e25de33859f78760f123b984feb719759215f1dba866656ef8d865b87e1bef7b86bc37ba9873c2999da214a33bac989a5bb3709b24d6ef788a751c0d8edda7996f5f3bc7e268392253497bb0d3eec820fc49db8ee3927cca9210afc1531953987def73373cdd68dc670eae854670ed9054cc3abb59a49a9444cf25eadcbaa8e5303a3)))))))
(br 99
(br 121
(br 140
(pk 7 36 0x23466b0fad7a9a557e80da6c5bf37c963d15b2d3e2f88c4aacaf2ee28afa926c8ecc9e23ed086d41d651629450b11c288ffda504d2520954a3594f9845f4145326922a1b8c2362b2277fbd82726c24f607babbad26d4af27a2ac8f5968b05acd0a9f41e7)
(br 98
(pk 9 25 0xf8cbeed80a1749b10d50c46675a4fbb06ee602b885dbe958d77e2dc9be0cbb7e300a8d76853082cb71894a031bc55aed4e22b6ef6caf07176d346128bdaff1062a5d34e096b4a416d4074f04dc7628dba301c6b5b2e29b7eb68b5ea52d7ed85b66138a642704465f4145db5c1c6f9114db8cd6638adffc6b1452af3e0dee39e5d95e04edd3eedbb60cfc4fb24ab74c8bea82fff98d49ed78b5ae827c6b34525b8cfd452d88ca5b64f2b75d541cf10fb4c56619ebced7e2ab02cb671815056e22edb5e64320e7aae9f65f3e660cf9aa9ada6ff558b692b77b2c8a50c4327494138acc307b7fa7ed743f54d1e5796f66eb335b556cb2e81f5fbe6713d0c54859fb1cf1eec4980a63ae4f04cc7f6f72ebe0c52050f42cb65aaf114bd866e31753e35468b659e22da481bc51894724ebdbf5b478a0c5d7b18f6acce3559ccd727ff8b7db7fa7cfb6582c528cba4f7e9c691f5176d3625d35e497d6ab6acce37abfdd187)
(pk 9 26 0x23157f8b6b34512d3dfe862d9fef12aeece757a2bf4ab2be1c5a612ac2c36014493cc2cb2e99672ad15038274f43eb13c430905f5b1197640e4330a2f68161b8220fad0edf8e68afd37da40f762d29a0a4b5c6bed2bdaa900e8cbe0b41c492d2044a2045a0eb3249314f8104daa7c5a4beb30a909cac9f1b34c117d158f320f74233f1b9d96b226fdeb2bc0e2d1ce4c55fa974397dff198b6090e3614567d69226b4589fe9ea42305f98375b6e13739ae620701487b709befadeaff168a1f38b549aff345968b8c5f769f917cd60b2d85f21993f7242db238ca9183d873362a57aac8a5f35bfc2a6526476c1b7693d7631db38c431fe6138ce6d337fae8eb439e5dc51c8b50414da37632d31981c1b476e1b6c46d2ef569c1b6da375aac723db31a633379a2c4efd7f8e46c0e8243f988a65ea0a9f2c556b760cbe35b4da71ca09c7a40ec9ad16fc27ab0676cbef9968e90962715435db4e0e23eb1b6466d93bdd297fa78660f38437ab5e2bb5a5a671ace1c460e7c3aada705b5c5f48bb55fee0ab1591478ccfb4b73bb48bfedb3590ed549c62fbe6f655)))
(br 85
(pk 8 31 0x2286db568b6926d8ae79a939bcdd61d7cd68a12cf6cfb659f8c3dd2fa7c3ad334dff5c2fb4eb4d37e207753acda219dc435d084be13a19e23f15c30d5dcbe6ad76a376d9834e974d692f6c44e9363f4f8dac375f702f8da3bd9b4d890cba34d8e18c7e63ffb862fe9d19d76431dcba2f953ddb87b9351e1325960b30a14fb1b53eeb4586654263a3adaa19ae80ce23f46e8ce30ab2a088f4bfc2bea23cd)
(br 109
(br 140
(pk 8 32 0x7eaed45b39369d0e80c22e712ae7b6613f9f6d2753596e653e912189c4b9384b124c619f5df5cc65a4e77db50249bf67e358504e5ac80894c4a517be034b933753b666b14167b232e6368e4dd02b49186e56a9363f61c8747a6cb3f509730b10b587fce3ace8ea275a6ed0c1669127f1989f6e89c4d4ef3a1c8da88da653b223ed25cd617579843bb6b05a451633a74da13f3aceda9)
(br 112
(pk 8 25 0x14baedc86cc9b1fee6033ecd3b27e28b5aa17f9c61466b044d64d9f6f9a46755a24e583825a64e16f16cd96133e1ee1c038b8f085481c428c9b159ac2c8b0a7e8fe3f17da42df301ff6218b7b89811136605495d919495003490927af1ea845affd8df216b5b84eec3317d44066a23d1315176625c4a923db0d33e2fbf62b7db2c7dbf43a973064d254d0677dd993e922b17d66915344dce246b8563c1da145f8a4b9144952973a774a458f3e327e2ab45f0ea15fa92a6936f9b1af6cc1b0ec914fb030fbb334e2406f62ccf80dfc54d4ba30745940a5b1e0b09fe8bebb2cc92301e9b5)
(br 98
(pk 8 18 0x19ae9851e67b67e35d03447d077b85d11e982964699f9452d154867fa015ee5fdb07f1ed8fcf72ffee1c02e9f684c336aa6cbfcccd1687db36dbcc4fd334de3140aed09be2cb21d36ae7bddf8c8736c14443f01ba1e9a31f8c66d37e3761838717d097629d32d8db3509132343534db174cdf359a4bf7faed17c5bad11815b617c06e3ddfd69ae8db332317c4fb4d6ad1937d3baf0a61c0bbe955144e2936ab53a331535bd922f71d)
(pk 9 30 0x7690e666b3f9b6435d0cf645da1df32133b7073df8867d796e5bc3ab576ed16c8748ba8c43231dcf64d927f4bb6a884a3e1c6d1321a282cfcdb348d5250233936cb1f93593ec9254db3d2488a2c1605a30fcd67c5be709814723369cfe19d0b4b9c3f61591a7b28c69d2dfa2a398fc3e8447a2513a1841a064924725b3481c054fbb35f22ad191184e4f6e98868a2a453f1f260cf685da1387049aceb6c6bf7c4d4beda7d3f4e6112e5226d929f6198280b65af04858a9673e3969859b070e7e43e90940a8c4b0776976592589cb9bec250daf154facc13d3872ca31ff490fdad4460bcb525986c0a6b69c2a869f63c1632ed5697fac25a7d4814917f13fce035f5185261e71545b301f5e739fbb5fa12f760543231fbb56e2f9f06489c9b42152075f52e5bc72ed02e93e70e3b544be99c7e6b35d082c55faad16f25dd9269a2701e99ae43691d086a5a43adb7ebe62f9a73f534073a491ce87a739d18744f4b2491b5f49168a06293f34ce88cbe69eb43242d2fe29183a3e1c4eb51c8d6e7db34e1c85afbb0cfda73f7))))
(br 98
(pk 7 39 0x1a62ddf9fd6bd73455da443ea5d244df45fb1f8e30905906ab752dac1a0bfccd16f512a48992d64165d558a53a22d0fa43b61774d18da698fcfc46d0fa0b48bb44c14f60cdd4bafe092d8834f117dd0cd726a910cbf0ead24b59843a2a3255)
(br 125
(pk 7 25 0x39d5a8d6eeb14dd8b64b15f0e5bbf8d4c80b875ba5d3a5d15f875b6118a39fdc8d4d38b4c3a336669a2afb24421916d16b5ac24bfab566465d1a992ddacb985867e89cf143f65527bbe0c3f9d147ad51473ab6aa1c225d2f325a8fb987d0fca287f54e887e68abb155285138adeee31ad848705a08af5e9)
(br 77
(pk 5 17 0x1ae84fdb766911d17367e25d0d9a3fe5e61f484a3c446dfd134337ec2293a62633a9)
(br 137
(pk 7 30 0x28f055aa2a48fcc19c50e273593642db1b568936bdf356a73d9ee9255a0e513f95eb549b1f80e5407258e86d2736d08846d391e33ad2359f1b77328b4e1fdc46854943b6cc1874529ac44ad26cd254831ca1ccc5be709df67b)
(br 113
(br 175
(br 91
(pk 7 16 0x136ea35430a9284f76b30a8965947bd44d28b4c52299cff0cf04f4d359bf63d7ab0964fcd7438584da193c246596612119c7a8b05ad546b2ea0b69dfe3989bdf1fa2916ec7a12cb29cf93cd525b6864fbb267aabaa2193cea7a7ec4aca7cd502256594d76baa4f3fcff247a27d320bd44cfc530fc24f4d464868f00f25848a4f6fdae92674b)
(pk 9 29 0xfe2ac1de7a7c5b06e06ea96fa8abb26120b1e8c18fe242766bbdb10d66bb2cefa831d68a755a37db72fbf32a57d8d340afa9f7d13ec5b462a5b235935b63d3697d7cce32311f58b611390866d1e9189c1b2db5d3ffe1f724cddb42dad768ce8c1916ec86ad30adc872e9ecf929df4b24e6fe48e382d72ed0e5b1064390f6642ff4f230589edb5787d56904b643985fe2da0dd8ca283eb5cfe25df47fad194366f34fb097ccfe2763e321ee90c3e93f77c12732bdb64b7be111fa2d6659c50261cf4b324d659308f5172dd4b3096594d3e6a45ff28ab56637330d425f25d1cbad560702d0b5e1d4ce1ccb2616d3d5ab71a9fe668c47ae32f5e4271bf90e4f6b89e5b5ba989e592dc91d4c84eff5a28613cb9a9484a66a0b4fa0b5c6afe771ba7c5fe10eba78224e41857ac42862992d66eb65ba21ba96275690c5449676a88bde73e7f99cb5518a69264872785867236a357f90c8ccd0b194f81bc51511a7c4a8b64b32502cde9))
(pk 8 31 0x1a849c4d7b66dba8cac8f5a7246b2709a882da59a13ff4fa0fb947df424473db1e86d5294547b35ea9f01bfd05a7decc351a84a585747a08fe3136361599c6bf52e45b2649b29f288f4161b6ea4d965309058f62dfffb34998667e34ca7ae12ff8cef566a2c250aeb16c7a8c4643f989b167ee5156906f9bad044efe334561086b459d56ce26ec9ae84d7b315f3e6b858ff143fa6c9c60e0b4fb9fe7c9094daedb13d1e540cd83183bea31fc7babf8d6ee0418518490d0e8a7ef6d3a3077d6941f713bd5fefe24c467eee48b095f4a6255b93dfe26d0d96cd4282df319a28fd663703ac53f099294c24a2b2cb198ea544e15c79eb0a150b31eb9c9d2cd6d8a51103f852692cd1aff82c8df67b))
(pk 9 32 0x2ca288e4b6c529830362dc5b3357d76b68a575fec770505bb9a2a78ff6887e86491b90cfdcfdaa526b3419828dbfe1099a4b067b0cdf024f3e4fe718ce275d52b54520cdaa3763fd460fdcee4223f1a494a612bb4965a44c189a324a6c4ed9cf60b4ba9ba625c6d16c7a0b1dc846708873cba19ed8bafb2dd0c7bba8db22199fa49ec4d4fe80f75ae36972125d335a2268ebb67b759c60525cfe4f211366b48ce3f12937eea4199fbfc4c33fd6dad53dc534ecf6623711fa3e596eaf9bdc37219aecb7a5c24d443eed7229bab29f0b65fec4c7e3f157cce2e88a927d4b937a6fa20667a267cbe6a5fef7028453e8fc4d38936fa2b55a7662cccc4cd3d28b24f704d225c4e4b205af4ffe998f740a7f7a8e5689ec66d74e30e79d17cc1bd219888e3369fb01b99dccb65dbdd09a4ce7abdd24c1a8f26a93491d341036525ef91924b67e99ceaa58f1592644258dd969724890284a12114db672dd0cf60bd35aa7151)))))))))
(br 95
(br 121
(pk 8 25 0x2393b6c3492338cca794f885a81f58e9bfe1c62df21c0e3a35d19530d540e7ee9b92ef6a2dfe6b150ecdf1c8745f1b11d99879b882aba45b3feacebe75b88fadee53b0dfd56590873ced4fb6caf6986d66bd31e1c6a9241baca76dad116c548c1c076513f49becdc87b710ff9c605f39dab7329099847ae12db2101e25642d14c3e790e9cf1982ce369dda2d91d588d56aaa42a8a7681f14d4d62762b30db4836aa4f73aae37)
(br 117
(pk 9 27 0xb99e49266ba872f9279a667489f047a7f0e79a524e6f9c511b91fbf416a434ef3a72c77994d99373ba5d63c53e7e965c5b2410e79dd4927d2e8c7ee0c3ffa269879ff23249487a5c33a63fda6f2336e0bd269cb1d474e23f9f82870764b28d9a9724e90fa36814d2cd3edfa7e02bfdf4b77e8fcd332e741fc8be2890b9dfe26a48c9e5076c7f215bb351b8fdb389e3d4fa5bfcf163c6a163a90addda8ddb6c7bfc7e65b4859e3ee0e7b84b12ed5698ff48280b7d25cf22b353c4ea0e1e54fd101c7e93f3016be029ce0efe1fd1e7ffeb6c5fb303fb9bdca6972f49f63e5d3e422368fc9f7364d2cc527d3efe669ff3c8ee7f548bedbde8d31a7ee6bc96cb750f1e4ea8c22769cc7dd753ee5b3b2d17fa3abe5bd18ebb24912eed85feb03c2c3afe9243c8def66458dcd79f92407a9a5814843d8b4f967aeeb196587f146e89a459cf2e8918125858050f2ee9c079fc6e1d16bd9725fb647e8922d9ed8d392cb7ef68724f34efe5e6320b1b52e8d48251429fe9a6d364a759965198152592317d2ea694eb35aa8af2250bb2e4e8ddab1)
(pk 9 31 0x324b6bc53d5a0864fc24df217fa493d9ee95658dbd18d6c27c8e4192a3d2369cea6bd598473efa5b67d915b62b21352f956f7071ef479a4a3dfecd75213f193d6d37c22db2a68e36393ec0e661acfcdb2f9ac6e4935c7ba8dce317dfc3ac9ad7cc6a1523cd1d60be692adb7118334f05a2e92cb49848c1e117be9145be63d0956bab2c535388fdccb2495fa229c8c1c7fe9338e30cc91c954afba9fd1bdcc84420b0cea7455b9f8676d492674320bf1b86d5267229f8a6a70c8ec53ebc52e746efe738ce29469d17e488c670c2333a106c8cb60cf3b2d14345b6271a8d46a063787d63c7f3aeb290ef960ec48d4a535c1c875e339ced3460aacf5e1246d321357f0fe2f92f66d41d9dc03d3259a77d1f87de98ee4cc10ddd34269e587db533865ce8cd3897c86ab44cafbee35e46d485964b53ba86a463f4563cc9549e638b629f0c34ddc9f23e5fda8f57d1dd9612ea19f3dd14c7d016b31abe4ca9a7f7e0d16357e2234084ea648e9958d63702c1c77508e74b11736db4eafa5c33fe0b4e795eed5207d62fd5bbb918a04c33f34988153a2a578ce555bfb7b34362f88bd2db71e6e65)))
(br 87
(br 125
(pk 9 29 0x1d01e13ef6e29c29dd45b79773d9a4bfb9d62b03d91d6fba5a38e5b6354ea176829ca83c242a33a7d28cd3193a8eecebb5fb3f3dc66bacce96997436f90a87f3bf31fb66bcc13acf9199a936db3ec3646f9a779c1d5ac249d6ba5db5a09d4d6ae935bf229ade254532eb57caf14f6ed31f8b62329cd4dbd2eb6bacd3f450936650d8d3c976ce8d42c4283f32aefa11a1f7334e30ed7345197d68bf3c16419f65bfe5a734d5ab465459975033279f6d4853191f9050936fe228fa86e4b987a5d7d559e4bd698af10284a6db45e1a9066a7b42376a94594c4ecb598adfc5b68a11078f52ff440fb54f5a69ce367a945a76762b7d13513974bd69a9adbf99c4297ae965849ea12b3676afa9a97559c49b3ecd396110db1eea2b489a6fa597a944e27d94d8f488ad08e0436a4fb458f47ec784e6987b7fb87)
(br 117
(br 175
(pk 8 26 0x598fc220b6589c8cdbce725cf69a789f043ea101c6ff9c7fee4627e9991cefd7aacb4d3cb6044ba855e4173fcc27fbd586a43eeea1990abe65411e67c8b67507be6c71d13f64d961110a3099f81739e1fc883c119210b36638b6cd7c81eee49f69a9822af458227f55a72184dd3ce8b5c110592cee33685ee9f023664359df89cd79f4860cccba3aa302a7d562db5df35471e62ee9be875450cda96f32e71b12221b3a612db0dbe6699fed39c92968ac305b7e27897e98348866e0db6af96f0d98e7a06ecc4e7c13d18ea6d213b5c79fe0c7e69427ebe4413f690f03c36fd9f7b813fa7cf684f65c159194f9afed1393653bdc1e372460c71ea993e488f2c8676b534ba89b420d93ecc57c9e79b4891093c9b599a4b6dd1ab2ceaa72c894ce99fa4f65c5b1)
(pk 8 24 0x2f6291639e194cc7b0dd49abe7c9079cca1b1ebb64957b63ab0c86fd7e4483e447eeea3d0e793cb0e70770e484be64d3c92c7b340e638c96cd2698ad345a103c2c3a9a4eba67b8783709bf73dd2f9ce7a8e69913dc14977eed8d48586758dc9d9821f7b349357edf423926622cd373c945090297ab26e9334efaf51e5a82c4bdb7e8cff6230bfee1d1f372473d31ac6e3f0cd9884d323f7414f36f11849e54d4582d3eb30f08a79598ef5f758c8d909b7ba96628c905a2c229713a9a48c5198671bbf6089fe9108371baeb1))
(br 98
(pk 0 0 0x0)
(br 77
(pk 0 0 0x0)
(br 109
(br 140
(pk 7 25 0x35ad263969c84fb03abe8ab20b7b8f4f96bc3b3a9663b86caa4f5b94cbb3a095b8ba3d4b9f2a67da1863a1adf49668a7e098cd9ae653159e53ecb0289d6487a6194fc282686cb0bed48519ce7db5e464f02b49ae863aed)
(pk 9 31 0x2a691f83d753fb99411a96f0ec834569ed2a8ee4f3ed6614af70da094c772abe6f9c1da116d6ecdc09f371321addcefb4166ce7b7374556486fd350a55510c771b69c5b04e935fda0ed18862da0c4b8b1ad3673a16da983d7d9f84f3a3b507d60ef6ed79745d0ef490955cea7077ee08649539545a992c35d8ea7660b1f967153e45a311ade25321aa9da422462757c92aff6844c703b5ed768e7454e1b53164cbe4434229aa9967a69ce629d993c6a92530db4e3cdaf2af38534b0f2de7def88cfcb78c08764d9f2b9954363cd249478b9da71e6fd31c4819a9c94f96f37caa399ba42b31e894b6211ab1e74321b5b90fbe9a93b486e71d2743512337befc8ee419cdbac9b0487d23594216425aa475c1b9d165be633759bc63ebceb072a3fcd96596a7209e83e8df8f04edccde90264939665bd334828d304d231e775cc8d4a7d386ac2056bd5f5f4771b0cadc87dc35d33afdbcdf02b6c8329c0e218503720d0b0483af2755f2bf7ec6f35f4ef72314af9b1d836f07e9090fbae35c0a73c17e6dd023b8b61b1d75))
(pk 9 26 0x29dc6dbab23759f8c875c166bd99262da6f9b326b8d863cc952711b9955115acf91b93b6619db4b2774fee2da0b375b8b222b448625a284b2c4e7d8c2eb85267ee499ad46a12928c85352366a103ce482409093dbf2589d0a1392072999b355380fd725a7fdf48d753898b6274f9c42a9b2ad556ec79ee72498534a13ec154db5096644eb721db6b126ddd636eddd479bdcf7568574745967b664ad1d5a7554ec11f8fcdb8fccdbdce41afb990fa9d56aa39d47acb2bc7757c1c3f237f76d9d4772d4af54765848ef7316620daa482c8d06b4ad7187d69f5c922a8abf36d3b557c168b451f8f59657a9cb710c8fdd08ab552d83bdbbac7993da39c61d8fd731529c6643f308d3d6e9dcdc38f370e041e4845649b2cea4332d4e5785b4625a12dc2c0b6587b738a139f049389d7884e656ed74a9))))))
(br 121
(br 108
(pk 8 19 0xbccb2ee46e879c6ed21ffc86592aa4062b0980652d52ef201bcf09a5edeb413529100ff614fbf5b5aed8d5a64f45e3c3fcaa9d56c780a9e6d959689c75a43d99fefddb81e71e9920780a0fb282d71cd3efd568de4b45965485806492a9713138738b2eaccbe538759ca6d4ff1ce48fc7afcc38b3fc0ad7e4a3b97f895dbc38c9502058a3cb8ad71eb8e329cf815772f5aceff38d165613ca9086cc274525ae1e497f8aad53dcb5fa2f6c49b9b6a7fb1a83cc206109aeb9d13084bbf27f3a3)
(pk 9 30 0xdb87ed3b51b061d9da4609921e096f94e350735accdbca755745d28e390836d32b4c4c5548ff528c861cb6d2e43358a91fec0ff98de03568b6dc8706692a48c8641adb715aa6da0720866a48d5e5bc016dd0d5feb04e0b29274cbad3dd8732ea4474015c9ba987568b6ac12b32ebfc731472f33c5f9873159376bce88a559db0183cb70b2ca36b90e5d4318876835a21ededc88763a65ba1c1c62f5488e6745aea7118e9dadf3f3578602763b648a345bfe1cca8ddea1961cf92e9afd65db6f7fa92ec143921fd4c5d6d79d12e9321d6e3a5381d5aab61a785eaccdf5bb13ca7cbcc72ab7a84e662a0356974be02b0f49c614c1e8cfc67193c52d75b913a5daf432dca76c2a8b13b5e12db97c71b4facd3071dadb31fbb267fdbb4c268c75c8d996e4786071036426460f296be963e1cd33b65c0f466110ca94e2facc0ef92c8991984862f9be2a5b9470196e1e5bb13e5b691f3d09bf2b75dcd1e7))
(br 125
(pk 7 17 0xd2f53c8cb216b2495029c6c34eba9a40f1c80c4e7169bcbd59afd84a8925a916652abf6cd0dd680b0f29bd5246605d59afdad35db9cbd5998518e307c3adcfda6b292b986caa5bfed769d2cb534d1b9c4399e91ae1fda21f4b4c47da9d71a9)
(br 117
(br 175
(pk 9 40 0x3f8d75eab68751d463da20bdb55bba975cd1632260bdb5e6538c76de2894a793e67f18dcf5b44130663b62ed90f03cb3448251cf8316e71a8adaed195d90d25f8cde6177478d6c83755b9371b9e82ee9b78a39dbcf8328f3b7ac87b4fcd10e3e68fafe9b639e7a8dcbe8968b0efad21049fedb60f6686e5644a3d379b9a24f6afc39ffe04e29fbb6b2390e78a53e0d7d05b81fda496f65894fc60f51ee6c4f167044a657d1e873cc5a4720f7c8d3c11e8a53a2fd348ddb2d5fb6dc0a5ff6fa27c1873cc57d1b9e2f324dcee4d3647a4f2186e575479344f0db482c861cf3a2971e98a8f079b79e60f382ca2103759109b67586fafcb7ada4376ac8af096a0b2aff251ffe5b473edc0de4fe9d5a4e320991c8f3330c6bec33f66486336b83c145d464505bf437209f50f536de89a4b35644acb32d19f860cfd99267569659afabf12e7a0b937118de673641927b62f7e60d9f887814f8d5f8c4e2cccc93e619d729b2d243c7bce3124eb87fa4ca3d738727f8fd0a78bcc72529d4d7c318bf18fc6663f1872676e3105098c56e28eedb2cb461299d3)
(pk 9 34 0x249d456c797a9f450917cfddb3e0c7ec6f1626a9a07829fa4f46fa645cb1cc166a0a32516249cf90910f92b37f892c5dc9832f445924e59e6994598e479e938314aaf97a4f824589c9adb17ce207fe82c719fe8da99a66f217d3607fa8fc193ae9896cb63d3ea6878e32f81e4a19352703d0cd251cb38b249f84964e3215b85f431918a9871c9254f81cf737fed25343c3921e745a3145fffa0be9f694bd98f963cd53f4d7fb57e3f7ec50f35baf4ba82d9cb948c6ea69fb66f7c733a9c67966a2d644ab98d78497c8633a09756f241e7244a27325987b1e69c307daf3d64f2cd459c6738a38d6e7a10227328df9c8deac514112a459a46790dcbe8873d2486be83dcf77b627966c7993740a79147c9739b7a7d8f4bb34be271fa6c175f8cdb718e40a25ce32d2ff6983ce24d8ffd498065f3db5da8f1b9ee35e9e2490c1d98250ed837357698979adcbe71535c9b9173eab0483236e4dcc60a9a3bae9869755a7fd43cdf06ff35c874c193cda62cd1053f5dd35fce391e8a6c98cc7cdc7a47ffb))
(br 109
(pk 8 25 0x3472ddf069d1dc0eaf9ace8be071fb49be928635eb098e9af2b13b76dbced821ace8741eea219d508b70f57daeeb35134bd6bd4e134821e1d17d741d5da31a43cce133a947bcf2f7f56aa48721d3bb6e5d934bb827a22f94e5b99dda2948dfbdb036d643411b5831b7763f30610cbb5b3a0e90ed10e4143f2e94a0ea114a9c297f6398db1bed2d133af335cbb530ea7cc1a086c8f9cd21e49db90918a84ad447ae6ba9c33f38d2a7b229cbe7503f1e5b83c49da02c173a74845f4f03c2f4c233f5dca097a3f07ab48169bab1e8a2514ea65d00c92a700ff66134da8ea2fa7e280b672205f794e90cee89c7e0a01a339873059d475d34b1f1917e6c862a46a4752993c8c675bb4e3703667ed00ca463d16061e354619fb7499)
(pk 9 33 0x14a992d30ec433d67645b98ac553f3a9a87753e90f755f14a9f2f46613e4ca43daec26b858eb6469ba94da508847403d0ab4eead14319bf69f4d8876c9d4f02c9b38da4be13984ce1326c3a5500d027530a30fc6c1d35ca48a0b290f37f5ac7a1887688964603d210d3607a594a37d5f89ec78ad14a66a360383e7c46522b0e92d14c7878973cc7f02ea2794e772032997c030794b586a7c9556a2c40c963c968a42d30a7ff494552fc629350183c9c35d182d151b957f846552502356b5a2494b29db3238c431b6c7957532f98674c9d59a7833b65f19c531d60e250e8ce436a29fe6c9e55018e5186ae321290cba8654e397cc27d9b5c1c439ee9b60f271dd1bb4e1bd78eb761d4c8a95e33acdd6d3afa6ba9c168a6da78e6ad8305280f757c875bd16880c16ebb67e3320ddd6390c949f82943c724f155124d68aa7a694269f9c1)))))))))
(br 159
(br 103
(br 137
(br 160
(pk 9 28 0xd71ba8f3ec0a5c8952e451141512a5cd3e46bff7cc54aa3fbcd52e324d1ab18de7b25ce50a793dc6aff755cc59cb9158f4f712ef0252eead677f09fe6435891affcb651fce7fb9ca70ba14e46b7dfa8791730a30114b3aa148f812f52e7970c9027f5f3702fa2a3d52b1f3ec647a914284525c279239f4a948dfa7d9d44a3d412de973dcbe8a371c9e53ec58a2538205461ff574cd19beee1ff1ace4ba7369f44a35cbbe608c29a91973bd048288ef8931a040e7919488f92dfe92e13242dcf79310dcfe81cf5dfa440a82256a3d44a4ade22992b21425844b16cfd854f2ddde2d9fa8b0eae78de631d6142f864518e5cf217309cc4b5c8732f5738b1e292072e9097240984f92ded751e3d619adea1729a5cd734c33c9842e8c43bf8dbbf2075ccf2294f9278ee391bdea82552161825d50a471b93)
(pk 9 38 0x12d042c0a7aae86bde910889655bdc0a9d32a0c52e4e3fb3dd8c7ef7b0909edfe7f99ca3d752e393e46a7ee1c372d75f52eba75511949e4d4884a4f7445dfe2378ba6735c36eff9839c5328f496f9061c5ef4e8ced625550e61eff1ab1c986c63e509fb1cc44b78c305ffea7e9f25b12f9c48c21e8b0380a2ea2d889f271e046773a8f1ccbd12b989516ff4b83cbb2414ff4aa6e8f472915584448a64a0f7fcfa49358d715881a8f4aa43fa744a6911585d8f956f91c98507d53e8945a4b34fb54a7b07f088bf7790730a3d6f71c8a2ea31928badbcc4877c994842ee1610afd2477c4b2b3fa9f38f5cd862b8a14585bf63ee05a89e4e8bad65cc41b63769aeaa4ba13ea9efc2215bc625d339ae6b862dfe801473757c9762aac4a2b48b0cde09edbc6333b083c615e85c33a11c8dec373c6e2516b2792e4649a14146ca444ab773faa8f63e5c8ad3e815ae710485d731593c124a7919318de5326ff458b628f08f78a661a79bf5bc24d499de3303d3cc2bb2518a2117f98a372e44c2b2e4811e894b792585fe327c6f53ca30e616f3cd4d7bd))
(br 117
(br 187
(pk 9 30 0xd67eefae552113c473bf6a5755cf2cc262cf70cdb06f9f09fcf95472efe8a278c906b60ca6e78ab307a444a92b2125130d17c37654773ff1395e43b9fd09637592884b13f45670d597461f09e951cbbfc41e7c8265c13e5c4aa4f1028c985fac3177ccf27ec0b16306d7739d4f97697577148bae78240aad7ccf945e04a51aea8fc25bd644a17492902857eb9159f25d4bb50b337fee073cf0feb28b9156a4c19ea4bf6653c445a889089e61fd744b1d49e35f55d8c584cd892cc8104c6f2e7945a47f47b89e045b1af946ab3ae7825bcc5d9205738e8736f12e6c1a30e6d4575f19c6ad0e95ef994b95161e9fb3e7caa5861cc56245b8a09921bf12c292cd82515a88a255cf08a2c5c12c34516d9ae57f328129ce29a91448d64f386a11618dcb922d25fb16cca6bb38ba2b4585d977385ca5252cca052e423665d9177eab30f087ed86fcb1ead5d073f7c6889384b7b0d4c125b0ba5c46e6aba110e8b652c3620e79779453167ed97f48b3c4222b63cd5245bb239b461e2734b83deaf99aaedc2614902bf6f20f52d25c2a8e05328b6fd9963)
(br 99
(pk 8 25 0xbb04b25c32de63fd7ab840af9a915b810e7662d0a59bcd3d148144d0909bebfe7a805f566f0ff1114cc44f532bec4b16b56b9fb16ea44ae68a44fdf516b9b1fc6b544d3dcb1e1197145c32428c925d4bfdc3bd0f5143b7a5cb93d3dc9e211073293d59fd5699b5c11b30333df5ff28f9249de92e1715f9ee4f14549702d47ebc5bcc78935ac05d6f0d6bb64b349459ccc18b6055212ebb1e2b13c496e5a7c1866d5b38a42cf58a11e72ca3)
(br 167
(pk 4 8 0x7b92ef41ecd1e7d566a945ae5)
(br 207
(pk 5 10 0x397965d484beafd1cea62d742d177082cf2ff)
(br 121
(pk 5 14 0xbb3d12c48ef986737cd24b78d65bbdd99e8f6f27cd26ec8b6439eb965afbaa5)
(br 91
(pk 8 27 0xf7fa5c2ecb819829cffc4d3d8acbcc3ad659fd1ac359871575fb147e6cd078dcf7345c0bfc39829e9bccf91342dea40a2b66bfc369763145e21cc165e60f66b5f9c0b5dd9048efa87bfd6b5ccdd48b673b9315997293182e0a4faf720b9e6e71294e78b8166a2a4b50d6732f3488ef9743a633c59bca669497235ffb946409252f65c8ad412dd95e8ad7b3bd0a2f6d719ada7aa4b589a7fbc47cf29ebfa653579)
(pk 9 30 0x2d35336b9957d079ea3e54e0584866cf7f4fd8b048889e7ac7df92dea5aead613316e7ac4bb0d163c3d9a1498cb5aae8a78106abac7bd05bfaf2048c73ea8d98a4350583352c7ea2b3112b672bd66deaeb34f21107a2e5c7adb9894edbdcd105b1dcb41eff5f44d5b5bcc1e98dbd5d35788c6970ba2cde8883e48d4292d014fd5d6683dfe653d7d103e984f257fecb9bccfd6debefa915e2b3497346a3832b5827f51bb34ded4a45f50b82d16ba791d07466798a4792ddcd9bcd22a3c3a7f7d15b52e292e985860b79e176761b2f5abf5f5c08152e5e63be1148fec8ad645de9e3ea928be53f45a057feb5ae926eae7b816f45a1166fa9ec4d7344de6a8e923d54f28f33c9e2ff459471ca630e9ec0e3314ab2c79e9721ad9567135b39732e1285cf66bd62b1487b34224bd9a3704aa40ebb318452f3ea2cdec9e7)))))))
(br 167
(pk 8 22 0x2db5c3a19873e727d12b508192e20ab18bb21df0f7f9cebd39ff6152d39fd4137abcd98e21aaeb18b62d7a990914451dea7d1c9e47a5e84bd42c15716113461038b415932a31d99de4d562b175d856cfad3e9def90b4c7bd14e2c24510f7f99a53593ca2c1effb72ce142047366b9c5b65b3aadae6114de64966076f48b2ac7017f3653d8d5ae4f0ea8af793096eb78c7398b7b1a49956631bffbf08a65ebd5eee7e5)
(br 112
(pk 8 40 0x2e26bcf2f3429f2dfadad730acc17797029f47aab1eaa2b9a44482c56c79c5168aff078ab95243bf3359831ff9c66952d9e761a2be651028a64b81ef0565cf831496ef4269c455fa9f4f26b73889cefb228d5ca30829cbfa1bca6f7d22b983d642f04e54b844f47f8b619165677f3b10771e05bb333697625bb0bdc57e310561890477e77b9f5c8264d757eace5f5265b8e68a9976525dec079973522a2b2715aeff35956bd134fb169ef9c660b308c944f2fd1afcccaf1)
(pk 9 28 0xc63d6ccd4218b8af98f424bbfde1729763a3797435bb1bdf657dc2e561a9c1beefbc63aa853c2647d99cfd66b97371cb14d4f4564f27f08b85de7dc29ded7073fad86637bd5853ca114b8adb3a37092e46322f787466ce50a2cf661cb13bce58a856cf5f096275cb36a3c4af3bfd6d668c716f74163cf61cf292e784ba5d9688376332ab5ead3a16d76cd3c5eee3188ce5c5d32136b0ce6e13d2ec7ce13412e8ba5a554e8cb9df62a53ecd6c7f08a85352f38c663c8a579cd62bf619abfb34b932ace42d66eba4b8bac60c9382c42896b9c443c54e4f768c98adac3f77f20851cb58e22ef44f948219e198c39e1d193fb5cb9158cdb5cd77fe19721cf3dbe7c21963986a7174ee338ef5952ad2aa2bf6ff3ecb92cb5e70a68b129e50ac464fecd297bf28c232e52f5141e539e5c25b6f24523f9c23eca969799aca766e9f4e132afdcd17fdf8f31987453f37bb9649c2f91e36d7a9746765)))))
(br 99
(br 121
(br 98
(pk 8 26 0x3a2b3419243a1d918deadb681d97d5e0cdfefad70a8deff3065999bdc5f2fa9e29c1259911acd6d1b0a832d525195e6b132945a292cb7f68fe5b4de3317daf6e1a93568553c96b74120bf8be520e2aebc1b039fcb55617c5f5adff25ea5b0913ada7dab40a3d1982518a94db9478d9f880b6aa2c4724ad6b10ffc6107769c64fbb04856ecfdb3184982c265617da976261d8bf141bd78365997e44433b7f5aca588f13ec250576e24f525640a2498ddacbcf6b92d9adf938b733098b06d4374413af3d9fc128b7bb7ae311636fead58f512167aa315e5b2cffcb3178735e21955189817ab0923599c619bf9a8ab3d579f36f38763)
(pk 9 33 0x2197ba55bf9177e7dbfaa7e21cf04a0cadb4504431b02efa1f4d79c928a2b20dfb660e3bdd7f17dfd53f11c90722f9966438700c86873539c9a321d560e11fbf6845f743599bd47fe3367fc396c43039be829113ac80c8cd42612510fafd596bc5ab34886d4985dbea578ab02a08cdefcfb5b4f603153c4b68dab564c54be6461d16db81b35e5f03fb8f360b69c52e4dc5b4f37e860dfef6ea8e21a0d8f16992d121c4caf1b7dc3662a94fb38d16c78367306f4ef991b345a7badc66d795e1b459c6c791f3847cf222ddd82ac0b6e39a8f3d534b7bb0b9649cb7b36be1cfe911576b9cb752fd3ece2515927153f589c6d780c76fb30b8f44aa6a09735c96f15a15224c2a43321cfe6352f37f80dbd0939c9a310f6e13462dd0e24b91bc06b24e4391abc162b7f85cab1f060573ddc53f8d5d13e52232d78276e3239bfecdda2df53f205a32d96639311ae44abb722f3a081cb7096aed39f5e59992ff59542c93a30c1d587d07d337595436f6a18a49ffe2a81437bf36f1da9632337cd5a40b8c3e776867209d68a19b7bf866f6118dade3fa496c5589c1f6ed8f3fa19bccdbcaf6fd5a2d9fe8d22218fe8da89faf06ecc52f70e232d63))
(br 125
(pk 5 22 0x10f5a43fece75786d51073c6c4d32bf4aa075f5f363d4d5aa9d7a9c56e4682491d)
(br 109
(br 158
(pk 7 16 0x358ffce337525ddcbe63ab8c6d0da5df3a4945fbee229add8db0e5d493990c971255488c08d80c0d8937dd4666a1b904daac625c98ea55164b25d36925a221dd954662ec3b19e87f0901f392e3af9bf4ba3698f5e0ce20dd43642b54d7d7bb4aa24164db7a6a5f)
(br 178
(pk 8 21 0x1321949ceea910da13fa49330724ff63f50ce27b16d861b08ad5183b2ed631fb750749818920a5da59e81dd7198f431931bb31ce7b75590d8f41da1bf8270d1389ac3b68932a93dae418578639b7f432a5391550a44675d14aa52e831aefe8acea1b945bf63f4da17a3c9977646b92110af7b0e5d97405b5e1be63ab89cf24e71d7bdb84cb3618147c88bf89746369dc09ee5ae113aad5437b891ae447ec44e661ad521d7952952d9aca45a827665d8b099acea92d7add77d8f8ce1b08ac9c4ee5164e3585b7a5f)
(br 208
(pk 8 29 0x14c960490cc28ddfc472f8d3a6b126ee217c1b96346ea215f0231aee146b52a4e33ec57e1b935bdf7ecb935e56113f9f063e37ca3748aca17f4fd1d0254f38262c9976d47e89128ac8c7c7c09e8fdb5855221ca3e71a946edc08a499863a1982a66bbfa153d0490d64fb5a23d5dbe6f746e43a32eedcdb7d11856397e9728b46eb2467ed4930304c2eeb46e86037e8942704fe82412d72ed70cc0d22d785c03327f0268f615209e497cbb1112498cc4a117e81dd66ebb4656e56b2851fe2c16298a3e4a8a30ba21ff6ec17033fcb82648c7af09f7a5dd9244be46d4125bad0868ddda91358a8dac3276b8dbfdc7a7f3dadc5b55026ec56551dc7a8b0e9fa673fb9c73a961db8a5be17088aa1487924919cc8a40c876a5da31f31b2d83673b3)
(br 198
(pk 9 32 0xb2ada953a1112a45fa7c9ee4b577a1b97b979b9d1b8243d891e89a7da15fb3fd6a48942e912477aa4e72b5c5b78223a28968ab4ad5d5285237b84ee21148827b54bb5e6ed08bddbd2ac66f4712742844c251e5453fa87be87112a32f84e1cdd6fe9fc9d6ed9df45fb6bb5e92667173b7a2fac918ac3a173dc89455a8e76f547bf68c5f56a14471623bb090e844c254a7add043124eced222f874227b963efd9f625244a2170e9f6fd9ee4ff250a3d6b0a9f7c0819d6cba2c8c3a4b7e9ac5f033f2afadc22a3c5b09cfcaebb586b70b3958524eea7118f5e3194dd8b69114c910f9c2224438559038c8942065cf45d49308b8fdc2944e28c6b17c4a1710c5f5d5da148c5b033f461a3d24a8d50a9252be8de6b097f30c0a7f0b987af25d1974c63a4c46139aaebe67f04ed6375ba45af5512e619ae2b66c96a2174efe9ace22a92438c3fd52f9bf6114e9c499be39a443a43b19245f1e8150a111538b8caf93cb617dfc92641253ce1318e1d17ee16c0c35cb8c8445b3f8747eff4c67d8e65126d9d0ae725d4a4815d40ee1a3b3)
(pk 8 23 0xb94d9aed478572416028c23e4cdaf270884fc0bf63f6ad873b7adcfd7516d2455433f97cbb0452d66fd9ef9c971b77a17c542c482b103863385d1b95422b312fd9f610f0c56f7ff5229224fb6ce5c9fd0a51e7da90b9305ac824aae8124d2427bd3f8e82e1217ecc4e06598438dca5ce4c7363e7d9c42e2a031485aca49e843c31031b9fc93fb29196ceb2850587bfa1711bb0936fd29b3018a92860d0d76550e6d0efa73d98de2594a32d9c5565af15a27f47f1d5b836134317cda02c384317c49081d8fadd650e550bf7)))))
(br 167
(pk 5 25 0x126e7f0e95e736551cfdd5a85019450e5d2e6fa3657d45886542b66bbef98cd5298416ff)
(br 205
(pk 7 27 0x630498f8fe7a138f74e35d952bedbd521ec59980a29f7b2be90c776b9bcdaf45f76f46d54738c22f9a0bf724824d1d4359765c9c4d3182d156475925bef493c09affb16eb42b65dfb2a556972927af752171589be044d7cc2263b31fa6b54702bf671be6a5ea4c7a260cbe17c2948724165e76a8c74d87018746f)
(br 117
(pk 9 26 0x2b415159afd4b873d8c98f926ad132812e726fff51f2dedb412ce766972bd642e0b21995ea5e69b086d60b45be8f102bd4cc6333b1357d73b1f4938c49e8bfdbd271afe7821758c09b124e3d6b2cfed668a138f62d6d1ac2f9c56df460c87ce529bcc07a968f3d1049fc9e7b7c897aed7821f3d6ddada6516de75d3f11acda0b308d6ccb8861cf2b5ac16d7ff5473fc26f529608d661595daa381dfbfd3d44eb6aa3afa83f330cbbf51a939e8ab3b5cca14edd5a24b7ab2cf9e306ea05f021e87a250c33973fdbf2d729adc0a2755c11adba3f42f34d9ed4aff3fd996e13bac9122b2d6fd422e77a25c5c4a12becead787bfe128fa825db54596f243df509dfc4f912bdae0dd7d9c68b0d95f76707646bb305f39eabb17734244e48feacd8c1ed4a5d7b976056bcba4bf56f5dad74597549e299a9)
(br 67
(pk 2 1 0x168f)
(br 77
(pk 1 0 0x28f)
(br 187
(pk 8 32 0xea138a7f6c189534d576861b56857e0657a2c6b3fbf7143e3352bc6713b586c8514dbee379d4a2b5497ba21a9925c81cad034295e39e22eef6710c6b27b2228e780dc097c64522f93cb789f5e352494a59ef16cf9dfa7a909bcb31bcd66f33a8b60556b0c746ce868ab440e540bb4312e28ceb3fb0e81cafe72f3138dfeefd3f9b7c12be3bdb8dfa1815aeed0daddaf2bc675d984aa42c37e81cfe1d15415d0863c40fdc36369eef938d0ab7159d02bab13a4ad15da1acc4ba4a1a2aec22a69f35a703b395b64b3322b7d)
(pk 8 37 0x21956096b66895675a418b6828b2e90bd5fd49bcc64532212e497daf1ff67058a6c85f496a0e7dd871d68d82a501adb2f5aa4168b089ef6576ea024da7a20341591cfbaa58a21acca9ee4b85f6b752da96b25d5d85dfafed52ada5d2297d0c8a56d1126ccbb431f4432eaedf65945b344a8a1b75db80bbe7dc6a0a5ba1eea9a3d0bbd4bad6cd43488c8eb672e111ae28eb6e55bed6456fa1561db34a6ff26c4ed9daf7545038ee1b3e33fb7feebb5992c9eaf0ea432a1fd659b529ac97273f6432aff0490fd4ff7a92e4e2ae048476151f443bb1d4d464165d070162eaf1225491bb1beaf1b0131bcb965d6dd1549ee0abacbd9836f025f0be7d92e43668fe37fa089c4ae68a44966b455206591e7d9018a8e79c59a2fbfd8f15894228a56b5ef4cf9c6f))))))))))
(br 91
(br 121
(br 137
(pk 7 17 0x6bdeb666f80d0873620b1851b9c472472578b34232f99e4e37f22bd9af10a3ed3b44342d425b9d3d5a6396f37cc2b369cdfe1be639849eeac5b68f37a277ac398664cd261bd8331b7)
(br 167
(pk 7 17 0x95b8de632e4a6b24c39c5916f20b4884c0639bd5fb2510c424ffb019c6d7e1b327b04f47ae6138613dbaecb21736f0dc902cd2a216ff5cc5a99a60cb322339217257fc7cedc32d6ccf50195eb31ccf64fe7)
(pk 9 29 0xab496f4df69c0e82492dda9bedeb4e827cbb757e7b166b741f9b0f2fdabff39371b3d9c6d3bb426c70e490de3c87f98535961cd5043663f500b6e7b1337d05479fd8f2da362419dfd90ca0b0f5e37e9e731bf8761aac9c2bf0330c4c266a12331ec130d064abe071cd8f55b4f767e5d60331f5c35277fbd568994b963d6e29c58ac2ecec162df7e240e03153da10ff8fe72ec60c249a28ccc72af1e0b05350f6ec4e5a364408a7fb1359a170e8daff2ac655b281c34752eb63c1756ff3532191b14c4a03138acd424bbb29b098dab233da2918fafd8f1ce085357ae351aa1d776e39b5c560727e18bbb72eda873936d09c249b495a27f43bfc02d5e9ccad7768560b0f5e13c984c27ad056e6bcc9af5385c16b6a1040e3d8d862932b44fe41cd014e6319fdf2b698fd7807af5a55a48aacf3a18c18bb13ed27b0c3b14be4277e87c38e4df150b874deb8c1643bf83692640e6bc12a4b9058aa18963064e5abfb21dec874d976dbca5cf7f3b7acd8c5213fcc0c56b068bb773b1)))
(br 117
(br 167
(pk 6 20 0x219a9cd98d44d4f9144e68dc2ffa97a4c973d0582f937a83d8427220e98ecc1449b1bc9bd4d966f6268c79466ff)
(br 175
(br 160
(pk 6 18 0x22cf72b7413122a0b1aeb9a27f1e6450507865565de726259e6d13f5ec8b4d8cc09736cd07ef4619339b279c19d484666228e4dad13d89ae31bd3dff)
(pk 9 27 0x7ceacab7ab3612bf8bac2cd0b8c27309669f96ad0c25792ac4a0fde8770cadfaf0f9be52046756627b1effd87142eb58f33d9470e633b6896533d897f43cc7fcfa6639b344cf63dbbadeb28644f6304ab0b20bf27a87aad4783676ae8a6866f327ab43727e879fadbd8ca3ddd04dfb041ebd2dc8ddd4fe4324ddf4568972d39367ecfaf56b0a65e69cf2ddac2e4f21cba2895c0a7d6f4cc31fa975bd7689f9427fab7ae53176909ec4ee30ccad9cf618ce0f0d676f7c6052612b29d64914434b136b95e6b2f46721e71ea579e9ed5a16243a94e6e9e86c9e339dc972d7138bac412af3d42c271609e732ada7b0f909a5343199ab194e338a38c19ab148ada8dcaf3b932b0cf20b45cb9bd130785d2e646343e785bd96c83d574ad53456373d5adad381de9dd60743086c6578ee3396f497061b7686786623182424bc586731b9d3c33d92dda8615784a4a0986ea19923058dce6e96e867c9bd6276add3c5bd5bb92ca112585ea436190b1c31a5a73dda40b0d9a772de89e29ce9f62eea825ad452bd22fbac6d39d5165e9f2744d62079c92c75b49f56b26a35a119d04c5db5fbb))
(br 187
(pk 9 34 0x3f9ea411a98be577f4e311bbb43dd5d194138c57e5f1c63cf373d7d27aacca8b7ec31125f22ccae9e793704f3448276f6f31eb4d3a8c9728b2f360ebdca73cfd5bcfdae79fb046f3719162ef1084a29e60dcd10f755f3b7b5c42cd1285d22c21e3faea62ee85dfd35825d56649bab9e179c162326f355bd4f929466c756b0f208be1d3a9e89c65ec90fd79efa2eeafa5bd6a0989cd1718e3ae78a55d9fc4a2d25564e079e65d9879476f2ecf11ee5b791b93bd45ffd3e479a083f81738e0d64a61eaba6a968dc8504668a5df4479973e731138e3510dc89077eef94174166a5c3cb90f54d7383d39e07c10dc584ee55341e144eeed09ead74b99222984372251627079723d7e95829ae8959aa6972c24f15f91b878c89716258b8bb148ad4f209fdb36305dfdd2e7b9a27b976ab9ef504bab8a61039aace973dae3b95e7186e9ae689dd29bda529d449bdb8a25f315f4c7acd16072bc339dcea621b76addea2043dae798c68b3c9eb0c59fee089c7ed8deae714abecb87ab1d36ecbd18b5977ca6505)
(pk 8 29 0x9217d241eba9125ecc2fb8cfe03e4ebcdeb9b31e171344a0b4529a2f1f25fe884d7eaf47ea8d93e4057972966139679a1709ca6ba9cc124d2e4d47cdd8734314b25fa0b7286a6195ffa339d556327b29c9c3ae73e4f2a6936b3244941ee505cb8a2e7b22ee4bcf07acce8bb7d98957d7be2525227e9cc0fa6cb891938fb9c92fe59b4e9e1cf67193c81f6413fe0b09c244d8a4372cfad639b3c8fd5b89134dec924c539e9a26d0dad642ffb3fc1249ffb34121b1f02925fe637ed9afd2cdee628a24a0f5db9416170911ce4b58ac1ed7b1f6f5e7895059ae57f9ee4f45fa7b27e049f4bb6b38c631b917fc16fd85dcacd3d1fe966a35c36b89d2e1a897b47f6dc9e7c8973b949bf5))))
(br 113
(br 137
(pk 6 20 0x4915bcf66bd4932e27ae4b79325c5c638b593f8b3928b32492709bfd2e42b22701ef4f61cc72debacfe1227621df0b0764e8bb534e71bd5fe0359a3)
(br 122
(pk 9 26 0x4215252997a4b031abba8ae53d17f8eea725dac03ad2b44856ec5d450b92c1e3913aec731e8f8890ca937c98bb7d0fc65403127fe335a28a38e47b91d04ebf5a26fddd6b8eee5550a86355fd8f5fe4b3589b1d6b8ee774721deee48fdae92e647735beeb95af6b8d8091d94932a915dd568566e4e8874df4922a9c853ce5108cb944ef51dc9fbf6bc5e74d36f04c6e71ab4d6fe133f7f36ae7b815aa38d02e56b8da4dbfd76034609905d40c968dd88175d94932370bb7efe6fd5427774fd9cd10b9329caa065a23a00f5e64275d9d148a612099ec51584d768b246fad1c7bfd8c32cd3ba1b939b4b8ac16ff6e8a6661cda70140c7f7ec4a3726dae39b52ff2a29d25bf37c06bb0946130913863522703534334f46ebb05bfc8eb4ad29c1c77412977fa4b4e4df346745314a49c7b58e4c7936537dab)
(pk 8 19 0x8d26c96f210ab500aa5164366237c4033a8a933225ff600cca34f13c5546ee8a46f9535bf8019347b3859d7752a93e7455fc671c9fcd4a80d4e231f19a95326bd4a0854677a3fbe2bb5986c24bac63aaec836a9fc3980d02f520ff94854a49c6709bcb14d9c9b1c89cfdb8c2b18f1ddd6dfaec2e2b29c9c575228ecf62797a8eac325384a5daee54e874d6626a3926c7a3193a58241ce5ca82b2e066bd89af8221e525dfc97465d450b)))
(br 95
(pk 5 21 0x37d8416326ac36b97a6b25e0ba8beed0385f0d81f5ec475ba8c81d08cc3ab6aaccab7)
(br 187
(pk 8 22 0x4839b513e22efe8a75678a485c4925799a79d43275e42b428b28f031aa31fad48cb793c24c21b41b310d76928b29729dd410e9aebb21b943a0bbb7a0ba8a51c62fa09dd59a2ca53c9d550173794c91b049dd7f03fc61db0806540ed4da904f4137627c514ebbeb1754917950d6605c497c1733bdc8afd66b2528a8b7ebee83be529daf38c1b0b9387505d58c29a19478b9a8ce1b918ec985aec32f43ae546273da8e8e189c6a563d12a286a86826b297eacc675d17caceb319cd64094c9458ad75218f71ee510d2c074f327e8c9fc5fed087fa1d14e645d464f293fdbb1)
(pk 8 28 0x1ae53cecb955863b1ab0621b8c3a3392e2eed1918e6e412431cf10c7512fe352a94ff335e0e091b0f2c625096f5fb0b80d226de617297a8c126a0c950797a8c2bbd308fd5352291cf036c7f345852a118c75ca6b48aec0733ae8862f518467a48991bc72bb18d4e21cebb54c46e535bf80f631203e5c7435a18bc90761582d3a6b292c81fec775fc2693bf40ed0c844e757e890f45c3b1425c96a6c61d8d4c8640c3cb18951915757671a75c0d993e84e64f259fe839819e53eb584fbd35fda5f1f75b3a1ac86c4e7a18de8ddca0b57d748dc74978b3d1175ca8c43323197c4684ff6ec556f5))))))
(pk 8 33 0x37ad66f53ea8878ac22cd7eaad5a5bd8c556d6b9dd1384ee21d41125485d870ccce2dab49caf2a90f86318dc627a452a24ca6f6dcad1531669d766f3c168a8dd647bcea68c65b9c43a82c325a2a1cff24b4ad7880c3f49d48a4d7b189a7d8a538c2e929b919c658bfc3a0c93ab79ce7b680628f56135fb0e5909cb58f07a1c01a945ad3ec5324e2ff6de1473fb3452874ca7da1dad4d0c65cf566ea790b42b24de0ad973b811c57a0359ab45d0b309e50ecd7f8a39e2268b43aa6a305aac69143c930c3cbd35bfcd46343893e4c775bcf0193854790373a332acc7bc2138e1a9556b6a5cd65d31c6cc46761919c36e723870c93bd03d8ce31bd70a2d8bf628c6b46631378c5dc994ea317946ecd00de25f))))
(br 99
(br 136
(br 153
(pk 9 29 0x246d4901bb472427e32a8955cf15a4a129f44c6a7f09e75d5e73c56d1b48477f70670e21d6fad3d3d4fcfec872c57bdd5a0a28e21b54aaa43a2965149fc61caaae1ccf999956d0b8998309bd138a9a26866a2eb5aa7b5f40a5e1b65ce7094bc2f264e1794524eaab3280f495a870195c4e8dcca5f3f7f3618e25ccf64e293f0184e8425110145ced6ce4c4085d6aa49ecea2e5480ff2017f91dd965cc3a4472b2ed9f04f2c4a7a218e70c7f14a1dc1aea82fb3ade3d80353f9388a25f3f32475b229eb0b8a4b7dd52c9f9eedd0e7a439eced588f5249cde7ac931380c2e3f21cbc27cd32958d5da2f1c8acf732c387484aa5a0385e12b997211158e63d65bdd22274976b13fb49bc14f380c5e73b3639a7cf9493832fac5b3b500e9e2e7395aac04a81bbb7c31afb8c36a1b038a526dc4e6e9901d7d19bdd0c8adae4320cf7b739d5eabb44250da5da7015a74f89159c4730bb2cba7c9ece34893e1c65a9758ac0ef5668670fb41243f6aeda53e6f81e37e1)
(br 172
(pk 0 0 0x0)
(br 188
(br 164
(pk 6 18 0xfbaea54063f2bd5a37acb752bcca3bea44a2f1d58836ad9d8a4f41b8655169cec3e10ead47a2a9143)
(br 234
(pk 8 25 0x2914b1051409c61c337a2625e3534db954b409536a8eaa2b25c81d9685489c49cdd1cdfb091e8e4569f79c04f08ee4fae732a1d6f52ef31a5b8ea52a2d262cec524aad2a9de6dd3dc8e613958813d1472c3d91329b9e31178e82f252df661eaf4477038f4875e6d6eef32f352713f14acda55a5555988e62b658af123d3d4bd862e0d2de071dd221476a048d5229092f026ac9c9f6c82e7a8532f0c12972b14b293)
(pk 9 29 0x33ce9159fb8bc4a2d59095762ce1b5b8bccaaced39cef71217d90ccda63e5bf8433de8937398fc668cd6f1f9ea91945e28b52b334e749b97c152a9683785bd1990caf8606da886b233887c2a5a429c3b71c2a59b43826a4f5898653965b84e77489be5dabc2e7aadda07618b4aa32b32933b094316a9792b7a3f1eb8637093751428de1d7ecf90181ca40d6aace91150dcf52bbe5b95824e6cb3e46a3a03dabce0d2682aad510444b2c06910397c7e199658b2c065e29de8f5d4f5289c2153d784e7519f5967abd139d5e4fa6d2aab548b3e15e6dde61d39c3a2e0bb886aea8dcf956bdc8687097097c7117c69e8b57e2bf694fa33b5f96f5148995860973a9038f4392b26d643695136f942930e266f991bf0978126e837511ccb7ac8f5220b95b2c9f474f93ec2a6f2dce451973d894d2bcd66132f42b1349f262ef37b866a4fc3902fced5860776895ea910bcb48df84e7cd2afdc077ab2c5ab27a291768bd49384e79e137112fa8e0ccc6a0e0dd77d659d84c24ac2f6e922732c9e8a4708926273772cfa2277d84b662f84d8940e3d7ba93f1496fc2438d1fbc41786ed27b9c89b1deb9b)))
(br 203
(pk 9 27 0xa681abb48815650aa225d09661dfb0f54457ebacc40b5052af328936f548fda914be59a21f5b48b80a4081f39c47b9305c27aea25f21d9471bdda456cd0b8fe05266546eed5345f389b436871dcf13f815e0c86ed15e24e6c331536994f445f374aa2b693f066030389a9350bb489a2b17c547e71270484e5638f2c4cbc75f38e726b554d1ffbbb406d23a3a386379d62e6ec85223f179f25e6d641a14bcea4253d0bf2c2e3f890caa85f0e37ad4a544692a6e7881f719474f44b41785e8112bf8b350a71331c499ee5f09bd12aacdfb14fcc3ac31bd5c255f429136bce2049c6f01825e70709b8826445264163e36616a5c4e6e8f424b7aac345c6a32b32b106262b148d3885d9a378f522072a5f56e1b86349ef762ff3e59961271f680e1a969913c6e01548c0dbc382b32872fe1)
(pk 8 27 0x65b9cbcc86077ee1dc6bb1377f19c406b207e73df67708268f0d152f3429305784878673858a2139515b0c2b4082dbd38856c81d0a03750ef33dc7cc3255df05848b8fb10fd6f70dcd1440c75b25d6189475172b4eaf4427deb5186556e42873872caa17092d0b475910943b28652633098d8dc70adccee44952e8dc7af70189d98b36235a945f0943bdc4e033f2eced5b8fc2e35b3a3c17b54623d091b55ade95e55137c89a015528ee39bb6b9c351c4c84684ca2b32bcaa339d4771e9085ff659b2833c36d172ae7086bf655569682ecd4fa114889c6a5bc638fadc94167ddcb2dd22f75c8d50c6aea2ea9397242241227510f8ff64f9c272ccd4944c253d0f45c5be44fde592216570ce1c2a6d0a38932aea9)))))
(br 164
(br 166
(pk 9 29 0x3aa88d178947eff27d48ea871ccd751090bd4fa90e757c85eae38a8afa2f5946e257f8fdb38d292b9fedc7531aa82f8743192104aaacb597b8de75b1abe2a8ec6e7b4e578c9ef6e2abe67b9038de71bad1b8c643abc6f7ccab86ad17bfd4d7a2205ecd72abe7843aa0457950eb4effe718c6746e2061c5e5e6d9d8fa9a398bb96d32cff849fe5665be47f39e38565485c727b28902cd158947e129505dc2715ccdd3d9467cfde98afe5c7ed545f554670c35ae7b1dcca70db8afc59c3331b9a2ea3199deead212ba6c20c5e637f80ea7840ce7708f9522f26c1dd361b10cee10927d2bf319fc59cd30e3fbdc909799c6e73d12d27ca21a2d18f849f5269d1fde65ccd73fcbe3a7530d8979b6683ba65cd4908ce877edea10f6427fc2e2505d8adc6726d73408541a25c3ef3094ebce291fb4bddfb152059a2f2da947ef9c5e6359158b38de78b3b1345f65ae67127c4851e7f50a84adaf56ba6c624aa945dc31c77e4b8940612a3cb4b27e01bdc627fa6738bc07ffbd)
(pk 8 29 0x168ce5254f72f99d4bcc662f8de5d2b8fcc471deb84af2dc95eaad1baf503a8939a90cdf3bed1b8de3197cdeb1cb18fccfdc296f64221fab965e656288de408afdde6b23d16a7dc47d9798f73b0b491cb251c4245b1626cc4fc689b06b2ccef9fd4ae1dd8c57e2ce10fd449965a622e56819ce6910f9cca3f173914414df72c71ac93cca8b0ba9a8df49a4ac529c4d2913f14a198c4355b98950b4c2b073252cead3c190d2273b7c7715fae64213fe089d51b9f6dea44b7313a902e20386952c895974a42e8bfa8c362635ba7d0c2ce2bfe3aa12f00997215b81c77c9a1148b57fea157e7dacb34869f45e2bf1fbbcc568b7f89ecb2587))
(br 122
(br 166
(br 121
(pk 8 24 0x2afc98dce8146ed3936a6d31df14bd5488e7d9c9429d97bc924a446c6ce56e629031efeaf9ab5de67c86e42b47895ce92b9a449c6ce837398da70da372e45c7aa1d51e2ddff0ac817ab4e273e1209c5ecdbb19b75a44a22f4932298709d89f3662df89d0f1b80ee0cd7ed1dba7550bdc65a2ed348d9758c13a88bdfe92552b0bf8cefa0559dfe5dcf8a548930ef863275b8744a2fbbef3d59c2f8ddffb3be256a8f1020d153fb3f724532651e3a2f09df31b09c810db0c5eebd73aedc59c0749872dc41bb40fd77669a442e971386e589761b0ef3b9b00671d32e425b994c55ea5d69c0bd8a0d737ab3455a5ee1b6fc3bae1b6d11bf1de71022e0da37618acbbeb019398627ed1af6ec387237083c376f297f9f1375a76fd56a5)
(pk 9 27 0xf714d6887487f6e34e0e0daea944beba20d99f7691583340b4e3ba0cfcddadcd2690bb7e4219bec1dfb9eb14451d292fc9ea9fedd029a5f969dd6cd9514acb18570da9036a4c8ee03f598cfd82bdd6f5bce2eda68dd866340ece318c6ff1984f9d23eead2f85554ed699bcfca1dee31e9bc47f306569479c4d618de3f46e032b8e829dd93eb91385cb2a219ece3ba445342d7872ffcb4d7547e49e19815df34ee65531b48c652ba133a359c5569958a5799f95c8ea667d84c4e7109129fb5e65d14b4b192f646cd35cc512b5d55906d732407030205cd9331a9bf915aea974fb01bdc4ef134d4d1d1cda44fc28938a5f6262e3ec7e5114930b89c0615ae89bfc8fab5284a713ed6e27159798573f865e1d5cd8a752951fb0b9470cc62714637057fb92f7738fc552fb3b1))
(br 169
(pk 7 25 0x35fb1a8f0dc9769f1fac89a9136f54a30e0a74ce29f6ce031bc1d3e1b95901aef9f6d9e37255f547ad523742c43e33e260354a0dc498613da09d1b8f425880c25a9462c648ece2e1995cbb536bff84e12a06483753d6f0e42072b21c64c4be4894ca82e422694406a947c5484bb5fffb037d8eec7e0346eeb9f17c64aaff210b8ac55fbf500e03a9856edd612c5eaff75)
(pk 9 24 0xe717c5307193ac95df2eb4caa330942a49915369adc25ad1444844dd2a8250d8e2c7243a5e649e70ac9c223d26138501b10af68aa870ac55658c7a250385777deee751e8ddd7c20ea11f8ba15a12c54d0f529ee4bcc488aa9f08147b828a89cb9263d09e76df9249484dd018b8bb15c30af395cc3870184ff84e6de37bfddad754ac301787d4ff1777d0fac56e557698e7c408a9c2f15d8f4530701d8836d73918999ae84275d926e41adc4d6bc38c6622415669d417536fc4b250a037abfd0e3da97493d8bf632263bb5c4d105dd4ae0eee6c7364d9d554a7c4064ba7f382ec67bc38ea438fb765d98fb4d3b0cef8409f1a78f456e6739ef0ff934efba73c3955ae4193ffc8dedc59bbe4f13eed6e4184f5c27f97fad561c919a813e20b89d4c4f630e572cea9a6e6c01f3fe41dddbace7b739eb3a7c38dd61d53e3cec3ff09fce6364631cdf38c7840ac306c9c3fff1d327cfc408885e1c94172a632ed3a8b99d597758450884206fa66c06ace5cb5f9cfaa3f1e24ae105df9492a98cc498e6c36eb6b9eaa5c7e69efae11334f24fcb169871af0eab3abe6f705ff6383623f3d6d5053f6b9ad5492a95fb44a9)))
(br 174
(pk 0 0 0x0)
(br 192
(br 166
(br 87
(pk 7 25 0x261493d329b3548146d26cf62d1bda66337dbfe118990a784fb17ce257cfadcd3922b12813333e950a4cacb157ab0c9ba93e7a85d36cd1ddbf215ba5c5a5bc567aacb490abfe70a4d2554cc59661b9c9895ea63e2e69f7e0eade31eb1a659dde6622a5315a4a06a518fbd7b52ecd4fa251515a4dccd33f)
(pk 9 29 0x26e494f4c99af9a7d8a6a2b985e2e2bcf80d2ef5145c227cacf86a2cd09b2f0e422d0faac49cfcb0197adc670c57329a8a5d3ef5e7106e7bb3dd8d48ae7d52b3dcc56bb3f1d45a5d290a752f398b846f179e254153374a92e4e7269f5862f9ec266f14819cf760d7890e5e5bf098ffd7d33596de9863e96f87375ee7ab0deec65795cff33ae6a419d4b7a4a3edee711c8949b32bbcdff7d1dae15cda6a41d6e17a13fdd4517b909f46a91fb125c7e537ff39962e29ae6b719dc2ff92708e3ce545bc81158e576922aace751f5589722fac4ae9b10e81ff18bd840ffb84c1aecc4b9e7176a77f528512f153ab7a5f1bd626f39da629e103330a8994b9cea2f3df7a3ac373a769b12119c2a5a3868f2e85a33f3d4a14cf8186325f855f17a9addbf5672119d2234522abeaa3aa576b0cde958dd9f59a6f4df731493eaa51349e1158570c5ffe5ccffe1f50ce152d491bdfeb799))
(br 172
(pk 8 20 0x398c6775d84da9a5c97910e6df8debb17b4b18b69e5674f268b14d8dbd5df1c2df2b10e833b8b48bbbc3064df738cebb917badeb714f2c19a27c44fa7345a7add4cd27f19135fdcc9485cb5251e5119da61eab5d734b9024d8ced3399c5fc5ff3e85615a2f0ccb51e16ffc373a732d6f1f1e70b8ce409305d733dcd669be732b8f44a717badd9691295da1cb79fe6717b28a6a98443ee7d26ffd2e2948a0d9d9afce629be21cdfeb92b393697d314a04912f173bd16fbbe339df1898d0e1adfbf8b2d7629bd5698ce40ba877cef322e8f16aed9d9cc39a5f4c8b66ccb5bce21714ff884d17867519c814892252cb3885654812b8cf77ccb2f27)
(br 169
(pk 7 20 0xcb5365933eca2a6a2cd3710df5317176e2de9479329fe25da2c68332b3c3b8949f6a680c67708cddf13c64ea339c42e63386efd446ebb0bb67489eaa9af587ff14c9e42e119dfef55f7e65d84a77c9152222454dea5f34c63967e16c650ebb4f968c601ba9587e516595)
(br 181
(pk 7 19 0x1b90df7d3ff4a458fa5c4ede8f064ce67f2bc949cf6f4fcb98b8c671088994944177dab398fcfa976f44ea65c80bb7daf4b8b44ea71639dde6668b197737f0b90377c6ce03bff5e73669ea85cea560399993c4f73cb19ce2d7eace40972268b15bfe8f056f549f4de8f4a673d24d8ff7d3b54856ea5c85cd3fe0d70b355e1582bed6e938735cd765dba939f)
(pk 9 30 0x2153e9671c98c4e116f406d31344dee071f9fc6dc775df0a3da3226d79d56e3b8c50643cb8440dccfaf56f5cea3abf2f367da5cb69989ab73ab48ee34270a167ff0656f1dcfe2fe571eadb9e859fac673fd6e4a377e8cf859dfe842b45b32adcea57a9bf8a156a89a259f097490bb52226fa2d32784da602f38cdea632deedff094feec2d5ff252eff88afdf444d1be3b3f9c31bb0c7c69f216754e69cf5df089452e317799fb349f3d56776dcc26c60e7d6f4853fed1e9dbf75ce2ce5cd74b9069bb2e19c9c5cca6277ccdf738e6fa32e9f4b9f518a1f4c7699d7d7ab5f90a5a84e769b840c0e6354deafa2d3279621c77c7a6e93e9f7fe16e5a14e77693887cd16e9533fd09762251f2e033fc9be880ebb211f7ce167f73165aef92c585bd8f9cdfc457e3d45972206ef84439cb873134bae6cb1efcc539f24573f509ae1311ec6e5cffccb3740cf53d13f17)))))
(br 188
(pk 0 0 0x0)
(br 190
(pk 4 11 0x2373a898de17d698a2d735db9dee1798c9)
(br 117
(pk 3 3 0x51495cc51b3)
(br 186
(pk 7 23 0xb324dd83f2b0564ed70efadff080fa4ca7b01f5ea51ba13b54ba495295814a95f1bbe69b9edc40fa9eee1038151b9aff8e1072f8c4bcf7573191b9af528d035532a345cfab4cf93eef5a49684e1a2d6b99c16868ce651bca898156e2fade0ae917cd263278cc69f26fc67f70b4bd090ad9c535672152c31be5a296237dbf632d99)
(pk 9 29 0x2485dd6cd1ccb9c58fca213bfc7e176a297f86aa49192a6de9bf618f50d6a5a69ff06aaa44a8cd523aa1bad7f89c3ee0e9279d6f0a8a72444170aade0bb5625df152f32e5bd08a14752b1a81dcdc27128ae6d4ea8dcf45d6339023591246496f24453e12b3b58da64e7fb850aa6880ddcf6bf16c84536e96f1aa906e7d4984d9a9169bfdd64233bd4810896f3be15293f033b50737429b9dabac812a5ced53b6b385a342a7e4894d4b3b09bdd084ffc1b5bcb9efc16839ba270880f4c0186dab1f205af298ef9d7d4e63742b2a5e7fae6927fdb87559a26fe23be032e4f47086958ef8fcdd738bc265b1eb7eb72f8a6fe21695f31950af585589c20e14c9cbcfb01b4cc3ff3fe447e75f39a73758fa444df91734aded4eb738be271317a116f3d16f2d9d7670540e62dd75ae60348852c33ab517131ba17398ce05dabe2567ff08adc420bb1708bd6e1a133126da96fb39f12b0acf40395c9b33fc85662f01b4a8be0362072cf84a3e4b7cf670db8a7fcc3630d6fc844c5f528b62cc8f73f98655cefba7c975d6b314e494a6546e3f071efcf2edf8f5532d80ee77e23774c61df43f05ff3232dee96f387b4c670974ca34726fca508cebb4f))))))))))
(br 187
(br 137
(pk 9 27 0x334a25ca1456757ed1b98c815b9798ca9832bcd0afe2fd94c94532e457372853e2873e313eada67d0654ca39ae726e8f7fc2de7237945a8cd3579f513e95558e6852f3199f32cb9998b0f75bca94c5c0ac9b2ea9c94f979bad563d21c946516ae15ce42d87787318ce3dd5dab1f0cbaeb79f44c8a632eb24879f1462c7abd1e41fc7fe644f92df89e7724dc925ea1d6e4a38d5c2bc9393fd08a67a19170962c2995ade156b6619cb98a3c3aac510e5aae65e7aeb74598c49246325097582f59b3a9732735163d15925799f1bd51ba7c3c30ff687493a84559d66ae2a5cb2cab4396f215bece1365c8f596f5ae797a49b895f3793f8a7d79edea4be897b645703f2c26373f8b0ccd8c9e53cbc323e426f7e9e330eab13e4defc12e0c566975338810e5368dcaa62322b73996ea830949b7b8ac33cfb9ceb6e5985cee26d3ee73ac296e840d9c9f23dce42f0ed4b7c31a49b5b9835b9394fa5d70228e294a2be86c9e17a725e69f41efa271488e617769461c87ab194c95465423b7f098b0d6f61)
(br 121
(pk 8 23 0x1234d1028f3afe4a375989459632af3c24b22ff52f32ca4b79866e48789779b9bfc359f5fc49373f8bdbd31172a2f55cd4862b252fe5d099f1ff812c895970a3fc94f5b2622a071f060a9cf24a8ae6319584251ccb2e54a635d3f8878c6528a5261414de58c7a0f4294975735bcf990fe64ba1952bb14b2aad9b9ff6e19d2dbc597f07a159b9951bb810758d56b317fcc60c0a5d0e995ae7f79e170a574f17f9eeca28e4d8161dce3a2ab3226d0997f361)
(br 117
(pk 8 30 0xfe27fb96719a248ddbf8b8132ddbd4aa3ae662306e20f1494736f30d743a13c5639d907bfe49940a38b9d225db3196ed6aa95f9078cd15da48754bcc294ef98cbc072de7679f4852e6c525e64cb491cd995cd7617d98c7a5c0864144fe7d9cb2cb17b8120d25ae39bd2f11a73fab5d62f472ef371b49746afd7b769702ec1b8f39f89ce7983fa90b9d79ea383a0a1c7dce392ff0e4a25e6cd5473102a377f10f0737ee97697f9c79c79a37029473c4cac23d734c7c3c0f3be7c1a7cbcce2b32e45e8b4929894c7ca0e47439e52e8e6f73d1308739a69e724af360ea89fed47a9cb89b397673c09cae054bf8ab87f8e97b498338b8128802d9b0678a5d96e506e6e8adea1dda994788e4bcc3ff6379)
(pk 8 31 0xa73abf992d856c94ecb0edf37890bac1e1dd3fee0d828f351c5eed636b9d672c30c709212dec62e9961b88c6de6197e259b70c838cddf898d3c394f8cf287f3cd5c5731dd984a8e5703f9464c266efe3a7b93dabf0fa278ad96126a295fdae3ff5bfc1dbb18425aecdfd85bd3d4c4f758d873a41e69e0526cd4764fba87453c576721427b36d2a4a27e58d64cd298e436b3760c3bf394d976ea5dcfdb817294e30eab9a4b35bc36bb5b8b7c58ac252e27c94f9d5962b5619d24e30b98c4a5355f281db769caf558374f9ab5d9ae51cbb9e071513c6f37e7))))
(br 91
(br 219
(pk 9 31 0x2143998ef90b9c813121c3ab78ce755cecb5c64974f2e6567ec942f94df4424f390caa8216379538542995332215e4bb38d7791cdf44c46f7cdbd4bbf651388be1d19b672aa7d7dcb145fb6586bf0a9f344ba9b1ce12a2b32c75473a88ce973983266d4c336a69b2052e5cae62b912ac9148beae4f895965537456ff6113e55c21e4395d7637bfc1e1d5917cc4fc1ccacf88ee377cf65a1cc216708144d247d4859d9c456ff4ba2c050f07ea72ca61d17a5f2477a295731121fedc85a71347e10b1e68c87462ea1d44948fe1cd399c197fbe85262fe3f29c6f17cba2d3181467ed5d95f6b98ed382479d398fbd4bd05a946f0e5ba13095ced70995d8ce0754492e2391bcc2575f424bd0761d6317c7ec66e4e1384a44d0e8947f0e6de70a13a8cebb5b57d2bffcff29c63cd0ec7e1d2bada2be1c43a746e17dd45a156de3c85b6e7985a6f21efabb19ca38c6aad47fb184a7e12f38bebe8de4fb114f08ac793fb4e2fb8648c245bca885f278b4a854e1ff3d8de790acbe630de7e02a7aef90a5cc9bd288aaa50fb3)
(br 227
(pk 8 27 0x92a2796fc2e8b096cf35bd04bae1ce1b8bfc7e28950e4a38a6c1f3974f15b4ca57199fc7a3c08ffabf0de6e37fbd451c66799ae723fdc6f2739f84d73fecab557cd481d1d467e7d7155b4663f7b3843c03e1dd61b2ebf6b73ff08fd88ab5df63e5c8ca99c29b5cc7f790e7d479ff12a2c7ede95654ba5f09596c60731fa9256f4c2513d72cf5cd07f28e531926e5eadafd873e752655bbe671289c254392f8f3665dbb5a85e6dc6ed32adc5f0e9c4d71cce525f33c9ed840db8cc88755a97695766e15b4dfb5097f07976b362b78253c85cca531ad9102170e5dd58c3243f49ed02d8c7195126e0be1184212a12610cd7ba7599a8eb1b9fb21b70a760dc673f28fddafe0f2d)
(pk 8 24 0x1ce631cec6e330aedda33ada14731f09c2528f931c38c62471969c62d6f31981cedeb68fc79b8478f02052b994baf9bb53727cf9d48c62fb5cca329916948525a321d5e816242bdae51f954ae708a51694b94e23f871f32aa9381ab598af38defe02d76b242a43ccfdf339d8c5a73d9874604be28e71392ff18a895fb1348719bf6e152c31fff9cacb1c81756b70cb18794e73f395229d98bd9229326afc1dd7250c61d39630e1fb95962b129c479ff09490e8cafa0b7ec6f28e312a148fc2463511505b8cb43f2f93fc3bd0c3c24f955927d4524aee50f)))
(br 83
(br 219
(pk 8 29 0xa43a2ed48ab5c3acec56d395d2437ce55769098eab39f37318fe643fb1b4a9c7d94ae62507a2c240e161d66765fb4290b5c9e5703e1994059e6c645126984c428d965bd4bc2698bf8b34442f9218c94939a17cfb5c59a21226bd5c476b9b14426e6e939822de9459a3a14d96f551088b79c7379c5e6fe27aaf59a1e1789b6a85cb8cbc387b0f38b351615972551bd733119c1e8b7ee48a21661336cc4a27c3f7a650ce615cc1e2529995b3b2d668dcfec32a850aac7ce5f076539e239bad3e520ed97f02bb58d5f134f62f86daebb03ac9b97616fed3d70d76256f4fb520e6eceb9e25f0e7ef37116920b874f05e0f16f5205058cc63a7c3be6cdd062948b0d662a0f49336c238b5f9ede074fab428632a7aa95cd1b8a4c33e8b0790a14812799e1)
(pk 9 30 0x27ec86eb1f4faef8f4225e6398955672a473a9610e72d7f8c39278901da9390b21f849f32124d53eb9a16c85e64c2fd82c25cf5b5fbe7315237bec52e746e630f74c4a8551b97c9118979245ec6e50f02e5e9772b8151efdb7a4f192f3309fc54738929aecd42f79d76911df594f157f13d12b8bd29d73659345e9d62f416febbe77f1728abece729cdc866dcb0e6a3cd84647d97a903a919b4ae65caec736586054b090a5d9ac36f46564ca1d46e4a166ed1b87216deb6773c3874c2cd7ec54a39c466aed47b7a76a987128a8cb19a78503a5e1e378172f13ec654fe35c3090af38164a32b0a14be0a4a6abe71707aed1b8de2b318bc5466cc152914b3b0386b862e8ddae91128befe16ed5d8bcd8461b1a5f671fc54d93e6b2e2669345305c286b2efd8af610b9ba1d6ce3d159c59a25152a526beccb05978cb4fb5c9e612a1e12a7cb7aec5653b3e1f5))
(br 108
(pk 0 0 0x0)
(br 75
(pk 9 31 0x1c53e732bcf183199c4793f57cbb5cf9c52c629923f266f17285e9e59cb2443e1c926b979689364c6fd97c34b370f5643890bc6be7956a42c9f13c94732157dca857ec925ae714e5b675ccb99f84bfc9a4f9c47e2b0e60fde75c94a2e717c1f667f8875119b3321d8a932a37618a25a72879cadd17d846b9ba2ebd0eef065157c4a0f7d131c59c25ca05979b5232b0c79ff38c7ee557196745e416be94781025812932bf9aeff1e4bca2afef4be8c0a9b983352c30e30284c3094ccc3765dd983ab2deb4e579843b3acc23cc2db8c3ae5873ac6d9b8c36e35cb185fdb39d6856f42d9a05b1f38c26f14ca5766119d0ab32a90c6eed02e16111872dfe25389950a5315b67489e45ffb05c24abcb57d9a0b0bda8d78131ae67f73bfdbd128fcc25f05ec09e44ab35dbf617f2d1bbb4c6054ff5)
(pk 7 25 0x5d482dfe33b7a59e13c8e34dcb4acc59e705bfb180b6328e059f8e70b7694ca8a5853eb2f2f3ca62ce117022b488f53e9850adeb2c25fee13b4c654be38aed67563abacaee538d9bb672dd85c2fb0a22e713ec7e52125e31951c5c5417d390671995cab68bc7e268a6acab8dcc25594732d567c8fda39c62b7d957765dd9092d16576a27f5cc252a610f)))))))))))))),
(br 160
(br 114
(br 117
(br 123
(pk 7 26 0xb70569ad138cf972b5cdd57f70d7e8342c7e8d1202fddfb2335cbdecbb84ba8b726fdbbdf36f9fb0d322342079ac1add533dc6b0bbe8251714f729909ba07d782d2f0fd19980fbb81cf2eb7e82c56391fa3624ef6bbf6dc8a8301d8e728d21620080eb7193f15d181e35de26d7a7f8589b427fa05145a47)
(br 169
(pk 4 7 0x3953e0f0fd5c95fe3279)
(br 151
(pk 8 25 0xa4ac061f16d27efe6109926295715ce425d71161e538a3c445bd03c04e24be684a0f0b0ef9d84c1f8f81e02fdf2995ff9f67b80587fb8e6256772eff2b92f6ab7a079c9c5a59a078d0dd0f8b771ecd7a6bdca2a3c66ff0ceee8c268eb32571992b5ca689ecf3771eea6bb216bf138a12ef4fc82456da973b48a42c8a0246457122ff84d9291ab8d70ed84978a716bf54a37d763b8986e7fde5b9edbd192d)
(pk 9 29 0x4fa0397611878163e4130935ddfe07c912f3ea6c9f4d66615be241788f7ae461329321312ece35d4dcef20f5770751879e2318919f9e094576e7579e6319676164598c4c9b185e2793aaee0deb8cdfe4673149e44c253246635f77bee27ddb11898e65ca5cefd08defb65239adc4d3d9c47bbdf38e75c334da7c33ca340bd21d41600c77dafdc8cd7de9ae15ffeb9c8c981c26bba09cf6d3e3c7e63f3ecf6114fa2369b5e6b0d81c9b4f8b707331fb10d7fdb726d3e3b8d1c8a2e24fe9ef34b955c1dc1a4c1e4faa4f6424b15ef8167eebecec73299ef14843e9e20929079f8aa38da7754d77893fba6110eb4918fd89fa8aff23459c47ee72122b6fbd3ed29cf26c98f6d3bd22da4532675313202e284bcf459173e7135de4514fbfd1665fd19028d01))))
(br 123
(pk 9 30 0xef4edfa397382cae49234f20c14ec56893b23375fe391b1d80e4ecdd5a2be8aa0906ca9d29bbd8acef038adbef7cc72489051ed7f3c3cad9b16333da746fbbabeef7fa7c37c919b16733f5ae59c0a5bba4918e54c837584d1dc29e7fb8bbf9fa6058a7167e1fa7c59fdf0ab5c166b26c02cd6946f310883d247e2422c2c5b77136b8b3df42b1bb17afc45d7c1c56753bf5bf0142d3787d7ff1905eea74f8e77737c0b1595e48f7461bfa641ab934e8f9a76be8042205231588fae7be37c76b987d15bac1c96dc1201c9426dc836941d86eee12858bcf95f5afe384f1e6c0e704fc6d75407ff16779e41ddcc75f4566408c5e164a3ca7b9459c131d81e2c0f19a7d259a7dfedb87464ae911a104c8b3a2c6617a2d3b57eeea6e6f9170a193d31cf3d1a7c5df5de7bfc9dbdc41c5a9b88b3f6f90a56a629fbe29c92eed78584d247e24458dfc5997be929139b5e0eea758666fafa072e95c6f7b9f3eb7be3f3cf9cf204ebe53e624bbf1edc649e9d423a92472c5d6f7cae323f5f434bba0cc72106f5fc5)
(br 125
(pk 8 24 0x1d7dc8eef0557b0b02ccdb394e751d5e47523a2bdc2bf7c079baf6ef7bedbf3f4a18f4a8c8a2393005e94e26b17bdd3a23bd98eee265302fbd157406eeb71ceb772317948989faef7c1cf77789a4fe8c8cd5d2293d26f6ee2a38a309958734f01deccec4ada199c95407d34538fdcf72363191c60beee52128a5eea3254bad17beb981c3a238519d2690dce97706d4f790a27a520ba85e7542a5c72ef696fa3aeda763f)
(br 109
(br 143
(pk 8 34 0xfbdb14e29c767183d76d731d4cf1278ca7c3a8da577906421a524ad27d93cc7199ac06cecdd20c229727cbdae398a46bf4db134eb493cc78b6941d85852949161d1df63ecec76eb051d798ef80fcf3ec1d8584a5ed2ddcdbef14fa76e069e518cb4aa6e7743b6d94e571746e14d31429c5b4a7422e501bbcd64e954fb4a7ba96762f6987785058a715d48a3a94e8575ddda512df43d9faba4a232917f789a12e9bac25972dc98d7bb9934dd41cd315c945385f7c533a8bce2db694169d42a2bbc77ab9745cedafa41b5e4f79e325ba10ed14ea3a95cba36eed39777b2b01bd642efbbbf21b69daf38cf6be835af77b4e7b6ba28ec48a4519f4b715c4949d499a5e4b55f65bbdf2f04fa83b3a8d3dc2c2a54aa40c27150a34bbaf604aef6e9f45d2c1)
(pk 8 24 0xc21dc7746e4aee71802ea03b12eba6617593d16ef26c25a6e13d73adb8d7ef39095f13f5f6326b867bfcfdb0155cef3bc942563008bdca8c3b9fa3bf5d05d464ba920da0974653cd761db2136d4e392ba98cd80479e15a9eb82dd5d6128e5533ede5a7466d91b08ea46791341c5ba34f1d55c6b935dc220f0eca525b69145984ae247edb8049eb9094ea6468366d8ac36074f95da500ba8369e392102c4836baf610db94e46ef2b9e577389d4fc094ea9f4ebbc8c07dcf61a39218a20808560e7b39509154e332b8c9c6bbe9))
(pk 8 29 0x16e4c684f5c060b668fc65143f1b6d8157772816f7676f3c665cf70d331de5dbb8777708bacc737d3a0b278f454bb9fa2ceedb8270a2a3fd70957a26d5c64f21fc53bc0e361f93ce25386bfc8202f635cfc9b1773febf709ed9024736da448340d014f0196eba5dc2c7ef714d3a64ae1fc51c878341ed9d166f44f61668c279eedf39e5c8b77b774059cd5556574fddc39a484aac996ef28ad7873f722d25eeab27b5e0e30fbe33a5)))))
(br 174
(br 102
(br 143
(pk 8 33 0x3ddd61f20da657b8e6fa134715adb110c15695c6d668a3815fedb0d209cbdf71ca4064c15d3fd8335e6e3bac77e5c7f6a00f2a2b2941b906136ab6d6d9a131d27a5cc21aa637f48e3a1ef16e7c11c9f3147151c8d03cefabe6f806f6ef3378e3b1afc9c909c599556631696e45295ef53cf1d0182a26fd5b41e1df70ac4df33ba41bd41ef7d8ab609f120e99fb1534bee0474c99f16f76c82720ebe62f199ef25d64197594de6c63258faee2949776f076b426c649651a6944f35560ecf782e398b4d564103d20a6ee5a9718edf784c459363860d07626cd82053ace4836d618f88d8575a06fde15c90ae5c2545a0c27c709d7c3e15805624d8f994c63971d5c36cac7616a0b48955f0d80c3e07cc474ae0ed8cf8bbda8538b35ffbb)
(br 136
(pk 9 37 0x4cbfcef5375bd1cc57cf2907bf63d45972ff135259ad355bdc03c036bf720cf10bfd615a78fbbe353aa1d267bb798c19adec6d8700d36f505d3365f3d8d059816f5fb01a4eb83cc9bfe08e49ed28aed8de9d1dd21eb436117a977aea6e5c8ab1099068b7f8acee46f7b92e2252d3bb866c35fa5e8efa73d59d162b61dbd1109b8a5bef56976ce7bbb34877e8a50190ee7ced5652deb349b2617db626721367671019adbd2e43af56a0d8273c28bfbdcad20ac13cd1adb0e835ef4a6a8731caf1bc5ef7692d073ce66dee2f9be826a5332aacf6fe13e38a44dcacd77aee84ef571f87cd9b0dfdeafbdcf611729883cb94256aac79b5b45cb10bd1d82af742db72f3ce887d336604344127d66d87836eda0f7b48cda0abc12eddaa26c07fe2bd085cbfd56de89fbb832b5def70e66e9482198d83d5cdebbcfe9d7ba9b972050d95d56eb3bccd8e6bbbdcb902aadd61b1bea0dc43c70f9cedb29abeab37d5a0f2bc699dfbb86d0ee3976c40637b481ef57fb7ed2836c4e894d77f734afe422f63)
(br 164
(pk 8 32 0x1de17c546844a4ca7b69b34060f008a58d12caeb406774fe7507b16f6ae783f6caf147cf72b5fe944a34dec5f2a07b4adb0134a56ed95ea4016bce0bfeba4d28078e31f71ad7cd29778b1f17569b34722535637f8965b95dda5b7ced7ef3c4a8442ae04aaf90fb9effc5ae82a942262010df4908b5f78d7a66bb66bf35a914f9e6dd1e8b72b349725c043dfed30e07b4cfcef3abdcf3c6a1cd47e5a6947149111fbd4060f7f8230e6b5b025db60b0c83bf3a2afba83f251e84a2252ad975ee08d7d165374a37fbd08544bc7057ead47522c4bdfb6018df31d5ad1cc4229657974751fa0846be39537336f3ca6b6da9c18ea55a53a4d22c032f495c715a9b99b3541887fc1a5a779c1897b677889b61f0e1f)
(br 113
(pk 8 32 0x18b6c55bf98db945b6cdf71c6d3c4dbdd67b1d1c8664fef06bbc14627f1ccf303a9eeff984c62020dcc71e63937c0657be6a65b9e6f8bb31edca7bf6de8fc54baf7cc7ea00bd5a8947ba6e1fdb6c57a01163bfb1d309b91a1cf2bcf15474e8ec665d1ec1477cdf7edf317c7f7d34a26a6e28e3060a6a87ad89b91a2a6f8da7b018fc5f6b4b2b8138b5dd0a110ecbaef01b7a4f69a9b83414d627bd9b77d43a5894016aff72ab75a79e0db1a9e77c188dd29e2e5698da017ecee837e76e4032a77b7def8e47ead81b6e47292fe15edc86d695e874b1fc9431014bb5d70689988a3aec8153756e90043c33630615a159b7cc7e9e5d1c95e3364c1b5a56d3706ddbdf214b128b3a1cd41e1b2ba9)
(br 105
(pk 5 13 0x3e3fac4b96f41ba555ab4ba753f90b350e57)
(br 112
(pk 8 24 0x82c5a3abe656bb8eab66adaf73a203fee6b178a8de117ab8e1a010026678b1189303f5f002c4df57d9ad361995eed77ffd20e92be02c4a57d7b95e6fa2dfe369ef0e42e38af0ec3e07c7f8b32a9ba4804c50f8629b9bedf86876b68987dae1d17e0817bc1a3f43e66656bb34d6112d1fc7f0f87905c777e94e3bd871f4b05fa7e84516c53af709b5dcab69cba561afa3451d4dc9daf84c15fe873d40a8b7f9acbd6a1fc9d693e819ec1a87011087d6c1dc83cd59bea41d29bcc2651cfdb54069d57c6bca8730fdc15c1ef1081bb36af0f9eccad757)
(br 185
(pk 8 28 0x2b0d568441e60d8638ef77f6fc837783d9a03098fe3af72b7deff0795c3e077af0d0831275b7794b6cf98ecdfaf806116694cd5fe3f1330e74afb13f6de837152b03e366538eae0fbb6a71459be578acfe8556977b62a28e260f57c3a61ce9886ccb2e56cfe1b07877243330c3e26ef2fa0d6c5e3301a9b83caf328b3a755a28eafa495cdf354b8fca43a2feb81ad74ea7d01b4cbe92ff0e8f41e7f778fc04821aad4fa62ad84524d603e5002019acbaab1b40266260ecadabef1e0c7ddb16d337062eb0c692ef7d863614dfbd57b7d6e52fa7cc358eb87062f99f9e3743d5b0dd0faba48fe1c416d87c3a4dbbc5ec31e8fd25bd3dc3cdb2a65699ac4d5b71cfe1136f5cb41aad995c72befe003ae96409365f72b7ead7f8fcae2d4f)
(pk 8 27 0x30c3e2e87e1f1362fee3b4c3b558ffde9d4b3354872efd2870fda62ba93584f4bee03ea48bc30883ba40c870f0442afe8707948574a1d95e0a2bc360dda39dc9043c0306f6d72844efff1c98dd90e033583dc731559955b4b94d69d7b6adb6c9a752e3d493fb94ca820f3bd49f138e7e2f9c71d857529deaed2ff56a787287176083d2eff3517ca576dbd715a1f7b066cbef72e8efb35de653bdfd2c2627cbc589642666f3659ceb250a56a3d07885deab07d6c12e9e0f9758a5c9438d1165da0a5ca4fe0f154586da43a3f629e13771dbf61bfcd4850e0236c6a74662f1bdeed23d1f9ec1f71d5b2d))))))))
(br 72
(br 143
(pk 6 27 0x2ec82ef3509b90d5a0bfda73e0dd6d799a8522d26bc706bd9c741904b43e5788557f319eef1dfc1a9e352171f0cefbb87492db62fe26f893c2c69d)
(br 127
(pk 8 33 0x20ba9afe399a5b957c17fab442271130eb04cd874bac338a130d6e4f6d789abef1691a6fa35d63f4cf8461909835b97f9989dd80b01bfc6f6dbaff46fddfb8ede75158459ad28fdf337d86fc8ede751fb0c2d5a41badc2fe66b4a25b68fe5bdf8faed9dbfdafdead3bfaa71156941e0308975c2706294f67f21728144aa6eaf99b8a77aecdf6970908eb86af2298ea6e3f37c529c1abe3622f5b5ee3b0d88ea8a57b48f30d1b6667887d2e89bbcc4e266975ff0cc30510d7caf908fd326e1107b49c186c7995f770e3a87b999a57f01ba8153ad23af7a59c7e1348ceedaf5371d6be6fd581a2f898ad6d826f330662d3868b95a45ebd5a5310d699761)
(br 125
(pk 4 6 0x5b4a877e816ea3f69)
(br 155
(pk 9 29 0xcd9862fb4afbaec5568b68eeaff3be093b5f2bdaf3bd08911bc71c81ca74be965e90b8efd4f37c25d5f595f7f38e7a17d7437dfcdb2f8d7ef414f0ab47d237e6de2520d05a5f32f46b4b7d0e85f578e4efeb1b65f45b5e3912b12e956129495e117597240bfd4dcd6284dcc6edc7213de744f3ab4aeb213de73298617ff5163d57c6c3ff38c508c4bede815fe7e39cbe6f8e47ac375b4994fe3f351d58b8e61a17f86decef156bb2f988f41ef3c36257ea2caf1a208e44cbed24fe39be491d2af0cfd6a657f90f0814ac5af861155bac8a361bfc38a41adaeb5595e34ef61c918aeabe17d156d0a7dd895e99373abbcc35370557eec62f63a814c5fc6faef4977ce68e2f8c70d0b7a6187562bbf72bcca393f9beab22aed1677551d6e54dd5f0eb5ecd37ff2e73f50b83385d67f2bcdf5599b6d18c12ef9d5f30c6c84f387)
(pk 9 33 0xc42f30b2e47af3dafd29acd59a262ad2d9b14df06949ad16256f455040d7cdfe429e631fff8a9bb5ee53bf5c8b57a0a28efe94db626a7fb4c6fd146b4e426fb6f4af3cd4bd3175124ebb663875d65d6bddebe8cc632944a17da98f1f9c638618c2d940b2eeea8b136f5ff0e088ab7a427ba7ce90ed290ec5ea392e9f11d64b5c7a268a1e21610b45d4f17a936d7e2525fb908ebd74e98c6d417bb8ec4526b1292eee5d7e454c24ffd1ae5f3d4be93310e8c7ee6f975fe1135bf4332e815166a71b7a3cc3a63871bcaf61835d48272379a171c753ba639d18f78aed9de2e84f4b30894c4d4ea5f17b9484695ec371cf73ab7a6f976752548f71a6be94726ae541079746687e70732e5d2e5afcc484af6193d5f8a61b2dd9a50570ede8ab4a378e4eebf6c2c7d4dd2463eebb9bfb61d38369dcae76193d3b76e3abe7b451b0bd2fb0cdf328f416bb9ec17eacca3961989be9e6302f8e43c23f69)))))
(br 84
(br 137
(pk 8 33 0x7ef7802e3a0be66516731d5a35866af3c8a0102aee85019ac7edb53737c566bde962a333082d689ec367779da6d22e51508847e1b70b0dc77f669b6ab30e2c395c26695150b35fe577e98454d46f69416198b18558daeeff694b966ad106c04d2c5328d06c7d73b490b8e6db1dd86bdb9d08b8fb3b5ddaf66a9bab7bcc26bd5de782cdb6956d41668fc54a5fcaf0d9df861d06dd81483561f)
(pk 9 35 0x6a42d28af1f1df6760330d887c05657b87a36213f30b5cae0f184f34e8a9765a186970daec34ca2bfdcbcf06e1f21f845ad7308f315260d7f3daee632ee633f98e378ab4aad3d81663389fd895e1b6b8b4bb3f8d4e836c3b634abbf51e605153d89b845a574ec30cd4bcdaf15fa8ae79868adaf71505fb349d83de78d4aa120c1b8af1f1df0d87ccd653d854af7706b0df112d5e1eacd1a1b7b87caf5dc1bbfa740ad343d6c15905aeef57d3a1bbbb0eec5dc3fc27742e79ec7a63b7e6556c7e5720eac779bfc82d7b368f13bbb3f59a84ff0d6120cbbbfce63f0cde1fd12aedee7b1cc36616a0fad7bf9055c398587cc43f9d0eb4cc7c736f9c779f18a0b6b957776bcc27b7b9fc7a3f3bf8e577398f48028ceed5f87213dbdcfef506ed28aa75c721f9d5b012b662634f))
(br 143
(pk 7 31 0x5d872857be5377e35ee775f33288bd1d5c12f1c6ce3a2f0cfcf799da095d86f9b0257dd13dab65dff9bf56d781babcd43cf1f71f421f0550bf98c9e0e469c6debbc54065d7ccd5ee7f71c84afa53a2d31)
(br 90
(pk 9 32 0x34c641a4e1b4edf8fda55b906ebb8360f9984b14c61d1a28e0f01b4aff1c9f94f57cf9b080d97c6f5b4c64b1abb8049eafad1db13fdc1b07e748201ef0be9386774928b0e30e90376b95e0f86f1f328fc12a299b37cbaff20d242f57999b7e9dbdefa2a4c10f9949eef3f3865798cf9eb8e5a5eeaf760d28d2bdde41bfb6c1a5f4e904377e697753c4b3f00629d106ef7d0e1b2bf389257c335e36d2bd4553a0dd77ad8253dc3fc2031bcba7740aad04c3e9607c455f4ebbc25efff482ca497b1843c09f08d7d15dd4882c2265d1c86898e37a4aee36db2dc8376c021b20dfcae07eb63f31f1cadb0c67666ce217dfaaf7d8617d494d2d75401910377be1df35859e0cac8307883fbe78e74b17e2c3ffe931a06634055a2f5b61cadd20cc7e16d329b48bcd61d11a2fbcf3bba57b2ef5f35ffc7f17d8c2dcc8bdf1bcc616d78ab4a7dc8982bcf1645bc194dccdf9e15d706fb641066d7f7bfccdabe198d20b79b3837b8dac39dfd5b40a41e39ec3e014756e08d329eceeb4f74c7d9b3a36e4833ac33187eadb93a2873ff7a59bfaf9067837fc575)
(pk 8 29 0x82f7079ec3f6e4544dce84026bff4f3d5ed28be9d37ee88370cdb62fa755f12d94dfba2ff1ae18a42c2b7efa87dce051cea404d61592f4bded2ea39cf157c5f041e745b6d1c725d3dc9055d44d0ec634adcc3eb8ea5a31f08df87d84183ef1f8bcd62a0f00ab4ba27fafc95e0dc5f708b4c692e7695a5af7631897750acc70586056b8b7bdc27eab49eda51b24adcbcf4f01bcbe6eba9c1bf2d1d7657904143a1f7dd07b94c67b1d6743af7b4a4b95a38e4561bb5c9e77f3ab87a8ad3aff0f804366b694af4916a1fbc0ad7078fe1add42f0c498757568aeb72f6e11d79c9f5b))))))
(br 108
(br 186
(br 102
(br 123
(pk 7 24 0xbf079ec3e0e7926a6889a9f2f3f6dd09ebbdc0f399efebf1f7fa23805ea1bca8c78e0f43ef500a08582f26d40f998840f824b0d11986f23844b94387beee513611178b4984da9f808933f853474382fc7541cc3ace0ddfabe6ffdc2f0b30da987c735f8bf428cffe35b9015075c37ab81c36f71ba2b8b22cdd4b29bcfabe1cf8f77)
(pk 9 27 0x2be6a779fb4b471537cf2035dd0954e739c6fef2aada47154f611fbe080fee13179492c4eab3b03f771cdae054fa09588b13238f4575a14709aa8080e9d8cc8c3b57c7e69df88ec337d0b473888f6c34f71a26dd6804aa5de0858523f016256be339d0a2f08e7e0b2b91869f1a7c550131412f8b9458757d3ec4cdb2390611d188f49895a1d6934a322dc43e06e9707d9d8a5388e69f6907958f67ee5741e349f5fb3588dd6bbca7ea7d6d8596d236a6d9188e39906529fbb89f291e9e4a68930fb4cd6de979ee7e14ae9c5a5774b9aad54f8fdcafd0597a2f3107c109a7c26a41ececfb4b9ee7e030e2ebdc37f7a7cd56e43a6557d86ab0d81505b6ad0098f1c0f85f3e39a14541ed1cd5b645b4c13be7422c1e083c22525b43e5ca7c360d0df59dfc7bb9c71a49ddc8e77b4cb9c73f8a82c36f5b6da3ada05467920999a4579c07fbcfceb41870de550d7b2d))
(br 182
(pk 8 20 0x4394dd056a93b1c4b77e43d6ca6e0e6fd843cc0edb6a9d0bca41e219703f5b2a81f38a1cb53a38ab9f0a2f958e17790a94ba14aa8be712e853a6ad24e97c1f3bcd50e424b3de5c3b414e88cbee203eb8ef6510ff9d702974076a779aab7ce6308f040fceb4877bf1ee52e7830d155b67411b6e90ead9aaacfcadeafc83569dd319ec3b692d0b44abfadb555abe9d1ba84dffb8dd972b704852920c220fe703e47b7c70ebdb872af84db0f03fde4396a08fcd7ad9b623d73cad88ee2d2708b4fd545b6c850e8c2f70a090b4a151603b8b6d3b0b)
(pk 9 31 0x398df6fc5fb67429f1eb6ae74582fdab9d165cfead7c1e9d00f95ceba8e852917ae617b75a55b429d31168e61b20c1c8c56c5a8cd6d9eb38db953a877e9f6d7ec338e03008e6f3cb923bbe0b0bcacc0a142fc6fd4f5f3dafcfd516743a15ca42c36ce7d506eefb9cd68a6049a7c468a2b61a7c865daaac6f9ea9743838326ee4dda46b3aeb2325d3bbf20c76d77830acdf0df2b5df6ce9d2ab8e5fbdf7e54c6f8e7420f861073f37455145e551bcc61a62e11cc8de0d4dd3e4197c9612eb6971cc16460f6d8f2058bf3d47ea83f026b388cdc73d984fc7787cf62f978355b2766f3181fc2d284265a9d03c6f9fa983cd0e848c5f8a03abf917e7905bd45a55313f078adcadb3755be713efd26c9d8bcfee13bcb45d633f07a5c74173a74bab2e7d89efc9f17e3eb472b38ecaa1ccb96f9d61c6abf130d695a2f7738399d56bf5d54b9725f994fe8a9d2a87777da85f85f9af7efd4e9d65e0755734eabe076bf9456bf20426e2b079ba379d8f717e379ef3e81e6fdda6461a5eb89fc5f8d7de4ec5e520e32974fe630edd687c301f710df86f837080fa7d299f80cc6877086bd12a3a5c16c095b3cb9d0e1e6d9164705b8e2f2761d86b86088bf73fceb4a13d)))
(br 210
(br 153
(pk 4 5 0x696eebba763f17cddff)
(br 165
(pk 8 25 0x1a44f1b6bdcd222ce34963844b13df9c1ddc3e6f89748a7d0fb5159e5ce4bc104c3e1e2311cbbb50701dbd413506933c918deffb739c6bde7e2e80ed20f91c0ce72b995fb1b568918155a1af541693598dd470ddd6e073195c0a4f5f4ba7f68e82797397c3a93c6a080c0ee76218dd4e25d41079e5fe9d82f95bd4c279358441ed7e7fdcc9b38977e73febe5dcc24cfaa15eee2fd2c7fdbcf85f4f03f148b6fe94133f8a2c4229f3e6ee7f87c1e07e29163fc3ed53e4b169f9cefd9af4a15a2c68c36bc27ee56eaf81c4dafd185607c9e7f235b)
(pk 9 26 0x54983e331af084f498c4edea5ae703f0e5ddfee14380c8e2762383e5f847138a5dc4438950d276165dcf403f79164cbe27f2a5cbbabe0f9fe72a6ce12d6b80cf6976a3889a7601ebf4f8d40e1a9f1ac5a5cdd27c8877c5f93ca6268a7daffd47886aa85af556cb7b9b84072f8d7afbc0ea9a9301b08e1adadca6540fb855b27a7c81729774ec6ba75d0aa132dbba5dafd9d9ea303e2a0d462b7fb9cffad9bba510e34877b09f3ab6610105519d4ffb772a5c0e87452ee167aefc4f39d2ed1c6ef73cb773a78829e37771513edd530ea073a038092edf8b14d0e3d3749e279baab133d515a75ead775ddc87612082c1f30b7fcf116e6604b92050559dbf4eb8e9f7f9d5a7058bf37c7a2688af3b25c8c7b221e7f8562fdf0b9fba2a75de0f1e85f857e17773bd4c3ee7279ac6de0fc3b5ca6754b8440d8617fbc0fa0cef0bff77b1dfcfa73fb8e268def7cff134f2384d0e6b62779ac4d3e4b30a0fa9d6bb9193d056ab9d3a6b153c83cf65a1f20b3db0d0515ca369e237b520ddd3e7598bbdc7414b19d92da83e02ba89a0f154f84644264db94f54b5b9be0f08a7c1c265a57cf411e2c969f5b2dd5b691bddef73a81dbf013f)))
(br 228
(pk 6 27 0x3fa76d91b517d4dc852e26bb9b65dcfc5a4ed5b34a34f4389e3ac2b746ee761c5aa2f346e93c3c3edaaef3e2b7a38be5b93ee6ef6e4096fef8c3b70ef8ea655aee7aeb05b7e07)
(br 84
(pk 6 21 0x36e9cf17a15fa9d17d2c14dba5cb90607da6a94fb17dd51e98c366d8a4be7169d673f8804e2ada7e1cace1eff3ff3b1bf308ab1c1e1b1eaeac518f5f)
(br 204
(pk 9 32 0x114023f0dbfcf63de947fad047b7d229fb9143f7289a2d7e2ce1db4a5b97a2a2c98b73fff3888b533eebe41079e8960f5b14dba05e344742906ad03abe7126dfa280f131ad29ed3a5bf7abe7f1db3c8fc3e25a4466ad6fd16b65a0a525a9b906af87f84baa0f04c3c8b175a3c13c9f545a137618b3dbb5c0e0b13ea93c844f45fa969103cbf677b68adf81eee96e782d6e5224b6e81ee22f698a67f0e5b8e16122b0c3e3b17e15e8e17c1c2b0b0f47e31dce8207b71832f8998dc316158be9cf7f545f92e4453b7217e8b5f18eaf81c070fb844720df98701e748bdfa116e75d4a9b95a1c53b65c82e78d103e5e6bff8a7166b89b8a6ed72bc303b472141b2edb4396e53e4cf25670163882159316743bfedda7fd90a5f90e7e0a613836e56132fc0e832eac512ca6f71fa2ce8975f10aa601910f15356eefb7e12eddc49f4b70efe96148a549d804412bdb69da6faa68e5ba99e83f63bfc9d805b6d28a683488f5a70581c5f9d8a6dd75)
(br 165
(pk 8 24 0xd4d6fad1dbd03e37841b2603f3f773bf8e3ed3b06ed8afdbc11ace9de30c3edd2789b6d5f4ea0a111fa81f032dd5c46c607cfc0ea7977332deb5c3ce6d9fc8c3a4ec471bc0a570d35b4a098c4dd40fbc88b07d15a86b4707b84ba71c993e8c9e3f3ca0b10984d8906ee7cab43516b989afc82bbb9982fd8bbc331a1f2442687f844f7aa129babfc706f3f71cead4708d6ed6cef3ab4afa5768ef506dfc55634fe525d413c98dce5f)
(pk 9 23 0x471fe095be39ec2238f5b4621fc8f6aa3a97c269e030a8096fce5213f9dc7d200bbcd67b290883ec4710bfff2135744130fb4969ee630e4baee15b478b0ab517e5b85fef2ddfae55dc561f07434c684b7872bea3c7a275b9f44fa8d7713d70084f9c16b6746234ec4eca984967911934bbf5ca11e280457d1a2c568ae143d6dc47f9a312129534ae797bbfc1f9d0bb8be296eaf38e21f7f12dcb4f23bdd674975b8de7b3598dced407fbd18d7d407d767d1d41f621691ab5de2fc996e15e1bf26393d04df57dc7f739cb71a6342458a4d626563d48aee352fc8cf7ff7dd7e61cf777bfc54353a71211301db1c71526e51d51a7d1b94d6e0455057315ece5d57c5fa792dc3e2eb22fb1e0c473e7a3fcbf3f0ab75483e7ab64f231fa7eee34eeab77e5c727a0aef5f2b67f1d8bf75276fcb8e4f56ce39f804e7b72e98c5d2d1d4685784fcdd5728012fde78fd18d8bbedc39fa4ecf282ad8f4df6daeed380c032fc9e2a54a7e3745f86944068c03161f81f9d37628e5971c49b8e911ea7c2dbb93cdf7389e7e01610f)))))))
(br 186
(br 102
(br 106
(pk 7 24 0x6da92b258ff0a57b94d4078d35c1e470b0be5f82ad3a3bdd3b3f8e436a7175f6856fc4eebe2fb5d8826b17abdcaf4e8bf17dae7b570a48fef8bc41013f175a62fda47e392d3191bbc1f)
(br 117
(br 155
(pk 5 16 0x3f4f234a67b32bde49faa4fb23759a8fc7ba9de816471ced31febe913)
(br 136
(pk 7 22 0x17498d1ea973a5c522211c3cbd3ad181edd1ba75a3bb8f8d2e46bbcf85f7b8e6bb83d2e6e98bdf6b690bfa614f7fe88c2c2b0d9ee3b1e42da648eb52d4ef73b4c1e627e38978ee8835d0a657eeef3020b03de0c3459cef41625c9ef8aee6174ac6c0f6ce970d1582c5ea6ab39af5847aefd17814bba914968fb82bd36c0abb8fceb2b26374ef15fbf3e1f)
(pk 9 27 0xf83eb63f4908ad1147233298d5a11deda4a407c7ba5c989c9ce56d5c995b03e1ed311c8fdcad8375d3afbc7b15e1f2b60287cedee735bdf34a91191da611c3c0f8ce081fe5107255cadb11afd49f6922f07847f57a0f332b7a5e2fdca6a528b7b974529fef11c69fa3d4b8c0b3aa8bbb918bf07b7a9227b603ebd11db67b56cffc67ea876a95fa0bde40ffea7cd6567ad88e2bbbcffdf07bb62fb4cd6922f56d3e052311cccdfbe21373f50aef5f15c797e0faceb2b57ceb2fc0ffbe2b8d9bcdc582f577c60441e07fa15c915c5f238572fd3086b66b11c5f236bf5dd3e7e4591edece07dfb7286ae61d51eeae4c669717ca944da3a914b747597e7a14c3e56035b903e23e7629135cd3e8761a038b14ddcd39213aa3d491317fb6961191d51d047e25a908a48b43a633db4cba2f5f5a4c55a1a35db539041f0d49039edf369335743de535b6cf7d77f736fbc2ffd93ea88ad466b0d239771197b51f806add30b)))
(br 124
(pk 8 39 0x2ee3a256d5aa6c4ae1d4b80f45979ab69d932b65392134354951c8e20d471b5fc073f814df56994a61d11ca5f67ee686672235dc4c961d2968e1b620ee494c7dd4a31461b67d14cf37e8a8e4344fe5471a77411330e8a44c0cca0eeb4fd94def9fc846705bd4ed9a23ae92449adab4761d3f994472ba5e744fd6c3b3f0bdec57b6852bba43f93079adb13f8f4df0da7c226566b95c08cdfa3683ca406f54ec72deb4a752fa669879b7cd5b03ca64c7303e5cca334eb4b94afbe25709e98e53b3cf46b687447634f63f11fdc312eaa7e4a760b06cfca426a306ccc3bbdc0eae2b6c4a67405d2bb9ed9a23f1c825f55986c602d2e05b542a2cb9198be46c4a462261d5691bf89d899ff0c0dc5f0eff59aab11cf7b62d)
(br 118
(pk 9 34 0x5a06aea48bc7e03d71ae57f7d6e4c3604d7b9a49ef92d020f0fa7c4d770620dae774b913dfaee0fad745a7c57b6958d75ddeffbd61f006ae26f76dbbca6b43c4ba9d03fdc57ef1c87cebbbaf4ace4b17e575debe6bf398cd76220d86bb95d18fd523f17a4883fa365dda918e44d59f8e136769246ef71d59c7e021b6565352e5cf7ea7d2e4b6760f18c914db9e85102eb419be54665eae67a2b544d534e21d1bc229f7ebf69d7784d8b483d2fef8f7cc0b671dc582b92f88bc6a7834913aaf76765cbd5fd53e33834fab3a318ada713c1b3b69778bc1edd37ec3e384c026a00c5f39de239f9d67ebbcac965ca7c0e62b73cd6ee11d5c2d71c5f636137a622e5ea8b06e31d1c2f1adb1572868ec4ae49a9304df7e39160671d16720ecc0bcf6fdd6f52e4defeb940685cec49632e15b8ef88fc1e19d759d18d3c7758cd95a5cdf7be7df78d72b204ae5b971eb392d75586070ac4d5ffc19de576fa2c2f29f7c26466ab681d2eef493adbe8bd21f3bc41a36e91662d775ddd3b)
(br 105
(pk 1 0 0xeb)
(br 113
(pk 8 25 0xb1242c68564dea3d4f83c859da7584dd20dc717e6f42c5f0c5fca8a5a8d29b0bf520f059f8a2522fbd808160a25c69fd5b7702b05c917d6d7595ef53566c0a037284e1427775371c766c06a47ef257214333f1556b94d69f2f556cd7ab7a031e43c3457d03c2c027b2beb625d044c067126cf89022b008f4a53e531497c7e41e3b0852c29f7ab3b4bb6ce389a2eee3baf7cfc5fa58bb8f75e461259514af4bbb501f0a977a95b2a6a3d7797a1647)
(br 125
(pk 0 0 0x0)
(br 123
(pk 9 30 0xd38219b33699fd5a058351c726b9a67dbe62943ec1dfb0c1d8d84d773f86d0a3d1ff58921e6a264183f7d62336eb579a7ee071a386f1db119bd7028f8c6d24cae89ec0535ccd8cda17b8eca6344189de985e1ef71d1927b11caf07d5cafa484141b0c85a3a2c36c4f6f74ec962762764fdf17e347623d4937caf0b09d93374ca336f5ea030082c227bd318b5d5cd33ed5a1a257f5ae83feb5dc3b3a2dfe681f0eeda619083beb3e36b89a6eb344edec3441876168cbe84666fc19ae26e8b3365b9ebaa3d69b74336bfbe2fc3e9860d9246161b62b6b35a3cdc9041e7040b92051313bd37b885fcf757c6c92ae6e91b11bb5a25a99bf2113298cd5a0ec691a49ec57bcd9a65f8d33ecf7fad8a0cd1eeecdb726190bf56d32abe2666d04df490debe99504df499d08357d3b072b9ebae57f78071370d909a8a76e47ac30d15688c16f7135473d8ecf7d5e3f41f341dc901fbf8eab)
(pk 7 24 0x98e8977e6c4e5cf7cc5fde3acba83059d1330ade0c34437db97794c72c47838b0d102ebedf8fa07bf9be019744cfeaafc3fef073ad9b0bdef7b175de66c962f3f9e47203b683bee5736cf7b6abc0b45be67a759ef8795c57f297e058a8fd27baaafc5fe91756d7ccafbb827666fbc4dc8341208fcef2f15f7ceb7b2be07f70735fb73c73acde6d5e7903bdf15352345abe6fbe773)))))))))
(br 90
(pk 9 34 0x1c7298d06ddda3f0876537ea2b813daa53ba651fbe6f50193b2a9dd4e4943984f24ee084ed4ee39ec06d7778d82aa66761f77985773c932b9e569d0efa42eed29da29843bf782c5f15bdd0fc34dc922385de3aee1f43a7407f8fde3f15a581cbb80e475727cca2b43b19d7b636cf257059065ea7d041e937706c3b4a2f381b3b808721ca765383d3a23b6c92c63f233ea9ba3864efc3b77a1c0e576f811e1cfe7b17a9c4c9d8ab7ead778de1a9d07cdf14fc35b00fb89ddd66f8ac36adb5ca72be183611c5d68e2fd170ae53f25e39571f8676af7746eb56837dc747bc572ebbf9dede0d231d83be7714783af8960239cae485256c91a46c249290785e852945a487c7ef7ff4522fa2c543392f72306c3abfb60e5ae34d7ceda48ce0c9b4f836c217a5bdbd7757f846dc9456306ce23eebf23505bcdb5f93626f3cbbf59d79d9060d2fc1ba5ede1dbdf33b7c42b921f2efa3994c6db4ec873df2dcffca45d649b6bee8d7b90663c3bb)
(br 105
(pk 4 9 0x62bba7776c30d86894e5746e7)
(br 117
(pk 8 29 0x37c7eb3b23ef05f83ab9861e03bd906ee35ed8bd179a89ad3450b42d71fb9ddd8c587a461bc186e7382800bdd860fbb796d98426e7c61a2fd08deeef61dd88ead985b67b6ae506e5261839fcae0b1e95e4b1a39586feaa5db3bdf8a332b3fb94aef8ac5efd1a3f36f9dde1a20d3107bb3f95d5f185be7b87d779dc7a03ddc6c3c4ee9f15ab39dbcdbd05a4f61a2f980d5f7b95d5b5dc0e11d2dce419bea7)
(pk 9 34 0x228d5dc5e0357c3ec4ed0d6dca7b4ba31dcaf13be138e7a70968e381fbcca793082d1426e7b1e95c4193b119de7e07710582b9f8cfbc52aecbad7fb9a8e2f21eae76e4f1df9f13d75ee5079f64ec830fa1daecf92e9efe684178d2d3dc9d50ae4ed2eada7c1b89d516f7b7c0b71eee12e85c4f92e8b5fc7b0bf7bf1f84422f38fc2627738e5df7abcbb5dc567b37c3a571e81e743e1360b7e9c5fb15ae66535b850a6a8a2959ad30ed77296d80576971f8be86da1a2d70bb56c8c1661071dc5ae27f0d16bb870c0bc668a1f00899e4c376afada3f17c345ae5d8fc1f57c775ddc7276c4f65715f547e3d6cdf3f8d81fddf7aee3d1337c344fe577080ee3fbe907ba20c026f82fbcaed706c4262fc9bfdefe050bf5a11d742f8d153dab60f2ef6f9c463baee4b2916b85b64ed86d2a7)))))
(br 194
(br 204
(pk 8 24 0x1e2c26a5fb388cec3e5cf55302ff5389ad8f87a7613d7e73b4a690fab6399161e7131e681f29fd214521f2684ecaa5e97293fb9ca607f3459c4b8b7e84d84a8f50fab67d9ce26e6987fc296130c2caaff7b80da5337f47557179a505319897c07ffc9d0f3d047610baa0f23bf585485f0b0292e4d56c03cecfaa7ea594c5f0f0ebb3890b9da39d4663d0882ca6eb0a82d7369735aef535bf53edcc9a8f612e5bd4590f9a2af5694167f2135b9dfc4eaa40114e2c3c07e2cf787ff03e143aa97f9845f3116aa8c53bdb)
(pk 9 26 0x9d9d413628717cd9c17edcab717a39f1877d0642b476a55adcbab1f7ea96e7f57ba25b474943bf49e66d863e8d1cc78b43b677eaea8b39a94e365b9d7093a6c766926b629cf8e8e0f03e5c53b189ddd86d5600b6d55fa9baecc48317e7507bfc474bf384b7f2f8ef2ffe89dddc574ba492e1c4955259a9f1eb86e05b2e26929d7a8a8be633a26afd501f0e5716ef36557381b80831c4f6dfaac49db0dae4f07c8584490d5da5ed88e423ee5d41f17c81852e426544bcd0abc1b6713bbb8f8a0cacffe156a42ab6624f4baeef715fd248bfa6126d5136f557b67aaad5ddbcd89de68f8969b68b1df3156b670d07cf54fd587335777541bce00bd1610451697150c2e21f3abf50a7830f248cd4e3b13b09dc29090a1fbb984f27a878862cdd14b5209832f98cf5ad90a4ccd3354952b62f65f9c2fc380f73a90105f62e73c8b74ce77e9c5fb134221d814d62679439ba2fb35a60115d9fcf))
(br 84
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 198
(br 184
(pk 9 27 0x7d8b0971622f6ff4023f2ee73237aa706dea595c77009a9fe7e463fc583cff8c3cddcbba5805fef5051eaa6c4be522e5cfd16707a2e7c1df3b8fc8c7fc6331d50023b94e2d1df4faea9e0c837dc86e73c6dc59e8873bb743c19674e789b8f5420caf9d55d557de0eb384b11ca48df721d55677c46b989dd0203e87317bab84703149749b7fed8a8a5e43fad817fbc695454f253bfbd41f83f0a25a911c9897baa29c9b67626960256d7543fdf25c967785dd7db078fc79470e3cf398c79553bdfc137014eebb92da3ba908fea703fca2d097de07fd40fbc83c8eda7a80c0313db3f7bcaec433b871ffe8f55a408e6554e7b9d59c0a17cc47a7f7929c84047835dc7e66c73352116a7da392f677449e1999b5b3f5f337d05bd7a9a949b388e263d3f0f90aadb9b1175b7903fca1f8093c009f9c4a9ca18bc8ff5d5b5672a98c845a4f4baee8c85133c88e7a2ef372a1c8b6a717a8f57a45878a74fcf)
(br 124
(pk 8 34 0x5756c6f6f4add6ddc347226b729d916bbbc8d3928b4b03de7bf50a79b215084edfe5c26ada14777aa73d2efd21af8a455174ddfe0a936a24a767a2de95d2ef5189e614d5fe661bcfc4ec6d53518d3924db0d9a3f0edfe973523011d48b332386377491f919fc66575587eea7fe9fb83f58b07b62aff2302a0b4d0a3f01899d4ae5f13b7b34c7fa46d8cff4f723847ada4c386b6e5ef8be0fb0f3e29155d52bb4d3ef7dfecd078fd77693d80459c5fe387b9d55280d0af556877fbb6c603d3b01b4d9a3f1a9776d5f18cf918e40f576911cf61aaa08d3bf73f4a98c663f3d8e4ba5a4f)
(pk 9 32 0x14a07d5b8531c845f156da1c8bcd3a21d939e7e8efb5186f7cbf9a7a27beadb6763e11851cc97ab77987dc5be2d33f43c7835505f6af7c850f21c3ead99b2a8f06ea8b9f1a93f0ab73c1ef7cc2fd5273fcf4181e06e978b6b876f549f3d01e55fe8d774905f8b4939c7c473db9d1caf0fa0d5d9e5a6378abdcc4769645a6c8b971485f8b1ed372effababb6302ef4ec857fa2c4d15491c803a6cd6d98cdb2fb085d635f0f1308bbc6d1bcf6637b9ac06fd135a6e51e8a94afacd26c72b98bfe78a5decd6936c1dc29fd59257ddb4757dca4fb160ed16c65a04d8bdc56ee1a12d8c966d6c17e2d183452471c9fc5f42bddde60dca4ec8d553c383b9b5c0e8a9fd6a66caef3da64fc281ba7679f6e5ef9c19083c6ac256c2bffabdeab0ec9f4be56c3c2f80c5a0c7a4f1676e81df4b5b91dc858855a977857f9b68cbb01693dbbc5f6681daf4af31c7a110dadc8ee623920b9496f72bd099b5b0f83c6a927f3dbbdfebbb08754ec7507fb969b606f258c5700f39ffeff1c03ec3fd54adeb49ac55b392cc7df388f7f8e4c0fddc4b925256da9c75d96b5c0fb08c4042d5522cf8dfe92bb9ab4f3802ad8de397baece3aed88b53c0f3030e2ba33f)))
(pk 0 0 0x0)))))))))
(br 164
(br 174
(br 163
(br 178
(pk 7 17 0x1ba2b433ac3e611879dae77a78ffaf2eaba9de0ec3e4f7091f4b12eac752d1de172587d961ea19bb5b25cce33d5cb8d2bd5f6bf3f83ec37093cef430ada8d75e15be20ef2cbe2bf9a1132cac8fc9)
(br 88
(pk 7 17 0x1a76e37c0ea1b70fbad562bf5b55f08358d8c34bae38e4f670d59be5779e0ddd64f3f97c6a46172791f71c75ab79e0dcdd75bbcb4f707d0c1a25a5c812f96e9e57d050c1a84df7f9ca2e41cb13cb38f7cf5962cede6dfe436bdd445cbb5e7)
(br 79
(pk 8 30 0x636e4587c63a39fd4795dd4cdbf2d3b5c0ec63aeeafcb8fded78e8ada7cabe0121b7cdd18a3e0dc31f97358b3abe46f751eea6794bfeac053598b5fabee3d6c6356dae41b4732ada7b7f8beab0d71fac9e3dd5b4cba82772afdbb5e6247d6a95f1cf37cae4f71c7bad8a2812afdc75637595b43156b79730be6219595ca26dd1e4f2dc69f3177ff78225100bf8560f51e7727cabe6aab6dab60d55bfbff5cab144b78b7b57c9e017741daadba2df6c86075d4685cdd51e4f7fb8e5f0685f979c5a282e39a8de0fba86b0c8c9eeb3755b2d)
(pk 9 30 0xd50c3a2d0ce45a3e6fb0c0febc9e07f8e716da4bcf096ea5b9887ceb2f96dfba3107dec1edb89b867af8ebf92ddbacb1d62c59cc2cb02abe7f7579e8b236b91f19da393c42f6df06c920b35747d0752f8d3f9b7b3404cb6a19b02a09dcabefcb4eef1f4c66f91f27974bec91d5183eeb2d0cfee1abf22b6d8be37bdefab69beaf984ea636bd0d449212585446b8e62d7bdc512ff3b8497259c49e433d99b79ee1317be6a3d35aee1ae3d6c2dc69badf97df31693b6bd86ad995de4647cd7a19feac7f56d8613d44eaf6378a256ebec47b19edb5179ed3b5e6fb0e2c1d4ce6135514137c66d78353cb762c371cae27d7c727f2f95b357c86756fdcff17c069735463dab633bdc34ada342279575b6e93b0ceb2d7aad2477cae1d9ad94b21176e3a7b669f2ea3e234833741bbf2d3b5e56fac9ee39c637c5de787c1476edc8c723a8d2766556dee5a1878e63c2c7))))
(br 166
(br 72
(pk 8 28 0x16ee722d89ec9d0f81797496b335747273b7c2f85c1fe38020fa10951bac7587d0c2afd7f2dd9e3583e5a6d99ec62907e288ffc9d8352784624ebab9cfdd51504c66fbac85164b15895fa0ea746f3f995a7412131bf5d686cd33caf71d478cf06b851b6cbe29e737ad625d9e913192c8e488ffc8a7e5f5b62b1df14807ff224b3360923ea4b87f0749facd35947818acf9695a2b6b86287c1d35987153b03e5bde294b91b94066785ecb8a5180dd4cb1451b157c46df0ea0282e71c986c4f901ab4f312e348fac62861de7b97014215e9197db196256697edc5692b588cd6524b6dc911ff8fc970170dee216fa44f7019e65d1c18d2fbb661f5adc475a1f87)
(pk 8 31 0x1445231f5146adb6ccba3dff0e2b0fda3e1e28fdbd35a7454c771cc7d9da8f65bcf25bf461036d9c3c71535806c715a743e21c021a3f3177fa8f356837154ee91b64a67bfd478aca514d60f8a98e9d2fb9cadb85b6577399e23e1f17cc61df45468651ecd18a332d495f0fb94033f074a9ac579ac77cea1297cbddb36d8c465a0be02031ff388eb63591c581fff2b45f0ada5491b3c629ddba440c7bf6d8ab849a2ad90786e70feaf156d90d0984432f8e607f8e6b170a46b1765c3b347e9d1bdbd2b91faa99141258ef757e4f076e5966041bb94feb7374f5db2fb3afd0bbac61ed97405475a1d51f2d2dd8e1f248fc8ba95aae5668de5751248bfce36c3e54c7c639f8745f15ff0fdff5b0ab3c158bea404cb150b9bd56cddc7dd66399e9d4ecc6df))
(br 175
(br 159
(pk 8 26 0xbb81a7d27d5118e1eaee4b5780c56511bd51b2214be4307cfaab2a6e2e1ebf43df3c962b61f538121ca26b72fac8887ef7e9774bad21aeeb7ef2ddf7256d91de869ec30c2eab77b4e92e7b3bff5fcad1f459b71a5bf1cb7423381dd695af6c475639eeb70f8b286a243a5c063ad95ddea7360f9eae3e922cba966483e4db96457a4fa548728bd4dd212bd7723e9f4bd6f5ee031500f94870fbf4976b19b170f03ddefd1980c1f2d)
(br 193
(pk 6 18 0x3927bac862d7098b472ebe88759715edf1e6c1e9f4832e95f28dbc39ef8f5a4dd6bf2c4b030f8863d17d6547bf88b817759d73aac67)
(pk 9 28 0x3dc255a75ee2ce625d32abed7ee115f3d65847c3e44d7e2248d966c385f4399c0493c72b856338f52b01e721dcee506aeeb28515fafd112e87017b1afc4d8f59a030e4f19c015d4e8dd26dec87d226ec95dc73f588cf7521d6e758200fd15dd7a335de3d5fcf61ae7751d6be5ba187e1e0dfa202bb95dc284f509bd257b0d5a5d2f37d165c3aac06cd17d773da30fc73834be563832135f8f5bf1d8be6bd070e11f87a6e31462461cc50cab66c1b887fa35f1ce561b3a0257c845f66a447a67004874b01b7a15bdf916957dcecd3ff0c5097612f55f462ce82e72583c5c2df9dfb72b846be8b7a2b7ccdf1f80c6741452d0e59d582d7b5f93c8f99472d243488fc26c76578def2e9c093cac42c451eb05e28ef4dd7c5a75f0be88c43ccea883df227ab74ae69f4b841dabc91af989ec2beb195f546e9dfd71475fa9c09598347c59eb1a2591f1fb85d61e1597f19470db7870ea639c6467b6683cae4f2bcf8316b84c48f99b4dbacba17e38563be0ba868b5d73a1f0ef313fb472bb0f4a28695ee3abeeb3bf35f442ee54e87c692b0d33c2e674955b853b)))
(br 172
(pk 8 30 0x438012891f5e9e0d6469367b697290a33b58fd9a6590fc2deac89a4db35a38e518cd8370eaa75ee398567e4323ead96f5f27b8e1f13655dee12f354ae0457ef726d9afe247c039db5fb7aa3d4d7ea5da38371cab62b6780247a60bf4d26cfea94c6ada741a1f39f7a3b97106e009dcb7a67151ce359e12f0c9e0d4190ff448f837218ab7a0fab7c23583e7270d7c3c872307b7c42a8b85a5ca3f147934a9a7bc1f438739ab2d3823a823deab37a91e71693e9adef0e37ac5c0a7d5aa2d3191be64d03cde6f74c6bb26f5def70f8adde90c67bb8c41e1b9534ca43558b4341f3595189ac547ab2654289aef03d768f21d9fb670aad3b)
(pk 9 30 0x2192cf70e3d5c327d1e4212e1c844a43308ed9a1706eafb9f84c60d7f005d4efe046709187b72408f426e269e0d9ad79798630e4a3381e9612fbe63ee251e5631175104a7085d8a341158c7fe4b7eb350ee5fd846ff7e9bac387ad87a176b11805efb34feff438d61eab159f8853b005c30444d125428bfd65784afe66ceb6100f8423f0f5f3353b2be9e510477a14445bd469100646772de8445ad21dab477fac6ecdc9c195e47c2ff0f785677a1430955b0f06ce8dfbbf0cf95b4cdabeea1286e1f00f431ee6a2815f31bde7b9d65a6437b97c751355697db011221e7eff0b9b6060cd2fbabcf698fd1602e7215935994feff5b936f610db6c35901136ea6b7ab35fe171136c1a5f5d1d6ee078059e0d2d2290a763495936f77a945228a7510c5c0bbaff93a1e3aedb8e71b345a1f06bcd0b83757c9e9d0f82e867fb3c35c75b8eba607cfc972459f565b9d4f41738bfdaf4890e29156ec42de71165c7a9127b5eff217bac99c6eddeb617d5be11d41acf21b195)))))
(br 114
(br 182
(br 143
(pk 8 32 0xb36ed2b981db67933d9a28d914a7c8c5eca434a9acf3cefbbcae3146cecb7429183c25ad8efb4c35ea792b63bf642b757d133c725e1df56c840f615ccf252f70ac896eaa1bef88364574a38b2dee82ad9674a6b17041a9ce25bedb34cf2339b69434a9cd560768b5f5740eafb5e7064193caacd559d4b9b49e7adc895d65557eddecb7d73896f5b348b80e642f39778722ad31cda50ea30cf6cb4692abeb476bcaaef213095cd2f93a8ccfc2314fa5af0e968f7a54ebdd7d4895bb9984b752af99b05a39a45cd29a52f388c8ee38fbb4b4777bab6cae1aca1eedc4fd2b685db7331ef5cc27168e3dd7cd37d14eaad78eb5656ccbdc3a3d9a43b6f3a03b49d465a3a319eae3a9dc3342ef0d239a511b1630c7df0d0af49190c5)
(br 125
(pk 8 30 0xd2d6cd287d070ec4a37aca9ce227d6dec1b8476979ccb03eb9bd529d6bd2229d5453954e29d38d2252caab192178e697bd142adbc91f82f7b38e63592594ed7abfa522cb3bff714ebd08ea5d4398abcf2a8747b5398dc74608eea56d06ef170ea37a493dd6b24b676ab79e1703a2dec0a538b398e871ed4a448f6c238471583bb6557b6fc1b85f5b076749e6375a4556d7bbd14657423a1d04d63f1517a2a494e5ee9)
(pk 9 34 0x2ae69485d0ab27957c1ed30a8bef66958b5e910a88e0631751c85fdef70a95fd2d6c2fc936c35940507873818ab342e7cc11caadc7238c76dde5b8e78f3ca8d14d2394ac9e573668f42e8508e85db1759eb69a5e3b4cbe0d6db1834d2d6d96d51f823f7a2845969262527b0d2099f5b87228ae90d60667aebcf6764753454f260c720bb6ccf428d1bcc65e9ea5e8a0f0065f07b346f7beb98ba2f950b8e74a00fceba2f1bcc682d2f66943d0bfb6ba0f626d8776fc0e8aa748d58d62507c91a51aca3f0c7a5157518fb853e79ea47358fc1e11f2cc26dc9451a48e5e9859662070e18e85491aa68442f950190814debbedcae0d6798cf6f7e382fedbbdefb2ca22f210be985b54e535c5732a8507b3b1c6ac75e38fce38b875ab8721f4c1ce1e4d6d2c23bd453c70cfe7d208fcec26db8f2433c69534b185629140c35f9ca68d2fac8f4ca0697cae94871ddfa9242636f5156d1f98eb7695c715f7091b2541b4d1e87a2e2527bcf1f8070e71e4d6cdb69589dedb11c84c7037552785fe3bcf69d785f216d8959d9c42e3348bdcd68756f4e5c1d2c834e60f6765e68a5f559161c2fbc9dd21eb62911dde5e43fb8e3a6293f0aeda3)))
(br 190
(pk 9 26 0x1c41e0b81c393485c56cb118dba2b4d5b7f83d188c465ec605ec41decbec630f46e38d05d5bcd0a7464256ce6172b98c3594461772b3def81dd6f674a970883def979804f6c4a82fb2174627625bd96b5e05eb7c72dd543db1d25708c6a74e369b3456e3b5eff33def94ec6118ba0cadb7c312f3181fbdd43d0b4c41e3e74c3a3cc931bd51a08bdff2a85ca215d256d94028af7c94038fad7b4987ac3ba48c6b67b147dda4968245017e85ffb0bd48bad6e533cad9685e82b7e1ec15f5f319bac8b778d2b9dfaed9c46847baf75e1efbcaef933c1e692d239241e07a3d3873dccf4b86b34a45285ca7bd6cc515a520c549fce693482b5c9e60cc49b1c8ef1746311280bfc23919ecbb0e318265175dec6313ec1d3ed744d99a8ca88e1cd294d0f1734abd335e45525f1c1c9e4aba543b34b388f4a7423cd0b3953d4bd145eb8a1c39170f6742a1e2dd81535a753727a1f672396ef500b341e2aa4681d91c1de946626f4e41d1c2bf312c145d390ba55022edb4ef03054045e57290198cc4f3a4e3bd8bbae3de98aad26367fbe5f)
(br 178
(pk 7 25 0x3cee0f0bb369a732fada343aa1ebdf0eaaeabdda58e1ebeab1f018fcf7c2ec42fb184f2ff383b97d228c6284238bca41e2f9ee020ba32acfe1daf063ba98c0bbab11cc7e42964f63e31e9230bfce540f3f542ae8c907a5364c38bedf80ade8a8bedf9551691464ed8fb5e4a0b997c68f4c6adefcbbe3b63ef6f002967e25bab949d98f59c4f2d)
(br 186
(pk 8 24 0x496b6fd8b4c6f7b8a95b0f21f6dc73090ea237a874b77809bf55567b71884b6d8d3b85dfef5018bccf2f95b05b5bb73f1f542f4d924aa30de46015676bc0e5528b9c5a876f802462ad37a9ced62dd21197b6dca17b1420bcf5b38acea70fd5b0ea0bfc9b30ac86b4989798edca29d90e59c01ab6117f9eb7e14e3d36f4eddfe63738b451008461d56e3c94b8792776e877b919f834f2ca439e4b3977c7771c5e4ed2e3f01906dfb671e8b41cb76f95b4214e8c510120459d2e5f06989093b61cecf530b673583c3d184541e53b8eafdb9f21e8395cf25f185066ce59cf52342236f85f151ebbdee538b3b8eabe72dc546f258775b00e7baf2dc1e5a5b92ec91c0725daf8791)
(pk 8 24 0x4cecb275b1c92b2df4b412fbdc1cd89f85f36d2d8c2a2f2b80ccf296db2925570e5941860c7b0146a785d1b04db63175066f99a1a3e87fde5f7ba1fcf21dd4f73ad6c1cdd75cada7656c47153ab4a3d493cf459558ed79065aa5acbe17c3c9b7fbf41a540fa5aea79ee887b9d99a0fd9c2ab2b6b3b7ebfce8b47359d4e668eaa1698ca749659dc96b896f3cc5fa25c3a48f65c67a494bea8545593a60a968f4a53b1e7d6dde6292017b8e6276ad95290beda7f6e059cbef507bac3b4b79e1f47e6120c5c0711c73596998c35a536d88a93b420697c530e2d2aa442d63884c73ea9e8a2439d90e7e0ae96212ec8fcbc4ef4c3f0eeafdf)))))
(br 108
(br 186
(br 100
(pk 8 22 0x53715bfcab5b698a9185aba35b2a14b3045f20f385fde779f8558db8ceebe6568e867dd779837582ffdf7e37f4b95ce823f08f0ed342179fe205865e8c22db3d10c7a11dadf54b69648e56c1f6d952ce17e2a8b0d69b8459d5a623f0ae9010afdb586e54243c15698c89ceff19eef1c0d7d8691f556ce28c6780b6dfa232f3d5e79ef8f953fc2f0fb587146ba07d227ee53bcb5a98f8ba7a3f4380a2fd1bdbc5f6931f2d0fd5c36e90e96ab45c5)
(br 64
(pk 7 25 0x232b83a1cdfae98fd7d3a3bc3e77bac6f68e7b46844607c476b862e9aa898fb9cd75a5511eb855dfbf7b7b0d0e7b1bcef07239445e3f2a98dcedf17c21dae3e1347adf19bf21d58842a5fa58765594d2f31f2b7719a268ab55b0f8bebbb0f8e6d91e9823f59bae386847178398dc21d95b8215e71fa1c0be756ee21154b569553a7a2173902076553a1f10aeb940fa58bed755c5)
(br 178
(pk 4 9 0xacf224317f7e2aab258763d)
(pk 9 29 0x11d5b0d7f11f8043f2a43bfddd1199f5a16ab53b2b7c736c4782233853b622c95398cf1f8e7de9d09a2ff178730f99d538956ee359f98fe903f3a0efcf177c1d0c1cc1f8ed42399eff6dc28df218545e23b947c78e1f31b9c2f8721e084337ca805de5e88ee742a0b945ec37aa77490fa3a11bf6eb498dcef6f676692d537038962f8745abe56cdb467fa19c5045f2b62f1a5e59eff8721d88ef2d552b50fce08f0e2b07e2edc00ab6967e0bcdd258a9bf6fa2dca1f06e8e75f098dce87420840f8f87d5b739ff0e82e5169df2e7f9f81f4bbfdde2d21b71dead87d0ef3c06d64bb8a7472abf6e86d4bf0eb429db945a053da09ab79b21886bb8f426e03a138fee80e6d0b9eb722efc884df4704dc3722d2c02838a92c1baea9aa09ec6d15b11dd10dd1c0709beb3448bace217477b995de428bf3edc53485d1dde6545dbb3600e137b77b797e653837be2f92d770b9eb723566f8e4380e3a322d56e4b3d8474267540e82435dc5a66f47af865b77c62dc1f43aea906e396ed4bf0b9e03fb796f5f17c67bdeee3447470c071a38156d079e559d5a8532f9e5f96e5f1b0defeb89b8f46d57c345b67b71c0abea099b56b5ca6e5a418698cc55b17d0e4368e7c66baef97e4bbdd1df6eabfb9))))
(br 166
(pk 9 32 0xb6dab44fed39f6637abdcc5ce3bc4287031fbd17bab6e703fa4fc91b026beb186ea3b0b5ba7e734793a8b5a52335b36ee1699ba5337d4475b439aeba3cff85fc89adcafd00fdea3caa8a82e73d9740c56062a5103ab457e82772238695cc6624bfeab687034b51b9c9dbdeee2307d22ff11c3b94cd977d861aebbcc4f2f76f51b949de90bf013840e17f0ed28aab9e1ab7618b4fb7e8ac965cdc2d28708fd675d6eee3c8b9eec60385ba4ea0148f3b3c3f78522ff153ec34f67ba10fb4e7f6900ab603b4b3cebb73173b0f8e168cf2772f3a07da53851a5f1f2b638f5f453bab74e8ab488c065ae50f99ee73f3993a67bd4d65d71c859a8723db348a91a19773345a26886a2cc76754063be11dc38f8bcdd3dd8dfe01c5779a4519770bf9e73db89d9f99a2dceccddebf41a02db71)
(br 182
(br 180
(pk 7 27 0xb2964ec834e87dead355a2ccf01a5c43ee11de5055b05a478708ee23f2e68c8618e47411fa1cd643f3c03dcf481a1f68e6398bdc8697415518ed25508ec18b47e4356c43a5e72acab399c55b31d7ba4b3d57a80d65e790d9d955ba7a806a47ad2ae6ef535a6d22f75)
(br 210
(pk 7 20 0x14a759176e557ebe8a748b0f047b9b3cb7851a07acb7eef0d1e9a5cd0acfd0b048b8a2a46e74583cc6dd147e0d2f8ac8b752181dc4156dc3cd9690e0d7c45a177e59c07c8e5ce2d085f0b55b3a91c1f4b19e17fe79892cd62b08e1f8702d1a75438fd2c23db8cfd20756720dc71590ae6d33748f3b)
(pk 9 25 0x36cf247871598822a4a6978f5a62d10ca9227ed24ec871687c2383edb69df9b6c705644cf7b8d69455c7caf8541cc7438acacf755a4aa19a257e1d8fb9c96cecd2bba8536dc4e7638feac6febe07695147a8b691d92286ea0d374754b1ea2d9a67975c715209fabe4379f6e3dbd0e706f9b039a69b9df698a8f49141877f8e2447e877e434f72b5477d973d754dd6949de756f7416a969522a6bdce23d66905a57aab654cf2eae9923c73cf432dfad9d8fcd28b62dcc6b2081d7ba5e07db6f701ae696678476da1c1f7b8766381c2cf5f235279e2dd296e5471439f85ba9b98bcb99ea6b2f2e6a5a50397e2a34537afa1904ef7b9c77e03698a8fc8d59c56db21906ea1529793f89ebb66dc3a09ac0f9e5488357d06e611fdbc2f23711c4a904e27e439101dd67b725bbcd4dcba745e78376fccb9e63aeabdbd5f167278bd17c8c5d910c352210e5c3e2e91d14db3d01fe39f9efa67be91a4ba1f4ec8b03b3b16779e4f75a745f98c9defc8cb25b74c3a1)))
(pk 9 30 0x420f8a4667e762a527c427659d2412a3f69a1169f155b4a4f1cfcf29bb7c2f1dd9166cd2aa99d8b81f17cea9d18f562ad3ce60bfb7876036c83db277c5fb7676555599edb7e4ab6f837471d4c768eeb3ea8f49e37ec8762e1df070aa9ba103e2f56c5f738cf2d13b072a804fc7556e29584316449734a12adc71a3a8bb6c752f9f5567df01f03d22bad32b2aedc8876ccf008e6df88f0e961647f6e8734c11df33cd5fa903b6cc7650e1ed687fe7955561fbed2c7b7d979e59c31c3ed29e8a5679e862dd0ed31e93de7b8e0755a5954816fdae5f10954df53445faae44d2e7646238b712ecb1f3eca90c473ff7e423d23106dc8be2392c344866f9d565af2287038b39ceb388717ab641bf5fe170adbd9698beff69c2eab66cada1c83558e69716ba9cfa5452b05f1f7e0c3be3b1542e8743017f4d56db959e8df2ce34e1f0ed3c8c41efd9d81c8475917bedd07ed20397bf26faad5a592f9661d228a566383face7d548b4eab23efc9bbef876df8844365e792dbf534556399e87a2e15b692a5925a9302ab2adba2b765de6397a2959cb9e2ea68b7eea6fd1c58df9f9422ef7c7e012320ffa1ceb5f))))
(br 102
(br 186
(br 117
(pk 8 26 0x3ce946053dadaf9aacbaad54acb29dfae533c236bf679254467feaa529a6bea340613ec96bdb11e98d75b0f065fb7456daffc9246578512d6780c3c7798603393129d5dfd73c63fb7021d3bceebda09dfa4b6a9d50f945fa7ecbd5d0680d9e1ba825d2bc3cb5ca1e63d07dacad0b46b28cf632f03649e404f505ff027bb0a35df22de5b6bb8465fb3c613c979447dbdc5e1e17e792d2ee3d375b6ff1ffeef5616b09646c2ff7021eef78bd16adadb3580447ffccf7d50f4ff8b17a5e67fec461f3d41dff7be1ee9ac1f962dbeaef159442d0306bec1f4ba0b9dfb5dcd6db6a3d4a695fd67210bc7bd5ae71b41aff7b5dcff2f41169fed601d247)
(br 125
(pk 4 12 0x513571da63f27646f707c5e5388e6b)
(br 113
(pk 6 20 0x34924821e15db79ecb1e8be34ef0d624356c1f77d78bbba59027acb8f42bf356dde33d7a426935431b6547b0402112ef0a6dd97f91c7ee5)
(pk 9 37 0xfb08e61f79bc82a703e9d9bf651183854747bf71767429d1bdd5c1787c4d11bc54a7e388fa0b95bf37cff2f557eb73a4aa1510ff944e26b66bf52e47dca4303e6197bfdca0671c5e1d3bdaee397eadab5189da9c5517aef9acfda847db03b1dc462bd6d70fb94688f8ae99e785d1d2a5f43e69ef596fc46bba0ab4fef73c8576d0c035e83be3857f422e50a71d0f4281f3f698541e8513448fbbd7d17e11ada2ec8a9a8adc74e89a5e8da5df7a8528bf4f9819362f46b4ab41f778bf1183e223f7295b43359ca1e573c74bd88150f8370d4194e430a8ec3346f73df4c3adb693577abcdb209ea7adf4ae26c374108f5f08f9d8555e844ba1fa21758ab40a9d6befc6bdb3bfddfe553bf8e1f69b081b8294ad9184d6dfbb947e113797a36bf516855395bbe8a2fe0ece43bf795cf08eb7fb089ac0e4db955a0f2197852aab7e778d152a9c74de87da5890735c0a7d922b77d6956bbc3d9271458fc0e82ef32bdc72ab34473d86808df0d405b68b627b71c34be178688eef728fc2f430e9a6ae614956945a59eab0422bb611619bea72bda45e6793b63))))
(br 166
(pk 0 0 0x0)
(br 192
(br 194
(pk 9 22 0x69b552e20a12a53936c327607c01adb121cb442ef276f552537d281e86093b5aa5fa147b5b618b5ceb994e016944717cdd5d492f41e07bd4bcbf24e9449e724c3a921f34627e3cfe76d93b2a29b85fa63367b0e2af8c1e8f37754dd14de1cbf3f543eba2439bea703e47ca4a72fa3b69508567923d2fc1f19e5e6952cd1be54874227617e99fdb97be96216199b0ed0c17c1dc94b6313b15008bf5cc34bd695de0f14bec52b6e699e07c39ae0e334a8fca5bd3e33badf7beea43b4a2a2129cbd17c2f870aae64ef4c2f2d0bd8c1dfea8a79cbba1c8e29d2f9e0ef8edd46059dc9006c094b34bd07bcf09baef8f068f9f72f7cfd5744b9f2e7bff1877dcc63b3631d31461c77c472f5ea16e955acd2dad2a42a85efa5ebf0f41ee94b4d28c72d37e48ab49a7fc6316a7651e6eab6cd568790e927518e5a42a78b)
(pk 9 28 0x77297d1970e603fe7e91a4b9ff1855ff8cb5454ef528511e09e7877c53e78bf42639d4cd93c97631d75dee4a68a9681c4bbf7cf298703c47179491b3bef30b5055b29c3b4383f39e1195359e4c45ee207dd634a9d5b3be6381dae6e99b34dd4c62d4ec53edabe0b4c4bda6fe2694e6db1f9732a3abf82df3eef8eaa4063ac28350bce676fe2e88dbe74129c547ef72b6c41f31f1c0f86b6d731cda4a45509fb534e22befa5823b4a77c2d3776d9aad877d091855c62cff00bd5bd5ddfa0f27611f7a92b7a53283a847d9c4bc876784d310e8be7d9511b5f99e6518e9753494af4bb99d94ead49ada1dde35ff113b0f1dd678bfa608f7545d3fd3b3d32a5ccf0ebbc5fe381d9ddd43ac4ba0f8bd5a652bbbc02238859aa4620f92155dc472f5c45d34951a678a45e5f14dd2d3871950eef2d06f876554e23a1c5e92178afd10bc47711a70ecfa6e4124c38bce223b36967dd77a1cbeb8f386b425e877538bd8719ec188eb643b7cd297a5a24baa764f73846dd17a1c5a5e93b713bc9d99eadb35ce43a3ff8b03b622d7f8e4ba17c5aa722f9c470e4363cb))
(pk 9 28 0xaa1f00bad670acb81f2f97a5d319050d5b43873e92a5d421556dac6d96d3f2a877d528ffa206e943f5855448b2da1f1533de798d56eb154bfa577855a507b129aace6d9ed699b9d9fa4b99e412adea5b1f3ed7356725c5a7a5b50e1f22eb64b8f4faa01639748707a190509ff9d91c6b7298d4d2f49d88e7114ffab6d292cff3bc3e5f310c5f65d0392c567538bfc77d52a1d9d878aa5b967a80c9d88e1afd6f5a556c0fc28572c4eeaca6b497d5f1dccf0e3963f431f56ef83fd9e2c2add1e9790496cd38bf50a4307ab62f0473d291d60bdc96436767156c530e694beac53a433d4dcc0f61348bd569d8758b43bd49661217e8fccf079c45eb9bc8cf259c54dcb16af39cfb6695e7bd497e77bc11f96dd266d6c5f3f724161eb36d8c4ecfdb9b12a0188b4137a34bbb62f676cdd29fc2b534ea2f1f8ab4b3c83ee26e5555f4eccefcf1c8afbad6c56f4bde2ab183af71eb489a117e83e3f66b6c06ef2e94c38a4cd755e96ddc17bdc1fbb8a80c03f732b9a4bb3c02739f9ce3f178745a72154d904be17ffcff3d09647db34b197763c7))))
(br 93
(pk 8 34 0xc56d2e816b60f80b86ad6bccf6db9dde86d21573b7ce756d16afbbc4720d5642d7a78c4be316fccf374967f3acbe3f38320def8f41d424f47cada9c29e7570bfa621b18c4682ff390f1ce7921eedf69293eaabe4b33c7abb88e53a29a9ec7e1a62422eaa739684edbecb1bd4d0fca8bda70cc7415921a2aee7e4ee56dec7a21a10b4f7ce550b469a4be558b76cae73b1855f71afcc3e07c84aee7af8061bded30f78e2e620175)
(br 180
(br 90
(pk 7 20 0x1ce43b1e1b4a6f95b7121b1f308e641ba918f55f7585f3888146851188f9d8ea7ad283495de43693ecae7718dcfc203dd5c2d22399e46aae39ce9e2b6967e018f45f1793cae695e78d208f78423e91f9187111d2dd639c387a694b381f0ed25a0d71d4d169edde5eab66327b4da4cf9721c2d45bab59a54ec8777)
(br 106
(pk 5 17 0xfc28be5793cba7f46032bb4c54ee9c41e539ec5ae7)
(br 94
(pk 6 23 0x118e6ad9c4bf3e379e232688fd7732ee6578db436137fac3992e28542a865dde7a33ac761a614581c3c4331a0c23eb85386be232d29cbb8ff9dc7)
(pk 9 30 0x703eb16dbdbc470f8767f0d169168fdbf11e7617f7a73c7a715690ef88cfd2851f46107184bebaa39876f6f20d647eb9e18258717c3b595dc5fb19960fb8eadbdc7e8a3d2babc0be93451406d2a08e40eb9e59ab115693fe19066317ef75dd0ce3f398e1754072097e584dd6d3f8a87c1f784cecfcbf5dc3d11f573297bb85ce7c665151191c7e4d11f32f11b52bc384a6a860bf0f518e63e887738a20dede436387fad8683eaf07d4543b8e7c6c6847b01fdff7974470e02857ae8c6fa23c399e971f8a90e73c314dc7707f0f848703ddc2bfbf4cc70f772a087ce58742055737e830cf1ac670906fe43ada5f16b9ff211da6b2ad694bb5534d60f5b9690bc060f5b93fb487d163bb47214761a87cfd64ef4331cfc9bc8b35ad88d5e43e9a134f394e630d70cbe3bce8e595e797b8449d9acaed223876d88e52e70783e857534b4aadaf75ce66c5fa2c63539d4ba5601e399abae19c4ba232ebf86f7b1995b5795b7e312bac86e703b48be54ad9abe6cadbba0f95e8534ac6e72e8e44aeb3dbbcb5be2107cf637e0bfbc1d08be43bf9830299dbdacaef90eea3d31c7715ec68ae15dd181f31c473fa5887a6211d8a8b45687d657716876638fcfe62e7e394f5f))))
(br 186
(br 104
(pk 7 35 0x1670af09a9e4fb01841a1d780eae335a25ecd10b7eaf0d128aee1de843456e48e730bfb68ef43ee03d69df2edb0faafaca749119a92c1e922a797ba5c2a02cb33cbe56cfccef9455a32d0bf6256d0a678fc5a53a491bf8eeaa83be73858c1793b31f798e9)
(br 90
(pk 7 24 0x1220781ecf53ddc0f923f076bba314d87db15c1c8643b7c4190d8c21f0b5c3496e708f77ef096a74ec1dd54044ec340e33dbd15a0c7a3f779680ecee21dde1ccb5b0bb9dc1b95e67804d1d2d559defe1c867f2b974a73aeb667985bcd85cf156d804477bef6f4963e0716955ce8f9a4470ec3443eb7b788fefc2f90cdf63c3)
(br 182
(pk 4 11 0x3591c7a2a2f42056b92cc22d69)
(pk 9 29 0x1ca05f0e43463d695901f3f80f84866588c022fb5f3b87591ca0b6cee039445f6f41f358fc86ef31034868c1f3593b2f18d6c67f9ed4df8f28eda45351aefdb663d7831efe1d5e0fa31693b83caf20d5a4ecc6ae13b3be98c65a004d39635af23896d2546903faf7cd7d16c3b7cc38615e70e287de8d64d62b42b947e4b33d05fe0769bdcf601078a803cedb0bdce1a450f83c962b7fb34cf6990657d6c5a2385adf05e83119869772bf45f86805b78fb53e3367659dc3bb49079d8d4cf1fbd5641fe785e6fa59e79be4b5782f9ea5f91da4d3fe62230fbf47e2f4e6de7bf5f44f2ad978cf69fd85e1e4b35efcff33fbccd2a25371024363ed3bf5344f8c6ba3ace3c97dca4b8a37cb2cf7cc8db63f2d045cecee8c0e2d30b6dde67a083465e679ac0e51d38747c0de12b8fc3a4d83ce6cc45e66806544ed1bbcef6a15d78f6f461b847ca83730cf323855fcfdc8755edb00c1c3ee70ae471f9ac5ea6844cf1bc8dbf0afb837038040eeb6c5cedb70b950c07d75447907c471bcdde430dcef2f047467988dde0ee711f23f703ef7b68ba462fc5d82ae417b6dc395b157b869fe7af508a1402db33c59ce6c87461ef798fcff640891bd6b64ef4c2f43b1a1))))
(pk 0 0 0x0))))))))
(br 166
(br 174
(br 102
(br 172
(pk 9 28 0x659595b3d45478def7328a61c7e2a6b1384ebb12a9a711bdc731b4a678aed8e7530121d884ed290ecf5e8a70c3be738d7f21ff4bb5730d190e736d2bf4c43e0d35d6dad6d91b8e56e18a2df31dd433ddfce28b0b8e6b31b0dee236233c05fa0d2d1532efc013bce7017ea0a88de9f1474a6795b47ada2a9d236694787cad573bd5ab6c3bb4c68618b4b5aef4ec16b5fad5328a86a8f4ecae6f4759a7f2b5ae86ed15c870e6785aa20edecc67532ddfce43a7c0748fdad3f98e430d918ef886c467c3bb4ae14a9d8f063ed6c7f19b33c6948cded9ee4e36f467ebea81b94f1f08ca38cb5b431ad7628a18fd9629a97eb495d9a56b3d3e31d2936560d4115a1caefd6953e1f17a464a29a2c53b18a7d47b4a1d86855fbb4e278336e1c0428e62e73095d046f3f86c28fbf66bb4cbc71faa1d99e4dbf4c098804a93)
(br 176
(pk 7 21 0x1772e2d0bebb375e7989089e945a276934bf8a9886a7cd72e31d28bcad068deea66bf935d87cd2bf6b62ec067b5b43eae1acc5fa1f3d89cfcfd130117a9f288b4c6bb29a5cc56a804f677e1ab67f461a6ed2e1f1893319ba77d6d3b037bcf6276694d0e5e805b63fe7)
(br 188
(pk 8 26 0x37bb31c05871e6c5fab6e391f768eac43e7f57dae611d61f433280f8ee944306b114cad5f6b8b40fb09dcf314ecd2b2a1c99cb9a21b189d9eb0ecf03ed77795c1b8b5c70bdbf6190c1f28b8e2d5eab67b3f9ae9d98cef276c4ea31b3d19a577ab6ad63eff71da46113056ea4366b7ba52b6fd510dbae3cb9ed3bce09877f50e6791809de6b8d06a3317e8660d5205569ecf767b4a460200f1c0d0123bb19ec65d98eeb3129bf43e2ec3e865f)
(pk 9 26 0x6ee97d519a51be78fe4d837d52c23d2be277e754f3e8f10e1c617b65802f3c5547b7a7c4e6d4c7b6b34abd0d2a1cb91d6c7e177a511b08364c5e2be7abe1f051dea8d5c10e5f4a478f8c3fe2b6574b0afde844a0d2bdd98c46c4137418a8ea021b80f8372643169fc9b668fcd626c36b7fa4e78a6970dcf6060be0f9d5c70d81f1986ef06c7c8dae25a197bb601588af873195ddee721c86b60e956b9944b7b06187db236955b211a204dbfd6940421ad8579dffac2d21d1909fa96031512b3c2a7b0d1feb60ea76ef0761d0d7bcbbad09a4dd4316ab638fa6ec1d3f1ea3a5e6963e978709ca7346ef787c52adb4a6dbab29ca4db4a7b0769d9d5c75d80c4e7f56c863a96a30c518aa0bfdc70d3a8c52da50103e07c74863920d9aef6943fad91ab8ad86cb95dfed2a9a1d678cb0fbd4d6dea8f13b34f6638b434c7e1cead2805b6ad99e512b0974376abe1b7a8ab106c3b187f9734a5426eef43b6c56c7c86012bf3837bdbddfa1ba1f62129eca61c0f9595e31d207fbc52ca3db18bc15617e9b79ecfd5d5dbfc685f97d307fa21bfb4bbdfed29ec345f8f8fc052113a3149ad5cbeb9))))
(br 72
(br 117
(pk 9 25 0x9c552294b6699e7ec91d4afdc2ff1e62fbf5484d6bf16ae4dd131499edf8afce251f2415bd17b95fe4892fd46909da2e3f019866198d9e1e38697ed15f5f2445f337284cb40bc52bdd461c5375afd8fbb75cd7f243cd0a30ac1746c213451f2e9202610b99eff27359a45cbf8e0d8915e23f9379e22bfc88eb5f0f3613b4147f75b95decb69ce0cb97e9d5bd0e974f6ff1a1325dba53668952278b7acb79e8cd213f6aec8e487c2e9fcc61762ad1e667bfcd68257bb485ce86189ed7a269445e2fbfcd6030d3091c582e427eb13092c01ed09b18fef77b25d76613a8d18697245c8a3d72d7308ef9ba7c4278faee5cfd53f3c5ca5cf899e0305dac615267696016f7d45e984ea03759812163e437ebd5e79581706e544062b678fe4e420f989ae444a7ec752646918bdb)
(br 99
(pk 9 33 0x361a3d50879b8adb4eb3b5689dabfc71ba8a7f3d936ad750d87cc67ea5f841a7bdd57c9d89588dbb505bf210fa75430df8d316da13f5d402ed4b0be5d90ddad79eab7a754642cf2bce39c70f968d60119b2e2054b6f4a2b0cc68fc5a0d78b4f39347e7a97a14a6e153756bfc06cd38e4e276fe276c461faa198c1c1fa87dc228e8a5e837afccacd4607c85ba7093b0503f3a45237503e7064c314331bb4be231338c6f2eada71416589cf6a3c34af3fb4b35fe9d71c8aea0203e78b1f269fd9a2f8994c433a8098d2c00babb75ce39fb2fb3c41bb38e3496df9be9d76b5d5f3f96802e38be6f86c7e7b15e9d5d90a1f38cf19e4f6e44fc8b92fa5c31431c1869beeb2bc67c2fc92ec267b8e8c2967985866b0d9ce87b60be37f41ba41aca3abf25cabefc184dc6f2fac5960fbd6d26f8fd9befca2aeaba90c2f7aaebfd1bec2ed18f08c46c3e34b8ec7c3e9d88cb45c695d4ed0f8ff8630b581f1b691fbfc5ca7601238b1d42ffea75b6e75d86c8d22d2306fba05169be7f6fd86695d59e61b134efdd72b5ac158d92d5f6118976e387daf6955f20d4798dbf37cfed74ecaf98f6c9)
(pk 8 33 0x4b75179778f3a1d451f376a440a392e9e27b9d4509dfc370cc2d70d95ed2264624b49ef222b0185e729d8be41be678af75ae7f246292cc257f085d1c9e2b6b4ef9b2e4af7bce86d7646e1433874a7eb7c4897bba5c72eb5e6381f1701f9cf6134abd3bda1df6bc8661d2a2df95d9d4350925762f2bc5f219d59e18a2dae92ed0dce9ec345abb1d644af28918990ed98fe5d1eff01bb5fb4eda557ce24b4519985fa69dff844eda49c69e12f20c54adfcad108c4dfa2b0d3c5f96953adea76d78a95eadf74106d8835d46790ed834f65f188c46d3a7f379b6d764248b5eedad0fa7517d0d8c61f08c77621b1308fc1feb1241aea9d6313885ec57b098e6f887ad766b708f6a486d73dd886da47fce71c345350acedfb3a46c47f926f9279c4d16eb01)))
(br 96
(br 122
(pk 8 29 0x68fd7c2cd0ea12e9d6e3233831bcaf1f30f87454af9f55a23369075e0519b8721e4a7413150dabaad293292dae87e167809a3feef52995e5d7ec385c876c77bdd0b6cbe23e2e7874a21573870c2b48f858da51bc637c62abea0c60c0fa765d1325c5c5f33c8da534fde41ab5b692c37f384528404375e7a125cb943e3e9d15fde0523108b906c34956d6cd24ecde6ad99441a6cfe52b541f9f)
(pk 9 33 0xc7c4d3e1748ab388e295f927b9336822d1e3a0bad14cd249849a48737556d4ef4ef9b2462a08d9ede837cc9254e3b1c62022306fbdedecd4fb5c344e375874832e8de13dd9e3842e363f6b6d2c93db8efe495675718e964956cf5d79598fa285dc731dede71f870c8f87cbe317b1836ef414520cfe5d037c70d1f71bcc715b5c8f96869c3e37f1c561377b7906af92cfe7c663a2b5c8fb29be5781b43ba77795ef6f23e822b453c784fec7c66d72b92c026fe93b9e01118044d165704ddbe07f0c6caf15d1f0e0e2b18c7d7217db00233231b2bc8f95c68359e6d91b08df4b19e30cb9c4712630938c367b191f0cd935709f3426d651ffb261c873f40362521f1389927b9e654e8aa2c5ae393b3f18805040ad76bcfe7b34fb63864a311b1b4aa9401678af31e19be2bd5c016941f314b692f9fa7ef0a1))
(br 104
(pk 7 23 0x5d83660dbfe113abe3e8cf0161a7d689944f87eefbcbb61b5e42774af4ec7e573f98e290d98fce173cc4130f9bf3f944c7f3ce14181f170e95c7e6795ee7ad80f8bf76c331cafa4e1131563)
(br 84
(br 92
(pk 7 24 0x10e34ef139acbad2b10b9e9d292760f895f917a1d6c68b1ae59a408b9af899fc137253f39d87c6c7e79a79c730df9b56ab39f95d9589cf15e9c78f7d372b67c62e1a71a527f56d72af85cae3e9bec36fcc7)
(br 122
(pk 8 37 0x315c8149f6042f63258ac5cab40b8f8efa8f28bcf0fa3f0bca2055697e65ef3bc1ba5e08460ffae91e62af713b4b90ce80143e46d7abef7568f35aa8fae4465f8ad6c3f2635ca307c5505a487845df78a39098c54982fcb9358cd5b568e882f7883416330bdc798ae943cc0a46d29d6785fe682e5189b35af33ca53a84fe5f335e799e6377b4ab55c42af1fc02d693ea4798ab374bce0a22776678ab4a5c9fcbf0a2d297ef773a8f47c52af18caf9d2b53bdb06d6356c6373aea9743ef79fc42ae610d120d5ad2e1311715edb11f18b6c47eb642788bfde57fc8ac2e17daa6569871722f874ba46788425fb4a45e72910e8c1bf0f7a755b010c6ada748f85e7cd3e78399f46cd33c3e8c70e7f6d95e0127657c3)
(pk 8 29 0x8a30d1ab67b23ed735f6cfe2942233f2bc3b488d3b154e86190f097a6146d7412b994f605156d8db1bde268f31502b848fada3f86b8c836bd3e2b619eda71f0e8ef98ead6687d3a5d948053c67ccf46ad8b90f92ec24ffe81f5731f578f14235ed81a0a3be3cda4965f85246b93f06908bc38fa03cd1bf90f0bdc523de29e667974b918d09861c873be6508f8061c34140557c42b9ad9861b82ff3b61885fc9ded8a95b36c7d30e1d5f569b6c617b3cc22e21cb947cfd3a0d14732b5dee57bbc024ec1b8ae912e6187e7df88c870af97f159af6f43de6798cc2d2575d9bf9d31fe70874a466133db652173da4029d3d95d725f)))
(br 112
(pk 8 27 0x15ff715d86820cfdd07bc77be5fc2e412ba586677c1df95b6d0f90ee54603f0e3bc3f047e2f0361f467bfccb6a5885fdbf6130c17497f9ac8236b681586ad4887c3f46579380fabb6ca20cbde4c67ee4b5f4c7292bcbe3f4fcb092c9b18fefdd71efb6cf17d0fa44c72bca22f23569fdae6f09f38a89370ccb446d04ae4b3297a462b87c6f37eaf61986ffded731f4a7b9690fa466571b5ee050fbe607d8516378ae5f1fa48dd2731d2278b5cd7bfb9ccf2bc85a4c73a21329e2de86c0a03694a2679bccf8cc72bc7fad4e9ac5586462fad84c5c8a67d244d029faa2fab70e0dd3a2a37bfda52301)
(pk 8 27 0xdf79e2d7291b7e92dbf1f83e8b3ffb9c28cba8217bd8f70fb0c3a749d9ee7b3f91b5ccf69505dee75700f86e1c3e9faa9f19b5d7667a3e30a36949db84b42ba32768f8bcbd1330bf496788ad0e657e55bc282e7694f62ac607c36d387b8767a74549dd6c1199e8f98e333c5aed7b6cb6c88af2504747bc7b6387277860c256bfb0cf6e73dc3acf7f925adae14fe9fccc5e07f4c3a3e3f9841f08c1f47d22c7cf1493023637bf2ad413d8f7860515e12769db727086e1bd5a9d488b8be1de823e87df913b172bc0fab8370a69da30bdfa7e70fb78d787cae7b3f8371d02e9de97398d3a7b79de1bb5e5f0dd1341ba76cd6db9cca9d17cadfe8ff0e5731cef93ac267a1)))))))
(br 180
(br 108
(br 112
(pk 8 27 0x10a13b2717d1a271beb6d298d0e7b1f90e1f06eee5a1ece685e737e0f950bff725d0adb779ba42d6cada18ee87d77b685a0614e9c5fd7c73ab677cbb4b0a69deaabe2a67b3b5de7cd38367b0295c661d20c0ebb9cd1f9ebbed7e2ceaafc532a89dba1d506fdbd4dc712aab56d1bd0af55de4b5dc8656efc556395dee388ec6e91e181b0ba46ee7617f5f018e33e17ed3b3b3ba9f4283ba25b41b2d3f2a4f7db2b98c34c5ded273b3c3b9d)
(br 165
(pk 7 29 0x5aad869978e378753a7b93d13c4274e9f6bad216bff1a293eae56c5a4ea9c716bd538ef889716d1e5f80ec4ada1077e79c74f98fd6facad8b4ef56f7ec3459e2eb1b6943e6969a07c7aa0eb54aed1cc757cc5d6fc81f9f34b4d21bb9c769e73bc32ddf9f5aabaa9143)
(br 93
(pk 6 20 0x189771895d29da28bd3e7b11cc3ef0294738330d55daaf80ca5eab6aebbc1b8de8617e54c3f71a3aeb1cf3c418bf035346f4fb10f81fe387ecf34f39ee840fab98c0f8d)
(br 201
(pk 8 18 0x4b8fe8d4cef30b5e8dddba5dda71b34fe784ab9f581f51e977581839f5d7c69d19ba1b29be257e7c3741c6e87ca847d669c6d0e7e1c247461a0da9bac4dde60188496a6fdcaee1f0fff5cfc738e460313d28e392899c72d37cd6f6f1ccf894c0f918e6f6f29a29f16101a7c23cb855571f3dbc7f373d0e0b43e5338f5b11d739cf7e9bfbaa56c9a51efb0fdc7972b65403d297e20cba793e2adbdcdd2ef86c3e3faa9a7744774bb2207cbf07d2097ee7319543)
(pk 9 30 0x3dd86cef845eef7ea095c42237cb8e212f0f847c26f33b267b80e8496c31bff27795eee3065406bbca3c252df89dcac34631c0c6c379776fc4ee5178f95d61a3622303f8fa097455ee1b5dc5edb3681ae3a300f6d8c290f94406378a98cc52fa5ce138a977c551447eb5dc537ac69fac071b4c6cd1bf8e7441b2738f773832161f0ab98a2c4d694fb32972cd3f94d225556b1f26c346f31f2a338e7087cb4460fe9738679444c264e8ceb238b516c37ec39ba139224bfece1270dea20da9b35185b7773973f3dfa6b03e29a2a3a68fe1347a506c5f9ba072aee9cc77a32b60779e910d9acee94d38e47450f9479303e5a2a5501f7774b9ce671cf46ee7e0a3df9131d55dd187987c239f9f83d2f3cfc9f1db9e63f77c7331f7dc9fadf33b9f11be20395eb0c31d53e2bba32a8b4545ed236fba13915ee9bac084be901bbcc5e268a2cebb895f832e47aa7c6eabd11525a7c236903e7458e1f44a234188c689076de898d0ee739edb77d5b43)))))
(br 96
(pk 9 31 0xd238877619a4af070d90facd2847743403be3d7a70c7d75f871c8f541a7aa2186e8d2465d2210d7c493f744340a6e4e0c436e847d60e10d7742ee83484e7850a9d0e2eb69d6d1c936d28c47c23743e5f1edf730bbd6af308e50a31a1a767cc7c8670b1a4ada9d2a1a59229434e90b6f4eaa21bdbd7707cbbb74c6072b9c3d69d42a0c0d308aa357ca5b6157c90a7c061d1e12055f1521eb42a7472d29f1379b134e2ac906c39067f4e81cb4423e57721908e2dd1ca34fa750a2d4920eb60f45881b74472e2afa33df4aee0311c7e1ee8dedfd61da4989ec4e033baaf8e70e3e57757c9dcf8c7b6232767f2d0e30e6fa747342d6c86a715199e8a9a9f2901b6c25c94ed88eea300c1cf895b3938357c1a5f328c5edd65d77b499e611692e30b3b0708e4e79d1715f43e298b9e03e3e390e7771e897c39a583a20fdef70d01ab7fa118a94ed2b4e3939955de619219984eeab6830a0e35f299f1fd06d4e3b08e57d193b1c9485cf0ed9e069f68c5f0e788e6519e5e03930df58974ec6d4294e9e1071475b3b780dd6ae3118a36312406c7caad39edeec47e52afb6c473832e984cf3295c35a45f318b67457d2377383154e98d5b43c7)
(br 84
(br 104
(pk 7 32 0x38721fef1bc717b2043a07e080e39ef711dc26682f731ca2578aa9a7d89ab4cffd0b9e774cadf87630e90d83847d0f826ec2bb94a9ad295e38a34fa74cbde67d7db6792761868dfbdeb26e41ab42e7ad16fc3b693c86ccf1a276fe778fe3891cbecd0da8f018a9e4d2b09dde720ab9ce579acc2467b2b9f9887f70885c29d898a80d3a0faaeef30f8472131c5e8caf73d6ce763)
(pk 9 30 0x7901c533cdf07d574643568ef07d0caec4434b18b08ba433d567607154511b2dd1177f4962e938e66ff0834cf5df3d517eef1381e1d7321834cf2767f19fde7b634629c861ae8886ae3946db4efbb863ef0bf3be1d8aee7b11d6d0305fa32767e313d8b91a6b1d15753505fa975b4be4387c63398d8238711c390fe1bbf483f8d2bc398e6f8aabc21c272761fef0abf70257a5dcac30d46231750d8c6321d778407744db3cf3f38faea9eaa31d9876d1521c877710c5f1cd4e8487619bf1028c773990eaf5dd9d80c57a18570aa13e2c08c0ddcf6ba151022194ec4f66f8dbbcc5dd1caf1750b8ab6b607c00ee6c40e1f50d777ba8f3db6cc67ba9d6d2bccf2b8be2386ce84d5b778fcf623a1c5f69e701f77e69627e4ee4b59371f734d1c330263be6c876f9060dad8c6755f34f39f15de7cc3318bedb11d5b51e42e785))
(pk 8 32 0xe6ae46336fda5f761c7100e607f263e5f9f133669c768c3a20e7f17ca8570df4a11dc2061e48b4430ae731f6180d3e2d57d0e3ba9c433a709cf2403ef16aa88cfed263d1c392ab4abc31f0ab6e72b73a57e7618f9dde3656dc45e239ba3783ea693a068569c3aad0b6097d7f19f3e07ccf0c4ea9f10b5845fabe0b43eaa2af38cfd2571a54ed8c9f2f84ec821f699f39e9a0357cbd131ccc62ffbc4ec36ab6378be2d3c98dc4c2d28cef33d86577cd9dd3e471b69ac062f29698775))))
(br 186
(br 102
(br 172
(pk 8 20 0x10e67a7cbb4ec54fe7b2b98cbe968c4db2764b9ac629da04cfbb25e9a2df8534ef8e4c15275b0a8984c04f8cf65215cfab7ce0836fd0d021a678379d54337b95234ec72877f97a5731ada67a7c3462e39ca8c3ed6c5aa708236ec025aac5fa7b07cfe1316a767ba1ab6315395453cfb7f6e468e5662cd13293193b18950ac764396856f7a76cd35f9c865731a1c2b13218a87d977616a303b4ed4fa4ad857cea6890dc76fd7363ea6a1c0deed77cbf)
(br 188
(pk 9 27 0x26eefeb04ddba20eef8aca77e8c9745a1a4713989ae21a9c5697328e4f6570d3181caf5b53b0acc554535b38694e1c54fb1d7aebdd2058fe91f6bbd68dd1911d771dd0c435500f5a52f5152b4b87c51189795e19bb94e11f0fc3868cf971832d1035f5b9ad8bb94dfacc4c26ba5c3e2ea76af8a8358c4dc643baaefc27777ca257aee40dd8bb0f89d8389ca2679772395e5398c2389b98f1c1d4b8ddfd57cfe6b992a9841f53b2bccf3194eadb9dbe013676eab4f2f70ec394deafd93b150743e1a0141ba5e1f489da9dca17a1dcb5b35c6283bdd04753d7c4080fddf41dd813729e1cdd2d2b675a5ccf2b8041fbbe3857eb29dbe03e86d755055f91f37c47facaaad29abe646793b6346439761aef23834a55ab6f39f7748470f81f2994588830adf3c4dcdf6ce85d76eabe73bbc792383fc710d5423a9cc65f)
(br 184
(pk 9 25 0x728542f0e98d9a67a3043466b15a5dd12f898862eaa899f1b8e1f2dcdda1c4639c75415055c5db3cb46f86d84e3e3ef0677d3449b8fc5e1087cc50e21d6cd9df67b1cccf2733b4b9ac04d20fab887ca43ef4f226d20dda394ec45e239ec355b71c875735d84732efb3c5375fa11871f184b4c68fcf04c431bc66238e9e4ae23428577987c870bef5437f9095fbcf67f21c684735c6b3dc717434f6070198aef9c6795319ea266b11c1fdb0c51b674388d9eff0110eba575b90d71c86b7d61f8bc11c3e84cf73a08d69772936b9afc9cbbf0e20d57ee5738e6f8c34e3ef7421b2aefd1b6cf8ccf11c6d68e01211bc728bc6f475b6fcca829d1ae1fd2695709c1f5d34c28bbce0db88f461d0c6977ada3f17a334717ae5ca276bf2d10ce2266b5356d00bf6ff4b81f2a169f9599)
(br 208
(pk 8 26 0xc42efa3870191f2156dafc87f3d6e4c0b9c43a0cbad2e756c3657a1886338f9e7b9cbedd2b603eb0c090fe7b745f03b4706eeb33cbba88aa5df7c6865606c84c61d6e8b4af73b6ccfe3811a0dba0d95a18a6b1eb10d5cf61a6333c460fc381bbba1cb42d10e9e382f95e7146b6e6c5113b2a6b72a15fe577bbf40623679495edb0c53b255f95edb07d6e7981bb8bf761543eeb20c5f43a9a6795ee756cfcbb71ce28dfef5359fc9dbf434bae3f5b3aa20eef9d76e4bbf3ca6f381f43ddc277e8188d0e5a0fc783bbdd97a73becf3cb479f0e5f21de786e21f5c681f032b35dce1ab72797e8837c59d571dba39c8f95aa835c7ad9bf03fc75dc8115a10834601cb6ee16e909f9c863f3247)
(pk 9 31 0x67623e862f47db4a18bdbb10ff44356ca877ff277d6ebf3c9d8b3bdd4dcc5761b3f547f8dbcdb473ea8f366057bb55f8e8aa877ef31545ea3eef3af8ebe715e63431dcaa3cdaf755b317c6299e0c46bd2abbcdfea6ece56d09ea0d07eec5782702bb4ec2aa765da3e15e0426366ce3b569a57a2765fe78ab4d13bbdd2b036ec57a76321e6dd109bb7ecec8577537ee80121dce34ef275aa0fa9a976d8c53beb57d8432630aaee523f7e90b13ff9cff8756ad5288bc1f099582702faad53290e97282f31b9434cf197b9083ed26146cb28af43bb969a2bd4c627587d3b1d511f03e26565572a5dea062b637d3b1799e37fbcc25e9595e3b99defd2e5d5bb9682d1f577cae136df39a509cf5b0b40221adabcd2773183b17b9d8f1c2a21a3019feca6c4344feba579be4199e7b0fa9d8ada35710f6c277b390c3e95cf67fd2076c5ee67adc9faa5789d5e38429d99e7f4eada7ea90cae87af83b79ec61397c131a5a0a562aaa7)))))
(br 172
(pk 0 0 0x0)
(br 84
(br 184
(pk 9 35 0x4dc11ca21a285691f8be9d1370bfcfc7319be32192b3902735d51513b2f28a2b49ee5f06b1b9d3a85bbe7dd7f561c1377830e6318028fbbc738706e2f8f478edb18d3b08e7e3de1d046f0d3bc644c7347c3e0bfc7e714d308e47e278f805b6792767f7799e0e00b8614037138f3a32b8e974519e612f4c4c7f5d186d022343bf720ddb6e7692bc5f4eae88caefc5d71c71dafc20fa1b0efc18bc9da34e9dc3b99eef35cc27971d5f098be61011390ecf19fb67142a747e04c6c50fefc3f1861cc41f073bc1f4295ef3ccf28b844c7ee3a777637d59c627769276a70698b1f31ab6572765d37c0701e1ce8944c88e539585709d185e3f5f5fb3595e53944e3933886b6c0f95314ec03857ccdfb2a1cc6bb2b3c5c7cf29d17ccf42276792102aedb65dc5137a9f16baefa5d968d7379e7365395e1df4804a2e73c88c4716b6db39d9e23e10bca88ffc46ad91c4ea129caf01b4b853b7a256ddefecd00adb5cd6d7bbd111efd054d03b1f79e1b154e88def77da4c853a3571b7de26bfc5ed2277c23cd3acd33c545f633bdb67f9adf6327793b0311caee2118fb27ef6d95c473f9bfd22311cd6ffa6a0ab6e58743)
(br 188
(pk 9 30 0xcf1812382b52467b359c4062385343e38a328c56cead02f781c47d5c1ac606e51b84c81f4ec60eb631b878e0693b0fcee3e00b1fe708e454667cb90e41a9cadab61f5bd7ecc6b9bdce2d9ca78a0708e4e6061c7a26312f0ea6a14689a2f67837f49d8d2ef47c9db670f8c346ae4b9bf039be2f46c3320383e85319fd2fc70bc47152ed9ca70bf8ec40f28df462c39ec0e2f6ce579c2cf2762398f88c14024ec4703b4f7986a721d8f81eb611fe4cfb79ea7ab3d2efb0cceb9cb98f2d27b3ec3a6b21c8ebb47d77c43a070c409784e1f37e7fe3b6729cbf9d9ce1a7b3117945ae4ed0e6356c0a3f956c7540f735df3253ddc34aefbcb73eb673cb9fc5e475dc205bd62e1293fab5eed2238aa309e74fcbddc2c622a5d8afa396b9fd3aad90667a760fb92fc37cd774b9f67c41d1dc8cfb47dc2cd11c3e20d77c3a647b8748ea743)
(br 208
(pk 8 24 0x1caef2963e3c9387518a8796f45f7edde8d9e6fcc88dc59a19a8146232059e27290bef44d62ba446ef56c9b7389c9d9f93a73b3c1c3f2331f8aad6765d838cb5e2947c85967135be23c864755f60f2cf7c7cf22886637d1e163e3f275493ad62aaf2ec55ea1adb5350ea20f8c57830319e1a4edb64277abd5b291f83fc70861bb6da40e07c33d02a69722706be24245c7d18fe1c3fe71874d0d3fbf4aed242272e97c0f8e1056bf4607325471cccf19738bfc70be0fce98f886850e33d022070c06fd73d6c4321f3c8e6bd0e288fd4d29439ce47bb13827275487e7847032b027dfb57e39b6d3afc8acc90d5f349dc4343828567a3764e93b2a0eaa769a11c3abae15232f5088d5f77)
(pk 9 29 0xe389fbc556a9085f02a086f388d8cc4f5ad9ce7e0993b4c39fbca5de5c23e7704dc765bf62f46fddf87681006ec4b8bc7dbbe6971d3b25c21e38fa572b397985ede4befc23fcc0871fe3a9b876fc9be957e6497bba743e186ec57bb93b534fe2ad2153247c812b105cfbf5d9bf2ee6584bb938c32ee537e037ffe4708ea8bca240a762a3f1eef9c7feab671c7dfabe635673f95cc50e93dd5b345f72739844dcbb1995cfefc9dcdf069be563609d8875f8ca30d8be9dc7cfaabaabbeb55a4fda04cf4b80c778a1be068d9dc27428da54fabf3888e60577d6d07df365bdc3bb3c1bd231228bd30281465118e900f9c4777c05823aa029815df00b9c0545dfa086da41fbb00ed521ffd4d17a2fb2c1f32b35fa71971ef0ed279881571cda280ac1b181b629d88c8345410d9f19454d6932db11f2bca55f20de7aee744ec4eeb6db192a5dbd4549d4ecac0eaa3e6fc77f713aec8122b185544af2ba744ec8cbc23cba112e47276a743))))
(br 165
(pk 8 25 0x5dcb981ab38de17f4d3fc0720eef2237ea534c11068f973c32ef3e1d93efe10f48dd1387ccf9725c9d531f3740d2fd54df264fbc18554b87c4ea8b57541f5a4aeadb7cf0679e3b09d6703f4d1fab775ccac37e5fe3e26912dc9fee52fd6e7eb977d1c2b9f57c3b1d513eff27cf064e8a63e7837ed14ae42f3c06dd56d5f0f876a95f137af556c473f0fd0f8fcf06b9ddf33c02706df8bf5b9e387e71c292d452bf7ab3a9a3f2b7770f97717e3f6269e72e6cf34bc40203a18d85f3f5b6da74f721f21bd4a2dea2e3ed7eace1397e1a2ed341a8403a94c6e70fe5c61bb89877f9)
(pk 9 34 0x3884dbbb973e44f8dafd8fae6386da27291c48e678044cc678ab5055b774b9fe4b979e4abf384cafdbb9e2ba1c7cadba21a7f3d98c4d462d389bac30465fefcfd56ceb9b0dafd77de7bc1a5c2dbb9cc7755f313f1ba2d4b898fcb902f2fc3ee254fc8bf6bf0ece889bcf0bf5de44b91f8eaa7c3885e1ce45067065cf7e0e3f8ecb937e5f8e1c7dca7b1bc34f0663420b559ce0ca6f865cf7e0e5df1d9723df1f2bb84f61a5ca14f93f770fadcf1c2afdd1cd811c42fc1cac275df15955c79d00b5ddaddfb475dd8673329ec7e570d0df0fa10b7bcf8d0407e398cc74847e715b3fc54a26b72bf514f20133ce67c67d53023a23aa97276efbf0756be15f0fab7c73e36f3657d1bf2f3cc0a75b3d675df618ac5c959ebe1d1c7711733ea981e17ab955f39a3618ac1d9d13b0d3107f4b832be6fcbfa6e0cf8ebe9e2553115b495f16f788efc9f8239ff38d8212766b9504ad9697ec30d0b56d237131f9f4c09bfbb959cade7a7e1c1fce836aa5b784df319888eb638f381f420d8bf4fae709cb4c0d7c0fe92bf3e17e2b877c4df81c6fc0fb881a7d5dde7ae8bac095ffc9ae6ecf93a840f89d0f86db6cd6e81f2b3f9bf7881f524edb47fe133cc6e71c6b626012a57ce8b813c43aad79e5ca343)))))
(br 198
(br 108
(br 165
(pk 7 20 0xb4ef30eb615b3dd47e2b67fc709ed9a5f6012b6610d691bcf2e3db4d284adae98dc2348b6ddf956b85149de7906fd9ad163f06feadc56263b3867cae622ed6cb709c7657328de42ff1fa745ff1c4e4cd6a95fa970aee6577ed15fe16c5aefa9a169f9f6788d9dead8de1b61ba87c15ae84d3fa52ef509a5ce17781938a48e6373b6ccf00c04789f93f5b43)
(pk 9 27 0x5bc587064777406adb7456d9c10a30dce25f81a8d7223f51e62a230167657c2d710bfb7266915f756977909ccd25b87cb43791b89ee2d2a0bf0fb1738ea2dad9f86edccb91c4bf15b3b1c4f35d177c7e4b97e367f7e41a7774e57c7d216186387ca4067a2b756b498bdc763fab6e4373738078e0756e1f56ce39311cc215be38f88c4671ce61bcb44d11ca4fc39bec86239f4afdd569910489f9ba52f55afcf8e9d16b763e1303fa47c78f9e403297b95d3b459f65d56cad8109d6eaf8a8ac4717e6ecf8ee8bbe2b8716db873973847e54b7604afb0ff234a5cae9cd7cec2b159f4e11875b70fbb486f1ce38ec15dba1b3c0f96b7afa2335f4cf453f21bf66b3dab5ee1fa93ec0f954f97484ae63738688f3a3a9181f0d08e1a4d5f2309c8c2fc99bd5a5a7b85fa34223154339c35f60d6300663e55a74317ee7297eb8e8b6216b1f33d4d45a445fbf2f3da72387db))
(br 96
(pk 9 31 0xc443c7693f5b4e8ae6cd7f87cfb63e515695e4189db9a61ce38873547a92e857cd452768cd2463f2388da5de5f2b73e71f8477f0a1e496e1fadd09c50c71dfa1d2f4068a2395eb64ed4e07e742e48e2a074e4432b258a9e5faaf88dc43e7b08d029f418d2869d8733ae3adca7315538e3f1cab65a56c043fc3a4bf472e3ab6612b8d15a86c62189bdd8623bbc34012f8723b02adc3d8684d7526de1daf2b92e922a7f1f968e14eddfc7386b69d38ef54e90adce14ec558d9e07c26c433c864e5ba918f9ea69ef25167b1692469fddf0e7b86b5eef1ca74e22fdb4552a236bd2284538be6b6694bf4aa635ccbaef3099e2de3ed8e380c4c96927f6d86bd40297622fa8f45385255403431580f93b2bb8f24935b7e89c7750cdd204c33e2450c9f934d0a7e3db8c6e6273c4d1644d3a1a5c7e2b5ba106c93a62c4ed8c61492d85)
(br 165
(pk 8 20 0x92491e0dd5a386dc703e5ae8a9a07cfc15bf54a78b13e8b7ea9022feec9fc7d5b0aee619b2bdd8ea2b2a9681fad977a48642490083ea68fd5b62539760a3804fe52b1f5b957c36c4af6916f1cc61b85a149686e512b90d5ae71e0c8eadb3caa1f3188e42624b8bf2895e637643008adaecbf26f534a2c0f96b740f94ae84da4a4be30a7d9e3156c5aa70980f9366797e4e3487ccf2f875021d43eb99763666cc6e72bccf27c79275b00f1c6b87f1ff3c3f497e9c7263b)
(br 159
(pk 8 20 0x3b7c6d9c3e95e26d72185a10df7376292ee4b023ee498c089989518e668988f76fd52e7b3947ae4c44c9d8f25b245f4ba7d2180c760ab088e7d8be7973c585afe5621a306f75c0203232945bf54923b57cafbb4186eb9d06031cd754fb93d53e2b9a2e9a200c559a261d61a9a7f2145ae8b50ea703e621d9fb492916ab572679fc7c4b97ea8c6ea8a4cf42e7e383c189b8f06e3478a91aef8ee5529c84ef625f8b696b9c470e2a62235d21867a31693172d9c762e4fb239f4266eb0210cbf2f847174d1fa364307eec26ad39b0db675db9ca73106fc739c8313b46cd3c4f68751e2d77ab4ad0f8a7a6886610eccf277765df0ef8f25d1)
(pk 9 27 0x2767517e6e944af2a88e5d19afa7f19ba48306e032b5d4ad69349fa76ec754ba30bf15690a95876791340821dcc5faab74d2757f03b757b9a4ac1dd1cd2ba84fd132b98ead10bfbbcf8e0bf265e6b69ba4eb1caa5a1f0b57646343095cf61f014fcaf08fee2b9ac0af74b92c4e5d1694b4f79a6fa08fde9f3025c87692053ecf2527795a18f50fc13bc6857fb0e27611dfc06429f2195c1b0ea710e5f132330ab4f67f218085d50fe971d898cb68473f8991ba87e841db10fefa4310ae9c74eeb61ae9f01cd3d151ea6836ec5a290371c23ab98f3887d221c4dfb205f724187ffa1b80a23f3892f06a729a3731ce358c6306f3a3d131bbedc89d8372a3ad6cad98e1b77805cfc708d761b9727b3fa9ab72e3b4b9c54be24f1c345c8a8fc4cacaf13bad0fd18358c012f8b95388e2e6b63b34bf4059f2aaec27c7534f29d3d5152125f9d754fdad90c7e152b34b8f7338e2b2fdd57eab62d4fa4abf3ee43aa7aaa94a2ceab813cb2cbaa6b3b7ec8c2fbd12b5023f2388723869e8aedc71df6767e9356c54ad88e7e5ff9e1f88e2646fba158064bd53e0565a052e86dfb539090d76e75ccfb31952e65f13ea740b02cf)))))
(br 165
(pk 8 18 0x3e06ad8d607c9f8e3f34a7619f47bfbfc690187d4799e693f34bcf7317311c9d9e52efd8fc0e2c8b8affc7c3a4b728acfb4b8fc35168a0133dcf2315773f99ee5276ad0d7a9e4021b31988fd2f4d22aee630d1388eeb04ea9d9375af53f9e51468da1d619e52e7f0f89c5de108e68e1fd22ee6b7e89d8f87c355bef0bf679a5d384733c4e039101fefe380f9381fde9f8eabba28eba51aedc2ff8e3f7a932d)
(br 177
(pk 7 23 0x755f870f2ea8afd3588d140cc23d847e3a11316ec277437a53a1f155c72a67836b99fdee753c9c466976fd9a475dc4e8dbd358076e07c9846e8b12295ad887b68989cac07c9caf8bf5bae60538cf883dd9d328b92bef3f22e52d7d30a2995ac9d7909c14393af6132a77b3cb7ad969c7e7)
(pk 9 30 0x177463bbce877f8f2b9818064e69454a25675b8f5f0afe84efd0adddd4277ea1c57225dd6eada2a1d5f2613bada569c96262a8bb39c2f5133c9c206289b466271fca84df0fb89d8d1592c534da0339b71c36ee7b3854d2d0b7f43fbdc8f9edde78332a35ba11e2ea571fc962716c39a4350e7758c1691dc71526f9c2a2dd297e1e45b9691c56eee57f89d4793608ed29ad59dae97536eead7db498c278725f8427910c3770e6eeeb96ce23b0ca6cb9d6967909ff4bbd7c78ffb95225ce29ca23c59732dcb4fe5f87c1a16a1c8e773cab4e9151e4d8ad9e438094d08eff00b9ddd30c0c2ffd4b73e78e07ebe72b8ee25dd2ee50089d14e3d34bbd67f9a3dbbd4ac2b5b9161f61936deb672a4c1f009eddebb9d5fb3945aefd2ad94d4198dc228bba7c9cb5f1b4bf6bf1c41be39baeb5c85a77dcc84b7df9c5ae9b61a5c712e49cd2b5ca3c9cff8cef1f200e8e1db98bdfc98ce217f5f69e2c17ebd911a74771c7c4ef2fcf636eb877fd1e684773ceb1f)))))))
(br 108
(pk 0 0 0x0)
(br 174
(br 163
(br 127
(br 118
(pk 8 27 0x766187634cad1dfe7571c4f4205f6e1f46c103b4f053bc37098bcb74f3830d9955a752beacb70d2ce27657b7c4ec47c74987d7cca8ec75695ed7e3b7bf6df82521a419deab8b3a20d1b20d0dc8bff20a15720b340a5789a1dbadb6392afcf4312caf0e8b391f10634439771d177d12483de0dd5caf5f485d6e3876436debc27964bd8635ca1d0776cea5a0d69ee907bcaf75b3472be9de3a27218a7f9564d64df134844f1d96e8f9d5c72c8dbd62bc586fdb16d7c3e3619498e1f469e2b257b5e37909be43e1)
(br 112
(pk 7 25 0x7fef18f56f99e20518f5b5b4676ed792c8fb0c3a053358e1b7e4824c7f0dad8c356417c6a206fbeb4b72d156feb22110e6876dc1dab7bdecd792cc723e2d6186c340aab147107bc35863aadbfcbc1aaf05fde23ec21b2bd8605433bc2f423fb7c41d586c5b5f0f647cc266ce0c83ab7f95eaf90c52dd88b78278b0df755f1e2c7329c67f3d91f0d99bcad79f2050d57106df47)
(br 110
(pk 8 27 0x15ec217d2e2e6eef6f1671df077d8ebe8bd9666bdd90862f8f9651f1fc832bd86b6b1f1d11fb7ed074c25f9da17af9bf6245275b7f729937659d6f8c8cf6579c196d2a6e9062b86e9b954761817eb23fbf179bb73a257c8ff1c7c95e47dc7edad8c75bafa5796d7b71c3ebac5c8d7e47630c409ba6b5b9e7aa604732fb8fbffb5ca1d15c9b7f9a669e8b387d31d78e11d6fdc77e4d1c6f173c196ec466eb2da355b3b55fdf0b76ef695e7837be39abe2a2fca2fd898f4e35de2cb2411b9e31f6f6f48cf9be8a5cf61af904be99b6f53460c22df8e88cbe336d638874982f9376a797d1331231197d0c37a0a76459af26ae57c1d4f2be1d5f77ec3597683a8f83b618a2e83adfebcf9278754174317e7ee5da75a58bf45a3e71c3bb71152c6986df2fef)
(pk 8 33 0x27b4e6573441b87613ead9b0f7439706378c71a62d7ac87de3837bd87c2788c2665113d5c559c71719978e6378b447d5b169368e512bb6ebe13eb6826391f1d09d91f309de71c69e24f84ab638de1d157c71b28df44f8a38e5d62fe18c97cc2f4ecdd07431d3be157f5e490bc4c529e27fe11a6bdea89d96841b1d846109c9ab1c3c74f1f105f8ea227a3e77c5ed2cd69861b537336d79de9e8627655b0abc4379ed1d045c8ec59d16ed71edcdf))))
(br 137
(br 103
(pk 8 26 0xebaeeb0768b0cc8be73171c1f2e427c457f0867390bf8a7595ef72e9956f4ea85fb8c830e6c69e1718e4bdddbb9dc233ebaea96e59c1dc5909dfc70d9cee119cb9eb0053d242e6345b222bcf1d9062ce2b0bb84af521486725f9d3d2c831efb1f6daee2a513765cd6579f729f337ae17cfa4b96779e1b5bd595af637b7e5d22ab56f06ac9e27f385da38ab77c115a83b72df9c6373a785c762de5c7d12ea279e4d15a75673d994e30bbbfacbb521b71c84e725d4dd7319946f22f78f3dee499ae3a27db85cce7f851bb6fcba1b1f5ef3e85edd86c843ef095656dbabd84eb27867ab5725dc720dae62632bfb4ef6bb4e6fff262e387d75917856e424f2bcc7860e6dc2ee3b4769ce7eb6b82f64ad1d97a73c51bcca5ba1312ba087d5f586ed7f)
(pk 9 39 0x437545aea8dad78f5f903b434f347eb14475a70b9078e3a8d8276de84b76eaad8c82af3598ebe8cdae6d98caf0d92cbd3898457a79444f421771d05ec02f3b5cce2f7478c1f70fa638cc9edf89dae7e2b44835f4a41e469f19d746f61842f65ba18cd888bdb7f85c4cca4282bb6bc6f61974827b09d0c9f414f7427726211079187d1bcbac6339c9564f012dcc4c2d78de1d85d86e398c2af9daec3dbf77f02ef8d7d31caf309efb459e38a6f1c377d6b93c862bd9e7c6e75d989b787d13e1384d761278ce5e3a8ce52ab5f5ae1b1c8c75a331bcfe435d9758619d8b86282e9f34fb55c2b0458d6ea3ca238c6bc458dee4d8752e843796e4f6c63ad18f0c61ab228cf68885ec3db19851466c30db5c675a2b7751d78e5795cf2adaf0eb8e20dd441add3c431719f68d68b440a72e386ce2a3cea0195f43db3d93daf578379d6a6d84398a27ab7e61cb12128f383e89f5ab70bb8e052bc6f61bf8adab2bd5f1bd657ba368e0d19569e56ae984843ab69edaf199fdc76bf684dfe57b0dc7e13b4c345e15b90ada7c95eab569d4cf7fb8e5e7695fad30d8b5dc73df9c3e8ba5e427f35decaf3aab85793453fb5c5e332bc1ef))
(br 122
(pk 9 31 0x559ba5149596bf0eccf0b9be7882e84bd0db0d6e57994368ad26d6b45f3773c7cf4c9b53422977a28a15768df52ef713ab1bab9db6bf668231429db1c989f2368e6ccf97ad0962ff3e70ad5b4e25795acdedabed328a2cb998de2f2becd4553755a7d8657d2d8c56f395ef3cc6378e7ad1b4e23798cba0523eb766b368afe1998ba99a6dae42fd9b3aa129b8e51994268a57b5fc17ff78ebef3bd9a75b27184e4a9b95adf0ef8ec437543bf9c9f9e17f565cbfc046bf55aeab1ebc62ae5b8d32eaebdca2fdfd08eb620a2bb7c577c80a1e773eac57efa578bdaf8275b0c537836f5a492adbe31f3c36c32bc5c6bd0a311ff80a62d1c848fbad6c189c98c62a48fbc113123bb3bfddaf7f90f08ef23e77d7fac47d075e6bc6c41bbdaff3c1bb5cf76f8c70c176eaac26bbc834fa4db95e9d811390286f9729f51e4d85c9ec6052907918bf84b775b5c36d791f151e677466651bed104f9c8fb5c366ded78dab68cd2ef73baa948cca379fefa5d91f5b93d5a6382ff3ab472baadb6c208aad7d084de61b1b58e2b5cca77d6cd79837f07948145942cb3ba97778de47d3e1b49029441f04efc304d3b26d860f02be6379783b5795b0120abaddb6aded)
(br 112
(pk 9 30 0x6b3da38f42ef7198d19fdeff411fc67563bbee106af55eb83d8b65b5c7655db938f654df9c66d058c1debcab9205d649735c0a78b3d6468c705af156cded8054bb8e960f93cf5a2bd7a46738cbb65b8d31bddde42c2106cdb9b7de57aac034784b8de46c3668db71f45beb8fe15e3b20d6469af42dbe77f8ab3c79d867f69b472136f7f9dd328dacf1bc983d96720c4ed731f6c5a6db092ce7d1c86be19b1a5e71dae014ad8242031477bb6d867fb731867c737e8fb4e1b30f5e21af85ecb12ac03cc67f97ab29618d7fb5eb24246620eebed1e28db146caace2a3c3515edaf18fbbbdfe61338db26c7d247744cca116b804ff64bd25b471f1a119d6e6de1f4c7178dec3236f863b36210d1589ab5f938c2ef70355b06acc4abef2ac677e78e3f8e91f06e1a58f77f69c36579096738eb72bc7d0cd9c63556cb156cdc5698b3bdc3abddd71fe2c1ffbd2dbe20b7f5e0bdbf5f7f8b7d3d1c83136171337c56a68b5eafb9c2a85fead1bf64abe383a6767d6cff0d57)
(br 102
(pk 9 29 0x3bf6ce6d04dbb2fd99552908ef264277ddc9e41adafe3f87948741d0fa7aa07df3ec91f09f77255b76994feb6908d13d5b7c4b39a597b1ecd37f77aed5c5934d8a2de7b8eb6bfeb656c4e85768c638989a1799c8d3b0353b1b799b26c649136782635aeaf8d7b6e383eb1bf665231993cfe04eb6ef6db1d376ada7b7fb34cfad19eaf55984ef6d84d84ca11f991f66bdcbad1cd6d733c1e6393b1864ca46b94491a5f7633068c31a4c3aaf9b7bdd8c3bfda07d6cf985e566ebd85e2ef766dec3268cbb31ab633e39a3b6ca58646af2d19b19f16af9f11eb5f9770ccc5f3ef278a9fc3fed8a39d9f1a7c734915ea43fed9ba51537ad1a2ccb892c77f06fccaf82d7e57149450a5636dfd36714b12e341aefad20c829e0d7c6ee79e89b79f339374fe6391f2bcb45c485fec20d1df0e80802db312bcdd7f9c5dd19e21b35b1b7645fa7d960f08b3552b4756cf6f9a9a5733cc271a3c5f7bcc70e6c73df5a5783afe1d9b66dd9d33ba00e8e15d6c6de17e605e7a7d583b1b7d5c581a039a558cdf7a8f3eab2d9a4f68e0f4597ddb16757def9a3d6d5acf248373493a60f03d9e8b22d5e315d3eab6ea510537fe13685491ac23156ab93e7)
(pk 8 34 0x4f71cba57276c4c70227b706526793b3fb470b8b4707c74114877bf35e26eda6ead31c6c7095cc720df3edc313d1f3846763003da56cce63ab48fb28c626ad6195dbe15fb59b037dac22bb8e630ed2c62633f8d09ec76c42b25c85ccda7c4d15dc8b25c186be60120cd39a636c723e5d2b6855a57adbda23e636f885da9e2156d9417ff2ee42ae3b58ab399c630d68e5a311ffb78e06e1735fad863e790b36c36bdfe21ed3b78e30d0ab594671fc762deb30a3044f619db69e2688b39afa6e3e3633df8ead91f0d3364b36f31ce398eb4c3ce7082b92c22ced1dfe1af3dd77609f1c8fb5e1d6c6277badab44ca41b8fc2616b9f154a5ea32b93c96ad9f92798eb72e10d95d7d5375d91f6bf9c67ab))))))
(br 155
(br 173
(pk 6 29 0x186912e4ca9f2f406fd90d6a89a339d461f0ad57ec8467d28e2a746f1c9dcab4f6b741139360f6dab63f)
(br 172
(br 121
(pk 8 29 0x3833f2347b7b876f9d6875f307bdf0c43df4685ff9b2ef690e3e8ef1b0dc7b8d9eebe826186e9b9da9676b2aac7257d56822655e1f1ce3aaf7e768465fe3b7e7887d6bd5f67834edef32b4d869e14c393f48d29e0769fdfce09e37224b6181e079292c6f22c135d86cf336464f2da4fd2ef32a1eac1b416f4b92e92d5ac5af20dc757eec0d56f6b8e4fad95661b5e28d3c3aae7cbaadb4c55cee387d078346d1f229da453836fc8329db956f783c541db20dc9ec3314321c0d8cfd2112ea3e5e9df5b21c99e3641ebb56aadfa53413bd0c9edf)
(br 109
(pk 9 32 0x18fdadb13693f4346626461b74505af22d1e3356c348a7fef1798fc4c1e8a1d56c366e4ef34d4868454d0787596bd18e2cbfb6c99edf236c66c1ab60f7c628fe9043a6dfbef433d3da5d30dafbb870cdf686e30edc99b57daf413fbab8e12c375d043ad28fb9c52ed4f1bd1aef2993c1b76adce84f2b135a586db5d9d44ca90c8734d0dbf61868ac1abb09f8f93014746ddb90d56ffaa5b9432cb4cfe533baf721b471cab6cd8acf78761974218e852b4d4cb956ab6337de68f0e77bdc7677d2c3f931986b2c7a85089a646f7ef5aa3f4b8ef26971f84474510f35e7c3b03ff4947f0e49e43efd229a1defdb6e3dddfae9d3da29ae7b26b4ed784d22c38d9a70f12d4c133da983629183c1a3a9e3de297a28e9f07aea8b38141bb4e9d1cac974f6afab6c718f93c55f36f9137b4ef3dab62543e98edefd267)
(pk 9 26 0x3b5f53df906eb255929d5226bb361b71d3a7f1fc57d48a7bcf72a7182088964d97aa50a16738ea64c3fd5a44678a13298783a0f25228efb771eccf8d0b236ddaf31d22e38746707964cd568a720a7bca627d5837ee4c912a25878cc7fb44ef37c1e7b4e9fcbe69baedf39144f2952cbd56b8ed394a7d20cca1b4eadddec31a7392abf762897a47ceaced2dbd17ed34553451250eb5e9f57c1e258aca89f9d9eed08f9a7debb31c3b692f373bb7dcd2db4b2e8fe22f9adced081ed09c546fd92c17c999c45b2cf03a4f6c2667db8d1b6a6f60be518a5d0dc9cd835fd056e1e6186ff7b0c72b6973645b4ff6586fcb4e41a0a3ebb2e833efb71fdec5e8d1bd4b531dfa5ce2e4222fd44bd17d9e1f88fe9b0c25fec6f681e7675da6670143d4c38673785217fbccf1a05f26375fabed7817fe6c6ba8674f23eb70befe0d26b8e0d0f1d6b4744de822a9dfd0a70e2f8bd517e93c17b0fce8c9b91ac8a76e4c1461cb91f89c26bdef535fa970e9c74c69a3fda2af9f7a73879cf14d254533a5b70cea37a18ea1453e5e8efa5a293cca531a1b43a45c756b5e6fabeed1c90dcf5b)))
(br 123
(pk 5 18 0xe121f87b44afda369b9d047afd11ebf26d5a152b1f9c56e43)
(br 175
(br 188
(pk 6 18 0x22a33ab3da44ac7c4ca227db28bc27b3f9f474c3751af42ce4d229f8ae1c2fa590fcefd41)
(br 159
(pk 9 32 0x39c267f5b931283f9df31fd4454e7bb1fff4845fa19eeb77514a1e899d5dd1e60c6dcb9594371da6de9b4ef971a6fd4377ceada3ac108765be1cefea3cdbc3e95e866fbe67ecb998963477fbeb44f77f6bccfab2cbd84e446776994622557d762ce3cdf305ea88db64306a3fa6bf0cb20b7d3ad09faca3bc36df545745f545bccd32afbdf18c608b7336b21b3a98998fff36c711f34fdc676de3bdeffa1ec1579664439a3a3a4dcef244ffeeea53559f8814ca5d218f31b4986305ecf711f267b9399e639ef9c7794c3ea5cca665799b769649815223cc68c5fa1e489a756e76ba9bb7a7526c382995f0ffa252dc844ab55a65f8b9b24f4eb8e59e71e7b5feaea2e64455905d7d4a691279339ceb5a2e4ce188697ed7aa515895ce17e8691bb1658e7ed5ecf21decbb18feb9d221e5f)
(pk 8 31 0x14d8b4dbf0ed962f995a44d37ecf088684bcc26fd8fd9a5cd4a79e2548a7d699db96de89844ba204f8ebb35862ce6e8ef8f45fbdd36110b3ebf2472cef28d1ede89b1a1365d9a7a9fd90cb2ffd5a6bce1c434f10eb291975aac37ec4b14386c88a5369e1d7e369fc5e60acd2e9ee5f3bf4e1dc719c87756792e67b7af6270d348ebf66c39d4674b06f61ecb4d52b8477d36d73dab44b1a5e7ce7eff4335454796769ab5767521b2d14b948958b2244b737461931b9b26395e8cd7e7a3f88b85970e42b54f62725e9a75ef86bf5cebd06878919f44af3def92c54a6453f21ff6c7c1e5e8bd262b73fd141)))
(pk 8 28 0xf737a8d3e59b762131461c695e8b10ed338a8b7a6faac4e442b3a457b10eb556eb0a4f45995648425153387459d96871af737dc75bbb55f4e9fc860fd5918ac4be0424e2aacaf28bcfeb3d9c49b4fa093c96fd42ab4eb1ae39d4d3b737cbf33c430aba9446717c72ef3dbdc4367b2c7e87e708dee7ec9a74562a142f9988c4fe8ab4fa2f609c3bf9769e4397e098a91f7b8f47eed08c5314b3bd0a862b19e2bce4de912376046c865f68d1863b629f32c154dc47f5e4f93758a6d9251dbef5f15f62ba8e1c67d681e7276a10cf11bc61c664f57df44365e83c4eab7eded04567b94484be2453e8c5f851537c67f39dbc7e1)))))
(br 159
(br 143
(pk 6 19 0x7ba8f1516712bdf4591dd8cf6e43319fc846118ce65379e67aacf7d4d389ade7ab3bb43a3516030b8ce49464c23625f8338dc895e65)
(br 136
(br 127
(pk 8 31 0x11f20ba97af53e5f91e9186f7876d786d5a1f2ea864f02fd45235f626395e18f6ed385cdf0d95e47c1dfb96e3498430dba98e4f922f56e266520a1d58843c0993f7f5887b44a4eca2d9b3ea8afb68b6db9baa6a3cb76de09c12fd7d22d8e75b1208e8a36a8a75a7f09b28c73f4cd932dcbf5aa46ba076dc68d6ab0d2e9897a1dc885f8a5ac53fa4d0987891f54fa27676466eab794b6adcf12e85d648fb44b3ab945ded0d920188f9b69b0e1feada72125bb78e0a608689c394c6d07974fd1d0f7954d76a49c46f27b8e5a17588b4a8f5b736f1d7bc3477ca5c71695f3a21cbfff)
(br 181
(pk 5 10 0x6733d2c1e4cb74219d8e19d499462fe3795e43)
(br 175
(pk 9 31 0x411d41c8d264323e1f72253eae9f797d2687533c8b110c624dad37c63da3a9cd1ef7f16e4eacf56de17e756d0ceca5bb1c62273fbbc365eb4decaf19e5f42e2517ea956406736b72f44d7ec60ff4ab273354733d52a48bf213d95a626d09d2c7f19cd89afd84ffaa24907d91823dfb75795bafde19a4bf7f31897dca005ab39b167335b44badef3290b7a67cb9de272cfaa5c4d17dca0f7f0cc85de56b9a273704ca39b2b477a67beaf194af3cd2213934def283c27596b03bbe906b42ff94415355a73d8e0f92699d4af728b7d7e8f9dfd6bb1758a08ce91213d1daa65799484ea7b2ffb84a5b96f5a41ef68e12a1f73bd8a5c751b34f7a13bfbb499ee5d33c4a2b7ed64a2ef35ff4fd655695b245d7cd3e97c2f9ac2fcb933d8d87099faeaaf98e6fbadda9d2bd0ee54883da60def2d)
(br 125
(pk 6 29 0xcd9f72ea5d33da3b4e4f0b86dde0f75894991f71ccaed18e1c51911c84d6efe5798e0dad3b4cc8d3a7b)
(br 109
(pk 8 31 0x5f5d6219df6ebb47d0d2da74585d2ecd90be6cd3465d97dc73ac6d04eeb47269d086bb66d6f5a1761d046f71cbb1b1ad0d165c83da69d5692835d4828b33875265b9586936378e5fc6b1fa756defe2f999b68edeab391944b739a5c2166c5dae7be4a2efacbf17a178b27ee22eed0ec73ea9eede9fc17d47bc9a1287722ed0ce5d8ce1289abaf8c1bf98a2f98d15a36ef2941db3619c37a73bc2699dd4299309ba65d592e5ca2fd0a1712c171c1b56898e5ded7ed20bf82bd743920d70f22d786721fb4c682032ea89fdc723ea6e4f45909baeb7b)
(pk 9 32 0x381144f57dcbb41e971d544fb92efa80ae0cd349b9f375628d68561e38d4d33458cbd20bf4637b923138dc87c6c65dfa20288fb6f6b21c879745919296ead318a305ae4f76bba569b43183da6dbc7475ae86efa535949892a226637f93c8e444d80d6d199445291f7298c00dacfb9877fa2c7a5f918cdd69fc6d411be8f0126f2e8b7c6fd8720da2466526333f84b5afffd87bffb0e66df36910babc35958bf1ee6ca48d64e28a3728ccf93ea972ff7024d994af1377a5ba484db78bf7ccfed7b5cf914a910db1dc7f710added3a078a2d3aecea7bf1c364cb721c3c5d26892e344af23ee3995fe7c4956d195c42f90e4dacdf8be830372ffa07833cb9333dbd5bbd4af79e43fbfae3599843972b3eaa2e04f66571cea69f7a04a970e1d52791f69c814e79ee4e2e39d4997e04beadeaa533c8caf19d46d510a4c567c9c4f44b75d12e4e8f45973042799d085f7f728d))))))
(br 172
(br 122
(pk 7 20 0x13898ad527792d88c75edc2e0d86ebaa9d17cdf094d65e972a43a62110daea85c57e8f2e75ff7a179daf0b6a9aef6bf7299e23697587da0b98b186bb72e4a65ea08be173199b57c7d099503db74b12a74fe0f7baea85daf7687cf775)
(pk 9 27 0x1226bf1b3389e3a250cede93589beed4e98e19eac262e317c462f603e8d779753a1d0bbb5c74f2d09c4e1c5b9ee673db131c8fb8e7c50fa609cfe877ba9b18ba37e5f3385cef2d18e98c4de2515036c5eea50693eb41a5d57e78e2f4de834febd261b14ebc27222fc22568684d2dac7786d7a9d358ce2e7be99eeeea786df225413428e55abd23eef620279316a5ab4736e34f61b7babe2506e475c0d6b1c8cd52a74f627a95d9be6313f8e1b2fa1f9cea3f849ba5bf8cba1c353e815b6e7515f3a926e5ce711de9c54d2148c22a69ce2e252613a3e3362663534e246175b44a11513ddce5435e1eb4a22a1a75128b99f44393b7aef9137aca1397ce5cf26d643bddae4c4e5eafe31473295ad6b5586e396e9e9d5243857de6b536ec917b3bdd47b463784d8d2e3d950a7bcb74ec8a228a4435fc4bd0ceb95246b546f49ada7b24dc5afa239894a32e2689c2273d34263a28f29ce1ac63bd4899189a27a3c752951ebb534ef391353a273f9ec9b088ce5f39da6a3cab3c6f45cbf89fee967b0d9d43cbb2753dda27bbd0e2507b8e34b76253522ea1f))
(br 125
(pk 7 20 0xb71fc4ce76797705caa516ed1aeb5fbb2751f1c8fe4d86ed71c3a3ff787c55ba9cb0f2243d688fe98543c778349db98e9d48b8e1b1c874ca7f76ab53c5363156b75287208d7b1bc526723)
(br 95
(pk 6 21 0x591d4c61ddee3869726f909fc4fe70be69b133096dc7547c56c90e7f23ee3aac87338e723f6e9e9657a90e79717e77d3e93626bf891f1519c975e9459e6323)
(br 113
(pk 9 34 0x26726f0ea6e2b0bf0f0d897ef85f1f3a8075a270adf7256d372e4faab54bb8bd977a8ac9a2509e9f78fe3fb5d3de747f1fd90addfc57956bd0cef2ce1a17aa43bed7a9972ff7aa8f17ecf066a58e8b12eeb22122cf874eadd8f90c756e84d1f06bdcba788442625a1ddc8f97fae7ba74be14ae41325edcee80cb9522f8742e5f86d5f19b57b5e9145a78258efcb80c307fb5ebd482f7638aa92b9e42ef59d84516632f4062fc9d902612f788fd90b97242862fb8ea5221a597509c4edc3dfaf89548b3a455e5688625ef27b8e33ad11515f6e853ba1b3a8be6659639ee5fb58ab3dc6adaaf89c3b0d93cf11c8871830efb5a0a1fec4e4396725d9e1a3386fbdc74e847c97de2536f1673c5ae23ecfb704e8621c3ae8cf0ac8fab5caa950c675bda24390ddd13d770d1399e7be5379e6e8874dd220f6bcbd9754a2cef54432aa471fdeb9e33c4382f5ab454bd45fcbb7a7a9e84f528da4d19b2fdf40275bd679e36134f5a3de774fe756bca967549b798e132fa4417d4a45af33b1)
(br 171
(pk 6 19 0x531449b7afe2a94065c8b3959742cfbd3f6b901bd45f17f65773d65c651a5dd7a2f6442cfcb0ea5fe9d)
(br 105
(pk 2 1 0xeab7)
(br 114
(pk 6 17 0xd2e61dfc5ea2fd9521d6cfb8a4271577d96b14bc42e8b0c0aca945b8eed4e8bebbd7c17d4a78eb22467e82b5365164c6f)
(br 110
(pk 7 20 0x1726b55bdb241e3b0dda6387f87f70cde23b61dc7132f9cd12a3becc88c74f1bc268eb64962f97219c3a2edd3a03f6e2662463477bdd9d894ea4cf542e1d3f90edbc669d2e50cb7177b3de13fd04fbca39de3516638de1d27a74bf04a4320d6edeb5e5d48aec3b3b43e28e750fa393c49ea53aaf)
(br 184
(pk 6 19 0x1f1de8615686b7f707c361c43c1b259d33bf8e2e56e9175523473d547f026e9be2613ad2e7d5ae1b2eb57eaf899efe9976afa993cb94ed5b8e2e42cfa3bbccdd7521c34bea4068bfd)
(pk 9 27 0x1f1d50dbaeb3dd45daab10d5e3bcef99b5dd04c72e472af877fdcf73367887d03f655fb73ddfc3287a128d9dbafdec33f43f0e82392e9deed4162af90eaf47c0fce8ab08fd7cf4df8775836dd2bab4baecb26d47d07bd3a77e19de722b58ae8ddbb964ef15e4a533d0afef6e896f545457dd8bd66ddb6e313dcc4cd3afe1bac43e096dc7d4315677b7c57e7ab53a57b0def877d0cc56eafba85f7bd5663995da1f0f7ff505025e8b21f63b5c272695e3d6ce3e593d12c38eb3a3addcb390e5c95ebb61895af55bcf21dd421b19d6b8af7f18f697c2ddd43fc710cab375d5da578ba90ef69b7ad7a19d58aac5f7686d31597f11677ed047be8663ee56bba1f4ad4b98d7c25d1d861590f7a1671eba863fbbf8feb21f87150eac46f171ff8e8b261df438a3ea439e8eaf13f85fed2c9ad7a5786e9cab918e2ceeaa42fabff46bad03bfaea4ea4c7f8b1a3befa26462fab4523556ed31caf4f21cc4df7780dfb6f44d3a6b71c2b761b0c5c7521b14868de2ce47dd54d38bf6290f93d9dd92391))))))))))))
(br 181
(pk 5 17 0x1113624b0b995253a277bd3a89a0f1b5a4a26793663)
(br 161
(br 143
(pk 6 18 0x1d427145769ef242e6780cab4303efec4da5e924d8ffc70bd0c06394137c7a6555adeb62156cfc29633a0d8bcce06a363)
(br 171
(pk 7 30 0xb725c97d7ecdb5fa454d47bf24bd5bac17f56f45f83dfa25873e8cf8371364d5243bb5bd66bf5153ea69687fe70db4aef8e2464e769d0a7258c9f2f27dce6710a577aa8d6c492d463aa11a43)
(pk 9 29 0x2f49b42c3bf6ab05ec5181b5192ad0bedcea9d413e6871a651fb165c97458505e97944f42f93bd03fdc433810f06c9179450af56b3f49665417bb8e9b188c6293d6c39378ab76fa8cea94babb289e2f98cc9e42b73aa91eb0e4b7e98446c34fa9d2b89d0eea8256d090c6f07bf822c3adeb6fd1a6114d4aec9e56fb46b390e8de9d2e89c672d0c3eba433a1d8c63ce12c3cfc1f37eeb70e8d21abed1cc45305d49e5713a7d769beeb1c8c7ddac44f1ffb46bdc2f8247cfde38ebf44829b0c62939db5f20b7cedb7adb480f2dbea6b7bed28b26cbca45d1da441d8bd17da0794b8c2f713b62b341e87919f72af89a75290ec5c8a4e8403e2b2df4491924d844a46b49089eec0781422368bf5731f5727dfd1fd0a927c459a4d9c457cec7ffd8aef11babcc731cd9fa8f35fa986fd9705fabda4bd4b8efa477a2ec92307beb5b1491f39022baf72f31b462f98fe3b215276d6c23e43afc0aa6e6272488795f1695f0f7125c2252754f90918bc50b4ba23efe2ea13a87f8b86d2b745939a48c6535a086d1f3b55c836e23e1b392dcbabea70684ab5ba297e3d6dd743dcbf46dd1d6dbcd675b361e15f6ef9bf6425ec30e1f0e2630e231703)))
(br 165
(br 113
(pk 7 19 0xcec52eeabd2dd4c1e76e4c9b289349fe3e91abf93afc39b9f137b9e4f89d1e15b3ea5d62fcc3645126ed534f08d5342ca6ddcf1344aa68d51fbd1c32fea5da48e6285bb9b70a2b0ffb3c0627)
(br 143
(pk 8 28 0x4562bb5b98522972bc42d615a968ed2ab02f3ba6b422fc2eadb155ddcb7572b7da5bd68e48b1a213f329a5760d4eab657986dcb5c70e243147e390bab68c62fe0ae287211712ed36a94067f1385c526235e37f6bafbcdf044bceb1a376dc52117f1e684ab3ad080c2e5f81421526b17f1c10a9ef6f406f993f14fe2fd561aae148d2d05c171793c72e3adcfe53435b116b73a1f2dcc32ad867795a5b5c8f8358a9a2ee7897643677b083645af57cdfbb02977c74e9fc2e5da1c9124bdda1717e17bbd0cfe33b18107da84c6d31467ff)
(br 127
(pk 8 29 0x39acf7a48adf31bda53e53e127a28d8cc9ef99e28a5d1489938aceb0561ada2d04fc3a4cbda1ca18eb628f874ef7686bf8c343b70ad5bd1c17f6a280c4d77874a55cdf1833849c620cf498f697549bd6b2b89e5ee18d62bf79792e5f98617f7f59de613bcbf7e1335d6c32f684b13a78961759eb23fde573b74c54235f5b018a4e6741cada578d568de1731c9f5645779564ffcad82354a66fd178b9aca56d13ad16bc7e3097fbc8a841ff79bf6f8e842c36e2d1876ec406d1cad89ca56f3a61ab88c07feea1f83b5ba7a7c2b8a6f916aceffd3f406e225d0a181d8d22928b3a2daf21a3044de4bd7c1ca29d5c751e38a1ef06d5932df470680e749d57097fc26b2ff27bb)
(pk 9 30 0x17a55e91371dea43c29d76811e16351e339d4390b7ef1354dbb3183b1b0ed1657a4837f323e9fef22d58c263d3c238984a4be34f99afde3954a5eadfb44f8bfdeab2f56e7f31e38632dd1c1aae1fb5b933089a17fbc61512f4caa6b7a451d318d4b86c5a671de2d04e2f08d68e5f9a46e76bb97a5308899c22ea3c92a3f8e0d2fda38e41a2fe65534aeb717d9e05f5b93289145f9b7f798c67312ba2c699eea708beb6b5d6ebb17e31017b49a18a52ee12df0d0a309b134e9943bbb1677ec846731a8f5b97905fa3f0a6d7974864c672cbf5d47f5e8678a7c483de7ed68da3146a6c905ca64325a2a0998348fd429c91b47fbd10d081aeab721a2978332bb7a5e979fc86425145678451b6193dc72e81472bb8bd89f125bcf33dbf17e4282ab37f86b605ce2b2c7ca670ebab4bd5aade9363f534225717e8ffc172984fbdbd217095c86f5451fb58213356936637e99e2d51fde2f914a487845e2b7fb474135818423bf8498c54a327))))
(br 113
(pk 0 0 0x0)
(br 173
(pk 6 19 0x4398c56c87e1469d2b98c7edee5f09d5eade9f22fc4d31a7473fb386ec464d998ef4397e97e83dee6789c5f)
(br 89
(pk 5 14 0x14b126c72633d95b19c9aac5aef09e9328c6ecea87)
(br 136
(pk 9 40 0x425952d7388bd3e2e55e297506caf5ab2243db5242e6bfb90e36dd884ce65045c22f19c9a2ad1f7b9d55aa6b3576b69089a5c4ef97cfbc3a4f71cef02a4b5d227114a9f21ccee0477a7be6ad3aa7c5d88de8c42560f1fc21aad77490edf30e8de8cca62708df7b8e33adcba3f879f57b53a0eb76b18770f79fdee42f989df02779397451cca2b1346fd23119b8e27573c4d7ec846f3e4be0ce62ad3e5d6ab497027113452be637a376bf5a45f571ae178d9756a8457f1bf2650b90f78adda2fa741e7f71ce465131cb184dac14c38769243b29c4b9198bdf346e111a6c1e1d358ac2e5d3fa74ea632d13b438469df08acd60f7b085c7e109c3948ce7517d9e15a47cfeeb5d90f7709bb4e335b7bdf30e9afa4bbab93dc72e8de8c87e117c87620bbd90a74c6712fc621719f47)
(br 187
(pk 8 23 0x5f5b56893dbc24937d3e7ffc88ca3aace1655d88c86275dd76399fc2fd1d2e515b8cec6118d8ce3f3bedcb40db1a8f2b867adadcfe52cf125a391f5bb5ed708d6dd4ad93b5dc4ef77be28e21fe509afd5b290d8af64aced2f805147bcc4a694d914b295a5e7bb88af52a5c63a4289c45f678463ab3f98caed747c51caf2fe3cb79e78badc098b5efca1a31583e1c29206c98c84f729cf49535774fb8127677d599e971cca25f9770bbf6ad95b6296fd)
(br 183
(pk 2 1 0x1bd2fe1)
(br 172
(pk 7 28 0x6f4dedf45a439645cbd7713b8bdcc756b482e5963970c351871385d9e21ab90ead89d7a3be1dda97219c84fa39fb4ed9a0dcfac7c7aab3fc387ac7cb97f148af4cad1df321ce487b721d75c75d8adef2d05fdc3af7bdbf60be68ce575217a5c9518adfa6b)
(pk 9 34 0x317f32c26c7ae0d45862548aee55cf964fe1c05112793bef7ccef4fb5dda6de78be6113dab8be7696b471c2a221fbc961bd0cd6268fd8ab442561afe1cbd46bb944f6750d15bbe8b18b4465791f71dc2234236f3e4af0e59ad1695bc08b93f1477a75ad862a2d29d702277962698c59d227bd1c10e1cae1135b87bd488c844aa958fa747af7c562d569ac96113a95d365ecd175486592e7b5227519c5a4efbcafa1136f677a78bd26b4766939aed7e312716aeef993b4f9ec9fee2f5ee2f2d543867d27f62215788ff61677525813c89d55b6286311135ffe410c733e28fd55a7b3f979bdc7a5e8ac2227cb17d2e21cd14b58b8877e61d4a9a712bc9e31421d1bdee655590eaee04f6e3bb51ab608fc3a9a57adcf67146e39bd42ed1597b96277fb21d8d2ecd0d7659c7bc970eed276424d85cf66313888be2d35b84fe7216b5d5ab71ae4ec5a8c22a5c09ec112f6b643ddd3e4b11e7608d341171358be97668a49d9f97efd0a25e21958e4ada14e98da5c217ddb2cfe2fa5deecf))))))))))))))
(br 114
(br 123
(pk 8 30 0x694399a5cb12a7cdf71c2fb28db38f7698db3c1df4d56368743aabbe706050720cdf4e785c7a4f2051a0ab8f2678eea60ae4a37ca179581ffa639fa2501259641f5886f694560f42b95c726fd0159e0299827a572bbfdc54e5151a15d1a7c1e00d93dd9e1a2a69fea9c27efa53e9454d346f602ac93e8c1e1a4f77b4a5e299cba6622f0d3a2d1d6e47adfb1edc4f91b8ef22f0c6154d23b2bb8a97dd308ddea75f0acf485fd2c80b95d455bab94aeed316bd641dd0a36537f98e1a8c9e1df2cbbae8e8cf8a64602299283656285d6211fbdb83d56558d0b8347d1891d93d803de72b588ca27917be6ae3387)
(br 103
(pk 9 33 0x738eb0db98ecd33ce774564db77efc67aa9a39eb4e3bbf219d5b8eed36c4a36f696137e666967a447776aadc71d8b3cf962df9c1c4f5709fe9662837a992c1e11294281d4d7eb2d3eef2b8cdd41d4627f49ac7acd410c2c76d3a8bca11955a77e8a566aad3e4ccf6339d962e6519eb980314c5fa0719f966b3ecb2a45613cd004947a31ce547b6008f1f76bbf5a5ca8a57bb3f35600b885c008e801bef39195ca4d6630f8736cea2a27e1519950f772c978c59637bdcf6575ddda3b98e53954f915574b28c578a1755b8e65d28710893607769adfe8b42e944c967943aac5612d88b9a552e3829d2c832923d2a5eeecd114a73baec94d753174a737a8c40932a84e5cbbefc77a7d587a65792ef8fb61e9a50f824fa3090a9ed7dba3c05d25dcbd4529ae679489adbd7e98b344a4b299f151ac858a3e2550eec2ed0f214c23a1ddc43bcfa1df6cab2b1e2c714c4f2c5d0e6ecc0b4b7e2aab4f10b1596dbef1ae1f0e0961e4f4ba09dcbb8571c63d590555a5e4d71571ddeed65fe846df9dcd725a5fbd041d3d439d5da9f14f8f640403d5b7e45bb690e85e74b2465e5f)
(br 161
(pk 5 15 0x9c5cb0d7cf454d26173ba394e97aab71c6667836774724be7)
(br 99
(pk 8 27 0x34984e2650ea0815ae3e74a7b1bc29039d6c8e67d9ed0e7112b134a59d25d2f89e2ee390e1893695bd0b97dfb7faee528c466613cd21dc52e6b54a2b25b9ce629257fbb5047ecd6ce53184074c63fa7b8de15aeecd39c9b4f4a76f2aa0ab827a5690ba1c8d9e299d3f63e5dbc0a51ea4ca2fc28268cca6de7b51e553aa4437ffb35a6d2fd3ec66f728a1dce67b1964628d3e7b7f936d337d047e8733c71252f11b9d2e3698cbeb589cbd45668fce2531288f4ddaf729411030efd692d09e1745b11fbb22d526799d8bfa513daf38e27b113f4d9a752943a981c2e4c169cc2e3d233a85a6f35896c5050f770a59e4a33d54d30eeb76de49b9e89ea8f59dafa5cb346baed4dd4f7d78c44c7d189bc2faaaad4d71c8da561db)
(pk 9 41 0x412794c4c26ba072e49ec27a2a68c27a31256bc6369bab4e65150ee36bbed837ae538269eb23d53454ca4b9136ce3a52dc9fda5dc52ccf81bdb5518eac5d3b61c5c6255450baee6327a322b2ff42931aee25db2eaac720f7e8fc4e9f6bb3cd72ece90fa5c7188d725d3c983737cc734d5568ed8c67a6106e2a7d566df1c620e27e9496cb18748179cbb31b5ed3768a6dd569d7cc8cca7533169ce0ef6469a9b09f27069714c134eea9074e69959f542fa59e46de99d40e2b658e4a70134c8eee35d1cfb155adae39a65a0365a9f7fddd965dc9ee0c0eb21d994b3da53aacc48cab752dd8e34d897ced2a8b985c7d28cb29f4a6dadd553ef755a45c76339c0f592d31129addabb94c5d874ec50962b34cd1d8dd10eca6b4c5dc776e9402254394c8d9e0dadc02ab03cb48c625f319519ea6b4d14c413a0f38143b6477188bacf87d2f64f93fced371d5c6322cb5a65e85)))))
(br 102
(br 186
(br 124
(pk 7 24 0x23ad8cdca1d9f353794995bf726c268c2bad36f7a529d8bb1636f4c7e829f2597aa62762f1d09df2fe82768f4d3efe3fe909b0a2765946358b3556678db537dcf74633116cf1ad30e06f2bf4b4637b)
(pk 9 31 0x1f41e053eb3504f26333c87259ad484bd32613d73ddee4d34ecf7b69ee6f3f9ecef198d1443e3bc6d3d90dae0fc3d3428a983eab1353a7b6699e576cef2f4f99d959da656d9c21a0c3b7d52b38ea92c479623853bc5685154e93e87cf65e2367a0419dd826efdb4295bddca5a28973db359cda7cc5a7ce21c7609b1779ed0ab683e67bdc34ac83cb5b0394eccf02a0c29cf3e2677969fcf6f7318aa1f49a61ce369a33cc2d7e9dbb2b9fa637867ee1f8995155fb5d9ddd9f779d89dffa55bdd0c3cd8ccc2fe5d90469ed3e832b0ad942b5b010a6956cd2a0dca22663ce7f19f0a419a74cae6317bddde4ecac7a0f9b65a46e5551ece71a5e9acc2637fbdc52309cea4046f1fd7607b3c690fde60de51fe14260ddb2d0699ec61b86967c398577cf67f15462dcb9ccedfde0d88db87310f88cbcd373ab81f7fa18e7004af4dfe97088de4d8cf851a4069a43145a67a00953bcb4ae169a64d19058c261f19e5f646991b1439649aaeb67395667ab59a7c64186e7b2bbbc8cf74310c3e3de9b2d54bf01b26820db0bf4f72d4e9a6ae13d26db3c26037600f38268562462f33c035b2b7fe18a76c7c7))
(br 198
(br 159
(pk 9 31 0x595229273c80577d30e87d2ec66c5ae316ba19058cd34ecf67f0ccde19b79b1a7dd312ce199898e2c59f73189b346f3ff6976545db4d2c8656c59ff9ce7778683482ffbcdaa8316168eef6bdd9ecaaea1535d34a69af761f09955bd33c1f779de6f76969ae0ef0e3d2598aeec9ea87d1ff4721cb3a2caa33631ec9ec67aaa2f9c25bfaa1f456bb8eef0682afab3bbc63aaaadf722b75f8d927bab72c2139ce027399ee51bc4e634396bbc5dfe5465925c8d4472e73f804aa631bc5ba612d745a1a469709baef83eb2afaeed7bb0dc77eb8f446362a865f8ba7bdd9be7f31c8c3b5b5561558f7a741a265a7b10d04caab3db18347f605de62b21de6de5a1d31c68ff1abe7c6d3268be739ca43f8f4ce7a698ca22aa191d6bb53c2789dbab11671df1c974275d87584022d3d99eef3bf9ddbc70740ddee4ec365509cfe6f1723aff4be9994138bf1dd7745a1589989dce90e6d1fce47f71076c612d746ada4f559a6cf21cb42d7b0b69aa7)
(br 155
(pk 8 28 0xc4ad9dbf83c82be87aa41e267062a34835a779470a8ef38146bf61f71fdc461ff12c7fb2a70a70db17b8f48d76ad38bfd0cf768ea773a6e48dae1d62337dd3e30eddeb6aad76717fd7c06751d5af7428fdfda434f8c3b539dc233369ed14e235229d22ca9ef6f453d7c3ce97882ffbd0cf7823dd0c66c43ca19341a4e1c6986e46851f8ff56f77799eaa0e5eed1d8aac7a2aa3d05fe710d9d21c7f9559028def7359586634adef4ebb43f53bd8a74f886fe6115aeccf27954f68303353bddfc6f20d5663876714e9ec9eff09bb0ccf5dbbcefd3c71e4b2542285359c4a3cfdfe0f3d9199eb686aadcf5b)
(pk 8 35 0x3ae19d4f553a7c49ea6874a4865d276ff1d67c34260f5dd169f167219486a9c564ed588eda07f4c28261f551e820e16b646d24ec9e392e94e5a3ae68592b93b4b4fae3986159a0f7fa2c268eec2ec2b18037e5591a1d1f9698dc713302ad2bbb486cf04f13d564d86c4c72a55a551a699f395e439a68b235fd7d6789a9d38b8e1382ffe72edce523933c9c3f218eb5bf7026dc7b44e268fd89ac7229d541ed272a917e9d5da098c14fee8cb5ce67bfc57a619e17fa6623f0ddda1d90d64220f15c39ec03e3b0697ee3c28438562697513b34cf0b79c85ad8cf8741ef15)))
(br 118
(pk 8 26 0x3ad29dfce2f6d50dd2a755a272b93b34ac44d8b39cc73b04d63ee076c3d2aea9948f89cdf18a76c67fc3867edbf887d3295dce713362a0df4c4ec3e694cf85690c31ec5e941f134f8b3b6f44e3f7a5ef43b4cbdae562fc694bf20447c5b9c313b66c764f2775cae316336c618efbc8f974ae651349fee17e0e31d9e337ce37a4d4d32c38530ad28d39cc44d43bbcae072791f8b2b09fa53d4b0bf4673f1d5f)
(pk 9 31 0xa48f847f4a694af166958984839f769f193f5b34a860d752760f87ac62966804a3b63098e40a5d861d13aacec3e9cfae6faa390cfaaed20d0e0f98cef87d97d26613f98e28fce26b34c6738e8de8707dee5b7b4b43ed7436db2767c60fbb486a698cea097ce0fb3b9f31edb0a22f4a62ad8045d3d53867e942d0ecfa1cc4bce7276ff2a7b83a19332b675348fb9c4eff4b9c59bb637861e7d28a9f67939c96fe571895ba5ad8ef25a9bab61b86db39670150e2793ed0cced7f3299ea72b4f25e29417f89c7e1b23e791876743bdc545ef612f9cb426d2b1826c4554ddafcc27f297b99e2d4ef4c0d33be7291d6b4047a09e997e312a1ea79f1802a70069a6537a862d318bc9d83fa426795d51e9740e7c44d6ce17c3936bf5b53a827c4ca40aea875b38766780b480ee8f4e1fbcf6fbae71ce3b4f21d842f73f1c5396856c9a1dfe789dc4b538bccf77bee95dae7fb08ffa5d41e49bf4a41e87d32eb356d69219fcf62d33fb4d2678bc972d34ad28cca26ad8d14e5d1688ff3c582058ab38bccf3dbb4a716e9959f4a8b27b8e831d4788bd4e31d2985166f90dae397fa7617ee387c29f4a695c72d63cb))))
(br 163
(pk 8 33 0x1685aea4ecaed31c9db9665a317385648f86cae0f9be9e3ac5115d48f3b1a6204a76bc7fe39c74fb2230fe586ce3ddcbbd7cbbb1db685623bddb96bba185a1feada62d23e4f17c867c52d5f51eef4fa7112e2f38769545f2cdfddc42a1955af16a78666ff39dbc7316306e45ad7e62a3c4bd3591c72d3eb5e560b956aa713858c7262d32ef5b1df3b68f0b2553cb8e1a8d77cb56cc4ee4cf009728b72b5d2f4d57ccbe71d4ab0f9682e2d45abed33a9bea70e22ad58b958df7698a8f0adca5c83cc2bb9c4c74d5fcec76e598516af98a9ae3bea8ea6314e384de5fb255faef8f61ed34297a2cec7d9777289f1204fe24ec3728bf38ac813b7ce3a6562e629773194565962b7781da65a13b1172c81e27560ddbf57c1f4535988b5752ce69f18112c3c7317e7aacebb)
(br 96
(br 190
(pk 7 30 0x56ecb8e1f287b2d78ad4dce25d1a77f7081f8e71fbc41f1f0d4e2fa37b79810ee73107a77bbbd5b15ba2386c869c8ba3bb5e8f847c27f4f106619f0138fa42e29d5d3a2b6c794576f801e1550fe364c24f1c84ec514fb4667a74aa9f1f8be0f2f05c3e2a83e864396964c58d77)
(pk 9 33 0x23072f2ad1f94e829f63ed7ad9c74f3a30a7c4a5a71c5b39395b1a2f9edeea6ef17b48a9c72c8774ecc6d2910a73bc28a8bea671cbc6317d05ee7f7798a791fe120432b195863837a6a627677077537b1cc792bb6276df0e8d91dd02bf7626f8e6b699e5d55a9a03d18ddb3095d4cbb969667c1f1c502d30e5b927b847c4638d0f277333583ce8906c36b92cc3f76271d0e6b258a8d5b4f9bab2ea9c53e935c3627e121c974dcc24f21cc7678b72d1d8ed79754dd56e12b0c277ef1a65113f5e9f71dbd62c30d1e5adde139fd8fa2eb4965d33d5607677e132d6d4cdf23e0271d4d6bd561b232f4c24edb69d33cba31f72b8de52d263169bfca72acabe2f7792c8f80146217850e271fb9456a61709ddfa496c4c6439693b774fc5274e2f71fa142ee3aee778a68a7f06a7c2bf4362f277c2e5551de0ad3e143e2f6998ccf1dd0eb22148d55653b21fdc635703f140ff298602ad91f43))
(br 186
(pk 8 30 0xfc8d3876912c5f9dc5ae1ab6fc1e9d079469fe18515eec3aa07cacab63155ec31956ad0aada76438ec14cee52c33a20dc0e2a0f0ed3a2f90da4f62d70a16acc6a721c1861c861742a75fe2d3d93b19956ad8f6c47d76533da75a5860dd5b0ec5fb7e02821b36f03b4bee96d8707945145e572764635dd12fcb6b6c3f7661b19a3aa9c3f96fc87e53954e00d6c68692b48a7da6f26df782fd7adb06cf8a83c2bd335df19b686172059e7b3f95d14aafc86da0a1da3a584516e16bc3ebfbbc0ebb2b977cab535dae60f67976369f0051f09c2b7c36eeeaf941719886aaa711fadf398819f08025f319df8e0d1553b738c7f8e4ec87b66da9ce7ad9c7477719e4ed5bcb59)
(pk 8 30 0x13c53a91caea954f22a953de774c877b218de0fa9a577090e439c286520ff7a334c1f319590fa45e07f95bf1d5b6637ea28e4bad2574292cdb8519a0b7e638be7107cf11e675eeea25d4a341a5537f8471e1577ef1508761db3d0b42ddb43959c74f03e6df7a18a477a7934e9ac866f896544f51e2bd35b66fabe2a9d1443d9fce2f0a72928a08b47bb67127bf4ae431bcf257f84569d358ab95a45fa6298f739ed8683e0f7bab09b8472d26f86a1515de432ac3e577298a760efa623619fdee7445e6f9edde0f1eaee5769834e4861795d5b9c9e55f08a98d6c871d6b64b1583dca4f694e8be557383f962e01))))))))))),
(br 161
(br 127
(br 160
(pk 8 27 0x45bed0a347328a5cba1c436aed21f1717f1fe5c5c2ce055324a2c373f5e27be2ffd493a64cfdbb848bc6602c28babd6c367bffa3bed3198aeba2bef43bf5298fb746ebf6ee9f45f8a21fd37244827d45e226986c39042ebd188c6b62595bfd1adea1d162f4bfcc4e78b8984fdf0997e7ca2d77438bf4a0bbe890a4c9b1a5176f45e12bbb88222fd7a970f0ae85262f0ed2426360e6f8c5f68f56d2ebb83dbd3f1a194691eb682fcffd426249ccbd3f9545d77d287e62df06c39eba4c9ea0283b5a23f7d1f5198caa579e39a9a7d84dc45cdd5cd3e84f7a17f2e38c5aee5e8bdf36a16883415a38da3d71f78933f11e0f17aeedebc82e8b8d43b4ad20f39)
(pk 9 33 0x98e63be2f42ae6ceca6322fcf20fb170cb5345f67266905c9c58868ff1df3a3ccb0d389bafd179acbbe785e8bddcd21723eb91e516c09a6b384f5e3926a69ea9726b7e4bd17e8719b5dfaf99753eb7abbae6793ef4c0d5d3179e9f5bd13edb501a3c726d3659c78b134fb6f53e97a791cca6f3c7f2ec7def845567aa9a1e2bb67bb0ae6d1460869a83e95eb9b5e5d2e516c7c64de26936d703c6f4f1c80bd7d7326cede793c7219bb81f6d2bcaa9763e2f6bd0d0fa50b935a5dc7d292f5b6d8de62d21a28a58fdfa24658be868b9f2fd1bc44cb7d8a38c76a13d4af9d1e3935a1c4b0d54a1fbf90c57ad8d65f5c60dad90d0f4d157c7219c98fa889b0dc3b8fff5af260c7ad8de2e545fa5d11694ba1d733589044bbbf44cfa5346f4139b1995b12a94d759ce389dfa736330450e24fbde9479049de40d12be9f627760cd95b0d9e6e39e59db155b48cb5c99a4370e3e58bf2997265a7b5c998e977ebe67e7ebed0eee789ba625832bb37931cbe612289397a43db1055ce38d095da1f4a3897c9))
(pk 9 33 0x3b5255cba713ec3b7cdae326b42bd468222516174fa0321f4a0baf5fa0d2f1ea343c030506d898c2f04c96f7dbd29b2c4d4ebf4f25171d765d84a748f17836c4aa35a7259e0e5661e46979f6479c5053ebd40663028985cd6ca05cdd5f4aa57aacf966b9f4a2fa62656bad11cb9c4df302a74c731a1da518d364b5e57bcf67b4a7d7abf8b97aa4975a501b50bdce69b59383e40b664c331fd66a6a0be6341677f694d47719caa2eb684d4c827ed7896551211e822940a36ada3ba9b7d2eb9cfd9d0986d4787697138c89a67967a5535bd0a6a23bb5e1d89cf4559d4d091c98e36873c7f3f3e5bd6978ec47ef1c657d702cb24712f07bcf6980eb61887f621717e650ea778e31553e413f33517d6c62cf2bc0324f3e91bc6bed1ac398d0c11e5d9fd4472d353649953a553195e43db))
(br 105
(pk 8 32 0x48559ebb71c267b5d20aac9018beb3278e624e26aafb67768c82c12b2f60b766557695c775992092f8674785fa68af036585f15f075e090bf66e88a95a4f70aefc711fbb0ed7b872be5f25f344c657721f7e575d02ef609ad05d28678c78738a8f3cb5ebb71c0a2fcaf59f0b286a73c95995e33cb6ed1a0317c6c13ea5a26f07aa4b47678b62fc641e4082cd57759c38d2f249f753dd7a492d29e4d3c24e43)
(br 182
(br 63
(pk 9 28 0xfabbb4f607d5b34a33cbe3743e2f132eb1d703e63662b8ddd77cc36678be74ad9028617d575a57863af76130eb4f8e03fafc21c73db5408af386a47e90555f55eb89a9b8767f7699ee769458d1d66bae34bae16268b190bb9cdec96959c38d4afb8fd6f3dae0ba78d50d56578eebb0bcaf75c381fce07f6c23fb459d29a5db42979b3d88f1a0bfbe17acccb4da5e78cdea1115e142516030eccaad9fc8f17a1c16e12b61ba50f247ed9a6c857928b0966bfd0a2f568cd64060b2e9fda570a1cbe38b4acb6b8e36425a4d5a656ed87a124fff2ec9ed27703c11f5b2f6db4ac43e11e5d37e2f6f435aef155bcf6955b3339e11e7e93cff030787c2787e1cd286c73760143f3a5dabc78d69a501f685e64f607bf831ad819503e0b56dfa33c2e72b61f764f2f5d28d1ba1a9223dfa03152bf6c3903c8fd36ac10730bab41e7b668afa4d422de944647a13250e85007a4bf0f5fcd22f6790f6412542fd284da515db2be17c915098bcbf0bec87c92691dde791e2a31dbe727)
(br 70
(pk 9 29 0x558bf38dd6ddad7aac62775d89e67f1cd2db45771c2f2693834c7e6458ece3a18c44e5755920be8e55f59fed1c35169d7399154976b8864e0359adbcff7c2a43350b99e16415aaca596ba4c38d28d00c5c4e0df7d66812cc67951725e6b3f0cf08abb62f893cfa44b9344647ab99026b289ffa53d425a456972980cf257a4aec9d0a05b4dfe3f2afd0ef83d2457f9e851394d73d71bdb5455a55c84e4c85299725e1b3ebb557ca612138b9acaf4b9e797d905ca212fd4bbf6bb4280c0f5c902f3c5eb2e2156482d76b2d2fbe3889a2f7c0f931605c0c1a160d970285740933f81ffa11694c1d987c32aceaf9a45c73b52093d327b8eab1a5a86aadc70b29907df095d8f40db52fd1697016c482aeab5d9a53caa1cf5e2b83e07dfc6c2664178717d9806d9dacf3c5faac7a1226b24e1305faa8eefdc10d33c240ffe859e1c2ee9ed8abfe28f68255b7fbb45c260f7f84d98cfbb25db716136b248f)
(pk 9 30 0x4c547e0a393d3a6219c8ce8b092782d6455f37e89d2aba20bfdfa5de3956b67f2c8d1ac287c856b9748692ae02ca88f0de2bfe7f668fc35ec1a1323d9e598655cba679fc5524be2786c39ac65cb9e456e483fae82b6f09fa07c8f1f99654ae22249a59e34862f84c3e112e979ae0aebbdf1787ba517e344cd9c0fa16d5731e9adfeed17ecb136bc8f39c5c3bbcf19b677e8c9ed5f6bcd4c1d983523c983c7ed28284c479dd0afbafc87d7b7906321cefc0aafb15d95636691a6573827a61c0b6965cba137f2bc5608d2870b91e4e59138bfad8c46a4da539b2b65eab6bdda57b4a1d0ce3816d28bc7ad363e2fd8877d27bfae0b8d2cce62759092c950b9dd52eb4a5c9c44f8e2cfaf34a0f6ce2ad78440615f67b31660ce7ab40f09511465dc75ccb37119b852cc14b24e25d446f172bfcf02c5e275917e851f94dd0fe790dfe6cecd9902c6585bfc8606ad6bbf48105c99e7c29de76423cbc64736264ed2b50ff585549374924c810f85f7b2bc92861379e0355bdf092fceb4b91e55a095eed8763e2ea4b858f99b0dad53d99e55ce35622bf4a27db)))
(br 189
(br 70
(pk 8 30 0x49d2f57e83d2ed7199fc06492d844e3e9576320b3ebf71d4d537078b3b9ce3e946dae3f8976aed17243fd256fd456ecda8d2ec6923d5c9c1381bce73255b2af4ad1dd628858d4c8b6cf2b466ab7e4f138f5b3f95b328603c8f5d39f6c335d808330ccc9e54d6bc0651ed3c73f138665b167059f2d2aec8e173b31ebd4fc1e27047b3ff2c8f59e35a9ab3923fa4e940633c924780504af4597423c5da4484b591b7669447db1fc678037612fd1a03ed8700be95991e12d7573f9a4cdf932a5c5b33c16db0095b19fa46876d2aa8ad8de36a6dea3d2de491b2e9024b0189c86d28b6db10c04472a497aa1c062a552e9cecf05aedb632738097c6948ebb3c8de826ab31573b8e5de9e1)
(pk 9 35 0x21f48d27209d5dce788760369b5ed46919c37b323c64bb11e37e33e923ed4167f037b33499a084ccfe755876123411ee77f3495c362db9c87b309411a793cc3323e2715c8fc70873c6ce96bd7d63e1d9fdceaf86df93e4a2b37b0fe7ce92ae1c3a59bd97c0133c1e271a91d74260f0d2471345f87ff0b80c6a4e17c4ee3bd9a44872035a0474b2de4d9ac4e6f8b633306579c866f10182c3b3782fe969aadf971c6f19e2635277e5560b57094308fb63d951a8682c2766fcb5e7b6591f5f5ce5156d6c871fb06c3bcf17d9e71f6da63d3c8d5fc551211e2f84db6b0ff23c39165f9f42e43fa924bf2bacc679fa0826eed56123d67acd5a5e9acae7151ed3697ab6cf2822f931bd0f667226efab44ede9f422736269f6356a8793ff53067181a4cf1fd9c5b6ad7e97a69d319ef65997d478cc2f868cc67e93885ffd19f3e85c22f5239748f21c0c1fd9aeccf0919caaad3c9ac0487431506cb33b4a3c3f0da5ddad74d9354707f7ca6cb7957fc900ada342633dff845bc8e385feb4ad11ef63390eb6ca2e864af5df38de0d573db6c06136cc55c710e0a9ba5))
(br 127
(pk 9 35 0xfcd4477f92c7a5d1389844564b0d23ed35d944725e17a8f69ff8c9fead944f211138992f5ccec8e13b4c14391ae066ce4c56576a17fcdaf367bb1395e7e17fbecb2d556c7f4d0f5e7b2c3c27bd4bd90af64470d7cc73676b996cd2596597e3e1f953ff6c030980cbf5d8ae9419a9b80c9eb2f7daf16cbc544826b56c836cedfaace37d02bbe39b52c9ab1fcb137a56d94dc4b7e2a2ceb909b2a574bbf4f223dc0844ad93b6c51f3ce391c4d8476a0657857fcd28bfab1e21bd23557d2e3327a1d8fa8f2bd57a6133493bdf15aadf32bcfd96350774b4d34a5b12c483c5c2e8d1b3d7ccadff1da62e9918874ca338c8de1b5b16c47cee71e9a56dfc2f56d3cf9b3b9d0c91ccee1c6a238064b5d5707d1216c59da6677b39a85c54af09d216023d2d4d69c48d313021f4f2d9d5f1bf2d8587a360df7c0b2b04d5f4a092f18f96ffcaf8b665af1c436775d856afb1f0daacce090583c65a51eabed7bdfe383e82c96fd71da63baed5f0d96705cae0b0fe5dfab988e2f7fb5136797e95e2b558ee63e5b71c249616d6a80c813b79b792dbf694772eab85b3d05aecbfb3)
(pk 8 31 0x1440256c2c4e5447817e7ec4e46ad628e5a7419c8f33d5c5340a4371c54e31395b7f6a017cc5f42845ef83c2498655b6ba5df317cfe2a172395e6979a3d4d15ada69bb16c966979eadae4d6fc91f17eff7bec7c7a0b088041eab2bc2469fe02ec4e4346417ec7def91ea68b617e9bbf2bb26fd078ae6b123d3f18951580df31e44eb623d981e56c6fc450daf695db2c430fb20b598e49b16c4e6511c5f2f0c41e678e52e05358aa18655b238c405da11cceb35d86ae85fdb0bfa50478be710885c8e2608ebb1aabff7e9a5acd24e534fcab32825db111f352f1aed977a5068bc1e275d0fccf1ebf80da60bc68987))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2.result
