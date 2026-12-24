import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2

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

private def cellTable : Nat := 0x10005380067a007fe0016c7f9fd8001cc00224fdbf5000663f2fc40027a000fa7d9f53eefa1fc7ce001490008580018c003b6001ef00012800829ec7ae001fa7a9e93daf41ee79cf7bcc7c1e58003c9e478cf8bc5000b7800509e077cf0bbc7c9dd8002e4000f2001bb00024800779d875cecbac769d58004e1d474cedba50005480070c002c8e7b9d0005839ae61d072ce8b95000be8007d4003f8e3b8d000ee38ae24000b0e1b8500067382e0400114dfb7c721bd80036c00300ddb746f1b9392dc1dc6de0014f000cc800249b46ccdab65000bc80014c000a2002010001035ad6400054d5b546b9a935ed44000c20004f0000180085c004520021a689a1346d01a467e0002e6799d8007a99c66cd2b346999934ecc4001b0cbb2c6c195362ca400322000f8649918006299063e000dd000d68006518c62cc6b1463989326c44001aa000be619858005ec001e20003d00032302c01825fe001ce5f97d306be400138bdaf4611798004c40036a0006e5d9752eeba400336000f45c9712e6b840030e000910004180071c00406000265a96980084c00024b3acd000068000116458cb2ac5001072c2b016857e001f1000202baae15e56e001c4569592d6ac16c55cb6aac5b9552deaa17854cc3aa46d951800514002cca7a9d000c180048c000e0a5a94531498005014851ca6a8d0008c8002014450e0017e509418005d9404fca2a7d0004a8003213c4ee000ca4e939800224002209ba6d0009780012c0004600011001102629840003497a5c4c92d8007e12c4ac99a544d1298001792849e000ec4992526a9213848e000b7000738003092047c90a3c4891d27a8e40013200067000e02328c11a45e000e0459158002f40030889a244511180027c0017487a1d0009d8001590c42e001cd000f28000c90841c84a0c429058006a90440e0014a4090121a801103fe001b1000e41fa7e4003407d9f5000b91f27c40031e0015a3d8f51ee7a40012e000b23c8f18004dc0006e001e03b8ed8007b0ec3ae0011e3a8e91de74400188739cc3c0e51e6720fe38c8d9c4540e18006cc000f46f9bd0003e8007fc0040e0021f0000b1b26c4004286b9ac368d51b66a4001d4699a5000231a26840036c6799c370cd1ba6640011e000e2328c91966440016a001d3000f118a6240009a0002d00014182604000705f97c308bd1865e0c62ee001702e8b9800560b82dc6396d000ae80034c00148599642d0b1800534002d05795c2c0ad16a564000fe001d70001f80084400012002250010e14a5240045851944298a1800830a027c5393d000f913a4e0a826c54935000f48001d09825c4c92c2a8958006989424e0015e248918001b40010c4791d000c911a464002a445914240898002ac00346001d0218858003b88420c43905000b1102404002ae001250008b80072c004120001c1e87980003c00456002261d87580005400000398e41d0710ee380781be002041b86d0f6364003b0358d41f0690fa34400372001bc198650ce3207e18c3f8c4220611563040011a001881785d8002b4003382d8b4170598006a4000ec2b8ad000510aa2a4000aa000350001d0a2284003cc2789d0002209a2605212e000e50007f0922404a11e00146118450a62205810e0010d000740822040032e001340f83d07e1e40010a000a00e839800344000d01b86d0009f06a1a0380cc1d86410831800634003481785d0006005a1640015e001740a8290561440018e001d500018800864000141184500003042104000300f83c0901d8007dc0003c0d834070198001081805c1282d000358005801404c0a8250004d0220802603e0016b000df800174000b405814030098006b80801c0680c0380504e0203000c2f80438001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x220000500040000000000000000000000000000, 0x596d8a09000000000000000000000000000000) ∧
    ClosedState 279 (0x220000500000000000000000000000000000000, 0x59648a09040000000000000000000000000000) ∧
    ClosedState 279 (0x1020080508000000000000000000000000000000, 0x259648a00000000000000000000000000000000) :=
⟨(br 140
(br 156
(br 155
(pk 9 37 0x1dff7168b0aca62151b9dff05b69139892ce993195b7494ece79ecbf6a0dcf7051eecfb6e67d9964366ac651b3f95af95c721aa3282dafbff460da539b853de99d9f585052dd4b955bb1573cf7adee739a0c58db1ec94154682572cb9ce6d7c6e54260959f402b316e7b9dff1ac59c4b282d7def142ae79728217219c5a722d2a5d774f52ca719cdf68a636d4f93f2c65df00461bd6ca1b88b7c171b7b59f45b45f991ebf3f504410b32b9cb2e522e59c633eec2d4b0dd5d3ed7ccc362a7a0cfbf163d6be5b45cf6df88bbd5e6be99d2e67952df51c5accd4bf8245cb12ecf59a2e21352fe0a9916661110f7c6616418a00b3e904ca5702ce48f414052a8cc371beb8c9f719aa1014aed94df90df76e7b8da7da72daee973d90c720bb5f31e128e7a13a214d84ff8b33b94b249b9c67d0ad2e9f51d0edd96e3c8fbd0459f4fef5c6e29b6965cae70139886172fa533f48f23399262733a64dcaea9c6e716be4374918edc8b8b8e34bf420dd5c8b8292e360b9c4aeb26159a8ad1849635f9debd2fcae66356d32917667debe3d3b)
(br 179
(pk 8 33 0xcd054633224a2b99b85671866fd18ff4e20ec8ddc1c63cdd911917d40bdeb31d3ce43edd8a31cfd8cd668bdba28b923ee0ac2b72cbcfd5dd3261f4538965411cbcb9c3b732f5bf1058a459773761765bb7f4ea967eb021f20fdbdcdfe78f7feb3c16734ba28e46882cfb436cdb9ba8d2d326ec96539b021f779c5ceb36d17745c97cf56fdae4cf71a64d6eebc13c868cd1472f7a23df3d2e53218e4cfa594fd1cc7d97a1d771d88da7739efb505a84405b3ea29b74d5b6c7d05cf06d2847dd9e544a36e322b984572aa257e9050c4a7622de8e769d7231abde5c45c739e532b41414403be5cc865622028a9d2edac4cf5eb7e1262e009cbe3415813fcc3d77b801d5e5065e815de6219f4fa9ba34143bdcff7780a3fdc79ef93dd7bb7ec15854e5b724a62cae3d)
(br 160
(pk 5 19 0x7d3c2fb5174f96c7affb3eaccda6c22bf119676e19f76bcb5388ccaefb)
(br 194
(pk 5 16 0x18bbc722d414ab26195b6c597e971486234bb7613)
(br 119
(pk 7 14 0x679de2bafd8916082edf098d48c6b551ce62552d4517f6730418aaeb3114596cd46bf4fb3bce7ee1f8e4ae527cc573c0b6a23725cc5d3e19ee65a6ebaa155fbe4c3f61ccab7cc6f9ed67d)
(br 113
(pk 0 0 0x0)
(br 183
(pk 2 1 0x6e3dbf)
(br 83
(pk 6 19 0x3dcdb2b6eda739e606b573955463e0ab3e9c893be6303bd9f42f3cd66dcf142bf67dcb9d78286e0915bf8b0aa18d47e5b)
(pk 9 34 0x6b0dca964c5666d8a6fd6e0c52e782b23f9b3e8fddee7569adf227599058ad95520ac8ce6117daee7a7bb2b37789d24165467ab517f719f4a60b2a67f654423beb308eeefa1ee55298cc9a5c013908863ee14fca110aa8d9f5ca6fef4fd51014b9fe168f3be7233ec145682ca88d29b69c8a1f8a8cfa92d3801f7a2dfda7b954e559dea2e0b35a5cceda391b1a3afdea38245d66971cb76d38686defb4f312b19de250dfb98db4aa8f4b9cdf6ece7b4edd99e441729b7dcafab9c347c861928b96ac99eecfa33b9acdb472546145f722a8d661ace1f6ca756d31e7a09ceff7d544fd21dbc5914f72a30c545cb28f360b9de3472636d2b99edf86fea7e9df0442730597e7bcb2a90f5f37d6c478f300524ff43b4e1b9ace60b5bb56a31b24c290db999edacfa755985ac4165416e1317327345c6d4649b8cbd068fdb4798354c927ef78e6bd433aecf39869c86de789c8682b76ed0e139b1f33372ca0db5a2e0b7359bb4e22794138eee2c7cf6319f4eb87cd9c60fd8e2ad9546a943a0836cfb6e1b148a2b2e2fb72f74b6dd059256e270d59919ee63451388d6e8b886e7cf165fb5)))))))))
(br 161
(br 113
(pk 1 0 0x97)
(br 160
(pk 5 15 0x67d3aa2e7fa5d63bc4ae9f2fcb635b76cfbde873fcbf510e9b0fc5a119f6be976a19)
(br 143
(pk 6 18 0x36c16784d5af7ef7b895aefb4bbae05ed2a91ed46b3e210dd1155cc83be1bad29208d1aebf45)
(pk 9 27 0x1affd95cd457ad31b9467a504a5cc4cf2712b7d054baf609c4aab743a8d1432e71b0f18a4e3db3c5a678d35da72a82fdeefccf35413c5d4cf791ced3c43e9d4f66c2995e2911bb69cae366df989cadb30afbc7967d3bc6888b472970905765f444ead3bf29b99679212bd18dd64f8adda8d472175f429c535cfe70ef51324aaaed95d951f89a7950cb85651da3909548b59e58e1157679b5e82f945528ed0fa327467a5979af7bccf6b1258a3cdb09cc501f94343722a8efc4eab9e05dea6eae563d15685a2bf7e48a212ad77f39d39c5a7567ebeaf368d8cfb8f1d3ed77a8e09657c66d0b88a2e69d54c62aef894c6da67d6ee5c394bc14d3b687d24ca3557f4550eeddda2ef8cdd8d5dc456ef641a91cddf86a5c1fe24d863cebcc63a5c22572aadcc6ddb6be6a931530df5f28f3c00aadea1cb7af35bdfecf73bcf7550fa875babcf7da5cb1a090d5ca67bb5bea11bb864bba08b5666bac729b53684fee6d5191229b02ea682b9504b74a114543a5d04aa196dbb8aae79e515e8677cb74134ea0c6dbd564d2bea3805f19e37659e8736f5ca34a6b6faee1f7eca62c24b59f))))
(br 171
(br 154
(pk 8 30 0x161f8c72cac499c021324989aa6d12f684e75eea2cfa6ba5cdac45a7f8393a235dcd77c66b153c9626eaa73b91eef1ef6daf04724f2bba515ac2cfa2b9d115538cfb26e33eed0582255e9e24b99adeefe1ce136497fcc66ba084633b3ee486e977c67315f682c2d621cf6e7abc67dbb8a8713abb82df1b3d2d3715cf23a4a6b113fef8745cbd9fac95ba1b924cec2626b538b4f8230b18809afaa8e23f3a167a58167767d2f6b44fbf80bdbce9cdeed6650a8e8abafa5c3f35c6d64716d19259646535d2e624183267d3d)
(br 143
(pk 4 10 0x1cc952dce3fb5865ad3abbc12f71b)
(br 164
(pk 8 26 0x6dcf3a755ddaf8d654e619f4e6ce978437ef165973a7c05a596b5f153ae471c28b7c6da3f929c634d5f388cca678cf1d8b6b2c9ae9f1559f5bf308a88cf44599f659bf2cbe41d2dd7c10a54679139a1cb64a022511828cfa799c645b5ccfbbbe373b6e0c62492e796b94b9d2c86ec9a2f8d0e5b31bdc34dafe56b7eaf2fc7f67d1e984d8486ff5f2a8fd3d1ccca5eed2e493165c8cd5c736becf9635d781a977f1b36abafc64731d1b3a8f544f28b1113be35dc731dcf1ae55b4cfa3f)
(br 155
(pk 8 36 0x97b97acfd2a9c5d719b9bb25f34b7fccea6495ea07625de05b7e73097a267a32ab24e66b97ea398d3ecfa2a33a0a7d930708b9762c49054c54e66fc925fed025e3ce212c8b25c9377684ca2bf59826cfa4177ac8bfe7388c4b57d0b328cfada5bfb9166509884bf7394cb26fd3f84e8a3b1222f68c59f42d9205b7e094f9ae973a78b8c92e70edf4e6d4312c4422259088f6132cc39219fcc962b19f16274b5cf3bbc09ee8c593408f663b432fbb5611310b12d7ef79735ce844a9cf5f39ccfa7a41f8c6377)
(br 165
(pk 5 22 0x195cea36b616dbd314b9aec09aa162bdf4c69f3a9726c577e924e87e0cae7c2326fc77)
(pk 9 32 0x6de2dd9e1a5bbcc5f8851c5d8efe3571678b16a8f6a0c51c5d68799e48fb8ca0d4b35544c5e2bf413dd2e7b31858f4f745a9ba8af4e3af8cfa2a3d30cb1f43fafc3e9c87f22b73dbaea6195eb1e941835acccd473b5ff79f0fe353e27d9e6c0271a8cc6a90cacd7311f95a495498dbf1aeae2e73ccf35a9b99454aeadd7c3fb895e2c7f5063fdb92ed06e84b735c10a34cc64775fce6f719c7138d0524941a8ee843f5c9572467d59a8afc02a33c8a04cfad5afc89bf0cab872b28fd115495384b2192bba86be7901573da596e9a9fcd937ea6034e57e79458892d4ccc7b29a09e88b1f83f5f85bcb29d47f32a59979e62ca49e2f645a8110a0a89fcd7571c45f815ab775167224b7e4b3de709065af9bf22ef0d65ea6759b126213afc83988598c027f8c55a552fd6e343445bb3ee792c9e3a90862179794c54158b32964df916963224988aebf0585673d7c0ccb9f3a0f909108da5e584faf94d5d7715059bf67c10dfb10d84b50e924bf4faeed7d6e5ebbc2c19c5b7ea224b986eb52c5b86888d98d44e8d09aa7cfe966c9bf0a85b3e88d2ed625c58655a1fb2c777c92ef489155f92e8856736ac123f0710919659eed))))))
(br 181
(br 101
(pk 8 27 0x49730b46294b71a233fccaff9f7444a6ba5cec458cbfa3c164333c1b8b0cc0436aa77b5d2e2d7fca869b4ec42a25f9be2abccb77336dcf1e6fa2e582b16276796d0e1a1b4385d79918e6ea159f20c19ad0698cb68b3febe27c37ec94f41532a8b2f1ddca0b6be6347bfe43339d116330caee7621b69d1eb3c35a82d0d3fd9202395c9fcc59dd71fca5f65b2f5a8cadcd74b8d50d527540731a8c9475bf)
(pk 9 37 0x648eb06231d9df844f12cf2597a8f3009ec7268339baaf95c89cefdbc24eaee1fc27ec3b19678a86c8ca37a0c8d0fe12bd59ef87b2af7e2364b7e77b58b1dfbe3642cb7bb42bb86ecf19b6f2bb56df00c5929cc54ce1a86ad2daf52c1110c7274764b163be2e070d22f7ca32d7a77b3848ced3c4621530dfc7cf97e788b20cb5fdf1562c244f6ac18e335a4591994150a9efc59bf1e6a4f9190608c830b1448339adde2cf2b8643475f66fdae2cf5f0581947221d7ce8c76d59a5cda6d0f459e13f8332a572875bf3edecfb7f2591bfe6d190dbc819328d13ed7cee48ee4b1b86659e32b38652a77ee5290e7553a22515325147831145df1a0a871b3338cdeb6ebbb3c5a233bf36e99c046d3920f05d3a8cfabafd832fe2a8d14432fabe3553a82ca6eb92a1d77291ec16542d7f82334f16864550725c1b9cca6a2a8573a29a5a21217251f1c1b4e74fecbcd738d6ef8c34ea2d5dc462a29c93e66bbae293504869c75e738abc9b4ecc92550a8cfe747b2a5c94834646b64d7acf417be2c2a32a3c08ca8da8ed7f20d88650ca37be775ae093d))
(br 155
(pk 6 19 0xb98b8ba3734dd9e37f098e7cc465059afafce84cf645919165437221d3d7c608fa372211982c7a5f913b35f19)
(br 106
(pk 8 27 0x6c21c7804e3fb23d9d2c6309a1c667178a8c8ce6571f6466572869f6ad258fc26b72b9fe7b05cd71d8c84791fb0c86b7c245b7d86a3d28e5737917ea3194e896126b5e6d5a8119b3c461af1154a674c62cb73bf8f1b35d5a62c965e75ca634396c36a37b6797e9f77489ac418344e88363b11ab4830b012432988c74ec26bb86422650d679cda8b67d8ecd709a58c8a6d437513d03f8ffa71c80a740168cf8cc343a4e389086e12754396c88a9ecbf3982c33af83251c2d3accc6cf3a9ac94197b3c82c468b3509b7e11772aa576789d6e2a6b05ab5af9d0746995f60498b214d60bb76360bc267cf86e446b6f8c81e2aa74059e7f43ac991790fa08eac128b9fcf61b1f86f5f5b9e5f1acc3759bbc5c48b20c262fda812d7f7)
(pk 9 36 0x667799426df2fc169d3b92926aef06ec58847f159b7e60d77b54495ca5cd69b9ae36ebcbf0eedf3282a7769e13f73f438de85a88bd36c5fba5e58b749e50d9ee56b4492f56e5afb1023cd46bce3c5bfb9ee65d7c6d2486884aa3a5426df43a7d03b1645998a928926d1ed7da9ae69ee54bbecfe765b865c2011b5b101ca8c2976fafb76ad35dff1b72a3e7c353293edf1d47b95afb6bfe36576e8275c8cac170d02fd91d6788cfe860d4acfb682c14912d62d2c6a89b951e723bc5ace33d4dd2ef9aa8e33f8a0cd992bf7163fed0b4565ca5dae22daa1616b89eedb2c7f6a7d8d2fc3614cac59a9d854119c61a5bf6652bca6ef7ba57ce2212fd52c2f128cda55fd6ec6d844271292ca5197b391ed5b4d7259f0758f43fd9aef7130db7deefb3dca689ef5a418d4d50d0a434e4f4479b0b26b9015ba5c34d4fe25fbf76d3f4ff5de2cd3cb64fadbaa2390990dbf)))))))
(br 137
(br 127
(br 156
(br 154
(pk 8 25 0x51918b7d4746f799d7bb9d4a62be10e316bee49b54deccf7b266d056f9fe1b5b7dadca36ab3d0e3c9373cdf434b8d94d366fbf437b475291700af217917a386e113930adbe4c32ea3252ccbd27b71e4e2a33fd051ccd089d0375b219ffb4fd05bc81f0b6baeb3126ee5ec59b2330d11dec27ddc997db9cc36743a5b9722e6919647aa2cf1337dd769cc564d63ae5bb7d8b59eb736a2fdffe0f437390996dbe59db8378b87585f72e2d86c052837ff9bfee09e785b7d9ced10cbcced19f)
(pk 9 37 0xf38492a2eb82e3a2282c159bb3847a82f7d16c0955fd0d08c9d6eeb9c474928295f666c735f80148be6179c6b376af7e1d177422fd0e73a34b893d243eec93084e47906c753f050c571cccfbe3d1a6155357b28e672bb877ae45f1caf334b952c28b1ccd93fb48cdf1d4b3f084b2639cfa0aeb97e975bc174a2e39d38792e4c2892dd478695c409fae6fa8f4163c99a2f7d66a01caa39d1ba16ad2e62498e4775125cf0cc36435166c74d54160a1dd239f902da71d20ed67b0fd8c242262dc67058b5526ddeebc119af4aa62971cc767e13c192e495efb901d46b60dffd97929d50382ced011ce0b2f1cc69c77c266a86d73dfc18c1a0efc14b6397082d8369c7a552dd483692da1a2354a4c39ae52e620b6486b088cea5b2a8e9b39086c1e9dde5e6f224c7b9ce77319f0b9baf62cd3b08b6e6ff869fe828e426770b7a7253c8e68cd))
(br 116
(pk 7 22 0x4caac9794d51318682ef164e114dd34df1cd395769092a7cb64782ebc26b026f7c46726015ea896d8608dfafc183d298dcd6a35871d50e3a17b07f6356fb6bed346445daadf2994659363d37c6e05bea6a2313d44a65543d98924d1d6fdcacd7d21e13dc269b2e356d1929)
(br 166
(br 106
(pk 8 23 0x38867bf69cff778339211bc8c714c67df3661f71e5c76a31ba84fac752649a94daa33d196e197b9aba7fe6dc18c3be1642289248546531306c597e37cd9d55209624860b298744cc4756314daa31fd96d4469ed429c799c6fa402a0ed58ee0cdf5b955b467e44b792ef9bf076de298d0dc58f9a99050d166de106815e26f9567e3f86fc62fedcf8d4dd04717f1cb7cd07c773)
(pk 9 30 0x1be7d5d710964c7967637c9be8b8f19fc5247913126bcf947a19837fe8c5b1a612bca689d613fd521904a8c4494b6f91dc3473434afbfe1351571e94584c94fe2c7b890a4365c8b21b7c2c551cde486278f4164961e922ff632584026a6c84da73a8889585b7cd8ab1e7f86e8c7a3b89e1b23f0b9b9aa92a278b0ada5c33c7394ce0b37c52a90c9aab7249e6bca226615321874c2f23cd1be633db8ce34866077c67da13731eac80d1d34f55736258124b0a0ab718cee3d39351058ab1645fccd487de578b5ff2bb251e3b86ca842dff5959b9b66d7338d1775d6eef355f8160cd110add051e91fbe00a8a98cfdf5fb062fd26f41b0dbc844c3c7c9632fcff924124ac18eea6519d0558f79a20a7c70222f4768c61b791a0d7cfd944b7c1b02165ba0a8b9c633679fcdaf21b5718ceeade7513dbb1192b4ea336b5412bf8e604932e2bcd85b0612f7994929a82dff542dabdf72bc6c5b1))
(pk 8 33 0x8c353ed42f38dfd3aaa49377b7c3eb3cbf2ab4e792511b690f3f0377cb69f5169cf93f9e7fe3fb510eee1ef556e55324bbeff1c940de39c443da324fcd48cc608d44c5b531a84bdc3c8698d66029c59e6cd552f14fc22df7cc377adab2baf492434fffe744fc1068cfd833d398954b63b831bee390c95836709bdc460927ed477124bbefbc47767d1b98321c5b4fe192dddf08d8c956e13cf97e3b05d25b2a8433f0dc222609b17b82482d3fde101af9439af7e3263255374fce3e4a8cead38d5e47981c27fdfc13662231cceb06358f7bbecd3aaaaf8ee138be7064475e29))))
(br 115
(br 156
(br 167
(pk 8 23 0x67924073d15b75f51d52f93382e685b6e51c688d0e3ab3d2e67059b611722782eda6af3d343d7bc05ff7dadef49f43ad6a92534f35d0f5a2e4f333db56380df4aa1d7d88c660ba8efea1cf2c256e78de9cad3ab0b9546f61d2dc8db4a01ec705d0ee645c35bde7a68a756f2def32e4f662137fdd72695579e7837a3047bf6e5692bfeb3225874b99f5eaea67ebe3fe8e6167ac9a6a5df1926f3eb4ebccb328736615ce4934e8a3fded29)
(pk 9 32 0xa427ad0cd141cd194b7645416bf9e3df39f7f24febc1dad9b7a972ef525e8ff4305e0d8462203b3dbe023940ee53fc4d126f70afa00f7b686bfe7face28c7f660c6faf84c521486705ec314dcf6fb682e335eb95cef97da8e455dd01c95d971c75f6a358e33838120ad9592824309b95ceb72099b8ea3b5f14a6907eeb5723919baeb758ec1aeec97cdce41ad59bd9c55bc1751daf9afefb6816ebf051eb709a8e686929120904abafeec309d077c25a01668c7bdc78a7fabdbb72be4524379a213554df678033f1482e4073a54cd604ff82adf455a3675d399e9ae622e7a7e434128cc46379ebe2edf263117db6abc267d6699ee63ea44aa71253c94b76d3b0b58ffe7b7d8486e52cab71109b2f0a483729767be43581fb51c6ceaddc3886af73b94c5a77d88c67addcc9f463f2797dc133e1d7a2967))
(br 166
(pk 8 31 0xa30c7dc62ab05bb14e631169c671aa3118c5fd5b6e3143154efdae4fb13155d46dcf6a617118bbe7e77a7eb938e483a6b195c9c4ea6a36c96df986aeaf9a88e5ca556d0e44de40b5680a499c4e64ae57899caa1afdef17d4aac2736be3852da569d5738ecf38ed64adf302d5d6ec499f44e3b3cfec584aafa84ecef76d8a51b68fece0b512b85e6deb956e1df1afaa9cd92af09bb2ebbc5b56e6a6be41d3b027f84d5bd7a757bfde0cad0995c6a45f6f12aaaf86b68efc0581d7cb7c19074e2ab686ef8dbbe6ce3bfe2735ae585dea314df4525bf6bc426e67cb5f569fceafbf738e60c26f8dc7516b3fe7)
(pk 8 24 0x1041ee880a1d55c70d83f6357a2ac158e1f5cecbda767b59288cea358981339d67c769dd76d22af119c7756a185adce44d8a382d3e0ce3e0431b8ed4d6361b3f28d813f9d5a7398a55fbe02bdf1910cd7be0175c6769046eb455c93a96ec67369c525e9192905ab06134fdfe57871efdf2af73efae46b926fed20fd8e92b4e31c186e7e23670e3cfda954aee5616fbc8267d55a579fb69fcbd1a87d09895d6cfce209f5a3209fc895b99c7824fd9cf623e727e4fd9f09e239cf28c19369be75cef861d7ca3e77d77d54196d3bd5ebc19ced3757add9213c1c503cca56efb199fd2eb1d92dd88c89a9f63423b5f360cdfe70b424804e26d8313d4584e35b9559267d226b88d2ef10d3d989df7)))
(br 156
(pk 8 34 0x9a0e90dd9f21acc43df502b2b1aa5ad38430dcda339f27fab049f3a63604c710c74d90546f5deffebe217be0c12b8bb5a7058b5171988bdd4722d141c1a03a0b34e4ceadda7d661bad9e4523be108b5a5e948f23757aaf30a56f0a0a397ca0abc4f93e75be29db5b28e463811b3a96c1c7168cd28d992b7bbfe87c1ebe16b99264fb1917eb1e14b5915fe0df45c249fbb9df27eab55e0b8f4169d9c3a633a9551466b72fd9eaf6ca17a5cb627964a6fabfa137b9aae51b4d549ce8cdf34f833d306297b)
(br 99
(pk 9 31 0xe50551b22129f225f5025fd9e67d35f7d59fb577df39e7e71cee38f1e69dd98b4e1575ffb39a2a8b4e5f954fe2ec72ebf9788443ad40ea3af42471749b06fd9173c7390ab51479d7c26d3ba86d9f4f7fa9148f36ce45639a101c6e4ddf69291a534eac5169897edd8587d9c6eb849fdecb764914cd1d213f3025a4cfa754f82d661baeecf71d6eb614bd86f916798cf68ab74febe677b96cd2d399f706313bf69cdf9f75e89bf814b8d9ccb66772c1134a4f4df1d0d9d6696c934ba299f5f6d60f6d5349ce9f4156c7f1c214ad9edae918fec3579c930dd0c7f97312b409df327a47fe39cf819a1d224b49a1338889bf3e5214b9dd204ef9ca86b3169f6c68e3fbedc7359f626f70fa552fea4e54d7b8bce923e68b5f37b825b5470bc5271d65cca26fb54525539accd6cfa3f99fcee385e771ac6fcd0bc3df2b3c4f542bd6d3389351431a1e70c9852d35a3b98e27dac31d13faddde37357775c634f8d3aa1c478d73eb3df8226ab8da7dd726db9d49b043743863a4d77eaa5cc4f635a6bae7b0dce7b74ba1c3e9fdb434b783f66f8367caa1f52e62876d8a1fc6b248bb56c519abf045bed63fcd29d7c358df6acd2971c37451d3d19)
(pk 9 31 0x7a0d77e49c662f8cc9d5a9b9555e3523e2977c09cccfa274d2bbbd470bc8f0f53ed79c1b0be7d8f1c39da1b9ce4d6d118f1b29eb59cffd0bcb967d7d4332421ee79544fbe410def8ff34a4cf7ca8e9a577f44eef3538e8f2a9e9d19f1eb72abfa821585e3e469e8efd8f29f77e81dde5951751c2f21884ae6fa69be32359f96ca7cee91c71967d26fd9cda70913eac8349377d4dce8a825b7b937a43b3f8f176fa91f5e73d985eee97e97624ce1afc1348884cea553aaf1b0c9afbdd7aa3459afa9509126cbea361786eaf41e959bfec48f732bcf4b2d3e0c9a3d3bffaa27ae973977fab3cbf2dd5415b9c124371fbf13c2f06dcaaf8feaffb2bd88e8c835cd51c65cc9aa3ac83d9af235cfb0669549edaff281a32bb9f5df4fc39fb299aa3fc3bfe73149e4ee0bf3157c7bba7e876e68baebd74a7e364fda884b2730b22845da87389ad7acf6abbd26e5b39fec431a12dbee7d57cf9b95797e3273bcba48b3f23ca41659ad)))))
(br 143
(br 127
(br 166
(br 152
(pk 8 28 0x126e1621355ff3fcaedd882166502e1d521f496aa20aae10ef39e123c902cd83ede822e25751009665bd50e7f87d6ec6d524132b483f97105a5ab1c9a0cc56e1f5f1f3865298980990989aafaa0af5f20b2194d5e8b238f198441f4168741d441373389e281299162f2c2c94b8b623ce1b734f508f5c73b715fb76595eb9389cc73b792da5a8efd92d7dc328655343ac86c36f26aeb96426e73c6a466dd96c3e95164e730f7aa897dedf224db6de49223bdd777ef1b8879319c5d75534196d85b7b7dcc796c9de26364276e38c15fc36f4b02ebdfd1687008468732889d5536ef731b5669fb)
(br 160
(br 91
(pk 8 19 0x1dedaa667362fedc7ada85a8c365b2308d546a3e0ac6d0c3634a902816e71b7f4c2b68453c486e5f887074b884cf0405bc6fe1b22dfc37ec21f786eb73c86ca0c2de5bf10cadbf66d1f83e96c6889f53edfa2ff9b9b2058ac46fe29d163056da05c1c826c355c1b86c2d84926777884c91f97e2997e1aae0de5c828638becd94129b6ebff323f4fabec367edfc3e7911518fd159f7eb00a1fc1ce91ac66759)
(pk 9 25 0xaaa4e67923c6b7c5aa649152c9ff1f89f728b1642caf5c89efe925f6f96c853b9167fe653bc6e9714cb273778da3d2ebf17ed482398d3c48dd92dfec6622ebb6af4426ace7acaa8705a896cf1825bafc8713085c678bbc865fbb4269e1bb7ffe43b89be6635223576769166536ffbe736892b93285bd0e2b8d7f483f3becfb231d7ea6ae93c5cf086c5e66c4f790a6d5a9738ca3bfb384c2a9fb4bb48151b195e3355166a5b38f7e342300e3ee7a88b25b740573b6f5f972ff86e6ccb9945b9d4dde4f51a10fdfc10d0987d54bbcc72bd6e835f6717307d3eca657366a13388891e346cb54538b3cc8b73af4d992b8e2735b14d1e0b7fcd93664d8b663836a41b0e24f32eba7d30a1d523653e97f07d07d0b3a9a91e0bda45994d27f79cae7888d122c686c9ba913c597fef31f))
(br 164
(pk 8 19 0x94718b5f85a557a2cf30e7f5072da0cb20db9073c8f75128f822e278c96948c793fa5a3dcc9ea790b7b651fd2d7ec93f5f2694581400afcd87f22542211cf2075f965739cccf795b895fdf200a4459873661194e6a92aa6256acccb61f459cc685c4a6013fceaff8ab3d6e363e8b9328bf7316c595bafeec8fe9ea41734a54b89163e1b1e61bfacb21c9f7dcd2341d5c6584296c2f2e65f31d5122fcca10e2c7cc25b2302c83cb2fc972e67f700ad238c6ed)
(br 134
(pk 8 29 0x718f7b95d6e34e3415d90dcea33115e82cc96adac2eb9a5f336f3835fcc2ff96c3e233198489c9257c992da6c2167324b42d533f9799fe1f73790d90b16be662b72baa4d52489ebd1dd798ffb99a54ebc82751b0db78cd915de41a860da33a88b9c791b4177ee7b7632be0e0e3b42cc6b76a73b124086d9e58af633fd4614d8d4631c696d04636737affc9454963eb228128173413ab9c46a63aa81c23c9cde818f1fae30ee3c99e81549fdcf6e1ce3d1ba1c4aea37b98d5ece684e71fde454b61f5923e0e7b80aa835dea26aabc4253399d44c2374bccdbca09f3408e7d91d979718aa7973db8891ff9f095e1329858170787)
(pk 9 31 0x1afe0b368b0d9186c04059cc4f082653847fd04e1c1e716ea08d850f6e370539c6e41c472c1b533396e8ee8f3cc686ef13fc16c20d871ffb28b739d4e71b237cd8c165fc6535446dde7d7cd5ef111b08367a9fe54361b1a3e51a1d161f1b4a19516af6138c6c71cbdadba579641aaa756caf16d0ffb90e735e680ec494c7983e53362d357560f8d4dcd1e8b2182d66e95f1080a34e35370aa80745acdc2b78a6eb563e9419fedba751b64a5b31be7b6a46d630d15693120d0b4786d8d05a1dfc1a3706abc4effc5889434b9050dbf98c53bd3a8fe464afd0ac7fb370b4dbd5872dbf325b4835cc1a0b2de2c7cc4f67ae21849951b62486732bf5d2d721f3ecfb7fb6b18f1c39f7f18971644da71aca0d86db68153116a24abfdc5316c5c5b1b3fdee87350b07ccf96a33fa468f6ed6ec25b30ba95c22a97f8e202eb8956e370e0f98c7d264d54119167fb964cb6cf2a5a4a9d7f8c3a9b612c9bb2448b1f15799253af6ecfdaf202c547d1b02c9584716375c9bbeef2753bdf6f78f30dca1d642ae10582b23c3f54e62f9eb9a9286e2ac398c7a7ae7562cb3cc6a0c05365fd2e5233)))))
(br 161
(pk 7 23 0x81c02015a7226f551c865247ac9ff205b59798cd426e917e3597b469eab7d472b8372dc41580b9c2c4092d64b77525c4cecfa816fa9b2ce3c5cfd46b9c27160d2788b33c34d84dcfbeebeacff836cd2f799eec4da8b5502cca6d25fb)
(br 116
(pk 8 27 0x13ef80b9f29950e35278c3846ea1f4f1632108f4e15dd9535e33abcda5c6aaa7e433b0c16c90fd211f2de7655256e96ec556e2798a5f69a74a764537899a5c9722b31c81649e925f6b506b7c273b6acc6b71680a234bba41aaeda7fbe55e26789c722e95bb6fb822178b544caaf1b14e3df5367ec7e9e2d4efca72832d77a0ebeaee11910b3093b8e389caccdf1b847b4a371ddf8cccb853e39096481fec0b6d0bd5bb355cec2b31fa4e212ca5cb29c58c31ac90220391b38d4ce36e71f9be94c5ef2c3dc8dc928abe35ddd7617d8762d75552b1cb7059b7c6bbbb271bafe2f90dc355f772c2b3623c814154b02f84f36ef935014e3391aa5bb1388e4c2624a6a5768721138be4b77c55519c5b65dab29)
(pk 8 28 0x610877c054f9ccfeddb3dab037231ccfe39e1df084d863e9c1618d0ffe11b58204dff8e34f8426aa10fbc1311ef86e4441e38ecca39a538e36fca18ec66231cf095557c770ed9e5dc5842c3d263ce5bfdabc3443209b16a5c466aeb80541e3877161aaf28ef141579965843eae4d53e132dfec3716f7c550bba45b0dcec35fcc26a443285d9ded2a3bf1d9ce42eea810cfa41ca9b9bec3c6fb0ed6f9d550c6d19889e50d2829b9f3a2e5514fc592da32ba5a71aafe22fb2305982871949f4e4c16ffaf311f39b2c920b69c9a89b2fa9b78955d26bab578c276df1375c5a97f98824161764feda2060a1ef98f398c82d4aaef2bbae1df1c7e8dcefe92508fedf3578b52e1b2cef755bfee29))))
(br 125
(br 166
(pk 9 29 0x1d7961dc779b71c4592c2713cb2f31cb7f001ce223147f452fc266325eec65389682c9b09b6a1d5bf634fb156d459ea0ede50556b56ec8ace31c77fa31b38c076ede01cc68afadc4295f38ffd77e1f5d909926873e37f7ba8b6bc435a86cbf92db46e7952c23663512dcfb7f965938a2948db2dfd18e7e8ee6d79399c46ecaf2dfcd287df0a822ffee3aea396d54b75f9c4fecf0d948e246282b87bf0da57d8c2211b7339e59e876a398d39cce762ff6876361d8d6acadda1b7530950df1ce610f7e77e6ab6b38cf2a53f63cbe5c71d897f66dad149b6104947cbc5c8d73649ad11fcffb9ab546f938ed50e271e0d7ebcb73b3c34ebbfbf671da9b2874a19dccc25332b9c02cb06f5dab0d8af7e1529a521c6f3cef750ded38e874b7886b6b3da993ee29954e2da4aeba5dab35c37290ebc7df8b)
(pk 8 25 0x3baa41d9be378e357fe34fbc78ca2d0dd10873cebac8a25a520db6adceafa856f1199fdbe76eea8ea3679e47bf796148d91e34016e5cefedb143b61e3a286bb20bb1244e39dc2b17089b7cc691df3bbc2b0abfbc59eda296a15739c53ef76edb47f14bbf67a7db5aa538e4b197ec94fecf7b9aed3b763bc5489fde2cf6d6aaf0a8d2cbaebf16e6a758a8721bec9546da22953632bfe96c4f11dbed9e2def8caa229730ffc78b))
(br 119
(br 152
(pk 8 29 0x4f9a5f616847bd04ef5facc6bdd25e9ca6a2af3f9077dbb20a537ce363868ff7739c4cef2715f1613fb077cddf73e05e2b59ac455ef940e5aa396cd21abba0acc128a574fbd68385e5fb9d4442c497ff13e23be16898830e779d87d6b1aa58effe35c5847ec829e4469445f78eae27d89a895ce761827dfd46c88d054e684f37f086aeee846393ff5135af78d54de20bc50b302e713a885e27a8e697fc265fa7d142b05d6882967608f9cd7be097d87f871d608052e692ea4874d2524e10c78a4d81c40ab564752dc66dd9fc76696b51c261a2126b52d83ba99bd55413765ea384e2986a46b4529a8e7c81c40aaf94cc2775f80bc3ce2984c13c2b27d96459e7ff8bf45d695)
(br 175
(pk 5 13 0x5a22761338cf2b1c79330d0fb3d777f6d45)
(br 162
(pk 8 30 0xda136b7894d455a354b7ddacdc2b16bfe968b8356de2163ab0295f2da0387deb9fe4a87034874aa9789fe2a1675a39a0d153a82ecf14911bb439d5d79ae318d0e7eb765bd5a7c5b8fadd8ab0bfa750ac529f05b8404137193494b70e4de7620dbb8a320a96dba34d2dac2dea0b85b02fe9d4d60d3fc7522e76d0056c63ab4ab4e9f3b00a787359fafe84db4ee68596c8c2bbe09901dfd1028bb5984a5ff3fd46d3a7c46a2634394d547e82bdedb1fc2c44e339955d77fd84630eefcae29d527f6eedc3bed08f3c626b1a1d42d8c77b76c72c966934164a5205dddce0d7dee77cbff36b46bdf8b1bb75ceb34464a6a954176f8486d0b2ba03a892a1e6b7d3ebb82e091f)
(pk 8 26 0x3c55c2d9e13454b0e49f7f2e73dd945348732c687f4fbb30476e30af3514ccc2969f7784d648b550fe05f3cd4fbfc41457f3a96d774fbc445ce05ac9a4a88a5bb9cd2904e15387fbfa7335e795e6bfb1239f3efa8baeefd594611519e77d6e3375ddf9a4dfdd85ab9ad6388b37e296cd202f13cb3d85d72abba7dce0a8d3187df1a7d7775de2cf5bb999fde943b067046b2a353eef348a5ce170ec9402966351caa1f4ea5b09a2a691905161214e68aa2b2588a31fcaa2884db73bae1394b09ac4bde759a15235104d682befcd450998dd71d86824bf3aed))))
(br 109
(br 152
(br 166
(pk 8 26 0x2df7e8b613fd5aa912de579bc98ebdbe5b764af719fe57b9823df6e7fe4dc8b5a3919916b7c23518de5bb1cadce61f4ffefc6a8a7f501cff6ed05ef13752bc8263551cab4bfeb8af234109f88c4eff7dfc015328ef14af9ccff014d2ad2c9aa62f3e804f1bbf0ff16aaa9157084ca8eba0afeb7518e7e2f7764792322e1319c444d55a694b673e5dfd116e8b3be596e264b5694ebc96b25bad892cea241603bf92fc4a33f8e65426538e3c238d6e4496feba86d0539ba11c9e65bfb882b184ce3085789d5ee73a90ff054dd1cbc5ee2339ba1249d75611f64af69fb)
(pk 8 23 0x5a7f14ebe2964a3f39726bb9ffeefd1654151abf0cefe8b41402a9554b118880af7d471cbc86d4444bf7f3d9055dd8a8cbf2cbfa59a4ea9feb80246198d28ee63fb19ac1388311b148a3f85a10bcaf41644d73db5b522d1c7ba33feea06ab62ef897c2d23ac5972e6261561098eba0afedba8b96504b17fc3cc16b510aac8f35a5b4b6ecd22275f13c9175df22122d48676e23519fea38d7dd844d82e1f4e6af2ab7de29ff720845a4f68b613c6ee150cd2f3ebb856d46b1a505aad89f833d4235237cd45492bf7782e69e70465bbc55e20500aebd693e7b738562378bae78950d7f0ab99d83dd6911edcefe393ab7dee6273fb))
(br 162
(br 161
(pk 6 26 0x1a3eba10f5642bc453557ba8e492fd4dcd8bf0b7644f51af705a2fbb1ff461b8b0689b690ecbdbd552bcc47fa67ba878dfd17cf34176fa7d77)
(br 164
(pk 5 24 0x29349facbce30490d051196584a65b7cb6a5843470986aa55aa25f9ccade7)
(pk 9 28 0x2331a8a1c16c8541486a345b7636137cba55a732fdb4fe029c6cf06ad7add2bce37cca4356be8e14b1bbf16e9644423109b65ba590dd56813085316a62ca81ff9532c8b36bd3eb47f16eaa555cc31a04684557e14c3916c234d6898c6a3abc542bff1ff5a3f911ccd6bf1cc4cf9c58b22b523bfe6addaf18464585be9e119b3aedb1b6bf04d65398bfa39b7ddb334a395a5fb6cd4b3f402b121937e5df84740f38222d2956b3c2e1aa44efcd617ebcd056a824d94af8abfaa43e84cddae709058b077e84bfad0b6d90982d16ade54956153308ffff1521ebd64a90ac15a4569ccd97e0dadae7d642a8ca66cbe9e8ba7a9c6798a7613e380e77fee0b14dee6a97ee6e0b2ad4a2e586f6cd1a1496e46ee4b8b552875cadd472c8fe26e6557c42636d7cab4af961688b4851b58a98c052296359ecc6c08da8eb6f9568d0b7b424355a48ce6519176e36efc1302924aa1bf13fd0e01776017e306b8c73eb92c6f6952eb9506c8c36b6a9fe87980a445541df18f1924f9b7af154656874f50b554ef91b972a6027bf43a8db74b6e9127e66b500e53ec9de57c1496374387d754a6b91a2ca5b6477a0b2dce6b5fbfcd3b)))
(br 167
(pk 8 27 0x1be119aa29172546dd87c89887d0ea7f9b6d7b46614b6951d72a1f7f0b4290b51690d73ba4cf3f9d279db522428428a8562dd76de09ef22a5b3c80736c1c6defaf15a87153ae517deefc87af7add7753aecf3382cb435b0941a57d52ad228adaa25196c951f7c6b9e5ccf8c026a6dcf75c662d1f451cd09a9d2024b7535c79838af384674bb23565a83bbf3cb2652f26fb8ccf16f06e9b635732bdfdd7712e4eaf99ae25eaa245dcdf19c5d76ece3015d9f10f20af954dfcf3161519ae8b37ca8e75e64c38d9a453fd8e22d1c2375519541778b6bbc87e7009ac40b767b1b113175c3e6abf0982df10a5ff0580489897e34d137e28cc2bb4e61acda8efe1b1f0b26ce592951dd822528b9ee77ac26e90d9f)
(pk 9 29 0xbb98c34c314af2937e7c3e7d2efc6e2afcd5a0b298cf1b726d5f35be15bb8e99adf2a46a89bf3e6d9c608d785cc9f624de7348f8ce927735ea28a4833e8b1f0e37f02a1993ae827f717fc542b360b29be6873e31f73e957cdef03aa29bb70d4fb9f8829f4cd26954522d7911cdec3c9ccc6ad4596cff31348eb34a5be4601cc6af517a4db888965739d5f1bc5fd29cd0bb948aa57d2d3e710d614573b76a09069cfbe7b4598899bb0fbe44e6b8fe43c5738fe177c60935cdf1f00c17883e9a6d82ecbc12343646ef4f9ec9a54df130271bbee6626375cd57e07ca40263099a434eacf73ba537685f8e93a5fcd9b6112735c7da99c7f820f899ec8735cce967b7f5b5eb04f385fed7f8cbdfc8d1635ba708d673a0afc520b88f7c0bae4c2e75f95124ecabc69c5ce06955f95a590d36615cde6f1068e6559c1a6bd13e6d90d8abf50ace9fe88ca0cb29644412f196da8b9a4111b7eee693b))))
(br 166
(pk 9 25 0x4bf737d285805b914ca9559202f3d4dc945592da536b016fec96d356a95e153bc954e267cb3f8f2ae3f5c7de7b9c4a67f9fbd702dee3fab954eac426153b73843a9ab8aeea0e55c56b497df9ebc26a7f1fc775bbc4afce2c98efce390d5ca18cbc54ec97e21ad65c9ac5771cf1c7dc1a94678a95ca0d850f05ee719a9fc0538929485a26e67784c8667354aea840573b0826c23f8587dcea614ec984c175a3f853bfcaee6089e6c63594c3ec296aa1b29f7e2b6f377fee339544fad629c531f3114feac27d6f46ddb929a0b5a6177cb10d9e0b439c63b8ab76f584fbf1a1cc8cd74dc31b735abd5af992b0214951b1adaa83b9ca0f683fa9969ff579fe81c92537ad0c4e29b98fff98e75a3fc4c31f9c6e0d3f8fe53ef2b785a1deb5e9c63589a2e5e613dd86dd45535951ff9c3ce9b816aa86e5bff7e5794e0d0ddcfb4efec16d7716fbb25577ef8c72f1414667f8d8aa1f5e20bb70aa479dbb753082e08e29400384daabd6520ab9978af04d4b2a9825b9ae72fe741c5a13578d82dfcb920aa5cc957aeb988aafe6a7c63e9e200ead0ac2654233bf28c55acaa15a5bf8ef534a5b9fc8bb3f7c7)
(pk 8 25 0xf10e391c13bc89c77f3b678e6e387f7c6f82aefb8be378bf87e098c455a7b19a0e71daf38e6aeef2b8ae44023ef9a587d3f9c63375c35bb3511b9cc3c74a080e5db59c7af0adabe6ec87ce7573fc4ecf1338e233a9ec6622af0d16bbc24730686ceca0d2be7bf17ccff2b8cce717705daf8e4aa3bf8e79e1cdace3bf8a5f1ef889a87d41d5a0b099506c2d84ea0138c265719a5dbe550d04ed1e429b02961f4c6870d0b7f104d4a86af44694ea090bb1320f3b10f13f9db7c464acf35406ebbc7f555c969aa1b965215b5aaf9c7fa8a75a5785852c507128f9cfec6fbae333fd0f5e716ece333caf2af2abe1b964fa35d3709b8e71d2ef1679fdced463b5072bdf6012ab6a5d2c12e71f0df7))))))
(br 133
(br 119
(br 159
(pk 7 28 0xb2fbdf0d4b2ca596c4217efac70fbec55389b7067343f39bec1eec8b7d8cb56c9a23ef9e7d5e7df7917ae60da8a6edaf17c67f0d65e78d0e6b44da619f86b9b255e9f7922c3b837da9822533c6fb58e1f4f9d0e88585f33cf39aabce43a109ca2b483451fb779d626ac343f5f8fb6268fbacc7dcd3b)
(br 166
(br 167
(pk 6 23 0x7389fe783ef13a88aeb2deac94b3fc545c5a25d43893123f37ffe1f25a49cec463166fb25ac99322f79494557d7e1ae2ca86f407fb)
(pk 9 31 0x4b11564d2d2868f3199a43b3f0fa0bde0deebb6bc5f1a1c0529571d7c22f18c77b21d2d229cadc492b9d4494ac4b98577314bfe96b63bc2b8b513b1855d6e399ddf0e4c63a5a0765e6a5ba0112a58e5039ae7c530b15c9b2a26b15da43eefc258a390055cea2d51ef5d90b0161d8a6f39adc01571c8c3924bbe1bf4e97ce22b7dce6255cf5373c622c92b8abf985447592ecbfe574155e1a19f39a796416a846cb26591466fe9fe82b4e78dceecc39acfe1f5bafdf62b9a51738d57ecfb22d58bf73a2ea398e9df19c597b255e8222bec67151c66eba093cdadf51d92af75dccdac27341ff96d0e458ebbca2c634dffe9a945fc875930c539f120c60287a2eba03b25fd6b3edd4523231610c751531be742c37bd616f3c6ec988e6dc5a31adfbdd72098d6e57966f91027e137b255e17bbca69716d3bc46177c13bda72dd64287d77ec0a2e75632996e5a2b908c7d75783fd258d7e5cb0b98d50b2cfd9061cdfdd9be1d38abd8cc2e6c93ee2d8934bbd0e32413c555167fbbf678df3f0de54f16d116122b1b51f716c9156fa1c666a7783))
(br 160
(pk 5 14 0x75ac5a5f8d05a1df19ccb67505b3e3e57251bd83)
(br 96
(pk 8 32 0x33dde6f78947e61f5cbe4a66b0acea58009d8a96b30b0166337e0da70eb48abbb07ce2cfdb5773acbcea3cf8875fecf12b3db4687e0972546a8d33f8725db896743b157e779509a4943e6b69c54e910da74e7cfa26b0bd92b3198acf8c1d12fc89502c959a1c6a808ab4eae838d4c92ac52d116458b507a228c6fa211634fde202d3b3c8beb9d1aad6690e8d20a57fd0e1f15fb0d59fa2ad88a1b3f43b4eb7112a97e9f2dbf81636a285e8bbecdf446ad67f4fb76359559fb87c82e29d15dc6cf77e00fda1c7fdb9f6a6c959a7e5b22ed07629e367a1cb64afe4ffb88aaa54a47f30c10ef39a87deeb32d9a51592336d19)
(pk 8 25 0x69d0a7ce679e6d39006ee6928d5cefc48d3a1d9f111a5feb71fd77156f44592dbd5e1a158a9dcfbe33cb46f739d5852833a34b5f8fd16958a1bcff0e0d67517ab4bf71bef76ec3e8c7742205466cb09263b98c4482746bfe4f8fa2fec072d65a5fbbd16cf5c8561785fbf79fedb4e6f7452b9f6fe1f198c8a33ecf3abfa7f8a917bc426aa8d666943864a4197b8a8a56c2ad105b255eddacc322aef2fdeefbc186b1ac6f113cb0a514c37b6d13a6905c32f7154f8d249153ec2bf5bb5)))))
(br 115
(br 112
(pk 8 34 0x356569ff219bc9a74cf3ccb2b2f128d456d9f916dcf6d60b8a6fe069bc173fadec710eee190399f9b3f86950ee0cf10afd583b91fa76d4e5df1acc72bbec0eb5604174392e16fb56af0d29b121945a21aad64dadf737d5e1227e6d01dee75008ec6395d46a2556f9ca12fb1f10d7d0f8dc1be68ff0e9bd44438216f5b93f36eabd66db5438a60b79bc171d1cbfa578a36a1fd86c9a6f0faa8a6fb6d002499b177c2566a36e53fafac4ed0087d38a2a9b9ac641f7b26875150457df4d593dab1c022e7ec83be742f23db5533c4feaa27ef74dc49d942404a99a929ace28a5137d1895ab413ee0fb7deeb928c36d54d4dd8935bbd77d5f387472b1c54e777fb8c72a9368aee5705de27f51825abc9)
(br 92
(br 162
(pk 7 20 0x1b379c374398cfecf359cf8361148a9d7ae122b319ac15d19a785e411b3dac713ae7c4a329593678a9fd540486f5c02870eb1ae5638aa8cf68232410fb07770a7464d3bfe74ba21f0c7a06dc9fae46b9b5e258486544f6764df70d602d38f34b5b87cfd5194caa4331a0944e81e744e86e6b56adc9454db086bea6f)
(br 159
(pk 6 20 0x43e73a62be9246d733f0f82e8afa8573ac2c1856275c82e4fe6a98c19d3dacd155ae7710efe33aabc44aaf7)
(br 167
(pk 7 19 0x1e4e2512f50f1454d52b9a67df58dd0aff4fe9686ac737816f37abcf18cc4ebe864bd16953559d930cf07fdfcd249bcf6f8c3588efcbda28a1f3784e54e28dc89c0a06fb937fd58e2d33efa1a74378ac31b716ac9f8bd67f)
(pk 9 30 0x3fe2de961a627f79f4a0d2be9a82bc5cef594c3e9aa3ea454ad4d5a56de86fb1c299bf9cad3420f88b9d37bf3eb01c0df5c36c633bb86adc17116ca538a6828be2209d0a9bea1b1f9fe4b50de2b67f7bfd2698e21a299fab26eaeec56e67bfa78dcab769ccd044acc6e41734fe222457f39e6a5d10daa8e867e159c649a0382e333fbc45137c54b2a8886f9ab7c21bca6ad2aa0ac20baa5e2227f5b869aa54ebab8275f401bd4b6ecc60b802733774372bea6f399553651f95c1ba28999e6510fc8866bb80315cafa888d47e4d3cce7a32a866372bb12e231f15be0c3787cec2d34e3ea590d770d18bc4347caaf62ef15446f4d0dc7bad77e430df84a4af07c1f62ad6103ebd3b14fe0087c6dd79a2a750055e7e22b700dd8d1011473cd90e39ff397b84171399f7d26fd3c8fb31cdef4561b9d706f3c7dac75ec98c73d24d5d6b511f7a66960f8c46c055a1f8a47199d185a7f87eddca6f19e9a63729b21f9bd2d01e1c1f0ab5ab4e3515dcec45110894d1b9c35ed28ff19))))
(br 87
(br 182
(pk 6 19 0x74250ecf39dacfda76ace2229a1badcaa1925680e636794c6d15ab3a45a90effcdb7aa35c86ef8a49476f7)
(pk 9 31 0x127b2c56395dcaf5b1214d50b9cde1ba8dcad3954ae1a9bf0824309bcd84e5318d3fe719b3de2d4c18dc36aa094315658d3b16acda6f0055563aee9704dbeb0c2d067137bbaf95f44e53738ee81c82375b95d2c1741e29ce73cfd3507ff9cf5a60d9fee31c48efca6f890de594dff5e8f1a186c440ad5aefbe74679bc60d89aa3f7e785ff40ebeb9cf9a184943272a9db6357eaeea59bc73a1a98a6125723f7c5eb1f741c55d58a6f9a0f5a06ee24eabee4f59dfa9b86e4356963815776acea08c83a7750d0e4ab9e75bb7db437aaa0e2d0ddca0902609beae319a19598e7368ca8cd5ee62b9649dc48f8376243e2d64accfd4799e622d64dc86fb1d0577299545c86eafa2244a6e115e1c324329064b71d06fbf04c6310ddbeff0aa6c1bc06098dbe53efc371e13f02960e8aa49b4e17adcdeffbc41bd370df1e78c338375e8d5e124861d19775ff57be6ff6ed0550a80729b0b7f680575d07542eebfe9f8aa42bec5be1793709d7190053added5784a1c3137fb8a6e6d9eb73194d047c9a3a94316d4300425ee9634825784d6fd874a6f14fd66ad6250e5725048b7c1cd3b))
(pk 7 31 0x6b77e355f5ac3e3ac1bed072be4ddeb248538dc5d9f7f33557a0ff742fefc3b92474d53cc789e43ffd159262b9134d5b297ab75f526ebccab597dfb5c89e7527d60c3737fb90df529b08419ab97fc62478fa983ef185382d3f65ee4a0ba1c1d1f4d75c8abcfff619351f72e3566c495e76319f9e4e2c94509))))
(br 154
(pk 2 1 0x4d15)
(br 99
(br 159
(pk 8 27 0xebb7caa76f8f18937d18e1faf58396f6277d144e624686e2b49bdfcb1ddca44be74dceba688375337c34e51bbed8306e9f834e57f1b41569b67e05f0601df3d9bff7ce7df5dcc4965e9717ae2533d86bae97457d9d0fd28e679283249ec1719bc472bd537111eb594565eb1ca3df9e33a5a0e4e873bea9199ec95070fcdab6c4b9ba0af174af67c39cfda8396d553baa974f8567f113c9aa8aa05a741ceb10353f05dbb1b56865649fcb4fbefbc29fdb25e23338bb27d8d3caf455ef353b08fdf24bea24cb169b6537fb15583499360e6c983c931306c98adbdde748a6aa63bb93ed7eb3)
(pk 9 42 0xec06b98c9b7ed6eec82c7735bb4fc6f0df3e19e6f502beaeeb7755f50ad3f05d1fbe00cd43bc5d71d869ac718dbcfa965ba82a03bbc1be8be662ddb02dbd2d0cdf1ba038865a22f145c170ce0d0577cfab4d6874b8ec80f3437ecbf599812bb1c11cfbe194dbd0e4095aa98856ad082d72c61b38ea505679bd8939e080da187fb4de37732f138cf86ccc37cd27d377c931b66b6f168cc9ac46419d11bc93318eed3b03f5001391bce249b7c3fa2c09442ddf7a4d1a10d24373b4b93e5136c0b59067e74009b2a79306041ce7d6a9362be0b742c905de2cf5b8880b7ce865b581a2970cd7e36790d307d22b141dfefcd41a2dab77fc2de223b7f006e4af698d177426c5a499c6879abbb4e41e2baee6b9788cc452e083b46d1fbe8a4d71804aa8731a0a3807bbbe3268cf9a6c6bea5fb99b42e331175d2d727ea5c643786417ef6ec732a368ccf9e4193b3ae8b3f315ead9f65b7b16c08a09ca7c3943739358c22634fdcbc48a678369c6c933d9d0a7b705d2eb3359e434fe3b135cefe37f4b525))
(br 101
(pk 0 0 0x0)
(br 83
(pk 7 26 0x1cb9d5ebb954b6e90b5e94cb21cad92617bba51f7b9da72a9bc533ec2f7cf5fbacc0b41fe81f9d8a41877d5893bd3f1bd5ea5b2fcf76cacd89058ee63964b62318e9ec3e193b2b9fcefad)
(br 112
(pk 5 19 0x33d353f43c7bdc37adbbaef0862dc93515643a1247ba724aa1bc6e191db12e7)
(br 102
(pk 6 23 0xad3bdb56e498d824fd3a8a1790cd6896c2086cdf44ea5c667b152d83663438ccde599a2484947dc538b1f830dfd23bacc94fe1a28a6acf06760b)
(pk 9 37 0x2dcc6220914e05382cd9bc02af53c4729b0478c24a3ef146538267e39314cdb3dd77e904da6fe70d937a4c82c63fb0493678726cb26d9f87eef6a93492e7df3a7d8c86f51b7fdcf11893fade29c1390ccc53ebeb3d5eac61bc2c83cef75bba5a9b471bc4446674ee3c6d37b7d3eb606f31c7b253ef75b88867bef106f8fda7412e98a570ef29b2aa85eee86fb36240c1efadd9e6260dae743fa277fdefaa1e3caec49d9e969c57efa7de20b8d90d0eebd68ae341bf065778c10e2c49d194b9ec4fe0d97a039d54a81749d55adf8f060f6c79caddde9aa967c128ab937ae4f8d0f87d69d0e26c7d78eb848c9d7553d87e4df71dfec37b18e64d7049be6bd6a5d01c33356d6675c47fb8da09f64d3782ce9570660decf24f8d4b95cdfc4accb49a1ddf7f0096975c6f43954774dfb40e573c8bdfb1ab32694425ca81cae1bbe517f3db121f8843e04c52da995a5772a81775df9d53eef16bae94479171b94c12751995706794d0c96caec4929fcdf0ddb5077490cf67f649ab5ab30f9d8536d56c7a6b959e792a86837b3c3ebba755ef10d75dde55fb0f8eed398d2e7b3fb12871a55c77d6a5598c18755dd213143f0e8595ab63b9fcb)))))))))
(br 127
(br 108
(br 204
(pk 4 8 0x644635f33984cf2416935)
(br 156
(pk 8 27 0x35c28700b3e6cc95455fd126ff234bb560a90abd852f68cfad5d18f305259aabc68e43648c5d96544cec1a242a941084658cfa176a3bdaa24975e5499fb854eca241a468741563a2e028e467f2778cfa7752c685cb292b07cc839210d415464a2ec050a91baae667e77bb2262ca83a70d68be65972880724abca6ffb4e9624b24b37578f51ac79b64be5084b28761448db2a14d8dd3c84deb008da890acdc017ef3f78f3059a6d0d76472eb84c17251d70d33cd3ae39c082e4925f9414d39834390fa7960b86adc8d3e549e669e8e2bf60458b541472f5912554b84dca4afb1f)
(pk 9 35 0x1a7315bc14782dd7398a8e2c4855448ef3175f699f4a62aff9a9eb8f0a779bffcef205fcc7959211b564475e2ec67d04cb39d5e40381bda7ecb51a1ce7232cb986a29b9a2eea9e6dc465b312e2c60a66cd95baa412f779e64733f609f2af39a541c31627e43c6a997ce43859fd413af81d384c87226bc711c84d5eebb516528214641fd97dee6739eb094d1e2242c27e51b6d2c492ce75e6c2bcded12cf57bb12f8de4e71e40536732c951a2815316ee9c5b595177b9288c36e6e6e4b7be044413fcb1262f5be6594b7364bd71886e88b8dec8e65493f7341cc55ee09f8ca65634417e375e7a96565eaf9cc998c39f400e45cc490a1958f8c6bae096833e3028f2af6cbb2264c94c4fb95c6be6e3352833e30f57cdd53522299550f6e2d9644c1a0d62320d0f52494df3fb02cb229f3b0a2ee3353edafe1c44b67d516ad7a332358925aa87997b4ea7f5ebef25ac8a32c16c41ff38f31e62464ff89cd1f0e7733ccd26de9cf1739c4c79bb29f348e673a6f64f2f58656d4da66233fc6a9400e1c55c72335f5d9099fedd9cd3eebc14b29cff3150799a3497e320bf73f)))
(br 185
(br 166
(pk 9 35 0x239639884594387d1a6d978497f21f096a216f33ee04d25ba829e49438dfae7c2fb1a8f198888db56d9e2dc11d93fa3de55ec4a5d4dc26a3467f82f355a25cb0a885779621f7e8b9734156c6abcb96c8c0dcfd96519b3df30d9794a236d410ef735ca0b85077ad4483b38db971e5b2e72cacf7dcb2bd24d26c614aea649c989cd57df518ee751a8992b22bb540f573e144ae5bb07e2d33eb952edb479930e3f608d08d376ac2282fccdad2cf08a48f2d912d4ebea4057cc271792b87d25b3e8e222dd9a466506cf65ea5948957bae6aad8b7f66c9852b69897dfc88cff3a9dcc2fb6d1fcd9fe82754385883d9059fe4a78dd09463678c68379c891dceab9097d9c911b4e4a7f95dd78b9d94914635aa309dcff413a946a5724939fd9d73bfecb491704b64ec8994768aaa3642a09d4ff364a2fe5b719a7333e33f954ae7c695e4ec1e34ab13704dcd262967f793fceb9c7b2d4363e3ef317f3545dd080a39110e6c30e6ad58dbe37920bb7bb21182fbe38d466f8f061b3fa5bdde0e31aa3812bf5c44660d821ea77a0f3925f334b3cd4643cd520db9ed754dad4ead383464a2d536b64f22341b7)
(pk 8 22 0x13f1a3b84cd5f32534b6b4be6267f1f5dd2c00e234175cd44b34b0604b5c93247c1f4b9ba61a01f69ced399f4170fba8347f234fcd5e44b5b331ce96b6251f60d3e5060077c6197ccea6bd0f65d7198b4e6c497e1cfa83a0aaf5c9e434fe893b1a6dd9e11864261aaf22250fb0682674fc26778cb56cf29abc3b694906b4ed592ae400ee3be6b72831c9cdbb3f88867ec6941352ca137cce35b9e5836792b6b1))
(br 199
(pk 8 24 0x25ccfa8269258cd9e6f1c49a76b95dd9e22e3bec71da9ff1f3797ace2caa8ea271e39a98f4670de3b5e6cf4f84c55679ce70ee3cecb984de3830b454ced3b9ce653765e27f67afc67b252c6b3d0e1bdfe0b9a332fc29c4d772692be99b912ee1a176a557d8214b7322f373673e9f0e01058d91f9ca2675f4f34bf3608b59f04c72ddb4e9f2ab3dc7111bf12c8c52ee72fcb25571df6121ab9cbf2cbec26ff911f39ca9259882cced59f3e7439b354e73cb59a5fa7de2595ddfce71fef5bd4b2091114ecf4f8d97e3787d2d1)
(pk 9 36 0xfb6d1f2263375caaddaa4e7daaf2995d2c6f3c82c5cabc556231627563fde8d1bc87966933fe65940dda19b88de5945af22246f3cf5cd831137285a3cb2dd9fee77cdb4323e3cf1c38b2f0098a1c68354df319b76da55099aee9b63592490bcb2a0e734bb2f34b12f998b76e70532b348d3c9b76669418cf362622fd7d381f71de58931739a479b4eebbfc1a6639937ddc7126fd3edc1704dce715ddfc1ea3f70a5a0e7f05f683735c709068c837c41f5fb5016d56ef8d0e572a865ce532bdcd072fc175dca9fb33c2f9fbc4138306cf9aa416d95aab7a57da70fcd788a90b9f9cc12c4b9d0e398270817832c82e7f3aff6532fd6e943883e0fafcded4fe697da57de25960c124adacf414880d37989fe4a0d31d5aee7102e45cef138c32336ae39fd9799f8929824b2552daddb4d2fb9f))))
(br 181
(pk 0 0 0x0)
(br 158
(pk 7 27 0x1cb3e8f4928a02801c2b788cce336536ecaa9f3d88db40d0c66cc43e80eecb5225ab0dcd2cfae551de4ff0359f55c9445c9ada29cea555dc8f4d63367f95c767367d19b9d15a772b76f1c1bed462a6b)
(br 169
(pk 4 12 0x6f35ce591dcd61afb3f9e47a60cec1bc7)
(br 97
(pk 5 20 0x1eed57705cf6234f929bc26741a8cec97f78339ab4fe1ae39e43e6b)
(br 105
(pk 6 23 0xa3022c3bd6fb1a7dbd7b42b0bc760dde31b2c734d8ee45e397e12b796cf1bd9f433e8ef363dca6b)
(br 117
(pk 9 32 0x3391e28bfaee494fe12ab1190d4b5ad7a6919fdc9a6ae0c369ad6c12d4ec26d787d38a7ddd59bb69b45cc85631ab49c67c9c66bbb1fafbc25ba0b8c936e3b77471a125fa3d9e6b3083e86647f67fc6b74f50cefe8f28f7b6c02e97aacdc695df371e685e5506fee3f57e7b4f812554ffd9f7b46afb69191f6f79b8319ce20baeef15b8ee752aa7db4f6196135359dcb1de5b9c472fa9fd441904b93168d706179c6229beb837af06c69c6cf1cbecfe5547bf40d7f446b7c93b960dd4c10a9225dbb694fe60cf1e68c212f74551a3cee5f89aced6e64b114c6cbcb6711c9d5462d51c34ae1c65b50947986e6686daa18c3796b72d88842b2f169c496d2bd5ca894caacf674f9ec57b394cecd6f206736dd98cb16a7a9c6bd5c96e9aaf709617cd44c31e59420a132f8e11c18c41904f1c5e33b06c2e385ff6315c9ac5c923dc43367b7882e227177e9f29cb61793581277ff037351a973f4050bc924d227551bddf60bbc5b4e29f3da297e3e0d8dafb2a9b119fe4bf72245a579a158d6292caabb929edf6574f8cf02259b3373c0bc5c6a360bd18c49ad7fa178d5b4ef0647bc8ee6b0fb766f)
(pk 7 31 0x4dd05a6ce26b84b2fab56f9579d547298dfc760e2b7633d18ee60e886ecf6d3c9141f6dc23de5cee3be47937b02a38ad3fb9446e39318ee539a0666f28ea6a941799b4af924f1aee8297f921bb3abc174f9ec95eef16794caa33ed7cc26797306d86681ee48d195160d3eaf29b68493546ddb8e96248c9d86c37fb82477f61f)))))))))))),
(br 117
(br 136
(br 127
(br 156
(br 175
(br 96
(pk 7 23 0x3a44f7fabd523b8da8aafbe4a62fd0dd0679479f243256ffaaf87c4f7d62c679ba22c8b7e8c9adc5243c25b0aa5c3e9d49f453a8e530f8be2d7c9e42f13dff213fe27baaf91b8f96d41d1ba9a1f1d0853c9071b94c2f2fcd51b9628f79f2a63b8845ab319c43844f7fc27bc9d32c8fa339b87ee3cb916922db54c22fbcc1b8a52c87dd)
(pk 9 31 0x59e19cdf09fabcc431f85e957d14eee83ab557e6844381dab2484479abce6f1ef939b563adc8a579ede1510e3c2f51fac6185e877a0871e17e18b5def59cc3f4982f3aaafdbd85b4a0c5a2917f666dbd7ff08908dbd2acc539fad59f5ef7fc42f5af54cb302fffa3ddeaf36ce4d7ebcc43cc8436dc37717e2316eeece3feea3988e17cd663a8f8be215e6bb9e49e06c8b994f86c76507d2f91b75ecf6d0dbef5b8e57294a613ffe25eeafcf27ad9d7710986f30dd9cb2dcce1f4fc47163c4379eda96e63a8b16d5bdb57a2fa5cfdd70f8ec2fa27327fdd43e73338e6a629cb3ef1d49ef9aee96a27a5dc5a17979a4ce3b38b694f9a23392b08e43e5f9b0a8dc78cf57c0890aeeadf842fdbc5f9288586f588d1e7ff256649a899ce4d0c2327f776d0f9ff165e63390cb970e46d8f9909ca5deb2f59e886d471e9c038ad9954eea4fc73165f93f3aa2c1ba9f278f9b39462c5a5fa243e688f58f2dd45bb1d3cb6a7d3f2daa46ffe19d2dc55eef2fc8baa338f445b566ff864c9597e1151961fa986d164637))
(br 167
(pk 8 23 0x460dea56610ba94abc59ffc164f0463796dbc4b93d01d465b548d868f896374ba530d2f1613c9492b7268a474897154281cceff854847985eeebbd5e79c23ff6611978f7c949f3b566d593feb2cc9259eb926b68ea7e5c9fade0fd2853a7c7c149b8f03f2eaf9529a42a3094a497da1f548fa30a8f1efffd48faf621b4d61619247a0140e1f02c8c945426675f9b4953e252973)
(br 183
(pk 7 24 0x1b9d6dea3524a0f519d4a3e388d97b996c661d22b727f5e39a5ef8bf37dcf3c3a3436263995294a8741f6dcaeeb8cd01c35b5be0b51112511a5b9b93c1f9e56e1362516f8f81f279b528db6f3394d857719889d8974705d03a0ad30599dff604d500b08cd9e30b12adf33dbe94eba9984ec016d57079ff1329)
(br 196
(pk 7 27 0x12924428f5cbe42f698a724d77399660207c6f0390c1bffc1bcb36116745895b708cf0995ca6e91999c4452af0aed14e1a6d849596eaa04cdffc8b9665e1fa8f526ab1129d875c416eba8c86495dd9e6c1f14c799c3f0eef56136b9a0a1d1a0f5b88a8e0e8f96c4ccfdf0d9d8b3365314ebb889aaade2d079fe62a380f444f)
(pk 9 24 0x2c7631dab5985e9442ff82e6700a8ecf037774e80b2bd28dc43340bbbb7c026747925772caa31e6432d92db77d6f446c8a703a3d283a8b00e147adf6f288ddcc1b928e91146588bd6fe82d1edf10e5ecc1a11a3be9e61cd7cbae113a01338f35f8b292e2df56d5b9fe31c021ac46de620b5188577a39fe0e6869f9febba8e8e534586f5e5480add1e675e600a523152eb916f9287be2ec9d73318cd604a657079fa5538b3cbb99c7a0b29b0273254dda52252892b888cbf3b36112d844a70fa39ede49a2c345fde8e8c4e6b34587652945f13ca96612e0b2cd7f9e3d459cc372a4e9b4ada45aa80b4b770da2d8926515dfc4789b5487e2d457c2f45c52a367add17bb0dab84aa3b4aadbcaea35b9d89edf1f17706e3455de6c3e8897e0e97e5b114d578a9b62388eb640d1137861180e6a83709fe230bb7513)))))
(br 108
(br 154
(br 204
(pk 8 24 0x1dcaf8f31c9d4026213002eaa39183f635bed39ba4d96e6614e4a455bcb74399d2cae0b98c95fcf9a30b7466873614e467f254af8be543911ab7a8cc466b70088929742b0e1325ba8ae760f74cf85401155bbe32e9e564d97889fce6a3b6a4364a38b6ae8f876adef59740b8f83f6e2241ca9dd0f3f8fee67cd2fa4ef74ac4dd071e8047553136a2dcbbb453ba4ef7f3a5479b8d25f1fc7ce9713b2c67519)
(pk 9 23 0x1da1dee634f9d43b918e4f75d1765c94f76a3cd48ba3273759a1cae332cce4ea7b9d52a7f31929af4db8c35d29cb02d78e1cd6684db709b54f8ea6a2a94ffb1916fe4d964b6c82e3a8c8f1865540239bba91796bd0095bda8a92d28be749472ec422a0515bfa65c6bf251dd3c43b10859a550652cd97ff70f31974d2a92b9e33623098a988171f03c644f1657f2c9fb83d3c9d667f6f55934b7acc4d84de4a91dcf8f19653c9fc88630f9a28e444983ca6d4260139db86b527f0a87adc97ee794bb44a1bb73c94c441e334399c32130efb7dab1c66b316b6f14e872dc3c16393c0b0e1e61e13755b4da44b77499ae8e9878b9b7e45d0076ba5290e7499ac71384295e681e10a78cd21fb6cbfb863c3928da8e7f95bc3c175d2a895e43626a2ee8e4a6575b864c7d915d3e4aeccfcef2caee82e134c9ac716a8d0e334fadcec7496e6fdc02f5a5c5db32dd338cd16631ca885d963e532ca41e68653f369db571))
(br 158
(pk 9 30 0xd9a8f24e0fcf8bb3187223175e329ba4ade790f961b758ba3badb963b176941f51c027f9d633550ba0fb50b4e40bf32eaddcaaffb76007198eebc31aeb993e0f131a83d52540f0e5a8eb1308c04667f4f3d71d87d6ca931a5cd1a85dbb926029ccafc62a4a84734eeb981e663c89804171d8bad579c385d368711bf8b378c2de231c86c1203c246cb6553d3ce67fa382c04f740a010998cbb459ddbb8135e2d92c96d4aa8b9b1ad48763e353a6058ca93c8144b790f00b3e1f4ff93917c897f446f58d7a12593c791bb325f74978b47849ff4b16cd84dcc9cef45917ab17631ceff940eee87e977ac7a7c8dd982c5b7f479dee69436510fcb4f9a87e1b4b338d094c667f3d2593dd7b41fc1eee0b9b7ac8907ee6a93fc959774a3cdd72ee7975daba11cdfd550e67a6845ea2cec7c9f278aac087d459127fa7c943e5754ba113c79bafbb02ff1ed7643b259aa1965739017eb1f3d6b3755e44a892a554d8d99f14dcc07f528b3673e6e742a136cbd161f3a6ac62507dd26bd731b6f138d095d079a318ce1c333ca7d66f5abd0ee90082e1e6d1304cd577438f31d7f71)
(br 166
(br 210
(pk 7 22 0x7de6330d31bd6b74399b67619294ceb06858884e16d125af3d64bb507a9b8b06ceabdd32cba1b0bb39a5a2e94aa1338c77f487fdc8b19b51d5164f17e57968d1dbc62375fc13c7c639668312858cffd3a48b9b83e27f584ee60fbb744abf3ac3f096f313ce42ca3ab1cda592d16c8755d3ae6cd47271b4df23b0798cfe578707e2db38ff455217c7c35172fca2eb3519)
(pk 9 28 0x1d97f352541425c09eb0cada62312b99b058d5fc7f190f08de9e35f589ca0d2e6974a59faf92b9b21965e8287b020be8423252bda9cd6f1618d0eff170fe32731b3a898eb87a0a135b8a72a81e391b7c6fe1ab0cfe1effa2c26b714e63a626e95f3980a54350f7ace674873e9e1e81c428299d161f9fc7f631c80a04ff4f7f8c26b75d1a9d87c0f98f487e733acaa7283af027639675a3c8dd1767321096c50ec305f4cdd18853620b225070f5e9670435e758f50e5e64e1ea830fc23d994dd749ccb11d6ceba2fdd27f1e3972e0265b49d2d4395b87e69259392fa52e672bda8bf25d78f865b6341bfe9fe31d86512a42a81095b87ccbfdc8dd1a13643694a0c54731f98d499cf70ce583f2f1645a5917860b1b7f466ea65e44ff8bf53511099c3ab775d5f2da84c4a359636760d049d444b29884cce6a8b8ced))
(pk 7 21 0x1122a9d5ce53ebb879838f37d4c9aee9f1686ad9b4892b86a8c052ab1821dbcdd6e0e7e46d6ae28b05c5a2a197d3d3e66ea91e1ccb7375f80d335fc38f24b1715e94d48c972e352db4c05518a889f35b8b4e44f578d52a7d0e778c99c9f237f25ed5169ad98db78b5468b2b95426448e8b634ef197753e36b71f))))
(br 102
(br 146
(pk 8 31 0x2ada0142e55199d4ff7f5bb0e87add26273ac86396eddd15f6a0775c1a3f1e6fe8cddeb7369d009b36a5319ff0ebdc7a1fbfe7f367f9aa595463ae2e3e1fcf3368f8a93c07cd82edda8c6f892cf7af0087ea398c88625d111cb69b778487a3a7f230d85de90f8ccc69f6ec464a356ca9873687c6427abc1ee62e84319e5b6dff058d778e2660cea43caf07bfc3643cdb7f258b91a3e2a0d7f75517dbc3fc3dcc33ed4386db9b4ce71318cd0eeb152347a719fc1e2bf787e492a6dd171e62bf5c9674eb82cd)
(br 160
(pk 8 26 0x5b88a0e74832ff87d6126cb12ad83e867e41a87b7cbcb73609e224be2e64c6192429f2961aa63f4b696eac5c1b2defe1b78c19779d0d8429e3da51c24891390d2d6fc4c69f7555bebc214965f4d3a9e3f192e5bc49ed1125bc3f3a04c787524ee8bc16dfc6c77c4a6ea925ff4fac99fe71be34d113a98c79ede04f5c75777bc36fe921b6c44663aa4be5d736feebbc78fab6ed40e474c644b6fe5030e3e9ff5190884ef86c1f5e294937fcbd2783442947171ffda32173ea7e5b0c323d1a8f24bbdff1ddbc3ab7751f)
(pk 9 26 0x369264a27ab780292824d9b79914769d49113c04ed5cedd96048892a0a872ef68443a041a7d48f7e09e3ce5e78c611f7711661b839136bf87d3a1b6ddd84f17c64a30be7254396d2d9c5dfa59ff2a4d88c5f2a432922a6721911ff760db6ed49c73d5bc67d4aed7813ada073382433b5cc2ded2ba8dbb678e8d8247c19b5048e6ec953e35bf795ceba5388bb8138c199b3a7f44619d3758e978295e168b97a963bebdee595a929a7b6f2b8d997f0fc6a326199c83266a57754ff3a1b3adcd171a80b6e0f34b7f31928fe86234b866760a1edf2590d6e630330e631e696fe1b4a1d66c772247e549d48c3654f707e3a6da9be96ae441b3aaf45c7c430fc779b6a4495c78dd636ebffd71f1e3718db5d3befa0ddf6bc9734ebccfbe1d4c9bc41e5d75dcc3a6a723184c6622116a5bb704d52df111999cd467688b8e67aadc3f21ede69a833e6817b8749e22c6e97449b89280a57e7c142ae61f2bca6fb790c4f0e62e2245edcb9578889ff50b6e61fb9b9fa965727302e6e533895fe45f50c5aaf3f4d5732f71b7cb1ea3cd5b913c7db639aa5177b9e9ebd153a5c3fb45cab8c686bd2dd3fe963e398fc24156db51b35dd)))
(br 174
(br 96
(pk 7 19 0x7b957b94c786e5917cdd1e21159ad49a290b0f1cb14cb93584be54d118d34ae5bfb954fe3a262de69fd6c8f6a8bce3c7c099df3474d9aa1f2d9e5fe619f0f1b53bc7cf2125e6613a5b109aaf9aee7f3caddab77abd854fffc972d80479be6e92b842b5669ddc667f57bbcd55bb0a325dc3ea2434bbaa17b56af351395278caef9878cd66f5965774f2eb)
(br 84
(pk 8 27 0x1e4a570be23deaf5149770b9a9eb964b25bf476b34a1dd141f0907abef912940e19eb491e1f5944794da52d57efa17dde961eabe82eff8484fea4261a6cb2b3c326a1f11afa3b148bc8903f1efe2783f614b0d85c020f0da1824321097c3185cb2912cf1f354d75814f32efc21f1df74f5a3dde4a40e69f8427750970b48246dd1fcb3bdd5eebe419672af93dcc3d679aa53049653f8ebc292b732f90bc4f4b775ff77a0f7a4d8b)
(br 182
(pk 0 0 0x0)
(br 72
(pk 7 32 0x19ec09a5852988b39544f25ca4f2eea592aaf82552753e6274b10824d4444dd29079c9eb3a791dfba75697d5347cca65cd3c3a891cc6853a626e948bc764bef9f38b2597f092e7a0b5e9163e6fd98526a9f7b825a6e939bfe7493877084ed28b2cd4c16351f5ec79f51094c2f0cb0da6f97fcf5cb55f1199c16bd1da2c3e3def)
(br 161
(pk 6 12 0x5e4e07d270b04a3c27b36049c946aa3c242f4ba7c976b5202c9cebea8e69617c2c2f02cf4765e72eea139650d398e80af91dbfe328b)
(br 97
(pk 4 11 0xec532e0f100e448e852d2b377be5d5)
(br 90
(pk 7 27 0x1ee6434b9fbaed315679b62e9e484027109e0f739f8c2938889e54731309f7a29e78aa27a1bac73f71cedc3f7bda696b336c2f2901e09c2a5fcc348e43f9f9d066e349485eb3108cbfe348e7f377b3873d30bd66fff6842ab480f20773c25d0aa7dc282e6d9867ee9086fa231cd9c09d37fd7b4dc299d67305eea679f83d9ed4ef34fc8f19d93fd58f7963496f8b)
(pk 9 33 0xd42a796eb93ea074d339e5d75f67ef70d09b3d34e2d3224542f353d6a60133836556799d3efe92bc9abdd6e159a57732d3c261353425f77c1b7925b555f0d75caa717bb3dcc85dd60bd40976ff8c318785098249fe04db36df67908bb6994cc2955a6e929e17fc3d5363c1a67e02cb6fafa178232c1e750b804ab2e37f0c5879963af7ca67a353cbfe231ea2cec8b192cd2e6caa4328b0bca63d4bf923d2e8b3f4aabd2257d290f2f5be3679a735d65b25f79a90d44368b825ee135b864cf2dd94c9b9e6a4ba56278a6ed2df4d964db3740f84c3ff151370b7ce8d97ad7d7fdab102b73cbbd03be456f3185e4d2f7151c9abfeb729b3c74345b9b1e1b7c6719d6eb88c26ff96c353d45d795bbdd541d9777136dca43665b24fd0fd7d3fdab7fdef162d9d5f2bcc5516291973))))))))
(br 160
(pk 6 22 0xde380a4a234d7323a4499c7a4fefaf91e4b52e23d2eee8d0bc46424def5dc9f7747c1f83a2c527f)
(br 180
(br 146
(pk 7 20 0x5d1861643269b1f119d3cf2eb07d7bfe578b6cc2ace13ba53709d957b8817b93dc3e9afe118f4e8758aa55fc364d8f8048696ffb10f216630733dd9308e8b4cebe88c3ed2f17cf747f8b)
(br 152
(pk 8 29 0x23c4f5f59ed5a1cfd7938a8e96d32bd926a4395758eb1f0abf8b9758c8fe97b78667a2a6bdff788aa3d85cc75a24af47fc9dd17a2e97088a923ee870bbee17318e2121337c7cf780e4b94cce2bd214eb745ce9e0bbfa714073396c12961f0fbe2398c9384e6957c1c5b4b0fa0e7f0b33c39848a99c173ef702c8864fe333a1fdb7afa97738b19e7f1db90152ddd0326a2296ebb35dc27f97fc7f2ce7acb90515e910e96eb47c5c16350cfdc261f22c8ae83e132a96d6e7f1fcaf8b1)
(pk 9 35 0x19e3fbdebc86eb1c823c86963f5eeb388e405353e9efe087170f95dd61ea1caeb17fc7f5f40545d2d845b72579991ffa469d7ef9b7349a3ba3e0e579924e1eacf362ed7989e44b4c123a55e201c9dd992694fff2dcaab7e123efa1f810e151256194389e3b8b66a2e75b48a7ab021a2ebb934cd9414f4362a1f4337d3e5cd79a88ca72c75d1dcc072fd21b9bb2efcc586311f326584e566a8e220b9a6fe1fdcca0e1cb99d62a6db7e6a8e0bede6fdf5ab09c0f96bb9a9fee46a965b2e5788f4be963f226e87f632f35724bb99ac58fe13d1ec30c9c43d4d22d2bf0a2ceb2a9f7c735d2bee469f179a389384e1b34ae4fd13c557a8b83cfe6cc8c79abccf434cd9711b389aa0c63057fd075e68b04f365c464d2af9348584c99395c16311f5cae9d2bc5e389fcf723663f999e5dd)))
(br 96
(pk 9 30 0x1163acabae3a9488bc9ef74b02556780a9f5989a426aa7cd50effacc325b8878e617645bdefe10883cd6a5567be64e08c6cecb523e2c957267c14af3472b3749d25729af774169d5492baa5c721d78cd6e53758ff1e0b14cd2bd639384e720afcc922771fa49b9eee91f66448bbb210bd7340534f41c896de10ad58a65c290ff354dc931e7ad72eb1eb78d055377778e156a3fcb852215ab5bae87f8729bbde2c425b5e6365789c8636631c8d48916264a8b96c5b842212ffaddab7925d6e044a63c7f972e952dc972f63ca5dd3a842b626114b919d2124a75ddc9a2a22d059a5b89b027f0a55443b32bc25d98f26ab78bea32dabc12d905d9f8f4d64bba87e3bfe97f123c9aec87abdab3c86a3652fe3c5fdde2109f1c9ff72f42433f22e8af9af9bc602adcf4f07d7f78b562d77954e972a94c47167756e9e4c25283aef2c1989dd5117880a5d9a0b2a9e5774f9fc9af73c94c6c160f133a3f80f7b8dc794aeeaf2d865ab1d3ac129fc28d4524a553fa7cd913d857fd2c3bc71f)
(pk 9 34 0x1263c4f9c4fe6d4728fc70d8bc192a2736553a824952de0f4b19975e409a5f1c66090c8656362a5d3fb51b7668a9de30f3c73a79c4266a4a2d3f8ad9a2eeb22f90f9cc737733f579a8824952c26f938cfc398f51e7f4d0fef5bb0a5790c5f63eccdb7c912d585eef292dce8df219d3c5aef25774728bba45534e3bfb0a29223a1647b7c422782495cdd7987d2da6c2a7e737cae42f4d1d13c1c2e8d6cc493922bebe495728b9d69f87c1b3505879189f9cc3ca84fe19f9d1e3b7022667945c3ebe89df2237ac53dd83be32ce3cb3df25cd30dd2b3099eb4874349b16ca8cc43092baf56e22e967acdee1e5778e1e39899842c320794be43e0525a896643e9d5076de74f1e68738a7c94164fceb8eb70c99c52f90f87f69954b609353abba44bacf74bbd854fdc7af0ab98f6ee30f742bcaa2e02a039d5520913911d0b66b487cffe221a7f1697))))))))
(br 115
(br 169
(br 167
(pk 9 30 0xbd5a977e49ae6c2cf139e315cd4aaa6e4af59cc36bc052bc886b6a3cc05113fed14e795ea3cd67f2e9cc377ad3264a5795c044f4b99dff2f584be5edf4aa138d06470acb327f65e17abd24671a2cb865e86e3f18589cc377fccf6fb7b6ee9db3bd7217abddd05929fcaa7b0f0c43dde4af8d1e7302c6f6e673d6cf573e3189b92e4b8dc88c4efb7ccdccf4b9fe0a5bb592ef5f64272511d6eaf359fc45e4792b888c6ddd9b2619d6fb4373fd86af06eae2baa87e734b8a719ae4339a7b10a5204fb849354adcf2337ff684f6b62abe2ed07398a716ae42b61a5ddd0dce9db0f227bdaf05b0c0514be34bef81e77cd61856c97c80bc70029483727aa5f316bbdff69aafb126d79739e07e52e6f2e0eb5ed456112aa8dbb079462b678f72fdb0a43735a3c6baf4a1983db75db25651ae6dd5e6d5505eb7d6796e943f59918bb6af4bbe42eddb57adcf6d619a5e3c29c2c0b1bf54b265937f83c3493110dde476d8a8e316acf0bd2e9218d7f1c4a24c9ee66f)
(br 175
(br 121
(pk 7 21 0x7fd9feb85c75e7a61bdfe2edf2b2b77abcd6e6e61bd30b4ccef9ee8635e40aaf8d36b7fd5f5a61359edd93e4de9fb8e1a676d8d69713a0ead6addd5c9a792af49baf49ec31ffad3127d009df5e37)
(br 101
(pk 8 22 0x36c5ba11d280326e2d4376f68a4ddb3cde9a9f86f2d2ede8da02b769e2eea6d59a7af4bae6e9ff786f00b69e9e271da495e15df437b6cb83e9d54fc4eaf13f6d021b6d34072e9e44486af54ac4dcd898622b0efba5d3bbb55ebebc61bd46cf1e65d09bc50ebb88d40baee60dfd94d1a32f378a53f6edec789e6393dbf99e1a7f3c7c73ba1684d721588dd3c6529767bba5d3f954e2377abc7621a678e4de2374f1a6f897a4e7b0f)
(pk 9 28 0x179e1534790e17779a1979d425e7df847a56c5aa6127837e1c317584a7a640739bc7d7a8c49c1f9aac327daf12b54807ba1753fd31b883e107bd997a5ffe666e12b6da1bbcbb5a3fbbdf3ad315371b92b19be4da2b03d769fc75220dba9ed6e0f37869f22eba8de3c62ef2703d6b70c751f8f59746fff174b45d00a0e7f0f50db910c437520eaf313fadc4fde4718a487f9ccbbdb429c04dd68b586ffa0e3c61ee3927ba3f8dece2515f5a5395a1e7f248b49e1784423948ed3f1d56f34ba4ff6a0e3c6da664d1a7427b0f03f8e1eea11dc4f07b8e857caf7fc2cf09e3ab5b3409e125764a4296d8c5fec31b42f53ce11582b3b3eac311bbc9dab08e11eb7ba3fd5aef1b837ff8fe6ab39747889abdb67e3a8dbba9206e177924ce1361f1d6ede90e2192bbcda6ad71cf6e675cc33f148055a4a14910accf379743437cd0577d18cb9352e623f3683c955ae61d41eeeed0ce689c96dc330d4fc924d37f1c19c26e971ea7f1bc5)))
(br 163
(pk 6 17 0x1ff7706fb4f6b9675bb7ca49731d527f56869bff6b595e1c8dd5a69ed7ccbaef611d0f089aca738ead1d8d1fd523fef339974276734eb41ec941c67c3f51af9b8c2ce5f)
(br 179
(pk 8 28 0xd61bd88c42b78889d45f2195a1e17bcfa49b8dc47c5c308ed607c384e77d6fd45d078a4fe1d44c6e07f6d0ecf450ec1c760791088088f430acde1747444762ec1615b640207d6b5bfef46b554b8d6e6c207bb6378499d09c57d49f84d9eb72930cb8038607b98ff2f802d6148cd854fc4423db2b4ec4e872b974a718b8eaa2a8883dfc45ad1a11c0231378686f5e3c4fe52222b774d6361ea057c45d54af9552de6f2b924adc28eceeb6c3706e13430be2f77837b5b98d613977ac63c715aff2a18b1f47a6068880546cfed986bd3f7887f6297e39ac4faf15ea9b9482b678a5de9fb8e8a3a6f1160e1e0dcaf537b99db3fadcf2ef5782ddd615e9aa5f67)
(pk 8 33 0x4f5b8c29ffb49e5d4d6f868deb708ed518d5f36c62277a5e9dc63de77d42c30bd86b451f75ff0befaf595a7fd8bd6370c6a14928c775328c92c21633d72493fc62ff7a5d7ad7d2f456e6e2ec09b8de3c53972b43f8886f7a2d2abfd860b1ffeb250d9fee46495c6f00b17ad522d36ddf467ff6e85e7fd4c53972f70afa5215ffe2980b981a5dd33c5fe97059cf8e3fc7e6109cb71b8e8bb0136bfc1a4906f6e37b98ff9a0d4d7f1fd1bd1985fd0f2bc922d5c85eeebbc2cb73bf62497ac5d8063c7319a7fc709c562aba167826e7a79cc6f9767)))))
(br 99
(br 96
(br 218
(pk 7 20 0x89be6fb804af7b057fd502fa99cf5af37897466d437bc9e257cd7f0d4e865ee506790f5014ff72352761437f6c8283d85091418d5353345cba1310ef34b0266bd73f1a9729fc513915745d191adb9173ffb993054b866579a522e8dfdd)
(br 211
(pk 8 25 0x1b1d4fc456e6b0de31adca4f2bbbb24b367b12f68daddccbaaf59d15a77ba7af8e5d0a67e3d8993f71ebc962957b3d773c9ec0257cfccc29edb505b3476ef56e521bdec23852e86f7ace9341dbccd7b676cde295b92fba33da11c4e3d6977995505edbc86fe39b4dbdb3d9aa6e8f5edc2a1cba4a970ac666d9bcc84c9a4d82bb6e389ebfdc4fce8668d936dcf6edb8e26ed76423c71b439e671d3f43ddcba36cd33004675e1b296a5532f136dd417eada36497c6873565e1d7b25ccdd916f6cedddd5a15a2e7f57724889af8857daf1846bd723dcfc1d9fae8da77dc6b358509)
(pk 9 31 0x7bade5bb24a3a14d783bb7b600f1cb9f4a3d4bfa632e92b8eaf1ca5856f23dbf934a722b8e363429e7e2dd5fee260a4cf1537c4b9f7779eddd4b22467b5f321adc3ebb23d8d9bc35bb0a5a892c6454a3514a1cae3976434ceaf4156f34f595f726a19f6cedcb9eb96c2bbb4437f1c6d179ededfb8de7476d6fee22dda1cbae38e9e35e2fe934de63553bc9b5eb771c744c15baafe0099d2cd67f9e06e29c66325642a8eddbdd1757f6c3a4453864ba9ac2a7e124fc3b97b03abd495adcc619bdaa15c8beac03a5b52b82409cbc861be8ec90c8c7ad1a9fd6b3652c5f0df15f1ad5bcce2dead092979a4ca976d8514889b43804aaa3a7ff50f6569b219556efa8088a1cba670cb996ec94b91a3773fda56e14af13033af6d1be28e56e132912cb0e8ee9bf8e7769badc6cfe1bf247f1129c1e54ab51f798d69f4bcdfaefcfa97c7d4be32609948478aaf15f3f33141a7e279610ca464af1ad457a5b51a9e63629dfd7cc32dba1a22c2848362925dacf139ffb777)))
(br 122
(pk 8 30 0x4fc4d05e2bbd22839fcd976c1653778a4057a6bcc662bfbf78374af4fa27883a6ef6cc9afbd1c89f6dc270b3beb4a66ff77693f1ef35c76146a75db36503910597620eafbd35b8e19fa85e93ed4d755a74476c4eeeb56ec6a9fd78641631d0c5e67bc97d4fd4517dbe2ec24efcf617dd773184c72436edf54fc6cdb0a6bc6676c8612dbc323a76edc5db8e57efa6facef02c2f5b8ef6cfe2ed24225a0bcd534aeb1d40ab46834eeb54d3f8a5f5225db0addf720a46b6a0f176dbd3f1d279734c5bbfa448bbad0daddd4f21a0f056450727d755abdc922d1a8e4ea3a910d51af2bf767b9b5be2bed97218740edad3b1de2b5784dd56f8cd453f24fd46b343b8b65c1ded5bbc4260f57a2b7caf9a526f)
(br 118
(pk 8 25 0xaf1d164cd8e4052ab7cae0f2e9de751426f715e6a6ea5d8522048fc86367bde7eb1113d9e0cfbc94e32e95dd79a57b6c723515eee0f1784c321984e54e4a76548eef97bd56495fdd2ee0f1d3bbdf3f25b584e41fb72e6fabeb768441b77a80ea90c9a54b2bf6f5e636c44bb3693c8bdb25f1da8c7172ebee7b8ed8e2bfb6ce08b56d4d6f82fea9de0f09a6d7fd44a05017114d6ada3b6f97276b4de37c775e577f)
(pk 9 30 0x3afb86f14bd864860933b993b6db09da9f369f547bf58521bdecd444d3f990e0e41c754b1b6863dbf4d65dfe64e1fed2e78e1efdb0493a6929d4440a76a7e3b43864124e0229db783747bb6e58b45dab86d6df6d3f4d6de37b9b9db21fcc1ba19c9f997d4f9c0e1f8d52fd641cbb71c83dce48ea9d5bb954668a7b37812f7272b97524fe4fc967b575689ea24494dbe366a6dd4232f274d12e0fbeef4933827a84df490ee17ba7752e7b77f664df4d0998c94d93a9e5eb76cd4e435e6e81d2e277addff319ebcf5abd2ed3cc2b7d341f6fb5c70a7037b524edc5bb89205365de4ba512fb903d69bc9370992b6f41c4ed49598c6cae6ca1cf6ddbaab421aa27a567b0cb02573f928ef5bc89b97729cdd80875ee98e55513382d0c272ee2d57a48641e8733b586cbb72cfd69a073da2bdcd6ecc99c5a379fc43af71c6b9af42f))))
(br 92
(br 211
(br 108
(pk 8 21 0x6de374b275e35fe846f64bd32dfd64315d6ef71f0dddc0f136ecaf07adc4bb78f1bc3f6995e865bb642734b721800e3e556040526b64df95cbb85cf77f96f32638d8e333dae95fae7158eb73cbb222431e60282e7b199b6feaee74daf5bfabb84c29014398cdb1ff6ea3269dc28ed9b4d439a8049a94f63a3522123fa5731b3373b6b337d0981654eb1c04f6ec98a4663a2b8144a092351a1d6e763d8246dd30109be325438c4af5d3ae093d8d98ed43b50f7b4ec5d2199814c52721928e87a6894df3f)
(pk 9 33 0x6daf6b7cc5abcda6febc5770d4a44cda3e71c3ed94fcf9fd44af2443091bf96c58657ffce3ab4523b4fddf9c44526ec364bd84ad8a99dab4c4aaff94c92dbcaeddb3d6e351f3654633438883d34c6efbb247b130491c7cb56ec445aaf298ec2b18e0969f74ad0adb6024d7698bb42fa95fdd838c47777550804f65d26f1cd3d6ec28ec50db7b3c8cd141e226ca694743315f4639bcf711c2deb1ff291a7b46c66b75183e11defc5bb09907cf37b0a2dcdf34199bdeb3fa523d8987907f7439771b0936856975e57935db61452beed221bc2b9f8ffed61572f9add5a149e56e9fc57ca5a693977e39740b42ad1392c5bd0fa21ddbbd7f97a6d52a046845eb53b8043e6f6b402e38d87c669fb6bb6f589ddfa5de6e833bf00bb66a363b8495aaf7afea4510e8c2c871c7efdeb97ee7d52db219852d53f3df0a9a35e3aa4da04d423e0a5ec1213fa9df9b45654e18fdb2a1b92f6bc5e7b43e968bebd30d47d154d8c78daaf6adf313b5774dbeef594c124fc4ed6d373))
(br 204
(br 108
(pk 8 23 0x568fe5d1c4bb15cdd7a8711928328a1f742b1c66eca8111b529259d5f48a02fed5ed0e31cc6dd8f26c8a52c2863eeb6e86c042147d2c6a1b1fefc363ddeb381e432eb7639f4290f814c29ed5e7e3da1d7d115b9d3c32efc057375933b114a4d57da306cba257b4f60f614db2e7e776bc45b749676121d005a8d9c400e1ea2319be345079ed46555b86444ffd71fc761f36a5198ba46016a546873d8d853856dded9dd6489deb51940b3a8be47faf73)
(pk 9 27 0x3c4626b3f0483791c6b1e576ec4781fa6d72f1b1ec8f6a8c270c7c7e5720f23c0a0bafaddb3edc624c987c3f5b9c5a9ec1751b3ddfbb6fe4523db767eba04da87c7b9fae4d936c4ebeb59b41e18c7c5c2847bfef42c5d177e4f2ddb9967a817ac6f19f1cda291bd7d220c5b7e4de710782ecf5c89c66092e8bada0f4b18b4f19956cfc4464b1c28fad1858d7d66d9d1b6dbca6a3438240faf4abb63c169f9db6ae55e3b88cc43d6b53757d139746237fc93f292f4c6af8c5b217c25eb10d4c63a882da7dd04cdaeebc445eb6a7e9546315851d89c09ef5a976bc6b865f51ea65ed5f0491e335e6dba8745414132c09024895585679fcba8bdb2bcfe162b125c72bef53f359c56e3591e2b3782ddd36c76ce18b5b8e3256ae5c76de1f1f511b576c866f2bdac292738e120b73))
(pk 9 32 0x439aaf1b832c6e84d0678c6c71093d8124325002120b54add7a17abfe7b1261ff728a5a19db7f992946e6cad0645228bf45fdadda0244336eba7fb41b8cadce84e23cd6e3b2ecd71fe338cba0b8f3414326debbb2f8d0e0f3fc8ac61cf6db93529b5167e963771c7633098135a051f37a2d05c32a2730580a62fe0a426191d2e8dc09daf7774051346f44ce4422cd313ca58ff30b14a4b71f2e915b56e5d28fafdcc2bd8fe6721f6c273b1b802a60dc1e5d1171cf6178483736bd975f1a683e7fa63f97d22097b974ade55117c6049d864e2f7148091baeadc97852b60e4bb5b657af48e3b75b726d07d46b57a6d9288f885612baf06f4a8af5b980ac3510df5a36d5fdd3ba6b672b51e76ebcdb7ac0f15ae56edbc667f4d4fc8e8704f5e378a415ed2235bdc7f948be4d1b7b8f845ec299609e147afdfb67f2bdebe38d67e2e5fe337d4526f268ff1e36291f5dd2f3479039ddf53feb457dcb6d11fe1495a5e8fde6af05666134163c273fbb6291b427ebfe81ca6af77e162f91e45dd8ac401e3d4f63aed8f3eb3d62bda335f63ddd36d8571cfe0acdf07cf)))
(br 190
(pk 9 28 0x354d4fc6f0563ed36d0de4f754920fb147a8ae415d5f1afea0b07d5f0700afe11ca40142b379fc3489bbbf619c5cc888bb6d5f4478a41fb6113e3a6af755cc8c7355dd7cd8afa4fc6c3e9adf1583e89b9dd2235dac30f18f13d7d2dd775aa18be0dbee9ddac775affcdf07bfc279ec47116d7fd861636e8d693f2bcdedaed0b7c5cd1afb15ee2936d465829624beeb6b386762ed9d43e4377ec309925d5058a5b780a7111fd64b9ad5e6fc16aded9d77f92eae363167daec83f6ea3118d44c2b188b7733b5aae452f8c0550210a1790773364e2dbdd957cd0d99c777c1e675b7b560175d773c82bdf25cd7b63911c89db1891870d5cc230595c3f218c77d4765cce0eed626b1a03e3597edb76231b09ed117b02623c0629fec70a0f8a42b33847dfee8df3bfedaf336cd462ff33cb8daff6b2530a1b0ea213ea9c1b722886a6be6df972dcd62ecd064a497f8530e0d71a6e05e18c6bc1a6b7308fddf708e0f5dc172efd936c2f4ba89c5bedbce73f27)
(pk 9 28 0x1892e76c243d374aaf70a59dd5268ad7a4916a89771798522711db5990a6287d7d2f3431db319705c25ff24af547685effc92c4867ebd6712abdddb6ed44ceff1070082e192ecba7e295487d45b68b5a09388d9545dbdc35db0f9245ab91db7deb7c9b6a24736af7ba4b9fa6aaf5444c0efb6432e85f2951a5cbaf40162a05dd0b02cda191b14cb4b9b7dcf9f753f64955cc338a60e43048bb3d3ce6311f3c814cbed96238566fd7aa0432eef7e6d0583c0239c50c88bd64911d7a6d85e677bd7934f74d45ca4f77322f6c29c28e5455e0fa6cfc0f5784819670aacf14a9ff87cbcd0c1f090e412fea7eaf36c76edcb2a9debee8cedf83cb3a242e3ca5ddbbe92c1274554ba24b73da3d616d3218985f0813119355f058ee81c43bd37e01ad1b92e6d6f9d43a7ec2a69e4765d14abc16eea8153)))))
(br 159
(br 99
(br 121
(pk 8 19 0xc2bc89f6736d1dbe6cf7e38cef627d5f92e286e7e51d0edb3436321b5c89ce80475c0e621741a1706fba2ba4f62ef1ebd3f1d734fac78e8af6931c024aea4275f89cec36d234f5cfacf8d35bde25d1ed7708f1ce8d227ee8713b74a7cbb2c723cede2471a71eeecfce3b10dbac690d9ccd05e753c87b53683c4585047a668d2a274e90b8ee34b0aeb089d7c7699b47b81ecc40ece9ac4366de761adf34c0514329a3971cc48e789c71a27f9275bec29d3343baa7b9ad)
(br 163
(pk 8 26 0xbc0bc178857fc73da5c2b6ecba1a441b170afa617a7e8e57a7cd896455e569c87122bf3b0682b71bb83514752e0aeee170ed17fea57cb280a8a6fd471691217bb2bf7ccd20b8dbe35dfa4450fcd3639d5d23a2fd92752b939acd02e5d45c2fd5e68d8e879a6078e981579abb8d9fa8ba7dd2efd889a13b895e89354fa0e573df4b9b0a23be2bad9a43674b75979c6ebb021a5d34c937745c769f3d8b6a3ba877e6edd95aa39b32c7f6b4d2efdd22f15c5bad65ee93da7ceaef7374b34e1467008eef325ba474769f33bf43b08bd83daed)
(br 109
(pk 9 28 0xcc6991e39a5a8767e6745c3a234738f97a1cc65b27f7aad0b6e9c9864c0231c6b3ead75339fa3ab48ea4fd1cd93f4a17ebab663da3769429da8e9d8bd56af324cbf25737751b3199d172d9fa3b6edec7543abc6fdc0f113dc506dd7dacbc0385368c747df073db1d9ecd23371c686737f4ce4cc65b45c75339b1a574cbd255a11eceb57ba7ed765c70d74cea7592b7657bb26d8823f79db973b0eaa3edc295ead09db673519de4c2e5e0ace9d3dd96fb8e3b7125c74470932eaf3cc1dd96ecba1a759a4db8530ac5c7222bc8bfef5b8e3b0d0ed252c74af75ae52e7353044ced5d7009c99e5f3139a47273f22ae8bbc76ec3675d90fbb8d46a6c3cc8b2f0f13326c77ad39345c96685fcd09a79afef41ad2f705c029f0e4020d69df7646f99e049b170eba7c73d84ef211bb83b3ec43a331b45c3c349bc295a6a6351dde9b3f2bc7534eec7)
(br 175
(pk 9 32 0x5f894bf248e45d89fb4c69756ac739ba4e91af115e1e2ffbc3563cd14e5d0eb179faf3e941a1cf19c54771dd99f8537917f7a7b3a1c8bf1ccd26be7d2117908bd9639260bbe37acc4f2737e833a93db7aa1c53889e5471d1b1a74b18341fe25d1d5d7110ac3f5c98a5cf7db1eddd31bcce957af339bc6eeade7b78a8ead13dd2153d5775930f3c6493c9c61a5d6ca17fdb3db657886974f249eb8e43911dfa568fc9a7475bcdd263da0daee752e98f6ac79f97997a74f797e98da6dadefd2b67f3e1c444cc32b24dd743abd3d4214b75c77c64a78dbb0df6434f26365e9f58ebb877bccd3ad349d8764d069dafcba59ed38f922ffb63c674e3f753f3d93466ed8733f0ad6610cf63b885b5d53e4a1df1cc634fe95fc1c113b18eb34fc270d76dd32e493acaf732bf8e1cf8e5cafc93dd0b8664eb0bd5aef3f58cb)
(pk 8 29 0x76eafeed2e81efd1fb3f05c573c8ec6b8e5df7c253b9f3da1c07aefbbaee57e212cac9ca3e65651dcc274336c1cf2a91807228bd4a2db422d08d31da7d376b679548d1bb9a178ecf29fa2b7d52df9508c73c884dbbb548c99b2ff4a25fb6add2a10adfa6a8456d6fa7e8e9f53f549fbbd4f6069b5a4d92ca759b2afe69eddb4fdbe16ee15be2d4fd2beec83cf7771d9e58c2134864c1376f5355446398c923b3df74c854a5eacac3b3ebded26a947433eb723ea7b3549d5e3266ddf0995f75a75a6c9f28e27ddaebbbf2f57e6cad19309d242ec2eda4b744f452f6b5eb24864fba0b79ef7a92e7713ee997a36fd18e1de5e533a4d1d7653f2b74d0716a7ddec2b8e7eb1)))))
(br 91
(br 134
(pk 9 37 0x31b502be5b0bdb28f197cb7517775050f51be338b0a5705cda691d71b9b5a668e7056adf3164cda00e71350f05cdb776bcebfc61f02143f0a0dc2b3306ee32b9b06fd903ab5105ad8a5b9fa2ea375c3e6eee00f6921aa5bb24e7e1b87d0575d0e6336f21bf7268c9527f40f3667272837d4c6bc1bbd3cdf9e3518376a7f6fa310dce6a2c08ef5a1bd30e5c5eb2b6e4c938c5e686cbe1b0dc640f797745a0b8cc69921bdf8bbb556f37e570fb76191a8dd15eeecb2f415d70d43bd8d46682b2f4396cc6570fab7865d9519ec35ef3e34ce679da02bb2b91682e1587d46dd86f88d47e85e6a5ba390f764df8ccc6573d8f18d7b81fbb2a465dd45d3e710ad7705cf24421450bc5a277ad72494fa98ad9fd98da6c456d374743ab5debf1186a439a8d5f8dfbc856730ccf21e5685c3e2fc8cea5797cadef0bf1a79a37cc1bbb2cfe5eef14ff8e1b7a7a9d3c3ef70dc9c6837da4d2facc92179ec464d6a7a7aa42934648dd7ccb74f1a0aec81b358aee334f97e0bbc5ab97042bf01abf393ab54d0d8103fd7d5920ba0f5bdfb5bb0ac19b510924dfae5f32bbe334866cca617fb65d773b)
(br 183
(pk 9 27 0x3cf68762b312e9e3c70788397f37566b93a0f8dc0dccc0a77ed212ae8373a6a699f8ba3785056dbdcce3bac775d631d303cd3da377c833283e98ac75ef9de6d5d6f957d995b3bfe69d6afd3f6fed519ec4634a5765ee0f2b70a2ff8e0ce0e766eea42835c75f42e356d71fc4920d2fee4e3bac23757ec45685cfd15d786ddead2bdd6279de4a370db4925b2778bfeb36856f9078ec457d3e46eff9a423c73e46b7d72569a666bf8fbd0710b8e2569d36753d87c967e5f88a8c3aebf6c1f3d8d65e1e5b22311e3947112571c3e71df02e232bb7c5f3b1bfee238711f374dba6d08925f14deb5df97e27b3bba1f3c9eb7306e5f92b365ff18fbb43c1ca381f6cbae6c7552ad789cd469706f1e2f85e3b691ed8c6d9fb8ed429dd71d7b4b67b614370d398c93857ed76cd925c716ae5851b5cfba530d912b74cafef1731ebbbb67671c0bed19bb257253aa8c5f45c6c4585124efc439d6acc64af178ad4ff68798ccb8871db8bbc670cf1d7d549ee191db93987c1b85355f8d9768d8bb3f1193f1c9d39872976a2e8f8975df8c3a5da8ceda5c975d221a0dc28d4646edb)
(br 93
(pk 4 7 0xdd82edf3aaf494743707)
(br 92
(pk 9 32 0x2ebc413abd7d1bcfd79b99015fd37e0b8ede22a7138ad26eb33ac5d09fb68f733d7920443cd6e3d8118bd9a514d905c3e57bb97775f7e0ed9d7e2b86e73c281b9bad15c1e0b8bfd71db7175c1b9deaf682f3ae6d465fa50eec70dfb8af8b341c70aeb8ef69358d6398aa4ba6a320dc736fc6615be572ec876ad5dddfbc55cbbbacbfcbc1b81bcfcc41e5d78ae4d24b7776841beac1be5e0de68895abf7b9a7db06ee674f10657fc713f8f03c115ff1c3703e68dfa517e1706f3f0e24a5a13b2dd03db685a8bf1932fdd87b6a47c52dd364d886cbd66573d9665eb71cbf38e777262fc6db288cedaeb4c926de45669f8ec37a390e3936a3b4fda44fd8551ddbda3bb8e2a7733b424d8a27bfa7105ce651cd56e9b5e44462b3d59c73b8bf2f9b70aa30c8f3eed7fd725faee9a5ba25353b9dd68ecb576dc73492463aeef5a7e2f06669b676bb6e3a7eeb75)
(pk 8 26 0x28ea39d368ddeb839db6328fd90ebd3d853baad1d3b71c63df7b9b5e4dbd706edf1d1b4db35be6c4f6fd666fb6d78c7813c9e9e389db8e7af0a346fce3978df361a3b0b9343c366dddaebbdd9783cc644672b4c63b815f7f597bd6ebb0a75a5f6a282ef641cc675c444f0ddbf3cb8e3b07d181df689ed30c9bdd168eaf24d467b05dd41b0e5e694f3eb766328314e1f4afb2f43be4f2ba0d96f7dd938d64cbf08f5c221e56e14dae618e671ba1cc64bf1c8bae9c77b1ecb6ff92b18edd98c74ce873b19)))))
(pk 8 20 0x17bb5723a9f9b2233addb06e3dec3dc78fd29ddd2fd0e6c89d5a6d6f88deeb6a39f18daa9a29d3e625f864d275af5fa874506f1c9f48a4e47b5535a91e365f8d9354335a211d714be37d34926ac56ecc68b974f63b4fab78cd5c310dc6a4ea371c2f1d86537bc34d54bde64d1adaa33d989c53e0bbb2492fdc70c97c2dd4502e373257fa65e9d9a7798b5f30bcd245971ecb9ad51d46623619c54f925e2229faf32fb506c69b67e8bbc4bf73268ef760df0af7e9)))
(br 198
(pk 0 0 0x0)
(br 163
(br 95
(br 137
(pk 8 20 0x1b079155c349a579cfa442b674ed1fd3ddf2cd2e73604c6eea4dd8674dabccecbcc3427ad61d88f788a3265bc261a38a414b6ff590a62aac535dd1ab8e44765f9bb570dc731e8b6b7590bb408d5f43adb2f2b9affa1d93c74551d9cc1e3a0dbb94dcf469f5a1b9ac9a22434613ef8e2e91b293ba5f86e3b698c735ab44227e046d5b86f4927de5845be1cc04c76adcee88f1c526a437495a731a0d0f769db542cb14ba3a3fefb2f31b6954526b6ee7c970f43daf10ba5f37791089ab5af35dddd2cca43f8d2b8e9d335b58967447cebdd60edabdceb450d517cc746efd)
(br 192
(pk 8 24 0x3695dfc79b0af718e73138ebd6604a385e8baded21caeba613fbdc4ec47f639a7b0aeb77f22b8f1c966c39cd1d1a17ecbe6974ff456a13b0b63823473f86a2e2fcf837569c5bb4f9b4f45f3f4e9e179aabc635d3bdfeee59b249356a1ceb2e90caa272a3da5c7ac9d2eb90fc869aeb25ef30aaaf14f9b4eb43ac7b9f27961b335e7a1f5af22028e46bb721d997783bb221f74ef730c7e44cdd77451e95c99313d779baa6e3dfc6eee987b850a855eecc2bb76d3cc77cc3d2ba19eb732cc7e3729)
(br 82
(pk 6 29 0x13efaa2a5bf884d66ab7249a4eb4b9753488d49dde13f49979509dbeae4d3a1397edf38d3737e88e3798d7dd06ddc38b59d61780a8ba6bbd074b948fe29620bb665f91c29457773)
(pk 9 26 0x37cc2b7d84ff774883713c1bc38348bba2e9398e993e7e98e3ffd47f39b9322434f3de9a6d687a2730ae21bf2569552daa2f8eed69d6ddbe4aa633d868bc3fef9502e5d41dd96fa1cc67b08fb9fc545f2927e5ab77cd6b96ac63be67f65df2ecaee15bba693ac5fe14967f3cc7f1b8bbc1ddd290db11756eec954366852b719a9bb0a75bb29a5d7cae42b316f8be5f86a262e38974da3475776a5680525d69ed0eae62ef199bebf61534dbee11e38e8a3b6cb2dd155e62fbdc48513eafd71dbf947438ab988b911ff6ae92c3b7f28ca954e6346a82f595a9b4351743be572510d8ecd174a46e3bf4c343722496d4db108d9391731c96d51471b8bf8bf741a69ef9edd72eb6b8e6abe4638aa435e0dcecda36cecd434d957ba4bee215c53172fc2a8bab7957ba621b95a2b5e2fdfa6a3a738af810a0a2fe5e45798dbba272ab7d2ce63fb8e542f1da2be928a6ec76b70a5771ba2a1cbf15e6935ccdd8defbb25d02e74b88d3bd89b70a39b0a75c721c73e9174a7dc42d5f))))
(br 174
(pk 9 27 0x134b6116aad17c3544ae735dcbbe147781e22ebfeb214495d595985b70dba4eeb2fddd1d75e2f0024494c5caf6915cea95d1517749274c96d26991def470e60f2dddc2fb02b295fd25d7b9b0f1f5c2e1b1a5dc6c7bbe99b823ee5b2a7f28e556ec6cae3f70a8af8a8a3b53d86fb8bf0109f7cfe746a626b0f649cddef59752e490acc0981a99ba62bf4cf497e90c5ac5f4b1654d5b2dfdc34d833752ba245b02f5fbe7ba8c57c7e84274bf74cd52b6f318e6917f2f03f18eb9f5882e5066d856694ba6912df8b821d345c5d8befea59aafcf72d975978e869477f0795e831fe7c776f37bbbc97fa8ea69fc22d46a4f1a6dfee809dd6fbeaef39cf8d2bcc75b57b89e4490ca4575dc89b9b2396ecba4ac5dc3c6edcb635690d16ce7bec28e8178da4c7a24ca5d25d0df71a65222542965e6b77869a8e2767c9c436f83ce6bf16e3aefd33d9fa3618eae2a7f32f35fb8ff3e10abb804358cdd2b4ec81c7674d489e57604c426213f8e9ee522cb5a14808a3abef852df2dddca38a67dbf)
(br 180
(pk 8 21 0x289639138b51fd8ea256b15786d0c134b36e6c304dfc21af5cf48b669b19aabd7e2da2eb93507bdda431cbf17cd06afebf37e76748f7df7f0b8dfb1cccdbdd3dd3a12e8cce83a44046fc3ab427fba89ccdf83c027b1fc2e6921fa44e623a6b3e4b8ecff770e444a8c6bb85fb536f8b8fec74ce4c5f2bc5edd8e912749a9d9675a58e9f110bfba7742f0b88b912d8862f4fb020f272a5cc392bc7)
(pk 9 26 0x15094db9a78aebaef41ca855a74297264daf26bf87b5baa402c4b63935b0a3d766475fa755abdd665d3f9ed63a2b11b1eaee6aabc529f1f88a639a6a015bacd3e7b224055f92d0cd21aae9c682a58f4e2fe82eb1d774f9ec27afcffc72c721edd3e317b1ec9cba78d077649feeaee698b9054d1aba8a4c9ad0ad66f5862d5eb3da7c53d92dc9d77774629bf31ffbcaf3d3482e2f062b6f751dfdfd24d0e3fae9cc4e3aee950f029b321bbaeb05366ee8f7e6ef34b6f3bf2cfbae39d0e9a5c7838c681147eef493eee884fe5b2ec5c75acf7c6fcecdf1595a133fac79a4d3c6390a7a5770e5d3c72eb7ce38dbdcbb3e6f8a4ebd9b8efe26bacb465efe543fbd9d86383cd5345674a0e7f03fbf0b5e1f5131ddff45517b8a90c639552c75e4fce5c9a7d553be17a9e9ee97424d8b8fabffb9747f7b150b7b79d9ee3b71dbe4207bdce821ccea5d765eb28b43a767f599c7af05dee5d1b799b8e3a1ed43a5651db51d01166ff855f91))))
(br 156
(pk 9 27 0xb4dcb8f33cae56eeebbc33c7d988e6ecc7376771cd66ee85805bcc2f0a767b537654bf0acea2a7689e2d0150567f5d171995252732a719c4172a586e9790d6771795c75cbd03979af477513ca2a5a3c2c756cc8f23f4a05a3c36e6f59ecb323b9acd5525f8567515d32897c3ae195c7426cbc3f3391e548f3582f5f8a966476caee9d35e1d4eecbd5bd5217f3734c5bcfa8db653ea472f817a596d47b1a91d3ecf58eade15159e43f359b6dce257ed877150ea4715add34742f59b8e330fcaee9dd91e37f2c96b282c565c04fea6cf2ef2545c162a570bddb6eddd291b66dfde152d14a8af317cbcc2c662fc5e06c7879b54d14a8d792e29211653a1685ef289220dae5a65ca7d1e59d663a44852638444e3c5a178d5ac6a2282d6f04d1372f31497cf58b52fdb0be35b52393447af0d6d4bd8f4a76ca3c78583f20ed65b1)
(br 174
(br 140
(pk 8 27 0x16e5930151ef3496b38a8eeb8040b131279bba99c0b69d4224edd16dd7ade13c3cbccb6ae5545155faa2352bcb16f2e7c33badff5128111d242b2f8af2224b18f1aa5a3c4f33b2f17d3ea24af63ac1e0157e3ad8a89ace665e940f7b1ec562597cf05fcdd962d951f86c1a15fbe6426717c2f4798bd6bccd62ffb32159fc2a75a89121782d9e8f238eb11c4e159acbf1a8d8aa4c75caa5258be2aae25710ea93a392de1717e684c9178ea918382fbcc5f8d3764f9ba0adb77a6ec966dbf)
(pk 9 30 0x68308e6cdd8c5a8a9238aaf31385675875b52aa2e71b13ccae08b5691c68e35e91adb86cd22eba07b981591790446b6ead08ce6988d47e673ae22550d2fc471d38c173982dd3d44b2b6e9ecae32fa92e86f485776011bb9a36e95ba3dc6a5d705eb67b2ab76360b055aadc6d14aaddd1c6a4745ce32ca4d7125998b2d13995cb7e92e8e996df804f315de52637dde0f3a9e35e6cbc799e4ddc1c765975dd17c54c40a24c55176795d3e5d058ebbb774c444053c8be674537e7b27934710b7d3c6a776788455668f00adcf29436fe10813fac3edcf8de4ef1959a0d44759e63ade30be053bd4dcf19e46c1602baa2ecdb0bc75a5b37cc49d79dd693d6ead9376642725238272a722973f8d30708076374b285e6b7320282c893dbe6ffbb328388eef5e69762523bca4b377c797e150cc8d7997cb23d88c5fc2e94bea21389fc9e7300a293ea44ba4986e3e888f014b85))
(br 180
(pk 8 23 0x1a8a8a962551d21de5d25f929c73d2e15028562e0b1768e1d73e64d46b5e34950bd7a028be7588e6fafc73571ce0e5bb11ab66474963f9a0e7a617b55797e172a4f22a44221b6d45fcb25b1151c55ca86bc7413d375bb4cd775660b9e4d88fe905cf2962a1f9ccb5599c4f631c75fccf18e731d4b9ffb617eba36330159e238f36657f74768e8f24c5aadea958e4397cadf72c0928e9d6cf21d5cd6cbcf72c9afe1fe3d8934fe692a2ffb785)
(pk 9 37 0xcc333423cda92b5e8564de3510bb879a9f07ee3e799fb749b0512ba78676380a5793a2e7100a71598872b5ed93d95c7ac66d6dc3c7dfd2578af624ab743f7f0799aafdd21fd0200ac4932dd3a3fba5bf0086a2a239654b89deb678f45d95dd3351759abe0e691af74b7733c805ed9c70b85f9b33a0e2f8ce6279009d3fbba6925c299e4d0592675151fdecae011ed36dc2133f4863cb775897ad63d33dcc3a17758bc61f9ed6389d40804e2ecbb67305d66af2e9fda8fe7b83a5ca4774a52e239e42b3f85f0842f3cb5058bb1b0acfe263a52e7f299f18e1421c30bb13925850f57cda4273ad2fdb1a447159371ac23cb7ef8b7ee856df1382754fb78c5db34b7e0e6785a53343adde44cd3cbaa5e64e17b8e3aecd0711c2b20b2ec2bb63d6f9a724492b8f44e1585f47cd0ff665d0ad34a81eee85eb33f974f23ac7ed4cfed935ac82bd83cbc65d6ded5378e1e39ab367bb6277642b6267a0e7fc2ba4a97483cb2735a6bc4b7976c9ad47a69153a05809bcd9647826740b8a95f7d3c5dc8532f7540e4a7b5bf6c363f2597c9a4a2f614ce1b13e6c17df7f3b6495b9ecea1f950e8cdb296fd7389fc1738d01cba870fd66013dba5a80b966bc75f91)))))))))
(br 140
(br 115
(br 154
(br 171
(pk 9 28 0x2bcf7ef6788aef5a266f5ec5df993f231839b6679bcbd2d188bcdb2d44a667079f735358ffbd36f689e378db5799caedf2e8f30795e5d1bc1e23ed1995ec46279f5e78a6e4e7213dc93746f578e540f66433edf90300c0378afadf2830f7cb5c77cb1f8adda2b3686223edef09e894c5aaf1bc01447db7d20fd5369c9fc378c7bee4012f3624af7a9b4239e62f09c1791d5ec96f55cb0ca6717664626f3bc89ded6bee981e791bc945ab96f8e9fd92139102ebd418f64bda378ac37897eec2ed1f8c47eb4c6fa6e779686f1f86f17b38d5ee5d111b7dc0c94f7af3faf6011d55ce25e8ac4bdab91fa4f0849bbd449c6f7318888c473b411d275e69e57df46b6d87cae6df9973bc056f524ca3aa92e7569baec978a8e6a6f38aee7f2ed8e7c8bbe9bd6626d88a0a5d199c65de8df2b1c946fef1bde87bdb0df2159295c5a2b7691c975306fdebebd61f9b40ce60b2a708c4ff128186ece1688e147f29c971b3ae44043fc4757199ec94721b95afe29d4615bc8ff7257ef806da4a7b1577cde0ded3a699d76a7f02d9c53b595)
(br 197
(pk 7 22 0xab811d86e7f199756e29d773dc89ef0edf0f92cbe3ce14147457dd01c7249a1c2f2194dd41f41493438a9c6bb85fb71d6f9fdfd7dd48da550fa1c442bb742ffc927eec5470e8f6e2cf36dd7399eec5d76a1d721f218cdfd51d6e5d3fe1494f7578e4539fc763a4adf0f83ff61f4a6bbd198c0ffb9b)
(br 167
(pk 9 26 0x3503c33244c709a889c43f4bda309bc562ecc29403b72dc5e6d730d49dacc2aea1c03369bce307a0a5daf0bbb47d2eea7f3688c6d225ba3882e6f12eca11550891ba8178289694c5799fe871e6a961446d930a27deab721e8e17c7f55238e85d4aa871f0de38cd74b916a0f8fc2237b6c1f36dfcf1a6af177bc05439573c4e713f856734bbd74617d851bc6e17caa2208d19d46caaa3aa5d70fec999f6e1b89c7424cde4a80e59323b4da1bc8e14da4a25cf6f806b977be3157b2eb85ea0bb9badc887eb323dbf964e1c2517a8eaff2e4a70bd0e2f9544e1bbc985f5810a253785f55c6e85f114fa6da6e1f9ecf21e543d97c37b10fcef0dc163eb73abe21bc3c1bca82e0fda5ca8dc44aa3c08b755a383f0e6795fb44e29caa87116f83cd9b57a765d71f116b1e2499bc44372a8c4a88d92a3bbd7d829817ffb)
(pk 8 28 0x1137b69cc2b1fef138e4110be111cda226d0e67b6f5c56f22872f846dc10a362394c37b7a0e27257c6542a2578a8e786fc2872e89c5f11ee7d16eda15730ad2e1f3bf3cde25270de5f2ea1ef30c6f9617c6875b8dde6c4ebb7e117f1418788f2aff1e30fa0f332ee089997c6e00c8bbd46616316989418beaf11cdf9fef943a5c37199759e7f139182a2737e36ea8731257883df53bc28d2912a334bbc46bb47fe98be6fc1e6f0df2cc2fd67946fa99ed47c2aa6efe83db52cfd6736fac3fa5f3face36027f68cbdc33fa3794e5efd4e651cb7370c59d3e947eb10f465bfac7c18e12a87d7a1bbbc1602fdfb0dbf79e95f36a983c53b0954da970dcc4fb8280c9bb841e6f353c8ccff6168bd9f636ad61019fe791d8a83d8558e6b113adf))))
(br 160
(pk 8 32 0x4bd78c257ab4cea206971197ce660c163706ef2019d47ed0ac22540ac89d7ef754056ca55388473945dbb319e5d937e0b9773c89e531d4abd723ccd85bb3763fc95d4aaf63d9fe5f056d63ab18ea51637684ced35e9edd713c055795466ad97b42aed1d5edb7ab48d6e6f0d436d7745c6644a82e6f3c9c4badf0dc46b71d2bd18238d63b9fe5f088d5a0ce8072d44e7b4ef1ba8c9c449c8aded7d0cacb28b42a0530cb9cc15f7847b1ce26fcf10b8838addead3d3d4dce2734b9991bf8ba7aabcde233c89cba7797caedf1db91abf86c6d87565c89bdec01dd88cc61b964bd185fb70dfe233bf8e9afec550fa5315870f66d753195563a8d0e361595d73de3e09)
(br 172
(br 118
(pk 4 11 0x6498a8f3fc54ce7bb5baa1541e5d92ad)
(br 162
(pk 5 17 0x6ecc42545de04812a71eb737cdaf55a3e0f2a99d83002ab8497226b)
(br 96
(pk 9 31 0x1eb7b9aea2faae46614dfaab900ad712143c51fd603f7273c61f4f4f58e6ab2633251b5bb7a87e1dee7c628efc9c00e7b0fc2419879a80f27c19c867f23de2cb855eb51355b98d9eea85706a6141f88f8a6fd089ca6ed735be6037416f55d080a5941ba242bd68394dae1ef987ca6e3407facd70f8689d6f7212879ad039e69e331838bf2f25cb062735df329a3df26bc914c125066a35fdddef11d5f7cf117ab830f911d529b81a7abb27f8e4f3169a7be4271ac914c7f87b06330afcb5c0f5cfaf0a15117f024dda292889ee8b9e7f318e56f374008488a02eacbc7554bfa1f58524f76115063c73d64cce27ba1003bb2594feb7141916a3aaa8e42294c779806574bb1bab370259f843f368457005d4d99e7b818ab7a8f3190c946d2eff3dc7b9380247bcc3260f0b78e4d536517dfe7f3dedc9486541fe3fd9cb325475c257aeac09ac551331146c5f3388e537f5fb8a84f017d4d53fca6efaa6e89fbf3e7ff30b443b99faa5300b92517bfc8731e0bfee6a448a1dcbe2394df2fff5c97ab3ddff7509c1135c2fa9298cf7de2a756acff7fc2c7b1124c242af997047dc12796c8ff43c1ed)
(pk 8 27 0x2597af98e60781496932832747ab427ff9ac47f709cce121d4e64e3ef904b2cdcdbf72731e14664cdcf5f664f213fcc028f3a04c2fc8f75131e17aa1fb85730305c4747e0c2f82fbd606f999f85569a0c9ca6436988e4a547c9ac572f9390c3e78deb9730a2e73d5a556d502435e9e5857b9723e450be0f00b9ea34bfb825e214db772061214a3c291024cc734bb599e39156143ed70cdb5a93866f5b691c69ee7b9b6b54ddf2efd831a4282d2c53ab4ffc2fac866a3dccc9fea355f2217e88cc0cc3d30bed7048da063e53338f7c2436b1afe2610487fe661b907cd75cb9939ffbc2e46bb324397248b51e6b0724ee613e14173f9b489ae1fc9))))
(br 182
(pk 5 17 0x2ef465f479cc2b2a3dceec572fb3edec1baeb3ca3c29faa2094b)
(br 159
(pk 3 3 0x3d8fb0675)
(br 171
(pk 8 28 0x790071b3fc442de5536eb85f0f4b9cd81cf0cc5608596df19e3336bfd0e29cf61b954b675c87f9bc2847a351389fdf125bea5c2b5cbaefeab5dec27b1198d92d36142b6eda2f5be334bb65352a242be4798e4335698ed779b6bcd92ec344e25bf899e78b50f3781edf8c733a0a970bc6db742b75f3cdb5ddfd1dcf64ab7398b5461bb2453ae55c37c9d5f9ef90df2e33999c4cf2bb7c774bdaf10de1ea26fc94577938d811a1266f1f37c6a1ebaf7)
(br 169
(br 146
(pk 6 17 0x8f7fed1b48fb9ec03b933f6f5b972e66d392dfe4b9c918b68d438cef72706fc1a2eb7519ec6e0d5d00384a6676482cd6ebab4f269e2b)
(pk 9 26 0x37d5e456e3915a63740cf65522fa87d54b0d6ebb8e73cbdc18ccf77cf69beba7f86da8ebadcd7415920b97427fb1cae4f797224325c56d62b68c6e3ec47dc723ba3dfd199ab68d17d885eef254f50038d431cbe4e01df56e5d0d33cee397cb25fd478567314e1ba8cf6b97917b46030add9079176a0ade5f2351ada6d4a82846b9742173aaf935b6b382fbd92cb8dab93aed6f98ad2eb1db28be3907955bb54bfc0f3d9af3dbe097af372f44282e7b079b73c06ee7df4cf49189d6e4b712e7d197a2b13e88e5eb7d5eef699adf3618acdac4032f4ce6b778b477158be62f9a0ad8070dd2e441582bbd2f6e592f985e1b99eb757a85ee837fd897aabe9f435dee987bcf2f9bd42b29cd361bcc75537c32e45a4f17ac54627aafb3f57dc8b8a3eb9edb28a745c72595a9e55236edd9e556f8c77dff417e5d9e6617c036d67988563bdd4c50c37bd0cd9eb92dd2ab68563bbbce7f528d4cbd13cc70d80b082abfc89a8cc5f4bbe46bb59c18ed5e78ffa30ad725ba49a3c3ba3dd7dc365cafa007bd5b96ef2f98befebe4a70721591614b9ed050796e8cd9e97066f))
(pk 8 28 0xc6255e77711feed94e6630887a5c93cf2b79e5bb24c970abc6325eeedb005fe085c18d8db3df30b9fe0ffbc799cd630e3d26278accf3c4176789e962b0322e84e315389ebe88e2fbc5479900bdc8ac3f9211d89a7984065943fd500c0315a507d9eef05c46f2f901585c5f3145c2f0039135bfadd9ec31f7cf31ed0079e60eee1e6792b98799272e6f0c3f7da3733c471135ccf033c7651cc4731790de3e1b9ee4f6e679efb453a1c45771a2bc7cbb9160d747233))))))))
(br 119
(br 146
(pk 8 34 0xf8abf7ad1757bc46f5dcd65b31898759dc3b463a6616500f473fc95726d8b55ef8dd7227c79ebb8da44a4e62517f6e6f8a1d5d1bd4eefe11f022dd2a435cee44ba4aff99e28a7518de3d31c1d3b92ab4ce3131dad3e2a423e79e4b7752eed51f6b257d41c5a6dbb2bbbae8b9e4ba3f94b3c3b72af05ca3a8dfd7fdd911cfe74f4151705dd75f9108de62dd5d728297417f8c0b9bc7f73d315ad339ed252e8b4758169244776a8ae3e4d600afdfd8a2d1dc3f5c9d2567872ba0b9e4db0e5ae2580e0598e13546baa8d069761c51cffda7f11764728b9e4172543b02753545a8297546b60f3b46f492ea1d3e7f0d6ddf72a1b529f3477af71258c2ababccf2f15dd9ea2ade557fcfe1a871496e3cc1cb1b7dd7abbbc434b6130fa870798f7609)
(br 156
(pk 7 28 0x3bca3c1c78f584d68a1a5b2bc4669ebf7642f224a8bbe47abe9e41e735dc342272a2622903c4d143aafc9f8f5498adc352f685fe0ce7ee02da67fc55b82eefcf0ee3f6a36f7303ce7158327e3c443ba3eb4adbe8f5866dc21dc17b0998775cb0d93a605fdb69ccda4adea80efb7fc35be3356c7952c4d6bf0bf62df35be6733ff2be18f85eb47e795)
(br 109
(pk 0 0 0x0)
(br 201
(pk 6 21 0x8a877d8a44093ea076dd008e4461331974b66236854a5be5b77bdcba44767dfd6b55f60d47)
(br 191
(pk 6 30 0x75ed3102beae6b1dcb323958ea9415f1a7d6e5d5dd479e6798bf92c56046b6a75355f6542a0aa0a5d0fcae719149f74b04bc41fd7e718cd63aeed46ad73b0d)
(pk 9 34 0xda61847da5fb3cfe49004ea1ca90e2627dd50ed91d701c6df7a90d10e93be1d5ecb258580ecb759ae4a293fc5a1788e5bbfb541c5daf0146aaf09e98e5e2f9052160f42c4dad5a6d73062266a75ee7e8259ebf12c1c87eb7359e65be6745a730bdaaeecf699fdee35ca4ae7730635f14fb4c6bde69e7bdc29575dc3b8fd7d3fabee4b967aee9f4b1a09ae453be15d529f7cd85f2c4e66b9a66b1ea0e51d7e6a31cf4fb08c45e73da0597ad7408442266a9283085399e5f3a30eae8bf2edc8c40b225a62cf3375cae6d239757d7ccd7613999d72a316be30bd5ebb9c97a9454ae5465d3afec900b51afdb299d9222c2cf62b9168f4d75f4e61f92adc2f1a6784202c4c8aa4d369ec282b257e6b8cd770944f722f41ce6f9ef95edb04fb4ba1aef2257d3f862ffed36d7d7c91c272d1ac5e7576f2f70b250735dbe638d919b0a8135a0e35f55f209b9fd726bafa1f8f4e652098eb148d64e7f626b9ccbf3a11a6757e73359d0ddc3a34db0fc926bdcf743ff745e9d5f953b45fb98d635509dcac507475b79f18ef10bc52fe8ee7f0ae14075482feceeaf56e23b4cff5181725bf98dbf0e15fb2bcd769dc8bfda69e150b3b))))))
(br 160
(pk 8 33 0x95fd21bfea2dbc5a7551d172982c77379070490f6cb45c5d9fac9399c62d2eadc66d44e648acfb5f88e145a8dc4e15de84a35635145dff3da8eb7754adff2334b8948e05cbe6f03717d2e2d51d6d1738c174398c13f71e2fd7b4611255b9ccf2ee88f6339ed5189fe611c373523037cb80c053abba44bf119ae5db93bc5f5c92951d30ef80587936946e730bc5a15aeeb92e68855545f379fa51f98eb7d9c1b6328b52486f225d1e8e92f8e0da61f)
(br 155
(br 172
(pk 8 37 0xd405cb1ac515da9215973a82eeb0be72199b25e8c96db3e58cd76f816471d62b19d2f0c961dcbe49036de8380f3f58c78968a623ad9d928282ef111db797d46f931f781e5a4b5321805cb97ffe0597a1597c2ac7ba30b7cbe97b90bee211a7fec2a11385f324d2c6c53ae40f222398c2fd182efb1aea33bbac63ff2990d54224b4f56b4428bdc472abbbb4da8d40ae4da553e2f8566d277fd0738e1430bb43d1e0bb6f04bedccfb30bb5e215a5cf48a671e885ff1dc86ea8218a54ea78b5c6304ae5b54fbde2e130aaa11e3df6bf)
(pk 9 37 0x2cf22f85e3d398c45f0ef7a33c7a8e45cd9d5469fcf18b188e67ef9bc5fcb18e48372e8fa215ee89cb71b9c400aec92486533123c3ca82ebd7797a4711afa0ce2d82a3ca85512233a8eef75f877966f2f7ba7ccf4eb25b18f2375125c47e20917e268a27221d714171ddd9500eb72499dde45352f825d64b3b914559e6778d1c173d6ea13a247aca88ef984c94120b9d7fa158bbe42f8eb6a4485401c0afbc4263b8582b140c3c2a239b1ac072990dff510562cb859658be495105cf236723d025cc124ae14b3e46d8c783fcd4a97cdf804177d446ade7b252a8d91e473a96c12f7514997a4531678ee4324adce649953780b8a8f15224e6758be3716e63158dbfb40f017be8f5e654e2f117f6e2728b11aa892f148f6cc85edf04e177437b99d66797ee4966fc44e2f13fc94cf0057d1e54ae1e39daf12f81f44c622cb1b8cd46ba0e45745253c8e5f339ed33e13de039860a7ba4d867f99f460dc78dc1ba2db9770afb))
(br 171
(pk 9 32 0x2fdd41def15cf457225f9e2d72eb7abaeaf365b4387a37319ee58d68801cb33b1cd50971e9ccd86e5f80cbb2c6634960acceee6d353d96cd913c2f0fc35639aafe2bdc874eb7b1b2d8565f048f40add73e10ddc6631189dcf188a4bb56f250ddb96efe3adb406bbae9b416bcc6c2b169c6b72e863ee0f36215878b4e9b63d398840b51ee8cd772702c5faf06c3f3d8cce9b6030bce6345d05afc75b54d30601c69d1d90a035107efda841fc9b869bff71fdaa039b15feee4cda2f075aff4165697c3d849652babc66cf0bc16bf2dcb1810bcbe1777abb8fd4bb16796c89059df0874f136dea6c9ecb66343bdcae3e19cdaf5a65b0d1dcfe1797ec0b58094398892bf513386fef8533cde0774be972fcfe71c3b44452af1bfdcb61b86aee3ddf01ad5473a6aae4aeaf5dd85a315)
(br 99
(pk 9 39 0x17563e98eb3a71ac72aba116b4ce28b844a427316b08d78da4f6e28103f105cadbe8780f6b1599e291d59e3175a2ecbc2b148767c6205125b3b505238d5fcaf569ad6e571b3f86ceae8027b80e1b0dd6ef97c3f0d82d472a8d1ac35878296b753da1d052b913f87f2f92be3df0be3467550580f5eed40714bace625972a14892ea3693014ef878e9b603fbadf22f12fdc8ba69ed5f81e032e98824954493059d60897f7cfeb72b9c6710fde21ab62cadadd99679b2ef7c6a22b406c939a5cbf0f6fed41cdfaf0be34c43f2dcb0c49ba74aa5b18b50150e1e1934075136cdbbe1b1e3588e11d9e62da734b97e3b9509cc5dd35b02572a97e80e7b24ee43f24a5a8fd9a611ca4f604456521e15cf13df6199f101715a3de22787e7b2ed2cb9627112b984207b59e39e1fafad414972543c2ad66cc9c5e32e08e55e29225ca4e21491dbf4434b915356780b6e6186b22d5e227afc41ca5f33108ed66fc00ecf4b407da6f1242b01974bf08e4b2f58e5b139ac0f479b1ae7c94272a47d12b9d61bd1eaf36ce4cfd788b4fe2f7bcbe36316b0acbf17e923d674c42b2fd7271bac8e17e5e17dc7263)
(pk 6 27 0x1bcb4c6e31ceb2fd1e3cbabdc7cc55a67966aed11c1e1da33fb7df68751c518f9b2b8ee5b)))))))
(br 137
(br 115
(br 156
(br 154
(pk 7 22 0x3c41e3a3300b02967e9e5ec3b8bbcbddcac9afa61b31ca5cebcd18eea3e5e27eb02333cbbdee8944f694437f8d93ec267fa8bd9265eff535be0b9573c1dd37d58c61b7a38b32ce1349367adc1e0bba88cef132ccaf3f73bdfea33192bea67360a314ff7fd3cb7ab024fa4af6df4d28ce82ed94ce631b6b16f9fb577)
(pk 9 29 0x678ea21f7abc0c47548ea3cd4714ea2b1df5c233cb985cc7568d81079d52e71113dcd98ce7831471bc2a3007be6be798eb45bfb98397f61c40d6fbb34c06453331b89ae433dbaa7262a769aa5666d80633fe877bdbdc0d52b3621bfae7869fb804f643ef0077aa9256b3177729fba9ded3efc374b8456dbc6c90b78e5fd4fcf6d33134f3ca5ccf7bd983606e38e4c6dd9edfd2192cb0f3ea87bf7da3d80446377728fd7092c01e7fbb38470dd2ff6005ae3d99a2baab33c99db7e4673bfddcca32ab653aa8e0d81fbb3d52da2a4dacc947fa1f4557f552678a111303919d18183db4443e84d53f511f5080d0389e1b8ee49aa4b321f46d14fd3ab1827a2b698cfd3c8f31f2c37548ee130dfbe048aa37b808c60040cde136f730ce53ab7a287d1dce6c27b21aa40297067411da1bef19d298d97ac72cc728bab782f46578dd6e1a13119ad5ad36ecbd751ef0a5cdae69a11fb3b))
(br 160
(pk 5 17 0x26f7456fa95bf65cb5c3afacb9f635ad6667478daf7848a0ea24bc195c37)
(pk 9 31 0x1494ea9619f60280e5d2cca1cfebd6d36e13a8d9fedf251cc018072cce1eefc26f9399afba7f802d497c708e48ae0af8fde56872d5c75b954458406c44feee7f95f69776f9be571af16d5ed78a3571b8d40f9fba8f1ef5d8a51bbebcc2e2c32ab2f67a1c064a8a6a79119f5355b9fc35f6432ab08999e6c6aba35cb221b8476b027fb7657511d7b1726c3bda86514927f3ed74a33add9defbb70d1755afb1fa33be3657afbb1c1dc55c85751b4543815f519267f0d6d610cbd915376bf71ab695d8406af3dadc44ba6dfea8f0612c978ffb2beb55bc6c26556f8a406839ce8c2e837bc464adda5fec0683801e78ddff71ef2ead6ddc095a617f573bc1cf7c9cd6c2829e32e86563b25de3629c77f9c767b501486e7adc9fdcddc1cae1f5146d5e33353ff6874f7da973fd15853f399ae0c12f47ee1258f02433df77f6612333de32503cd8ce3e8744cff71cef6a1d3c929a84dc73198574044a7bc95d91caa5d064adab0bedbb0998c3d5eaea2dd55bb3186cc61e1f4261a4a07b5273ecfb54f792fe6af0d1c8cf695adaae1ccfca31aaa546ffbddd4fe35cf6d308d8a3551e0d8cd)))
(br 155
(br 163
(pk 6 28 0x23c3dbe5941760466cf2e8d9fe2248ed1da1c53a8c22d431db7736ffcfbb9126e2630d3b5f2213a9c5ff0ddf674febd84d97bee69f09771966a736706e2ecde9)
(br 162
(pk 5 19 0x2da8e499659ada3e76ad97edf0dc451796c2feb027b1eced0e4a9f)
(br 109
(pk 8 25 0x316a9f6d7f56e7b01be669116151c525853b386e8c22c614e94f69f3997b5bd14c0ba947fd379d035dacfe29397eaf7496caa77373cad9a8051ba03a5cc623ed0de890ad0e335180de5bfad2214b856745e9bc0c37b984a711cd126d4546ce089d0ad0e9f9cdfd13bc4d6e4691c99d0e33ade3cef97e7606e396f912da1d774f9edee0f1d19b3ceae93397e9f98ae9146c127f96cba51a928b5619c989c63259c9bde88c66f1dc4745da549a77c4bdae61bcc4ea5daf0e6cea31706f77e3af8de21f55ec5ae16d2784319d359f86a22c6df11d6e5d5ca8cec7bef8debf9a450eaee6f4fcf63b3fcd4966a8bb50e9f086892d6673353257f721bc3ff)
(pk 8 32 0x4b80f0921edf1e9bda759357ecf26aeb6f13c77774eab30dd467b00cbf116f9b5e436e2bd3a8051ba8caa319abd8d967089bced770d4f2b30dd467b51fa58a1c39bed36ebadc777ac2b56f2e95d0e29d90aa92fc1e333ab3cc4096f914a1e86eda0f604a675b7c4e6959b0d840df6bbceb4b89d35e7d75cea3378849a8ee62743b1a65e88249bc12af367597e19334d26d6663b437c143aea24b7e8c6ab66d5d0de37511dd0e4bef2c9714624abb955fd1b80aad0bb29936dd77afae905c865739b7d9e9af14ba1d84b6a39d63b2e83e5cfc5b0b663352e8ef2ca60289f34eaa35ca2bba23bc57ab311310b63fa9276873536036fbc4a6c33a805463d454fb4a89d6d5))))
(br 159
(br 116
(pk 8 28 0x1cad8a756f24c5a2351929faf14d24b764d610c86ab4a396cd728e1a7b77592716ecec19a325a3eb7833799fb47ec2b9d8dcad3a36b330818fb4d96b31b7539831cd966dad3884689ddbb86e8f7da7f7c490da1f7d923dd13f4077a1e86ddd1dc3143d06e73569da3cfd2ca75315dd3ef2518e5a9f21798d0e572dbdcf627d1309e514e7b492249b77526e1996f98b4a67e8e2730ca8d5a76204896486eb3e911444877b399c65af5e27925118ea7d926bc7)
(br 183
(pk 0 0 0x0)
(br 191
(pk 7 34 0x3175ce25fa64cafb92e8c85680e2387d54bbc977d03dd71dbbca6a37b84292ae4bf4918b39ae75af7ec1cc64e37f55a0f313c9ae828e4fd5e9aa37a516680428f34655c8f9fa1dc70ec9bd20f6d2b78e0143911af773d87de5f34f4ad7500d9fe492cc55a25b99ae15bb279c97cc77d257a49d24925c5079d7a65fcd11479d4475986ebb9b)
(br 166
(pk 9 36 0x37cdba41ff6169b65e93cbc49746bd3ae280cd8edbe238d3a72f0e3149ddf90d526d1760437460fafe391d8e8565d24e492b2f2839645f14afab83998c2b24fa55a14b80c932ceb6994186cc5652dd56f4fc3c630cab7d1ce9a23ad4c03e5abbbd7e4fc61733aca9a2238d1cfc473ef37ef4e9221be355d039b2ef11c92bfdd876e9f98c0bdc8bb1cb455e833ab8d318e857df3b366ee8e5bbb47303335eb7a476531cd24c658644943019d65fb50ce1c8bf3a4646b18f6596e92eb78c79baf315e33f30e91aa23b2ee463ad18daaf72511d7bf63ac065729ae50397e1a87bc6288eea12c6471ff8ebb93c9ccc2066efa457a3032af96a3cbb1ab790c22ea4bef1d6f473f98c744e96a20463a073b85fbbcba3b2c8677ffd5a6a94695ee1caa70af477351b4fc96ea238eb15b75be038f)
(pk 7 22 0xe929d771ab5d9297221e9d6b9a21af4ac76f5774ee2caaec08fe17e17ca7fc70632ddde3bcbc4371b1c4d5c70c9d2b496bd0dceb3143b2155bd524ad4ef572ea8cbf610c8d0acc4176a735119926adeeb9fc46a94b9fe31570098c1ec3b49fae56399cf27f29b24bf7886e36da519d8f15d7705e36ad69815f6f52dd3898e586dfa613ba3cf2bddf)))))
(br 163
(br 83
(pk 6 21 0x1bb56cd3bc5efb019aa3d1db09868eb33a9befd4f8c70dc3d6108bf4526ed84bf3f437e91d9d4c3f6fa9aa2acfb5916cac4db93f4921bace3c634477)
(pk 9 25 0xd35b3192d442e8e7ecdaae7bdb8dba4315b11e39c7b914e0e56cc46d5ab72b5aa238d1d25efe98efd3727345dc35b4d3134383d6d90a727147596cc4bf05dde218d0c74deed67bdc8fbb729c8bd2bb81e8a1bc73d8bc56efb4dec428718e6351456ec348bbe699d0a4b4b975910a7ec06732bd15817480dbb6d1b5b51c04010d7750e6ee58c76f84cefda3a7645376a3ab74e7cd34b310eead7d4538b42c371d14472a1a26cb7e68a50e3b8f0042bdac5ee3888851e3b3dacca9035b259d05fee1da8e5218ef756b931efb5cce98a0d56b5b14a298c1edf3651c5b8f9f690d74c7f5c70f2e46c8a3c37311fc5e35b8e34c29fda610308b03df1413e9a7e2e2fc2f45d81e92dca429fb51cc0b68d3af2a97e74ed17f6e8b9d66dc0b585ff1e282fa2478b7a6e364a74ca6eeb77b11fc3ec3dfd5aef6274b5a3875f1ee469e710bc8603455c9a8d00c5251c883cbf363ef02a27e8cd14e67f7b9aa0eda74678d09f687abf37784fddf9a1346f49f692ee856b30195eae3d014bf39ab5723a8722f1d3e1bfc8bf6d353b67))
(pk 7 20 0x248631eadf14ddd10d24c1bc37e9a492eb46ecf3df34a8945c99e7d8f8a5f9d62d6fb2f40ea2676ccd12cdd991ee6ebd1b3a92669290d3bd3791cddb3c5e04dc34ae9ef761dad6b1268f288bd0384d14ee2e8ddcb9bf61dc23b3ef4758a2739bd7877e924cbf2e468e4fec8ba614aea1cb689)))))
(br 146
(br 154
(br 127
(pk 8 29 0xb322bbbc54743974febd4d319b8f06c3c454700aee37b141c624e15eea7e7fc7c2b308181ee61915c28b1aaaee795ba8eb30cb3c026c7396bd17c9f919666f0f8aa5768e601f5e77034b41ddd03cde69f7166bd362fa583c2c114d0c8db33c476fb819b7dc92f247ec7a1c5d4380a71be31d43c9af1aee220d950088c7f87aa9de8ff7056de0a6d1f03c64b90b623bc3c560d50321f75cc63ab10cce0b75db28a74b5e87cffaa9d77faa5dd39baf329a8bae71b76796e542d7337c5916220b254d119c4d26359b255e37d19b4579bc54c45aa301b483dee1f9f1669616f73d)
(br 119
(pk 8 26 0x1907232251d23dd11c3bee2b8e99955f4fe68367bafdd2277659c605b8c51d7f187ac7bf36efba1e059cddae759a5ebdbc3d5173006229d2a5b794cefdd3988e541f84b7377b7c49f1e32a07b68c912fab76f7ea8260c87c387fb71ae1f920ca0a49a8cff5e929527544c60f858099175cce032a92951d6a71419877b96fbb02d74275e6adec26b0f4b620d70a9d61b24d316b4962dc223ace0e2580b392bb4a30f08c3bc8a927f6966456e4a55441e634b3780f2515620b844e8ee2381fb427f7518f)
(br 115
(br 167
(pk 8 26 0x368a8d88d67d756f3884c711523456d0ded702de6f3de7913bfd6870de66173dfdd1bc2b0f2f4b915a297bb4cf92152b7e7864019bcd7463dead4702d2a6f77c150e1de6fcf8a112359be588b311c2b7c6f207b5c9cb261551f68dc7b0fd37ba847689dd90a8dc004a8ccdef1bd62343e5e0deefcf1f1cdf3cdb1de374481ee3537399eb7b19a1cc5b7ae40f6b856f905de236ebab836891b5c7d6231982def662f95c8ea711582b8ded199c4171ac0a4980a88782b828711b2bba88c4c62dbd71d42ba39d0dbae0acc4deec9e50e78ec71c45e6f2733419261f388eed75cd79a75ceee7bf8f180c7417593599fcf2311dda29c44dbd90ace667eac3bd736df19dd7133ec75d)
(pk 9 29 0x288aebda38564400e11dea7cc142de2bff5467402b5c517fa1c5d8e546371d6c73bc2ef13bc743e1fb215e33f34e6817c088c5e99b68e4c61f0dc469aa328b6eab844a3ef29c57ff8c6ff78be3362cdfea37f0c7bd3f1c87eda0be79843a4fd713f0fc47dec2ce7782b6dc21f548c47203339df9ec667d8e01919bc27eebddcf180d523351d6382e82ae4da532228ef44cea68ff2cca8ea951e7be378a1ca8ea31a33381f6381f9e0bae81e361470890a71568798c5f1b0dc9314e5c90c5f513795aff18e8c9fab9d3f9de441bd67de6d89dab1891cfe2f82e36fa9e73d6e678cfa3398788e573bf69de3703c6f6ba1c0f9f8cf7fbf84e87efccfb1cdb20f8422538ffb71333c6f670ff09baa7ec25d454399cfe0b918da79569d2dc4cfe3e0053a1d7f80b3d86ad4382e573f8456e261f48f5306cebbd150559a7ee64a6cf05cfe794388b38f1624ef8c699bc6ef5957b36a29ec37502efcd62a15768ff14da894d3d8ae574c3fdbb3ac72cc0f627341cdb15cf18f5dab01fb445ab76563a68a75d0d9ed6ed719))
(pk 8 23 0x45c6ca6ec416ad1fb5bc36d9775798f4e69657253c4746f367f3ace2232ec78626c1fb5e01ca3a8305c94871dd90a449746295bd5a5551cae83bba3bbc8c437ac78f2399e367691e45dd349d65f04e5f11daca38fd1b8a1b23ab5979ac630e58fd71d4ee930d9ac62199bc8ef16799d0e545dcaecf16a8e7223a1d0505cc64fc508e26368f7f301765051b74cc72df6f3bf023dc5c7b7f2e8eed99cc0643a21e15f6cd34ca703c0f365bed03e7c0fdb406b70f59d1c6b8af8d30fcbc7f07c5cdb340fc06430f6d3de059cda7f369b2a078ae2abf547348de135c3715f719))))
(br 163
(br 172
(br 174
(pk 9 27 0xdd9b39a67e8787ea4e63d56fb9eee4c2fbfc0f3f87c991075681a240fd9ab7e4c1a66e1cda67e9b479d6623196ad56f65e1fa21ec3c6ce249f4218d4b022659787d5a6710a07aca3fa1e057c2607eec51c3d26654f8aaa9779d0667804cb4715fe473368af9fe9f8a005ee6cb29125fb76751d4b2b77a69f195acad1fa13e9995832383b8e4555dc2dec0b3f4dff11c936ecbac31b127ee7f89917ea50733953fa0188554b760cb168e2a138f44c8a7730744cf28e0c7ac3009a784d542fc3f2459493ade3db762b97a7c33b99d65f9321f2b52d3e33afcbe5691eaf8ce7f1fdfa717fc3d15d3266e8afba0c3ea91b8c57996eaccfd1fe6dbb00e2bbc031b8ff21952a49c73faa3cffd686dd12f86223f78abf8c47f676b0cdd751c727f54b095e59de25b89b359547356a59c73ccf7b153ffb8dd80bdc7c36730788aa47713d66d347815f3f8e784998b)
(pk 9 31 0xcbce61f7f5bb3fc4850bd4d06ad19926a91fd5cea4f9e37aeee458fa45aa93f408ab3413c58997e3708516b3c65132c2014c2c18e4aecf1ea7c6513da72dd50caba61a28b0ca5f81872b3195f3eb12e2dae4597e7522c8eb9018565d225de6935c8b2fd6849ae8f335dccc1bdda638ab59c8a6b8bf3e751b8c2393cd831b28c0cce61329741ce0c9b458cb731b246cbf26402cf95a1377ea26713232a7f3d88a9319326f6a01cea9e79efe8c4cc635cf78798acd21b865550cadf2774966ba2d928f6993e3700c79b3879f807270ac3f1327260d72754b5936135856e60bddc3c17e2ca8037cdff6de7f35b5678c26c93de5c588e671954755383e7a45d6917a6568a8f5ae3c6b9ef10d5a329aed261598d769bc654e0c4cbac1514e69957cd6ff95131549956994c39209bbf8b32456458f9dfcb0eb32cf8c33e7f926a333aa5052eec633132fec407ba15495c50609b0654cc171fa3f32bdc71361695266fe1fa65264d3ad0aae91215030fafc0318e0cf7967f4f8a9ae1f1b91))
(br 202
(pk 0 0 0x0)
(br 183
(pk 3 5 0x3f88e376e0945)
(br 185
(pk 4 13 0x1b95fbdfcea6dac760dd22656e3674f0f8a7)
(br 174
(pk 9 24 0x39a28db063fb101bbc54271fd8c597e0abfb59df6624f3ccf34dcdf27cdacc566e5f9aeee690855101566eaf0308b47a93db76bbcf509d83718d6ce1ef099eb4f98265a6a512166489132c1d1cbbe7994cf5d1ccf739f7ab462e32eb7678cb3239a1acc478b3069eaaf4b04dc37347a7e9d412d31b839908cac2726e6f773f5162fb3caf36e90a45cf52eaca3d800eb678ca3cf5306265de2b762dab9d4367517c9916d47ad3bd5ae308e651edd71e8da8efa7aa4b6238b2bc6449a5d9225dfe8b28b7844c98401cbafe1e00c652ca432eefe3d599743c963711c890faa4e25f8ba8b3a788e3d479c6757b88bb25b75ce25faa706d59b6cf158b87f2a36c1824718bbac8b95c1b9de062263162122d6bea960e6595bb4b3951c023ccdad8341e0cda2c0500ca2e6dd80889f3459ff5a4b718555b009c6ddb398356c5c3c45917df454730e9beac1a596dd3c39a5ab4f1c5be9ea3a2e5b2e83739712b51657952387c5d45ce37f1855c3f3acd63f48edeadd912617f1653a9567b0665071c7a2ce61e713f87c365f289a566318ba8e1f8a8e716723d3ac2fafc99b7)
(pk 6 18 0xbf34edd65fe86e49b76c0a2ecbce2265470c29eb05132618bafd073c61e8dc2662c573cdfc27cf228f37506e6d830f))))))
(br 166
(br 174
(br 159
(pk 7 24 0x1d4e663307d951cc601b487a2f1e1b759473b873a64a39f48b6359794757229940f15d8cba7519447dd986b4963e38cbad30dcbe0eb96c2594bf1958d1e3b96e8bf8b9bbbd17cea4c83e6319be71604c9b1a750998f17c83c5b8849a2ce72d3d43e333fdeed3568c18186c6e3334a2c3f1e6f5dd916e2eb86b2f0b7fd573bdc638869ccd24c86d289375bc8373d)
(br 105
(pk 6 32 0x2ffbbc62f3d92eb9a55c26b735a59ccbf3ac3721abc7f91869a6c6c85517f4b73ac473c86e43604f77787d6046950aad945c985f45989171e32917a6a263c2156703d2817d23d)
(pk 9 32 0x365d7521b47806eba23d0cd7e3cc7523458a8f58149c1ac5478b17624b4987ea45fc94485d7126e2c91e97e45b584cd79d7ee239812bc0611c5fb8f456281324f16c2c93597e3d67093264b6f77309351313a1a0f6830c853af2406c65b7ba500786b771ec73cae22b12a711e98c4c9bba231a5328964e216dd69ba454e325479a47a349c45e64e238b65eeb9327ad5e650068bf76b0de49d61948ef206fbadc866755f3994588dc16dc4e4351e2fb2f0fa756788c26494551c54473586ffd06703152e86e238cdf3318b10abc6511834995b8bea2fe98c9e4b1b659379189271ecf453acc6714f55b11c96ae71bae2a0797c9674371607b3d144737aa4cbf3ad441d27642a2e1bcf08f025f8b636c6a5f503fe496ea07b8c79eb91657dc49845bd317bb3e2cc65b3acbf22cbec303517f9ee2f8a93c018762df54b27317f5d713d9231afc7a759320ee0645c782ceb33ae837188991e97e5944f0f3e574e22384e5f1e6894c175e00d6eb65d458064cb98f223d16f2237c6b77f5140c0b3d0db99d65f88e3893da0c47a2b145cba239e45544cb8322c1a4c8e45f7f4371f)))
(br 180
(pk 9 39 0xceb35c75faca629a51d2ebdc57efcebe118bf4276dac78a7932946d235c7d2b43c1dfdd465524c51c53f87caac962cbe3c4a61f70fa49bfe556b0c7ef3546bcb154c33dfd6eb9568d638aa5457130abcbea1f3fc59162397ca335d1e4a1333ccb44c63586bc53b22e9aeae543e65319ef1651d1871ac51957dcfe07abac72984c3f1632915a4c28aeb30afcc687c088a5584278b41c5f2fcc6cedd85f83c47153fb3db740f6b81ec4d22a8ffb9b1d615ca8aebf329e847e1742ef764ae2f9fd97d1d8133a89283c7a397f4135ed1b76635b188f70f819e4ef416b55dbb36c6356a1cc5d6239170715dbb69153bb439e37be5e5797c57c784e1b17f0be55a6765f2d7e453d090ce36cf6f5607dc7af9224d75180f6b912d3ad0598dbb1535f485a75c630df5d753d4b6e6efea1c93015d6169c869b658cd23ac43558d1251ef1dc6961fc8afa2c32243ea8c2c690341c0ee99d736ba02afc6961059888fe9a21b3cc3c09bfb8f4542b81c593251bbc439883eaf3f8aef26c82c9b9e35372980c553e480a50671a7ab6ce9cbd5a257172cecbac5a2bbfa777ac251e0797c6b952fc41fddc47a37)
(br 108
(pk 6 20 0x15bde1f45ccecbc3a3b9b236ba2e730db3abc3d14a3b7c192db6b1c7b87f4836167a77eecb75b1c5eea3f8c3d0911e8b3c88dee7109b2f2da8e0b0f17dfcdda515)
(br 196
(pk 0 0 0x0)
(br 102
(pk 7 25 0x4504c86e2ab60a3d2bae96f923dfbd6ef1897ae45719ac470ee32a5baa1dff13d815180aad8a47acad323c24c39795cfedd99cf70488cbe4390e7160c6cc61f95caf03152f532a5c147fb73dd6e019b253a77e4932453d0f12a295eb7399acd88e71b6c699fcdbdbe2e0264ae0b5d3badc0b7f224468b89677c184c6cefc91e879ac77b22b975ee54eb)
(pk 9 37 0x4c610300c03570f3231c90eb426eb90e1311db98c3c1316efca64aaf349ee5386e8b766715387fa3283abae430f8b3dca3c1aeb2f4384c4c981e78bb3d41e79e313708eb4245edd1c879e249d3175c62ef5d6e0bd592aa769890acbc2dedd94c2674ffa922bc55f44756319383e93a78eff729cce1478a60c0dbb11a2e1e0b69ab7fa614a2dc3da6efc0ffe8ba125309a8954b6ecb764a658f33dfc22b18da1cce47ad807ee0591ba5170f1468a232250e7f95c472ae0ffa4a2dd0ec0a8eeb8e98def175a7f02822b4d5a498e43f65ee905ea6caf52cf4399dfd5d75c260f3a3b71d58dbb058791e940f2b88e652ddffe31754667257b951291e0b2d9feddbaea20fc178494d3522e84be315009a90f6f5338a87d2543bae6c4781abc162b4657bf81f6e1d474f182d175bd4b4dd2f8ddf9d3cfec64c8540f6133fdc86fac5b586c7ceb))))))
(br 159
(pk 0 0 0x0)
(br 172
(br 155
(br 119
(pk 8 25 0x1305885d4315fd1bfaf91be2b026b9e48b6e7308ab8f584a6552ccc46d0b2ab0817473c9108e229317e6f175cc7a6717e3a88e23b4b72e8a7b31be3c059100842accaaa967d19517e3780b51d1d5bccef94fc938f604f2531eb0954ae1e11c118a23c882d7eda541e15c0877b33cb9b97259b12b92507776f322d6f1e97b842ad535cce94753f56edeac09e5b74d2da53355dd0995d84aac61bcb31d48b4629d89475f94cf31e2fe4dd8657611de586b898c6b30780cdf44534b3f43eb0d5bc931bcae47de631b654c995c3dee605475530ef5461159951e68932598337139f)
(br 112
(pk 7 27 0x1f25561a2adec90988ca69f1a0fdfbac08aac09ecff56f11bdd3ece1b133b79b42c6d7f4da514e02ccfdd8a1b499eeba8d705d184cbac49d1c26514aa3ca224c42537fc0c469fbd64a9f2ef2d1ef73aaf945a7e2328e7ab38678b2a51264e853f84519f80c174b7780ac2799446d81132f74fed37814f79805eb754ff362aa39d546f71b88f63158e6e8a953ebf)
(br 98
(br 210
(pk 8 30 0x2c6e2f9ca9bb02012bbfa449d3d64df551015d098cf6f58755b66cba2ec53fc499131ed08919dd138b06f46138993382ea36decf8f1eb34fee8799e1ba7dae09fb493369107fb8ce04c6e2f6fc87247f54db6d258dd7e7425d2fee4efc265ee7b91da7b91975469f7d483e15135c96cc2b28b6b650998cb74eaa38bec09527b1cd18724628c8fb86e4af98f7b30dcd7775b5f2f5b996df2cf9690bb0de3c41ecc566f)
(pk 9 26 0x548365d8b36fdcf64a63da5ed1fd43745414f66358eb72e928e6cc25399f03556ede988e9f2cd87a8ef440b30c5b386d365d3dbdc462ca8ce96eb616d1fffff724d777d546378ff2a6d966da2518fca6dea3fc93515198d2c5d8b5f3598de39793baebcf04546a57988ceb6de1b6254b6ab7f546d95252a6cdee69264132ff088f223b7dc1bb394c1bf7e67ede599bc6214dc9fdd54fb5799294db7aee37f7c78119e488dd053127eeeee9ae7b5b974a7368d702e8d489e6747bdd4645c53bbb7acd3e83928a734873d0fc84039163788c17cce0b1b7aa050fdbd62cdbb2900eff4c99b7bc1b909ddc2078bf661b96572dc042a80a77bfc49955ecf9134b8b2e92ecceb33d12f544a705f3aa6caa230fb9eb72ea3df347fd0992ee0de7bfa2337adcae0fc4c95c458bde2dd0916ba5994e75dc8229f33ba108acfaa6f159ee7fa7d2d467bc536b186e675f84411b335dfd254f9bcd27586f8f13217))
(pk 8 27 0xbe37ae4a3ee853a28d27acbf30b13c6a237c7985e4afee34a2988b79ee5f0a21e29cf2c9339b9f0770b27cda89e4d2bbd19b46f51fe81ec32640b59a8d14f43cd18fd498ee5197d057f514b9bbbac6237b5e58a6672a04586cdb7c784fee2de3d89ae531331635c9fa7de5798d79fa2a9b89e6d94c6f110dd992926725e71645fe83cdfd35ce6885f45bc66209cda4dc3785a3d16c0d4926ebcc2de0f113a8bea913d4768276223f702c5f5fcb151b87ecb1d65f98954d984bf2f9f277224d7288586f3d11c5517f5))))
(br 127
(pk 8 29 0x30984367e2a29884fd7cda6b947896553ab6f9fb98884e3e5dca82cfe15aa8c76f50fc9351c543e884ceff82d52839a53e536d07a5b101bdd172347db762cea7307819b02cf42aeb12c1f3f9bb324d7e1b17ee6a2030fa2c4eb72e8c6ee7f0e2b336961fb2f478bf0100e2d9e443634eb463b88fb30acfe7351b2473279d624987b789e96c2bf1fc7d2a4a71d6346d0f1e868567597e07b6b24887c0dc37d57987e8c33afcd3075e8bfdbcd0629c9c5f9fc9766bcd88ba29ccf02989664fe22736f53b986ee8443abebda1a4e829fcc40c1a538563789e738b1ccc2d33fee01e6da516495ca3cf21f3f8567318421758ca1f9f81ef253248ee0b7ca2fba62032a57e22a363)
(br 119
(pk 9 32 0xbf0ae6a97e49313583d4fbff14d56c917dc5ffcaee63a31304e0a9fa4dc1337bbf29b0b6813bf49334c88a67727f09ccdbeb49f378e9e6385553691b2675695406215e6c2c4c34b14cf22ed128d1bdbb6b0378586f15d15fdb5a9f5c8b4a693704dc06abe9a7caa3d3f4066b61132b47f1586c0de86dd306b6579ae7d614fd3e199dc75f5cfe37bb00e594cf6cac2554f91c8afa50c03ae9a76e6993e02eb147549d482d09d4b549f1e9a6bf3f4b7829245f902455ba6d4988584aa599dce66affc0cce56611cf0e40a6761867d72aaee9f17e2d7f04edcbd2a9cbf22553acccdc6aee8afb18a17ad3359fd3edbad9442c31de297e3494936eea4a96ad195a6b61f72a0349cb75fd3c8c72eaee7535d18e494c6dac2679bc3c07eec935dc95146f0fa0a3d610fcc72c17aaa78a9f1a9373abbf29b08357e167e9aada0f1f409bf4679c997586bb8552a4e676cbb4a9a38b5b7a8c6235c9cccbf3adb788ecf33acdb550957bbfa034fc3e345ddb56ec5fd44674a28ca873ab3abdc8835c49fbdc3cbd17ef5b0dff51339994cea25bb83ce669599bc692fccf379d56edb8a6a91658c776638f)
(br 113
(pk 2 1 0x6995)
(br 115
(br 171
(pk 9 30 0x1d5037ac474b4fdb5050accf37a829fdc6aee6da3eb29bf542b3dc92ffd98af3f2a55aff299387b86ab9ef47277f577511bc9e09bfd46c08a71b2a95bee132705cb9158c65bc5aa24929acf4cbd1af467fbddac4144e6bacc1761d68d8b46f0dca9cad3d79ee4c7b8562eed034fd66abebb94cff8dc2797df8e226efb81bbf3fc63a6535111cffd9c78a852d737af73ffeb00e3da65309dacbadb00db7e40b7af76a58deb73186aee5e81327a3cf2cee4cfa397ab935bfe537cc162d1bce9e29d2d88f7f59b1d567f267ae86f15837d315ffa2b9fe373f1d4b936ff9ecae5d7b8ee91a30ad6e3fde28cffef7b97566577f0deda0b0ddccfe945eceab72b88a8e271c41e655624e11028dec09137368d1760b805b92b4f63a81d9822f1ba79eb31238f65392cdfb863ee2b1ee6f732b52e7e5ddff0822498c7cf2985662679bcfec95ddf21bb381a66136180ca6551b6d18bf9747f768d9745da8dfeb7398067f8dc5956e0da31bd9c7fa8c2b58e29d3f05c053653324b24ba532a9ec6d6e4e09bfadaa39fd9e7f94c895)
(pk 9 28 0x5320a56b6e780b24cf6709e3e9deea6dc20dc3cad6d3a9fdfe6055caa19cfe34e6540d2a7113d19442ab93c8d0ab453802a3ef649d57317c3e815baa491b0190c070ddc9f86e6b8d1cdd56703ca386cc2fb0aa95a61a22fed17bfd33c5f3caccaa3375ca86fe5a629d92ff3780f4b2202a8e7fbae7b08cccaa2af92e868d974f61af93fc3cf19419e9e71bae24c0622e22f30fabe778064ef230a4d652f317cff18bd88179f540396e9265d5135d689315dec8e1384e24d5eb4aed01a05030b8ba03b1c1505cdb38815eb0d13bbdf25d2ba5dc9de1a7b1f126e675dfcda24e10c2f5babdd0f05c35374f5b6d11bbbcd88da1e797f8e3df845b62a063c9d54709f0cdaff3e6e201d99817b2dd146264456b40b7d19bc62b32e8cdeb05c34e9eef4b828c5eb2eb68f9057f0ea09d1b0c56b42de7f2488c8e1bdb5cf3c2cc878de132cc0c5d1f3fbd62bf7))
(pk 7 27 0xd942667712ca37b242779364bdbcc63da60b1dd9787ec5118ee5514e9f3c82cb2b3cae27d1c13599116f6b469ade4ba259bacbd23806ad5119da4eb2fce4c3a91c2cbe4798bf9b5cc03c665d365f3f884e6628a4988ec0ab5ac6b6d51d3e3795a0d572cc9d4441af636552497e473995))))))
(br 156
(pk 8 25 0x8f4991e72bd3986ea3699ee471fea30e5e28bbdb76d30e6f79eebbb2238b2644c7dc67161cdefe53f05f6767bfa576988e73da2be3ce66d67d4a2c991ee06af1a3dc1a1bb161157604864ada5b7f4d55b99eb426546ad9f146bbbd61597e3617311080695813db695ce67f8e6ce9f8a0cd9e9434ad3654ac184d474144bd70ab6e224775711dbd46966ee9a4cc2bd1adf4ca3393bb86397ec4ce1ddbd5a6fe9895d4c02bfd3f15f6c54b1e053fd97a0aa3b02136f578a2e555dd3f199e501db4eab654b5404ef5a6797f4d2ad3596e8c88359f3e0e56c992ccb30b08e0cdeb3eecbdc47c265)
(br 174
(pk 8 25 0x2b84f1eb30324abc5f698f27591c3bb58346e45b38ce426dfb8955a67cf2f7fa60dd0ad8470dd16722db98cf6e0ddb86b03141a791b09aeeb77f4f8ee75926b9f4d2bbbae238e9fbd444015d3dd4e67f59e735333c52e966f24a22bae7c7fec8eb6b0063c4cdc4747a6ebfca960cced365eecb3c3587dcca156ccefaf2d91e42692cef33f57a2f6ddee5d09de5073e7772f369e21614f929faaf349d65f9ff2f8189583329cc99)
(pk 8 31 0x24c6959988fe01fb92b76d6ff87fafad3295e37a9b3a665238698a3d95f555e8b50e23bbf7d5e7d4af9b2c32f5524ec31e2e5e334acd799ac2c47c53faf59c55366a83381aac5867037b9d6af7b02deb73fa94b75b74f6d9475ab8af2be05d54672141c79989bd4ceff15811b5304e0335c582ca621578fa45a3c6574d1884a6b30cba63d359fc57af36cd375c50fa6980865c279605d97d44c6b08afa81a32b8b48f7591e962914eb7f468592fab0cee47b4ca6676d875c5550a75d152664761329aabf08e2ba0a679fcd3132abacba2a85c57318afbdd8132b764a7b3546dfa5b8e5bb36d9ea3152176a87d3d974b7462cf8a373e017278a531b99e56a8fdceb09a7cbf1097ca93f85f75989a4a6391dc7fbcd7a2aba4bf4f52f7ba758195ea650e67cfd26469cd83))))))))
(br 127
(br 156
(br 108
(pk 8 23 0x6296183759a11b88041751d464496342bbb3a0cc8551c024579be3361302d2a7c0b4b1b7fd17518e492058797e0585d665ebfeb38f02c0b62278c7fe05a24b38f02faa10b38893f6bc88bd4b3f6a1b306af109546bb58678cd94b259a54cfbeda6b309d14bf70faa395c54ff4799ca6dd95296354a6c1123552cc0a14c8bde7cf9b11affc4f913ddc7ec7ed1088d845acd0d52fdd3e2a550f05489a87d13293dca90e5f34b253654bca3c3e817b597be5eb4fda9d5f6d31f)
(pk 9 29 0x129492614919aa11e14b199e43db72db065fa7e1a3a0c8be67cd25d755f648a4e20b82a92712f9d70a9fe71774e4391b9e75ce33932d2afdc8bfb70dcb30bc985a45f9e99f3f6a2a5a852c44f7cb56497887d2cce1c4b42d474fd5e0bb533de4db0b5073b052c586e462291794c20f9ed5835ba7ec3660bfba1a6bdb787d9235b33d3977d11e49f29613887df63b4d82862f21c64449112a6aa8e9f18898bfb73caee230d6afb1aa5e692ff260e88f26c22b76ec6da4973b1240b22726a26aa03be5a669649b2dd9e43ebec6c7c742ecd4948496ab33c8a50705e5d18965f91934680a249ea7d77255117e5b5c92f9e617e99cb32f8b2b88c668bf4902f232c712fdc6bd0bf2392389d922d2249a4935e99c04cf25c2f95499a587c42cc4f235faf3250ac2e08e5eee2fc490b3d00bc18dbbe6d16a0ee44055dcd9098cc6c7aa2556795c953eef5bb24a4bd30b0cce3649218496267d9c1dff2e4c57e0b8c6f545a9071497e5422d24fc163c1d42b83629fa7d772d92c78a4efbd0582e17bbaaf4b790f))
(br 121
(pk 7 23 0x57be63490ef7216161c7acdc70ac2f7fc1ab33f5864d3657bed1ef9ff89c6bc716be617cb8d59e5d14a7deec1a5b8ece1c77c8d6d4f85f44d2fb778a464e3951f65213cd150b18566d20f9f867973b09d5e2936d772ea3cf21782d84322a0bd1e1915e3acc76f9818632d1e6c8a97412214b9fc3c2b01cd0cacce2f14faee9f8ed244959f74bf)
(br 116
(br 154
(pk 7 27 0x56bdf37dfb87c429f84c792308cda681771a0e11ec8440a3706ec5f187be2eb9f6c60dcee11318c89689d9089eb52dc37bb87a438d888649f96131b9dd25fb7c63f5d4c4729a09b19354caaba3b)
(pk 9 34 0x1e221f0d1cd8c4bb177be6a3155c8b4a603dac79837cb98e7f619036ef6df2de6d8eeb97c99cc3f6f5a0e53733116be67c859e44f5e8161faddb1a1f0a0f2e89de517320439a0fb4168906b1e961e02929c5f33985afb5d4911e6cd4d5619e47c02e8d789c44f4c1bbcef6a97125860f1992bfe4a07e72cf9f540b3425797d97071ab0cdb2a9252d9cef7cc841b0258cf9fcb999607c5c684b745426af272f4ba29c051dc4ee6e555e6217dfac3187d7bb6f2488caa8713e59a99dd50fa9bbd6c43260cd90c8ee109545d860b07c7a8bb156fb1e0d531bcd0169a534f84c467f95c9435bebba4b5b4b787cd8dd85724d73185cc3c0b2d0bc891cc16d906e6a35a31e0d259b55788683c26532a974d575486b91cf08b51e7195c6734ff05d3e23250f57c6bbbc5b58c4b6a92155e4abee7e1cc3c77cfc6ea239b1e480bca6615374fbed46535bbc6893a599c51d114f5e0258e5dcc06add1578f4ead4530b28f74a2059ebc95e5d49068f9d95ec20bb3))
(br 102
(pk 1 0 0xef)
(br 160
(pk 5 22 0x6cd5b4e32ebfa7f19add053c9c5463d0f94c2f25b39b5440d7a7dc786fc5dd)
(br 169
(pk 6 21 0x149fa29deb690c16fa96c926ac19f6dbf316836b7434b6554384cd4531e2db555ec40dc3c1b8d4b8b546af1e7e629ce42b0bcd8bea1a872a96ca71e433555eff82c5af9b0c0c7a73)
(br 158
(pk 6 30 0x4f83721c855e532190e7a6c777641b878bad90fd8645d9e6ae45a359e290bddd1184c942b59b6bc51ec2fb)
(br 94
(pk 4 6 0x1f2c444160306cb8f237)
(br 113
(pk 6 23 0x5219cd46b0cf25d1b81b87d02f9adc1bed36668a066fdbd661f7658b5c72585d9a370790cd933cb85eb903c5619)
(br 86
(pk 5 17 0x9e35f2fb6242dbdc71a7da245383be6b719c9e3c2f0ad2c162203189dddd)
(br 163
(pk 5 17 0x288d1b1a0d1b95c925d018a4c9f706b56d037a38106d7cd51c2f6273)
(br 112
(pk 7 31 0x7d8648d77e116d0b9bb1bbf3f88cd5d714edc0995f2d9bb752375d063693df4db4df33c993cc80d6d9b45da7ff1b87e7d9539df83d84d52464ffd7d24b6f7ac875e57cb8c63cdb59e685f2dc7)
(pk 9 33 0x3709f36f165e6c9aa2d4794b0c2f605173faf4aa0a4d899e49574921ada31975cca1c46223595f20eaa492ca8b8664b660d0e36121e09d8d5e16357506a817a78efd75def18bb86f99ccdb9b423af13ddf8930e43ffcc6eb5281c333bc8dc83afaa604e496361a817fcbd6718c250e37125e9e537cfedeb960f2e9fcd445d06e65cddf353709b0c937a2619dca6232585aaf9df0ef58dce66ddd52255e060d8665b62a4d977e6d7a3bbfe0793ae8f193c5d3a0c664d52446c33e6bde46e3ca9bd608cfe6a278dc3413177cc86a3922d03df3c20de3c73721b4dd54b7b3ddf8ab4dc1bb7c79aab74b7fc06bf63da6777cc07bc8f2356e9644ffbe6162f3295325ca2f3b43f63d2c0c1f44810f7b4c061e537c8e4897da49050daf1dfb64ffbe4685528396c27f7e6ce99d7da698fb066a513b86d0fa6658dee875e90f57c922334fa0cfe67350130ec19affcf927cb03f23f30a4ce838eec19a87c0689124e665a1df329bffca6f587c2c1f4d43e7f86898dd881e2b9a3c868d3b73cbbce2c943abe6bbbc7)))))))))))))
(br 155
(br 156
(pk 9 32 0x612362cf12cd913fcc2c6126977c617b0b39f4f2225ba550b7884dbde88f2ce2791e756798d2f141993937ccd35d4617bb6692d4417afc8855bceacf6de1f1e77cf8ee112582c3d3f2e47f8842cf683166479cb0bceab1d177acce230f08a5c2cd95a0c0fcf33fc4a36e47edf70ee33c7bfc9a11f729c0fbb89307a50930891bfa39218b6599d9f662ee1e6df4477256a99e4a9778ade28b66d7975c5a3baeef1107b3cf3c5b7b2f633fd167e4577846cc4f5b8eebd6d4fc165f0cfee6b9a4cf9f856230b89facc17a24d631196e8f762032243f7882e59badd23cb7661e4b2f8f20bc50bc56f0072898d3f719ee5392ce3dea05ecdd9211b32cd34be31a249bfd05e97140b9465c791e95a70b53bc5163c2c9199ae15acc03973c8be764b0ee6bb3c1bcd01b6f03d660b9716665a28c70837116833dca705d3f5ddabecda761313f6af61dcfffc079fa11b335c164347af5ff02f148908c6e2273db476496a4a115999c05c2bf06e4533c929566da3c911b528dc6279c78c57eabefa83716d78562795)
(br 83
(pk 6 26 0x6d738747b68d424d7098d95df95e5c52246e47bf4093b8372ecb8e6d51242c6a324b97e6837a2c29f3dacd3f155c97e3b)
(br 186
(pk 7 27 0x2e945e588784cce2aa3299c43d7bdccafa3511cb5ea8c79c609518a2c3339c9c7957dc79f99b63b86489151bae42f0ac6d369398d14466a1996fa85e1b0ce12e60ed23486eff1e5468a2aae0dd145f15018370faf06cd2af0f17cce2af9cb83757b0a8eeca8864c6ebadfee6accbf)
(br 102
(pk 1 0 0x3b)
(br 166
(pk 9 35 0x4e2dd124c1259476bd7cc66713c9b109b671b3c4fef2dc5e1584f2e4b0b025d7692e8ca323174ee16c9e296e0f338da34885077ac2debcc871e673fc0a078494c53a1c961647919b1d5c64b11d185d3667630b72d47f303ceb14771b81bbfa3b36dd74b83db78b50ef7519b678ee8b5e07a8cdb513fa123b912f7341bd6d95f315e1dd2c3f099c25b7a9b498eef77ac6ecf13c2bda0de5ca2ff36858a76a2ea1df341c5aaf24c51cb24d9eebb98c8a8614b8795df7b40543b6f64885466b82c2b2f87321d15f3341926391b98d8114e07918bea313c120d88c538ddacb4b91eb7c2eaabc760651b91e42119201c5324c6d7358f7d41253962a2d0bc16059fa093542fc235b70f3b3f32248f3b95c478c6d4eaaa71b150f0bd722d25c553751892a633cb84da4364d8e846bb7e63c3e9545d195377ac2641d4c86f981e163b9ae448dcf70676fd87ea5f0d783cc7b0a9bb3cd56de2a741dd5224d70586dad53ae4a600b4de8c2f1681f2efb0d4ef971e47fcd071691217e4954263561af018668b1)
(pk 7 25 0x4982e2d5dcaef24afb399fba117da5d7414c6331ac50a87a8d9e972aadc7b2484c4227a1c930dcc41bed190a26a095bda7525aa95ef2dbd0718fba2adc88f0588dcedc31bed46d3e2335dd667603))))))
(br 159
(br 91
(br 160
(pk 7 22 0xc263039ad366f56d51b18a63ea498c72a396caf0e51b89b5acd3a945ec46191b6b5925f0c7b7c461633b8c61a191c9a44e973d8f59c064b95c069f31a8c7a53b31b4c67911ad8ee7f3aa8fba10afd77)
(br 162
(pk 7 37 0x34c6caeec9c50e8be98d94deb16ae4372ee85f19f1a7ab8a2e697f48751c3c1b9c59c7f62347f595f303dc6109a52e0ca894db6f99c81e38f6924e3f2179ff316b86cf436f7a9ae057c00e15d68c2870795d4736ec8ee4975e0a1b7510e1fee56836346e6ed8dd906ee3188c81a6d989b6ed66ef9cb9bb3b947f72485f4614c6bae6322513497e6b8e9f3d97e23)
(br 174
(pk 7 25 0xf269071792ca39363b9243764cea331136b600eeda12ca8a7559b9a0c2b5933ca7a878abe5943da883b571cd25c0f1a4cf47119ed3e751bad26a4be6032f8677706f9782d9a8a0ea7fa5711b761e7b3ab7a9c679eb8d439718cd4700381eb602bc5d9111af5d3ecbce2572dd5dd8c39193f8370b87cbf)
(br 173
(pk 4 9 0x113caeea319bc4ea4998c37)
(br 179
(pk 3 4 0x45af1c3e39)
(pk 9 29 0x1e97e0c60b155e342b5e4af73018d188bc7f5f98cea4935c56d9a5dd964bea622f92ee25f99c0638d5fde3c8d221675a352ebbb76a331be6ec9ae49f96a2fc356d3fe395c626c373494dee1a8ff056136dd80cc92af9475b6428569f8ccc71457b5c2f313f85621000e37c9124373d7cb516e5c8a36e6030898cd72da991479a8c66532df4243a2baea38e40a1e349e5c4af349aeef1dce603efc07bcab86436ff90c7a78c721f2da28dcfe9fd519fd0f0ffc6c26c773883eb18e23206fbb0cbfa242a5ce24fc93e9e0f611e9cc062236711215fc4b93d109f9b8fe8dc327f7c9fa2d5cb0a8df4828ef6b9cc118b0e0dea41e6c38b5d6c7266f516f6319cd7dd86cd71cd18fee3067dda8334bc8fec14db3386d88645a970db989f4718bfaa28738c0fa723757147f8cee3fa5db74196dcf5af0c2e269e691dc371ca0e4e030db11c472a32b879a9fc44cc867af5f5722d7adf56ec0726e3761bb1a2a8c0af9bb1217fa0ddfa3ba98d2bc1e22493f42b77e1138a57c2b2d87d3f46657079d4b1e8f1400e38eecf5ab64dc7738fdcad25d978d3f8563fbc9894708c5157d6de975c88724c2929370197e68e3f1097227f51a2ea39d466f11b0dc1ed45f9f))))))
(pk 8 28 0x5f22cb856d5de6b9ddb65f518b4c344c6311918f7924d729cd398f42f8657e699e4a63d7fd4535fa2fda64567bd124159b60078aa26a9cc1735c77b92e7ba17c5fd99dbe603d84863d2b9298df377e7329cd6925d3e6918ab4778a1dbd8d48c943bdd8dddc2fcefc4056d66ab4ad0067705c6c327fc25f1e9ccbfda078dc622f9b6636ece61b8ced23bcfc612f876d3f61f))
(br 158
(pk 0 0 0x0)
(br 152
(pk 8 29 0xe5176b2a974267b7b8ba370a3cd751d01c8824afda8bf7f3ea26573da039860a9aaf30fdbdcbea33ed2d1eb9774c6af9cc1b5232f13c8de6ec62b7089e467bca59ece26f439275a003e48c524af718f437cb91ebf6afb0d1de44176ed743c22ed61ab335d4747aa48989fce6c69f00856a2f41434fe31351a8bc1ef9d48578546abea39525fa2be0f6adf351c78c2325f7c9ae791b7919af11bd7a538a2a1f)
(br 174
(pk 7 35 0x6701f8f244abc7769de8698f23c13803b50fdd4032f893718683d53371ab66477a9365f1a8bb236d9466232ba29298e1d5c7978c092de5a9c68a231995caaddcf52b45608963df9e1e34b8fb97bf3c265e7224dac31c6e2ebfe6a7c677b0f88f0285668337957cec54a663)
(br 163
(pk 8 28 0xf63f98d753e548c7968f2be8ae5de3d0fd2d18e9b58068934c846b7318abce653cd25b495e174f8d1cc04b71652efd9265224c52696a05c3186edef8cea27a1d472b9c60baee0a5ad75d769a2ff66a7f3b7b95e5796a2e27357b9fe572e8a5dd0a462b934cd1c5adee2a25dfc552cbe55f220d8bfd81ad238bf80cd53f771fc552dfd9db38229a3935c5f5d317b9a80d5e9251cce55f349dd98522a897170d713ec7d61cd5dcb755f35691b806bf91fb326ccc4375f8e20d8429419a469a8cc2f4156f843707310a553631eaf8b715f14bbabb95c173fcbf8a1f)
(pk 9 33 0x1723c1b9e0d67853999550e499b549ce69ed3e27a8d7f06912b5281e63669388f1acf414214fe78c26ba2e98f7437dbc5350597eddbec6a2b588fc066c8b65c2b2b4db760b8cca252cf3da7c17a5378c43ce3c46289c031aa3c45882e277907ec7cd169c9b4c317969a0a8a442f57f786aad62449e4e217ae44eaf0ac2c35221b7b56202b2f18e7a1e682e05dbea9f37d6f7500dc44e111bc3260baf2f85264b5252d82e2718b4c6eb4ae8a17d152c5e711edb86c24c887d45cb6334f538b5414171e63179125122dd273659247c5691a8236b6e493419262725f10ef22e948b85ca0cc93cda96f3e257b25a8ed90f3028ccde5518c50a5e44f66730177b51fec06eb426594b6d53e2325414de49457db7669ee85f1ded4e2b7414fba3a2cd41d9e17fbab37f08acd7e0ad43cd8f389cfbc2769774d5665fae9e23f4ae97059a4e6031893b3e68b7661dc8c8f5d3da1c8ffb3653ed0526aed105d66f138cd8d0f))))))))))))
(br 108
(br 143
(br 127
(br 154
(br 136
(pk 9 38 0x5d2831b749b6828656232e666e66c0bb24ae2620149c71c91c6bc3e8afba2e5305d5919b1203313aa1d077cdeb9739a3c5f3c9d3d17150f03c05f25b1c41e537c8ddb8551ed46b7703ce4337c67188a1cd46dfc572e846ee51c3c5f38aa80b29a3cd8efb71c96c04f797da1e76bb271a894c725bd598136fb94cba46633d617f02034b9c62d41ce62e941ac756f8b415978717f5ab19b9b8e5e36ece35e67517c3e94d8131c395c5d5b0e6e20365e82a0ff1be4b7402116a59443d6f4b31add4444c0ada5c1fae965ca1985b4c604e4aef705a596d327b4c097c3cda0f38aa887257f597879aa0a5ba36f8dfcefcead36d256b71d33d70210a5bbc66836f55932df2f08c144f03fdce6557c6718b853b7231fc2f87aa4acd02e7906d16e2bbae9b58b4e61d113c979f18f2f109cc9a5f3de3c36d50551cda025536bf8f9dd0215a705c472eaf4f9ebbb80cf4f2759358e3373299302ed47f964a657ade79081ef51add17168aee27f3b)
(br 121
(pk 7 20 0x71353ab028b9e45a871aa2e0ef7e1e5d9a353b28f2140f9d96cf20f1692e0543cf8e29f079987da749ba9bbbf3f9d476796480c66741fbe09f2cd4684d943aa534408d7a0cb29375e7ee0eceec7d6e3369cb659c3011039776aa38881181d5ec4975d4d5873f2d346390f7a6c9183b234d0787e1f402877baa9526aaf5b9e4023349bbec4622efca8ffcd8f)
(br 112
(pk 5 15 0x7a9a53389ef8cd4556e553fc930fd1e0143cd)
(br 116
(pk 9 29 0xf1ba4589bcfefbdd05155dce31dbbc7479f42b7198764bf42723cf49d334af777b2168ef5405dd916cba6a4911e56ff274a5c7d3972444b7d67f18463c5bfba687cbaa2963b7c6aa3a87c11a56efbf75489765de631b07d3e3674790fe9ddd6ac331df707daa2e254b8e4b7d20f57643f479e5171cb24df2d75488ec5945aa95ec28f14dc5af23a5799921cd8935794196d86ba16910b07489f96708d55de6b35c41c4dcd65e8295c5b63612a9beef234f8ab0d40b56d39abe377476bbba54c13d85d386af439d46ed46e225af4387d9a625345c727aedc22464d5b26950765c3e8f29adccf3e5bf742a2355174ed93f65b8469ae2f72cc7998c8935a8d42e62f8cb72eb8c55bb9de3bf22eb76fa7b4e5b1e6f8d7747954175b8f87438fae689e753395402f8c5dbb8c7dc46cbf028b8d32b9a031b637454ef21b019ab6ea5cece0592ee80abb88d3ed396c6daea2e79598882e72008e4f254c37d9ded)
(br 201
(pk 6 20 0xf925e2f90afe1ea32dd1276e67116365e11df30118db62d05118fd963cb8952553ea3aee3b)
(pk 9 32 0x137742499777c5bbae833bf4901989cb89665644dc9f5a72c62d930c8e1baf3fc979f30cd0a4dc3a624084af0cd52c9e1b12b7770fe61c4fe4936ecb6f3713e49169c516f95376d72baab37acd957a4dcfd77bba170392c619b0bbd12724973652c026357ac84e31741b0d5e81e2df33fd7989fff0373750772bff509b2c37757aaf31a261908e229c53712f7fcaaf7ae2dd06204c2b693725e18b697448382c8e0fd29d8a9944a602926dbe071ee96b79b41e05ad9d4a6fa6f718d74c396df3380b972d9b3f8176e2ed794cf22ab20786cba53dbf1872dd8e2f20598ae9175edf5b9fc7c7918ce2b2670a78b7f92d840b591529babd871628e5d9c3197e84a64433cb9cb161287b118db8a87cfe53278b65918a99c463ffb121b673fcdb6fe48592b787859d50389e1dc087cd3b7151677c81de5bd597a592d9ca7f30c42ca6421c8b724c3d8b76f92d884491f0e5c455a8536b7a18101e9b766d24bc9814b8586f91298d4d45ff1f85b0b648f1bf985e442e6e2da9af42d8791d166edd47fb71b2dda8f191c3cd3dc239de033105be6ff9e7689d5e5365e82be3388883ff7256bd4381efe2a23351ca1e0f5daa9613a1e6e115d21fee2c3f35818f))))))
(br 160
(br 166
(pk 9 32 0x38abbae77ff19e36acaf6f80c92332b91604aad590eba1f4d85f9eafe3f85fb8a2e038719926a97f882ffb79164f00c9c7f4d955b85d7f130abae82b6411bf928c66c63f90eff23312af5bb5054aa6dab3aadcb651b184df26a09bb02f22a8af421b222fe051c47f977f4426a72b482c932f3352f88e58e5df4f5625d0975862724cea1f4ff098f86c0fa057f2a4fea35e6917e1b70fa6b1dd092c89d0f684962fa7d2c7548a8dbd5d022780a6913941f9f42ebaa507e7d13818877fefcd5c10db884c1b2f9a5167f13c014dcb1f2887d6c5fa584c3e39f4d5baae85895bb51a513e3019b00d657ac8938c49d79e325bc8ae54c0f78355402ae9811311832b631d47dd70886d26b60597e8f3394c038b7f8729ea2dbc89e71bae1a47126d76853d34b13cd5d77428babdeb2bc6b98af361b2dbae57bfcb25ff4544f1fc8c5987739cae63f97c43bf804eaa313fb)
(pk 9 25 0x2d94f0c1f299ceb6670d362d6d13c925d414585869fcaae65f2af5e6c9970a86f36d8b13d3e792d99d84aa331094d46587f223f043b48c37f63fb9a2e138760be324cb61f6de27e5c1bd08a9a87dd510912a9163f00c42fe9e4e28bafa551525d64d446ea82f082d2735256d5c78958fd96dbdce4b93c3f00a1fc59ab8f3e7bdd504fca467d858884e9787b48223358700aa6d26187c3f4bafc778e53cd7f86877fcd996fb992ca5ce53a820661fe84bf7fc928b9ff0c7fc7e5c2c0b7c8e2fe1f72957567ff1277de619c78549197037d816461389eea69c27389b0da7c716270cf274ea4fad872d49738ef93e553b5ade4bae95bc66578211b730d54b7fb30cd48c3539412a87caeeb9e552df45f566186addf6824ad2e237f965f088e95e2d5f8bf968b9ca96a26af9bd72e029d5213bb6e1f0e85f71f92dce21a3fe2c4c360badc5f8706ce52e66436e5d17271fce3ab21c8c41ccce64e43e71098452e75df7728b0c0fd26199c30d17797165fb887ccb712fd8913ceaeaa3c165f07e5c4b4ba2c81224b9d50b47b0af4d3b392de41f6aef23c857d2587cb6c31a10fad5e4e69cc852723daab))
(br 162
(br 189
(pk 5 27 0x312256de5f9fe59549b2239d248f9a5abe507ba5173f99ca6392a8b55e730fc425b)
(pk 9 34 0x2ca5ceb897163887d5b8da9baf4e75fa2c2c8bc910b69b58986b25dd8939e2c945f0122c4c1b04fa0c2d467f88e34220442c67392fca1a2fb5726e3262deb5e89e217fda659776f30be24a5d89a9a21b8f1f3a2eff4975b3f8b55ef70c5fca8272f96c8c2f9ef52710faa94294dcc6905aca2e8b283415860287d65e7181e256d6969b0c27c5884a6506e2551c9864429aead8975da05f238954539468b164dbfe675e6548fac671817ee1bdd816b6349c62e54908d116a91b07175abfe8b649dbcb4787e2d97c26252a2313d44aaf5d1b438ceaac93fd79a2e5d1725a99055ba5b2bdb62491c598f23ef56e2105b1717588fc96c92fcaa2d5e9b62129a3d17d58363374387e5f7f0c6dcfe5791c3ff9896bbce2524d0effaddf307bd62787ee60a7b4930fd5bcb282a3cdb1a46889cb895ed4a7aba1118c6c2dda3cbf36ca6bd1679cd062792db52be44b891183c5f7109804ff7ace8630b02cc40bc33631c584d4661fb863506af36945c5748bf90175234a2dbdd8c45f513fef302cc484aa0dd150b1e2a10b4a0b71f68d4296f0cc613baaa4ff10205d15e65549952a14264f0d82170d15f16a039d5f2c0b9da6a2a15798c72cbf5eac8fcd))
(br 164
(br 112
(pk 4 9 0x3e54c3e4d1a2133aee0b87e8f)
(br 166
(pk 9 26 0x877335e365d0fa3f87d2629d0ef71d119ee1fda5f139fe4a6df992d050e7505e11659c1f8b29887591f9b7fa7cce358e335b97474d06deab2674f14e1a1f692bc9405108ba3a3f17cfe8b65e1f4b7921c3584a917ceaffb9b869b6b2018fd1e17f1267459d0b483e4f21dfd92742a607d657e2c96c352e691522c7ebc5d9614de48c8916750a0e2fdd0e613dc2d644a3a77f07e4f925b4bc9163ca2db505a6bc3481ad8b6f7338452c2c8c8b05a5de9b44516a27597ec4bfe3fe5d7a3e72a89675602d0ee6e7ea2e5d45cba61a52c2da6a6256bd8f0970a2c7e0fc465ba5b7c86a087dff6ada6424b45c052dd43af4428f5494f244196873cb6b4cfd28f0c465f0ce95b7405116987c9705c3a2ca68f1647efee2165c47bb38db69d5ff151f92b6ac018fc596065bcfee84714979549d62485a887c49b8597c53115141764fe332abed599da72cbfe7)
(pk 8 26 0x2cc829725c27cbe04ffe5efd0e09bc13cb8847dc3e62e5d0ec0a8ee72d9e74e8f1d54cdea420465b69d1396d0e4b21c30e233e505a3ca6ba109c4b6a383d0e41225d578b742d481629edea80b968b7c968f2a92ad2022770cba9f25bc0b8b7157b265d979b44c0b718851e3e3493d42205823376454697e2e8bae28f099e45584a633338850e1afe16da46d16756ac5a870d1f80fa0aa9db65cb66d553fcb965804973f97e82754fb566c23ee61a09183380e344b11b8868026ef33571e1c8fa05a8c38fe792a5f)))
(br 136
(br 180
(pk 8 26 0x2f8c717da129a3cfd5f4b1f120641ccc963ba784e42163f685cc968cc89dd085ba428e297f90889e2773287224a90f2febd6e34a5c625f2aa3c97444f2fc50663762f123e17f5e2788929889d6e8506c6ee25a786240a06d3743d500c22e2c2533419d3c539296eb950ef94f55bb1217c7db62ebae5447c595e54c5a9bb2d80554ab8d9d60f09e0e6a155fabf68c3ec92d7e712fa055b83e2e259639b6b2d5a2c54162105eb1e45a9c5cae22e6dff2f9caa0dfcbcd84534ac276ae3caf9675a2c506b1d7d459ca4e1b8f150fae97e3f59dccc905b562130c792b6194c719639c1cf94bbf9ccb1624bed7952d21f35e9)
(br 192
(pk 8 22 0xd3a9710b21694b68b2a9fd82eb92be8b6999dcc7315cb694bad32abdcc038594d909045d7319b4d52ea38866bf7424add713c1373ab73767bd4a8caab77f4ea365b96075d70985cc55f830e7e9856cff1cc947d2ab18c6263de586c8b4f68f3e819185a4f509f175e5374f58b9de96f2a9e2d741f8c03955f4fea8eb01f49177d3eddfc39f5d429f4fa941d16548b413087e537509e5544b28326bf3fe5f19a5b5)
(pk 9 31 0x2bc94c6a34b88405eb96545c6601018e9172c0236feba52806f1bd6af06e595ee54594198fb2ba1d752d80704960b7ae84dc59702e23ae4446bf06696455e7663df1a7aba5eb6a251745d2206f97f4544627bfc5d10a2e253a9659657699fec097e23718e596031f4ebb988b977ae5b4b7c62a23550e9a9740281a09d4e6e9699c872c117cb20b31be4e32b889652fd077122ea45d5b07e8b4a39198e2d4470e4b4598d0545bb3fcb2ff884d5a68f1f15e03755d25545d054b38cecadd175288b88e9d73bdb60334f015d55fbf9891d4fe5b11a1ce6f8caeba2a261752b76e969884ea2e89a2efeabcff3995552f8d0e7190fee2a0296c47d085fb5b70f71f2b92fc8d9fe0dd55f3fe5d96c662cd4a8884a05175efe9d6550671784698397e2eb392d4c1f8f23cc5a8c3a90dcb3536646397c368b1fed)))
(pk 8 30 0x1e40f4977bbf6943b4cb2ff92e27cb4130d2e3496ba2703c0c69130b3e4599767259658794f2ef0d76445a4a93cc150719c3741b04d44b502a6e1ef8c45b56536c897fc42c480da75e4b579a912eb00cc396732c55efe30ace489296dbc4579974db41c4f13abdeb10966f497ce059cf2d4c278344ea15bb1b2e98d441ead957b4ea5dfa09fe137fd893faf47c20f3a992b9879da8268309a1cdad4dab2139521635f188b12ff8479cdace7fb70dad5a50e1ea1f1a44ddf81f695564b4ca659019fdff8f022f2ffdf5074787dcc80cfef8ce7f3))))))
(br 125
(br 171
(pk 5 9 0x77b7cab5f97cef612917fce339526b9bb65325)
(br 121
(pk 8 27 0x1f7df35f29f151e63316ff6fe6cef7b5787d3cb4ea9352b445d7da5d2d9555ef9157fc4e3fcd356acebde762b66fb9f61bdb0ebef7cfb7794883fda3c527b7fe1c778abbad3fd934e9f7865a0ecab1d16abf0d7e3b7f6791db4e29352480d771d3adff6c83a2901845ecc355826892f7776dce51268e9b139d62976fec7b75268a43eaa4f2b33a80db277953bfffca1de527f168526fee7b1b76c76df5f44ee75dce50a474db7afbfecfb09358b)
(br 136
(pk 8 33 0x516a8b308263c36212c9fa1a7845def18ef9035ba8dbb1b1fb1ebd33fbbe6759dfca47afd57c2a5d8bfa25b0bf2a8b77bf85df75e99c037bf7a8abcd177ef357922f4e77a6d68552abc4f9b152e9d6b75dcef4a431d84c34bbd1ed86c933fce2ad439d4756369c876a4a4589877dc8f091d5b27b5173a7d7705dcc6a2a7b13ebbc3d4db40ef9aa4fdc21f4ab3586f93ad5eee8d6cc2afe6990a8dbb1b6d30d9cb243c78cee7ee153bef52963d11ceee3b29)
(pk 8 35 0x2b96395fdc3c8ee3c362a97292b83df3692efce36aeeb3296ac861a0f13abcff16ed96c1b71ebe94d866cda0eea6bd5ad3b489b1f472bdcbf3085d63adfc8f56b274c9a16f68eadcaa225f5fe3cada058676f95a713f385456f78e452f9c79b2af625dd51f9076686c5a5fec5b0a8d80d5a7f0d13b096567deed88529663944f07baaa364be62ab3297ca989d893ac7b89ce21a3be50376c427f21a8b0b4ca21dc2272a86be65b1c546feaf3da2d66ffa7c563cb4084c3ceff1e5333b4eaf01afc9a2a349db5126713f9ed0e6adf1da8c172fc72553cbe313ab57773034852d619c61eabafe1a7a7a64d63a8105aba6df9ef7fc558b1c89deb41d899a6976d2ff62ec3744eb251d51b4e033c9ab1))))
(br 121
(br 162
(br 154
(pk 8 21 0x968b8b6d5182e5d3322ec072dce8623ecf83b332f6199d58169a3b7f06647d4fa038474583decab2e3dd12dc9abb0e593222d08b687622da11edadc1ef61c9d28e8e1107fb83e8f8718b28e3ecd3cfa0295802237784e5a5d4bba8ba8b21dfc87186172e2d7b2dcbaea05a2c7c7543cf84ac16ef7bdb91e428b7968b0732e74d2226d0f511c5463af61d0e91b68140f871c4f6daba2e8e316113a0f28e566935b4ab1708416694f9b56cef6f08c9674557a5525b585bdd08c85ff3ad4517df)
(br 160
(pk 8 27 0x1b08cc37bd39fe09058db444f7f0263c36f6bba8f51d6e80ec904d6897da1bff151fc4edb69dbb391c7177f4f1aeea382eeb86d91aeeddbfe9f3fa3edcba5dd5ad386ffa1eeb425ff11c03b4bbab5978c760402d388c84556c259b6683414bae209367f159a34e730e0e4f68382ddea201dbdb0247bcbebc5f8977ba20b56f28f6d3f90a2bc2e2c4ad2ce271b56edabd90a2ab7752892c6da567fa7cd2e7642a3ceae20901386a389e1f4a3cb7f69c02595d79db8739e2d54d3bcfadbd1e5d76d3e2aaf56910dae227b9c553e7bef69c96aab71145c729706b9c45352e091ee7e892c8496ea6d38a7c55f21ab773a8a6afc8f87095c793f2ffe1088dce23db459991b48b713627addbb2fc55a74f87212f59d)
(pk 9 29 0x6c1b2e3e210488c54eebd83d3e7171f59c94180a78c23cf873892ee97be8ae55175a1bdf25d3e45ce7497ed9db3ad6c97af07edcaa2a83e0d513886e7c53adc3efed69dda0d6d15c3dbe8f8b80b1aad5bb6bbfe416cb116dd383370defa3ceb317f0f19c65c1e7b2d8973b5aaf7c955173aefeba0883922593607cdba79d38a2eda0247da72ec1f126e2e5176bd0489f92e7395edf2af3fafd0e1b21c69ec544872e9b05da26dce8b090256c5db77f0dede7b999127d0b123123117ac31f68e8b32618e895a5888656f97bf79bd688692d649792af25cb8bbcc8bac4ebeacf3ebf8e2af6dc09b03e1c3afef64ef278a71fdb426b40283a8f029b13d626e2429a0cc41203575d09b78c3b463894ecbd6e36d1e8b5789c75463e86d7e3892d6d260e9b7f836bf22624bb0e6edefb47c5d36cacd)))
(br 122
(pk 8 23 0x1cada45393ad345d6e6c88c277b43be4fe6d11f7945b6bd1883f1eea1affd5a7b2a80a793f804a9051454ffb59a034b9fc4227bbbff00e887fe7deeb4dbde4fc39de12234d1b544721fbcdf2974d58e3d953fe166c7b550fdefc92fc6d87cf994957c1f0e485a718e7fab9ec52092b67ce8db1d6af90e91a6e18efcdb87777c9e30fa9a7f649b7fe8758e5fb649f5e625eb7feef753b1ecfffb8d8467605e1986d4db44ef1b1f1a7b4d4aa36eb9c675bfef936d6f14569da2bdc54886e3c37b600674f5ed15119b6555e609281ef1b734da5564bbf518f30c42bf3b45e7)
(br 167
(pk 9 27 0x2a394025d3bcdbaea3a1ca3c5579a117f116bd558da8ce2b1dabed85445abcd0aef9fc746634361a0145438cd479f13fbe12b75589774541719abacd2e0955a2db651137682e095988c37bcef7f5ea1d14d92113e2a315585ba8df2a01b8afaa2213db4e7f4fa2a587c23db055be7104954468a7f9bf2111c4ed9844a9c117107a2e62877c956ea151def2d2682c452d447563b50a8e9a8579aba3887d1e68f35d2e052aaccea22dbb31558565c1a6cef6a758ea3d5a09da2ae7c17199392e33571e6ed9c68b5e9135c46df5ba689f972ab7ce9e9a335bd1c87b264f83c7b51914d164e93f97b249f07d8e23e51753e2307f78a2fe918b9477f3fadded27cc0ed15ec73588c04d457005477acfe7f8d5053f95dcaa387c5a3cd62ae9a7d52593d95147008cc46a95ea1c7d38a2908af4bf2a7c0284f2fff457c635ed045c49f41ea3b563335d173ac4e97964b213be3c2d5956ba9484ddf575f9b4cbe69ecaa2aa6ec9357797e8be7)
(br 172
(pk 9 31 0x4f8a2feb760b9266c8cc887ca39b5faee39e8e82d5bf97769f68a39f971b5c66a2f7c0b1b51da73ca68cd14421e829abae1a277788a825d5187d1b45ef9fd5aef4b138033e156791cbd6e86693515ae71a5cc53d466bb82f4702dd4ef829b7ae01a7c3c8a459ea34a3a73dab93ee717e06753fc422d3d9fd1682bae1a27778492c6c35a70685f9afe7d71367f9479f7fce50b2272c5ab5055c57751cf669f0bf5727153eac79f5b49e5c993593ef0e5cef6117180127eb87b69ce334ed7570b8df13ed2fc42123c9c4d705cd4721f0d4588563997bd90213986259e72e03109c401f28dda6d0bddc463d9872c346df47bf4135c6b819b74e09eee1209f965c57b1c96ad75394d6035f8ea466d6a0d1f4cc2043965826e8b36095680c3488ae3e973ca088dfcd3866199c91b73b0fe3b0b19910275aa43478cccab089384fda10afc5d9501c49db7505578b04baa3a8dbb5b9fc3e8d74bcf93e760faa35dd147c9a6d0b8b0f344afa70ec8c976f8cd6e7936d98e4fe5dc44eca876397b1fd3ed4237529)
(pk 7 32 0x9ef77e7d46ef69dd938d0573a8e230d2268324c96120175d6e3888ccd0e1f2ad639b236afdb53e390fbbf0c3563b8a3cfd414b8b5773c9d62ecab14a8cba620911bf8ae1470dce559b13afc125d11cd0bf17e879f3b765345ad4572fd3e1e6ff6ced853362844b27b45750ec2fc52ef6d02d5655c31dbfe8a7b7f5e68b4795)))))
(br 110
(pk 8 29 0x1ca3d6fd2a112d4ddb09e57fd03ba0c0559baa17fd89fb2a93da6c24b273efe604af376c0c69b3134d88cf6279fe4ac2af0994d0c09eaf251d7cca6dba7ffdcd625db3545cd2b3c90af340294aace6e55045584fb5f64d553934b4da4e6dfb7fc55e246cb1964d7f857293fb7c77044d50244acddb3f5ebc2ff9fe55a9876fb00f7d34f7ed87de53089535fe54624bfb3eda4c2ab3fc543cfb1298869fc86559c98b43d52df3139a8faf71f156388f9b231c7634e131870ff43a8ea3176a044636ab07da46975079a8ac9b83e21fdb08981d82b6eb94d23ef8c339a6c88784ab15c30b8b02e8852e56b81714d6592fc47)
(br 115
(br 112
(pk 8 26 0x2ab9cdf1484df1baafe7dfcc763e11b8a2e2783cefc219565cdd57a1c1e7ecb72a0e506f77cabd921a1f13cae87bcc963261df932c26f5d68d4d3e7533bf739caae877bab709ce29a1c1e296f5573a87df304435b9fdf1baa5324dfe07fec77e62b345794e59d41ffb0b308e8f324dde2af8d77648682e069fe6be676f27b8544e7ebbcaa40e2aa64b4ac57d5979979b8a18ffb71fce2c974287578554c682403779faf9a5806d0649827fe3bf27b38aa611a7785adc71c90b4ad8e095d7f790eb66856ee3fbabdb05dceab)
(br 97
(br 136
(pk 7 21 0x290f38aeeedadc82fe1f01e83bb2019ac3718af2c5743b6bb6336190d774bc24d36ee9ec0f6d3f5db1b0fb0cffee0acdb1c51a52833bff7619ed771b58e34ed918ae261eca9d84acc4f64dbd095a44f6967ac9ec2aec3015979b6ee0b88c666d7f2b4a83ce843fb84c063734a3ad2980486333188d04544f3d82ebb9d53b75)
(pk 9 31 0xfb16eae4b1486fbf128da983c975af757fd85247342eb883d5abd3fd0ef711ba9f77705c9ba007bf568fabc5226edcfa941e1c7efdc637718dfe233d8ded3dfe31c5b5e44a663109fed770d6ed0ef77557d3d88ddd3a8c76910e81f759a265dda9341e9704f7412a2585202a095dca2a5a6ad59e6684a1eb73aaeeeb97434e20b93bbabe80c271720bef7c6d20b7774184dbe7f8883c4f07eb7ed0e07d269517019e4667b1182ec282f73515f986cef1f3b18d99be9bdfaf56eeeb7cf66ad58d47dd71988f68b4f98709853f1868529a441e1dee2eb9adeabc350e1307fba58fd752f4c5862ec355aaa7c22485257aa4d4bbe81f6f9494cd4685d061311b0c34279561b30b76deaf1f478c71683db5dfb089e72de88963cb09eaf568adf58686bdf36d13d2b0b6f6fa2dfd65334f58b4e4297ce2e7322ec72e5114b622aeefd871da7b3cadc54d452037743ed5a0baa13ecceda4821f06ccb9a0ffb351c6f758eeb9e4ae71224b1a5dce84df307f69f622da76137e63fbe2a7b7f369fc6c34dbf6f711b7d8477db))
(br 164
(pk 5 15 0x9a3996ff84ddd2ab4d7a437cc5566825361)
(br 92
(pk 9 29 0x1f2367951d0e7c809c41e554dd118eae3319554705c350e096ed46363e2d151157fd829376123e032ab088d065802ab3bb54e21df564c092b9899d63b0beddf9d4f6bd38caa6a2a1a37db30862f26a3cd680cfed587c34010d56957b609da53781d54ebefb869570a5d586cc4a0fede739c3e1a72cb7d83f54e001dce766e8d366877c61b2f3710994c92fb6acb32d008257d0f53d911a554daab3b03f2d66697c8b4aa1a76b08a9571e59a3cae692aabe0a072715a1b34bdd7a87049feadfb25b19baaf1f6698f024fde5f58efd4de5be6fa5936a07818f70484fec96e277ec66b6390e7107ac731bc84beb8886abd0eefce3f67db480cd4f20f4a312a1b3bf14ea9350cdcaaffba92b08ab56d35318d6f0475e0398c3aff618250ee52988d04bd2a72a5099fa55558e652d0392f955a135377fcc4de8b1d6fcaad16b0d2da45369df41343fb36aac063e6d3188cff3b04b8f7ebfff67d89986857f0667955bd04f22718ea14ceffb24f7558abaf5e80c292aeb46272d7969ca1f7ad815f50761bef12155508ab503aa9cba270198b4e595aa15fcbdc2049dab95a56facaa5377e2ecb1d92b5603353ca0f3cd)
(pk 7 25 0x1f6492a89e535790cea0f019e5845517348291a7951ef5fdb12bd3665f3157294d4dc5395427f6697adff1fc6b1124fee4c72925ff5ea3e5b89caf204aacd4e57ad1e72e247c77fca2add40c72819392cf5af4ab619f72ca87121bee5300c9e6a4b84af12a4d73e8a585b75eb283150994cff439aed85936929b341)))))
(br 75
(pk 5 15 0xc4a4ef8acbc2ce5dbd471d8acd13a2e31cdb7cd2dcedf)
(br 109
(br 122
(pk 7 26 0xdf29f2760943ddd34461d50a154d86ce9c4bf45c45e6bf84e5214fb86f68aa121b7eac83d48c77f66a51820e4dcf8f5948effe7da851e5d70985ff2a7bf6cf615086f63d96cd845ed79aa4326c0a5bc175b57c466b924ff90954dd9ae130c10eaeff21c7e57e760cd45df873ea7aab5eb3b3a80a15da3b34fba145d8b23e3caeef9edf395a3c8fc5)
(br 124
(pk 7 26 0xbf51352a84d14060d675f19a84cb67b455fcf9e4ba8b83cdf295f45ffb871df2ccd09745ca559bd2bcd92d5be5ca82397c67fbaeb741deea20793bd7343ef982e096f8ec75cc1cc9ceb7ad0714e22875e98aa4d43e59e91a1d914e82eee2c95)
(br 112
(pk 9 33 0x684c987bafcc4eb1c343b199aa75370ef0812aa13d15694cffd7a0e0a0ced74e307a6e88c534081eeb8ec355e53513905fdafa3aef9840e6cb140bfddc1afb9f75410cd35416121afdf22a077e4e03dbd44a60dd5945fc0298ee509de4a216f796ad3fc27350ebbf48724d154683d771a159bbdcff3e30badc3d7a5eb5f5f24d7f3bf0827965a5fbaa0915b2ce3be2b143883c9deec92fc719f3fb7c9a1287568bfa20f85ddb152ec7f4d7db39be2d20a1805d75b9d2e2137b85274f7fb2f3793a469d5ed904ec3f9d4463a43fbe99e4638d6582dfba228a59b2dd2fcb29e4ff2ad8e01befe4163a61c9309c56f90e761b77e54a2ce55383fbd3fec930e7e99c49898c772ffe6b59ab3fe259392b0dc384cba8a0786aaa0816ffe921d9c97ca0792654ef38a5bf8eb18d63bf4ce0343e11b7e1755abf7115d4e86df7a599da6e50d139fc5586b668274387918e2171feee13afcef090dcfbb6ab)
(pk 9 32 0x58a9a26ef0a8cff51d0e5536f3a2a0f34e98b9dece52272ca839fea33da0aefc665551d0e5d09a2ec5d72cc29c2e7139d184eef8c72f185cf36c71ec1da919fbba4fd0daad175f5d913cf846763ab6848756e5b779682d3573eb26b1c3e3b2929840aab9d85171c89c66df0b93451356d51be9e55015f366757ab5140643efcdf700aff4c5cc3d537c5bce92e98d14f6b282e4dcbc724b2316a7c3c0b308a7dca966df77fc6611d213b89e5d7f70184ca61f57b2f9a2d4fb7c69f21f6f824abbb8eb9da2ea3847d204eaa6d1a09149d83dbef731961688c535bce9ad09c8a8c2d75259d0f95a3f417840b20e316c92b35af427217f4166deecbc0941cd9a3816efe8118d5e5ae70b5cfca75c361aa3d4adcecaf728f596078e2375a467ac74a47f70c384ecf34dae9169546ca39495fb))))
(pk 6 16 0x1ffe7432c9563fc5729ffef0fe365889f7d21ded59895a0e93718e271d297bcd67513c542734a2661d22b9b39ce2d85965a6fbc213b1))))))))
(br 139
(br 127
(br 113
(br 166
(br 195
(pk 7 21 0xafc35e9ab7f738de711daddf6fed1869cafed399e5983efcbcdb32d32d9ab0dbf9d52613ea4af19dab534b2044b41efd86e5266e2aa980e29b0ca3e5338cfa7407009a74075b39464d521925af55f04c32ab26ac72ade6ac6f0c1eb73fcbd6af6e9a468504d593da8ce5908153348b4f18dee53acc7)
(pk 9 31 0x104559c2daf7cc676a7fea433be7a71059da9fabcc5a2ac465233acaa4c19c474e7827e853b5548a65939871e1649ddec3e50e559d3983499aa3dcedf164de2ed52bf3bcd38daad04d5cef9af402cb7db991f032696931263e6a2c9539325f3bad891fe9669c7c538d3bfc1fdf953d064bbcc97c19838295caf139530cd5837280ab65787cd503b94fd7326c0f54a0707ca75e8de96ea164b8de1bee8c4e49abd4e4dcc8d09cad97cdce77afc9640a3ddf9ca618fbac4ac9e4b81cc34b13d9cefa91d06b2671272ce4ca71b296368f078a3978927d1037984fa526398661cb1697ea9625ded46c83d97b02754b939f489b85bce4dccb9d2c4f25636464c9f47fb5026e75364b29c754b2bc0e4b2db392f521677e05817ca5f874a463b270c1394e5b2cb3875af36cd91032dcc89ebcd537a947f0b657c357a5840a5f32827566562d08f95bbcc27965bd46e8c29d9c35677fa539c6757a569a595cb3229f4e54db904054cc94b7292c9ceab39fe64e18ced474939488e355784f6e31cb474cbe725e24bf0cefd35256c316ca4162aef3348a65a14e25ce025b804d5ceeb156972e37acb12e5e292f32d9fcd864555ce71d6ffa0ab20b34a5b1282cbcbdbccd5cc8f91))
(br 136
(pk 8 29 0x16e5435639c68bac9a0a7107baea39b728d46c2ec18e89e1d75df20bcbb6f30eee57c386d7472949688c667f128f36d5dceab4db6bc5f914b9dfcb3bcc715c0b8891272d3c25da71dba25ddc4f4f99866da570e4d954fe1a9f118ee9cda2d88f4e19b5011fc727913a2e976e2a197001201c2ef9ed1fc8c238977948665f7686c9cda45d569187b46caa3a278f9d8d4db8611938ef232920a11949d6eb8e8a815040294e1dc395c577f0f8efda9685323730e96dd2e652dd713c667314e5707a1d0496d5c46bf18d3c823e6b2e4ba1ce633169be7e05386ceef16b1275acc299719)
(br 156
(pk 8 23 0x2bc638a4ea578a5d7d58527552822d2f3350a70d28c3674fb25dd204875f987dee70bf4aef13a083dbe3a2a875927e272fd01dbe3e57a1d4cd89e96129d986df6d1f43a7ca92a0fb4e829e45608e8d2d4efe715ebf36cb41f369d4145a4a876f8ee5876df8b827ed15b30d9abae0f43b7d059f8d0bb2bdb5bee914cb0fbaa83bd67cd9d4743a7c1e6b2d3f30ffe1a3adf1b411525b393979f28161f2790724af4b07c9ee57321b665fcb9de73a589e33e48d730d9d4b69f16a8eb760d0e9f868fd82da3b1533)
(pk 9 31 0x1d6ef1f2ba7c69bf5e7d8c86ca81a1fdf417f1a7cb0a8092cfe2246b33516c462afb13cea1f579c5d79f9ce27411bdf65ec18a974d7567393c9429c8c1fb727ff1889f386eba64f693f07f6f483e2da7eba57008726fa08f86e1ce7014f966320fdf4aea31f6be8fae83f3f27e466a2a344bd727e6bd39224c1a364fa81c0227b0687150cf39ce45460cc107fa5b2aa93f2d9983c08d6dbe2b3f415b929be66220f27ec31bdaf206ad88c052fc92b725999545b6dfb30e7e1288adbf90f1e278ee929b4147cec7d8399bda76b6e96481653df113a47d660f4bf981a13b1a6ffcce8b67369c278f9aa2e0f38adc0222c37288c664957ba53fea89f86d0b256cb875eb77930f4e4fccc3ae197661cb0db4e7504c3224ba9068c846c3df06cb73f6f8f93f36d7888ebbe1fea97d02e4e1fd593fb3690933952db5924957bbf0c7e8da8da75b9a880725bbbaa221f6945c1fe93f89d66532c8d3ab0cbec1e527d9fc69960f9494d3e0f17e23199cd74df8219fcc236a1487e7e14aa8d232352a5a3fecbf0c5a6a34282af10228db70cc3297321db528cea7e51fec5b7572bfed34154cb1249e4feccbf97))))
(br 122
(pk 8 28 0x13f0b006dd52a33f8ff0e5b0b0c88cc65529624eb12544c45a4fae6ee65d5030921644391a2560baf40e125655e037553f5f4db169d63ba3c59c973727dc23d6637a1aaf615113d4ceaab9acd3989a2d5918922bbaf30098cd42c7f578a4c6826ae21dd32f5be341a6ac431099a98d5085a8e1adf1ded0d4e9fc34056d9f9869a22aa314fddf8ee1b59014e313cbf6d02c72493102fee69b468a8757cdcab4437039a681c173897e7e8ea8aa1971d63f7bf247c0b350cd4dbe45df735b444bd2493fef3f97e75b7dd536cff41513ef4caa3e731363cdb5103164e784c79c00e3f9c5a9714b6f13852c4df8d42d50873fd80e688abdd51689d2e9fa4b7c9fb9dbe5769ce75311019cd5fd939d7e7393c29e5188a4d5ca977d97e1aaf1689e73c3ff)
(br 116
(br 109
(pk 8 26 0x2fa19308d249f8593f37b9466130c8edd0b02590d1bf5516587bce52bf0cf9674acbccb4af1195e95d49d91b3a2a9aaa6cc4974b12bcc475df8b5ca590c84c7a95e6741350ca2edab31d72988b4b2062682ebdf224cfdb467c0acc346fdf06a6b9dab0b70d66620304f686f22551f3b25157cb7aeea05071172be6030dfde0c9b38db814d623d7344577491c5924df9e9188a277e440391237f8592767a51701f5477d19f8f91c66a4bbcb2032d25bcbdb71137e2d6fd98870b0eb102c6f2d41c83d7893b79f3de3131cf961af6ee59ba4d92277e4986ce0deb2b3c29587c9b3a5d1c4b5f187503221bf02a38f529)
(br 175
(pk 8 20 0x4b9fe4b22115e65275c7c226f1b4dec47faf45a973438d6d34b72e71868ef5d3e4bd4addde331a14a2db18fcb22af4fbe35dd070d33371d3783e1370ce7e14e684010b9e689dd4fc3a6f5b8686f229f6d362a6b793e96d509faafc27ac6f0f0172a1c9d1744f9f9e42925db32da36d5cd3a47c9a1b357d737826ba2ecfcf25b6df01c95f133781ca93aa8709346f0d5b9e68ce90f19c3edac7d90b41)
(br 97
(pk 9 25 0x2540eb73196492224b8cf0cec9ef5989255bd2e7c9a73669ec1b644503cd04f03f4f347622b34bb3b7637e2d5d0c61e74239f8f91659d6ec1b0dd9d398d03d101eebbe4dc2252be6a7c95a7edf1d4b88d8503866f521c6686f3b6113ead9869599c34fdb5e4bfc8ce81d8c37b06dad925cae0b846e3d22ecfc1d9192cf84534ce82868ccaeef41d57da737e4bd48de7437977764d364cedda7e9f11e37427a07136bc2325eeb9dbed3dbb27ce98bccb0f96ce9d3e222340edf7f53f61131b37a36586579d88cce96f5baa59517743bdab30303bda83cbba46c868a75113db444db2e973410a261d85d666f84cde1b9f92e96747c795e6278e8dedac2bd4b78d9a92a3881323508470ea3950809fe4da926814efd8c235b04f7a8473e2ebaa03578dacd6e2e9109be4efcebe6a077c19a50b93427de34e6f815173bfa4ba22e22dcf847d08d996389b3c6d59880ddd790e8765dde764bba6ee2ee748759ef84d367e6ffc630c452dd297713151c02131bc7c5b0f83ec6a38041f2ecf22ecfc4611f798adc591b13077a429978dfde506968384e6ed29)
(pk 8 31 0x6719c07b3e9f943f60e67100ed5b0f9557d066a7eee92e884c3241ccebeb6eef93f7cb7cccd791206852e9f4b2d5b0d445d8fdaf3155f77f2bba57fc92f6f290e5297cdbf840c3ae4ca90ecb7780df36add54dd042d5f7c9d8275901a58b296eea0ec3efdb23f496c18f3077addd0efbf94e4c890f941679aa3baa9f8ed2d86eea5fe6257529f0993ce501de92d84b2ea89e62727662cce5135796c761ea6dbe6ef0c94a592c9e726df755bf1e4a9f203e58edeb77bba0361f2889f98077a4ba2a96deaf08dd531207e56fc677e9c98aaccee4d3180d66449a74b673fcd39b4fd457a6ff9c5a1f))))
(br 71
(pk 0 0 0x0)
(br 112
(pk 6 21 0x2eec2e7532ac950e73eada6271a14d11a42fcc96466c92b1de01c2b216ddd1a74957ab0e7d5c1148de7f8649ece2cfacff8688e3c829217e2dff8b3de3e0dea8e72303)
(br 181
(pk 5 13 0xc58cfcb8b8deaf54f2afa493932a1366a1f15)
(br 201
(pk 6 19 0xcc0e9f5dd831b7c84c769607ca3b8ce4d018ea7dfd60c031355abdf236ae2ae7efb394d3cde4d11a48aafa1f)
(br 221
(pk 7 21 0x4feb92b2db137e7f2ad66d330e59832dd424b4d81df6e65b2d31afcb7cba2d4b1ad4240e467fbcc4a963e0f8d52c75bf798d67c57fe61a58185b241384e1dc396ff85b3abc4094dc96769fbedf36fb0c6a6f0c8ab1304c7dcdc03ff89ad4061f626757d1)
(pk 9 26 0x394c92aef31dd9283f29cdcbb77ef9ba57d24903d7894de39baae8f84e57cc9e726749bf2afe401f28ee9f0b752b6805a6a39753f1d54a071dc46137c9feab0cbf46c30f4f2b4c7406c4e54b542495f5798ef4454d43e1d9b477f69f9f3d7151185b438cf562a239a7cdf5070edb32b308b181f65e6fca73a1dbb952ea2487d660fd10e9999d3f2ecfe6d36bfbd63a75154388c669fdf1243cdf2fa496d33bfe1bd6cd3ab97d6ccd4f8749fda76612bcfc9a5bfb2688f061c8e9748874f310e9f8ee6b55d078eeffb0c5202aa9d7713c4e1ac482eda5fbedbb7cd3fd205d01cb64adff69aa481e88fcb1b24d35e975cae4ba925add568452f59bf06a7ef4b64a7125f6c184c57fe14a6ad8da214269a8af9fe6aa283b123ec4c31a744d3c3553a7e5819f23b1bc17112ebfeec9a74fbf4545fbf84f2928d48c2c37fcd933b067fcd0a4ed6c299f8716333a9b80c52a227b76a3bfa81cbac321c8c57dac198337983a908e7c3b3f319609895a56d1d3fd523eab0b)))))))))
(br 115
(br 175
(pk 8 23 0x6f30c66d27a2f4ed07085314efed8d25a77b17cc9aa2ab157773bf069446134fda64d28a0946b79bc13079b4db37e11639bc33db3f268deeeb25a655a0e5e2aeee2ae2816379486f4fcf68cab0d1d90cd24a0f0993fc1a09839a75c34de349eb5f3f8ebb56794ad26e629a131d9ec6f3fd6983b3ef0d8626c06b267f7cc1735ce31cddcda52970986cde223e74ade1bc2ca8379b07c68b4b1c545b3f2b789db40282528b88cd7730adbbaacfe73910ceab3d156522ae293f624fd83820f0edcec188f6dbf)
(br 95
(pk 9 35 0x1b378888c573a9a739dfb155f07926edabc357759b94a4020f18e53218eeedb7df34fc37fd89ffdf38d377a2092e7a2f9fd9a5bebbadd1f6f697ade4d7f3bd563d1a43a55b763b94ef9bbc2cefcc5bf126bbb188c0b2ac857d5a12dd00954469371f4f9bef0bf4543a6ff0636cdfc3a8c2bd5689fddf8769a7d9f69fb13bdf69fa8f343ea1c3b26e774811defb8fefc34fe1bdbf3653895f74621f567a1d7d9e4529f9fc45eca3a8bb6f9869fc2c363aab37db496f3a7b0102c74ab4fc3376d6fa4dd855bd832a93c1defca8df91de86f156fd1486e7ee636d13f4fb9a7b5180c46222706fa2794b88d3f21b1578e64314d88cdca2628f138f4558351abc3372ec741b1c928c39f35ea396889c0659bbdb53f3788c3a09ba186f6fc1cefddfce7393cfb7f1ede8e6378da6f4bb27ed5e03f98dabd4d1398cfc065ef7bb629559f335f7cd39f4dac4efebd4293a3d3e6920327eaf649886fd5983daefbd188f5f36be37bf42180d89fb2e01aac87236fc148de14f8377a7ed39bf77151e9d698200c5dbf936bdbe6ff6c9a2a6f0de749a521d37ec43aa602c8c2a35cc291d0d4b98b0b4c5)
(br 87
(br 223
(pk 8 21 0x6124f6956bd0f833692ac68ae0214bda8d149a1e75db15f7cad37876636f9fd01cc35bcf65587d28aac2378164ff31fcae8a9f8ab5eed04dedbf27e728f954522af693fef0d27f143a360b4561690ed1529b7b60a5a77eee1b53f1f437315c9706f97568f9d39b5f76dbe6f97a34933d9bf3f6d36cd8626c35a7bb8c49708f6761c8de52318705cef1bcf61e394a6eb747d1e4aba7ffb11ff64a23c0279052158dd7747d0cab31199bf4de7)
(br 215
(pk 8 28 0x3e0add5e3137b082edd9be34e666ab4db34e639df8ded389dbe5220cd45f5f35f3b1f3f6d7d5a0331b958bbcd2b31a7682ed94bb98949f629bd1b42d7cfb2ec7c0f37afd8aa3e77b4a8e689f949eb1d99fb175d5db2be67b792eefb7cc89de1ab73d94c72fb6be7634ef80356b4939ded7e2869da4aad7d5252eb8edf37dab70863a70f984a4066345349bc9f8a85afc13d9bf067400704470674fd43b2f69c1d82148c65c63bdfd835f66bb57be34ddc691d570d3bec68a3160c533f6fc7b092638bb69d03b5f7cbd669779b668dc126de86d4c82aa030de3e63450dc146fced86d979c6126e8e327e349dd56ecdaaaa3298ef9d0df28a6b93fef6ac06297313608da29ec355eed8a457da4fdbf0dde934de01a6e0cda36b71486abd34ec37ceab)
(pk 8 23 0x5dc950e2ec1edd829caaae0f4fc4cc625bcc558a2ab11277c9719be45d98bb6df09e0c75ce84cf180ab1d5bdf18aee2a383d90b34454d6bead3a6c1100cdaaa7e6f306bbb98bbf7955fc6b87668db7c6f82056f414adcdc939aeda48da926f624ef437fc453f62275f4fff64d2ab7d3f735bb4e2ece35f5f2053ed835a37e095d0eddb4e4bafb95fd0c762c335f1be3fedb28e6264155a281bd0dc69fb7e1d99f38364fdf31f41319d2503f3f4d558af5e5526c5088993f2ab7e37fce1dc185a1f73ef8ab730efb607f94456e33079ec693b6fa2a7e38cd3f89ce652152b31dcd73ab74fdcdda776d5f8339b7d149a94de7c9a7e7314d18e9f886df4fcc4de4d2926b5c53307a797fba361)))
(br 136
(pk 7 25 0x54cd0fb25dd579ab37e13291bdce28dd5bb4145604f6e760c46bb84cdfbb7deefd86f454e64d1fdcdff867f10227a57c53989e30fa8718e6fd85df84ca607e9c6f57ab4ff1c41ee73f4b803efd43734d1988ca7de8f729ddad2b79c4f0ee111312537e0bda08cc0cd15098e9473f102efd86f52e7e955b4ff3b)
(pk 9 36 0xb378740ddb6beaf4137e13df65d5e68223152b9293817145e6163e05cfc03205896177f7a037a57509b0693777e1a2a2bc5347f6bbb6f61bd37fde729830b43928abecb371f10231d8956b0bbf2ec598ef437287a9ae3dbcc4089ec2efd81bd6255a53c93edfada1b3bcae555b8ee74effe98c462ac188a0713d140f93b861746ff9dfca278bb37e0fc13be3c9a1f6196852944a7794d48dfacc813bc0ef43a4d37dfbec2c94aaef27d737549fa3ba0a28a76044090d1e6fdff298a606c192b44dc72cd1df4e3bf434798ec27794db4d32dd7d5a28fed158463a2ec1b7623414b8abbdb7b6af56230d3f6f874de6f9b682af627ec6fcc76caefef5840b69156df989ff780c4f43b5f0770194d8313c936be74555e879a2ed92223d56abd57d457f9f6fe1df9d6db98df84ff6396f9fe7334c733fdb7b4d32a69cfc22690f9fe733b2f369cde7)))))
(br 113
(br 95
(br 137
(pk 8 20 0x128bdc337dbe19186a57c958c759aacaf5bf324b2afa436139bfe606a515646368713af564f9835d36fce1ce34ff0c8dbf55c27b0d24c304e05579e4fe29bd749145236944c991b0c6f153a4834ba193cbae3a333f9b56645565e8aeab7ccb2732fc92b37493f561cd7aab5988d3f2cd5c92e909e09f7a4974eaf9cc34ac37b7c379b30e7e497488e2b09a115e3655e4e492ca5e1a09cceac8f0d0e1de88f276d94d84732a93dac1bd1741edbe67115dfda7399a864e65fa29068c7b70ec8dd23fcffaa74aafb0ddef98e56f5a6174bec75f33edd26f4597)
(br 110
(pk 6 17 0xf7f6b0dff601628429fa13bef9976fe5db6acdb3ac214edd5f7dabd7e3eca46f35cbcd384fdfcb03d2d28811fb8504a6ad)
(pk 9 26 0x1cf86ffbd6e56995639fe49e6b2c986e769d023d9b12e68feb255a29ae1c8f6993896c34a9236cb73b483a6f1d8a44f66186d27e9d439fcd3e7e1bc4b34ff7d8fb35e19b4389bdf94e37cf65725294b4386936bc53bb714113625a59a9fba5662ac6bf41997b6f84fda2a25ead29fa6ccace2e1fa0cdc04ebb67748f96944fceb55981babe66f4bb8e7c336b30d4b2557bf92c9afb2907897b61b3a642b5579fc8c3a8a6a498ab1ba870d2bdfe4dc1dbfbec1fa4bf4ff99a00faf7e93f9912fac3bb31fe7e254d378c34d293f9d05315831bc7645254b14cd118dbd68b88acdd295c142c27853df8a9fcf96b0d57aaf9d7d51aaafbaae6507598952ceb13c74fb29fbf1a8786b7beb5785a17e92f9c27ed86dfc7f55a18c2763ec2dac5db7c7f5934cde821becc2adff946a7f4a2add61b655fcb4e4374888defbe708822555637d0e088c7f11da1bf5611fb0cc456e0f6d75835f6e6467b63f9286f6a757e41208a89e5d2ded43350d5186477ce41c97c954da466d8a29079ab6b7322c947ce0b7ca29ae7e6acfe29559cfd23d82cd4c29495aee128d3fcd5d2298a73ad8dbf4ad21cb73)))
(br 71
(br 137
(pk 8 23 0x76527f6ace2578d559544a45041bbe3a36be67e7b11251d9f0ec65f627eff141d949bc87e70de5588177e75b9eaf866364a738d6fa28bf16d185faadbe47db05b27253b4fdbe618c9df94e3ac0a2a0b9e594728e9f4a3a3d26e230c75341450594ef90c79629c0e77efe13f94236fbec74350515289fe54b40e8b817e89fa993ef2d717743aac6c1ec31046abc1e291b35dac877905876d23a76c3b2959a1cbf35c75920f74a7c46441a2d732d58e8dc51fa22e76addb078ea2a98352b5)
(br 122
(pk 8 24 0x4d87014763abbb6f6d6ac408a4d4bf618b4358b26b7fdf199f674d476351fd17e6a6358b89fc321a09d73f1ab0f68eb292f34985b841d912dbe301557df2551a87b68a669b1acaf8fefc36612d35c864e5193cee83f0e3947c26e81c53cbc668ac26a9f4a0a70db4c330ca5cca071d1513cc314d19ab597e1b534fb0858b69eaae6fb88ec95fc44f9b59d41a4e029543b390da0bd9ae1388999db8a1d90ca9db1913fbef20ab463f3438e7f4c06c5d3476bb9aff6020fa6cfc83b49f98631cedb2b5e7)
(br 102
(pk 8 21 0x356deffacdb586e55188c66a905a7ce4f6fb4bf22761229bc379113ca928cd5508b3cad321c04d086e7cdf1d8d4dec3cc8c2326c3283271a793ebc1bc76d4e89a9526e95f0d7f58661b513c193efce73f8d87d1da4dd14eff0db423f6b60ee6e858b3f93acc3e71bcfd059ca4f2ec7cefc161f7281732651a5693713d5357c43bf8b6e561a08f8ff3ed9455e15702c4eee9c4aec915694eb1183cc9156433537b4df8a351a6fc10d894cd04d5a66f324df368a7b078b4d47f6b4144746438c8551d911f37c94f6009bdb45b2a1af9608d633f7db)
(pk 8 22 0xb64e614a139bd3f604c3e8369b9916d84a7094de3e92e4dc71548555c467f28d2c38d64f16586082bcdd279f36f30dacdbf9cc3828abf930c7c3529279df957660fa99b7cb0c3872da0736e51a1bcc29e51b9a27b0229c2907ace8c3b1f4290a4b66b354c1f59f6c04dd6dcbb47f2a3b6d628fe71cf887a3df4a3fa07618f3598a8d804d27522cfe116d4681cd29669e2924ca3cbd8157a8055c6270c1eda9f299509e48b3e4aefc9f0283ca43705698d092f083eab20713cd46a6843e11e57321ba6e6253fdfa5b59d12609fb61f6044f40e1b774326d5843b152a8e82b4cde30d6d66ea85a6359347e1c538533e0a67cde2de1fb0b28cd6e837f4aef9a5bbf614112ada7d3f1af563789e27af))))
(br 79
(br 207
(pk 8 27 0x15e16be94dccacad8340e8718e1941c0be515399f657afc437f1cfa4471cce9471f09f94a3f7eb205914a5a8162ccdf922f6c591389eaf77463b95798170e83acd8902ddd23847c92ec59779cabf76c5d8499bdcce5dbcdb7765e6afd1b661968e5619b19867bc22d4638272d77f6db795e5d8d50e4f15579b98e536eb7fe287d3e2a7949baf36d1767dbac442daf1d6e3175a9ccdbdb07fa437be1d378eb8a4285a53acac2c18fcca9b583ee83ad37c5422327ced07e68e3ad08e0cb9b6cad76de4d5d205cfc6d7337f3835c360d0e6db284e079d66e68bb6ac8621ded353ec197e439734f004745a44619bed93724639db176226f14c6a5318e86bcd776ace313c6f731cd34327b65e0118e4fda948875aab)
(br 187
(pk 8 21 0x5b15c193e81c931ff0c5b238ebfba38b68794c1de62ae1c559d3950ed660c9fe5c082de5b7fe28f334193156b35a568eb863e79f5832ac5a232f3737b0fd0d693c354bd87c5b17a94cc3a8453e655a39ea17ce282df0e4543ab58314e5bc2d437b097e5b0f9562eeab3947ddef6f9625ca2d11c24c8fd5456b1566bc9c318557508eb2acfb4fd343e9f4523f3985cc1491d3e379cceb2ad145a5f94e332bdbd8318e559ce55fc86faf53229cc76e502befb4f8a8dbbcce3118b5cf0e398de1f16a297fdf89fde6c29f2566ba1d03a2d68435433f1dbeddb39d6c39358bb69cde1f07e697e2ff949a8a7d8e25bdb149107ce62d38e1c43ad5901)
(pk 9 26 0xd3b9d3f0e616198a058bb13c93779551486c0a1c464fdcc570160c32ab1522ff0dada84f052b6ff35a773a6b0786e650e29c4d0127b9baf3595b2432556177e7e8c7fb39dbe793a80bda523b2e865146b7f2ac7f6a35731f0e652559bc87351d9269a1f1bc4457fb15e57cfb2b9387da5f0c869a1661b502cb47d85d959fa31d6e5855a295d83610b157073c955de9a358d734fd2a94ddf8093ff661afc6ae625dec326a55548f92cae6f39724018af9d12bad22935a9f677eb6ad5ddb5b28a705889af38d43c527d9ccb47b35378b675afcd5855156e71865345aef7326a27569544660d7eb601558ab39ab42396740b7da69357e733e779952745a7d9aacad79b025577cb1f0755a61bf9ce29262d4b6055c0d1f116fa68deab7f62dbf8d4e863b9802232790f8109fd2618d9053f779ada2be6a7f21cab27847bb8450f14222de13d26731ed14e803038763aea5e75243e042cbcca75694daffa59)))
(br 175
(pk 9 25 0xdf9288c3e011bc291bf242373438528ac08de1a793a0dad0eb5c393fc7d2c86e976c27379830f37e16f5abd66c92ad0710d7ead971022509c761d37859cc467cdacbfc208b5956691bc3e83992bf595aa102dfa61c0e35c3acc3bde642a18298a1f4a0f902ad086c1a7e81f6f13bba37a1dccd9ce6fc6f1d1bfad4f8ab29bbd0721bba379d62d73e18536b360cbfc4f04edf9df8fa7ad1ef99e43b22e7c327eff07874de27bf41b73c235dce14b7e7f821bc3b396dd56f35d2e3374a0a50dfcb61691531c0d1a7bc3e759de8682af54a53095a5b6554b0a51c88d5ea2429a0ce8a724c1a44c35f95bff9a37e43a28df8ef6f36fef4196342278dfb0cd70782c55ac0b9a25858f92e6fdfe2ad0ebf17e6f1b48a6f38469f8176bb98e696872ac44ff2fc408ffc30e9bdce933b2ab7648a7e794164a0e37f148bde35afc6b7f852d95cc3a6389677ce35c7ddb3d7346f26a292b341aeef588ddb439bf0f2717476294bbd637a6d68290e4ba0f3c9dc3693d67acea072fcab64ab4d3864dc168e83e525bffdcc8ec40a073d94d5ead643087b7f398663a087784256437ccec890f341f4a47)
(br 161
(pk 0 0 0x0)
(br 55
(pk 9 29 0xff8975a7b1d8a75e62bd958a9fe6f7418b2ab30969ffefc77aaeee2ad876f438ff9b7db589e4b35c4697198d8aa51ad2f0c36fe1915cd6443f77c027b254ba7e3f70c294488df6193fee56b8abf96fce741251489c8eda1a7b6ad8373199fc52c29711b6f3f45a6b3e69437c3847e51b79d3f6f88cd7613ad1e6b11f0c24fecad4b34aa7774b26b61479d62ae54d76d075997612b77eee895b9f3acfe46123913b6ad7cd656736c8c339be567de194fd561d61911f2bbddfb997137168995acad57cfd39be5dd2cacd05cedf81bce9f85d0cf3bbbf62ea8ca69f0c9c6767d96873fb6b82dfb0ca0ebcf9443c185ac3fd03537bd1f864d9719823f60f6d7fb19865b4ec52a33ca0b0a7edf8df97dfb74a7e6b5b83cba35ef88a691cb5b0d87f48d6d8308cd865bf0ebfdbea3154d69)
(pk 8 24 0x20b6a2acc020157eae3335d86230de744707fc1ff9871e6c43970db64fbf987ef7566df8c397176b77d8a5d24308af3378a3cbc6e8bee1bbf40f26e2ac9e1189e2969e7fdfa1be70b08a09bf455dcd92ad03805caad4b5900b5588e1965656279fa0a49f9423e9454154ab49796d6118da5c39b5863a2af06822330e286f81d0e61b5ab70986149d3f5ab2189d5abea0eef168ed0ea908cb693064b2591a8ced923325f7df6c219f39ae3635e0a5)))))))
(br 133
(br 122
(pk 9 30 0x7b7dce73ad98e19327d61ac72cb068779f5773af7e60ca888e8c7ecfb0af3cfb6e81b474e6deb8fb437316433a616ca45b9aeb8579a02872fca7142a2df3f6c013b368f7f69a1fff6325377eedb7d9798c538db0874df229a7f18f6b0d11eca47dbbe89ae5f9eceb0408edbbad81b07b4eb73a79613182e33010eefbb67f0e275d75dd0e3305dfe3b3a802f7638e5bbe04a2da752f74e283b6d31f2bec2de5b5538479b8e4c5db148d8686cdeb44aa972fd860a1c3b7b9f0ece5bd138ebecff40ed32a6d2096402f92d8364e377cf68a2d9535c38f7e6f3b5835dce7263f6113b6fa1d1704e4464398a7386e7d7e0b43460914c74b96e8c6fe180418ff6f59654743bbcc64b447514bb94b093e5a738d7f6eb8651494539d668d6df37cc6958813650eb639fef062fcd66ddfed87fbeddebbb5925833b16c4d1d0da3f63f1e3bf3b5137e197641e3a4a360b60deb4d45410f98b5)
(br 110
(pk 5 20 0x3d9a9ec3ff6334d319ae99545504b6ad45348c73141c74b4b7e7f61)
(pk 9 39 0x39c05f6abf7c4f078e9b26327308ccdd47ec9f3a4e3b9bd461bd9cda3273df454f60639bc2b661227aa2b56dfc0eff7857e1d6a4136b9d67b606fda49a1db7e11505cc6c09fea32d9fd549f33c79053b4315c86a3ab1a984de5a156d8a0de93695bbe0c6767c2f4cce41727f6887cea398f7cc3b31bf46b5bf2b8863b8301b3b3ed6ad2b9496cdad4541d8f3b3ba9437f495b0733b4a6914367453804ff519b79d171d95d8328cd2dba436d4dfb315b3476e51d6739bed842c103a1fedb5cc5a3b114d1495e8af5ca0df1fd23e0db7e2097aa235ac4ef58ab06571bfeca294e6088dff6ad728aaee1a5775cc66ac1a28cc5f9d89ce8731bf399bca6eab258935d697d451692495350739b13f20b59ef97a3e5b6b85f913c9f63e1bc55ccb635c50ecd1adfcae24e133af452eff4c0d334eb51a0a7be92ba2a7c2dcec1864c1b686aee35b68667ce91e638a8d6a3fb02f4cceedb0b10c706cf96cd70585194e3adfa7d4083d05226252bb60ecf94acca335d227dac3ec08d7d3f635e497e0eb5e999cfec32c0f87e83c869378f57b9dca2d1a8589e31caac39a6fda4d61485c76edbecfe3fe169accbfef)))
(br 105
(br 124
(pk 8 33 0x12f4e7e6db56c31d975a61eaee84d6e4b1d90cd69f9bc57359d20ddcf213c501acc3785d1164a9c4fd50be65d116f92accae96ebadc1747947fcde4359b9593070f966c41bc682d6e22b3098647683b4c3e7945e70eb5153e42a17d21b4bad97d036860bb4ca6eeb277ceefc82cffaeabc6be6b735bae410f175286bfb27f2dbe749f899ce320cb7c74264a762dbc8ff1f3d6e78a7d9afa49fb515730e8de66259be3798e75acdd7452099ba4db0df3f37d3f796cb449fa5accae4fc53a69ec91b0de8ad3914a24ace6e582e99f20bd8d6752ffe4fc4cf99f6b25dc325d15ce322b79ac8746334fd773fcec0a761fda0e734531d3f5b3a45be76a59a5b16fc030e9056e6bfb7ce88b296c973b97fe75352d8acd)
(pk 9 26 0x77ba504d6d5b24066dbba2741cef35605a56ae2b9392dfd277c7acdcf5e11dd0bea8959add32e30cebd90e89de07a5dab0b673a986549705bbd1e626f9be770e7c269f6faf347d13b32dee841e4fe1864c7b4d61742ea90c326f23b55f3513c3d454773398e12e3a959b7d155f6ac542dddbe81631618c7ef45d473bc74eddd0ecb90e586c162a8390fe61cb3e75813fd46f995682194528ef8ecf9961dad895be42c3b6a41e96fc1670dca6fd2a598745ab09a7dd56f8c7095f78ed40baad5bbaf999dbe86274ff9c0fb5b9c1d137da7c7b31c94520c7dac0869ab4cf613479b0791ea669ad8d75e35b64550c7b8a3d93fa3de35e49ce5707a89ed343749cf141ece0553f660ed4b7bb67f0986ba4ce9f9a8ec544fe7c20ccb6cabe0d3d69fed5b9296ff7043e131d8af3831e7dacd51e36c6d6df39adff36507578d91c6f7f339fbb446d83372773e99bcda35cfdf3779c64a1ad0434ea6c3e138794c366f0c89ba4ee9719293f2a7f095ed350c92ba6fa279cece86369b3a77cf9ce7265b3fabc4f338ae1558591bf9d8dd3adf341da669e291d3ce73938ee75be65357895e9ead45dd05cb73))
(br 122
(pk 9 26 0x5e948221b110cde60b1d9fac37f6f4ff1a11db5f488b76f042cd27c9c82d47f2fd3f3d97a5a2314f9088ec167b459f7d9157e9bff6b17a52a65e879bb8f9fd8e9e406ed9c88baabe9d44e29afc769f9b3e61651c366946027f8fb950e134fde89d01dfd37e72a510db26ae4dd66e232f32d3f4ff20b51a11af7e2c8b6294fbcfb1f66cafe57dbaa43363ec08b5176b07c2c6b3b3990dd086d6fd1ffbf2a5ab0d9a3da0f5cd42fdac5bdb55f0d82d50bd6493ac34a6e64d1e46c7fbc825d97a4d298b444aaf5e8fb6d4fc5216c14d36efc227661b7e5ebee8b5a8e2d85e100f0635882ddd173cbd6bebabdb0c8bd5f827b77c4fb842ffb6466f8d12668bf2096492fe0d9aef1384ffff9395ff2ecefdf29b449ada22d47f8a0d7cb7e7e08aee76d6e1bf627bd09e7eda80efe826ede9bc34d6d0b3fcea9cca1a6b6d11fe7)
(pk 9 30 0x2688399f3b68f2739bfa5920f2fb3e39dd73b230deea14b9e2aee4bc19cedac1acf7cc2df1d8ded5889fec35f566291ba2efd8597afa967ae0e5e8dde61b350b3fcdf1b4a1e689feb3254b820f3248cf9de431141cabe6db60d68865be4361cb2713ff96713f1bc35ab139123b60585eba3ca351b11e0c14b6b59a25cf82dd4e81033f7ab336c4ea3a2e9ae560c259d9f10214f28ec35922707816d43b8345fe43b57cb418e637a7eafa83baa3d968810de19555ea7fa599c0c5eed37c8c759a1b5e6f8327373f6cca51406518b89cab1da8c2996069dad82900f7e7dd527d7f45d5b0d2ace73b0ed86593f7d0b6fe9d8eb7d3e36c9270df477a1dfb4eda86a53d2df8db7761a8cb6b31b4d3a9b7a47c6f93f14833f2abb63b06fdb58973e1667cbf3ec74026a6307b5aa106cba235f541ace6f12b75059a26a5b33a5a1e0c6b21f484affe12b9faef44352c75339bd564b452582dac8c542346736a235232c95784e91fd6e5d319ab69e443ef1e468bb2ae8804b65196751f73)))))))
(br 127
(br 136
(br 154
(br 156
(pk 8 31 0x397e72ec90fd6e10ab1d64d5ef9168933a7091357c653ec9e9eb262d4b0aba1b758f35dd16e54b79ad59c9544dc267775ab72a88f52d5cccdc536a4ac0a59546cb6c41e93ba52e4625dc4cbfd66201097230e55dd51da712f55b92e466618ecadd90afa8076f5415a643db9554709cc9845d20f19941845d3d473559364bbbde1392c467a1ccbbbe7c1545a598a5d2a7c463308ec981422bd779a8b64e9f5b9d86c272511baa673a7ac9dbb98f4f009a84283d81389419d3c0508fa5ab1985cb72dce3d20f19853b739790d92bdc54055930b65c558392e62236af947d9871ef41c5b7b9509b65ea95ba694d2d5c8b1bbd2a13d25dee3f3bda8bd230e62c3f0b96e673894c1777479a8ee7b4b735099c4957a3b39bb2a305cb6362d1f)
(br 204
(pk 8 25 0x9d3f29db95c3b710ed296826c6790b574b1c6764c17113a78562e2dfbf689fed0285aef190aa7ee53c974751300b4e032ba8d0e6319a7d54dbad38132d36631980a4a6adafe0995455cc174d89b6b8cef3f95406ea885ca2fa3cd3858ec13790db8c0500865b47c631b21caa7c666d6a13fe4377a458f99c423fb08c83e952d883f34f48c4d3302201c390fa844fa3f69c06e97324b7914c4dc9c8b1f19846b78ea196984cb2332f90f99cb2a5a1c660f711af646a5a31a312da87c5a2fb95816982d7403352889bf8760f4b356d07276ea0fc7c1fa2623d69dd2965cda27407009d4f2ade6d45de8736eeca8c631cae8d48ba4fe73116168f728814387aa673133a5b477520f405d2b701a523)
(br 210
(pk 8 31 0x44970c225ac0bb239128f9d2748b7e927610f6580796b99b3764cc231e4a2ffb9cc728b5d044add467cd8085ac603c5a97e4e97644c7275666e2d0f89e71ba117d75d559334a7a84296ebe41d7a4d9447edcf70107e2ca0ce9e59432d4e919826ec0842ac9b56638b894262244e2d05c963ef908f3236c1e10af94a01f73b240395cc683cb845553f1d9ee07eef7941c3978c9444d29720ff19b0f9c6b739ed0320fe2d3f1cf64bd0fc6cdb3fd286d653bcba662da8d0e7f84c33811eebacbcea10ab26b1cb2a7ee99ea17467ef050cd5c5d355930851103c2dc67ace65523f2aa59cd5ef185aef7ada4d384dca192d954f78b1f1fe7334964de3414328b199c6ff8899caac607fde27da3dd6389dd92a8ccefe907ae842a7e7fa8804c6392be993f8bcd)
(br 174
(pk 8 27 0x5164ab26191c6d4ef224bab7251516ec587a26621eb52dda50730e595d813619e2cb731366905d54c63c67625138263b05cf19eee37c6d39a87c33163d348bb1dea39b0c84c5daeeac62405110fabcbb163d0cacf22e97c76637f0f2172dc0205da447bcb71b7f2f4d3071fec45be18ecbe462dc1e6dcc014c623098a86567261838bb3f8575b3192836b6264b9f9fdee1e2241c1e6a1fbc6352eacd073f9e31f0eda65c735b89693a84e5f1a0e02865eea92a9feaf5e95c498fc6319587baac91813195c3d99ba80739865f19b6078a7b703c656f741cd4a0fd67afbc5bb5718bad277bc622318e76e8b96541ec9cd)
(br 192
(pk 9 29 0x5bec8f48951996ec2156ed38729addf210ac0b767faa8673e7905da7065c6155fc664fd05ce32dd69c4f164f8fa51ea4ea4b93e6610ad47f4f9c6d38fed68c7495361c63626ba06e808bac69651c87ade59916c547a7eb4fd93c9b788522c4c19f4b500ae93cbe4e9e8b8c5fdc651c5d97362e99925d3d5f3774c4f2bd08a1fa4a385c799d3d1715169a938053ca7cae3cce31fe1ddd1b19913ac7350855943d19db8a3a3aa93e03ee174cc6ca92279414e328c04ea634a0aa2cc6754b872dcfc4a0fc163ac5c3802754b2b8ccfa7aefb87a0be921d162607e95167210a43db802e607d00adbf48b0c0c3fd3dff51a58c039b2ad0bf96eaa4876300e990500e9c617f0ff0e591f9cc6309d68516752a8045f19179b1802a3b9f45ea5871988884ff2aadc266c25c59037491872a198b5d26273649653f8e42de85f30f5154b8efc33d0935b7e8ea8761ade29cb17dacd)
(pk 7 26 0x1172a21c6c5da8de5477f0a814b33302f5c3e91868b791c9543ba9897a918f262a305c05f8cc651da92cd4668b2aa0aec8e5749f0989e5c11dba5054ff6e014b8c8ec87afe268382e02a5c32e30a6f2331b0cac7227414f19d84bd422edfb27551965131b45c2335253faf589317c6f9ba54d3ebbccee90a1f80416201c8945db798be636277492826fef8f0c87971fdc6c957a0e02cd))))))
(br 158
(br 156
(pk 7 24 0x369a8db3b2cf5dd3a43caa3359baa2d6ad526d511acd19a0ffc3d017ac1187afa25db5e459a8bfde12cd571547e2fa4607a0cd730057ad596cae39cd168cc4f0fc8496339706c72d59d1f)
(br 174
(pk 8 25 0x5b4f928d43d790e2a27a212c8725f39853a2c369968b1ebe9e0b9cce5d2dea1fa2e94a93539fac79448053c6795dd743d130e2f180a4b6acea2e73e846725be2c278117994e4a549d8ccfec60f36145a8d5c1d85326ef05e586b2ce8f3d522479c09777f1afac8bb983c96a2e9079e6a4da4c7f0a900e0f9d07a0e0fb5258d9ab4cb93e4a0fa2c9f972e4f05b6a5dc05752ce195f521f2a4b32e7311f452f811ae127f9433550112f0d5e49954c69f25a7d2e945453732593c596f3413f919bb27c5d79273adfd2a47c750f1980475f0c12983f163c918c3014a09dcc963e1f58c967317dfd45a09e4d86d651d79629c595f851e6ec665d87227bc8a67375b509)
(br 210
(pk 8 29 0x25d2a7dfc1e550ea2507c7e722100b7707eaa6ac05692ee662af54d9eb5714d8d04367ac17779713e78c666d12350b8d21e733f9d12e7c944273e52d92f0e87534bd245d5c3d4fa256364a5c5f4582d524bbd0fc96d21b78ceb99805214140f6244a66744aff6995482765e87efe1d129d65952faec4bbcc3e97c6693fb50ea943ad29b13c7e686caa6ab37addd0089c72261ab7d3cd53e74177641eaf398b4c6826dfd7296d0e1379)
(pk 9 33 0x1522a70cde0c792a0e574a642f9754549bdd9fa1f53e0b8045d748e5a95c58e195a2e3aba02f5c10e1a7cd5caeb87e573b0743e9d66cf1998b30e4af8d5a4aa2a012bad92c8b2d63312bd3a78f41cb57556f2da51475d257cd9e40257175550ef90fadd8f3fe986439a8fc9446fe1b35742a22798c7601175544c259e37427f3a553adfd09abd3e351680a3a633fae9b1f0badd8fabc690fc776ed445d7ad4c332fa1c1febba5ab024f8cc9e35230beaf550d8bb8300a1de455616309029bc848f5d21f95d3eba1ccb02a2eb1dd53f48b091e7020bba14fbb2829b65e5b15f834fab7950ac38795d4b5525998c9694a16ebc0475eb86d8c2358e262dbf95bd833fa892c10ead202a2ec4bd6c975c418b5700bbf7489e1f8f668fe43bbca98c57a909a7cf2749185bf23095e69fc261fcf51fa798fde849a124d3aeeb9878e682619505cfe3b0987fe36ac05da8746dfc1dbb82c9c6a66350f849a0c6bf18d4ed0e0fa53940475128f8cd5c271ae4fc877d083b89109558343b096df18cdab33a0e2d3ac0a2b9517682233ae1fcd97))))
(br 156
(br 161
(pk 5 14 0x1396ce33fc796a27928538e67c0525c7b076a8d6e362d)
(br 166
(pk 8 24 0xf0b10f4b6a08b74e02bb23a5fab4299329bbc1dd39294d0ef97fc7aae6cb7a749d2db57bbc664bed119abbe8954c0b21cf4943dbe8cf9917d572f85f5f4e8ce8711929889f7b2c5f95dd262c297308be42bd0134e0d390e6a16d8b2a5b4da5fb7479eef9251f81ba7adf2da72085b1c2d1c6f4ecaf8b25df42be2efa8f7acc4bf7ca99b65c3dea8c50eda8b1f9f297d2d44ac24ef31b0792f79cabf12a98fd962bb3917872dcb7232d369d1927a1ce1298b4025f94195f638a63f17ece34872ffaa1d755b5eb77d173)
(pk 9 31 0x1a6c871e87a4669e5c9694b32a1f8bf1cd7986c18d80a8f516138a5f49984c1fb539cafea8b586a27549ce27aef08c1642621c842d65c29cb9f3df09ee34d8464b59b519b9e8e1b0be46552d8ee8f610b85fa305f6bbb1e4355c79b70027a79517377298a2ee751bbd6ec2dd95d286a7a33015171b2a352a7a4663f0d48d524b043339b9c51e5305b9dca0174229e1955d5b32fba730de4eaafc3f3a138562e1a2ffa1199d91066af398b0f4960f48c662ec74e43d012c9b0e67cf78f0dfc86c27232f95c2d9d8e8d0bec4231d86908744b7d970698a5d1704be872573151c6600a53651d6c577141d384e97478533647d21c7dedc10bc950774e57951f88b0fc7bee972fc7282388e277ae0b83f0f65add7d77ad8763a35aed2584e2333a08d73)))
(br 166
(br 210
(br 160
(pk 6 15 0x69e097e993eb8879bbde4c9fad6d638bd872dbfc05369b0d9980c332219c142b8dba1394c98d3565910e7b5e570fc5b210cac3e17e5a2c66439b7f)
(br 172
(pk 8 22 0x6607f76d387e8f3b2d4d3ba9cb2ca71645b187a9504c3a70141e333afb8e45384fbb098b2c6a907e89fe534125c0849c587d2dd352984dff14e4b460a75d7b8cc4f00e09ae0c6dbaa2cbb4ba44d3b09fd2cc62e88818e54426824a16312ebd1198932bed34b9b9e7d3aa5097122de3fac7348147ae88186697256830aa21449136939892501bfe68358e78c4e59778f8220629c9493415b58975c8dd1cc64195e9c39b6de328a3ce68b3f4bf111fae9b)
(br 184
(pk 8 24 0x3c71704feea9c09ee8be9c722a7028ba58d1a71927917dd90eff02e8caa3aefe3f859fe6df176334e880f3030fa64385a8c4cb1c870360552ea0fdd3b40b0640e0819c08f9d969c66443485ba406736f54a0b785bf761ff724c0af9d9633fcaa0fdd3d71e35b3a4ccec9c9d982905d38f1d8e1b6534494dcb41e5f8d0a6f18665f18d3afa7732c99df05365fc828656ece247c64e75bdc64731cb4fb4d80678ce6b26bd0cadd0b6f2a8f44f13bae3c6d2ec86c7e9eaa239604ffc181fbccf7506eb8e5b74fe828936edb688ccaa0fc12c77f9eeea7b87e444f25bdd76dd5ea0b4e7f8e43e94550f98c94ff412984c53d180696d3b5663253fbaf0e01a0e0c77938f5f28daa9dab33b0ca62d6d44a0a1ae65a4d3c98b)
(br 180
(pk 8 21 0x579b27aa2e597f6de1be85b4c63fa83312cbdca45dfd3d4c6506050959b3f8eb3d05b6f015ca8b9af49d2c4878bcd638e584e9839fcdbfe7f6585937463e337a6560372ab916367f4cc9aaa546d383d87ee376056041efa7a8c9e3380673338f512ecff4e60351804d25975c3f440b279aaa46b2cd9473daa97420169d90a6375d3d432279a76a721a4e62d267298dd8b805e92236c02f48471213ed2c71129c5f373124f56da2e697425798cb2e56192b54bdd97f4a2cd4ae940c9819d7da9ea8b45de3)
(pk 9 27 0x15087c10a963d67b5fa97ab0278c661f8896d690cdb484697787fcc89432b12e2473f22d8214674ce60fbf87a76702578f4a2e6c09552cfe6c78f4c7f97e91d2694ac097e632a9fdb5f317410caf472a357bfbb25ba753fd84420b2da587c9318f4e24f69b5a757aa58916b990087fdcc34b4a43e0ca85ee6cba705bcaefe41190fb071629bbce643f65a8a37f5e9d4937b9eeb7a73d4f72515e17d238f4d2cef20afe66767a139b4e6ecff2dd25633a8945781929f37a3a8fdd2d38712add3d6e960e8917865494465fa498adf16dd9d5d3ef3d4fe9a6323ffb8fec6ea9d56512895838b74bdc42d30fc4289eaebd42e96980a4f57d3dfc63ea8fffd8b905d2c4bb244f91d62c0513dd28b88986588423836902152a2eeda11988907b274c15ee6c1b4aec9897434449b49897acea506595a0c4a6624fa44483c3893feb50f)))))
(br 174
(pk 9 28 0xbf3b0cbfe0285fc4b0a3cd32103da4ba749a7ae972be2c0b7ca2dee360da9809d2ae3490f78e87e6982d1effa2c3f7c96d8c3930b181e02332ec5bd84a61fafa237c6dba7fa09f2322275ce4a95715d74ea2d89874d83236f71a3ac690b7cf48a0c53594ea3666117f72bf5e59d70cd5cec4bcb63d39ee3ad49f23213318a8f19bb70bdaff59a56e392ca272a9e581f2e08565be80dd2ca1e5d96e0f0df903f5362553a2c89ea827a9bae78c1374f17c5d9d23c5f754ceef578ee2a75afda8fd0b695e11fb1661093bcfde9166cdc131e9c87bf2613b8e52713c26d364909163f1d997ed10f45b97ab0d8ab863c591e8846c3f07afd8f59ba8bacd4091ac588c72c2593365b515ba99eb510c8d4db387ea89289e19395f8f1adcbf3afaae6604af518b7fcb23e7aec4eb0f659815b5b945ff3fd6e572deca2117c4b1e75d86162b96f16dd8e8d09916c61eb53aeef7c671a2c050d3b1f)
(br 180
(br 134
(pk 7 18 0x3e9eb392e61f985fc517e842b394d7d09d893d1742c1f43d53f98b9f4f1f57992018874c32f9624193d189f9af308aba63f065a62618e5859854f023987c73038f0aa061f23dfc7a3fcb059077c80f0c7f532a9d2be87af258724102a980784f9672bf25ccd96e05df5a410aeab509c193031135e6a618f519d6455625785873872795)
(br 175
(pk 4 12 0x3b27f1d311c889ccf4f7420f13873af0dd283)
(br 64
(pk 8 27 0x250ebd13dab4bb0cc3213f4031f8648bffcb217d1fca2247d648a26c3eb56262256e82f9863f09954740dff0da2e31dfce5a04e66f309f92590bf2c03838431f8454818dd787fc2b713d892a018b4bad21a7ca551b0fd6e06beb5696e66240622276717e4b8b8a9cc576734adc7feafc845ccbaa0289cb745f62eaf2bafc54f4731ccc64b0e21048547e3f5a4030fc72bd7ca3c02b73fa2e39951e92889a48be9cd827fce254c57b1202890a2739113c61f08522f6ef8c376386c97a8bf093b)
(pk 9 27 0x1d9578c987a80a0696d38feae1f258a97b939cc5a06029160e7d50636a91f5d0be81c5c04073eaed7f5c8b84f7f69e07c0e080582808f66befa27b48035487cd24e7f34fcbd5d9903dd9754fe3333741f69ca9eccb91710a15e8f5d614dd768558070bae6664beb48e797a8ae549da67f1d9e9e72042729731613395e3933999348edd527e842715f7997e8b8aa0a72c92831d7b87c577f1740a15e867a80283e955fc26532a9ebcebaff1ba2fce5f4f742238904289cc444948512f52bba1b70fefb98ddf8a71d3ddfd418e5bb6add75b96c09412e96e8e56e1f96d868b1dd38d8012bd5d6e1f9440d7e3a69e0e62d5890b05312fede62e84d5e4228305f5f8f71216be54c0a15cbf7c95e02ffe24c495d97a94189e877f2bd747fad08ff7a3fcc9a0e48964174ebcc755c3f5bbb3d082133d422f3af3aefa5fa08327162ea8307f173fadc06e62bc4e61818a0d7eba621b132a87d13c7c019395ed3da6c7))))
(br 161
(pk 0 0 0x0)
(br 175
(pk 7 22 0x5930bf3a693dedd2e665bf4257e2403130cd89d571ba416ce67ea98f45f4b876dea217a89e0938c00e49bae74f59310a6150669ef13baa042999d3d3751671a7a890ab267f1c85a3a99a2fa13bd419d090e6c72ffb1baebfad2e778f4eb155793d423bc7e0dd29e492c1510b1e27f487895893b)
(br 192
(pk 9 30 0x5b8bb4f0abc95b6ea3c16c852bb19545b1f56eebb76a34b4586d2cc2615d635175cfe6cb46e855e5ba9748fee61b2e8486636c480836c36ed5bea4e6590cace9e8b5e6092a65a2e94eb833f304dd877aee045d8b51b76390fd6e8b8c0acf4806f9b765b755f4f605657f049d46e1c30c05810870bae091b2ed49d7963fbaa37f23f975cc7f8705eb17f71fc966d173194d79954a3872a7025b2a5cc4f41230e469e10fac9d5e411d57e663ae24751f98c3a999d64997aa2e051171bb26829d5744aae411db7208466cc641c1a5977a47ad64ea0951b063600e22fd76ec95452c168b3fd46b70e56dfc45d888c4c1d8b6ecea2308cd864ba2de0d2fa1d38b27f60c1ea0fe1c0ce6230156e36822268309a57ca8579cf072be2dbae95a601952b92be60c0c8c2349904034bf4f1296ea4019b2232f5195f5d11f8322e021225960a64606a257130ffebbf86ccc160d9796525cabd62ca95d089c5da583f698a804d2195adc21495d080a97cc9f4f7374974b7370e0881baeebfd)
(pk 8 30 0xe6e1fb7da905b49d6628ba5d9244b9916ab42195a0aba5f95e57c155c3f08c04c63b105af2bfb21f98d171763b4a0167e96d2bebabf1eefeae83fd3bc67a788c7f575a71199ba40263252a81876fedb86dcc97e54332dd7e4b78cbaefd922ef640182ba13a2c7d38982c96c0c4cc6279c6506eb9cccb458f4aa099d74abdfc34e3f36c5d1de18180799b90efe27b06e847ed785a9597d3d15ed28721d89d38ecff2c13c7f84ff8aa8caffe899a73fe48becb754699b09819d3cfe19d024be844f04c5806bf53)))))))
(br 174
(pk 8 24 0x1996e8abdcdcdaee1f13e668b1f96505dd75d2c89bd16de5717ef91a5117f8645eaef444b489f1a198c9a49e624169f775771f7104ff99f31f2fe5c4b7169c664f2af3c6e534910cc240843e1e72f9554e2b9b02d84ce8997353a7abce509025e4e21a69c5ecb364f55dc356c1b5e17c240bbc8171b5dcf2af097afc8eb515c34ff113557bae5f87dc4e4c357bbcb6d382dab4bbba1ff5938d392da49cbebc9a72794cfe4625b4bd6825b3cbe479353d77812c25beb86f4e072765cb8ebd78fc3d34bbdd79930e442916ae07f86e21f25c4604cb9f3fa5)
(pk 9 34 0x19355dddd06f420a6fe4997e66a0cb79f38c195508124c4c51bfba136dbceaeacf1ac98aa3fbf96d12250729cae34e9eb265df0d37414ff3ab7acf23f834e4f1b12f5adce8828d0986d541a669330c376f1a9d3c6e1c0de51b2acfb8874bbb5099e34fac9d0257a1efa0d1d09050674ce5cf94bb253eaf3c6f8c3e1982077e426dba337f04838c38ebf87c935939ea7575ddd5f52f638bb9985bcf198d3ec483e340a0d095d1aeecbc8b332752d965393fc6dd72ef6e7ce0d64db79e3232a4d46d3e0297703126fe542fda7330f9e4d56e38a4cf1837e36dd75ceac9774055f5eb1e656fbb85c018722fc0dfd2c122158e13ca8d3fcaebbc5c5f8d5c584a6f8c061f9c6ef4fa5138e213e750efe99db72e2ee7234a61d1c8984b7dc484e5413ddd3ed49f337797d2fa13bbf5f507519737ec4bba0b2c81bfebd77806ceb70fdce531663c7abf3c8bf35098a8bf1a3328329d783455ca570e8033aaa212047e9c5137036bc061fb6f64afc956efe7280c81d544ee8577015177fddd77afa6915e5cefabe3f97e16048af2e9babd5f504d24215f0abc3546711b1fcf4172ceab50849577349aa99691))))))
(br 121
(pk 0 0 0x0)
(br 134
(br 156
(br 125
(pk 7 28 0x1adac1b5728f4a6d34fdf69f2a8bb23ca6d592a7cb63d4396e5254b24ab6553f5a6dd84deeeba03b9cc56e75365836d3fee73abfaf72560da9b6886946a44ba71e8591aba90e10d63c52a25dcd396bc6b2e1f)
(br 116
(pk 8 24 0x4d2cdc99b98bba49598ee360dd1107a8a2e6d83d4726d9442e0f1ec7b50dc147cadacdc1751b76c1a1d473dd66e38c125f061620b356e8726d4b6bba6c3613e0bdd479d3e31117744e9fa89b6d658b796388f65912dd20e72d5a5cc4b37eab508f421d66965b284d66357e87990b4726b56ebeed4630c8c2efb4fd0559410966e2216d4aa820f2c94d052a6d138f53f165227543d12417b928e40bc19df4657be5d513df4c3449f3ce41224d2108c4d471651cb337257ba88684ce3369f06c1eb2bdd3e1a739eb56d764616a170db415041eb79ab37648ee9f51fef4e38db5f68f65e3d2cb95051f08845c6ccdc99b8374897c69ea775cc9124a87611cdb8458617136dfec22110b8aa8be5530529)
(pk 9 26 0x34c2282fb4142bc16d21ca3ecb08e46cb766ed3259a7df41858d6cc350b3b9052cbfe53ec6bd94dd4f965057d01567f230cd3315164829650b16539765442c96d4735f6b324d28b3374ecb53ee5949f66a72859bb6658e3d3894a4894142db2b25a73433ac950f18125a66ec2495965e25a935af08cc24b0b9a765ab4d6633151a11b94ce7164be64a1aeb8472d45b5bf09cf9adbec170a729bf49f80e0f292f4bd6a5d826aa775b63cf28fd4dd3a09b208c3bd6aea057e75e7fe0c385e9d70c4f0b4397ad5cdc1a85e1bf4dba928944cef8ca553a63c934a5a7351761b6ce48d3875906a086ae6c072cb4de7d102b77761d52da364fd266e5934e82160f05c82f22cfb987a6a951c9cd5d14f89722fa786bb20baa4713ceadb53f3a97dc36a08c881ed4a6597e15149ad98344547774f29fa7db4409655982eb73f4d79cf413be61b3311b94bda2526d1f50e5f86a0b9cb2b38f09672e70ddeb25ee1324dcddeb7d9e98b950525cd4a4f2551f)))
(br 154
(pk 8 33 0x10eb71b64acd52e294aacbc02968298c9f62d21951c2677b57c609ddc79732873185d2e9f83896fedde62536931a7e7d898e4f79f1c53597a8e634fd3ef2193decc71d30889a23ee27fb6498d3f9631225a92ff18b7772aae838b49898cd426ba750fa551a80426cbd3f7dcf8ba25fb624f4323e8385d1efb84dde9fadd1e02e5b5298786a870b45d471b7cd77259ebf85948bb2f8d0705dff5480294fe6a028b21e540c6bac0be63d512981efef9364610f38c5d65ff0cade6a8e2a6a363f1de1125363d29aee611bfb004a8bb525bc38ee91967767e319a2ddc7e5a5073fa5da61eb648c3883ca7342ee9ac82e77db8a9deb0f509c0d47157557773)
(br 158
(pk 8 28 0x1cc052fa3949c4f96677c8344ae09fef8d44e6133d25debd63a173e7619cef589d5ec91c9fe5561848b2941e8d6a339a0f5aed0051e9ab68d0691937e30f43ce7a95d1c43681cc6bd00a7c3e84c42ef0f5a928d6ad523e61618d84d83648cd3e236d30dac7bec97771ccabaa96a959b89e872e8d3fc1a9412334f8bad446397da7abe305c1bb4a90f176ee5940f2a44814fbe68d6d264c8c51f7c120f64710b817bb9657c61fa09236161b25661e0795796903e599a3f1aa7c1f095ddcc98d0ff3)
(br 166
(br 116
(pk 9 28 0xda4bbcd7e9d7a161e016dc675902cee3cdf5ce43908ceba3cafa82e712e9f082112a1ebc261607f5d6e6d8efccb6f03c24af271a71eed1b75f4459579b65944e07a4b95072ec77ec30b6ded5b0649755077323b864bac29713b10b216e75320e712bd2a089ccff3145255eef138ee3d7283d07314b91082ba5bd38f5d9150ba161ff63c6b703743cbe82d745dd5984163dfb0481682c608d74b2af971a75de73063cdf4ce3d6ac129773a0fb4dae7539620733b9c4f31cb0dae9864272a0aafc207bc8cfde3e46d9d89ca7715146bcc4bee1987ce57d0257f54718f509863e12e907970b20e7332cc55ea62ea0a32342243c78deb1c43cc24262f22702c89b604286de4236e16275946157bcfcc3d83879aa7311ad436f7b51ad1098f440bbf2a9470cf9e530d64a71e6198616204c681c3e89ee50f5a7b6834a73d72e556ca131dc42624b5920ba9871e191f)
(br 125
(pk 9 35 0xcb3d5f625b7a0e95f6adb4d909a8dfd54964ea3c90703c31dc123fb02323ce0d887960d8642037f553de33b8832e62787f60d0713d5ea591f3a786c4e4ce6a66994df27e9cffe127951e61c387a89e091767263bbfe7360e885df581a0127364265377ec31fb0740edbc59e524819ca9436d487cbafa30217aa1dd924b1c91b2597780c4f5f5fce23f8f5c206cf5fb92485e4064a2a7f0f57552ebebacb71b2f91b79176394ea63210f5c3a7125a834e3dca42079fd6ff2449d6f5bfec4ba71bd064f46d984c21eaef031a333bcc303765857d5d152a6540300e1d7d3ad84c5fc2292065fc9e3f98b8c12087b22980c12710d2df78937d36aca6300dfde4494a2996d0551bdd830c84d0e3cc792fc9799fa5b09925844f6a24afa6175be56e4a5d2ecdbd8306ffc1227865cc873f889d6b70d1767bce0aaf2036198c263d7f253541ce273f988f1916501825a7c32dd624eb39ffef9604ffbca88fff31f)
(br 109
(pk 6 27 0x155e6eb98dca31da619365cec21ea560b59255e8dbaac3125a87c7f39b068731fcc43952cabeaafb0d8933af46c16f9fb1cedce645d91308785b590331)
(br 113
(pk 8 25 0x21dd667394d32740e41c0f20c39b741979e99ca13ff351cce6525075b9991e4125b93fccb287595aaf91bb5ef950261a5fe6492afae9a782416a3f49c6ac359ba2f07366fb2c0d10ea627e665b944f257acd93397d75de8d5939646de1bd6af398c71a1754264aff99e892c35b479af7fc36d402131f03483abcaa6a1220e53f9350f0248bbf964a2792f456e5dc4873871388950d39383c440fe64bcde30a79373e71ba5032e6ae88ced9026f2bf2c6846384c2cf9b4c64820969c09362af586d2945a88c6643ae9fcbcc4f41d049545242e97644f5db896d3bfbb2eb02427bac95447c04c0719e7)
(pk 9 41 0x3fbecfb5d0796794891640367d3164ff0392cb3527febc364332677cb566c63b12a2e658afa8380c92f59b6b3736e9abc84c2eb1fa19699d4ba0922442a9279174b049dcd43e14524da4e364770f157c9ea9e59ccfad070c60cdf07b4fe872112481fbfeb801d9bcbf90869b9f2032ce18fe1a264b1f12c3c44e9dab2eacdcd393bd62e8fa0e7cf658838cb2ca8708555387b68f1d3709b0c3ed42c07d49a9519f9d173fbedd75b9541e1abcc19f9579b273e984c6d2b027b3acf7b5655f499b618f7d00b039cfb78256ceb2424a2564e2ecc2c94140e7b93c466a3609962525677356eb01877abd4dc32621633adeeffa0733b945426b249351b021e540f84d65bf4411b4b3fb94130e3cf5c54461b5d7c9d64934ee5118050759bbe5c4ebed21c0cc93bd2b0f250252dfa77db9ce4f5318426b2165fa27966af5d11ca6731acbe5046773c3a8dab649a867e719153df0604b64d5bad446cd0979b0f543ee604a095ba598de564614aa64adcdcc8a6462a6a827f7da0e330f988882fe6bd)))))
(pk 6 19 0xe2d32c27da0fa5820f6129c1250d3b42c26b77bb0c6d74620b7f1dd1e1f87ae6ebb4c55f3)))))
(br 156
(br 112
(pk 5 20 0x3a34d957a2c762147bd649804ce873691925856e139de5a52ea9845a41dbf31fabf)
(br 158
(pk 5 13 0xf2014f3ab8761006892c122f76332bd5c574b2d1cb0ca997)
(br 102
(pk 4 13 0x54281efab2e76ac02ef24addbb5e94d1e3d)
(br 154
(pk 8 25 0x1b0660528c6619a0ed255b2624f64892ebd74f2f49c221708cec0b8cc0b919b09ab788e79964b3a90efc87524aa19d182323a76ece408de9a492f905c475191ad8724148844b626a287259f0f308e72f209ce4261e0e874e5464625f7fb0e411924932c917bcb846f5f22383cf211fdc5c0c467973ccd9c926ef0e42e7f9ffa33c83c975062d015172da1d5c4a315e9e9e53259e85ad2eaac9bbc8ce9e11a2d47fbb70f471696ac027ea7c2359d1cd5898b32d3f5e4d3a8319d67d50787a239a70c3d74f2cec9ef984c29611bde8e36d24baca2d939e4fbb77fc532dea1239ff388055ca395dff08cf5a79ee2365e27a898de8695ba5c97a3fb8f29472a27fc59de236115e5d16a934a64dab69c3cde6c0a2ea91d51ce3b2627a89ded)
(pk 8 25 0x69164e5ccda4aa25cdabaf434199b4f5742c186814173a1d7924adc8bdf2da7c1b5e0f4d2f7008db49264a8278f4ee53a2386f7cd5d78f2837a7f95f3e232dadf6952c52ebe9e33a7380a8edf2f5e4171684f1a87255b9255e5b74f0beacca962bd29bfe671e92659b5105deb4f9c83f65c84ae2611edaeb95cda0a8ca6feef582e74db3e873d6f2414bd116bfa5b57eec5eed36b4888e56ff60cc8c57fd8d3ec2e82063939184ed58cd2e8f1021ca53611c5be44f5116c46088fb44bcb09d195e25ebc4e6dccbe4ea2151a088e2d0cec0a8c932ff6875be0c1c9b34f2e7445be47a6d2e050cc5736f2766d21d0483b4ae71078ce874b2d66361eef876f20ee5bef0669c4c33ddbdd3f17)))))
(br 116
(br 154
(pk 8 30 0x1b7ae82e335989e9f353418ba6b0e3a62778937ce5cbb10262747b9db30ed1c665d090f46630ab64e0a2e865659479842a1c2e2ab6db8eced5b8b5c64406c8a7fdec988de30bbb7e31444d3e80e09e5aa04b6f93418a73f54659b131d93790cc3697f75116be32d9aba78f2f96d4a1d77be33c88c66a313d63add0e7661046f28f2a9744584a6e278df192876b7283da1d61b336b104e813921c56f1d913a1d997229f2b9b56c593767dde563b88dbee59563f42630f68c3a72f8c0a116d8b8748722a04e33f5171c48f7c35228298d177c8edbe39190aa5d13015176fadcf25bbb80b1dbb227b6541402b1c798e65c13221eac929bba8bb7d6e3a6d23fb)
(pk 8 25 0x9f02dd380d2f7e0845e4221211c184dee5506d8396216ed3d471f7775d77f53e61e9d5eea88dab312e812abb44105cb7b9fb2e6f80c64d413c27c3824c3ca7196c97aca2c2060189cb5ce13fbcc35904e071fde3488ea080a8b809da7ed96db7ac4f5163746384df6eab9cf41b4bcb6a13fba579872d7d515e96504fd3516bbcdae5976addd213bc69f2c174b9df81fc944a322162535018aac6a60dbbdd72a88128305ce21b57da3331a088d1756f5ba8d0e2d0d793b1de66fb3ca7c977da536fc9b44c21623aa082e79198d974d4c5770788919858671975ca22137c80dbb1b3ca3c666a1975c68d54cd3815eeb35b))
(pk 7 27 0x1165e66d22446b7826c236a5ddbff18d447a2c9cd5c39284b3f6aa304170edfc687f365b20b559a590ee6e2c21c60e0c26f71ddd5885be324b10bdc21232213c5380a3492b701b4e0b9c5772eefe2a4d9cb06230483d50e77d44d5fad66c274da01aa97eb3350931e74b83239dfc49978204a0e9c755ff629))))))
(br 115
(br 137
(br 167
(pk 8 38 0x14c324e177b6875570939feeb9edd4f22ed5bd470f674b26ea6b8b5d75941e35f0661fccad513ddf4c1fca8c33619743853a7252c9db9bc6180546ad69d833a8725df1fd3d05c0622c1c522b6f392e6d1476bae499ae3b89e7551a2e0d2e873792adda76260d2edf3982edbbb1be6f5f368d06192e052905ab5afbe5d57d60d144e0f690d6d73ae80299b9c536392e05c94f5f2beb9c97daa33cacdbb60c362e1386b06dae7ed80f0e3b70782fb4ba52beb77f60d579540633088ef39cce2ed8a4641de77f1c4454775ddb2e9847b58e44ce234575d46becb9fc5d119cf6897b406ea9d1d494ba7fdd8ba325f7bcda7fe72c71a1dc1aacda3a7934b5)
(br 175
(pk 8 26 0x3faee33009c669e8b9e53f10d3f45113abda13ebc3d1912d565a0af5599be369cbb3f38d47060db8b5c4656b1307043d0ded692eeb33982d00ab62b573f11a09d4d73d6c4bba2b6e0cd219c913f4536c91124bfe937774dad21951c3055deacdf3ce8a26410eb6dea884c7980d667b439756e6d2249bb499c691a63de1b6c19d9a65c4b5e8d9d88b2434559fe288cc7b669c3c1927e9741ce6767f1d078ab135e639b4fb4bbb129)
(br 95
(pk 8 24 0x4514e4fc57da25814935119d5be66acde1d2ee5e0c8de0ab19576bedd8db4e63253651e37ed620f62914e23b14b977e1c29c22afa585bdbb43a8d0434ff55a18b2918721aed83dd731be6791d11c5da5d1da8c868b888a53f0861a2339ed14aac8b0f77369079fec30a280dca870d571e88ddfb4eab7d8a52c6f970365370339ed7da5ce95c37a587adddb0de763646f43264c4fa32e81eab5106dab3194e55974c4886f257f9ce3a321bf7c3a71a5cbadf8b83)
(br 87
(pk 9 26 0xdec08753f33156761d910dfbb15f6876da97cbc7ef6c392be5db7ec37eca3e68cab05dfd009b476f5deb32906829c257970cc86792ae047a1beccab77be47d9d956a3be5af8a5b2ed1ef0da4da822920fdddcd94d2ed8dfbe11157ed86d3a7edaba6d415186ff93faccaec32acba9fb10350c63bb67ea2954bad95469fb7f9cfb2929378147a7f457ccf2ad6f524cb3ef1eeee3df392eab22a56bea39cfbeddb654fdfe10489756e7977a2e1af67da52ad66331a77cfe1bcab9f9f77710f9e1c695ba296ff6452263778f7b5be1d8d4fcfe6d3aa3899b4347ded696fab4eef38349cffae9af9d1c6fe310a5a4d7d77023ed5e867debe29d5a41c09fc5af99ae761d35ddd969712ff7d72f496aa9f4df3bfec527fa33bf73f6c97015de3bf6938a9ebbf8eb6ea8c291309fba1d8d18f3aac971392eab35c343bc490cc57718f7b7f5616b0cc434452f14641bcda2bfdb12bda57a4bcfc8aab8225dd9fd7f974fb1922ebe960c8eda711a339c832cd222556ddf22eca131b4dbde575b8083c5db56eba9b86f966df9146da6f393bcf6deaa3867bf09b7c2572d8486e709bbdb7ed3f3b83)
(pk 8 24 0x43193cce2c925119edd7690d3fed8926ef086fb05ef85dbb3c8d211efaea0a45d947b3784c76d77daab154da7b0c9b02faf86c262d45dd55999867db183da6f35c4635fece7417f08d77873b37dce3f9caab058f423667656b49891737bbdf208bd8de137cfd88655ab6f32f3365ab3d84c5a6249846ccab77be70746098c31924dfe6bb7c7494166def281fb1fe6f36de6bb9467f363dab4f47b9636ab9c41719a8cf23958e751bc463d0dff64a3a0209a8cf2751b6fbbc6f258729031a3226e05c1ad60e28343c46fb09b6b764a205df9fc76c32e8a4873f61)))))
(br 136
(br 112
(br 166
(pk 8 24 0x246dd36097536a5518641661f7129ee07caff81203671276fb4123936865a701ae812c6133aedda543832e207bf9bb7ba1d4634da090f954066cdbbff6043fb5d95b8e50e368b9fc52a907ac738c10530eda61f5c5308a756f6656a34b01bbc7700fdc3f2982c6cef8ace6d45efd5c6d4127a94eaef7058af146cb76a77d68ff63bfc3ae17b9bc7addfb0b3abd7d1b138b44dd6716e995e1635431a9f3a60b7fdca67ef394efe1ccf2c7fe2bdc0fef34e59a84e8c2bc3a9947353fdca31eb461f74a065fe1b82ef40e0fde68b44f46db72dc6bb2eb9fe392e84f7f21915eed49504a83ba6c231c02f8c5d8a23417b93d4aaade1329b24c67514e967fbdf4e2aa0db904de7cb3886d3c5daf03d5ed41383)
(pk 9 30 0x8c391315252b9419d3cbbbf94a2bddab614ce6ae815933560575cf20934d2c64a5bbaf595e27bcfbcf5f3e15d713c95f37744e77fae810930a433f8f86c4c36ce0b514dd02494ba2764f284f2e9192c503de328aff99ca4e70c9b6ad6497514d5f35794ddd118a7aa1d72b8cafaeda5a19d4466a7e8f7143e4a7a28a4dff7756ee5257399784fb80cfacf58641f8505c955e13430d949fdef8425d5832865467219bf68f63aaff6e7177b95837bbd6e8400eb1c02820bb761975cf25d5930194538ddc6f3c6e841eeebbca4d80a139c4e4125a754430c89c095f44eeabfa536ca96aac93f515efb4bad588ce81e1fbb4eabcd463dc133a1ca35d0f9b7c63763aef594efe975cb0495a74155dd96ca3600b6bd8f75e231a78f8f2d424eaab4460b388f628963f4a7de1be75481314e23928bded5371d7bf0988c0bfc6e558e2ac1eac368a1f1535119681ead6d410fa29fa0b1189e4aa26f36bfcfcf59ce07f2b062a131b1ecfce277938de71baab7168e2fe03f9064faccfb47a71153d7ab10d2c9546f705bff7d064e4a042e6dea9b7e7b6af1680d638e8d))
(br 97
(pk 9 29 0x1c6f6218868f20939468a5aabf44c4de63dbfcd9298767f2784fdb09e9f8b7e42d5113bb6690f82e9583b4a4b8f31ced852374537d612bcb7ad79e809d19fe379d4b4bb4eede0c4fc7cd13a7a53774a23b8330c7b34c1ba808bd36bf8e8465f0a47c4e971fe26f69bca2590e7e6070601d370e9dbb6291ff946f57b3874f62b76a68ff7f21937077a218f629c31bd83a329abfbc1f41e335ba5d35833c64a8719d355a6f0d03d3f338747d6144af18bec184e8c021ddaaf29950ecfe3a134d60ddb56e10db4eb7008ab6ab9b20bac99e5de6d5145a3a1d1ec212ec768094984569b92e26c307cf55e5bab7af4068b918232e5d7119806b7b1c2affbba718cd5e36ea04cf55e1f018d9c445fc2f3eded1a31199d053b4741ba71732028bb365d577466f94b87d5e033792f8311583614af614f4af755e8795e0200abd472900ac31988a1c1374b13ddf81fa70308d00e5bb4f508a71dfabbbcece0585307a717659dfc78959a6bc3dc325e1004a5c4c36ecd947bae4a742ea2ed7adc7c00bcbf2ef13a58d9b28f35675af30b852fb41487950a4c3de6f3ae1e87bfcdf7)
(br 92
(br 167
(pk 8 32 0x2c998949288bae0babcd4ffb5eb614f93ab1ce9e3fafa3ac2adc0a1bfe33687852e230cc4a43742a87968f996660f4a7991fc7c121b2ee9e889d92231683f2eb0bcac358e751545376d3a50a73a19b87ad41fabd9dff0f708c2d63c57b703cf9da5251579bce847125742232eb4e665793bb329ba54df4093a69d5592028666f18bd3cbdc2f322fa5f339b2c2e5479a4666aa843f5b9c5374887c67bf2fe2c743ae9ccabfae8f5b8f831ddf8755dab2be0ec27a1ec0e1ed4216de9836c9893656e7f64f281eb7389fd638ebb63ca2e56247335e2d72b251eb373d6acfd0496f87b74a2c27715c7f439e8f9b4df2e688f72cd7fc139fa81caa714dd59bcdc22326e18fda2aa728b0efa69c2437fc84c27c28186c2f8092baebe82e7f119c65d1742546c19c45bdb)
(br 177
(pk 8 24 0x77e1e3549b3480c3e7eacb35a93fc91742e317b269bc62449b978013a5939aa271b2f0fc66e5bd27e09bba11ebb60f538d88899aa2cbc757b2ee6630ef765da25ed4d0fcc63365e032890c89b9eadcf7841d67ef6638669afe02fb56e6ac6f333ff38ea8aae452fb3f29b947ada4fdeca87b9f805344475da0f233e4d7063bac23ffbf8ac376c7637b690c0a75c743d73697417574acf2031d48b651193f333198131f6c31f2f0c74d5680ac22be9ddd1ea966d7b3aee84edab88c3b9b6a2e77b2b7ba96d380ced8309)
(pk 9 26 0x7f35719a0f7ada6c2be1bc88d46f9ba69c2479837fcb090d6ead153b9c44ccc4d024d1f77422b1c9cf607e141736c23bb82b8cbd6751d5fe4b6b343ab53795bce5689aee2a7f0049ad47c3afc87dec13b41988cc426c93fcd2e888f336d891bd5a275df9902409593341ba1ad26eb88debb804ee998ce09abe3f815cc8b5eb0f9d81e07bd9864b0f45bd1ec247bd39f22faf7bf2b5fe09c3ce28626b8af5eb1ef322bb25fc569fef682a34d60c128a27199615a77ad5a11f443532cdd774dbe95a9a275498cfe5d38bd6c18143326d8cee2ed09e5a42d219777128313977e85ab09c0a732ba38999025268a9a3e3d9ab75da72c6adec02c25d3113d68f68614e0f75f4e457f2b5a462051772e848fed18a587c1e9a2360cc1b6cdf3f1eb113835f5840254c5049fcd5074dd0899cd553a817c9ec79ba108b6d777746f03)))
(br 169
(pk 6 15 0x522375615039cbff0dec4378fc27d2fe9acc95ffd3abeb1d3fe6cac3cb2e00abde54bb12c9310cddff699dca84f5dd)
(br 106
(pk 5 19 0xda21cffbbb47d84a68399deb3131bbf2e641a5d87b2cd3031118977037f7b9d76cda6f)
(br 167
(pk 9 32 0x38a8c26eaadeff954d21f1bc5d5797754f262eb8476ebeb061a3aaf0be17faa1ee255c209251181baeb70d6183fa915f4ec913abdf21b201e193709eec86abebd5ab7fd8643d484fbd256612964f2963b24aa61e51c41eae1a7eabc27b488e5817c52275e81e12f41227553b2495b0f95ff6261abc290f6a578a43a666f3bf1f3097a4e342d59abaf40e205ff7ac4f729fe7b345d174888cd4357ded81a27351e879ec2623850ebe55e1f36c26ffb0a309e94bfbba00c332eaa17ccc41fe255d54e756bc1fb49ca3e6b35861305c13911fa2fb95743ea8403b7175a586627977517624a4c4a5c3e7f89e691d19bbbb427bd629f93126252c3eccae5cd3ab25cde76c01e19a2a94ab7a29a8eece00c4eda2957c2bfe1384fa5f4b5787cd5f336f407e4eae37b6ceba5adc6da756f139e4d515172509b0a37e0cc1a29b6bd774176d3f481cbf7d0272efe7ac972d5786a0ef98eafa34a0eb772a075e896c2afa225a9706eb68bbc498996f13cafea95f840dd61733eb309fff39a176fa2a77cdff754897acdb72b0a81c9cc4ff4274ba69bc2f7e668de6a2718ec26db39ed12a5b4a9f580a8b99cf2291bc5f65b0a67270d04bb64d1f19d897f3f4c1b18f)
(pk 8 22 0xbd27f2d84964e11030998432fe09b50f6e25d861196d570d4b35c28d946c3406c28ccfeaec35a61409adbe85a5331f90ce1d3b563975d7ada0ccb568a7252dc7cba6d1a82ae7f08b59a25c06adc2c329c51b66f26934b4a6458f13c0235f58e20f6d69c4435ab1acdc486b344c334b9d9f24dc48c92f08553b5dae645dbe5df912130091575eb270bb431abfcf58db7cb5670c0cbda2d0781f9f805d76ac34aae2f6116d339fe6f26aeee56243941457f5ca4ec2e6454e33ad3d09ad43dfd0040a6ae5cefc9c9f94e4fcf310c5d00c3c559735772526cfdc401ae84ed4db5dc79bba446a76269993f6d9bc9f8dbc8ba2783)))))))
(br 133
(br 112
(pk 8 25 0xfb60c959bc0d60e087d15ee2a9d9c49a2288ca194c3781cd518fedad79c6ff3eacf7612d1adf431f4c27afadd75b9fe68e7a249ab4eaf3acae889ed356de660eee4dc9da21f373a80714fd368f9a77d1376fb8da6cd4a8e59a5a37e141a3246f3252b35e7298ab5734d969bba698fabd5a2df90190fa1b562da20f13d5ead0db9daa8da6c927134df2c9c113c94d4f7b4ffce8aedabc1e3b090a62ed1e7ef)
(br 92
(pk 9 33 0x1a669cc97f1902fb89375a5dd17727edab2b8cdf19885217dfc3cf7eebb90402549af23780f297acfe5d3dc52886634fd98bae0f5b804fb378afb9ed28a32c3e89d4ae3fd6fbcd1e60131a0a8cf2d5954867b36d892545be84ad74e2d3a59e58100955849362466634541c19eeeeb24552cf64dc2ce60c3251110cec9baef592be2f8d8a444541ff679f725b39383fe05462282270f8de5725fb0715715edd0e9baeb83c54067f62669ec173ca28cfdc6807ae8beaed790e1b3d4aa75dfc1a323fc19a0b8f33daee6d849a8d24b3f8047feb89fece2bbadcc6a95e87c6f153551b061905c66761fea33d868cbdc66557c4f571f5b068a3f849a82e7919f3904ba1b2fbdc661bdb1a9638d1b5f5862a7b111bcdbc28f745227fadc2b9efdd8117ddb3369a0b0a1933b0b9d8315351d869fcaa4304d9861e14a66245ce5d38812d33bf138ba1e5316b9d2b289fa86c91ff7a3fdc4d930b38043635ee1b093361f4643e5333a0ab5a73c868b27d774212f719faceba51e38a078bbee5207b507d3883f122c9df4e24668357d6d8c25f3b1f2d58b54dccdf6e75f4ce433537946543c740889a825374e255bb9d)
(br 87
(br 162
(pk 8 27 0x27de712626df6589b835316935fc554b2725d687e30707ba6c1a79d05fe4a56e054dc5a31cb5194e26a0825326a6e27f39a10a707283ce0f57a3dd7367f670191a4a826cfe447ad2d7a7af9e68d0b4ddd828a6fce39e682ea843f5ee0402eb88b4c1eaf16e118dd29be1f59a588da33c4dd7a4a1a3320f348526d9b9fd8b0c12be9995cb36d5e47e9ab4091fbbbf21dfa075ecb16cd3e589b631f5ab5ddf71efb47282a8c1707bae22169d2bd28ce350ec2df3785536f71bd5ed314e82276d1f14dd887d5ec334888deee89c170fc5a431d3f9492d0383f09617ca1cfe5f)
(br 160
(pk 4 6 0x10c64d46f0b7061f0bf77)
(br 159
(pk 6 20 0x454797b46607983dbee5e63f05c363e7ebb64b1bbe4d8bacc574a829b709dd7bf3988be7f)
(pk 9 33 0x165db073c68f9ae64c466448ae5a0b86c34b0a6cc6962f87f6b76826da8e6c5f415d728313be43e0105cbbeea33df4e1ff8313a8c172a9b77c5f7c87e5d62628595ed22d3b025551a4ca0dfdc2b945a5e60c9b15dfa2f94de0997f2b7c5aeff7a9831f8f7362f804f7d3add04ba22a3be9cec1a6a0b145700b83f905dc409c8bcfb472c487e43519555c69d0db377c4eb75182ed3805d743988cc362e2ed98e533b89e343989b57432634121954a49a0a5c4ceae2d0daf0ffc1879ef888a5a705c343e435318343eca36d4b306b976f6c4497ad4bd256f73656aa36ec67f918e2ab1a29b609b47e74de3067504343657ae954863317c377cd472a6a0ee2226715712b729e141726c5ddb598a6c72282ae14e8b4025d451566917e5478310c6c7e7b97c37661db1c170e8d4176c39379a8783ff06960bbe5176b9c3e2fa8c022d0d149addc031b7d6d3b0260daac79a73a18932d34e79803be00949b49cda6f086328a17268dc22e8c4895dd54e554d62423be0ff94ea1ca61d616a2976c1efe4b3e79cc6eb91e34a60f313dcdec21f4135439b7b636bba5))))
(pk 8 29 0x9a579a191b17c3eb73ca2e573487d0eed82e333ccb1a11014ab0a4b3797a773ed885495928f3de25dd097e5293d6551f6613988a9d0be638741de53885bc939af5bbafb69d1e8bacf07ee3d84997ee013fc7afed8b06c2b12eeacf4c863de1299db0684a1aa7344475da15dcdb07e2fbe7bed37c89c6f87d5e19972be68639385fd32596f77742763f64d3359849ee78c94c65538bae530486bb62b97df36f9e476c28ebf8c18a65c50ab5))))
(br 146
(br 112
(pk 9 29 0x190b4ea68aa7b8fddf926705ab54407340b61be81287e84d709ec243118d9ae193da4c79aeeb1c3c09c187656f17325ae5b8fc0f5703fa13f8ecd153ac71e66da8130ddfe6455b95268c20b33a880e6ac760cea849ebe8540bba3cc3ddb2ec066ee7b357f7b82554e9ea33269ee85eb7c68badf9c9a4dc2774f449f8c79b9dde6d940dde58fe0aa2af32aa6a7a8a5fce9e0075b819bbbc66bba17acecdd05cf59fcdb60dce57699366e935c60b8f587db8a833773dbb67218fd68bb067baa81e260287c120b8f33d8aa0add777921cf6453dd135cd3849e43e07b064612675a81ff181e262ae79f8bcc337756f14a084d3f3d87c09865f30f8a50e8a8113fa2fd1549e1b961ebdbdbb0987c8975cf2a2ed8aa1b504eb43b14bbe4bdc56b53d74477d15739d9c2bd1362a511068a1b4f065156a5fb8b7197bf2cd3dc02410f1b230a6d4c3ca3d0d65a195bc6c649744030cb25b61843ca2a0dab3a7c1126326dfcc38e08df38d66bdc27686a37b41eb7439ae6f)
(br 167
(br 92
(pk 9 29 0x30c3c7875a0d7e9d068f986522a873506c35146f439edbb324a4d5c44e446655bc4b2beac066c66e7511e8eec4b4cdb102103cb861b192b4a83cd5c7c7129da61ab466e3886aa8f27f9550e1380c337553afaad43b886b9c544083cd5a72310e57272d12d1f5af5b4cf581b115a02c35ca6da1c32205bb1b14d9b89e4547b86c6e9897d7e86e8b28eab3157916a0a0b9c619ed92c7afe30c1d330a8dad3fd9954261cb86ad7c76764c61d9d11ffb6634659b56695f4078304984626c3b35a7969ab8a8d2b47c36521186cb09e1c079bdd83c8df5a5b77921eab5ebaa715ca3ad0d4bd3ac71cbb4c50558ef5b4f0ea8147a2b68a41ba07facaa2d333f9eb514bc4cd1eb3a0911b06575680cf18a89b0e3a030fb50bfa705c1ff8cf677e031a3f86aa888fdbe8f336c55c4bb63784f99)
(br 163
(pk 6 20 0x62469bab4d71ae66be9c62716bb28b9a9fc9305c5345f18553a60f68be7b3fa68bdc1a4c3cd915)
(pk 9 35 0x13514921a07b085f2760c0dcc87cf6258efd5d14d5860735639edbb1e622b31b5341a5f26c1515860f1dc2fd1abb766a3106cdb1ce8a31b1aa33a7fb7a89c6649453dbfa1357111e6dd9aa7d0bfcc83476d0ed28dfdad0145a4d96aeb1c7aceb0b122d102677fecdccd371bc313cf0612cf33ae64d63c06ab84f35bd4d4799a737a1e5804f4362b8afb468dee647c30f7e051dff38cd2e6b0d37435d8466349c593efc8806261e9bcbb2c75931bc2f44dbdb2cc1ed3b685a4bdaa3a1ddb078939a6d7b5705a9a05c238d8e01b64a43b897b55a27595c7a0e1ad372f966d905efa1e41724bba62ec81466eb953b27b75c9ad44dda71119ec4452752bbcaccc19bc17158b83d1adaad24a69340c22526d793641a55db07bf83a3696ae59446750752d14eaae4d3d76c3d6386ccc333abc6dea3cc6a3764cd96ec6ce0c35498dbb6dea23293d85d910685c5e9e822d7061f456eda73d869bc1a225403dacd8b89f46196296215230f468ae2b34d2728a93712eed6984937b0c4a47c3cf063fa6d1e3c91a5941b0607b4c27fc06e511b2f6ecd935da6d3d08e0cc1c5c4c165152edab1698b6a6de9243e7b7f0b)))
(br 159
(pk 0 0 0x0)
(br 172
(br 97
(pk 8 26 0x62194bb320b87c3581310291b0a6b5462ab88cea778f8da4e263adb83e864fc75ef9a519bc59b6bbc7ff7e0783bd06bf8f63dd12b67e3322ed342629e5046eff06ce04d871453c0ff53597ab79266705c01a92badcc3a328c4c5fa27904dfdca233fda718e7a1b2294a684d83c22c73a84c2493d959c9c459926cace2595f74bb0bb6cbaa59df46117cc6cf061c5273475ef0f585d71987b1433ef9f84636c4baaf5acdde131a598a5fc1bc1b0a4dcce13511e80435d55f566f5ed04426292888aca7a3e3bf23e4dfbc52c33f82e1a27a8818f584c5f7f566f9b12537fdab1c9aeea80ddd7551ad6a3aeda133fadc36f456e184c467f3c8dab7a08bec1d187b1127413fa0a69226e2ec26332ade435b88c5f29612995)
(br 87
(pk 9 28 0x36c6f61356d99fdeb625978fa08049317cc682dd82ea91f61bbeee0f47d77a32ee441e570052ec9981dac258e6f0f6e23e82dd808b41e9637b685f739983ec46d96ad03dc46fc08c0ab9761b3d3651b6b9041f37a72290c7aeb98c5ac37f1fb867e3beb6697759b2f1a107988c72c78ac4977da6ba69155d840c17715de713bf275bb4e389126e18de53098c769fdd51ab8b660f53d62bcfad38be82aee5290fd294d00ec76702dee27b518e2f1bae132287952445f7f44314ddc6f6eda77f9b41a9a930690f9c39365680c6dfe24fbca6d3837fa24d2d343c1efada0c4d7126b0e5e2d29cd95841ec43d0f4e5b4c46cde03e6ac4ce4b26d7618a9c8a5a226fa599bcf4c5dd77b4eda497548b52dcda390be599604875aae6a1767a1cb68f87ac2622d69c05779116569dce1b3cdd536dfd7422d35efa24c6357099d53316a6bf82d21ab9ae362b89b0d9997871cd1cb7636c0ab7ab99f7a82e10cc43fb4c696671fe8c17bb8c98dd4d1b01e6dbd65aee24f6954a622e9bbf5e8deb34b72934b496d77740cb34def186cac7a2d0bfa6caef6ae5270ff6b3f1fe2783)
(pk 8 22 0x8a139fe5e6271ec517dcea309dccb1369100ec98ff7fd306e86c31c3686066231690a4adcc83758466323d93fd396317f6b469c54b3f86806e5570f8ffad4079a1fe534561548b74d460dd34eafb9919b564ad3fc1935831389a5315663deac8b84ff0fd9c3781ff58b4e78c3e94c5a13898de5388c9f8d368786f68306d02be9df8fdf5b123b936593f62fe99cdb498dabd033894c3371bc9599cd060dd1ea7eff12bb32cd831d5891135656537753f1e90dff5a113fc6db5857998bfb5)))
(pk 6 17 0x521e1f38bae367915e69176bb61e8d18e09bdb5bd1a82b6ebe6ebbb63311a680a531a97cff2a51e50a59c1b77)))))
(pk 9 35 0x275760c1e43e591e96f24ad395ce20f05cba8a0f2c404a7dc37b6cf7112a8a99c7ac1a64da73d98d7707918cc86251f04801c0983b482f738afa0921bf9ee37bc3795e2e11976f8e459949fc7bda12e2a5671287b06dd8c444bdda821b670088d2e54599bc68feba352f855667f60f7c14bcbaeaf1b088446ca9bce30aef8936e5d06d5c462915c4b3578f9798d3ffb85844fedf03c2f89c8837d992be4d435e4ffee35821bf0637acb0d1bc37fbc50de393072ccc17dfc9504f73787d7729a886b10ae4845eed321b061f139eeba1bde092d183da3209c2cb9f475c1a09aed3f8965cae551986412767782cc48667079b121be9e636f92d11c7dc1483da62d36d5ec97b970c70a544ef196f92d19927ff73199e5846760d1897d92d3da25e0e0c116d970fc924bff88cce430a5057b9c669eddb062d624be4868c4a81a3b15277c8f65ad364de817ef378a2f6da1addb023e0e5458a0e8b82e594db2257d1d84fd8824e2f87cf28a5301989abd65d59b7c20bf6d33c9aa2bdc35ffbc67ce1bc0cc51b41502030e5b62788c6f0de87b4b77f1ff9c7f2d3efe5eb1656e7364549cce037ac176adf2093fc5dd573)))))
(br 155
(br 133
(br 99
(br 110
(pk 4 12 0x590598d046dd26a2d9aed99df34b)
(br 137
(pk 4 13 0x1153fb4de5b76cbf2e8edd2b37ccce9643)
(br 94
(pk 0 0 0x0)
(br 134
(pk 5 17 0x1cc32094103c2dde02dcdced31b5d31895c5351161cd19af52cc46f)
(br 122
(pk 8 26 0x1537becd97796d44741e2251bd17c93649e55e025b0ded4ae19b1624af09018772a6262cd76c9a393b12624af4de1bd88ed869f04bb6bb9c4f7d50def5b94757738a7df7be5780dce1b37b0ae5152da89ca032489ec09be13340951fb39cc33780c5f15626cdc6a14e6f4d1ed6c19ed9851bcabeced84b1da4516e0b4e6a269172b4e633117da66ac487865db20ef9c4769f3d9357a6a7412bb9684ad254444aeea824421bf9c2f81b12bf)
(pk 8 28 0x1bc2fdecce21516dfb156f82d142f8cdde21517ad895eaee7785bec1b625bb351fcd30c9afb72b0c7ec49546643da69e04743342ffbcbe1202cccec8a0b69ef99ce87bfb4101b12c299cd4543642df05c5c2cafbf5375b9262ab370f501acb9d7d29a7df18396f9ed6e633650c933537d6c8f5b39d9c278263df34ee375cba2ddbb6f6980dd536f3ce1449b59a049a6431768925913afc18e093ac7777a2b4cce1ea03154fac87807fd8e57d108aa7c4eb25a1c975d55f4b6633c9ed142bf38730bdb174ec4d718e5f6d3353e674d06ef019453eef1545319b79c9ab6d316939f61e6d35078ee1eb6e5b83e1c595f8bfc29bc7db7cfb09729ab4e684e6f0df8539fd607827ab9238cb28b98c077773))))))
(br 112
(pk 6 20 0xf90b491257e2d03f5f82deb434577c799e880ba2430cdceba633a991e6ad9ef37375021b2fdab7757980ccedbd14d77d97655048f792e7)
(br 110
(pk 6 21 0x3dc4609ecd90ba7424befbfd96e58a9a9f64b9a825b11dae93efb64b058cdeb57b120309ffb96bf599fe2d3b3ed89be23142d0b4eb0d666adaf5974c5d2d2839bf11c8653)
(br 124
(pk 8 32 0x1ee4b62f5816e2458701f44028398cd57a272ce98263c748e4b237cb9370181e861f55e556497e572a9c8ee517c821e5f92b579757a12e938a1caed398d6e4305a89fe519f698afee01ea34c98d089c773ab7d79a1ce5d2f78f379ee3f3dfd8741eaf2fc3a10a8c7b996df2c9ac4d3870fc2ea2cde93309c04c1fb2789bf6a24325db87e194f88ffb0fdbe8a6f69cd4f62b86b30c52cb683955a717e6a7d0eb745c47748de2ab3c290718fdddc7dcd3b)
(br 174
(pk 8 29 0x7b9f6c4ff3512fed15892b9edd2ed84936f47dcbc3018d0bd6d588e3d6c286fecc2a689c8e24afc5ff38c424758ca5d157acc23e98591fe2406c98f17ab31fb0d04b6e72fc162af9964d3d92a6671b61ebfba21d62af3dc3c4039460e73aca81147e4c658ce4eb31ab0b1da240f0c94df6a0507efc066ac517d9b2d9460e0f9641c0a512e83dc6257cef58ee3654db2acc077d0172f0e3c352fbeee7414513d104a0701b0cf627955dd5eb94d09a7b242797da4629ae705a7cc71e47a560fe2a087ad11994cbd23954a21281c4f7283fd3619f2b37cdca5305909a7b245f2ffaa07e671bcd884a67b31b0cae5569a58a21f9546f4b3621fb152d9a7b24bf431861233311bdbf)
(pk 8 31 0xe9896180c9f330cafc7b8b8bf5d2198be4f7ed96cef3b3ef7d1437926edf13c125f37e086f6fc506f8a09d301f05be37924933c95da68b8169c37ad98e68dff71bc7643fdb0d469f3ee2e01afc9b8921858dff7b33dd66c36fcce4b5311c3f03f3301b9c325d4b1fbb2dda0a2ec357b6504a1caad3adcff349743bbe9607b0a02fb8695d31a0b950e5569dc444ae3b069f78f31a0fd8b21fb9cc4857d860f298765b0a19c11756c0f0fda9058caa6e699c6f83d864357a096cd9e4d5db1d9c621615ce8a0fc6f6fabd857ada6e530f9c42039a33059ce472a9398927c7e0f614ba07eb26caa5333a5afc379bfb3a27d812cf1aeb4884160325c59a28cdfb8f28e1592e528b3abd3e348cb4fdcf62cc121954379982454bfe9))))))
(br 125
(pk 8 31 0x7556f9a7cf65fb684a74120f6aade6d591e62989a4ba10cd6f8bf37c78d5aee906f21085afb87aafd369c061151d334cea2edd9d62a1d2d2aa2cd3c8ec23669f91f8528b0a2a941951e911ed46cbb1ad7ab9c6a2d5f803f72caf494c730a5fd7859a257aff9400737dd565fa4dd7a395986143c72aa72da2bae799ae764be3595aee12da3b618bfaf256df4fcbe0ef94d74f849a8a9f3d974946a4bd2df0867e59348d57ed3bba03f90e8bf0b2f9c79d66aab1dc75f4954ddde735770ded4fddd01b7c76e61cc6aab7498d12fc3372ca292bfeabea661fb)
(br 122
(pk 7 24 0x6f3697cde078c8f515ab411d825cfdb013b70a0dedf9d0b77c2ffd9cf3f027e52e359a02f9db970f6cc28ca28e9a735dd3173aaf885a77c80f0cc30bb236fb4efb1d8843bedbe53f6acd74b9880d342ca2a657fcc6fd85299cda759)
(br 140
(pk 7 31 0x1bfda76b707a8ca304f5ff73af5a66745c12132fc8662232b86f0efda76a30997fedbb1aa2fee1f25aef739a97c64546d6fc4643109562d2fd74826d2f864577c8a0931b301ed56760f2509a7dbf12dbf379e832131511c782444b3975be032490da6bd312b999cd85)
(br 162
(pk 6 23 0x168f1ae63b656fc9445b5a7612a8d73d4b87ada12234fbde58e76fcd232074b6190988dc4c5aed39099da6369a73)
(br 134
(pk 1 0 0xd7)
(br 158
(pk 7 25 0x7802d739b7ec31e366777bae62092ec16d0988c453d388dec2d46fcec54f60597c460951176ab1ac50092505b52e61b5c2fb133892e6e70f4e69f3fc026a6f024ce861572d84ff69b25de532ab9db402a237909d1df3eae9a4b69152d762453acc05dde8c4f199ab6a692655009ff85)
(br 112
(pk 2 2 0x6ac6f45)
(br 95
(pk 3 2 0x6b860949)
(br 189
(pk 4 8 0x579bcab251b4fbdc1213)
(br 172
(pk 8 29 0x575cf6b73b961f494ab24d77079c4ea82a331008bb7ba28cd3eff8841ab2ff4f0a3324c378930a664558d9a49334d35d0b589a6720935e585b2e1c70a620bf097552e31dcaffaacd73cb9e69854b9c81aee4dda2fc53796273ac3ebfaa39af584c3361378d779313dc8566da013fc11cb6a3bf2710ddc2c0265b94d29f5b9e5ff220b7f5eb5dd2e232a95c027fbaa765f3dc13f2025e409222d6ad053e2119bffbe19b695663441a425fd2569a7c167b5dc46271bdee5d248c327c2cb7c8d3be048096fcb204aa9d505ab6983dff02f7cda8a5f690c55889fe278047334bf3d)
(pk 8 28 0x1be1de05218b4169f961bc0c09a2fe812ff3b691bf0f3111c79ae778ed84d5b4cdff4b85496c94eaa39a8d545561be0a8e584d15bf1affdd93fc961edf0dfcf894ecdadf094bd79eb4d35850f41986f1e39a4446b743e99a8844084fdfb56c33fcaaf8c3213153da7c6a470a5b9b766baa9716b94057c92406d5bbbb7827b707ed2e97d45ff35cd92b7d7e08cd42782819695dd55d02484bdf8dfd1bc542ecb23176dc22d436f2185965bff9a4b11d9b68112eadcd46f9a9f96da36cb7913d2b26b0bab2596f14d4ba134fb12fb0c078cd6396dfd649880a5538cbe577657d61962b914f928a806d5860155cb9aea211dff7))))))))))))
(br 159
(br 99
(br 133
(pk 9 37 0xaf1555cb292889d597aee11d77e700f08f05cc4f5172af43d57d618be8f2573cdfb26f5475c34f27f9a0f3a3ae228bb241ebb86a1ce7192697dbff6753cabdd52d94528fc199f06bd82e00999de2af38be4e73bd61f8bf14e73d639b2f33b94746661b2fdba8f51e7394be1f8b3a641fbdf37dfcf62bf5c94df6ff69ce271d70d6d9f6428741668ccf6793edfd4082ffd8ccf6493c9696c2fc12ea29bf391fc0f2eb6afa2191d5f343af6d3778bebf3ec4d58f471c8cc44f3ce0f415d737e7f438bff33ee59a8572539ac89794ba39c169b7c667b3515f6864171d7f57a2fe582dfb399e52deea8eb2f58f453e51bb8031e256512f90c5a9f2385f39fccdf9dacc9504b6dea8a7551d0e829e43d442b2b4b69a7c4544176ed86b219199eceb599bf2fc6cd57af9b9fa46991d2c3a1fb2e8cd645dac996dfd1dd7e8275acdf3749bf9707b822f9eb21cd20a499c428f74fd874347eaa77556611cf72e4fa516bbc1f88574df8ccd4f25b4562699cdf7db)
(pk 8 36 0x1a3fb4caf0d46e14eb199edb44dc280dd432573fa7cd843cebf156f21b414347501586db4775ce97a0d9a7f1e9265a5c779d690681b33d8e506bf47aadcef8d860f6d3c81afa4934a5cae3d9a7f6ec43ee1a79b5e471a8eaaf9b5abb8ae3d97c8f4a7603f2521b7697442fb4a5dce574d55cfc00577d6b48963c173b6ec4708bf95ba711bdcc477456fc9fb982e8e4d4eb5e88b0c7a7792bf768ec471e273f87fc2954ba6a1a328a0ff9d2c55b0b5a6d623bb4d2edd88fdb08e569d09ced2cc45a7f820437263d6923f9dbb69c69b305c776fc5a37efe27d214fcbf4b822df87a8b47a4725b996cfd69a0a687fbe349bfdb0dad20f11c66b48f3a367eb4e3d7b8ee734117da7f60fc0ffb35e9))
(br 79
(pk 8 32 0x7ca24d10fd97ccf2d7a6a19451b0ed563d2194d3f2bb9dca1f97755b997c88406a6e5f889d7c61a0f3f847ec2fcd2495dce19728ab1f9ef852990fbc2fefab42af682eb1c74ea9f0d4fc9f8f6f8edf6e75f44e5f87d1545cc5b617fe0ab2bb3bfe792e80cfedd9a8ed527511dae77544e1f455f472b34b8b4bf51ed8352987d17686b9bdc0cebe6aaf459a9fafa9735dbb2fd47a447)
(br 136
(pk 7 24 0x17c77b7eade2fe3c409fe0f1767586c7e2ff0c6fe8b94ebb4bb888467cae435194c3f3a6d479db1f9779c7295c7e9707ffc2fe148f4a39f486dcdcadda3cebb57ac319a5cd2bb8d234bbda77267e80486ff95df27489739ec363f11928b5067e0ffdcf72bcd)
(br 137
(pk 9 39 0x7fd876631bda3364accbf967911ce67f3576d3f7fd3e21caf2987d5dc1e5545694bcb76c6ac08c745cb2017cdca3bda3ccfc4fffac0b2144ea36ca499b7bb2f3388cbb2d44b27f4f95cf6555480432e5369db4e6fb4e7f22733ae90efec0cb6b7a9d60f33cb3c8045daf4e67f74bb69fad9e8693b19c536d355e9cca3f92fcd227a89d9e8d27c86f6804d45da2b24f4fe9f11ce675d20a6d4f4aadd975cb3f07a6b9b667965913c86f588ef94fda73ffdf393f623b8e777cb6d3176cb65f9fc4739a7d175f1ced2258d5a51e731088fb4db2e3985cd93fb255e39c650ed3be4fe53fb08ba92ffe7da3dde5773d13b74a7e3687a722389e31ce73f0080cae226d197ac3daf1ccae1e21618d68832b2693a975dee98a45ed8036fa595dfed45ce8b87d1b198eb7da57a0f624ce4364cb619aacdb514172253e5b779fdd2ed88e73d7c9fb1ad)
(br 122
(pk 0 0 0x0)
(br 140
(pk 5 19 0x1af97e4347acd2c468a8398b3a8b766ada1bc2bdd2e1f41)
(pk 9 40 0xca686f9a42127569b45faffb0db0fbf6ad3a36dfd66033edae6ad7ec49ec3a92679610b103f90a6abfecda1cb6a93d843ee03248f8a3bdd52a369cb67962507411d9ed3e03248ccbeea37e5bdc1eade828ed667f2dab809e30eb6bda4c592f9249ec798bafe6796bbbd7f6b3ef0f19fdb507ec026a792d9d4f6623b4a8a33f3ebe349e84d6fbae9f511996d52753db1203d7c3a58071ea2924be7dfb98cd4ba57251d9690c25fdbe4feef2da2d1530f79f20fb55e223cd7758e9f0e9f362ec97adce4dad28a9989d5bed2dba4326a1c32751154b9ce5f24b822f4e53e4375cbada3e7bfb06399caa3a2196e846653ef12d9a2ebee51e9fc0febe9f73afe3c0e416f256db5685af6690b6bd5217fdc638695d2799e5bd649fb59a2989295c865341e5c1b2a937696dbd75f599d6a337d29afafc773bdecf22c947e73acfea33c9d4506b7cd7eb7a28c8bf6a0c9d8fdff01ad2fb728e4a63375db504685923ba5cfe728fd46199add9a97ec292f4830bb5ee4a23579b28bbe67b7dad8bcf5f15c1dd7cdabd5a636faca8dff9a794b674535138d7c6c19c2a59547aa357cd7cc175dc19fbe96ec3d8f0f8ed05cd3f)))))))
(br 163
(br 95
(pk 9 32 0x591ffd979a8aa96d66df4b3febe3d5691f85452ac0f07b2f6bedf1dbec547e03c7f854f86ad997d6f1649e3a44f6df9f5459a22687e106f5f8f03d57cbadf1dbedf21ad5aa8b6c255f381f152dcc2189e9ae616e6868dc3b9dd503e2b0cfd3489c44c5eebdefcd7c8f0fe6adc52df77e3b2ad852ac5d890f7558bcd7a1ba67e98becd3d7c74def39f7893ef94559d9ab31d9a44d73c28fcaa09ee6218a4d6be732a8f5891fb463d2c732aeb7bc1f886ab7cbaa7d9cdafb7d85e759a89546662968bdb1842ce19af976c768f7313cd93ad66276ad85113f4c4e4d2e080fa20cc93ac9fdba4e6079377dcc4fb27353f9656f8eb0cd775896b0761b21e15bef94d167944efb30aadfaf8fd04c2a1daf96c6df67d91416f89cbd9a3bf3a8935ac9ba696bf0efd240ccf7f2f0cb22797bca31c5e888d4b1b5e64959bf47c89d67ab398e8a463a8bd627baa7eab97bf619f49e9875a3bb0b5f019be8662df8b357510d453ac75f6f9b5f97)
(br 112
(pk 7 38 0x3d6b535d27b76caa5fabd97882edeedabc1ecbcdbc2875d6a39341e7587a954bf4fc38c298ed90c73db1a0e54b54301e87ca28cd1d7497e5551cf6daeaa3dca16ef36339dab9ba4937bc4ae29349e51fe863b7e2de48fb592d16c875f269a975db14b7df6c90d1a868879d5a553b8a8ec74e174c6f8daee9f03f0a6f96bb60084237ef5f1bf3b156b4b2adee3d)
(br 137
(pk 6 20 0xec4730e3d6cfe4ac41fbd7c2275d535fdf30d7eb33efdc3eedcd6d2520ea76d229256553ad663bcb81baf969f7d2ed9861aab06b5b31c23ee9f224d27a6fc5)
(pk 9 34 0x9c24cda895cc463ed41ddebe8b4bab3453539c3a6cd4667577aeeede1408e35faefdceb32e97e9b810d95007174d296f8473b17e35bbe8ab5cdd7a5d439886bb6292d9ef0a9f110ebc2ed450d6f944be7289e959343b3d79db75a72b74cbd6c97a6f562425eb955bcf6efda6d612bdaea6d4f8a4025413e6afc8e4fa89d8aaa2572485b347524892d7ce211af4feca31e047019f5dcead43bb3d7c31daeaafab32e8aa52331d6f98573d12fc455a73cdf70767c2dc2aee3f55c16f290b5a79eec4bbc752c95cd36a69a7b10eb55586a22e36ba2a3a64b569d5fee2ff69fc273b72868773e43559db8a08b4e36336d0d153fa7fdd8be6bb9dbe707fbd155f85b3ed331c28bfdf30a0ed854ad7faf8bf7ba7c16f6cbe23f63f193eeeba0a7db4c51474bf5dc349ffb35f3b568eeb36fbb696a32e2da13b622bf7cdf61fd172d0a556b32fcaf9af99a8ecbe2adf32ecc2c78f7efd35dd44755a967a39dee559d53ebbacc522a3b2fb0c86df0d7db4861f7956d7d66af1f9545b133d9376935aa7df341452df0a6b4b739a57751e9))))
(br 112
(pk 2 1 0x522d)
(br 110
(pk 5 21 0x18d16a1316d39f46b471aeed5bc3377372a964d25f8fc56b7e6b3d4534ca8eedf76c47)
(br 137
(pk 7 20 0xded2138ea4696ad3f94965ca2387a5a8a1eaacd62ac6863b6cd275169d6e6eb3c301ab4b2165139eba6595bca14b13a6c70de31292393e34b32cdd26f2cf7c1e5fb69fd148ddb36e7)
(br 116
(pk 5 20 0x44ab7e8ab0fdc5071d295f4d5cef9a5a3c2f951bceb34da2b5a216fbed8662e9)
(br 121
(pk 9 29 0x7540dd157393046a5a775d03abd7e27b6fb1dfa3f445a92b15e1cfe627296843ae9fe8e5216cb0bf1b6e3509e0759445b1cc70c7579a889de520175c5d95ca96e2bcb3f97e1734b26b73141c5dd982d5f8a21d02bf47e9febc2a46347b29256359601f442d07b2f87738d351a99806055f4924f5352a07919fc57299b850754b55652715f446366a5d0bf07c38ff471761f5d700c5469e44671359ab38b8b2b022a16949815177b50b5e458ed5375cb64c9b2c19cd3600c4e2ece8a42d6b85035d503513587e7b621386a6c5c8bdf4de00a0160eef0788cd118538a4d48e4d8a2bcb15c0cef63b416948ef0ee292762594aa449d66ded05cdb6677bf9148c0b80e6d1498b9e88c45bd50ab7ea88b70a3fc14758795bb12916a1c451e7f0a5c60bb0abd368d26eeec2aaa139b239b6fa2ac4577b608ca4475f46db4477c5b11188aedfb003153fa0fd59a8a37854fec5be417ed665d1bad)
(pk 8 30 0x7587b506cf7df9376a7c26c92cebc2d3a69cdeade175ab11fd66331d6d1bc34c45d8844f7aedb9baaf4c6bbb2ab0dbefb2fcb28a310d8ab2ce98b24a63d21bde3a7f3bde599b9eb3af42327bec77e9cc9ebe65e9566f45c21352ed7d56cd0d58145ceaab01afd869f0425237fdb7c36b1dbefb14f6c5b1e13b4ddb36c35866656378a44ebeabd1eb32d0debf157ca0c72d6c8ebe6fb6f953edbe9ad335e7)))))))))))))
(br 102
(br 119
(br 140
(br 146
(pk 9 39 0x2a21da00cfb124ad39d2cec702d455c6ca75aa59c682b10ac5cdafe00fc6c23d5182e0c9fc4a3a8c6322a964addbfea91d62a8cfed3b122e19b4f4211892a5ed35ac705cead3b50fd050b709d11bae30afc6661d72bbb27f9a9adbb69cb61783f68058a7cfe195ba2e0ba0a3d38e08a33199964d3dbb7558a8e14f4ca99a0a813930ac778a60cb4219619a2ebe6bf84c18f36a3d3a5509cd4d3c6ed8ed6be02856d59547ac23ba3c8e457f15712872d8aa6a82a3619f75ce35782e8b85e44112d5d0eb8bc5ce0555a62c09c600e6ab5f7f4114728caadea69e00758ed950552feb6b12eb8e4d5ca9ac53558674170acfb7675d751e2b8fa05e1c3936429ac55ba52da58d0cc0b8d0bcaaf145cb2b69c60f0ad2c71a2e0b888568f4b0be084cde7306d1a755d1e379fd847e954a875c65d35f71f28245c8e1bb514dafe71ac705dbb07eae9f27d8339864b32c7fd1dee35e709)
(br 156
(pk 8 29 0x718f71a310f224c6390691cb2804e6d41e6c60942ed1c61c8dfb128141176a448e39e0cea92ebfec0b8d2b6f566da4a8a4636c145552dc4c3ee8538c45056782c95160ef823b8d0528f3cccd367803171aaf61b696dd70fd6e493fc5e57599ef40983238363cc4cf7dbaab3b374511ecf0fcae73d1b159873cc8ee0bab5be8b053ed6505562b3828788a45d58d07889656d414758f20d0a943573c47699429dc4b1e2bd1895ac829051795552eb9fea3b6509801d84ead38a7e88c4a1e1f998fd13b9856543aa8e46daa14332a5711353b)
(br 171
(br 167
(pk 5 16 0x15db43ff1169ce429934159217983097fcfe6bd7c92c2df)
(br 164
(pk 7 18 0xccd70d069e635e7a8fee3157f28571be9e74f11824eb7c649b92ca7f8fe11e787849893334f96c125551ce5a6cf1e61fae81e07dcb9c12e628513083079c53e96c1b5c239e2c848820b22b96790b09c619aa866fe747f59e011988e56908d049ae321d67ed)
(br 184
(pk 6 24 0x2cd96cb8375cc6495bb0ceb4cd5428d72ac9045ae2611b9092665a6d731ae320645501d520b09964e9acd77f57d253196c688cf17f57be3)
(pk 9 37 0xa803866725500842a094281a66a32adb8cd54e7f8b457a38eb042b8da362542bde6a630ae34aadbc4f5116addfc82028fe3589b1c2ed41875633e1767a0dc26d1695cff2ca335410147a09ed10a74190d7190467f181f9216b988c35f9674d71e84827c646b0c262d1e88eb7519fcd7397c6c938c16e21cacd97aa80738dd5e716ec60a07a8d2986e41dd7cd7f9c3f84aca179ae0b5bb4c7aa14a167c464fd1f8831d7cd725acb08f57a6a78b7a92f6b0858d7b912f5f61551af99b69dc24daa7cea594142671d32083d3f466d19e18b4e81ea32a9263ba1cd75c957c673c18322f7ae22be54a69f5498c3f3123275326c57273169e2d72e5c5051ae9f0828ab1106745eac21a1e0d349789d39ed0d35edc23867e30d71a723124283529e2c233e70a85ea20dfd0e7188f3c02e8c6b87568f4d861f883610ac95428eee71d704cca155c626bdc9057f1ae5a3115daf89002c76951af5f5498c1ad403f68a64140ba3d306e9999d05afbc41ebcec5722d6247761c18c65851f5f96dea35fc1b53125a357f35c7a1209a8505b8ce85e15f069671bc441e791))))
(br 181
(pk 9 32 0x1108c741c3bbef503ab7ecc67375c2274946b0ea485e118d05acd4494726369dd7620c849428a8655c1d6b04929989433509a83a4466cf75f06142ef88c163bacc66c1864137a57189d960eb1b908c11f06eb824c1cb6ad72233a0b96d9e9931acf30d31f88277dbae6b11d8ab4b67263d0d1f6d67f96783a142aad190665945adb8633aba15118cc74d5fc2a66f9479acc67f5496d3e0945d8bc400e194b7c611666ef8d403acdd01cc629fae449cc2f2f4684e78e0c027f815f54869a96d42a7c322a993015f35d9ba2e7d8bce63d05ce4ba2306efed1b492196b0d62f18cc5faabe3cde221dae3d812df5f37ee44fa773ac35c95adbea84b32cdfdbf67335f317f2ee4afa253ea54c66aef0490619857ec464a7628e8a3cfe04b5438d54a2ccb319ac3412cb35c0244a8acaf4d5a4b6f1e9af7c59230e83f13ad39fe872559bbfe7f6fa4dcb61a161ff3e6254871d94494132cc48327dff513105aa1252b9ff2a23ad0475688cd7fb5e9ac6ba27f9be9566253324988d7b72e88378b066a7fa141175b1a31db82ff6492b8ccfe3b19e7)
(br 163
(pk 5 19 0x3f519c4897d80aeebb209ce5ae737badc683f623305c54d4ba3b)
(br 184
(pk 5 17 0x92a15a8ccdfa146b2a5754273cb3a6fe0c1b7d0fca84eca2d7c2488576adce67f)
(pk 9 33 0x1ae776e6183d3b2a5ada91e4660c42b77ce5e96955070ed0a4f39d43f62589d2d9834a58ed92b8d73ab76af7f4772dfd8fbe7d7c7db595101cd5ad470816fb0f1d4c3e71f64a543ad709b24186aff054cce9541769cc61345ffe1fed4418b4c6c184cae0f11c3984ebb6df5f3a1588eaf45c66dad3aa5472df767dad87717a3dd73acfb71a8cc6358d666760982675a9f694aec1d0a4438cd7a15458546630742f4fb5ac75f5444769c3f1ca8edd9fea32d93ec6719295c88cdaf9ab06db9e198762a0b0ee852534f16bed89118776ae4aa441ecf7f0cf872509883a15ff0ad18d6b6c29f356d1a2a10d1f6d77fd83615f59e1ad3c3aae8b917896ed4fec4abc3f59b6fb8c19d2491ed5afbecd3c41a2eb3090cc08377b5cd494ecd3cfe2708343e7874251741c871a2bfb913eebcc30f0ef6b061d62b3960d1288c2639c96ea80e767c6ae10e876582c1e8b85eff96ccc8f23a1c4f9d0e91ae54611cb08c85470830f6496c2a261ddd8475093371dafa63076f48e1d332b85a2f25a141373b7a82d4705d52877f055ac682a7995fdc8fc1945844e17b243f3554756848d775910eeddf)))))))
(br 139
(br 156
(br 152
(pk 9 28 0x478fe199d5a334aa9358967c025b0bd9225825ba7e283c4179d32678d90a71c38f4e9e45c66346ba2f9e7f99ece5bb04597520be51e0ba36480287678799e3e28e2e1a4a9f2ca4472c345df1171acf2d856629f24da71cbbe8e2a8a706b3d4775cea7faa55bd6e43fd608a9cf7f4e59214e827ff8833b78a1273d888314e99f3e2b61caeefc920f618a73a9fe8a93077fe81e8724f3cea3a8ac94a1d25158a97f61c1e43db9d48bad9fe43cf93f8635856539be9306a5fb2a2b425b49a1cb622a93fa3fb2aafa0a3c49ebe6be7fb0cee6be926bf4615e841607dacd0842fd20d12cce354a8f38b2b1cf64a039978bc1e8ad4a3411659f4719c04eaad1acaaa45bd1c6673e7ef8e4e735c35a59980e0b4c2f1be1f7d03ce46fb5905a9cf0ade2a30f547a75bc3854e073ec1be8ccb60f01b657891288eedf789ad6f86569d14492639e82ef73888771af9e1ed4ef2dcabc50519964e9eeb97a9705471e635b5c3d6a5bbae3cce319bc56c4a6b963ff79c762cd)
(br 124
(pk 8 30 0x19e2aad1c9fe757fd7db3250ae357d4385ed5c569cb3823b8177204c9fbf352e57bd70773adb0cbc9d5e582b156ccf1f19e269a82871dd8c0858cd4022a8229d509d5e84d0ed38ef061c88e483975cf957253a69e828298c3b662b912d9e23454227617b24673e0d15df2084c592a5498ce87d92e622e7a6888cf9c198aa25cdd54e62f14d73a1dac006f4ae55e29a67ad801c9f4e34b51518a37a0bd7aa202ffc13fb864f82d449378a5a6d42d38cfdf1326e0c2a762caa41669e498a8ae26ad3a4121c68f9836fa5fb)
(br 166
(pk 8 26 0x34a1378bae7a7b6805a725f7ab88964c34575144ae0b51a554bc5b73c2b051285e7a45c91fd519c615c3a5ef947831b6333bd2a1c4aaead1d59edbdbf7d15f2f416318c66d66dd36e998577da735a595cd3e78f360c021eb7079878d65769d46bc26c1adcf4f5c9b65ba0ac7a31d2bdd760ce44928f0d2983dbf61668cb6c95ca298da72dd47a64c026b4b58e3cd6fce088d087b9d2d72be9b66cb441a222609abdaa08739215c691e0b342336783f7c6bb41325b5b709294ae0e5243c75b5a781e395b869b66aeab696c549f4d3fc499)
(br 180
(pk 8 29 0x55feb4e49a3d5ad7cb275b4674a1f43945a9ce54bd51eb8263a6a351f27d6219d295cee188fada08a36be743eb70ccf3579abb36ca6d9508bccfe709a8f140eeac4ca7ccd170099d334fded999ed3c51abb9cb2a957a2eb1faabe9156e0a4125c917bab156be271a8fb5866dac62593229c9f67c11e60bf6ef8263acf0f0ee3d3e097346d7c17a569c3eeb99caeb71997541e1336ce9e3592f7cdb45ce9e0fcf0e769d536d2c1e7477f628fec75d725152b8ab0e966a351323e255b1ac0071f05f2cee154f9287f7c1533f5f4ad31dd470be2e19cc0084ce95266cbd4733b7cc6822e55dcc5722bff76e410999c772643a49b537c747c6acf45058cd051daccc6b6fd)
(pk 8 31 0x15ecd5e0b19bfa757385ec5175ba1cb62b6ce1ccdacaead33bb25b01adc223a1ec4c317875b6e71ac5635857f624e48ee5405b1a3875a70b8ade75a8d480f67047f95a29ab70caa8a51663318ebe768c73b569d050eb7251f0bd4a67c396e909d53eda820134f78a8e556484cd55e17c502f05e0ba3128ea096f46993b30ec15de0f0ae3e263309de26799c536e49b5ad882ee31259ed7c025741445473573abcb369edab7416485ef10fb1826764149443be73)))))
(br 152
(br 106
(pk 8 23 0x758e608a70bd493253c7052c4dd747673c64197120b527f650662832fe5999ed3c7c822f22f9215d6d46761360a0ed716d05d63f997c5c68959d6575d26d4b769f08b8d35c645a10f8f53ea6ed419cf1ae1a5ec57655249513e354bad3fb2875eca67068bcd710a50fe6bab4d3b32f4d20cffb4c3469e1b6958bcf4f3ebad2c17a489344ce10c78942c8a4a418cf20cba338838bb5ef9119e450e9ad3a7c49c55371d60525519a8ecc4fe461ab5a2cb5a7cfd31619fceb11caad377ec9059500305ab1ae46758952608e2e758d1af3e7f20a798d6ba5b9d66b95175246d9064f88d1e961789ea23ac1b1711d64ce32b6dcce38d2defe8f8206c5ceb2ca442a23865ddffb0a8711ab6158a06e78faafaa492629a0d4d085549aa2d1883ef)
(br 101
(pk 9 35 0x2a0fa9f068375f87518a7106667f9ae0d8a0d7f3fa6239008b42b67be305f88007f113a89c6a30ca0e48c93fdbef00e8afa0395109c6a319e19be3f955b33c8c410d8adf3a0d7135f0eb0fc47c3d3b15a178683907ef9fc2153eef2e801e1cc5e22337c555aced7c2a33049361fd8338734f579ae23121493388e855fca20b0bc7c76d46a9e36f0e016f8cca87d21d5483e01cd962bea30f8645d5b0d72ad4463a77bfb4e51a1c873501475ff9e0e939be7a2368309d1741b1c0bc3c74468a3b93caf33fbc75899e154535457e1c684fe3fd6a8da758e2782a1e4e1f484ad312cab1d14fe95f8ccf066b657c69bbeb44611e18e8fef5c42d3bc03a2be95f748513b6f24ae9b79d8469f4dbf3dd435ddf9fc3c74af3d80e6783c873d0b3c43a87f78eb890e2dc10ff0e3e3f8c96e3e90589049c0b2320b41fd83e45e09aab4768cd32f0a76edbe5d0690fd9ae37fed3608418673cd7d5aea23083c335f3a3fba7143b9f0d7d942f65e214fb530cd4742f198ecd70ecfa2987be7df3727d6417d6d11171b01c1f451069f10acdc538586659c167b391)
(pk 9 35 0x570b2408af0b6de5d0ca0b5f02f7ceb648b2df5335f69d18712e1a29e20b7d950179f1e67d6986595169da617856bc0c6fa8c3bbf4521c2dd767865a712e1ab8d7058b42f3fa2b24e4db7af586758eb2f2bffc3a2a924b412b8abf451f7d6e3a7af17db56a04ad2a5943d4db266e20d6546c08cc9c981e2f6be3f9db4d473adf207a49a67adbd1e2bd13f57bdf3434248a704b323420be88f403f651570b3f7868a3a1025383d23473eeb496ebba87a1a3acbc06a257f10b2d70d1d1ea64d05bf9e2cf3df7de3e1a60b0acac51d9c44f3f492222de7a8d9795c59fb515986b38922ca0cd9ca9c4188e750e9c8a76e032dab49277f34b3cf5e82ca87c8b912b516bc2a321147c16759220c8dd11874a83c1995758ba235e2b8bc9c4daf22e4d0b75865ff411d6ce34fd58a3046ab7ec1a452a22c305987e33e29be40fd7d5a8f51107dec415897662382c0af88c3249883078ae782b7ab31cb6536cfd0c974766b8ebbc34cc20dc53e10704fec91eb5)))
(br 162
(br 166
(br 143
(pk 7 18 0x2bcb6a3438ef0f232bae42145b0895439fe75b708a1dd0b12f15ceaceb14626341b1716c718061c7c233a964d3dded59d7ce5b9fe27a88695b525507c4c47b40b119d0347d5a156f2d9652dd1573a54b)
(pk 9 28 0x5b8bac55e3b1645e8b8ad1a136d0e52b4cae30faf7a61cb36a8f062e95d5b04ad35672fe31438ce97bf094351741393addf722eb6abd0e41b736c347e88af491dd5a0b5645bb48562722c9890beb4ba23be9a756892c4eb1539761df24c184da77a698ab6eb061311988ba92ebc3889455a82d7d1734f2eaf43cc8b6f3acaefe1e0897fcc492b945cfe725d4f55ebbe89d67569b57ce078ff7f4176e5ba3b099467417a8fa752dc74ff01500e3fc076d1510e1e2a75cac74afa0a0388d49a72038cf5ca3089feda55154389f423680a1c32b6339afa03c381b0e3e0b06898a9050eff2dcebb1da2df4e753b1d3921c720661edcd7117428b946798ce820243951f36e5d29b564fb5a6224f5c0b3b0502c4435e2bf0e46d6619ab13591178a812b9d6d7cdb2ddae9ead5c386b91ba875b1d3be3047123cc53f5cbe925c67c6227645e894667c3b4e571a43bfc8f16e35b744402571e9d61c646dd56844235281a47b6e8c9b3e1d44b74db3fc72f13aa8c7c47899af681f22e7b0e8f511e67f7fd6f04683113ad070669d6e8235f06eb86446b9253a47))
(br 161
(pk 7 32 0x3128ac73c62304b32c857431769c935bbae552bb7674f3f883be5a7eb6b0ca202d959e34743c40423b8d882eff0bac50eea0553ac5fed3898c5bd402ad41a31b2e186adc77102ad3a975ff73a596d0e1795a17c1189df4a06bbf3fd6e0baf482d7be74f3109e4b5c25873ab76059684cff51b0c63f217b9c83)
(pk 9 27 0x498ecc47f46b67a0e63ced39c63a29bfb5246a36ecb71960c23eb97494767f220084d01d1e156fa13e775cba3a5bd1928557f61c75bb5192de9fa5bbae32678023280ea3338eead6ed3edf252ead87f3900addd725a26f88eeab6976a10c36b515bb4eeb91620f1a6f86bdf38cfed3a8c8b25b41e3adda8974a2324ac198cb06815b76b6f9759e75a5a7c88eea8410c384d463b2336f0f04ce85eb58e916235d116d2b06d7044470b1eb0d5aae2b494691e7686b44adae445f7d2aabdadb46bae97bd5df1d05eef398786cbff5b6e05ed7727fea10055cff9ad3e9cece491ac924f55719edd5ac459516be579605602fd3f9fd4af91e4c919be5d1d11f07040b623c34f8e9f0e82d3b5f2230c4ed94726d9c646c70c93f5224bf8edb74ce5d75dac9430db79b6826b912987d49ba7cb2a2277c9fd11676b1327f92dbb06575425a3116c756e61b9c05527551bfe8f07a89fdd70a8d1b63a1a7f45d66f72081c4a2ee30bc1b5a35c3a5826764a4483)))
(br 96
(pk 0 0 0x0)
(br 172
(pk 7 28 0x306051524c9a953e1f1af04539542682efa0eb90adc9ac02ad4158e753f552636b82666571e87b349a4c9a78327c7a7635a6a083d9e839089f6b1eeca6793f15056ca751095c7a26494aa2b9535414d60ef429d3e2648a9a0f2eb656bb072c6b71b5f222a48bbf5bbae33109d4fe673551b4e554d41db292629c8c9f0070a667e20f8d)
(br 164
(br 174
(pk 7 18 0x411187c05568cce72209e7b067f98694b653815f51c15ab86853d4adc662517b3c26483099c1cd07aa24c88e320bc943ce73f8e42b0788d9e3d6b39d9e49ab43e96198a1c83c1b14395b2573)
(pk 9 31 0x3560873c20ee426a95185ec97c6459f39ca98dbb7f1b694e73b2e8951735c120878d30c17bf9ad01dfd54865df804ce1f0e36cd75a29c0f1501a503dfa2567dc8193d1f511fd50bfed585fce6318c95c41a4e29abb0734178942cb2ad4f9acff60dae10915ce63250f85e3b65e9f07a097468959c9a750adbb2760e58012e73c544e8b8e4765d1cf9f0405208ab24c63b6ed52941e34b6c185c0dcf1ae69186ace5527f4a0066f65472b8653e17b760c87c02271fce5476ecba9f764ae5339e0ad8962f33129060f85c0b8166843f9e0f0076e84c467526451e680c7255268f876d60f02f3d87165d91e6eeb56551cc14171398c2a0cc3a8c68e71a63cbc1f6b9d44b3e0160c6bb0c1e5357678150f05f34361c53adc7a4da38947cfd20b869f2b81f8709c2f6b5539d4164a57e721d3ec6678f7ea0fb0c560095f064712864aecbcea2d07b3d3ec1cb1fc4c1ac2e4707a0896699d7a491c8f314e134b2e918a39377a954165e5705c02270a8d35c467567906324ba1a49adaa5830bd4620c9ac6dda7c9a94674d2300b040b2c88396131f5178831f264883fc509c7a3e0f1a1d63724940f2373))
(pk 7 22 0x2d8da474b39f24a9a244867de57aca8c4a1fb328968d48316c631f07c4d5c1f6b1fcaa7c683e0fb5b06d74b05a2c1b24266f41bfd19889fe0db91504ccb571e9de69d2f38574b1a2e46abca359264b2bb2e71ebf9b524151988acb9c8e3c4fe59319325c8d1e8a8548e7503e355cbb6e0ee476b9b4dbdfdae684a4dec9ad6c4f231fc1fda2373)))))))
(br 143
(br 152
(pk 9 39 0x960cce95251196c6bfa69f8abd0e165ba69aca0172be2058ab5e01d15f4077f4ff518f1ae49bd564a975779c444e341049b66b8ef1546ddb7c76c23ea5544b66a8ec158a9f16da74f89e4913a89283d15ae11ffbc408d6b4059dbc61cc48a2634ca87d51a1d173547786d60bd2a758a8bbbdbb62ae4384f3df61aedf209a9c9fecf2b9442c83fd69d0e5b30d0e264115bbe731495de3523116b476123562fb22410596c94c59e13119ad1954752bce41518770f51cea3a618a079ff3938a542078a5588fab5fbc8a54bfe98fe6b5151b763a6aa0c788af139db8989695c4cf568a92918c413bad84ab5738165b36dcdd54e8f3521dbeef35dcdca3523c72c6b87ce4382cc5fca94afa9be464b1661c464b9e017b56b7502f9cb2fae12205826feb747ba11e65191889d7ee684514d9069d68b8b57aefdbb6796d34aa8f2b42c8a4e0f352a28abc07118d4d7046a3e8d97515d0387e6b2da71d454ec1f4469f435ef4541e70eb54b7e0a074b7d4343f1561b54e745091179a1a2a97f65f)
(br 160
(pk 9 30 0x1663dced30fe8cd0d06df6d2656c425948713059aa7c6a9a3e7f26417599aa2d698853e532b9641a3e1327f6e181f9f6b06b985f3a1ced434898cb6873be693e3e73416b8d5053ed930ca9ce2aad750163f96dfd739ae1db501e68d57569d3e3a2ffd89fc3412bdbf345a17dac4feff39ced71a9d02dd4876c95a54cc2f8ff343e3e83a97d1ff62640b1a3647d1d3936d2327df659412995c6ae04ea125e98636f2fa6b5617d26d40514e4079f31a09b7a561f42b26413354e27a7db477bc6a9bce4ffd88c9a3375084c3feaa4e653354eaa384831bc73e0924ce2fe8cc3441aa7570fa1f2da6b5e58156b1d13282a94f9d416450e0d5c887b7578ffbeef2241319ddb4bda215dd65b0c263ab5399f6d7342a9321df62a964621c993ab7661b5279342708590d4398c3e6a83342bde9f1afce73998ea7409fab2bc8cd6de1f356b90182e53a26aecdc990eee7c23c6516bb807099c3269f76e6b9683eb9e59f613ff)
(br 175
(pk 0 0 0x0)
(br 164
(pk 9 31 0x22251ae1d2d47b4c2f3f91439c6e62802d69602fef5a3a8c2f15610ad0e8b8cc89fe7c2f8b33e1fb4e822a1361439ff9c112a7169d0e09c306bdeae28f0fd90a016984c550fbb20b0b8c4a5b92c54b1a1fd8a5751b76755b87d69dae1a824482b15aee7642842b087d121597a85ea3c7ab04292674f3fb76a3610fb5084d5a74d067215a1ce3cf0a9185a2aaa15c3a1e49e7b984586754b73b76cf0d25a55b16423447705b4ca6c2ffb0c593a4c8fe82c3133f185f1d11fd8723fc1457d8f81281caecf61b4c4c82caacbc3427b4fea1c16fa856a6eaf0083c7fcf7c6451a0243cfee6079183ee74a28efe6a9cc347705bdbb355288f08e2a32cc985cd5a118f2c87c46f8dd400c1112aadcb60f2cabd65e1fb0d1e2fb3c2f0dda6acb22072ffc87ca32dbd4d5f38b38611e987e4c94630a28da6e330fdbb51d860d75955fd2d9fe6151c88a39adbb2aa8d9efe5f739d4acd)
(pk 8 23 0x3ac48f05bfa80e573f9d4b65489869288c8f3575a54a21d224adaef049cf0cd0b47f9d496682c3e8d5a36edac966adc35893f8896e9ad0769c176788d3e6268c3b872c6effe0902c9a09963ea03b0c2f678f9865f1b61326d8d8739d862a47d4b09b659fd464b2fa1d72eb0ff0e042a842c23a673415b74d63644c3658e3c96871f20397cdd848acd1a7569c1767b9e2e0ebff16ceb0e3549911825458605e130dacc082e5cd36e8f8230f38b3cae1f21c6b4e9f6d0fa5faf)))))
(br 164
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 146
(br 156
(pk 8 23 0xee0cb68751d6eda00738d3e2dd184d15a70561123b4dffb34787e4fa9f61bfed580dd22d3a7d24ce4ca898c2a265a8d5c65b9c714260ac6b1fee7b87a5838e7dce4a011529dd965ea60d2cc7b2ac7229b2d30fdd76ca391b2c6011326651a0a7c3c60ccd04d3cc32a033fcaa71c14262cd4cc6a333a89ac0dd0b479d3ce30aebe9645a71b2cfb9da9b7905a9457c3e6b45018661fee7589142e0471f6a391acf9efafaa584ae6307a8c10b09b4d47249b5f0b7391e2905284cb3604662bc117d868f27d84db19ebe3f4f43133e7073d76a222b55fdce9e743d6bf05105264d947a8d142f36cd6450b914e5b4e9ec32a546820101bfa6a899112b9d147152822176a01acfdc1d395e85e824afaaa4f1baa82a1def84a8d)
(br 180
(br 169
(pk 8 24 0x4c823b561a57caa7f1b6d6173c4174484cef51ae68967a966c3828d585d34c36c8f5dd6aeb46cb11d6fd6be7383f2a78f7f189694704c36d9bd708fefebaeccdcd4e9e05eb4b3c331412261870cd5efe9fc3f59b12c8530e0a7f70a080d15f5b95d288f51b0d280c7995db49e28ee9d502bf9fa0142e2d77e683072fefa79d3ddf89c8bb2c22e62926f7ad7d1eddb02944cb933566ac94141320285cc4aead3adb4ff66359ad5017ad36d3d584239327eb0c7f633e2ccd666ba05aeaab894ae311fa08e4ccd374f37ac9b8442e23e2be53500eeaf4256e5ea2be12bd5547420524fae15e8e5575f68173e2a4e5762b0275daa264e85d69e0308edbc5b0e61cbd4602f677df7)
(pk 9 26 0x130f426d4eb2ea0a51cd32f2bc11ac78b7df93fbb17c9f9617c2f1a8f93218e684f086282b5617f550705cdb1348fb4ba498963f663a351315c269b143c7368e1e085d90aa91aff4e9e552db760298dd92512aba0a1cae9d99a1e7463a2b8984ca5c1fe9e2b9afbf389f6ab1cf11f2b92c990e87fdcb1d6c7f4574f1aeec1f8709959848b1cf5520f612bb76264ad17c253e17022267597899a33de0a7ba28d43d742641f6b042658c7f624ba6227008ee0369dbb411d0074617fdd5c7f639b4725a8d04471e66b3526e119ac720a0b319ab9d663347a532f0b8a3960f41417dd8cbe0ed087102238f584c98335a65b20a50fc995682c1751ab82f87dacf82661c7a6ab0acc83b4d60ba7cd574742649a2fab87d3fee0d06d7089e046d9a453a0fa68e8755c66455d0eaa4e45d9bbce4d829472eb1875a70f268e82e337f21c29d767c57a36ec1d73c5822d95c72ebb4e23abc1f875f))
(br 198
(pk 7 22 0x82b0734d54724d5a272ca8a316ad5fe4cb0660cd769260282f21d5c4ec198c51aa08784c99db87d3e08eae5426c161b5f4f878ebdaa8c3d174a417dc27dd82ed5915ee2fb215bb519261f049553e7bb68a9325b9fa55d7c490f2dc669f0f83caa0978cd4175d2ddfc44e3)
(br 159
(pk 7 21 0x1051fd04bf5e574f8eb264af224d7182e132c19c517199fcced594d3e23bb7f609fd5a6769c3f112497472b331b560b9c68ba7d1464758eb264473fb2f58e74f1d6b29d7d59c68b82e9f6a25e7)
(br 210
(pk 7 20 0x797495468addbb2d5a2e82abcfe0cacb054b611133d45392905d7c214e66d8265830f0661ed060f30f69e5d1a0ca700a32b39eb4db3a1833a1e6a39453196cfe5d7e915e32295cd505a7256496defab03caea2e3175d734739db706a96f613a13c1b4e719fd0e5b4fa0a4af73ad5e8b91)
(br 220
(pk 8 27 0x759128731c53334ebda73115d6c0f7f1473a26eca2e390c4a9b6d7f5609b8dbb15cea07e49156adf2ad3faa4cc89313a73089322bc145c64170612d1aca9d3126932732d8c9fea938d868adda0a1d54227ff703037b5e499a0cb15f43c9aaae84f19b671b76d58320515eb8225561afa6369bfaa97cbae0b90429c8928447e393a79980fdd3d52ebb15114e49bb27a78e4890182ebe9e600e242d6d8c63ce69d69f060cc2ae9e39226da7a9e9e3cd34b68745c0f3c18f4ea255e45dfedc3a7b9325575c19914dc18746439d58b3c19503dc6b75d1d5d087abaa369c7fad251320287e8bfc6e7)
(br 174
(br 166
(pk 8 25 0xe4d7db2adc6318edcae422f8eb88ec5a9a0c267402adf08d74ea3f26271baeffb12c27580c2f649afb2dd8475751d17b734f613c675bea6b40735765046428866588eef9339122f95d2420815b284cc7832b9b7d6939d7643c3a7a1d6475b28d78c180a3d0ff7229506437a9d4ad17c1abc1eba7397528683a26325129d3c65d14e4b47b134f18dd6c9264d9482deaf00e96178070675db2730f84c336a318fc7a2ca95a76ec32f72d875d608fb29322bab)
(pk 9 26 0xd7ce929c84c69cebc6179c63575baedd9eec199bae412387c067f69c5711c263219ede1fa09fccdbd44133ebb9c3e5d019a78547f14450cabb8cbd69d0406ff864ce0b2648260c8b5057659f1a84ca9d95b79261f018990fe89d74fb59b2a2a0b6f0fc77eeba590e0cd43cd944ca3dbb354b38d8c7f9836ab0d29d0bcecd7b1026111a8cc687061338cc187b139f0844be1f6eda7319d410104b8308e32a9115650f62dbcfe7328e0c85d9511cd663005832ac50667d88d9426c5a9d05444acce812b8a74aa7c7e8c9396600e1d2652c2ec5edbdafb258814331a9531eec8f24cc63cfb2df1494d554bfec44cbba36848dd06eb09d7381fb7b3373b218c78fe32726264d3d660b1dd655f5b7b33773b2512112b28bce7d50992b92663616becbcff1e8333ee6e126c4c60f0667c263d616ae30641e63158b94731a2832e35db7))
(pk 9 28 0x60d6e827f4f56243d4a71974799a78335a621b35e4e57932132050fc015126263618b8ba78ca6e7f3c7ab1e60dd35f0c84cd63ddbcd396f306162f68c3feacb5ff22d1c3f4111ca9867e82dff35865a0c6a4c98324fb8930e4928396e594e3319fecceb0d3c65e31b7b79741360e8e5a238997baa94706746166b0f92bfcfd058b5470cca73f957f5a74f8269fddbdcc1bdd54d460ccc332a3282960a99ebe0d9d3c1b6534c6a8c966d3dee542baf9a9097a34f6caae7f0180a5e9c802dbcf35c887121aeca19d1d74593198a72adea7f0f864c1a28983345d9307afbdc595a98f2f5054538cf0696a219264265ee1389b8d88ba60db2833af9c82e2f8f3610645318db2bde3c7718cb25411125a6197f06698c70626599e857c6e9321688dd24d1f099859249987e506604d074400e6ca722428be3d612501668b3195e84c5a0cebe198eedbd0704fe564d0566c339b08be2ca5a4b83026c541a7faa34c55396209b8dee1afab342df9006c982ed3c593aa622d5bad398c61c1c135a5bfe60dd4e30d4f311568b494a0c178a1101fb934c55aba4d2f8667a4d2653e1609805c18f4550150493449665f132c3890f3a3b25d39966bd3d4485224034a2658338cb2a28e63f017e3))))))))
(br 152
(br 163
(pk 8 25 0x67d19145ca20574229d01ce2ec9260784e0f6b40730f387da9543ab567c10bbdf6e0eb35da9169a3c2b7d48e4af9d81ea367bf86787f34ceb338ac75bf79fe0a31679d39c759e554399f04fe95f7f4ea334d39186880af8ce27f4b2ca0a552d8ecf92be08657f08723ea052d0e0ffbb24efd8847613164e5e11d45ab35a08baebe733d63a1ca333ef126f716f0723a8775ce345eec95187e7c62fa8e5177f117414e6615d2a4ebbc1f63b4ef70b7c57ce72076b1022787d2dde8285bc1ea331fe8d00c2daa43d7584fe3a7136c934fb9cd59cacc3e3123ab8391a81d9eeb8d70514ea95b924471d96cfe9f4077b95ddfb2546499ee216797ca872d3b9cb7e848352572e952553e1125bce53d492b7417f2a4ae9f6b90e51a34f83fdc9a3ffb)
(pk 9 33 0x6f08e4461056d91539e5475de6f179aecf0a9bc4defb70ccbb3f5449b5215c938d63a7cc4eb0f73952932eb5045a8d06fc3a32a55c412afe07b885d3a87f10a86a0836a7ec378a83d661bff13e778f311cba1b9e7f0593ed93a901dc5a99fbb78becae28b5829a3a1f47c3087847221598bfe1f6a4387c5f54a09d5373c0ae69980a1bfe303dfc87829c46a34ba43a4d46f15b0e945756e5b199fc1e1b2c74850c2f1b53fdb910d309d2bbec214729a2a761a844d61c4e35e7266e1a726e836b1aebd4c3e6e35bf41a470ea4447379b7ffc3bd5f07d645a3a9f0e8fa1139e8beea4a90fadda7de2239d56c3acf8283aae91169c9bc4ae9f7fc3c163b3de280ed95d4161cbe197c3ab4235c0719bc4ae79f501cbe17e2e7db108d48d59f14e2b8faea0b2c20ad63b9d4fd0acb6cf378be80e6a5d1d16aa4a8945ad388175cb66774190e43e1b24c503b4eb70fcd59799c1664ab8b4ef159b78d719aecb177ec3c7da5238d7ce11d2d47fe359d9bee11c3a1d23f39fc1eef24c9273928f83fe2752d877ddf63b09))
(br 156
(br 124
(pk 8 22 0x762a0bdcb29635a72ab0c47fe41b90ecfaccd62a01479ff5314e028cda77b84ed3c6d97c44c6750e13875ef1446691ec4274a1d6b14c6bf74560cae540c44bfa19927037fcd6d585fbebea6254fdb9cc1909d0ea5438ae0d8a13a537ae0c443ac660c04bef3cda21d00e7c54eca3a0a1ccf9f1dad8558313945ff1518c543972a66b2d8be06c928d42019ac8b9da86b144acff71cf063a25e0cae0b98c1e1a17928cc444ec947cf93e764ffd8d5e77fc5ca9951f8d475923b111f)
(br 166
(pk 8 25 0x1ab0c731e0f0cc9d524fac23517b4c6d8ac4ab25cab854be3acb12f386a5b4ac41598bf44ab706e9b689ffa09d5cd06c2358776495cc3ccff77a08ae665941e683014aa22d38578bd7368cf3cebec2a5acce54d5de57516d1d2dd473dce510bff624c7a810acb76d8a80cd64701ed72c033bf3cea1e7b495d08cc8afd5f73c5f7079e9cb63626d9b23bbeaf73534188b9b85641fe9d648ae9eb6e07d7b4e8b8c4630fa6305b5eff60a6c60f3a727dc38751444bec393a3ce2f816c608c4abdc62d4721df4e31158ef87511cb4d1ffd2380f591c9a7ae55ee783)
(pk 8 24 0x12de22fb4cec54f8559fee7543866da01183239514cf905e0deeef1561b4e73ffcc1a8913393ed66a7419e0c3e631ad3fef1e34ccdeeb70f9d504d50e71e78c6a3619c6010787d6e8ba1dff03cabdfeca341318e43eb713a2e69eaf59cb0cc9714979e5937528c38d52a61fb9eec9354fafea5627ffddce1f3acbc727311c7ebdca8b32726166322a50aa893eb6407e7b542a1c8f8562c383e7e8be29c4f7fdf505a887d0a92c569ffa19f4672714d519c7d43ab914726ae2a1f7f4d5821ac5137769d438cc567c3a1dcffb128e72ba7e29b4661f7dbde89162be7dc1079d96114848b44477dbf47ecf93ea57c16877f49708d22bfe820f2ba7c667fca9552d856c350aed9f3b)))
(pk 9 34 0x5f318461c2a66ffb6b084a5468956c6b967306bf86b4b34b726b68d7052865d4259f1f0655c3bc8f34499f0910e3a47064b4f8a85ae33c175daba2738ebae121db923da78b45116f460d42a934f75c5f15622bd0e10269e0765e5d6b9fd2a0b6dec33fc95b6dc5d7f6b15e8b8d3dae7fa1c9489d4badac63117d0ed383b50c15c8ee2d5f4326ac5f24dae3bc190e2e8d38c13ee0c98ceadd8767cddfb928ec547e17424022a8725365845a9206bfbb5ae8687d0088ecf3193f047c37ae9c5b6eeb9fd176ca28123abb025ba80e756ec2bc3ae8c768204d7feb3c5ad3a08d40e6dae4c63b6e8bbae259d5715d75b45d2bb38c63f15dfc640f2a5aca8baff08e5bb7a9fdd7870fc755e725bbfada23a3dee2a3b1d612e87e0b3fcae6729c94221aeb81e9f4578b8f32fba715ea457da5d0e5fcce511f985280f57f723da7849ee69dbb549d03d7462549419822eb18bafec90cebac207c398cf4fef2dcbb7292412dca7002748847a10a71975c31add8ed08b41a2e41dd8ef6ae08480f83a716f04a2727669e1c8245ca758eba078fcaf5bfbe0c2584c38fcdfb45)))))))))
(br 127
(br 146
(br 156
(pk 8 35 0xf4e91cce5577a8e1ae93937fcaef97ba0a49a2e0bbc5b4da7dce5b7f58319adc1e1d07cd96d83d3b0a1c461762fbbcce5ebba7268743355f27eae584a6e7045b46af0d5eb9361b1e30eddb50e788de70866ffe0597c8fc24708bbe329ade3c5dbe41e4703c8d3d4e30bf66278752b562d0bd248f21a1d52ff85e2d33d18238391f17cf4b6feb6b9cda8c1ec1b0a1e8989ce3f02c0b218374b667299b66c5a1793eb9955f57816777c8ada834276ac23a1b0c345ad53d44317966925519be5466211f9c43739dc3f3ae2b41474a8ff96c8766a32ca31ab6d5e822af71aed73)
(br 180
(pk 9 34 0xe86c58e6c2403872695f09ee44c3ca8243953bb2de60455aa0af32ce6de755633a24d36ad8766e708bdcd412d3b561f7cbbc8e27269aba5a74161a25f299b23529ffcb2357f233430fcff866470145585db45061e07e56cc8294e2a27cf396e8e52fb09182b5381268596c743fbfe1e70e637ae9f707e9af711c163a11dff6a3e3debdd70fcdb3640af8c412fe10db63e357ba8c1fd26c2f90ec2c37fd560fcd82c0e3cff873acdd2af00382e5d363ea200705d3e53366705a8effb9c511fee85f0ff89536e3369cfd416a1dc08b2b672a30c30b589393579c9b38db6506c0cd0feaf36dbc4f110fb0516e6c3c35a2d51892eaa437a79ac092a8f0e233fe1da9f70d84f52824a872a10f052a157f51619c42a00e7183e8d8480a35dad38e86a8799fcdd78ccb69acd2086ecdb5347c8e136a417af05ed4ae334f88c370e6c8fe74d485b0e2721be453bfa672980a54e989e5417dab94469aba21fdcfa9b7c9eeba4313c4e9adaa3ff1eed4e98661bdcde9caf69e09a7417d4aa29caea3bfe9ba79f5a941ba1128fa9f6d34ec3354e8a0cdbf71aa4c4f1f559e836831e7f1d1b23e962363)
(br 174
(pk 9 25 0x19fa82402c19ff2ec7e75b560fc7e3c33479d6ae6e093111b94fae12996e86c19f50f239459c2fe9c1f1f275ab8f31c491e1f88d8141151b059b6178189a76586da8acc1f1e75a085e55d78471833b1e96030f88d3412e25f4db26db8e87cc43b8933b57d700fefc489df52a9d6031b578ef1f9fc9af1adc3e3a75d0cc181c7ae82edf53af734f26bac54ba1f755661a9d69c6aeb8f9f55d1a73629c2f2ec5d3575a196646078485d816f9fabae0908eeb0f88f5608e2249db9443c1bab3126ebaf019b796f75ca617819cb79d7b95f4e2a29bdb8f9d7ff8718c8cdcaf1649541eebbdc2f0fbf833a5ea5ba37417ce9c73d41f78cf71b1982f2edd64d3510a75ebc46ab3d01f1bff83d6e5b3a83f2ecd8f08effb5446625305b4e6cb066701a5b1854935107874655e96411f7b944860378afa02a591edbebc6de134f0dc1c36966907c92560787ebe8f5ff090cbd58ce9c0389e9eafe9122304eacb72ad44e304b25e30f1aac7affb56eb73)
(pk 9 26 0x1a9754dc924487d07316de230187b461f8bad3119a8e546f198d2ce611e6cab17dab4e0146d8c4e1b3d2e86ce64669f4c2f858ab69bb2232e9cca8d4460b279055cc6dc8221ae8e54696f11db780cdb41d7262c9c4836922b38c049527fc0b24f51e631c9a72e8e4dbf975ee622741254f538c1ba9247ede20bb297677bb2f9365440c3f34c3bd78ac158e4061fcb0e486e61bb736f3f98c5cb7625173b2af38a64dbb24b4fdec94f5354770acf19c6d42f9ab06a9500e0280d2cc566e248ac2c3ceb1c60f42f8f70c6834791c7d0536c27560ca2069f19983620478f36670cfba2fb0b4e7198465a82488e3d6c9b17cfe9f415842c3d3123d0dc7ae7d23a7d84062ffb85d8f447617294d57d6e55698be1b54fd5a718f127f230626dee2b961ca080c627065f28e7a2ecd699834df90cda0c8f1902c9e24e88930f42b9ba71a882d66a52680d1ea9620fd890298633a68ae58783d414aec2197b92bdbdcc54e88716511c722cbd0b519b06c2d3dba5a0a71a0fce778e6c7ab))))
(br 136
(br 156
(br 194
(pk 6 18 0x24f3227ae74e029295fca749a7357b440585e7a8624b109e976729b09f23b1769b2c963f3e4e9cc964a9f3ce8f)
(br 112
(pk 8 23 0x45dbe028932c80295f1732e5339849e342a94df9f2fa26156f926bea5b244e137c8cc9acbbdd4727d7882e205dd253627b2f0db52aa092f9e1550c7cb27ee4dd21854e5dd0fbdc683fcbb425f4e732556eeeabc266b9f0e6fadcd45336466d0d7d50508534180a1f7bac77641e2325679d3065cabc8c7245cb634af0f16f837fd2636d6f3d48bb4f09fdc8ba506f4245d6e37be11a1c87f133bfec259515941a839e3a0d4167afaf70e52ed3fe69c393c30a99c9d52d524a876a5c8a7ff10d833d75443af14c9e4a2513db236f08d4b6ce56688317039f5288dd82252357cd138724db1f6f7743e6a0b937a12d)
(br 91
(pk 6 22 0x2f89fb75ca0bc7e40fa62fb35ef052833a706da2f648db0c76f940e2d21b561971b65d9e058be0b8bca0d83177be4bb3af49b72eeacd0736d5eef)
(br 161
(pk 8 19 0x4fbfe2da7defb4a177c34d5978870537436972db541250e99959e7abca3beb719e86af176efda6191e3c14e476dbd16816e92550a81d97804d6a4029fa17354a23f0dbffce33c6bb4aa3a86f74f8f16d1b6749c168b887b7b943a051a7da6a9f5b9db3dff36f729ac11a2ca886acc16e51da09aa3ac94a728e43426d3955ee9f279b45d894378617e7b95a6253b3ea765c6a250baddff2d3d)
(pk 9 31 0x7fc9a41432eda68f0bb728eed355338d52d13c6f06435f550a072566ccb9933bbf364d57fc95f4f517ed7b24c419ba8939f65dcdc377a2a48f9a875e99c86132a4b49aa93cebd57c4ea2620b26cbac805df42347a4aa12a564beb65039b7f7893ff02d0c42bf7a3f5cad508d9cc6bdcdc752f86074bbc8c6191a7d26a4f43d10acbca01e083caf5eee89eb375bb9baa12561a2d5e99cc52e5f0da7a9f7febd0e62a36ed9e3a9a971f94d8416d9f2e1a235c84682c1d7893cc92eea61b12bd833eb2e6ca146eaf8ea1ad510d86236d85dd986d7a3958e4197f90c54525de977cb087e5f0f3538f0bcce150f35b38cd509bdc8f2373756f67947992dd28b6c13a41ecf6d2bd4d94dff752885f2e6d3a2f8abe17a1d99e8af11dd52488c5f77b0b68667ea75413ebff0a8df3743c79f553311860f6bf06fa944be1214ec7a094d8552fd306ffb08fc832e679a1e9123b34f115799ddd1dc67218fc74fea86ad7cd29b0be4b5a81a47e7)))))
(br 160
(br 113
(br 161
(pk 7 22 0x1e228986956db6828bb7d6cfef8c5a136a8a71afd41a8d6ddb95cb261986db72bbc052c8fa164d3d0be22f80a136c89e3543b8659a31affcdf6d9f26869d541813b6c682fa29777912554dd1fd419c46402e94684d350475be61bf865375ff361d26fc4f1a7caa3adf4bedd)
(pk 9 26 0x37e343f06ab83504ae1960cf1a7c364f85c45b7432b4f53c6572c92d483f392ed03b122a71193eb4c9f495e9a773bf5e0cc72db5eea74cc9830f4e726d1fef95c17b2610a10cdf229ea55438cc56bcf312f5c1e9f0519ba572b26993150caebc171e6136d4b7f884ba719f783482788d19d7f6475199d06db9be7fde211fa784f34e93d312f48b26cf1ebbbf2f6888ebcc32c8b2343747e8f911c15cdc92b9f10c97a2678c145dbee7dbc8288caf360287d4f53ccdbc1a6832cadba82718f3788ce463a48e0aeb954f409653d6bca7cc839a2af24c9432970cac4623b42cb4ebfbc43a8835d296bcd3df017b2114d2a86d3cebc92574fe9c3ce8879cf506f480a0cf7eec9761ca093f44e90fca0b29f488b4eebb6e95e2ed4440a5d0cdbc0a57ef950fc8465426c053cd66e2ce9879966fa57cf8447e61a5dcca4827fca853a2856ddc83feffa82ddbc4b7278f780dc4f8fc9f52ed04b619b77f0e87faf06ede3be22f46adccc19ebfc7a4179f36e7982f0df8c21fd488a6eab90697619b6fe70395b1aeb8cf695efab6f7b5))
(pk 9 30 0x4b7e1efbb227d3a61f7cb1a17542a42cb72baa449ff866ad784f7e9aa4df545dd91d77a0a7dd75b89693355053fe27f0b63475dd22873b2121fa375e07840943918c3774747736dde6a4ad2c888d9dceff81fe7a23337e592194c83abd44441f845376e9c4263fcf57c601b52fbb4217e9b9d904e98af6b2de11dbc1b17f6fb7085046bd1778c09579e308521a2477ff501b4ce984c32fb06d35492b4121ef83f0289a3f2ca7d42912ef1f07e028065ed7e9a0be4363e437fc68dba3a3f4f575ddfb408c1206274482e9aabe2ec1ba1d96f015f23e5fdbe2304bb42eff6f1aed3bc35863e7d7ae4708372433f8d01925dfd31e2d0e4d300a74f45c7216f2be9c39007742da35d23cc17d87be3e23c7dc605fb42e7c8b2178b46bf82f828573942f0dd17c0d922edb52de44b93f8172df891cc8d31ba11b6053c606efc62312df53b51730a530a3743e617f09cda10376afa889e2d1e3c4cb3990cc25abae001c66fe1f354f5f10699c5f019851e6d1f33c1d726fcb13c838efe3d12d589513f9d0db4b78bb37e0e71bae82914997))
(br 166
(br 112
(pk 9 35 0x3c50d891d5f563b3d97aa9bb248dd2c80cfeb9389242ecc1bfe8f3a46e8f50e67f91b4236c42a5bc7883d2e7f58e8bedeba24b8cc4f5c1ba13b6f13d7d1760f10fe5121e6d062e6dde307193b4198cf1b3c13be36c1edf138243971a64d1708578a1d63913073a122fe235da97f18bada2cedd1b6c1ede7f416f929503fb2189a847a6713cf1ae4d3c92bebf5f2dead952cb21cedaf0764a92baff18832374d3d4ddb43cdab74e345cb9b73d3caf7f24ac75f5beeb16ca227366709e5906e4821204f2872b6c6336c909e133afab967add184d8a612be9be3f1e9bfcc90794a656b9f702c481277168d933d79071689e1c648d95c1bae659e6afdff997b544f28308f1938713c7751adcfd106f7207167dd6399c59876d86dfc6db52a21b08b4646d9891b65da24a6506af2be3fe4019b3a6482ece55e36ec77e8830fafa7f25e587e29e276f0a80c418b253439aa966716abdb619026e48f1ed10649e6276f2fadbceb33e4e98d)
(br 113
(pk 9 25 0x5c823365f2caf5ca87416ca0c84e1a470c470780a6c1b4422f18728f2e9d6e729d1fac3fa782fe9d72162882c466a925815eb994113d784eafda5d9815304e362e7c82cfd1131717d83278c49d20b5edaecb7d650d0849d36045f3ac430b5b8898b87fa7fa86cd0a69f0dee6aaf5174a5f59249147e56459363fdfa7d4c0381b57595b87e44342c94a15dbf5fda10582cabbe9f5e0b64bbd7d2bd243fe64711b3ccdf3afe0eba977a56d6f9049468573644a6b713ca84e2d04ebd3cceaeb4117cb29ff19baada69e68353741c5bf236f5c3aafbd9362d1c965af38c2af71a7c94d4494eb5368f1a50e93a2e25758e3be1b6984f86c4af5979aa570649e341a77a8d284cfe0d279a9fea0c1a5b5192b02133549836df0c8eb6cba7f05941bfeef6dd25c27b54678b5a20c8d38d8b8cc9ca8977e72d109fff058dc11f)
(br 110
(br 164
(pk 8 24 0x5022fb4d813032c8bede699c8f33acc0e9c96e31298dee035d00f3c3e0657d0a2e01f644854c98e43e631e66c8b9992c8cbe9d376cf1138c664b361a05bfcd3c1da02769f2341fb967e248b8da483645a65d38b020b3ad92b91c917f9fa780919cb20e4b45dfad3625b7b6a1c88064604a0fb285f1f5caca3acdb22e358165ea50611be87d3cfa6c6d8f8b3f2c4ae4fabe34967bf8fea92c95)
(pk 9 31 0x3fb4959e82eba0a72c483ec5a73a79f3639053e43e8f33b6cc4dbc3e1685cdcaff3890e4a0c69e5dae88f1f824b3ae3e3a1ba1a7f5d9e5796f0da64f68d264c3763864b1dd76796c165702712e65074e3a231d76247c73e2d061e3530506e92b6a5bfa10cec6cf3cc391d70071215f4f4c9ba137ee545db4732c3c82fc6492c71d223af041f45db68280997a7fe90704a1ad3be33fc7cbac282b02967207e3479a3c16fa7b3cd065ba596c71138c961e87dbd1775dc43a05a850fc326d9fe3e890c65998c6591d4f56796538c1eb97c6711e623c6a0a05fc9fe820f38f6f06a24665d24bf9b434726d9b63d2cb2a2e0f4b79c6eba0a4919bc60871eb97fcc4e8888c8f2fb099cdf83c61fce25f1877ae492245ad40d3bd90d5b6549609f2dcafd6dec32243d5ff058ce1fa3d85da158e22ec938598bbf8bb07cb40fb91a795351a799925d6073e887f72b8d9813a0bb1d32682b9925311a0e5bc6963bc6415fc1bd9079e9e3cd4483998c3e292f8dda103))
(pk 9 25 0xb19ebdde06cb40d86ef3fb25722ec67d39ae11e2ced3b0df55c865521f356269e592c9e189b18e0d2d724bdbc6a4f2e42c3549a08852598ed3cc226227b94266de1674d30d3e5a66c241b3e2c49fc44d9d65c8d72be4d51d717177bc205ca5ba80ef11d09abcd43e8d81806543a68be10db9321d5e5eb5364a6eb2ef2a3dc545dbe6a41e6a3af0f06466a391d5ba1d04052dca854228738cc6df1ddbc6dfc2af18ed0d78aadce31df112adda669bffc60dbf855a75e50634af5eb25de57fcf321b0dd7d11fc1bf21624be62e57bfec31d778dfafe6566e535c925f2e52bc2c6dc5c866ff6840c4398cd92a0868362e1232f1a751f2381a625882545fa2a0f77e7506b7e1cdff91989236fe3f93eb7d651866db7bbceb3ab9545d7221fdfab9c213867ff516a3ac5d3b833931f8111f83f0336f1a75bea6c75c5c1fef8c3a86bcaf7260b7110df51c991c23965af17446e5ef08fa67105ed8f))))
(br 174
(pk 8 28 0x9e27832e478fadc45a76ec5d9aa4bcb1cc24dbc397325c7df2b73facce8135ebd6241f2391e6641178e7ce7b8fc3fc1fe54fd0ab720ad9aaaf69dee133d0e99f3ef704be35796f0c2dc115e7c12499fdee34c32f87382461fe5d6e05efe6767b25073d5987aeb3e50c21cbbc67ca24d3919a754886475e2c96efe471535e9f8f3e79c41f97323c3a81d2ce42def8c7982c3f57bfa4be9c21919eaf496ce23b0c449c732187e94731c8867396126c7c82f1d4752ea3f3cab33acf4e651d3625ce7c9b009264484e736709f09875e39fd4af220919)
(br 106
(pk 6 27 0x7ca1dcc3e9e33a98cba6d3e7109bdc55f4f38c7495f183df939834bb3e59ce6ee33e42cbafec21f9ef1e10a398088c12334b)
(br 186
(pk 8 30 0x6b06d39b0e575bb0c9a782129eb8af43f156124c7adcae0ba8d89250d0bda6532bcaaf4ce2ec1b57edd15f4c132ab73d0d93dd3882661b5bc36aff715c86323f56c1905d462b9b298fdbb12df2e75fc2b8ccf47274f16c8d843f7503f9b15af1dc30ab547fd39872e5124a5c658303236759b2337fc21b2eb3d059cbe24848771b62fcb9bf0d91c3f35586ff90c5daf483a5c5daf153960809974908edb04ef4157e8d97e3c7e86cf7e83b097c92ce728be591fa862387fa70bf4483a9818ae17c78d74688dbb394078925f061765f3c3cd4183497a9aa21b8a8531983319c5294c1e6ba3f00cecb)
(pk 8 35 0x1b60b9fd02174eb77b85bc93596ec6cb63205e3c0bd988d4601ae94482ade79fd1c95066732be36e6e81f6b787cb64e00a5f512e63993cb6178c03acd5e69cccd3cf564c1117adeaf57377baf44738ce62cbf9d3cdf8e4ae0bbdc4717eb7b4f474b50a0b6edf1a8ce64d92f9e10e8c792e4e230e4a8e7047f5b06db65d41989b99ffd870e6b3a2874afe241279e68314e0bbe3300eb1c4e8745c72f913751f9e3e6dede4139bbf0cfdd28a22fc3a57d01dd9014e23bf3d39cf84c87f71195d46718d8fddbc389e9ccaea35b15e7a470d85c371e96f8c36571f0aa525aea0fd3c876323c5f09)))))))
(br 134
(pk 9 32 0x11e5f490bc17118d99d856e1ad40dde90cced501cb27a06e924fd0bc860b610fc5f31af1460b33b088d6e1a17b5579dc17c390d89889e83eb78f6a5905e892e51b5d38cc2b050d46cbe0267ac2ffa5cafb739199bcb28283e365b1907f2437cf8a88cec05da5c2eff8d1f2dadd7419025f197c95b7bbdfc5786552dda8525397b88ceb150f4dff6111505dd967becfe5d77adc36086f960a89572599e877976a358233127ed9235a2966f0c96a7525ecdc75179bd04b2b33c682bbceb22710befe5d04878ef0de7a1f8247d6e7f3ad05e70187b8907df6e6184d46df67f4f84c127d8de5f31079c85f196ed9e4baeb1221f380d429ce888addde758aa0ed1ccda1314e1921926093ac1622623e6aef5bb1808e58d5e92572ef5b84fc49e205439fc876a9897c06410db51f73b3c442673257b83c83)
(br 96
(pk 7 30 0xd9d059641e6caf4924343bfefea8515549fc8337ff667537511196c66af5737490bda669dbf34e1e51ff9465aa1648748e630ea58bb7cb69fe179d6eca0afe83da757906248c8a935865f02c41bf8df883679702f99d043c6ffb0f8178969cd560c322aa15de2b11e8645c2c75b57ab759b51662b5316f347e7d8bfce03)
(br 159
(pk 6 24 0x12b19b6dae603615140edeae700b4e4360f7ce72387bf65ce1896772e034d9ea5dd61d9ce3dde6fb698d833890df62b9a73b5)
(br 139
(br 156
(pk 8 32 0x124f40f09e54acef90e7551bfa4afbcf37e895427971d8ebc4102864ab3778bba3bed37cb39220efcb172344dcc965173c26f8584edbc5af12567bfb1e59227f95c40b0ce6dd8b31e54a551026fd084603b7ab2f75c760124de2131d25e8db52c7c5369c3e0f10e3dde49f90e77222f73460f298f5a92ccc54ef87c26c369cd474aa9aef158968766086d5be7a412dba12b89e492524c76dd8e9a84c7c6b1e0fe183eaa24cd0e59ca6a37c8cd452c77bd0beb993e1f0f6a592d5b6f4b43df7f5f26af169d666fed112a8cd351ec3e7)
(br 118
(pk 5 11 0x966d844f5e4b671640da7350d8fcd6deef)
(br 91
(pk 6 19 0x1fa0b60cc3cad5ef9abec3e6ae6ecb9a64083e72b38936a0f9151c67d30bd3e4189bbec4bbd8655a257b7e8233f3964a6b3)
(br 172
(pk 7 24 0x4cdbbc871e39b187b86278eeb30f4f100a44bab336efc4f51e5698f83fa72999d84590b624264a631f2aa7ab4e6d974663c7896de1bc307dfc3bf1312350584ce6ccb83c0639b515)
(pk 9 29 0x2bd2efe8bc789ee51699da62a57858b37a5306fc8374e6ac2afb37d243b6fa5af2dfe4e50364ab3befe4faefdfd3895caaeba08b3a7138d3d0347a22976deeb844f32ebfe481a5923826ecbd05f5102ebacc225cb0ee77dff1a47952b272fd5293748100a0d36796f44a19cbcffaf5f5826fa4d667a417dabddf92a3cb22bee6f440a185cfa27d827a1f4ff08bfa8cae49b77bf471f67a02a2116309e31a51fed58c9b6e8377aa3c02bd77547618592e1a263e37e887a63dbd85a71b79e9d51e3bfb75d6e53c48418c6476a11247030d6e5661ea5e6f8926e3ec818f31834eda6e66192a0b06cf0998da7152e82676b310611cd8cc8f7f0194c16c267da0f5fc0d6191cb320546dd8d98c263e0fc13384ee6c25307d93dcf7c6c260b06cd678ccaa08e49f93b6138c383d0d49bacdbc3e49bff1e6d028672980aeeb069f0c8ccaa7582c76d34307e69b7c7b0e88bacf00d67fbdf3a95c4187dcc463f9dacc661eed037e50f34c651c19f7a70f4cf8f75a53e41f73f13ba41d398c2611c0a4475756d79c4a157f13a89bfdfb4e030f07a3e8280cbaaf625e2a3ef)))))
(br 143
(br 160
(pk 9 28 0x208d3a8ebbdb782e22335782c3f0ad7a0d1b1ae67531bfaeb82e331109c560d5506b511936ddded3a7c7658346627779fdce22b71d710372e686b4e7f01b12a244b6f5e8ebbca7b4af06b9a5d7b1e110d238275149bb0cd913db7925ca44abdd54785ae5deb7649aa78b99ce471f308df23527109bb21a2394c7f8f06dffbf5bb561ab1e3e0ac3e6d939849e5bdcb4e11e71ab9a158fd64018d1fd64b723af5a7354f88d8613388fe2b870891649eb973cd515bb4e73ede3bf6085515ea08a2af97a928fd4afdbc6b1e1b1f36e952b28181fd799e03904871ab72ba7d86236a8e659c1f6abef12018fa8d270ef786db22d0b120dabcdb5e93ea7c4e81f0f6f1f7bd68cb1fcf90fe1f381adb625ce8f728a7438fa380713ea882e7f95ddefb1ae9c3315e195504d930c7d6374974dcb243f2b026a8a93c13ce96dbeef73add0e22ea5f)
(pk 9 37 0x3f85f12cb36fba3c69fe2cedd36e482d8906a582dabb9972e7fa2525db63e753e47f349a2b2a6dc4b875cb82cce8f43989d58a85611365f25ffca64361821f81682490aec087d079265d927fa0bf8e5f961b892e026f500817867f8f99e591b72c0c978f02dd48f6a8ce8f870ceb384a63ad1e0ad6d0c591bff8872fb4ef40333a5e2472625f91f91e1b2f952a51e25dfc88fee2752992c2dfd176478f9fe43e240773377ca38de9caf36552d59051a0b2bf0b0c9b2e5338b12d391c1eefe221e4bb6c4ed592cd15f2edb2c978908f6ed3f5c4b1b5b8897c4984f5cede9f0784c2d079736c977bbeee9beb24902d12b325f2bbce51f9891592e06137ec2fe46265c135497ff1863e8625efb4d45059c0b2394c9a28ff6f9354261f47e3cf705e13ec51c3f779c4341f6c9b2250629c00e1f55bcea0f417fc865361605f223e9c714d6ad9e137c87dfc032a746fa58a8959c6ca243ef99ac2e60db537361598cd86da222f986472688bfb4e1d9682efe735))
(pk 8 30 0x347f09e36699e92c9c16531b683843d0198cc915e0c73c487ac22193c93cf377d6606fc80c4e470f42b5b09d541a972e4b0af6f25dcf44970e0d738175eef0afc41943bc47f15de9bf1e05373365855ed3b0cff60c3d60d273466036dea28705d2f7d2e515b2abbee428f39eb09b65d4b579050d973acf9df6251e4b7ba7c76872ddc95e2bfb00601924fe131dc19e50598ebd6566231650c0353611d72ec4a3c0306ccec1cddf06cbbbee59257bbc3416b76143acd45f72c892e05a4b3d92e77c88234db065569cb64ea3339352a7c4682a8e0bbc4266169a8f3db7a1c937325d2e88ce3d4b3b3952eb97391cefe3d66bd378349a473be5b5))))))))
(br 139
(br 113
(br 71
(br 140
(pk 9 28 0x19e0ffda2e1a8e276dd5b869ecfd3627c6accfe8aa382153ad9c36b701054fbe9933fadc8c0fefb88df221e7d9fc6411e70f9d822825d0d0791a292f88571a6fe182e59a575483b74fe3cd6e7b0c83c4601789982b0e2337e0804766993dca1b69864767b45678f968d6d41a363bda28e0844cc54ce190f9a9b20f6d43228373c55cc99ee50d3da3db4d31790e678247e49b04e226cb78215fb112ae11c93990f0fbaa7b2d0dfcf93c19f7cd85619aa1cf6d414a02dab360b7be17224f68aea9bfccadcb5b524fb27c54cd0c1e66c2f22f8b6b502a6cdf9c6016120b14879e8f0ce08946b944f0f9ab6a17837c45976d991e766f1868a11fe87c22d43705acae4a7428f7d0c2b863a0dc08ce027b1fb3e67b8cd4df9be223a4610cd4b6454611a853e7188cec4319a0b2f453977c46870d4a0e40575c9515cc9ed6e5b00ba429419a88c449d9c61a444e5a1d1f07c79853c3dbdff0cd0d1775cd3c3bc4907b338cda4ec91053baf6797515045b1be2064c0a3b38cae43190a8d80a2d728559d054fb2f78a8ce30088d0e1e2d9a8efc5e0b59b4cb3ea8b4d85a171acdf99e08cf059b1f3698666f13b19d0cdeab)
(br 161
(pk 8 17 0x1108a8e361657dbfa6c3efbae253b3d8dbb726f8887f13580bd902c226ce83262e7dfb00a6fa0d05dd2510669ca326c3a845d1da15f0abf8659a845e5d8c9916dee64ab78b6adc756d6dba472c1113786d57fbb92728ad6c2ad0e0b95d46195b1d8b3c713d146f1d011ec198ab76f8db9ada7f1d29e986c45ce1b649bca629d424df914dfa358bccbffe1bc2c1acf42bec91aa32482eecabceb679acd505977a4eeed0b2c79d90e49bc4685d06436ac5a6db68ea4dc169a27e9b5)
(br 175
(pk 9 33 0x1d9346d8dede274dd0d99bc0386c2e5d4f88e4387acc438d77e9f14e711e63be3aac65fd93894df516bbf62556a3139133476330efba2aeddd2446a967df8c8f98bc10191a331e7c713ba6281be6566e9223b8af8a64d3bd586b2274b2b2786d8db3b2e8cc92fae1598a94c53f921b242b414a619b79acd92856d597768179b6344b3515046a8c877b489e71509d8587679f66dc83ce6b9d6e748d2e9df8c9c5b475d679f44daf0bfe9ec904469156e6c2b41054b73c37fd3db8f666788a6eacb38b8594a85e0ba6878b63b38ccf8afe9ed6ee38a0e689fd085b4aebbb27bda06e1c4799abe14e1573913cc6dd673ec3a8e5b1b6441fe247bfe6b741bc49a67ba0edcf645595526cc3a85a6278d50f49914e85d9f5ee859bc71c76d6492dd61a8c1e232695e44af0bcec8fdbd56b328f5606f1d66cf7882db7c5156eb2526b6f5306ed5c96615fd5bf)
(pk 8 22 0x2a0955645f6230dcd24d64021bf6f6143815fd7fa571fad3b90933e4f308db59be25f9166922d0efe41e6de2dfc9c711cf8d089259cf1ed0aacb72506fced7d83492c3e7165b793c733f5abee642b29a3c16d376861d66dbc4f4fb6bc593ab09e119f3a134d0912505a2b6f75876dfb9186e5dbd3475ac57fbcca8e4563b3dd2e38d7817d95c5b4a1ac96683c2f78d18b7dd21f6f3967c6b278d704dfb9068d1dc14553ef128c8ce971835d65d1ac7187df0f30f6d069bf47c7268a31ac2764306f1d4193e4f9dedd0367c1bc74d27936085b22a3169aac28a3f4d3342df24f322321bb42dae3bc59d575efe0c984f9f27))))
(br 95
(br 136
(pk 9 22 0x3c6f11bb66fcaf39bea2ec922ca695e38ffbe4dabee71dd5f57378ed3454d4d66987b0cabe9bc71ee2e71ebc2b787bf4f16b7f15c1e3dd5fd381e2a7338bb6f101ff4f9a399bc7fe51dc3964af7fdde492cacdda635e19fadf859ed8e60245df25dfe29c1b346d7307c11ffa7037e5cf4615f10ee0c83869d9db378149e249ab8e9ad39befe153b361bd071d1c85b349582c23af05c3ba71a7b7edf1c55c0b4934d0c6bd24de39386a7f9a7b0d8d3c6b71ae0c2bd7efa2e35579537fb42da056e3b5379a6e3b94164e1afd4eb9c2a61964fd413671868a0c6f1396a5c496fc6fcd66a8a493d9c60f11d7b9c6fc5aeb15dffb6198b31760cdf94185bcc89cb33a16b6c3bc7738d6a67644b7379bce8688b4e6bc73dbb641df1be378a769cf66aabfc73426fed0aabd5a641daa6a19ba18021a0f0de1ad886323b12b3bce6ffb55d06d62cb4c3d46ddcbe557dff34f0dde15998d50e20315ff1d96d5c61ef9c7378edb5d2df8df732e60f2e34f8e8387a837434892da08bb77add50cdad)
(pk 9 26 0x6f93c1cfb6871169ac9e2db598b474539bced9fad31d3423b7c81e1b1a17cb94160d11d32bef8e33b7dcd1d6b32a80a29c16737ca1f4e03c2b21864b7a6b37f505f26aaafd686f224669ad458fbeaf5451db4eb9732edacd5b461c7df59579d66a82d666a1bcb2c98a4e21833df20fd8e323409d234496d9bfb41bc71d9ff2c889f6934665f8650366229bda834235b4dffb16c897630fb6e393a696637e9ce3b546da6eccbaa535420dd77bbb1572503ff34d0d8671d50bfeb34119b8db37ea045564d3edb68edf75a36ef866a360d35a724b6cd5e23b76fe4875690d669ba56916d190fbdfed86baf9c1cd176a83c5dbbdf2afe39bf1a1137fa34eb427d79ccdb69c5df1d2b064c4f064ebd3e8556c735cc13b67313fbf0e7a613ebfa4156a9a66f07b695bf6ef1d8d0b4eaf7b054db76d85a6d5490ec54467b2dba0c5a8a153639df2b2efe09a64cac6fddfa9990a409cc907bf3bd4cd996ab9304f3c6bc3d1709f374a075657bbf3665ab5c969866f09ee61639fbf077df9bf6cac90ac885a16737c8e62a3b0cb0df249a696c0ac27326c6993fa5fae56b))
(br 79
(br 136
(br 186
(pk 8 30 0xd4d32b0117b516b125d0d9adbdbe7fba4ae7b135fb140f2b5e35b73ac13cdc91ff68b274fe9a864c166fc6a5bfa95c027625cd8932a9f05c760b37edf4dd2ba0a3a6f0fd599d655364b25b54bfc370ec28282cb424fb24ae53009a77f89fca2b9cb05abee703262836a7f86f7c4f151d6b2bd360a595b9bd7a97d5339ffe72cb9d683accae2da1875ad8b7be2e8d3d886d5c71dc926bfe9757ace286f218ec365514e3cfacd685b17b0ce2d3974d514469aabe3a21c1d2e2d2a17e924cc1a9bcbed4d78ee0c249528fb449ab8b246b70a80b4e7b053bf4ae4990cec6d5b0b4253b50cc6f9cb71d6fb59c61a0096d3ed39ed6e0bb69a83cd66f2dc02238bdb)
(br 105
(pk 8 21 0x7136d63b9757b9cd51b7924b876d6711a61f54eb05727b651d0c2ab23dae4032be642b95471f2cac0bf0d2b37f3e0ded7f8d5219b5bf19369fe974f86ef8934525eafb955c219b2e5feaf3f96caf1bc3cc045996f41c1adb325d62265c75edbe95e758ded4593f8f887be7fcd68ab92eb6b7c6f3b344ad5bd0ea3b4e69d3e86ded52065ad720229c37f3eea1f1ae57c15b955cdbc7587abdfe3fd0cecb7d66eaf5697a9d6b33a794d40aafb9b8e802e4cbee6561f218edb20d3ad3746fe7d72b3c7)
(pk 9 27 0x1f27f55f0d27fb60f37e0b35986546b2312b57399147f8d94fa5313ec50b5659e6c1da6abc6f4bbf4b2df8dfb5827ed238ffdf0decf35f1c8b978e83e010674e236fe18e7830e73ee90f271b5168e76d15ecaa29d34ed91bfa5709ec0e9c36fab1229d4709ec1d95aafbbf456a3d80383713691723b8edf1acd452a974ae3e2af85659012bbfe3263fc6a9f5fceb547c661ff0e285bda737e57059168ee7118ae760b7ba954b2b0042dac01118c98d7fe1b5fa5d3a85bc1effefc6b84ffef8fdc1ede351b2a8a700983593595c17529337db4e906ded5b954f61a33009b3b69c3b6fcff678e3be732e8ff1f1ae0cae0f499866b3453ad8fd2c87cd7ca3fc6cf61b1a8a1b1f2e9b7bf9145d9a6a0f03ccc1af17f1acff1ce3837c5cccf11de27fed8377c45649ec329f4011935787)))
(br 106
(pk 7 22 0x36c8637acadab0beb5f636f8e56a9b6f3f5ff6182f190679416d61b6e61949779be737ad759e2df2388a238f9ae813ec665d748ec6f3977ce757cad6aecc11c3e75e7940c52e87595119e36de3799ee30f86ef9be326a3bed834db5020cb5accfbdaf1f9)
(br 101
(pk 9 27 0x5b9ecfe6b5e49754dfe64d08b937f863bcdc324436fa04367c46d895cb24d992dc305b86db1dbc336643237f330e732d50df865bd4748bf40b2d090ee643a98d45613432df7d9ef0e1fe42564514d55c86d4c26570e0b1f1a94e2bced968ed8085e1aa42be4db665693739bb7e730f816d50ad2625657b57336561b150ae1ac80f83e81af5958563a0283fdb14fca08e184d2a7af2bd2572d585965de352a2d0b89b8561bccc3276daa27df9399b65c8a6ef92242f6ac34995abcb4f96782ea6f409862b3e4b4276cab89b97255151bdcc4af9bff49e00108c5e39fcf70e619cd6c0f353314ffd3fa753e36f45e39c79ada5b02f9bf6e976dfe6acfb71d2b0d76c76df1be5c65fca3e6787669c70f8ac9b6e29d3e2c9c9c51bcc4b6c1a17fba0cf6f91c75e590facecac72f1c2f7fca67b5bba43ecf6a9b0dedf2da7cd5d27b30cece4ddb7d86bfd1d8c93e4cac4f0adbfad)
(pk 8 24 0x15a75d6cd6077c9a026d0f36619d0c8ad5b2a57e9c012306f7c9c373eef37c9e356cc2dd5b421f13f29bf8309fbf0d95a1f9a1a238708b7e1bce6c48c4d1c7c4f37f14457f0683f14d9758137e56f1cf6569d1fdc71bda739a1e7cad3338ec3f111b95830e22365ec30ddf1ff173eadf8b5a772aafb073461ad8ea68cde2e560da72383fd237c322d5b3b16562bbff60f8659273749244f1d136bfed83728ec06e436e937e2338974667f4d0e911db5))))
(br 63
(pk 9 31 0x2e5d68f05abdca892b5d44be1d02ee9cf7dd2edb8e1ffbff6da51f88df44879cafd7f591f11b69ec95f2b2b3f42b36c7597b944f1393628a82c8e37eb5cae38b5979fb04afc1b029f043158b56416e52e5ccde16ffe37bc4db21986738a49204ad22ffda86855ae51bddb30e3d5224e9ce5f939a084eff925d2edb8e23b997c8dec08f9ae488ab63537b25a7c2732ffb6566193bf465cbe6b43e3a50276efd5e456fcf8434fa5b0f8d28172ed7484ee6102ad5993f83728e964de02d727559bbddf8df4727dcd5ee5e392e9f1bc5475831d93c1bb338fde971268613e49cceb5c9f35ad436af5157cbfaa3864cdf9f275f32abe7e8b47fdfbb78864e29d695bde4d16dc88b8f8ecb26ff942ec2eecdc2ee7df20285e1986307ff13dfa6a9b683acceb19986921fd266a5bc1765ac3a042724cb845d392ef36f2d8b429a2757b25de496f9d77212b51a9b4306f6a9a353b37ec305ae5978d74fc7c2ab)
(br 81
(pk 6 17 0xfff1f9cad1788c5a775fa1df93995adf9849c82d900b944fa2acd75a6ff0c41a38890d831688c02e5278d51587026e6aa50dfa7)
(br 61
(pk 7 29 0x185ab72458f10c4e4a8f41cff36d2eab0588eee8816ad5b24c3ccaaf80a7369df2959ff44dcc31f08b0c92df39f39db6139a0e9aaf1021f00b7244ddde4930a1b020105928a724d864f08f2840b642cdc2cc30de7f7fb8ed946ab0d938489bf1b6a029cdf229dacc3354e629dab37eb953)
(pk 9 32 0x17de515d656b360dcbff5421b7ce86efcc38f058e527f137273e869eb70ddf9bf11a2abd552e913d65669c2dacc305e13961c05f5ae5279b2c1a3d50bbf4390cd7041575bce222316acd1e20d6b59d28661e1059ff733ff5e05c38e772d51d528223cd341fc778912da3561bc7c376cad29855acecd582fc3378c31bff16b5421630daaf154384612ed5aefdc7642a0b252876ffeff0580bffb7e3792b641accd896ad5ee97cbc4e3e4b9daadaed8ed1eccaca3b7e61e831ab57c71fff65622f1cde29ab5285a9a3b611185f321d8de17a9a0ca6e6e4aad1adaa1f413a39dc755a815959b6737cbba3e5561957864c68593ff17b6f774db39b589dde158b427c3aa104f788bce3e139dc8ab8f2289fbf0d82be38d5ad05ad644354f38a1ab5ad3bfa8faf5045fc6fade0adcfab1566b1f1adbf2bc9c0ec6f17d6d5fc30560de4f16b0dde27ffbbf38f841516a8eef13ffdb2357b60beaf9ce7616c7f321b5cbbc4f27cece9e20ee18a1f41365ab4a649ab661ac226ce3cbe19aa9a17ae5d06a849566c21656f08cd9fe0f25185563ab925820b43369563cd66f176dff1d079ef5648ede23a1f54215acc86448e95b5)))))))
(br 133
(pk 9 38 0x166c0927d76995db474c66f3fc4f83cdeb6c18654669c57da3c926a0d8ea0a8124a1fae633d96cfe36db5f67f43cd1ee0a330de4afb6190defb7c6334f9ed2de38e1e7b5198ddba07bc1b37c56b2cc923b9db8bf51b608bad5b6f7427140754bb60b83db493739ec67fb513fb5bea1acae99f7467d8db378b5893a71cd5b41eed9264aa35b36b18bee17d54432e95c8b62b9809dab2573c705ceab72bb6b9cd3fb13c95ccb78a39f6c175ad92592b9385674e774ad9c79a7dfd5cac31f068e87cecf119fec76ec9289e75bead376c3f2e6ad342df9e8fd9d5ed8a9727676df6591f1aba269eb3534bb4c7b21c1977e1d1353efb60e245052b970edf697ff81aed9109d4f4c8272ede544de384534172fcc83b45463d8d2bdabb6b36d72bbcea5b1d8fb58dba6eda7c5673c52e7ea77e248e228019bf6877aad6b32e8cc7d9be68ad1e47fd43396f22a3c54f5e1be591fdfb0623c56d3ef3ad6e1aedbfe5790ddfcbb12e97382d45887d8ec1eebbc4ba557282dec66dd8f6774d2d46211b77e2a110ef8ed4b6d64b2e0fb19cd05727df39a66f5980cb9b5d10dee78a3bdaf12fa9f6ad1bd2df5459a62d7)
(br 106
(pk 9 36 0x3edb7fe2a7b0b7358d8d3d8aad98f4cdf4496f4615cfb435b9c55eaade97be6b6736c42633dc16d5376985e1310f6f78bb6c90cba52c77445f5a7bf146799e0145da658e3e377cd3df1bb27b06db9a6d70f1eff6846b7153731a2f1c8a71dada8f62a8a6a673eea120c3b6449fc6a0fbeab7319d69fabd11b0cc44535840f884dbd6d52591ff99015df8fe769fbd6126887cc925a87e9df787651876d49f4fb6b4fede236e0eda9a1087fe4f51d9061dfef96c0529b245d9d649779ed4def4419fa0d69e61e175566f11a11effe6bdb37df6f16d3fcdb3511938d4c3fb06b7c3e2ed66effa9b8abef732d6493ac3fef907ec47b744c36fa7d144633617fdb5d46a25df72925ff3ac41a8f1c8e2dca8454ebe9287aae73c2f6deef339a9122e4109d5b79e6a89effa5b99a7be5de4117a1d68e7927fe28d70b11735c76ef7fc54ce1ab9ad58e6fc54e8be24959ba5b44466ea9fad598a6b0d7ac26f)
(br 96
(pk 7 28 0x1b4f9ab0db7b94de6fdc70df7884fdbd1065d3eb5296307b5472e8cfe5170418fa5fd82074c4180df259f1c2f479aa330df86960ce6df6d337a6974fb1f1778e20c664e78d050da6f7de980ffb20cd3e38b237fd52d0796b441e5758ad6ea21aed82c47)
(br 97
(pk 9 29 0x25d686fe3b5697be4ac37bf5f53b3a627b69381efb6b0d6631bd223f8eb209dbefba286233ec8e2c9fa56adb9310cfbb9bd04fbf0418df1e1bf4ccebd3f8cc46eab0c5ae3c528e0cbdc26984e1311b0d7a1f0fdcf21b0d7a57edfbe39d10d0d6c78ffefcbd7f08f275eef8ed8e57ab9db28f1d74ce1d6fe0c6de476b7481e66ab0abb92bd59c8ab2da0f6aca9140de4f2f2c963eb301b5cfb1be478f74b0e24378a33e3a65b8f5a757d4fe677323d65df88e399538b46be2583155e83556c2760d5ac6bbd7d5508214fe7814df55806761de160c23ebc79be5e8f806ab4bbbf3576e2975a613cb2b8de67748a9117b9ec19c4d476e3a5c3e28078ffb69caed31bd2c4ac9cd667159ae51f69f7d4471e9a2d0fd8f5e96cbac1a6a884c76ab08ed4239ae5c27d316e5945ae13ac99dbf)
(br 109
(br 122
(pk 9 28 0x3fc390e26ef613b7865b1380cd806b286dfa230cb8e6a67844f9a25b1066a6cbd4fa4a1b3edfbab29bea5e97af957b0fed653d4a30297aea503de67ed1f1f70e6ae3b68d745f38114587be6376c32f128ed35a3851de96f7cdf9f7cbbe28357db6b01b093eaaf86885f577e02911cb9925779d861e39b2887fa23a236d4103f44b2ff3bdfa4a7536099db096c35a8abc41bfb69f23e7ea8f7a11fafd9c75e81984fd28f2bea3b2545cff7cef8e3e16b34dfc197a3e220f2aa0b768a7b1184cc6c092a1cff3ea00ab77a516b10afedd1d5c47feff7cbdefcf25f95f20edee0cc19b47c1eeb9fc95f29b1700c115b2545cff352e29d8158eedb94263ac1e1134d9061d7363a77b5b2f0daca7583e692a2b69129eac088c4e1f6a1b3bfb6c1cf8b7c27145d474f8687c46efc4e1d350f83e34460f7e9862b94e4f8e2527c7486b3221a4fa6b5c89df2210187dde76ab)
(pk 9 28 0x167943adbccf6180db78b4236fec39aa4ac66d5a245949b2f2506fe668fbe8b8d7cb7a1bf8e6dfde2f5a938642c9567f1d71f3c7c10ef4a6df77b95521f3545a59cf3fcd044d806559bc033531cd57ae0c6bfb0c3df0c84c77b67f64a8e531b7deaac4bdefb54a2eed08d09fe591387dfa28fb789d3eef60d0e4a7c9bc379d2f668748335962ace3cbad3ec95c7008eb94d4356b5988912c929a7c21c316b94af2739564d883c2648830e8ec41e10b4867ebbf74a567dac9286c3589ab4c6225a9bc321bc263a5d2b50e13fb3fb68f86c6b1be7e2871d4737dfd37e793aac3795bf7922af0837b6c393cf78bec9c3243b585a267d8fb0ac8c9fb789edbb51c1f13350c83e75b5145d956c26647e956553184c1eda7268a19e93ed056acee893e10b7de278c10deac418d91f451af8e1af887dfa0f9aa29539c7559f6ff44ebf2218ffed9771c466d298eef92c90cda2af3cd5f344a3f62d37944edd3f519e823a1f63351d87695468756883961bc26f8cb61938947edd71d7c97476db8373))
(br 92
(pk 0 0 0x0)
(br 112
(br 134
(pk 5 12 0x1f67f6b820d1f351d9056fb41aaf3faac1b9e7d899f67f225b5d60f)
(pk 9 26 0x21d16f99edf6ad2e5d3538f1c321d6af68af22b5d3756e6f45cba34c41912379e3e218656476e5bfeec8b686c9da1ae6f136ac21ab909a61bc3fc70bee4590df9152e6c36d71ada7f8e4f8e1b839e3a1b0f64ef9c70d8dbf4d5e197f78eed90ce3eaf3d05f217b5874971123486a335d63928eef9a8834f85c9c9637c6f36e4cb84fc7754dfd5886d7d327e8c41ba99e6f224eb34f8a3a1909b12c935a2eed84b939bf1a751084d04741e6bdf766566e13b5dd537f561bddb0b9538392af7dfcce2ad52b92c8f33f9fe4a20cdf8a2af24171bf9eeb95d93ab22e37fc63a45caf1e62714e28ced617a2e6a914ab2a7e3915f196f57e237cde1e6496768270f09c68de67ed9ae54d34f9d8ff4b8ee5925a1bae7f5c8b2b416ba251571721a993338a95c59966b58e2a74b9b326f64efbaa21eacb70df9e7fa038ecba7169df1bc5d724c277b3f8649454fc71045b5935c99bef9efea2b93f2cff51ba837cf86d8766f434bbea211dd92a84824bc7a25cb8ece35a8cb14cd52bb9b8872f4ce441809f73a79e5b3d9acd56d64a59bed72522ea39124a6b71e89e305464b179815d1b1ffb))
(pk 9 29 0x3e46ae88de4317a696d3e69f4a4dd5ea109f675359e64e1a4dc44b610282dbe513ce93b9a9be9f45037df4a39a6cbe49e89acfab6c9f2a715cdffb319ad3ee55b13eae8641e919e6f28cfb596729537c6f6240610ca97442278fe9bc307bb63b9fdc71d6b3c4039a6d8de673db8e54e76ce3b5c10a90fea71ce39bc95b5419b6c03176c4966d6ee99cf6547f430bbaf38dc73127436f0daaab2fa270db3485276719b9ba7d5c6b33cb03caf20cfe86ecac1795411ff8e20c7738f35ac67fa82f153cbfb0832a77c42034facd1741452cecd528bb4e6f2e80c9f6fdd73f83c7741269af1cdbce857ba6df8976dac82edd1c35b69bddd339bf2b83c94fe3a71b12dbddb57aac0c993cb1566615637b3a7d2c660ab38d939779e268833d9bf3fbbab30185d389b7a6b37578e71e9b86f178db43176edb58d6af1bd643a2caac17b5be712367ea8271e5f28ac13cb151b3931dc9fe534dcb656faa8ffc2c8db4d3ec5371ce8ad15ac41a582b57d31fe9ada4a5d0d218bb1bdd065995ba4b0d6da39cb860a9daffe82a312c57f51ada99e97d2a23eb9)))))))))
(br 143
(br 125
(br 121
(pk 9 27 0x778ab120ae6967c70ec0d5271c120d36f5ce3511d05f9ed3874567c7733ffa8751e18d3e1ef82acea2096fb4ed97742bee4fa7dad02476d58eb7c772ca8ceb4d9702415818af282adaabf3d5a8b1e2b4371f44ae552da0399c774f8b45436dbf23f8fafa86dabf67525df64be05bb72b2f2be3ceb35d6e0f01ac74f8ea8ceacf353ecabdd15ec6afbc377466f76d3baf7a2d38b33bc75795bbe1d7ba6bf83eac805193368bc7ff9126d4d81b3a1f4373dae2b94e7bbedd46a6bfd4273bf8f14f605aab7d9b3da2bddde270be7c1d5775cb67f7d8dbaf1b72e06dbb1af6eb88abd52b3d581bf6aa3ddb86f7c27330d9561d227f3a89fde13d2ebd36cb6551386b5c3bc715db66bea77a8b53b960dbe6e596de449bf14ebe5f6f709ca95b34ea6a870eadcd5ecc4d7729aa8fe7)
(br 136
(pk 8 22 0x76d85bec34f9473a08658c39674ecf9a2ff896d50c576725a993f5a8b912732b5ca6c95fff7b92aa415e10cdc71c57cdcd52a5683b9727258ac54e25ef5e84344adff92d5a6aa2abeceefc39efa29a8eadceb7fddf91267510488a1cc5dea66c1d363b399a985c7f70ee5e1d8986e293e361a77e77be189ef759a871ada6a3a7b451dcd5109fec0a2ef77d475b7ddeaf76d3ee39edbba2e509b0e79f5281ad6d1d132b09c45155335b75df989cdee563ce384709fd66e3b36db45472ed43b8e223b92a194cce62c3e7)
(pk 9 34 0x7f0d5eb24e01c4e4b15cdd4586877bbfa4bb14b1b0495546ddb959efb11ff62b5f77344128733b94e5c4b0db67df791ed536a31dc5439fdf5436d3cc2890bc2b84ee72dae1ffed174bb0c14061dd2da95a6265d891e613bce339a1aac280ebd7f5464b36f175ce7ef098ce69ce54ea78a89c5aa7cf6af1d3b02756bfe97319a25989ab34855ed39fc57ec2f45da1852db79de73d9ce6d149f622aeb83d2e82bb2179125cfd934687637173bfda03779f7895787fc6682b250e8b1e579aaf69dced7339116c3b91618b5175783c35b4c58935fb60aa6b6ab494ce3a97ce1f4ddcba1c72b9c965888aa7df6eda3da7367fc372ef4221abd76da74f8ab5c2f4eb9e594cd56195c27972250e676176c56297a77df26bea9f39dbb3ed45ce5196ed9b4fabc06289d57b36a436d97d4e7870766fc935c78a4b3ab7d46031dc5d812263c73c791f15ae1099efb45c5ac0913455e0335ee4fb73b1025d142be5ba6d4602a8177e09439d57ae77d66f29154c63860bddbc2739ae7733ac86ce5625f6faa7d84c566e39163ddb57cb224bdf9259dc672a6a2b)))
(br 109
(br 124
(pk 9 33 0x1e28a3325842e7df7d546a9102a2532ccb7fc937792edcd475333a356c93ec662738cc4d0e5ec51ca0bb765551cb26d0e27d8ab709bae3e7b221db7c29befcf88406efe557804c64b6a05c09edabcaa632308d893e3e2cc38df754387876d90889c3e2073c3af61b8b04223a7b119262704bc4eb512d9884d9783c668a348a5428c11ddf04b982a13c383687cfe53fc8387bbf517c611b88277c97ceaf03c547592dbc12e61331bc5de6b341a93e8840602a08a9dbfe091184dd70d222fa6bc41e8a6c91c549cddb3ff3df1954cf8a7b00244c67ce5f1288987d0e73b52587fbc57dc6a259d1184c49b5cf25ef8cc9a413dc83be23fa846825a174184726e4b7f4b66b11ae472d5bd4c626b8acc9ff9e7b1aa262cc52245359f1a9d8964092e9baa416fff38e77b88cf6441e82127c69f7309caf1c87e9)
(br 122
(pk 9 31 0xbe02c7c7675df84dce8736aadee2c86d6c887ec3b7f014ab36f93ef9e68fb4d37c715671e6c13bf3af3ee73db51aa393fb578840629f6d3e54d1d5a21d722f80c213b7d42067cab21b555a6c3bdd876ce9cb35aaea17d7aefca6fa96406214de38eaf29eca86aaf5ec43d0619308139f8ed4324b3f5364d17fecd52cc940a1f3cfb29c877b0be21a24bb8f3e077ecab21e6d6bbf10bb6efb96ce983aca86b5734e20ba09ce74a33ecf0187c1afe15daef8a56d6917886954ab3c42ed9667454e757252e2ec9a1a6abdcffcaab516ad04121dcf89c22137ba2eb741d3567ce5173934efd8133ce6b9dfefaa886bdc4e2ec44e29f1d7ad3b6ec756a1d9997bdb2b5ab6de423184826aa35824bb3c12fb7bda0adfbeacd6acd58d389a8cd04fb3b77b94a6970ec756e0f77b9437b77224a0e274167965ced58f1d7acdf7c70ec7a7d79d5890efb63f89d56b341870566bbdb44e090338e0af1deea28738824fedb7ae767bbe2ffc220d74c548b8e4d1ae5558d49c55d126ac8170e35970ae48560972464d0922436caa5ce2095982e3a762ac7675f387508959a0b9c5ca7f1388c07b40c642a3bfb6cd388efd875b4fb3bede1)
(br 121
(pk 9 26 0x3681d6d16a2ed9368af9171f3eab96a8ab816f84fad556d7fd963d48d5823d8d62ddf9f38f141b2d5d69aa6df51087c6c8d9e3a5cf6af604cc86e28b73c6cb53efa4e53ed4406e97cb9d3ed51d3991f49b9d4421abdfba628a8044f90ff63b7486ca8a390315aa7df41fd4af5908afc52bcdb93ad3a5de591930e587ad1097221dbc0683924eab125bf690ed50e956f67d4a8562876d58b7a4a2dbded91b20d67f1d45de3b57b9d3ee96ba64ba6875cec80f35c43e971022707d887752558760f2936cdc092d0811fe6f1cbd71d374c9a11066488cc42d3a3a7c3ea28b4df029266d97e7b564f8e3e7d109d3ff57c92662d4097d9f7f537e7d14337741956ea6793fcdc3bf6a8557d656e56052b737452adf5364d3c1ee84c44ae5cb98bacdb53749bb74fbc48ebbe333bd4de7cd9722d0957dcb45f50db64257f789604eeb472b4cab36578eb3c6a9d877ab0fb4c2d7cb94c5ab396be8b7fed04d5153e8cfc4abc06216ac75ef69ac87f7d8d3a87dca55679562282da628a0f7bf4cb)
(pk 9 33 0x6fb57ec9b9eef2daf4e4d5e2cc51b70e1b3b0ef6cd45921a7cc5c764aac9a72848b515d73977ccf7f2cdc9c55ac86ceccf21d686d89bfc7085b444aa5b7b88cfee39de767784ab5be9f4ddfb962b4ad8a6ae53654e3827bee56ecd476edbec16f2b4c4227962ad609854ec3bc77dbd8ab71d0e36fd30b4aaf454e0b225db7c655acdb44e59df086bc11dbc4fde4b2c849352fef0812362ec3fc51db2496d8d92899939624120f7432c3cf24d9d619928dcc5c263ac392ffff62ec21cbdf0e4db765b2795f334ad2a7b01e2b34123aeab12c90fbe378c503de2edbec00f3e71da92c97f6762e5473e08e4dc741c096357a0b9477849a15c27b0ee5bfe5524c260af89fd9e8237148a1e1b7b82e0f6a0d87c39ca3eed89b0e24d0e36f91025b3adb8ebca0b9e3415db6f8e8a74f9ed2fedac1b3f8d513c609c4c66ac94b0f9fe7543bdc1e0d7fd841e69eaf0a89ee4dbe58975e6dd19a679beff3e079d0e83c242adfed9be17558d5056fd2e6e7))))
(br 152
(pk 9 39 0x4ab4e9e77ff526e76b1c026c3400e56d1ce31c9e5e7531222bf8917ddf5019d3650e552d9deab39c8c2b5be4434ff7c655439fcde796ff6a30deec1e08dde33079b9cdbbcff0fa1cc53a34c76ebadd0e44ebbd06f3ddeb7af15dfd81ad45c5691f8c5a36f2f37d15050f1d6b73f9178288bb2a34f520a799a7a0387dfb35c8a4f9a03ceb66a8d17199aeef227f1c95276117569ca98a1ad4e70d35414d7169d60f51b76cf1d78956557b410d3a978ab7835deaf0077b9fe61f288c1af678b3fe31fd6d3434ea5568aef1e61e1d750d8373dab3abdda9d72d9feb9015d75a33eb479fd9a606546a82413536cd6233db4ed74f53c61aea825053f8ec549fde234d7412a08ede36f2283b5ce83f951b17259ef4412eb08856686ab79d67103e8a0a5ef83beedf1d8aba934342d2a75b4eeafd8f1270788beda683824c4090dd3edd6a20b1d6797152550e9675b3cfe8b9a79c4db3c48cd5ee9afb02447be1d199fce29ea6adf8a2b20b9de222d5)
(br 162
(br 160
(pk 8 30 0x2b46d864f2a6baab90e910bddeaf7c60b375a5502d5ad38e8ac02f36dbad7cd11ece30848a6b931b7dbb6a6889e30d4b82da75bc33faaf3b8e3c09a71f4ecba8d59c88d5bd4dd817c6ec9ed3e5b2b803a4c53a0a74f34ee305d97ab79c88d177646ad6d45f1ab789e0be05bb115371a38825d4225bfe856e1adb56b91def0e8ac6246aa8e32c98e4aa27b76e2a3a2e22fe788e8895cab6e16dcab9f5d706db885e2230acd83777365838bdab547c3119470275269b871fdcbc1a7f4b9a35a233fc42bd3bf0cce12001c6df79d6b4428216ddd53bc56113a8bb643a1d1b63326d0e0b74386eaf380d367b0905d6e9f13a88578486b3a8884d6eaba5175ba589efed5)
(pk 9 35 0x1177b880ef73ae585e0b3596ea8a2e0f83eb4d51a4b2321edc97da0fa74e504ba92e7ca3e9c3a72821424e217ae24933b2d0e6c96ceb4143b6e38b59890f0259c97f736f2307c5659511ad5fd501273b53e1dffd3ad351c17b3371a71a0a38a586bba7543db86dcd05d01cea225b17ab021dea8752625bbce8f9d60846b6e9fe82d7896d375ce92c7468ebe196dc99d5dd43ab8c48b75b64abcf30e916af0cc3da754391813ee069e6fe9d536c4435e20f3ace96c6ddbb6496daef515bbab3f5a18600e255c8bc44636fae51726dba71891118b599ce8d09644e236d4fa8a1daa0d04988b5fc4bad8bba4d80b838db36434d38282e57ad7b1d6ad00fad5bb127995ab6158b4eb35434d951de1798b95d55c99c16eeb562ed7b86abef97428b8238609a04f62a7f2ddd64d80e618faec9d50fce3a8d32cd6add470f9b22a6ae885d8485dba9d66c0591b8be32b79db4362330cd5cbdbc12714f9d6f76d7c6f9519707daa3a93d5e67ad9fc34aa87df))
(br 160
(pk 9 27 0x51c748d6a2315035b76e827f45d82caf2e20abcd27daa748486a177b4eccf87eb4d50e71210a12160a6b8b329f4b9447dde875b8d1ae44da0f8cc467c47be6195b2cad1aebcd37d344e23439fd6f040977a0a6baddbe9a2282c30d6c8c308ad9ed2edaab3386a9bb94d52a15e6ab46602a7d64cfeefbae5695dfcef870566a7cdfd5824ea7b353889c89be2149b05159b25c2b5df3e6c163b86f56d5be091ab5c9f233bdd471fe9aa2a170549b04bfaa9dca00774a7c466af135c556f867be72b49fe50672e2304938130703f877a4bba986d5acfbc3672826195d6e2bb56f1778af0727eb79c6b704a5c8bae619cb1bb8913f526aeb8e50422eab719e5e6ac2bb6f35009c645bf86eb8cc4639158c35939f04bae4b82d31082e270d8f8cc4696f513fb5459bbcdbaa00735c3eb76b756f0dcf866d504d58f88cebce2e65b563973b7dd535e9b93e2777b2f12eaf454dcd446331a5695056b5b26d2ba08abd9d27cae3d86b9cb66276f4b79d38d05765f19541775c665b3d9b27da88d341df9446159fde7ef08e1c231db728b5f0c1593e3ed52b4a9d06d91b2ea47)
(pk 9 27 0x312198d337861bc49867411859fdab9e3af5b1477e79d6ce395de778af3c132c8babdb49ce50f372ed45d893c6ec9d72e1868b5a2bd0507bbf01ad86aa7126dca5720afec6e94de5c97f73aca823e502b3ad46e54f9ae5511ade8ecf2b552efd7a35896de541f11a2cb21e08e59bb482a361b3db53e2369c55f3ce75259875a088466e7bfa234119f87b4593ad08ff4eb670b586d93abe3bd22b3cd7411686aa4eb3558977e54c48a8781667d69d656954395b2c1a3e6cc846ccad9f69cea6741e50a878c883f3c34c34be5439d6759728e121cad786719d602bbad3825666b9b2d5bbf1683d0514d5a214733cd1500b6d409c67587cd759b4fce6ce7625473cd86c2da73646acdd99cfa6279c67533c8c67b69b9f27d14ea36125e968ad362b19e6e5cc313cd55165e57199d412821e0b39eb3015b673d6695f35489b412b67c0b710d849d5cfca33ce76b22334ba7c124b04a281a8b5c312ada91caa32cdbbf24b0cce3652c0cfe27f965d01c3ed3846170791451d79c79854b9cd87da7452293a38a33aa8e6a912a777cf6e9))))))
(br 155
(br 133
(br 99
(pk 8 25 0xd8e88e36dd55ba2fb21f4df530ace05a770a2749974a35e2788bbc2b9a478edc83a0fc2ba49a6f331856a5b03cd955ceb31f972733b27e587b23beab97d83c679f248b4be1b0ee6e24238499b1e1cf39b4ae8b9aabc9359a1d3ed382edda3c6dd975c1e5b1dbefb6e9090aa5913926898576f9d0ef139fec4f19824445476b94b0fcc2e4a18475ca0bb25b749d62a6a3b97)
(pk 9 38 0x6187ef131c7a28b5055e5d13df569b1385152aba45f0ac7603547ed73a23adcb65c9db69bfa2368217acda627bea2a550ac5f37883db096de1ec50ed3b3c3344d936c3b6e6aea423b54238d9d4aae6e59c335cba823b1ab7e4388fee5c849725a6313df569b12178562fcd0b2e7774773ac5ad35c9d2ba1deed391e323b2ea8cc60252453a8cc705cdcf6752a8562ffd8eb970b735e2fba7c2272d395caa7b37e36e926fd89efa9365c3282095988212f740ed580ddedd8e8cdd74fa6a296d6e36c297d8976c3a761d4d6317da2b35cf3809b367963dda71d3bba4b63b75ddeb74f8a856edacd851bdce6311da7ca07e8fe883ffb57a9b2759250e2207f467c9f6a8d70a5b0e5bf048571e0fecc4f61a5df569a1836477d954c486212ca5df533a982c91d1585738b4c4a60321b0cd3d2e158863cce160ba37877b644a1d3e0bbddd23b26fd86fa301fe79bdae6d8b1e5c84954cf45f573b980eaca0812d43537adb6813cee939fb744d3ca6c38f0dfd1398a8e82c472e92b112a825db8a26866d4a26e3ddf94c1ba22382e57155b7bb9cab8513c7335c12033d88e25f54bb4cc4cfff))
(br 125
(pk 9 36 0x28c56ec071e8b85eaf55b4eebcbef4f53abea449d6c0b4e378a85921ee617aacff05cbad437e19462b0ecf875ec6a9455f3874f43a5f036065b2ba5c2b439d68a1b223537a2e23745ee755bead3a7cba7b2557e127df52db4e5d1b04f29344ca319155986dd220296c7ad3a88443916b5578ccead39b00bff4baacfaaa867f1894de117b2dca9742334e676da117a2e63a1d6adde131a964a32c4e5d1cd28d488d7c49bdeff9d68701c78255e6d8151d865e97c321d11e9ad4dbea1901b4f84c3ce1472ce8740da71dc9273578ac333786f2b850f99b1e226d9755e0369caa179ae0542b89a99a1936cbaaf7f5a7c2e71896a97439815d2aa7c94d773cb0226dd352fea7c94ba052580ce6759755ed3b565535d2e3d254ffc63ac94562e2e4eac771087361d15b028b91e544f36c2f4b9d6ab0de926bb9c7afeb4eaf254f998b79b146a1778acdb7dc4b80aee95c7a1969c5f7fc88abfbbefb)
(br 162
(pk 6 24 0x1ee7561b7e73b5d35bf1ca5c86496f8dad88bfeefcb237c794cce2e46f6fcf42b69c75d273)
(br 134
(pk 6 22 0x1e315559b0788d867b971dacc2ae5a5c771e634541098aabdb4de732ebfe4aa259e15a7)
(br 189
(pk 4 9 0x166bfa757b929edb4673669b5)
(br 121
(br 136
(pk 9 31 0x6251e013fc267e9544f7f4365944f47b5394159893a06ea9ca1d0ac0fea2571e624631fde3fa74effdcff2b83dd545c77e078923edc829c6bdcba61ba929bb12af593124f0763c6747b500b970c77fde96f0bd0e624975c0247db95c4f2cb9489ec8c5d524a0b1216238665d62416a9248d5a78ba072f3482c29e9f185be18cf6f2dabe580432822a49025066845fe7b01986171edfaeaa5cae3d11ceceb009c4cb4bbea732030480479fb8d089e108ac92af1e88fbe18a5d14af9a4b916de4900baad46610d4a1dca54858f4b2279bc24a59da0a67615893d9c5d9af2227b3d6e1dcaf875890f4382dfd1a8c8556c052a84d143a393550e4b1a9b75d3d50e10a829e34f82e661d2396cf675a283c24ba577b8c49d2d05715d32267006446f0cdabfbee353d4f51af5c5d8e403270df2c1d03028752cd5267b93cf75b0e87712b92e63c92ebb028b85e3b090d4887d3884caa02926279d53a5791d891a87a1c57b52a5d2ba5f641dc5d0335625fa2ba56c3338f493de3507bac2249a1cfe81dbcd057c4a082e551d19a3c726cadc9f312751504197141d1e06c30da56a849267221693dfd1eefe1)
(pk 7 20 0x474b03eccce238d084e428f2211f9908e539d7c823e1ed2cc0a0bcb2912fe9e33ac3282974e2b7af2a84f34230e27823cd3509312065babc6f169d6479d1025972acc420b13df57ca8c2b49))
(pk 8 28 0xe6e0b4ceabed93484ede2592bd029c7623342f252e8daad15ab9c1e9da2b7cb212432891e6f3ae5cc52cedb9c3263e23905c05388d98dcabe8659eed92687250a337c60a290cc659ec6f6b81db7e5bdd56630ca7cf662821e311960b89ecf311dc94eb2eb5159a61acd24cf64a871dcb731cee6bd549aa28ee0b3111f687a1e89e76d307bdbdf218eec4946e44276daee56d39a5904de5931ff9bef7099745d9a55456d0ef9dca593b6329643c20270dde5d5bb7c5a204867ea5cd514838acd73103)))))))
(br 159
(br 99
(br 112
(pk 5 14 0x355cd1d95dd2671ebec32826ac28e9dbe7)
(br 137
(pk 5 15 0xedb5f8f1eb0c8e8ae39745598c06bd40ed399e6972e73b169af9dcb2e54b)
(br 110
(pk 4 8 0x5955c78eed3414b35f8a1d8ee47)
(br 140
(pk 7 32 0x1beea2e8ebab7ce72cb54fd558edd7361b6a64d10d3183a199b73aadd7319296ec7157727f06f6e163c55e5ed7caec4a282ba2ac7559b319a884fe1ab9738c8fdf64791c7769963cb11464f5bb)
(pk 9 33 0x4739c6913abb2496deef57a5f1c1d38e36e72505d3ed4b61ddb1e75b4eab41455a4cc68a39cecd52da7f11b557890bfee1dbf800cbe10a8280a78dd9753ae3aacecb6390ec45d9176c91c80f6f1d6bcc617c8e231b797d01cb2232d98c06ecabf69282ef73acfe2b06bbde24a230c86e2856179fd92b93ad3e1e0fd2bcf745c0de21d1f8e5812f886c71d85e47a585623bae221e61f9d00e094c336a213a9b2192aac6a920d87f1f44afda0bc3cc67f3adcf349a06bbc470fcaa71acc660fb1cf6da3de9d14326c11cc481cdf71d3c728a172545d9785e1b9f36bac2ff385d2fbf8578535f615723bb4c42962ae686ab81e1daacebe9369d603f36bea69a792b511ceb412195c6a2e05da0bc76de332eebdcbe49515ca0b4c892c85edbd20c9d835f5ef1d3d03ade2ae15abc8eef3d8beeb84491ce5ca670fc2f87ee5a3af9ce1a5d8e73b72bd7d415cb0e4f4b6c498fec1c815ae8462a7c72714108916e24ea3c1741d440c9201cb2f823924bfb48601f1c01baa01389c63961a892b5c82e332c782e39253e5fd388494aee7df)))))
(br 83
(pk 7 32 0x1fa1fba628a77d95445054d191dce955b0d850bc3f43f1d7d956c29f6d5673621299d2194d3255ea758e8ec891dd5d3ec2bec7a5b5ed68e7ca4325e251e39cd4c75a5774bba21598eed76ed441febe8225a2ebeedcb87cc447)
(br 95
(pk 8 28 0x1ab9dbf3546ae67b02b3f556269c776e29eb128285661aac42dfbec5596c43ca1ef4935546455b10fe0f19c29146ae6e99658ee97dbc47255114d13b94c58577b4d2cee0ad4623afb765182748f5f6a2df111ddca62832e3b2ac891a4905de216f2ca2afb22ac3c1cd99552c9283ab3a72f4153e74ed2e81eeccab511a5944e78c92d433851cfc7a338e1583d2eeb1d30a4634e6f7c3ae9f703c2cf9dd975c174b83c68c9d64978b68ebdf5f35f3fcd0f7af897e936d89196fb9fec2ac478edf8a5f)
(pk 8 44 0x7b7bfd8cc761b55acc06c4b2f25f6b0a8a6b95671ae4f187c34896c66829262d9ed522ecb2c538efe456a855aa78e4206b5a30d4886bec8ddd08c2e1fda87c377638e4464361b664b9567671c0c7f7da8d1447120d2af6989c2bdfa47b0775216f58e6c9fd44f7def701a29d038e74d4f6abf17d9fc4f6def5e8bb13bb278c5615ab3ac7203648ac0d9d4155efab0dab764d7758f2f8d79a636f80defb4ef13acd4760baac759e6331196c3e7b157ee82a5dde6fd19fc7b0f06f4833f67debe5f25319b33e71f9ce7ed90c971d73939ddfdf9ed15f561ae463972180dc78f1ddb5d255b7e2ad15d2b97784bfdbbceeb321ebea2e75715dd21aedfc79a88406a606d5c9ddfa1dc73fb763b9ab94766de773))))
(br 83
(pk 7 32 0x21c42ab72c7bb6e91ddf6dd85e59625ce73169f56737eaf39355f6de82fb1c76f9bf616bdf6e7228769d1e7a0180b35ca431acb8ee339acd74c8f49b12ad25f5f22b0ba4d636fc3af8b667c28670fc6ba0c6cd55490da7ce33fd89cd7e3dcc4fb7e256d48e3208e3233ebe53058d67a874556bd835d7ce62d218da5c1786887c4791cde0fdcf2cc4d7)
(br 163
(br 95
(br 121
(pk 8 24 0x1455a272b81b3d332443be39d65505cf69b9f29587f366afd088b41e54c359ebe11d585ac3728844e3b6aceb57a883e5ca2b30e48e78ab25d5bbef767bbc1e27da678892e76ef6de9061d6b4e44aa0f1981e3f55a5ce8571d86e1dde1d9555a283d9ee9c48eb1575ac4318b87ed371993d157c704557de2ad170d3ac746c3c0d55cbb3e68e655aab43b5fee9be268eb7d3e6c54af6fbfab48b56620f67b8e758ac36c6bbc1e62b71dd5e1de887a75a5f4b13f60d6bef7224eb6d4d38f45f63a8adf13b098f38e9a21d00bae55019aa2ed7c8893e727eb50f85)
(pk 8 28 0x27dce3575a2b629578e8215af74cb2ade5b417f16c6dfa56b53d24d2d0e2b572593d1690c42034b270ab739715a7a96af37e7df524d0e2772bbc3d1592f3dac771cf0892afd7c3d18eb4158f5afec9a7db99d3efa422ad6beb9354f6966a9f1561748e9d92c15aac86e74116a1d723b0f7ed2ec23bdb0221d645fa1db576ce3d6b4e733d72aac9b894b01b7f2d7cbb6331bf6395d97be5aa3f50c4d7eb933be5aaced9392eb4970e014455a1e09e2755f2b8e2b156770d5bd3f79c7311e96befb1f86c2a36c4b092675ee1ecd359543a4e3561dcf8532f1e9aa224b557c776246bad1dba4eb5987bce5588a2af4fd4bd107e0fd853a822d3ad1705789579bf74adddb0d73b1))
(pk 9 34 0x5f35acc4710bea3ba8b945a961590c2f81e47513ae68a83f01885b54423893a1a97225be3f95505470d07edbc2fbdd5cf7013acd056d62a7dca85f38cf81196335e9aa2f8fc06af11cd617f1c5b43a7cf76f8fda73d057ddc71e8852e4f27d5e3905c06faa086c54857a15adc472704b7d42de23954d63d9a6c8a8e0f3a1d3fe143f8acc49348844f454be21218872e4b93f682fa251c5f3642b4524dde03bd7d7fa634afa8a5b0a5d0be97b43d6b1d1dc86216252ed55617f9c38e6c3f35438b7a4420ba5c2b11c741ea3abdb4db347af716caa7c896fc7b4c3d0b6931e8cc756f868aa7cfe9d0560671c8e43222572e571a908ae0508c3aac371e4795745ce1182d33b37c81d86e39ea5b7e3f87a8f219252fd23a15884c61faa5ce57cdfb27c7424f0f6bdcdf90c76a2b973bed2fdb18c276b4385ea39569f0996503b9c4f730d62e828e5f569912ebabc1e7dc793517199d66b2e10ed48eaf225f582ef3a13a7dae95eb2b3624199ab58ad2cb91fa29cfdb3ef68753e5f3ec5fe916db5ce1fb0d3e4d6a39a18fe5a438ac0ad3e743f579ec5f2d91c28c66a1bffacafa895c95f11cc73e17e591f725925f4cef5f))
(br 112
(pk 3 3 0x937292cd)
(br 177
(pk 5 23 0x221ad3a580cfe3f6f8de9a7516b1209e54f4962f23f94972eab1dd85453588e0b)
(br 110
(pk 6 26 0xfd479ab7d0389e7f21f24367507729247e4499c37f5259bc96061fb2cb4776988e0b1535aaddb)
(br 137
(pk 5 16 0x6f8f396bf7d9e031bc2f9a57fd8ee3f96b4e212ca5b12e7)
(br 134
(pk 6 23 0xfe9b0dae965ca492245a82a1e3da75785e19e221bc6b54f974f43781bc447aaf0a0dee8ab964b8297c371436fe35da24919262af9c55e2586fb)
(br 213
(pk 5 12 0x1b7eacdcd530e4dd566ca1cb26a2a62edf1a0b86ccdbb078d78e76c8973baaac5b1efb)
(br 106
(pk 5 18 0x1caab598cda7789fdb49627df7d8ee2799d44d623614474d)
(br 104
(pk 7 23 0x6f9856de6140c27efbbca3d78d9a82f30a5a71a689e8b874ab767530ad4c2cb3ebb4897c0355b2f3da7d9e1b5ba7551c55b43674be17c9e1be526eecccac2c426849786079192fb6fb51)
(br 69
(pk 4 7 0x30a6f2fcd59b8ed446c3156fd)
(br 78
(pk 7 23 0x350f6688e5791e7a3f5776f6da1da83d1705cbeda3f41fa7256c289a5d05d856a8b9c4165a579b47e3a2b1de2b6d3f658225f0d6d9baab28e3615844ab4e421bc1e23912336d43a28e87e06ed88c3dc37d88f55924063ddf)
(br 87
(pk 7 28 0x8f1ab977b24923d729c9c7b8e1b75acdbefa86f0259134d8d3e385dbf5a9647726d1dca6fbf9345bc89774be4d1782d170b27e8fda72d563569b0b978921fb94cecf4b3596824f1c5aab5f4b6c954259d387a1fcf8d316a8e8abd55ab80c57aafb6fb)
(pk 9 33 0x3d5cf6493584d368bbaa456e1a2d1e8dee50f4353d33f3d342f6aeeb0adf69c0615f55b53e57368b9fd811268e2bc9ace7a2ec22065a966de6991b3734c2b4acbe4d21dc715e1aacd3164b406cd2ff324dda4ddbc2d3bb951208e1f6c4d76d7aadefe8b63cd959a29db169d6b315bec6f355c9d42f0f46de79b7cba59615cc9343d92da37accdbdd67f4074fbecae6d6e2ac07173a86e297c1acd9b281ddeee965170ad56037db9446477e83acd5c8de6ab3457d8b63c36228bacc55969d6448ac3993d478407b1caea92c99d039b28a6d6eadec29155b0236f55c5df65f174345dadcfedf4fb76f16d7db95aca71059a1526e6a0edbdbb1eadddb15334feb73d8f53f1e45851988c0fe6b4d810bc6bc49bb49a6f08f1c0a08e1eaac8a58587a69885862d07e2b64ae4ce44b956601a0ad607fd471c0f3ccf37934bb0df3e0ded85fdf399758b24705952c29ea295cd9d21c4782cb23786cd07e6851772974052a86dfc17f99a926e1586ab1530e232383f3fed1d26f1c08deb4de2d5860b729fac92c9ac051d7f4dbc166b69bfa7eb0cb2028e9e9d6a9158fe42fb3fa2fef86fb63b95))))))))))))))))))))
(br 156
(br 125
(pk 3 3 0x8a29e915f7)
(br 139
(br 137
(br 115
(pk 8 38 0x45157dafaa573a672ead26e6b8db1a039b2ffbcfa1db51632dd4fdd73a8098b0c8680effa3c523b16f04fadaa29f80e982e29407365ff226e33618effa144373e2bd9aba30024e1a9fb7cb757736e576452223b3e57d3acbcd90ed4e99abdaa84d2437fca2f6a34acd31bd94c255f366da039b2a9399ae1abcc639a5ff18f38f4875ea0933d9b0d1de9a68eaa546d94a743a8e35e9df6ade5189855bbcd2bcc468db5a731b8ec3611eb4d5ebf5250cdc39c2de863a8a20689a577207e3886347b29c5a172bfe366267b5cfa887ce4ad639a5ffec9ac4f1e9d6082f7780cd6751b6ad86e398f37)
(br 116
(pk 8 26 0x362896ecf95cf68a73612a4d8f6167590a8bbfaa38178d9a78b4e9f6d3145dfd3da8151c9f292ba1c6f0245750638dc547ad986a3be4515e6ba5e2da3d3548a430793c94f64f9d2dc10a51e5756f3aa1c5384c7494f6764d1ecea8e750d99b1505bf2cdb13c525e93a513708d8e0bedcb76c8e482664df115c2ed38344c2cd492b3b3da7c97292cabbd10e472d1966d9d4e9ce3b4fa18f7de62365ba3)
(pk 9 36 0x1ad92d39158c45cafb1d52a8ea053e4d4535c127f664d599d84c19cb3a78ba5666bb7d4738f0ea928e74bba6fd99b3067d2da72cce59f417fcce96746735dce29d0e1adf9f9a7f51a667b373e047f74df57b38e8a9467f399fec1b0f7a6d72cb099f3cab4fda705c1e22e54fa8eb74112b4ab6290e9d9beb374beaeea5ed22cd618020bbd35c9a76631cd88a1da716ded5ee514a7e4c99d8dab6a93abae8769c45f3729ef253e14a6fd8b6942af94d7599d28ece57abea27a7e09a645c351e5cb9e8824ff1c4ecf1ddcfbec503ce7c9ff1e39ae74e3d4213db8fe8ee9adc6d05ff7b25172276d41cf33a7fbe063cf9db1ce783d6e01359d4f22270956af33e1c17df1d3d92a596d0c97611ad0c4c7625bda0b7ca5cc64a7ecf730ea53db029374b7396c5bda3b2cf56fb09a6b0d47bce773abc96ae6305acac54e334fcba8128e795fd283a7e8a593546c266db7ddd1d6b93e25d1318ccd536c896fa07299ff4337fbaaf73a8110b5cd64e3a57d35cb41c16e7d58452ba7e5cf6132cb25beee9e4db1b6bb9c5e454bb33eb72599cd6c55f799e8c9f4560402c92da8d2e967cdbe39c23b8f2afb4cb63afab0ce76b0331)))
(br 152
(br 175
(pk 9 33 0x18445a1c7cd94e443c59b1083b8fb5a5c635b0ad841f96516be78cf6b47a0ec951c772dd7420ba2e2e73f49161c9cc7cf4d946b639f07a3ae731a5cd25b612301c7b299b6a90f4e63e4ad3a1d3ea396e8a72d9465836c711558c98b82ed396dce67b1ba53f041e1ec55ada57d160b0ca944b5bc343db5878a73e2ad5bea73cb7453b24a8d6fa7be544678fba1b34796e8e6ab09e5b247ae938a098c1f6e75d6e3bb6f01bbc42a215c509ec5d9003be338bae3cc216b2e5b62b057f338d052cebd8e3a20fd39e0b1145d455e4113926839e474cff99b6d70571e35f9dde03cab4894d7749e841d885ee84e9cf1d15aace931b72bcaf8acf319ac7ae745e2e6872e9257db28cab1cbbbd8eeabe0b45d44361f35cf6c20b8b28d6f338055a12f3a90da57d6c50627b3053e65ad57c6bd7f4e51960d62b367345b18d6fea2cc52d2e373c97923a7990bd7262aa743b24f27177a2fd706c12899e6d5bd05933e18e4977270d1e635cfb08172cd3c11cfa118fd6599adae7461bba58bb13cce50616f73ba45400ecbc1731ac70ecfab7a8e7f61d04b714e644e83a8abd2d52349c9567f7241682634afba11d9b3f)
(br 119
(pk 8 25 0x870460882662cd934fd9821cf5b09dac271f1b667d99c6fa2becc0cb3c92cfe427b48e42bdf69dde8a0df14fcf14169c459eef2cea4d6418b3a1cf073c169f8e5e2d3bd6af779886fd8764cceb83f3e0bc47d9539e0f82c31ad66540afa0b1a255b1aa4adf9f33d3edf159799ace8271af15f42b2da7e2842fe8e89e7e454f84e7a82ef64873d0afafbb72a7f5d90f828f38ce241e774282b2482c4718b21de4d66d81fe2767ae41fb1e952dfcf39d16df51d9ea974287b7189c9be2107911ad474e75cecd)
(br 183
(pk 8 31 0x15295f1d9379e8f34efacccf6a8560bbc5d777c11c8a352c61c98c2d9786fc038755cb6b72a479b4e6335f1e6d396e8a705cd8d15e28f3d220d49a4cc64897a9a21b5336f6b69cbbaac27d99d2da6ea8e4575d52cf2ae08ce7e111e63ce78787528e6576ca369fa5c44f4f748cfdf6ba0ae84396be351eef310ac79bc5d707b4e0bfd9e2adecf35a6e94c1eb73c8cc44b6b3457b079733629ccf0b02f2f2cc3c066239f3895b5ceb8ac0b5e6ade9741a90578639ebe54b48d21589ecbca6976198e2d95eb85295)
(br 191
(pk 7 21 0x71c5599566c9bd969cdf35d29858c2af66f910affc37c1e75699ac3115982e7b4bcb37c7cc3fb69adc7b41731cde43d95dcdfd6bee843e717d9269a395998c4494c73c7b1503de2877914e3cd52d7ccf71258f98da718cab4a60629f510ca3f4282d569c548279bd63a1f5908d521f0ef82f961aa6f4e68ac20e79c77de2c0ac72ba0ad374888cd3f079e4c67b45598d)
(pk 9 28 0x2a55dd255aee0b9e4f61aa3b3ce5349d18caee61cfd8f7167d8ea3c3ad20bacd15d2a38f9176b229ced525c5eaf25dca1ec531fcd846aacbba623d82b59b9b6b18bbaaf81deb0e9656d9035c81f1580f4ae290829e1c2af6a3a7eade750de17ac7b8a438f95c2b69cc6299d7337cd561b4d92309ace27b6be9fe7bc4f2d398c273a2bc573729bf669a542066b9ca3d83fed661f20ef86916e584ab1ccecb83908558e75146f911983cd50d05d721f77a28af3f82765dde70ebdb4874efbb963c58f74d1017fc5171bc889bf0e9a636bef5988eea2737dc11046adc453f4d558b3832e054f535eb3892639003ba13138df66cdf738b8b9dfcf69c829482f62bce6027b77a29563bcd9eb3dac25832c10a8263679ada696b31e9d1af9b07b159ec33dabbd63596f1445a74d256fb5f871dd440662a63c9afb4879152e3cfb6f86c1959e474e9e09b917ae599e9ee088707c1788e4decdb38b1b4e1564b99be53ab7808026316f08517594b25158cf4a1a07a2952bb4e5dce9154d5bdf78167)))))
(br 112
(br 177
(pk 7 26 0x978238c6ef834ec973b87c672a1468624c365ddf44e9bef24fadc6cb6790d416a28bbd7d2b9ef6a5a8c35568a2d90c3daea2e77d9d5b452ef150d6ca2125d5d046cb21f354ab615b9043e9f432de787a6b8a9e572c97d9171acf355b8ee55a287d26e1719c51b650cf20f355dedab715d6c1b5bc20fb535c35d2fb74e31c9d4b6b79f0eb3cab148ee598e0c7438b)
(br 90
(pk 7 29 0xa2f90e4d93dffdf350218c689d3efb149e50e0f02bfbe3a498f584ae6c76132f329d5bcdf753d9a8ea679656cd74f953ecdf73bec5909b9b184042de8740778bfe5b33ebea313c1e3d3e5ae33953d9a8c6fb150acec10f683445a110241a31d0fabcc4cac875b35ca63e867ccee7de48360d8fd156f3aa1886e01dfd7d5158105c586affd92a25734cb)
(br 172
(pk 8 21 0x517882df63b885a7dbad736504424e6b7ca0f2e256db1aea62a05e12e5f65421fa22a3d36cd52c9b25d857d36c7a15ae5eb2c9aa02ef0db087b33cae6c9c71cf8b2d71d84e697ccd5f57afe48f7c8ee5e89aa962a865135dde27afa3bbfa6a82d92fac592c866ac2a6eb372566d9ae36c6c2b271aeb91eb0fac970fb09a79b781d32e5eb671f61650cd26d7db59c9b7241e0bb36e8b24863b94d16d72ac9cce45f78d)
(br 124
(pk 7 32 0x2f2fbce6905381f467d01ce2fe884511aae27ffeb705a613df0da4c57692727ce5b783725a757bc4d60b62773a0fde788344d9467decdf8b33d3e135dc72c651801cfd31f2895d3e514fcfce75b8a13a092d04dba23ba2c3936e2fd413a18e41ef10d229e84cf613c586c7c7735b25e40b3fff52a3ee8cec9f88a36dacde7b5)
(br 175
(pk 5 11 0x5e78a99d853e690f6343d5bd46e719ea26d16b2b0d0db586f5f414b43)
(br 110
(pk 8 21 0xb625615434b063d95e1570ce860bd5e205eb5ce98a9df25c939d947ffcd855ab8a9a6c26c51d5ecac684e1a60e408b7b78b637926b3d84cd32a25a573fce0d3cee24315c9c846df14275b099a5be1f4b364770bda1f5c9acd343b9d0c36538a4f90f4b1c9a4f61360483e21b0fc52bd9c2bc138bc472d3a1cc6c0843df368a6d7b33c4c975e6758e36882d9b417d4cec91a755dc52f10f9cecf8a14bdd1944ec36820b7c93e4f19f043d2c01595885ced66d1f181cf4987bda0f39056548f1303d45be82771d9b747b82a3ae43e39738ecafcfa31473cd636820f90db5f2396483cd696af199df19ca8dfb)
(pk 8 23 0x3e631cae9fdf31bbdce0acd784e33d96566be63ede41966dfa618e13502010acda56499a7d062bd18f4e340713cf6964e18e96e83033727d36de40bea2ca1cd5063ed3da8e2a83ad8cff51d08d3ebb4870b99f4c13a307aac4489da6420ac17fcdf1543ad8ec3e7b31a8d3e6b77a59aa0aa1c539ec02a3339b4bfb6c92bf1623c04932b8a71e5775bbc57210a479aa577cd056df9f043b70404d57adde9ba0b87c2c93fd9bf4635bbdce59f907df7b7946763467c17cdde1e07d07ec523b3cbb20f0d899acaef63b304f6da9f04eda6de263779ec833f9e291b25ba78c27176f99b221355a6536de43b932b86e8c52020089fdb8c6db393e38db73c762c8bb348d3543d4f9fc89fd5384d5fd926ee183d1)))))))
(br 162
(pk 8 32 0x36da29518436782328acc534d6d38d6743289877e90f9082b8392adc3435643bfce7b36d125c31cd64a9af1e70f7475e270d1be35bdfcd07e772b4e13251cf46a6c0cbbbae9a210ac9dd6d82d409dd3a359dcc08ec5388b4e9fb653b295be432d87c76592e10fccd521fd4827b1525efa7e5936d922f316b87cda6726facb8eeade0b83c2f139d53f0f964b6df355e22a138598a68eb5ce443318f01d9823ec30992a1a075e641ffb08ef9dcdc7688bb41c2f698cac0abcea9a6b0ac32b18b097823b1169c177883c267535abc945474b251ee9045e516a96cc5af3e1c69f83e65150d27edb10f6c591734a2d64587964b65f7569f33a5f791636433d)
(br 118
(pk 0 0 0x0)
(br 172
(pk 9 35 0x31044ddb2293a80a9a3300b118e0cd8bbaff96572a857d1d82cca3d8d0cbab18ab89e31f58173fde726c205a6be515f65eb954a089c314ad92c2c33b2631bfa7826e3b233a3e8435bb8cd0515ec4f1c86c59776b2bb56d24f806c38b2a01b6c2eebce2cdb2adeba335807949f28cee6b961ec17dece3674c10a824b9a0b15c3c0661ddca6dbd16cf7cda68f02f0d13fe47a7df369d14b4303e4eef01841fbf3dd0b022ecefd59b6d30d5177455926b8b30f0a7d044f21a5d98266e653385a8be6cf59b0c8605a9b6f6990865065cf00a0b953e59ab93b56362139321b24db359ca9f4d789128390d2d866b458a9ceac9502be8a98a7ed2d72fa82d71ddf565ebb9a7a0e0f13c89109d5864ecf2981fb7a2a3cab649ab090ca372ffb4df333accc4565c458b0f9123b678ccae013c8abe6d58ca9f3d)
(pk 8 27 0x454582109c5ec334e93674ba159452bbb25a40d69195a867692a7485cf674db87c8b4d1b1b214e2ccae774b0b13396d2f3c63459d8d24b67e19e9165bb50fed20964ea1f72826e2796cf63d67a58aa194607dab64863d39e89652d56149cf35b48b7b13a8ba7561ef0cce57510cccab260374adc1e8f1390c1b5f66d455d257604618fe7bd6037ccea14ac99ed700e0a29d509d3448b3ac791e4254e123f9c2100740b9f3dbea217845de7722939ab318f33c7c45ef29328d223f9dca27a251c32e1ed8aac29610d295d1961ddd2df2bb3c544ee5542e72ad6632ad8af694b47a5ddd59b3859b52e6b8165504c4ab9f)))))))
(br 134
(pk 6 18 0x2cda8ee6d2cc537bcd21e715ca1bfe895d1ca26aeeafa96b959be98846fc2d01c0b2973b0d2e3d)
(br 95
(pk 5 19 0x77bddf6344662653d85631694d21a5c7a9636732adaf9bf)
(br 119
(br 152
(pk 0 0 0x0)
(br 166
(pk 0 0 0x0)
(br 160
(pk 1 0 0xc3)
(br 162
(pk 4 5 0x28bdc62b7623495fbd1c95)
(br 87
(pk 6 18 0xb382598eeb2b6199e9f5958bd3b15a6d70e9e96d0e1aa3be7a7c7a0b57acada99294d5c797b147a8b6ba2e02804d2b738c476d5cacca70ac241ef)
(pk 9 32 0x9f619155c62522300ba855bc7ab77f411d8c18a5b388b3333196c775b94afa15a3c17116d3544694876133edcb7118a9cdb085015ab295f51fee7f4d5208cc1a824acf06cc9c50fb4e635bb127d6522904318ab91ac0856533a45af5319d4e30ee114965571137d764b3579aa170a9179cee0d5b22fb8553b13bff03472719a56ec62c1cb551a088314b622ae2bffcc68b30b4adc3c179b53a2af741a90abba312709ddd39ffe593484ec4625274bd6c84feef18a3dc724e8316d71ce7264eaf045b3270b78aee212ccab5d6e1d753585309e7e096cd36a2b929562b90178a8f415fd1dc5f41bd1a2251f69160397a3a6b17c7d22ba8c6e4836e2ce2d49e4b6660e41eaf5b9c6164fb545f1dd1e4fc10fb64d58a9afb8274facad8ae45f6ad1e3ba0be55ebeadffe19a1de2d398c456ef707c59661d8f45e1853b32cabda6ffb0cf42a0b458ac1f189e2d73a7bdc94d42c5f02fb653b3ef76a9061d163d1dfba0e56ea90b2da1cd42b2e517662141d409c98b70b416aafa791ddee2fe10ccaa76a2a31a08a804951f1457028f48b6bbdca48f85))))))
(br 115
(br 167
(br 124
(pk 7 23 0x2885f2f8d6fef5f3254ba3c28d38dd975ceaf6af18c1c3a6cd9cf08adf8df8193b94dbf12cc52d659952cc757d1b67a470f62e0d1f30a297300d7d9a4dfb71c13cd57b8e0b3101964feda4b34df9)
(br 140
(pk 7 25 0xdb6e46d3a1d460f1d7c4feb8c2f16ec5a707d987dff7bc550536014696717055664718edccdc8bacdd9615664233dbedbf056e57d2f48cbcecc34ea030b2cdb46de2d39c66d4a8a6ff5f18d8e6d229b3d835de5436dfe780b45623c588c76a291d3e9de31cf2e44713bbca9870700efa3af884636dfac7a6e0a91c5659b7f9ce636e7d1)
(br 137
(pk 8 21 0x53bfaa2690373ddee71e6696267b6ccf309afc597a2e1998660333d886a8e69da0dbfe9e77d0cc798f5b4e67578c3dff4b320bac999fb4bd2256fd38077d511ed9869eea61d991984c279de9c7bd1754a8e1a11efb4e5ee785e731d5decf738699fbe065ea28ded28e7a738b326d472bcf4f127b4e1adaa2d33473e5e36b1cea78e7b4f6e1ad88d6e75cb4a2ff651c6108f7a69b3bf561b1130c4c8dd55bcdf8751b4e2dd35d52997ed18669774db58946db73c3d81d8e08dfdc3fb07479dcbedde613593895b2add46d3847a6699a77a4cef1df91a768d2ef9634d7ab129)
(pk 8 29 0x35ce0a8a587bdcf86b1ddd0f1296def57ab9d88b9c2d593c1f3d69da62cee4758b6a3caa2b02a39c41738c22d46a9ecd3d5eae6e1351cd515d4daf26115967171ecd70c2a7a016fa6d232cc3c7b291ef4e0147c8e31166c3a3774e307f7b9d1701b6a0a518f8579e007463563d1056cc2797bd0b56ffa1d50b9bb6e80515ce276231ee831c549e0673a6e040ab161dee14af2bc9a354a8eb1335f5dd30db60da568389c0766fb0e966bd6b17c53a5a2ff7bc5eead3e8a85667281e1bedaba20c92a1ed5bd4442bca4afeb9c051e68ba3cb369e4ddf19f6666698898e2cdbf9edb26b8c9a2b11e6d8df133c47ec0d333a41e5f1c77cd12949de8f2a149d1b7ab516d69d7c69c550e69e95bfa36c24a6d9c76a7b0fa8d2c523a2373))))
(br 175
(br 136
(pk 9 29 0xd3cf9af2e474ccbfec5f54d369e693705c264fc8c525f47cfbd0c71ed3685c9fa57d454efeb98959e9b5d73d9c63617acdddd1eaef44035dce37ca6e8aa6afa0b8688c7a17e18461567a885eeb8ec174fd5e221ada4a6db6619fd36aee7496e6dba6cc4d3c736188dc61bce18edd5856119ec11d5b0b9d776d1edb66c864fc7a832734d214369d1b7b03277a4ab90d6daf14b1077c24a8f7791fab12a18f69fa688c875e26ba87aedd36f3f4257937bd86f9abd584db3988dce535de5bcd59656264d0e8988784e37558eda7769b8f61eb7773c9b877b558ae41758e0f0d30cd69847ce96fc08e85b4dbb207b8cc263860b928767e7679c6da7ed591863b702156d57cd2bdde6d2a9f9df3436e66d62b91d07c9cbbf383d52b4d0c0f1a079c61b63a5630a1d10a57726ed7cc73b926d78e49f9b4d896687c74561a7a471cc6dbba839c7fa7f6e4d9528958b7bae632fbf51c4e40dd36c561b436de19962a39e25837739969e36f25f29a2f30f3fa3914181ae7d6ddcf6accf0b8a0ceb9ccf159e7a11b76e3bbd08d17736159a798bb9e9ed5bae6343e78e88e391e66244030ace31c8698cf2b705cdb9ebc7)
(pk 8 27 0x8a80e220f0f4b2e14cf5ba1cd2033c83d442b45c7222da94163b099aec2c7bda7afb2f13d2c31ab7805a7777752b5f50709bfa5de8869ec6252b31aa1cd17f73c58f01cf43d11c06d70bec271859d0e7362dd56fcf17d04e86acc798c6bccfcbd63854f0e38c5c3a170c73c883d6fc712b8e1c888ed6e4730a017f7687c7a116b84dd443894d99f175f05ccf8f457d46297886c886e038ec37b4221e3afaf8d1aa4ae3a7f2be2f9edfd059ae54112384c79a7e7b5198c0b7943bc43455175bbb20f2313fe73aa2986eec28a446fe97d6b8d75e5e6544e4a0b7312be7c85ea27336cfaf0a8f50ac57c4e3a162cf0ac066913a89cd28c7ce11e2e3a27cd))
(br 179
(pk 9 31 0x21fdbe5b4668a025dcec82d7004e8d7969f868be410e972138d9637bf678d370d1c47507e4bd31dbf2ef862efdb7519a28bb8e92b07868db0fc57d1df787cb7f7a963b56f5c84c3e031b17d1466c3a2b30ad3f00cc4ea4309b0d45145f0f8d71b09adc343f669f8579e07686790bd071bfd598814e9e360ddebb704639e8ba7fcf46519cf7700b15b889b63d0d3e5ae1bda96bd1af26ec2454b8f39c03f61bc32cceca343642b4e231d590a26df8d7a21497f4c3b26c5f32168a281b145f69cd68711fe8d646ef07ca48a940476820b33c339f85ec91387de21584719874dbbd0e1ac4756d8f357a2e71a0adc446fca44a7631131e37723a3559e2363b2889a7eda1f76df621c111b9816f364a2312674f510df888c3322b779467e2f9e304eadc45f7c7156f113856b329a7ecf188d50040f0d23b1bd3b78611dac05de9189466e45d327e6b361b1312be6d0e8cbd43c108ed32f8c50541fb38ee66b952091441796eedad39abcf738d551d3257cd3f09464611e1966a3de4afa1886e6742aa2c2e780f85)
(pk 9 27 0x1abb1d9e1f1b56857717c061cbbd665e91d6e1b4a1bc273cd65e77588349e750559b77bba4a473d156460ccead94626c2eef4e88c367a695b99d9581aaf88dab47ae57aaf6d1e9a66bbc950edf9ab3bb63c1012ee02f9b4ad562913daf9a6d5b1946a404bbc10073c6fc6d88b7987851ab363a55ff166edf42a22936c39cf4b03ac405ab148f3156db1a6fafa896ccbded80c3a3eb7ef118559ea27101475819a2dca93c19b176c720bb5f4b118a5359fa677b9c1a361b5de3d89abdf269181a75af8f30bde20ba1c1eb75ddf52786ecc55d7875b63a92f9cb7609368b7e3fa770b460de98360b7d182e87515486b7e6d9287c52839e2ad700c691cb0a5b8ab2b7a1f1afbe23cdddc52158223136dd05d46fe886d9fdb0e52d1abd842c6fdce0b5114802d736d85de5169250fb987a0f4e9e6cc66b01b9c4fd305ac717c3747303de232ee94345dd3f6fc6e0b2f2cdcabffc7))))
(pk 7 22 0x23b0c2f6052fca3a45693d92e5237e2dec930d2e7b77c79873efb2b9b2280a8ba68c71a494f6fb40745db452ea9767b10ac7a0eadc8e158f444172bb3dbe1a2177d98aa88ee0f4733a9714becd8a88c776b71d8535)))))))
(br 162
(br 143
(br 166
(br 139
(pk 7 26 0xb91752a2c2c131a0f6245ed166fa0fb56fe8ed4736dcb92cf12d134dd651bf9a7f30ca59e71b71c1d36a343b8eea194c46dac752130c02b60b7ceff7fc7fb90055cc41feba7f00773c5a8e5e695f30d2c99e16838d9503e2659439fdce5b8f15bc2cae871541c9e2e855d610a8299cd6da3ac21489414ceb9d59c7f987c74569697)
(br 115
(br 122
(pk 7 20 0x1d0be4c7a66cb7e7752b8ea5396fee6df9888749f79a0e4a7f0d3d67784d8b9ef4bd3d75bd812836dd1c6f184cbd828c79bb8e737cebc3bebedd8975df30d1dcf07a929de34a3899d43aa0c57da3e21bfe7cef4635ee3afaf93e62b1d79ce3e9f6478c1e1a87113f8e8d8c71bae38c53eb4dce5f)
(br 112
(pk 7 21 0x1dc2f1eb1debda5a6f96de431f3d5f99072ec0a9dca95d7b59723266b09a56571acaa8e36c08243e5325755a6c2e57cf245cd7b12e3bbdb7be72de03dac57133e37f82486b37273d613e73dc461934dd71c95ce4364cb)
(pk 9 32 0x1f35ce24f991ec4e4ebcaf96624c498faf0cec8ca4e578be6198b95a44eb91792f8e54afab91945cb11f5ed021408ffadff13ae4554c1f1a540b3dd44c2c8657b0dff12bb959b8ebb790df312c861ba012e8cb5feb5424b9bae57cd073d7725022604ebfb25423675ff7d412bf5d02a63d6464a7f764ba6d092dd7153bfe530f89750974a7eb7cf0cdaaf1b42c33d65f0f94df327626052c61cb4b7a3cc70586ca5681ebc25bd2bf5a8141c537d10797d992bcd0827d9225f33b366e077aff584df529af37cdd4281c30a6e7d657f5dd9224579dc9dcac496c31dc44a6e55789c341e829123bdbc272bcc7d6c2dbc16faa0741d7aaa77cc7ab495e155d2538ca7c70ebb25d0d0f57cc865f7af9fde2f4b918ea04772985ef9ede5cb14b396bc964ee38be169f40bfd6bd0f52374685f37fc263d7ee3dc54c764c26a05ff1b7f87dcaf99d94a1a75c6cc62796c47f84895bdf6e863ee7ae592c7cf1827d90cc8ed036566052d0dc727dc901e2575ec30b09912f990c56d310e2a4a1d3764c63afaf989d9e966909825764c650bc63a07332715f5f367a5b1346d630df23b8ea6b6d09e49efcca0e3b71cc7bca68b89dd5e7)))
(br 121
(br 235
(pk 7 20 0x3dcb6cf118428120ac1296abfb4e84ba0bd46b6926230082178e74242e23e3da1d09fe947042cb2bc2402a3258bc937f4c315bc6c0b9355f0acced30f9fe57868e84a1c09c324cef232cafa0c55b2394215a5a623b9cc4db1e158ef71dd76adeb10b9f3745b28f6543bf8eb4b30da62e6d97817abceb33c7272db56fded31891cd9b7dcb72a50789)
(pk 9 24 0x11a8e7100a1c1ffb6df3ceb2b9b7dc6d00708f9e3423158ae442bb696665884ff4386ae823865738bc483e2412eb997a8f50d313a3adc72eadc1287317f3628e7f479f5f4d6eaf18c14624ef7912778bc96eb3abf2461e6f71a6c5232974fe570f01fa7d90e234c30f7bb6558e4beb8f1bae976e07aeb241a4b716783fbc5be1baff525bf8948507baeff1c4e77f2ec386cb2c74d8481ec3195d92b91e8c6d67a597a30ef65b8e0f4981788e376525a8d7407ed5b95ffa6dff99eff361b7f0db6baea3bfe3b41c128b8e29634e31ff9e4ba33fa7a8f528fd95b0e2eb9fe158f184dd0ef13616665d19264afad9c60d7f36f31b7069c42f1138dd72ee7941b6bb23e1e63c6db4b7baad5801cc5926ae3c3cebcd20f5159d654f7278db0297a9214d86d44ba7f0f6ca57caeda5e7ee51961b6cacbd5bde2a3b6848ffad0ae7d00f236ca5b749b6ac650487d4437c779f5ee6caf3eae94195c972beb322b81))
(pk 9 29 0x698b2c26d02b75593894da64383c8c87133933180ecab567f9c4c6ea3d56c2dcdcff8f986f30af39acca671b4b41d2e553b2689a696e6e5042fe90ef518e29deed9546bd2a132188ca6710fbea0931b215f27f87af688ce232a4ddfd5e8584af089824e34afbc40f7f40f31909c611db889878e75c69feaa465015979538f9eb6d94b73187dfe45e8cc3eeea08f09d81e119d9eeba1def528f2141376786bfb0e298473183d4e2090583d6bd6455fd07e3a75f3ffcc9fa96e81236ffae3993f524db2afae76d41416239611dd09fe872caf5ce75b3c7cd3624b1583f39b3804ed965ed7a4dcff43885a4d8fe87263731d79f49396da239b73d0e1f8d24ad646d690f0692bff92cd2649d1da5bcff43bfe5bb5a108eef6247a8c61ea8764b6e8fd18f189312af1923a75368721c7ee4cee67592ef43d48723bb21598be628a0f5e3b69739ff1317adb5b941bb26282b9c26fe69a591c791e5434c6a5d484c9715f652148afbab02014388fbdf71d1d48c2adea2300b02091dfe95f0d1c194b32af57baf52e15b4cd6211b2a0b28cbc3))))
(br 161
(pk 8 27 0xda85099a6e2e7059d69cc98b3495c1c84e2dd296c4131580b28f45ce75f54b3111348a4479706d2e74be6dd699758975cd6742cacdabe9e2ceb6f9a442a27fa5c7540bcbbbc3af13723c6ff3a08527312fe18275e22d6ed590d44ff61869d15e85da5b438c4eb4bb6fb8a3fba5ca6436f8e63426fe0a66d0ea38b35af4eb739ce23baaee85e530589ec09d63bbc61de6d5bddd8b29baa758ee0b7102da44315884e6d586e88e72e519638f6a50da8e7c3105b6b8c028bb3cfe633bd6c532905d3e1d755132872a277ab8239c97c0510bfe13dcc2b4b8cadaa909)
(br 139
(pk 5 18 0x3c6e68b3892b214e380b0c26623b1b47f38e8262b6d510d)
(br 186
(pk 8 28 0x237b92a59fcf6148d92ce946f627947ecb4984ba212991ed257808690ca9d50aaf79c37c70a65c582f5fd9eeb89e2fbd5ec4a5c2b22d8b4c7be3885441585a7cb25bc30aa5bb27b4b95bfaef771d443c8f0492cdb8e3f06372430abfb948b0f0d2d8544c2fef22c9dd2eab56e392da53e15b4d2ea2d61b30f3c538f1ab9b09c8ce82fc90db3ebcedfb82f80e39f0da76f84dc4f7656e7f187de6d8c44e47579fc4f8b08ca40dffc2cd6673164abc37d0a039fc4f9706c1676593f0e02c6c3dec3aba5c816527f74a0ecf7552ee318b0caedf015a738c36f0c4674baf77644f5b9fd0e421d3d9d80f4f9ba220f46af2be2cb67b1a078d84b8e5f)
(br 101
(pk 6 21 0x12cd98a8c770dc35e64a1a5c72f86d17fd0e430ee5c7552c215815189d75503b4e6dee5f76437f18c713c7754b0908e3ffdd4e68b)
(br 199
(pk 6 27 0x36753ea385b4e8b8a9c8b600e15f8dd526eba58ab7a2c36458d9ce57a1789fdd97c6c0b7def2be1b4b0f4393e212dc2dd4125f0467b2fb03de5d39952764b530990e65)
(pk 9 31 0x107d323a8e7591f84e33a82e0b38f2e10aea5bd452da7775863d9746c1209c563c16764ab71ec68970da42a238f50bb1e1a136f929fda62aff83dcc5341ddd619a6e79e0f71e55dd0bceb25148ac0d31e552de71a1ebd463bfe23a5b4c6d88f63b6ca7f0eff4deaff28874a32ec4e1989238a816976264dc33d1c90bddd36b11c5fcd86ebc3a6fe4d1c360b4ba5bb2715bbb61b719d980e29cf67f9f3214e34071da2edf51c9f2a520d18986166dcf167382c55d913d8151c52020d26e898b3dfdd3834f2e18eba0c890bc3a6d29626259c674b64abc365c5e85b9d16d3b25ddbea03919440dbdd13a1d8b6f88c241b3aa236e18f51d74e7f6059eec89e29210a9ff8e357867bfeb65368b8f6541e34bb7d560597a8e9f3a80a47b10ee5c7f71804efcf0e262f6d315e59fcba0f009873e521a1de76f60f604560384bef05cbbfd51c2467953f99e47c703ccd87abb2758a71d7b6558169c521a420bb3659940706deda6e2b7015ff11cfee7009c6a3a7c1ee3b3ceba2df5b0e5867b079743590a3675872f83b874595cba1aa93161b098c261d523774e4cfe31da6d58bec35b67aa5165494c33aa265)))))))
(br 139
(br 161
(pk 9 39 0x1a70565e80e4988bfcd52e95d468751d1e0b084ae77604737780abc71823c6941b43808d394162141531fef64799220e7402ee926c951cfeb710c6898f7ce3dc5b984bcee21601c2de3ad309e18f1f1c1ae79a1d1066b89d61a6534c05c6975c706a8373195cb5e1b2a72c4132b5d10ca3109d8a0e2253518b6185e19712c91dddb131b253f9e3413bae3461a624d73909e3da64371c7a7f9d696970ac4259fa8ef7b4b9ccedbfd6cd310a09c77b126b64a0b7d657c7f92e1a6ba2b72e99eb675a6856fa988cbb42bcd8d04dca62933fe60b85dc128f3837247fb71121d75460093dd921dae1ccd9ae8392622b741519d005c49431c3fe896f3cfeb764928eed1c659c7c31c715ae7ea1ff36ff7652c16e393e9d434735b61b9e3c4173579e826c33582dc735c2b3f92beadb1671ce71a65df)
(br 166
(pk 8 25 0xac84a3ef109265bf3a5cebadebc32f54a3270cb05be9886b8081f6ee71b24ce2eb8d5779ef1ce3b385d3ff1c56043a62b02b82dff4b586f51a6fdae64b54746adadc75c995f51c7748db5b3865a331253941c6b858b350a3c1d77d77be51f6edad5928d7e3be669d0550a0e536de72bfae9724c6dd29744965c995a695f09b6be62a36752d988f42b5720bbc95f533a3c7a1324d0c3b98941a2365131ca3f5208ab582df36990c43625b86562afe3816e3b5c2b8b)
(br 101
(pk 8 26 0x7b0683c22465ded0569cf74ccedf92fb54621256df1b310d7fea8da721865cc64f39945b9f0ca14dcd86dbce5474fea5cf6a34f8c7130e37b3fa8dbe213384dd22b06549f79c713e1bafe390cffb276f7307b1274e11cfc729ba0c9ddd38f7d3baeb38edf9be6fae5ab67388ac6bee6bebfe5319cdb0cb9c7623fe6fe7dae03d9fc75f56e626b908beb8e422a2733abd90ab914f5615b9d3e71fbcbe9d6d3132c10d77b39a8cd3e3c58f63895e7b4333dcae390cb2c487a9d6ef775ced749b8d778c340fbe821726658231264fcceb77b5c43271ce4dddd1ae375e5bae56cad3cf905fd8607aa1b3d2f687b733a1374d1)
(pk 8 37 0x1de0d9ffc94ac6add9e7f805cd075f46bb7e0b9f1067da65427e10e70592ce16dcdfc4f8dade0a525f0d1e774428399441f8ed3150d5f52e0b1093e65228bdf06be4adc5b5333f2148b0120c9bb4dcc6578b8e459aef14b8cabb9260b77b8eba028eda7618db8864f607fdaea66fadc35f7f3db7a8d079f37e5b993e653ff7d2dc65a7821c9752ef649a3c3e50d4e2da65e787442a8f1314c868b3984fbbf6ecf78b4c32133dba98f3946d9020902aee6c2f3eafa016dd7c67547abd51639add74239a4c672da58851e2a1939699ec765d5b98f39b20b778f65da275b0c8265daaf14c3c2b38e77))))
(br 161
(pk 6 23 0x360d6250d042f39a57cc50725e2270891cc5409e3d506c5cf1af0907382126b17c1629da025ee1c57b1f734c78fddded78b4b96fb6134f87e5d4d)
(br 119
(pk 7 21 0xaae4feda475f5be3b85e6321c851e1c73e3a34821799263ce8f1adaef71ae77078c9cf847b97dce3b1d51bbd055211c048cb9318467783833161aa5f0d7f4570c5bc1148887e4a3a39789fdb4d63ba239e0879c7848572ae70b)
(br 115
(br 165
(pk 4 11 0xe5ce71118f6436ba3604ae7bbaab7a1cff)
(br 140
(pk 7 25 0x886aedd025de4ab7152837537e0b6781e5f823da9addd50d156fa2ecf1198c14b5e8be75e72810290412323d94d8609fa9dfd701ec4bd8674c150f3c7ee410f3f76b00271318ed9e0bbae1af66daf354864dfb4e96a2f7119af69ce2773)
(br 93
(pk 6 23 0x7784910e8043c74aef65d37a8d1a77cfe51889d4fedf765c769dc69a5196b71ecece3bbd898d9ea91ee1c04bd9fd2dcead0addc7113131804359e6e0b4ce3b5af3)
(br 75
(pk 8 25 0xc45dd388dfd11cae871d8e834ff8eabd07b7e1a48bd7de7ff71bfd31a68caf568688af092f8c4bbbf8e91f5f1fe178ff6fc02a37557d048f5452c2ad2f6579bf05c52d278c54d6e388e7ff70a434762af623251fdd7e1c9a5fade4d6b9c71ef3446df9ed460915823915e617a0e7f0f6010bd472b9d43dbf51349eef1b7c1758fba5049dea26fd3f965192be094febc695e15a831ed34be18912bf187b69c95af12009d79c4a2c9ebe83b3d63be6570df70ba93eb8d82b3a24dfcd711b12a3711fe17c2417c24d9d43b46df1d5288c54e737ef60b390be6bf5bcc4cb77928a88d01cea013d85f0905ed)
(pk 9 26 0x177116b1d50bd05773da7e77de9eeeaf15f43a2b26aee15bdc2f1127027ba1e313908ef19de7b0cadceff7e710c134462ef4b51b91a7a8deee7920d25774a2778f792a30455be5e93c3c8ff709e6b4820ec2c43c83de38b4e497c43068a98c95468235586f4cf7b6217ce4f1afaee905c42f072cd1dd7540fb9b61df8eeaa8c72d238ed30708eb934f7c9752d7d7774c09410f57cbfecf5cb7c944b0be6be62f87aa077fd9feed3a25c9066b7c546bf7732811c5ee7e15d789bce739ec761a5d69c1ecf31aa433042b69abc093aadd88897cc2f51f74b2892ce6f709313a9eda4d37bb5ed0d77b1a69ad75e03d0e4dc0178c01711ef2f03ffa1ff46d2a3ab7b024d5769c9446088692e8e4d7505ff206dbba78a3b488d931a73cc02ef710d336e4b77f1a456dfaf05d9e2dd26d6f4b60584ea1e03d35ac64af7bf747cd51c2f38c1736c9a52f99fd9e3b1d318f6320cf1da6f8ddd62688ebd19fe513fdecf1b4e4a23390f16900856c4bbdf2cf38c69e3ae4c5ec34f18d735a7820780572bbb0249bbde37a5d5bb3dafa5bd8466bbc53f67adc727fa375da76f92869d5ef0e268cf386b719a751cae833414f34698c47b5bf)))))
(br 113
(pk 6 25 0x54a59d6b76dd1d35d979fea32b91309aed26993e8a77fc02bccff09bdd7a4bb5cd4fa08c8d6e395d059c97476fc9311dbe36e915)
(br 101
(pk 7 28 0x624f3ed2b907988c709d66fd2e33b9bdf5f1af9123847431ef68d2ea004c75f38a5ce616f19dd9f751cd624239bf625b4ff1b10a8b56179d64373e987febed362486a34f9d46fc88ac6a9bfff862471d85ee71aa86d5b8e3dcb98d2decf0ad6c67279de6ab4ce6a3517753e2fcb2f587b6004b6df898c9aee9)
(br 164
(pk 6 35 0x391a65c10721e5f1ab5bd5eec88e8e01371d37af94e0a6bf1e7f6b42f765e7f90405a605da73fef503dc46ff0cd5fc625c17520d1aa434ebe82ba398fc1bff31bb612870596c52cf15)
(pk 9 34 0xa5b435ce2304736e7189cbfed588504761785f4d034cf9b44477320b485fd5935ab3fd1e69225e9a589870c9a539d5ff7bebe0c773d16bf2e158c97311dff1eda526e7563699ae19f5f9635f3b8fc22ed83e8c644d2ff48698eb35ee97775af8c8894608eb866deb9afd7bbd7776c621e7bc78c5041ec321bd934e934a476232c832636903e58470b33e10acd751b7e419a757771d3e710d1b36c723a8360b8fceeb91c76ef0bdf3c25d2d873b10ad04ce360b9b2b9109a7a217bbdf3c2591907391cf784f335f3971c871ee51de674fabd643d501d05699ec77731cfa4239ec723b99c7b754b83dc10fef30e99d79af707b3be1e91097cd7059ecb39bf69009b91f35a6e848eecebee9729ae5bff841d7cbf46146d2193fa5f5f1d6d649ee6beaeda2f869377a4a7f9ae39ec8635cd2c4a7e536d2baa4fe226fddd71d3e233df49afb13a85151c3d2be9376d0d1d4f88c6cbf0453e70003d4a1c323a0f41693f816f83b4f74437d21d9b534b22282d2234f86546671d2f85fc9624c4e4e615cb0e7447e1bf35e68a99687119ec9632d2238ee82c60e8eca6a31b41e70fc9797db09)))))))))
(br 174
(br 96
(br 137
(pk 7 22 0x93cf3632ff8b11a85110980ec5c59a7b09aac9ab71ed5cfe5b1d294b8522b068a5a8822394ddc3b2320b413de19f27c47359f8ede9b5f092f4bd29118d67ea1412f77648b7bf6df227a7fbc49a852d98d772ad3e8a9fb08263c7bcd4fe58558cb393f26bcf492dd93d84c75774fbdc323dc5b482ac8e699d9fa5b0bb28f01add9e7b4b96d3e090cbdccee9e7)
(br 133
(pk 8 31 0x20d02d3c2e70db5238137a5e82d6e8d4d092b0ad3a0f3f15fdc9ff29748bcf3a83445041e7901a5c6d6e54d21b1ffee63253a9ec7f8c9d6bb87425043f47a5fb61b2192b31869e4ba826a4a9fad8323570a797387e8f0acba6a8280e63259f03aae75334167a246a72bdd0432532cde90dab7c89c065b579287e8f34cd02a5539b219ed77595b0a7f1661194f91cc68f3496d2e52e94b50a67)
(br 122
(br 158
(pk 6 17 0x5ebd83c537769802aeec88c650d62f084171956594ebc2904e9657a125ddce6a16615b2ee6c3b3e12b8b2f907945595)
(br 136
(pk 8 24 0x354a130595e2c8b3609b864d9e34c83fa916578a553b546b8627b0a1e3ef3caee14c51d1e35be142ff6c8ba65e883576787dfe098d87dec291aae569c42fe9d6579aeda28d9ef08ff1909f9c593360f30ab917fd699357a4594c5738d70a7b22c648b189b841a5023157710655ca791b04ddcecf3d8643eff3ac26021064acd535864fa1f67ad820ca67c21c5a6934e883108d9171722ca9c8b1926ffc8bd30ad6675b9d7a9f09)
(br 159
(pk 6 26 0xef820fd1d663b9146435efdb31b9e2d770ac1ae33520c5c8b9a592d9d6bd4f9123620c5f)
(br 140
(pk 8 27 0xff016188c6cbd1386fba6e8278b6614ddca67b1ee4f815790c5069bb17a60b6f5542eeabcb2433ddece9e7ac377085ee9c59dc8a3dde8c84dd7f90fd6af22a2d850ce1ef0055f04a99f0f73b1486bba08a432974f82ffe00bac195b0e8980a85a2c0552ecbfe7f35496f41a12a129a2c042727c5570bd0b3f92950a97c5384453c8096c4577079fc527fb4e4a633666dc15d31d9f0f3144f7792b5b96cd51ac3004d51330bee4f91994359ef8557c59642682533acb7ca116277fcabbd17604befeb0cbb802552e36522b9dd7ac21320c0ee79ed99b84dd472635dc44956e7f9d65b4fa8e190d411f)
(pk 9 37 0x19739d0d07b51d44cfebb8652a5be9cc606a0b5552333fce39f0aa5184655c334d0ca3504fe8265a3bfa3adb842b3cd31aeb8ffc910956040b6a9a740b9f09fbc27698aa70b739955f8421759dee3165a6ef15291844265198a058ca1a5957bbd77015e2d388432bf929fe9f5b8f857017807413fc0b0f5b1f36ad30caee29c85064a61f1ffa6bb95c4f3bb9404e67160f69ce917b7baed59d7f9864452772b09c65bcf4f81acf8b2a590349fbd5e75fb88c0dd0aa56d30d18e86451d5cb35a74f91654b64187556f1c9d0f84c1fb73f929fe5733e288d055e22bbbb2f63dcd62d5ed3219ec775b88cef3521cd3dcae320ccdd1a8d5dc41964b69f19ed4327f25738caa396d2e1a9f1f3af0c3a3aa74893420f57be6f70e8c80d862288bc4fe6369cd4ea6b41679c69a741eee9d5dbd5f16615d613f793794615fe3286a8ee53d9d6194fbdcb76e1a1c2a052fff075d45577666ec09ecbe00a6af58475e695619ec3ef25539b)))))
(br 146
(pk 8 36 0xf5ffc2f5a8aa3c261fec96576fbc5226db95dd4d6031d58da7045d5eb1d57435a709f3fdc6acf1f30fea09fdcba553fef3dcff13c7701bbbff34ec3e712b53599d08ddc15ef0798da754acd6ee70195dfc22aa7431759e2ca15fea6ab9d63426351c9a6d0917dd09c55d5770037ad93ffce264ceb557877629d4d0bcb2757ff0b4e15e2fdcca5e7ca2560ed1c35d77cddb149abfeee88fdd7721cb0d94adff3183caef761211ee6ae575c879788bea1f413df9c33cf09bb61abb89e237b1b2174e347f780a83b2f0d5d658a400a4decfacc219bb0d4dc9fbd3f22557dd50063c3d3fdca954ea6744f1fe86bb9ee658b72b482b174c7ace8694d5ebb8cdd92b915fe7ca84c20294342b630ab9ed05a721adcd4fe135dc645d097487e67)
(br 134
(pk 5 18 0x2f906961dcbef9f704896419b23e8e2ae7ef1c956cf3d8a72e630fd04d67f)
(br 125
(pk 2 2 0x4d4b15)
(br 158
(pk 6 31 0x154f17de8f1816acbc577b0f51182c6e2d5e7f13d1e13ef7fc2f10f9c54614b35598a9d47b9e2a853acb66741d56d34b8561532942cf8093a7f21)
(pk 9 37 0x57b696433187cab410484345f58cac2595f53580c547fde8830c8473c6a97d7709adccf0be5ec57fa58cfdc38dd97bfad6ebb8f956eec59db64f2820cbf1e3b655a08523e6b161062a829f1991b357922d1277794b694c0a5b48651b4784c729d290ca5d0a095917ee8aa9099abfa5d2d8846c89a049542be68f13c830d76465198968f3a2f86bb2337b939a668123aee96c3e9f0e9565f01912fe05f15d8da73dc588d3ebb8d84c833386bb27f1944d559e5d975d28cc3209f90a8ca1f079c66a0ffb974897c9a66e934292a32868ccba750f78b6043f148b20c3fdb0ce2c7b8d0f3b644ba132ccd8e48bc207fd6d969dd52f86e6852f619413994a68508b8a20c6d84eb10a5a693de942a24b3e57c9d2d9a82f9069671974d5ee1f7f0e33a453286c9dd93da6eddc32c11dc153a36bbb482a74feb38f3dc6c80532c50abddfe76c89c6233ae663bbaa9ba5b1b224d5dd4131a6e7820c7d350528baa146e7c7fe69892f91f159ea14b69f10acd5616394beffa59b2b32da0a698c772acfe4aa165c1d27da88c6d374834b84197cf603ca9fdd5e758ccfeecb3c56e7))))))))
(br 84
(br 137
(pk 9 27 0x674c12beaac06bd59832474bbb25eb489e4ac0c9b7b7fc59e1a20e612ab64bbc19349e9bf860afb62aecc57a207cb8322aceded3f156532c3b0cc7855b396e082c97af8093d6a114f58615b4ebcc638bce60b77566032187b7a5e832abe507a29694fc3d592730cf57de076d29ad4868257454fddb6f88dcb2c45a3862c1e8ff1ee19cc8b34891efbc3bf215ac9bb0c5914c3bb92b4e633db0a5631d047fa19775b3b72ed7d44ced61a4a4196fb586824f68a972cfb82b049cc5591dff47a8a7e3db482e7c1b64984e6ab6190daf9c612d31189abbcb349ec5611bd6ff8f501cec409476be4336cce9fbbc0697a24492f9504165935f48b63d4f9aa3d45de15876d251133d632175cc686c873f1ecae698a1e93f5b961d876d28b2e2ac3b71a7d4406975b83d0517a4158e91794516582cc3ef16f9455e131944a3155c40b4a2da62b81b7d1f3685)
(br 122
(pk 8 23 0x16c6530aed8497a9a192bc59d52a0ae14129f0c8daee15b522c6c567e3cb7d1ec3f722c6ca48a6fbfd770d3dbb69f96d3e6ac28275f1afe14f6256edbbd8593166ba206aadeb04bb6233d1b559653515679e4ed94bd623099df35be3bd56df191d7948b35d7cb29f614eb4308b892a9fbc2b195dd59c582cb22bcfcd4df35d7cb69f2f7dc5d9370a09d59ab6182475cd156343e6ab73cbb269baa0bfd521957349b8601ace2c8b1f7cca42927852f6329060a48397)
(br 110
(pk 6 20 0x77f300a7c9c3785a6851ad64971ecf15d2c7c34d0a54679a1be972984246b3d7bb9852e920c731f8cfdb)
(pk 9 43 0x149341111f7b4a64c174b078d3eb1a60e7f019aa8aea94a8c596c3ea399c423d97fdc0f5dda8dff59fc5682106769f9563d03620c34f7cd41cae393f856ab5bb7c9bee59f6e2c3eea83716575dcd744b69f411099d28f7691f8579a82558d0018573483775893489e826b2ad2dde5fe9614395a62f5f1470a8a2f9fd1671a0b7c1bab1d837b66530a3aa07f4cd598563d61a2c34543ff7416be9fbb61fc835585f3b330d67e231b154d1d8cdeb2dba58576d3e1fa182ac3b2add202fa483195444ad5d90a36759ab73191686df6976ceb4a1a6b00acc2ba142f9a449e14640b26bb9da6bb2f759a58b76cb68a034faf4b21d8ffbcfedf1a75f1942b17c7ac29af8bebb805d7319d60b87e159fd3f35411df4864244fc52e51ed109636ab436ad32da7d1e3b7493f156fba45593fa2691ea2cf627b3cd454eaba544e3671ac4c3251749296c7c7194a19d314367607de74cdfc907a7eacab1a4b2e85179b25561eb487a9455952fbdef59652cdb4796dd20ce19a2090c35d96f8653593165b0f9a9646cdf765d5eb3f8ecce8f1ea7dd212779ec8c57c2bdcef615afba4763b87c4ea23f73))))
(br 78
(br 137
(br 139
(pk 8 24 0x2a13dbbaef598cc6cb215adc61df430572cd44cdc8652359ab08987bce037498639bb6b6ecbbc06636f9fe59219d81a864bd595dd9357be69eef5dccec959b0e7e4f8a476e78f511560314e1a21f3bbc7ac08c77d4ae454fdde31c0505462c1a5b45b7c8636595b83cba190084c353b223abba7d0515a43d0ab4b3596f17a4ff319051540b56aed28b15f9cb28e92f9e29057be7cd9cef3481cd)
(pk 9 34 0x166838cb9d508857d77b94197334d0cf60312def84c72e7288c86471cc2c198f0ecd64ac75051ebbb48cfff34dfed7c23a682d2c95b56c3a21db51cce7d7dde035e8ec8cb498d662ac5636ab199a799d7a7b1c96c4436d272c1c37dd65ef9157ce25d5676a22ace78455f78b67a34b64c28a156aee537db3bdcedfb337f5f9669b5f2381ebcf1e08acc2b07a2cb6a120f77376dac7355b24c785dd1d77b0c16d7d1eb315647356ac2b11948ef3a82d37388cbac91c817efaad2cf608eee76a241116a112aca4beb080d2c725b806ffe70ae68ab6fb4dde44974464b296782b9ae576d0c1db537e2b4e82233d8db48d580abd43376049a958328636c34b578b0b2bd14a3cd632693d9862b5f1ccd2edc11562b3505cf8349b03556356c9c6a3ab796d7ae522406a33469d7c24ce5905974d6b74147aefd2229d4121bbdbe3947a5cce1b458ec524a5d69d2ea3a09eba5d92ca7cb73f))
(br 122
(pk 9 28 0x2f876d7c424a0f2195cea121d9fb7ddb1e9ac013956747679d5f338d7d14b94af85c30b78a70bea26a6c6b8130b04571f2f545560eadcdbb6df01acc3e2ac689e3309eeeebef58f9d177bb78537c56e543167853b627bba39450ad56d7d84c2f393ff59772f8ab219d80c262c1ad7dca0b398f4866b9f086c29ce731a0d1f07c24f9d164af62c559b30bdd4796cb2614065f05e98093581f85058ac591803779e465ebdc28ab7c6845db36c91184653165f4be6be13ee358d5e14ab2255ea6b5b9b628c119b0a22296fabd5a686bd0588f55f7b95ee05f6ce735037762c5fff809a3cb66a4f957bb083c69dddbd6e3be142b0cbe62242446df1480cca30cea3c987de8f3644261de9d5037fcbe17d6447f3eac8f764b2866190c7a9d8ca27b3c268af723c5f252bbb20f1d7b85603290f9067b9d513fe66047cd5d973773b253f6fa08641214a18f4dfd7cd65397)
(br 133
(pk 7 38 0x6928a7e2790d3f04b6a047735592e52985ec295b4cd4548b091a62916f6359d84ac4f34b567fefb3e6877d2edb980c69c28e694ee80fdccf0f53597c8a179af0c4fa738f025d630cdf2da7cc62ed3f47af79da4eb50ad367b0acddd32d661f9428245621b942f29bdcd6691ae6cb88f3ace0b)
(br 125
(pk 5 16 0x97a335be14f7bb69f8ec54d24d4a5587dcec286465)
(br 112
(pk 9 30 0x38c392e95d0495a89fedf6793762b96696e52ed86e7e1c8dbdaacd30c8af453f1b1af592e2ec2cd3965377442ef5593f6ff3b0965164f86ca6c37d77b597d25cbfd48255a7ed40d5b351f1ac2f29e995a88e72985e6cbeb2e4b9455cf25b1ebbc1f2cb3509841f9612b974faa2e01d6e1be91d6eeb7c2f069a8ee5b48eb1a5865cb2e91fee91b6b5b87cd089faacd307e89a65cd53be2c2ad5d26aca4046927edf1b176291d05be629f6cd90bbbeaa13d8d3d91a7eae997354538b777aa0d9067f54efa8ec54ea1668b4831d56b61b6a4bb589fb7c325755e986b28ac9d3dd227aacae26156d319b8d01b90b6565ba828f3582e6c96c943e8f9a72c4137161b0af06a9dbe9f27c66e6a754b35b8cd31ee8a9a1d0a3bd0540aad3f10da455bab24be9e83feb157f31b351d7691d6fcd1d848d5fffdcedb7c762a82ef7ac729a4323)
(br 134
(pk 5 24 0xead161692fa0e6736cc2e33afb9262115412ad428e4c617e3c06ee9ac9b850ad3f)
(br 139
(pk 7 27 0x9f952c8ee4ac3e1a44a2ea38edf2430e8772da40d62502f79d70c8674db6ae2c03d37292e3c1ea8bea92e0e22d2c3d41ecf01d1698cbdd34e2f03ed6592aecc69210da7d77970ca7585b9c2b)
(br 136
(pk 7 21 0x1bbb8ac5cb4b9adff1465c8328a19b6676ac083976969c781366778c917853a10720d7777a0864db2fbbb7d0c30262cff4f96d47bc46e56acdb47b4b54ef2119c5617944f40f62cba6d850d38cd6ff99c5d9a788dab4b8879ceb)
(pk 9 36 0xa8559e9f2d8d30c646c42671068a208ab3cc33decd5ea82f99adca397f5db3307c25771d966f985bba7790676cdc599c107663306e14128abe9aabb8bb36db7a0e037bbba5f01fdb75867c33498d84ea961f45a0e06c5a5a0f856af9cb32191635fd31a09a916ea9f3adc60765f5120d85213a3b7de82e710bdd85514a0a97c7b85aee2fbfac27f95cea827b950bc3ad2190792e1412033286b3652618ac054fff78b7373acb20bef41cb69f09b95a6673da592e2885770ad1e1497dce091d9181b65f3af99a5926b157396c9483970ef3bc3e0119fbbaed3addca1a19c2859aaabe1929bfe96e7517cdd54121b4c4f573bd650ef35bdc2be66b2568296d5e78162f8b339ce350e8cd177b5665096d2f9bea3911c5b3cb2e56982dce1796c326783832cf0583c7bd103106348bd14be614a863c2a290841841fbbac20d2875f7090ad2e3b0a4dcd02b10824871e32ef83e2ccb34d61b3fdc83ce2227c5baa23699450c13853df94c2950aceb05c8b4a671d8a5be36973d00b576de7599d7747a0e21154f9d17c473f)))))))))
(br 72
(br 137
(pk 8 28 0xe63239ef8f4c6a2b306c9b73b25db1dacdde132ce529be991ce51592d146f88ea259093dff93ee78f26a5ebe0b2ee9f824f8f7dc2c8ca5e78f6692926b539c766a962acd2019dcd0d4ef024b293959e867748c11cec37ce2300a2b3dec73cd1e9eddfee2afb7167f4e9fea97cdbe0f2db2f31baed59aa17a8a3c474bbbe29cc024351ce555cfc21825890d61a5dde322656d7cd4d3bd7b82d1e030f66b38732ac72aac89765a42b9ad7d3f05b3d1e83d22587bb21969be6cf5dcf23ab31ea2d3f14bb61eef9d54fe7ce9432ce5c4bd9b0c164bb49f543511a4217a442c2ff87bde1a8f774e58b0f79c9773558e99737c76961947a680f9d9e85)
(br 122
(pk 9 36 0x957f7453daee1a9babeace2dca45949f3d3153e632ebb5f224e7850be769f8ae09df02f8cc5824522a82159cfb6308270a4639f0aef5315c77e129856734d8b559be45aafba4d3df9cd32fc7852c28f0cb7da65315775de3b11994e74d2cd1659f7b9452235ddd704bb6192af0a2139865ee855c5d139f5f17659d583b677de290cbe613515f5becf1ab850666b121cb5699892a69f28f7af856731ca2767169f2d9650c739e5efafa7cd4f630ebe1a331b774ec2b478a45446f98cacf7790c0c3dc695cea8a21aac72e5c2a7e191db7cdb3e7db1566aec88884ff2da2bdc329a2fc7a7c7c2f853791119b9ca9d50d85fece191229a8a2cabd591686279d88b2ae687987ee14b57149a3e0be8b3b764aec2b30784966c480c6834861596c3fdd22c1227b0a2b3cca15c8f090d21e49e426f71538a8a4b227bd6cf0247abe6d35f465457542b0abc321d980c3fdb20c358b698d38b517790c5daf592597fcd3ee88784e6e52af0a7a76dff4d0afcc12536f8647ae739f5f97)
(br 133
(pk 7 21 0x308c334e78b3b27309219ce4f34ef9efd27b0be762976e890ca6b37738be1f9a4c2c4a5667076681bbaed92e143937e2f5622c5ee55ee18db23da5f26c8bec37485e1fcb0aedf21a592cd63026cc67cb9a5a68b1d8a5db7280d661588b0d352e851cb42a58562faf5ab0b)
(br 112
(pk 7 29 0x10ce755b3dd9970811f0d21805f5df1d1a6af84f9f74d5acd0a093ba430bf0a7cca473d0adb1cf850de51d80dfce85150faeeab502791ca7dab72bd6590bd85ed876692307aeee4e242810f0950a4adf0f5cae3149ceab1b2091a7e15cb027dc0d22f5061edbc499579e3e9eae3d3a4a2a291b1d86b7e68cec298d447e50bd28f)
(br 97
(pk 7 25 0x68cc463620c942bbd8b00fe6211765930b483f3e5597b66eebd6290bc42bcdf37c9b2c29f8eca07b65ecdd59957868f2cf79465cb30acd22ed2e212cf29dece3bad3d2e726b0c067b8c36f9d4d73e7b027f30fb24593c119dbda59cfde41986d5613bfa4be03ebd5f42f34bb20b95c46631af7d5a2c523b6fbbc419656107bb64a65)
(pk 9 31 0x67e14326159e67f6c66f93df9ce30079f34e8d26d3e67478ab3480dcec2418499653de1476bb8d99eecefbe67f4b59a7ce5c32cd5617bb65f1a42fa6f390d04332e2cc12179a5cf856429efca6160a8e36df4fc7655a5cce7a7768503be1a0865870a356f412a14ca4d2ad3f1ebb6c287e942ff48453baab15645f27486c48318480c7619edb3dce3f16112ac106a26c9b63b83cd57accca2b1386032f88d342fb4916365b4f9ecceb33f90d1e232ac325210e59379c253194b25d777434660f69a1455b4eb39f83fd04c64ac857c344377478c3eead4f5bd993db7cb95fd8b3a5b4f88ccf85749db12825561f4514865cee90670a47a18f47e25e79374e2a22ee9fcf7854dd26e4c5865db3b66d1e3d6333869a1eaf933069c3458b1a5b1858b1f1a40c334df98eaa38f46c24ce590a47e624125f0b285e49cd61f487882447169ad5e151e20f9fdc61d0a65ef))))))
(br 159
(pk 8 29 0x1897fc062edd90f537c83af9a5cc7acd3bedf889afad834b5f3b44b6733b2c9afb386fe8de9afcf93f1f16784be0bbe25ce74e7166fdd913dabef22ce6ea0ff6c34b7e4237e2b3bdaf8fc1cb50cbb65d1a9d9d43e82ef459e86488dcef2f17552db7974fe9f10fe6079eb4c8b348c9d96a6776ceb25730d17f0a2adf31470945ec1b857cc425f76cb36fc8bff87c7a5923985329bec2ed856329749423c590625b507b5f3a889643e758ee210fcfe822fb0ac3d276c5f1bf7)
(pk 8 29 0x8b691bf253fe14ab64be64a3337e69289e8ff9bef150df38c2fb919df428d2171605b3895d61d8690645ba47a20c5621d587e2f86fe2c7a2fe117a20c6ddebb9ad3f51cb3ab22f4ddb2d985c2df0839f30baf9ab821f27ebd6a3bc6c4677cfddbd5b0b4e286deec28c91c50adfb0a23b9c73985ece8566b3a8ab3c238cb943a193d9ac446c76e5ef047c2e98bbc12ac2b6167805bf15652349af7c827911153ab7d287b6fc13a9ae853d6c28fc58d44750a36e95f4b2e73d08ebd69908dfb38df918abe470ac3e6b20c3f430ab0d9ce2dcfcf627aac1cf39b2d309a8e2af23ba1447156698b2851f728204d9e85587b66febe2343615148bf70fd2dcc04216f5be42fc2a897a773abbc4186542bdf564a65))))))
(br 180
(br 84
(br 152
(br 136
(pk 9 34 0x7a17cbcc3ee7bc423989c9e3142fe048a3f1d66935e1841918d59ec3011acf4018733950d73c7c1e8f9a5e28a1f99c168f3ae8952a39ecc6d388ce222fe8be363d02a5d07ac7e90ac9110bcd262eec5b51c8044c2a4abba7338b4e630096444468767907ca3d8dad88f367b2bb967c2c9061f359635824587ebe916fe7622ddd3581b24d2211e9cceb2e48e1f9e24e459ca0e137e3ab846a88e7587e7a39cf8a8c92cebc79eca68a0f413f8f6cc6fdb2929ecf4f58ea053262a77664427f5ce7977003977aa677759271450c99ee9ee6ec2e617acdca33a7c4b15fd3f801ce9e7a785e0b9c51ee5f11109c4a55a435f89d98d0a258bf85be23350c89e78aefca9f3c47e2bb09e599ba2c89ec242acf3ac736a3ac2e2271338be225d3c94761f8e784c20639b7ee53111bba13e9)
(pk 9 33 0x723223bbc678cb598df2b94b9ec9420cecae234f9e46790654264581f5e4eb4b2b9741719b097cb69ff739854ca3582f906ee9aca8cbe2184d533e78ca5c4f2560b2b9298de30427f5f2ba2d8442d27588e73195deb33dfc4242acf3c7bc654f865847e5982c4622458cbdd721060911d07c48b1071e4b1f8852e3284ceb621d8abf8fe9647f88cb147a097971545ca126b0199c96c2e61df8bbc199f312b8fe198b6fc3d33e09a67e0be96e5516be17cd8ec253f099266315678f4e66b37fd21f0f99f8d8d6df1f502499c5dd3fa7592b8ac919d3f7f31883731ab66e5228e23edf8b1abd93ff107cd529bee51065b2e9119ee6325987cca33ee4654fc781f32864f6e5256162359ed810c82cc482651cc173ed3351067f2a479d8d38af5a0be47617bbaef78a3c4188acdcac331961cc7c1fdf2d8645497041f4320d024a6febe2ec533b34c88e62f47acdca632e35003a09dffd7646a6c717b33944ecc69705c324a2c7c245ca3295cd7ca83c4193f359f1af7da685))
(br 146
(pk 7 26 0x4767f548f0d74fb50bd8a6b4f956235d58ee3afdc8e15c20ff74fc726359a7cd462759ae4741c1718bf84fab114af6ce4c2c1391d7b861382d471c98d77414fc3e9f256622a03c2e2ae88b9e69bacf423a3c24ca6167025ed2dde1fb5f)
(br 158
(pk 8 36 0xeb2584a8a09ae430b6826a8ec269f6fdff35e85517ac266aa3daf8ecda688dd97292f0804fe37eae3baa13db987a94977a62b3288df9ae236adcac3079cacc0262778df9b67f35e2de942a19ec13163990cd3e5c3118ebebba3e2c7a4710c39d0a7f8a0495c0996a374b3e688c61d7d2af476b23acd515e2c76829a8f176c94b3f98af53e09251f0e6398fd0a2ed86ee9d6d7d1eb32511b9447310b1cc9b159c4fb9b9768507b943eec9ec2650a7650a7ac3339888d34a15aaf4121173476df05ab8af42a5aefaf9cdc128b8f690fc65)
(br 164
(pk 8 28 0x2a191ea290c672b93a19a67ac23fcba141ed7cdfb25cc3f1980c75e19840cebf9e592d91cd7eccd597c7f4a5c96420cbe23a0bba1620b98835982c5f4574f08e65064553e5b0659c7ac2f8ce9e7364883f70a9ee41919db1c848160969035906b9418b2584b24b2e65b36cce616be67649b659f710c54071ebd108090581b0cbe6be2ae2c8e0cee6030b7e7bdc64f7758e68b358ebf70ca3dbf025ee7a041b990c324fa6b07c5b08e6df916557a5b04f166fc47dcce2f92c575f69194c4d0b3413841c5251db943282f704965af809d7c566b9984843f348cc45db17c4797)
(pk 9 43 0x1a5cad2499e46bef3e7d6838d95622c97665ae589019a6c48941e97fdbf15784770bcecc58a3d2166712e29c66776547ee1642c833f9d6615c91c0eb20c2df2e844f4b34bbc20c16193412ad8f4b5f61a5cd735a2c472f8106168bd2d589d2ed7d166b88f9e394dfa0b12c2bcc8b8a43153ab841e79a8ebb5e92d88436576db5f22dadde6735f597bb99844710dce3ccf22c20dfcceab2a5750455badfd7ad42b5f3dfbca8559d24acfed5bf604538d6883e35f4a2469f4a8306e85c2bd3386c246a471ce1dee50aa3eb2855d3a7952be0bc4dde7a1e8b6227f10b24b2d38eeb331a887cb34a28a5570584e85478d75f5e94291737098516bb8f424461bf7f65e2731accaeef7b35f2a4d1cca2d2df8f5e20b9ed661fe92859f08c130422dae25776105bba0b8a88c285e65bf58ed28f3a4244283acd3eab1a5afb387e398738b9ae90fc57691535af4b22338cab20c5f3b1a8f45f330dfbf837f341eea876fe7a83aee21310f48eab35d1e0ba5cb1ccc3f17dafacd3e2aef67bdc645c9fe8511995db)))))
(br 96
(br 152
(pk 8 30 0x58e048feab2ef720b8b03eb54648b17c3f9604b5f065fd9c3ef715c1cebef777bb36391024558fe7c5b788989716b719f5f53194571fd56332faf34785f7914e17eb78feb2bd2984ce58b04c8e329aca8659f0329df1692d86911c6ef5d93da2e9735a596c5f6a09910562c6534b94d69784c08d2543a5f354b2df79064f96dee558884c650fe7832e56783d851e5713a5d3e5b0494dbf01316ef1ae140724cd6b31075fbd6999c653d98cb61f1184c1e9f459f93f0d67f867799454e2df29153f537385332e782132c78a6ed219724b73e410ab49aa596d1e1e5ca7c64532253797a1407b51160bc9ec9446d7d9e5d4f84dee0b37e2a53e9)
(br 146
(pk 8 31 0x1dd04ed455053f0f91d770d44caa8d85ceb2b19e74ff15ca4703e7ee83077260e965d4100ff4c2131ecaaef01cfee98473554c6ac38357bceab84557821f09063b09d27d774ae7f07c4dca1609c9bdef176cd68cfe5ba51c7b946787bc4fe67cda393724cfb1cb1c4fb9ffd09f5f0ef38afbc596d3e2130bfe0f2ca6b4ea33197ac2a3964c61f1523884a331c23c10165487a7d4d656c2e78a07c38ebc904ceb952e87d5c6b86614fad9ce1207c06693a9f64884ba9a6bee418f3282395749ae2143b24d23bb951e7b778252d299c3f)
(pk 9 27 0x2735deb3a7baa1f0157219bf87d1d520f9441728843f1067b1b50a2fabf8857121930fdc23f74c220c54ab0fa5d1ea143f1322c20ce91723cd03afeab35c4e75e481213c5bdd2d4299d07d7c11c24a1556196fcd7c448a458ca2f84fefe2ae6b08814322a1fef28c32618fa59bf7b98784422ecd2d99c3f28532e780e5a66fcffdb598be47194d5dd35c16f74b41cceef2e9de75dc39dde17ac73fe4a5b3c96e76a00a587c596d85ca97298aebbb12ff9afbcd3355991cba3ff92e7827ad0c27ddc6a092f8d54c45097b8b03e0e6907fa361219bf8b964d5bd7cce07858843f19461b4a6a0b099cb697195ce1f1a55e851bf2baf584025b1944e7e1efd09aebbb121937e82a08243f4799d2d42a0e4145ef3482cab3b3e17c20c892e80a7f7888b0f24a617ca9ae636becf4135b9d428418fe5f0b02c4c47a5b266b7e5587e9fe9)))
(br 90
(br 165
(pk 8 37 0x571147fe2abd188ce9746dbee380b2790dbe36d245e9b9c23c27f22da804b69f76c0b352faf35c9a4c2debe4d66c9ab8b0f916d4c6743570a82bf85e17dd6ffbbcdb2d9744181676d36111b7dc7329db1f9c7106e60ec59e8d771c64458c8ccfe9f2b96d9e6bbb6df6fd3f748860b2ac1ee96fb4ca3b98ab6ac41a29fd646b32876d707fb742827d2bc5a28d7ef0fa3d51be5ff35c2b9c57ed9fcf65d614fa2e366fdbee9f7)
(br 93
(pk 7 22 0x10da5ce962310d562135cce0ab99560b35cd6214ba143b329be3f74942f6ced942efacc6574a7e6b3d22c865e9970a116f4a875aa7e45848d8edbed7da6e52e48323b4dcd66ef1b23555c5bfe35963567c3612d7d7a6b17212d20b01716ccac8333c419aa7f4fcd65b4f89d7a0b7799d2b3bc846a3f11c3ae8532967d3c7075ceed9af14ab50a50bbe6911dbf)
(br 66
(pk 9 33 0x3b27e00d0a961f99ce6238be74790941024f4b671c121f2e9cc470fc5f6bf156627e8a770a30a862fa2942f1d1705cd73f879145fe90bae2c288a2ee959aac3b1c4e919c7328694574874bee2418b93a3288cffdb0053a0971fdc71dfc7623acc3f1a4d7e917c65106f71eebb8539877cfd0cce3b9d6968ad5b8e23824d73987e2f9875f1ff9dee4ffc48a419d1d3de7bf1dce7337e506f1966ab6a0bbf1f9cf188ec487c5f1dbf9ae8b95638d98c869f175447749508e2f99cdb2e87ea1465738473d0f78eb37b8e2e6362a6bef812b5d22b5f1cf73f2d88cce9673048647634ebee90fc4717c3e20cf10fd5678fb81283db3ddae0ca474b2ac770a37ef745c473dd6c76434135cba690f957bf3e439a5aaccb2e77fdd93da59fd3d0fcfc765b20b3884d7c2409457322c8c6a6751951bfe935f2387e151d9067497c3b17c46090f95c94ca3988e8a3abe8beab35c8b1edaac2e54b338841385228cbdc2fae447197b61c773219adfc6517cab4111f7c7d)
(pk 8 31 0x20a854b3dbc4419ae329abdcf25b4fc5f76c2a74df093fba46ba1cfe392d99dafb0ba5041255e14cf413f929d6e52ba28b37cfb824e9cc163604f6dbe20dd2d7c33a147f1937ca812ab30b3c3f1eb4c654fc473fba567c7a6e2852ac773cf68ba8c1e7976c769fbc476273cbbcf68b82ccdab1d154fcd57a5b74b488c3b6b869a212048fc9f97c2ffb8f4df4fc7ac2d62da08e8be650270a1d665049bf0c91c3e285558725f0f9066acd5fb88e6b8e86bf8f6ca167ee91eea2746395682cf3db9d15ca3d0fdafa599ddf8537ca2753f61424690d2e6cf73a0a5864839eb7c793ba1446f70499c558fc694bd7c06b311cc09943ee9e3d379f))))
(br 165
(pk 8 33 0x3ce14ab0198e2d1e45331a8f88c419b6f1319a62cd74b8be45559d1abd885be106e6360e906c2cd0087e5b0ee7c8f1115e39c70039b68b9c6fe9ae11573ab1101b09ae16feb6eb4e6b349aa630e47c5f0e43ed5e274fecd11975dedf3281c9517cdb1dcd57280d2e3d28cf9d6f9cc6fb671ce39b4d194643b71da77f5471d7fc53a8d3e57679abc416df76dbf1a8b36da100bce27d570be2d37442eda7cd2353d30f0a5c6cba730fc41b8e6fd176ffb9efd21ab7e3b74cfc2beacdfa8dcddde75a3cd727ed2b776466595986dad63888e8d53fbb8a8758f8efa41e558c2e76fcd53f4b87e687d67ee63b3e0e8fa2acc83041a7f3c1f8a0f14e0135d66691988ef83fdb19685)
(br 93
(pk 9 41 0xae75172e98da7519a53416230b7b2f8b30b9ea9729858f1cca8472577a8c137ae6e615ac9ac2cb0570b0e157b08e75ccad4b60762c2f10aeee5c2bb63e4d150bc6505ef869ed577195ca5b2b8267e3b6559d22b99a79d6970bdde31dca1ce75466a9fc59cd3425be7b5e96cf409361d3b0e76fc584a1cf66a34bb27b0bd66973f1dbbc8b85157371b6d639a5e9af4b60bd7c6bf478e1998523cf86d9c0af3a8daa8af14fc1eedb7c94cf45e0eb9219cf2e5b478841645b4d2c941e10df183e7f44bebab14eb225db2ac0fefaa14fa8cdfbeadcbea19be1e5d3d8373f6ad3928e6e3e7455d020ff6f3c5d05ebbe1764850714a83e76e61ed9841a2963ba2c1ee6d702e684373ef1d665a1415735ca5d35eb5020359b9416c28ecd74b11af4d3d2398fc3a67a28977cdf2b9b21885409acd2349577aee1f9a874edcc1b057e7c8f26b4f48ca358d86e3c4b55d0a6bc707c8e4188b2cb6351b21884060114eade3b2daacd6670c72562bd5cd428c99428f5aa6c8ab670df2ff4d7063914d5cd5bc06c3728c9ffc8b7a13da53e50b441b6933c78ab0b1a75f11dbf)
(br 183
(pk 9 41 0x5d7382c91a6285e97a283866eef7641e8bace7e0badc39c15be7944cc47f1fa48a3adf8f2c742b5f118d2765b2a4d2789d9bf5599c3f1565f0767e65074ab8a5b4117c761641ed87c2ffb9ef853b6e3966c3851d91c13dd2972bbe33b0fc6511d15db425b76ce3e7bdce39987c3d42f20ca906b3ad8544766c4183d2dccd72b9a48638f1dd90bd674286c7e67049c733194477bb9c3fbe1bf08eefd7d1735e9bbdcce6fb499fdb0fc6517c74761f2ac64cf1e864b65150a661f82c654071188337eed8df9046d7a97c707be31bfc21fa0388e1b1941e6fcd2326710609df2b904ab50a74f167fb872a25f0af48b62851b3a5eefa0383c863b05c13d98dd2670fc46238be099f83ba14ab35c1234f49bf17c2e0ec831f1ce47c2c9b8c29d2dd2d95650b15db74b5f27fbef71537dee320ccb058748327e766be6fd42b9c0f9fba4b61967f1cf71fc3)
(br 192
(br 75
(pk 7 29 0xd5bf359c6a361478e446337880d73d2191bfdf35f71d87dc6950b3f5987e6f80e2c6fd63912be92a887eb305c46cf15559c720cf74fcca0b33c8e1d6d4559ed7ce3e1194328b4d2f89b42865ee6fc651062a746b993de795996cb92a55f6c019d15cbd6b9a47ab90f48e5b10ba4cfee11ccb85)
(br 39
(pk 7 28 0x6fbdc7b4280c2f6be1fa3d0e2f99c6fc6409358b106210be163290e368b195af88335867dca31b35cae8235ebea14d46517c973c33f4f5c739f9d2f7106a17be6ac7156106e654470a8ca092b8f542a0b7cdf5b1ca5cf11eaaccf1911d3fe39346bd0a746ba0f6c3a00c2fb5de223c59acb63d1099c03c233119df4758ee96be09f73be7e105a7bc5f85)
(pk 9 36 0x11f34d7398850486b93480ceb1a592838446b338fa51e3905c665d58e238e8ce3afa43b63cfc24d6027dc3fc29d397874000ef8d473c974e319bb2afeeeb8e4f6d721a7eb1cef11c270ab90bc6c574a0b399bf8b0f76ba5c5e78df9a9ed660b817b1c162388c7acbd9e3ac2aacb33486fdd66b59a5a3cf7d21be39ce850d70185f8571cca02c6d428ea3c654590c959f34831af8ab20f8e11c2c9a6d08ab19bb4cd4e3e78d266a3119affb90d166b8e9d7732a0487b097544180c42b350a328be97358da11e64319b3c54ea2fdb0d29a2f9ccd7a6e9738f9e321465c759e8ca6788304b5f7301841959a194e73f08347b6f0bdca0358e67611504884651d67a8b88e9fdc9353f325bf8229bb7e190fd0473d7db785e3d11c6550ae380cbb0830b8d6662ba08a90cce3285e7197432b1c1750a3371da4a6e73ed8a1668835bdf)))
(br 146
(pk 7 27 0x5461bd714bda3dee5176dbe7e411f153a4de71ce47d3438243b72030be2cb6670019ebef2ba8f163dc335f693accee917c03739ad84eb17e6b88afb83a2fbfae2634396c1238fba3c6bbac2f41153283a23e1a9b9aa3bba5ca571577b090a0e2cdeebe956e57fc2f4b176038b51151099daf8586511d847a943f)
(br 140
(pk 7 21 0x1ee238721ce6bf78b51c7333ebe2f8c99923f926b88afa03599ac4187c5f6d83e36e8bbcce7a4587f3c42329d0e999dee737e73a140d9eda70b7b8bdc1255e196c647359a57d2e6fc5f50adf8261ddc2f95)
(br 119
(pk 5 20 0xd3fd6980d1ee741e3974710b9ae231c66864ae091c77d0711c5416f7)
(pk 9 25 0x6bd0a6917d146fcd67a1e89fb5349edbf8b22ca839cd966b59a7e4bd2211bfc2269e3168ae6418731f0b8e973558dfb38ab0e93f67a145467e91a4830247e50baff1ca14d33f1d8a966ab0bf9fc704b9756cf4b176dbae50bc3e330b0bfd271e5c3d50adf9428f52942c78d24b6fc173409d7c8ae96b9c767a68fc8a4fda406e70f8be5588305c5e1845d7e2c5720d047a22c5b7e2a470cc6408373e93382ee7059ac4719b3c7a6fdaf86477dccf37ea146fe68834ff7c04ef87c97f139bbdd2b351a088328571c5f398833b38e1f789cdecdf23025be2facdd28f6be826bc53c5de470efb896126bb7c73d7c1f9063a822f9decea16686b910fbbc5f39cec6fc3f1dae4e6ab598727464106e66926a85e71ebdc4759c587457a1572971087adfba5c70db8eeb11e7e71c325dce8ed04449d67355a2daf8a148f3acc2e1d7429568f01acc4fcec59c71922f3d2e50ad71afd269a2cf469df7b9ce3f35f37e8551cd4723adca396bedf9f9c7194787bee225568b22c0dbf28bbdce5b38eab749bf3b1a4d5dea354af515ff7b87eb317c124228d0a2b97dd2f70fd720377b383e3b4571c5f22e7e473a4eb2697d66034588e4189a5f73a850bc371)))))))))))
(br 96
(br 186
(br 152
(pk 9 28 0x45ebe3adc8d52735f4a2303e28755c22b55ff5c9752f091697df348b694b9d91f83213b4ddd6a92b2511985aa2b386b3412236adf33acc27515773c91c8be735f1ec8f3e353387e7b530f8ef8b1303c26239082c75351b479752c1734d6391adfe2c27ddcf62739c7eb31ee5c1fc515cbe3bcbe7f13b09ecea0f57848273e418a9af451a5a95ffd4bacc23dd575666a97af92daf9b11c20ce8d2261ae11f97bce11e7ceb39c67dc1e48bf7af0f4b0fcd3dab77566e76de977cceb2beee231d0667ca620fd5130fe789b16351972a28d7bc57b33f8f1297abfcb69f3093b9d2e5333b7e15f35dd5ce130b7e3ac84751e7b1ec77952e0b0fb9d9eb329a7e85064eb2cf3d3ebd04e2d84fe82650be0ee6a5f699d60be598c2542b5f7384cf78f29a7d07059bfe9)
(br 154
(pk 9 42 0x271fee4c2329175e532f48cc66b0190fbc831e38c7dd54bba4edcfa69aacc890be2bc2cb9af95f3543b0bba8281ef1b3374b3d3c06333dacd173fc5fb854167f9ed29722b02c0a9702e7cbd0f8d912d33da28571e02fbda44b07086c28289fde0334aa9dd2b34fa2a5c2bc30d696954c459fcb2f9a8c7faf543b4d66ff85994830be265c80f099fc4f17ee75acc2f69a59285669c28d21dcbe82c294d4767041bfaccce9f09a5d5634a0f428653b60131a8e827fa29a80ddd4141f166903e681e1290669319aa75a5c5f083278a9ad3a850f94c5ea2f0a26195146cd296d3f7847906022a13f70ca1361f6cb94d615ff0d62c4ca6d359a5cd2770b0538b17c831380c4f1942633615d4e84185f1942ca6133f865278279e971b50a420c4929eef43d462790c271ff7b5ee9ef34a5ca65b4fa856985667d7c779ee1efaa0c59ded4755ea152c8bbbaccfe5715c5607f4942cf8765ca6676fc67a0a2b0b4c266a71bab16755dc4e2a9f45d666a85607d0a394b8ce5f614ab5b884653f8c802fb7163a39271b0c9bf4fb24d621016d32541d5ec976e2faad7dd2d7)
(pk 9 39 0x67f6d3e362335432e10cac9f73b7053268e63350bf34f64d966159cf709f359e11dae7b4b0ae169b86517d74fe1060788fdb59e19db1f0ee6bb3dd7359e3af26848418fc8a6751d0e6aebadd9e7b319ad665d156175f1922b3482c8967b9cba82ff88e9f339adbf047c2d33387e21190475c80beff0f2833c66a196be7bc5af9d57f0cc83775925cb2586390188f891e341574624f73369c468202a398c3e6a19159ee2a0bb308fce07b7e0cddd34ec584e325285603003c219f7b0d4de2c1075e53414eb2acf239170774cd14de2c643acf450ada67596c32ba45856e9961b3aaa41274f64849b2e048ec781ece0e99c64d5d2cf3bdd2c29733cb22d740f7f3c82ca6e76fc7ce68fc6fe7cf611f0aab0549d9e9f0142da709fdc536b97202e2ef7084759ac9722b08dac06432f4d6432ca0e9f15153e184761ff8afca5cf7973db739a40b1ae472f865d3106974d3a313346388334f579e4e300a5d66d376cb6bba7d5602c570a42778cac2eda6a1cb69f8f15f16df83aab362ac7e45af535a63277aeba4f6261d93ac94774567a5d074be95b9ae20c76687c32bb8ab09a6af3d9a9fe824a5d5dc562dce9f19685)))
(br 192
(br 152
(br 158
(pk 6 19 0x1ecabfc029a1f9a4eb4b3396d3ee98a32aa5160b69aee9f3c8ea8ad3e32906cc831610aad2e549b2da7056c634a5dee852504ef2125dccec29f152335f4d6fc7b13)
(br 159
(pk 5 16 0x1fcaec297c2ec89d7ad37fceb4b78ebe3ac566919dbf7b88319447)
(pk 9 38 0x2ef5bdf1801cf19e59e02bbafe391aa51b4f96d66823ff5f4b3389c3f3bcce6aa3c642b3ac13aaccf2f9099f428565c45212856a98c26b90fc5f4b41516d22cdab6e0ff1645c7add04a859051a628f6f2d398cd53f96d6ed7d046c95d94bf12082a8a27929e5748345b25d559adca17c4ca1aadd17008e42f9065959a1d2c2b4baaceee789cce365b4161454f8ca46238678cdeb4d3e5b4b8adf9e3378a08d92add158402ab33856a15bf142b0d5e41add92455d4bb94d6d30c88cfe8245618f25d566abfe239eb6997c233fc58ae5b765fe0c8ea41de8d3576fc7f7544f50baf8ffcf2bc333d6b9e84cf7ad1775ca7d530e4890a20e2cc2d2b713865a73ab42b51a4c25f7ccdf856ce453bc832858b32876484d34282b3b8ff1b41195cb16ef0ca167560e57cb866473af1e2f826e3ac65017862b4148b559144d2e3fcea8ae56048e0fa8a8b11cbe13fbc36eac78d2ef2bc8e2f8ca83b021a5745695906549ae782117d0713c951e418fc4a36590b7b02ef2da0e029fcba826b33ebe56683fdff616dd24db2addd46a23a0f5bcade466b17ceb9a35cbd2c95a73bc47d7cd7cf2b75758e1abce79859c57194f9ec652da2fb914d435bae85e9)))
(br 154
(br 137
(pk 5 15 0x16dfc6bd77ba0b34f71915e0aef16353a4115a7d3f34ccf6a9fa1415f497ace4b97)
(br 95
(pk 4 10 0x4497d2dd2d7d86c2fba851b25)
(br 77
(pk 5 23 0x2bc53641373196d864a65083ef355eee9728137ffa08659e558da853be3cd715f0a97)
(pk 9 35 0x6357618ca6a80e872eac74f9eed64d7f69c833d9169af23d8830833301675a975362841806ee76cd9173c1962a6ba11b43b3ca88b8a77954a250bf6e11dee4afe5d1b5b14dd9e1d2fc535a596daa228053e967609ee14de2c59d35a2ed73965c7b1ee289a7e0ca618ad33a5d4fd9e5b354940b7f418f14616354d3fcb73db65a367935fe2c3bef584c6329756ed3c5ab88b35e296ed61c0b5b33ccf5d7ccb6edb4e7f3dabfdca335cb69fb4d926b0fa757bcf875fd5dcc6829ff28f70b9605a5c289faef167b09addca229b2a2a19f808238838b059a89c8617be675cd2d83dc5bf9c6153b5359149ddd611bff8171e1063d8832a6a96f1539e42f41d9e36eeacdf2f99744e9f9127584d1fa628d2cb08f3e11e5d56614c2a2c157f2f9fef76796f348e17be4894b0ad2e365d478c8262a353fa5cd71b250be91aa00aee0abde990d6e2cedc648e4517fdcc2fe3da9915def73af0c239ec32f7411b3de69d65bff8ff7d5f3729ec327f2da243dd196d287585669f89f071ab3e25968f35d2e0b74ebe77416742604169fa3e6acd6e970ad2d04f67685))))
(br 134
(pk 7 31 0xdf824f2758ef340ae856be33b59aef6fc7751d3e82132ec57fd848b6e23151062f92d6e2325351541d86c2d7c2f699d615fb9ed9ef1083618f0865cc97f0c0906af4b9a4a6631dc9668b34284d3ed7cf66fd66821637ed70fd85)
(br 158
(pk 8 34 0x9aaf37e0f39e87febd60d91eee5769c945f3ba356bf3f5f741a07d35958555cbd6b05acdeb2391e9413a84559efea094ee79e5bf8a2ad77e522e134cf6fe8d9b2a3118a9d35ff57bd6121190cae134decc58cf3a0b729e34384cfe5d4d7651f8541c8b9611d6c82eb3487f0ee15dcf2d38d84b3d79964ebb0b0dffbd0ebd62396105e277129a363318e7f099b2aff933d85bf1ec476792bea1337e863993af909a692a5e14a30b3af1e45a3da4bd75ca8f65f2f5acb7de210e99432cf87e1d1940b9f6996e85097bc6567)
(br 137
(pk 6 23 0x33d46478acf0de14b69ccf5d4392a5c12233da3c2b15d852e69e824a7b47bbe8555942ad812d57730cf917ee2bbf84ece69)
(br 139
(pk 6 25 0xc63313dd70f541d05eb77592137562cd73dadd66970ca2e391096c2b34877cd4513e2cd75ba5a0974c6133ca7cf65b4b85669f1)
(pk 9 42 0x3be2cc235f796e67b52f5f25bc52b98c4ce86645cd18fa72f48c6b0e135a5d55ea6b69d5bd178b6ab1c0623452babcb3ee30dee99461d119d7de58ebca2bb0ebe05bde157704e7c9f3097a5701592e51efdc5bbaf9d3be285e4486583e15f25926cb4b9a464268eab1c328a693dabdf2d7c26ecadfdcc6a05d7ef8b5dda69f41c658f1ece5197797c5995cbe9f31a3daf8e5e4635b228329b9ef72111587bc3be69ab089e2c8eaf4796d2d63aee23729ed3e2fc114dfdcb71962a0953dc1920bef16d7d3eea84c429747a08ccd8741d3db957237e26322433de234f9a885f24bebe692daee2f848cf1de2f5118e4cf3cdaf9fed3cd24d0e358cbfafac5a0916f60931985a94c2b6996d5e9f5dc4232ae8cf238cf8bef7f3083aef0d523d930ec1c164fa3a8988a574c4ee51664646ac2ff35639e4b9ed85cb53aaf2b9fed341d17cf30af6bbc5a7d2e21559359c2b986ff950981b9a74fe7969cd5077f4f71617ec75dd3eab22fb9a4830579a7545cf651e78caee9dbf11abfaef16c299faf96d3e210d669066933addee949a2fb0a3f)))))))
(br 152
(pk 8 26 0xcc5f3ab7754c6af0be8a215d78cfe1f4f695f098f1b387e5b1382c8716693bd291e454ac84c09947bb713c0bec91612963a18b6b22c8e05600747952e95600d6f11c4e872f802a398c26d38d8750c47138f37ae0e0be74d3b4fb8556c22fbfdc78d77a1604a804c33a2ec53ae48508e2e1dcbc2b84af5b2bd295f0e779d0c7a984626639a418baf6ec89eb74b0482b36419fc0af85e5b6053f319acd511c3f3e0a8f7de1f5862c167b91cef96b34fcfe632999cb69f0bec213af80155bdf3c3a232513bb27f5ba68ab3d7a5b4f917afc10f6ff0d84a7dbf0766a29ad042f228ad2e57c3e82c2b00a5b4e36b72a71dc3b6615558658f09e5cc67b07d195a4272ad174c9a9fbc622c07085537946926c52acf6b64d2e94cf27b69d0ea398d1483208573f4282be9)
(br 154
(pk 9 33 0x74619d6a5b3388be561138beccacdcd6169e2cba6713c1f2f98c462a7b452df7906269a49f5a6c22117c838f0c08aa7e6353ef3020b3a651e35be788b64af584e885a6672da3d7711b3c65ed8f620c197bc7dfc20d42a6a7e2a2134d782f95c55848324d466b599db1e43e7f2b8a9ec89138cc4f45af8b3542f9096c6567fb88aa156564a6b3a1f7b8cc1d2af7cbcd54fcfe368ba0b3ddb9f04f692b8d8aaf4b6cf7b8be2634a298734fe2b3bdae055fc2716b7c28c32bca37f01529ed4dc7f355144f5369c5a0e358f33a854d09a7c42ab0ebc5bddca329d22999a91608c38b84799a118eb36dc532a5ddee1f4dc282ff6c4c3fdae788b729ae484c6a9c6c3457f0594da6f9acd5617c20e287c26010feedbbc4f16f733679856f34d7616bc3287dee2a826bb3c2b852ac6e7c55cfc8e027eeba838569f85f7fe915e2fa293f7bde87d3dc589a57bc716a0cbd7bffc7f451d963de99dea65b4f99c69a1417af8cff726aad428e85677b49779639413be7ee92b9fcb7015a67f4b1d7b26ad8365b11b3cab31a095c4f09cd3de12859f2999dbf)
(pk 9 35 0x312fabbaeb88eee7f5e7bcae028dff64cf31c23e9aac5dd7cd704c5a7c42766854b9a466670fc5f2851a7429d979451066908eec84cf35e2ebd627349aed7dced33ca9c59162fb5f3c84cd195db41c69612addb11c3f3bce77ccd759bbac4a851f72b09fe29bdb5f14d0c6b75ef4bb9a43e122af9c1f4a6d387cf6ae2afba399d7d05ce57348506e87e9bf7cfc55e9904b9ef04feb1f59a852afb630d84665769cf65dddb67f78fadf87223a240fd19fe6bacdf2d33583c593f2eea15ff4b47a5c2b17cff1f7395d85a6690b07ece07c3efadd572b0b129ab365e6a7b2eaee419467b34a0a8ec2672a50aa335738aacdeb5dcd26b8cc5f0fc4c9f94c266507ed7c54166902ccb3e746134e23357ad66753a962fa09e30f9749aa716e64422a04dd529a2e6fdcebbacc4eab2d91cf66ba7d5ed7cce1f9a49465b708615239f1ddcef8f2b97a273f698e44fc24d472035b974554dd5e134792c510916136fc3e04a8cff4af9e31c80d6e215795cbe674b96c2b4f87e20ced995fc519aa0b5f6488dca3ffbc77152ad05108abec8566947a587e71cd5dcba7f3da7d0776ccf850be77c585f20c464a457f0bf3e1fa3daf8a9afaeabcb66beee9)))))
(br 90
(br 192
(br 152
(pk 8 30 0x151ec37f16d66bece2a3235791bf593acc96ba7e33b3b49dd3e34e4e127f667fbbcfe4b339ebfe3d90e8b4c4b7f6a4b319c402ec92f886f3c694b6b836d244df67c5d0a230d62c4c13d9bbde27f22c56126be05c0bd7d6e667f3cbc53f678adc847dc368b20c20c7e7cd05238660d97628564ae52db488e3905669af472ff2a270acf8132c9f9184added2ce77b51a8579e45911a4444e590acb6968a0ba888e419d6048fc5d0ac64696fd66b7558543ca0a7ca84dd70488dee196faf4d5a4fecf611eadc3d22d332942bdc2be9)
(pk 9 35 0xa9afa850db3c024a5d5ba1c44d2838746584fea14dfc587e3d11a199c13ed2e6ed372ae4b6ed864da1b984313516a96219063d8593f2f99e4b14ed9946a2f883f708e61559d2557a0e08f852b34975d92db7cb33f33a587e0eaacd2e62af944223258db7e6be57f719441907b637e09fbe47398c85f7bbf88adfacdc96327a11e14d4242ee4a452b8cdfd57aac09238b1e9bf4f87b42cfc8bcf5b88812fe17d9c54651066a130cbdc17de1ef48266a4a3a158a8e7f32cae53ee96bec299c4187e3d2928bdda6a35b88a2e359a5ee32b33d9ab9426af64aee75cf75104c2d79be4d629b939947ac93e564cf11f1254b4827ca51962c949d45c94679d7540545d6ee78530a4ab37bf6c7914f881184f8143a8fee6a82192e9ccc6535bb270a5934bb6f9f796654ef1fb5f13e131b1082d92cf359260bb4c65df37cf4b62a7378bbe850d22fefa2c25d2d7))
(br 152
(pk 8 33 0x1e2d342cf87aa15059e5b31a9885de0b1ddaf92f7c3bd0baa633c6eb8ecb6ec9ec3714d4b9191e926d2cf3face887a1ed0ace3520ca14762135416d7cc620c69c2e51dd9f5e0c836d221789aecf29d0ad606685559af91dee13047cf13d2dce41cafcf11c83289afc46b4b6fcb9c91bf106ef0495c7aaf7f29babecc356b73a5c50c35ed413043b35d0a3543adbcff77883beaae2ca17a4197bb5f1f8b39f338257a839e30e5ac771e9fca6af617788e0b0f62cd2f132865142f39aceb3d77af5ee134f824472c87e694b1f)
(pk 9 30 0x431078b348f23aa1584d45f106107db3611e7c653b086cf37de37e02258be6fdd09d1e9d6eb9a5d93b623c108ef61f4509047142a1898af3ec49fe09f8826df8475305cb9ef3b59345c02cf3fddcd7c8b239a42b45c650cce9fd282b3f8f53e2b5e50a1604fb8eda2b5f2759876966b765d7678f6853cb5cf715099ae4601265ed956430ad5ecf599e33bdeed75d0f46be23884be96691e85632a2cab09059ae0594e852852856b8988b20c65049abedb2442966b8f48c31cff23e7a7ca0c66b26d361251e92b76dff3f87e21338ca20d428e420c8ebc23a2d0c36a14869f0c916d250b84461ab8b51964176be193a9f57a8fba592dce69090647ace50aa6dfef8159f1660513755caf76bb08a68635fbc3e59e4a599f0ae91bf1942b02ce8f46fcd2b95113ba5ff3ac2b1099d3e20c3f3a4be32eac8b19455d2c366e359a5d27f7cdca2333b4c6b158ab0a1f8830f8f50c1068b2336dd2ffb5f0fccea147ab3721a98fec29d63b956597cc3f17cce3282dd2b934f78f776cdf93b5f64abdd2d729)))
(br 146
(pk 1 0 0x19)
(br 152
(br 143
(pk 7 26 0xcf33de5b291784ff4b232ba88d223ef31a289e0cb9e6319ba16ae8ec911c369668e4fe34b0cb99ef617ecc753b06955c7cf8763f00d340b3497592393fc58ca7bd9adc470712ea881e797c2f9aeee4d8ad48a4b502d5b4c891b0189ecf72cd1a529fcf6b319685)
(pk 9 35 0xd4d384f6f104812fec90be7b3584c3e55d99859c69765340627832ae25d7c267b7893817c243e13690c8ecd5de04dc12ff77079230b7bfab32eaee6d9ec0cc6d5bae4ad720b6a19516f92a587e2f3c0e49d672c5f755ae146585e6b8cbfea05a66acf17e5c2adaff370de13543ee511884c64a6ffa46a3b778d5bc62da4b3010674dbe594b97d4b912591da884bfe59b39aa4987f854c5f5c46336ad2df33aee793db95e27f69aacb9e90fb3cf40cb7ed5a2a816982c3eef3fb3d66e92aca39ecf9af825d61e344616a8a72359a75693fb3c691f0043e4ae2c256d3be09c2f07b4be6f12c9d5ca9f22daceba24d36bb7cf48b0c96c4251df4bd98e5144e67caef1697fda634909fc6de79126aacd166386fd9a58ecba9a7a274b884060b67172d2976ad9e032ac9f63c26cbb3cf671a0b5d775b95679252cae4ce9fe92cc3551d525769d0e559eb94ba4a9682639a032187dbe5b10a8bae850aecf1904aee7b78a5c269f450f88c7a471d66b87cd2b9788ec9aed4fe72cf4b9afa5748fccf1e9a4b21ecf994778a39e599a7bd0711ccf7b24e2c4ee9d7c1234c788d3e75a5cd70fc2fe10fa28f465f7))
(br 154
(pk 9 34 0xb36242b4075dd4633153db09d495935a4832ac17251b0ef9a234a5c8593f757679d669df667f20c66270ab598aa53a9aa0b4569ae40c7d3f12b9138cfb61062b1eeb30beac589a161f099c9956bbbaeb751c57a472aacf42fcb8d58bfee3f02e69364eabbba4b26b41153dbae3301c59ad773180433a31d61c69e50cedcf72aed897343d04b234c78ec17ded317c3f0acb69f33a5f5f1d2d3428ef33cd1915c03177dd429acd157e2353930eee9f7489aba3b4f9ec2156e136f864e939765923369259d2d2e564a8a7fbc9f357b9649a8b6fbaa201d074fbc472ecae5a466274ac69354fae4ff1e77957d1e5b2c82e0b3fba7dd3e7b23187176606535ac766a237ba8eb39722c9a7a631582b676fc12de07de573dc5b3d077fd4296d3ea2c92ca58dfe25f310ba572970bceb0ac7a1f99d0c2737ed7)
(br 164
(pk 8 28 0x5cdeb9483342b35766335b80dd50f99e86ecc58c316129f23916fe0ac87db0abdc8c559e87b2cd230e981215cb065a408f866fb9efa73950c369bab269a4ec8f2322d46089bee0bb5f3ac023959b5623b59ef3edf8963d7b8ca3c5f67b085e6b62454d2ce027090916161f87a3a80a7c16692196d44d6b367d0a11c12650be095fba0ee59ac36ac94650b0490c830324797)
(pk 9 36 0x34da8784dca78caecf4508fdf160b3bda48b5d749d67935d6e049ec6cf18e53eb350a6b8f466130ac327667027b6214b8b2859629e91223cd318cdd90f3198eda9e556611359894e5ca7b15c9a5b0792b1cadd45728abd11c661d8ad667afe394ed0c34b5452d9ec8be3de28c560bddcbbb0cb8d69ad709c2b51c6abb9d4408564482e590c92d56b33b0934c0487bae2b057d5218960355e18abbd77815c536dd9d7c55e128ee330cd2d63c7ff25510f5ae4b97157ca34bfb6e0be9128d48b1935d6e96e99ac3043a685225af8649476b905c16b35dc56ce0661cdf62cff2c96cef193b5dd841eec99c1da5350904e2ae87a4677f6d3edf86bf14fe718f54613ee12a3d4738a1c267198c468a6aab35a582b7f08525b48e2ba4ba2795b8ec12977bbb64187e067c3a5a2c83513543ff4d4858ee6b45049d734ab11c625568b1da8acceb349a9ecce23eb9ef2e9f5dd6e19069a223a5adc773709aed7ddb2e97c65)))))))))))))),
(br 112
(br 81
(br 158
(pk 9 31 0x38e5e3307dd95e2a92a87e3284c86e3d10dfa41556ca06e6daef1093539e36aca179f09943b641550e1acbf7e0d76da8767869aed960b6ebc466392a93efb1994f5326dde499b21fa8eff1687da4d48a39fd9466d33a24f1c9f3cbed52a3b650b7bbc714bc72a645a1e21c41406bb25f04cbfecdf3d78b651d195523924c26555c75b13e743c7077d8c7925ecf7789cb6a35e9aa77053ebb698cc0b9321e0786f3f7d7ad945a6f90ef26ddcf8241f10b5b229e63da679aff63199cf91c89d2427b26ea9b2fb3a576d50e4ee1df8e354e394753cce4c9ae978a7994a9b4d967cdf1baec43c124df192f6ca0f51de21a3a39790ed48746d8c3f2a78f4407a8e264aa36e2bea99779bed945a55bd1c768eb9d3e2a508e329e611ba070db1b6ebbc5a393ee5801d461fb9dc7e563ec7e9f139c6d37ccf21572b7d8d92f29f1c7ef3a5abce39b37d6f9863c5b27abc98d2413c78b45096ce3a56dbdce67ef12cb46e366b4495eb0a58c642e77da8b8eaf53c4913ab7ae546af1687afbe38cfce51a98559ecbca78a11e90296f38ed55f55ad73bcb953cce1fabccb14365b4557696826343b9c409149c931254c536c8c67725bbdf35113243902f9738dc21ad1f)
(br 174
(pk 9 26 0x1ce1b9bf3e671bd46c82377cce5b0fc67ad0997151c9f1b01099254994086b933f5472729b3da6568f85e96f732ea92f7c91fb7fda183e1b93e34773b0d8371a74434fa1d471d8752998ce0dc750ca8a714af0dfdcc2009b4fb18c6493de7c6367a51945514c9bd2f5cece22ea949738dca9a0417a8ecf155f57a242819eb0dc921f228085f15f128991d150bd477dc119c672a715b8eef1132e70bfe43601530ec4ac63cc3ef70d51c035e61ad1b6f97d85eaf1c86e4dd54aafafa27fad7a2650d4f16ecfe4c6f9c52a8072dd7c6e85d940700a8e1a1d7d6871ca8e1ae337d262de78930dceaf5b76b733779bb285e29f14c36532db290a0b8cc02aa8740729e213fd4728e29942bbb3cb62794f8af8f1c18a38d8c29fbebd45298a131a1c7c1b2992b389905be7c6682739e62ec4e132375f4671f8e6fcf2c72178ce7cde84f1e17a58198ca23e5f43f5be4c49b2453b7142329287d01cc656bb)
(br 206
(br 98
(pk 7 21 0x395adcb5beecc85e34222bc43e4ed736f1685b85e4cb79f5f427df339b33f991d8a46d1f14d3deb1d87c6535c33df1aee213deba173267284dff90cf5dbc98e9525e0fda2535eb95a7c9d7d33be497a194f)
(br 108
(pk 6 18 0x9f52cff257664d3c3f24985a6368621d134d46975ac906deb2724b5d7a53c576956e4ade21a13257697d6ce4b2d5f4f9af)
(pk 9 41 0xc724a54bf243450aafb4d1496f258f13cd3c6d8f52bb34ee7b42593f10df32aa75371247d193d06e322fac44e78e33b97340a9e29e5a14d26fa7cbec3cc963611ebfe22a9bd6a3319245a6b9395df9304ea7b786353dc4dd84d97931dd784912f2252df720f5787dc931a81097932aec5a54661acf1e4d2f1d4540e7d928cc743b9e25e3e98c81cadc8264ad799e2a26789b9039c663155933684143e4c5465452069928c4cf320b47da6e132765eaaf8ec752de2ec5a69ea041e1ae67c59c6b89c538f9671d1eaec5a97f33e57d6113a181f497fc757a1fa1d464a6707d3f6e29e660fb186c77c9866f275d8a7b5c650850c9f143b7b958c37ae3a7cdbf3c3e32c509cec438f4ba222abb2a544152050c955da58044221a4e1273392f2a9ebc23ebd4f9910d7d55f0f8a147facaec4e435110afaa9257726b9f607c5726e54dd7d19b3d855da9fbe21a8caf53cd93c658eef2657b3be75a093be21512249d9221949376e4e38fc6143f995bcc8a3576a78cc52f98a113d322d30cb1f22933f130a9bfe09eb4762a1a4befa69e4b788aaf45aa64a6b96b9f35e2f)))
(br 190
(br 62
(pk 8 27 0x13f389922fba1df52c980c2aa7b8e430faf7448684c87eabbffbdf0bead31ce4f2c44abb0300f991ffc2961fb4c42f592f41e9b9ee65332bb92740e1f29aaf864c02630fc97924d54b5cbead3431e36b89231902a78f5a1d7ef8061bdf0dfbd18e8b4d31fa21148c75ea997555ea31bf59e343bea2df2609db7f1d5e49256f9bfefa9fa2d3c6ed9ae436c895a6773ea81cdf9f29e1f698ebdce3f93ad)
(br 157
(pk 7 27 0x1c77c7455a6637b8cc44f1d52fa9a606dbc108193a9921ebc03ff9163c3ba1cb433bf489290f97203532dbdf3438b44ef71d69aa43f44e7e6e39bf3cb1fe036f98c922ae3af4df2653ea30b47aa244b6f5329f3cb9c355e16ff77fc3e274b2f63d53eb23dbff60f8f58f51694df6a951df34b6993f7897c7ad)
(br 54
(pk 8 28 0x132ce9210b6d7aa6eb2b12a26e58dd003a9e6f8d09945e70936e29f7a7736eb5c18f47072dca638d1ebd8a360151cb9aeda6f588113c7cdf5763f1ae4a80e7fbb2337b8e96fbe061cecf5dfcc47a99ae73efb5425bd132a85a6fa8ca4ac75eef59249c577154751b7c4c8d7fb7bb64b724b7c4cbb67a132f9bd6156751c923a8fe38e301a3cb42af587d46f7452c74b5e6def724af403204f71f9efc71d1326ca103be8bf671ca78f9aa2747d105563bb69fb722a514f8f1d519aa1693b184bf8e53c83f3299496de2931a5bc63a3853d27b611292db2c7839aa01a8939c713a0e344b5e549dc2a5b84fb0fdc233dc89f7dc737c0c4bd261b284df6312f318f8b4949fa312f4f9d00db227d4f8f43)
(pk 9 31 0x9bae72df7c75f6868f07e6398c920aa64d521f363aa3aec272914c85a772f71fa36d0f0842499616d0e1338f534f17b84df437dbdd1e1f8867eb387fd63425b9be86a043e1f9b2491dc979bece69e8f4aceda3fe607c3f69c1cb40892736266bb338eb4c86fb7b83c55ce4bfbc251db96b8dff71551df316bbcc67da51d25e67e392ddfcc9a6e3884d54b77894eef7502f99ae4beb4124d9516b89e3a8f69a0e4e6f83d1269e291afeb6177b8e612a1bedbdc6848f612d054749d0c97818fd37cc735c55039f68380c86c2bedf76d2de8dd20e31e8137c3ea67d610277099e6e224928ae6e9bafbe7168950716b7c86f5debead30f553c252dcd92667aec272d0ce0a01878c24ec609dfb4095d9dcdf0d1b132e7338b5471d25e382d27576dfa30546c0dae4bc0353e9b9be43b6487491ddde6f94f5371dd4cd5af))))
(br 89
(pk 7 33 0x29e392924cdf3bef5a3df530df5a661966cbc49dd082f49bbc761f4145b1729e6725e0316c712843e4a3d51afaa9249aec28a42f30af998a3f6bb8a78f9e46611ba6f7cd32978b0ae389ebef54f929f5a0cd2f3a0bda64e1381dc84fcc9475e0ed1ede1877c55a6faa59ae4e6cab494a799c5a037323aa9502af25e1e1cac9cbecb778aaf4ce53da62d1dc5c753e1f25e373c43763)
(br 62
(pk 6 20 0x10e97f3ab42717be5eb16abdde5c897a9ee38a159316a57cc530314f2914f2ec1ad52e7fe45cf52d8437)
(br 198
(pk 8 24 0x4516af48a6127e388ace3f28f97b76451fe38a4b6178d91269ef5b76790311fe4cec1780d2f22fcb9cf7ad06c9396bbc978dc45e3b1984c229548a12d0f38eb9fb39cb765e330d412aa7cc6e383fce266e406af0dd4f0f30f83336f268714a8d47b73cbe45cf937ca57d01cc67fa2e0bbb2a92d8cf9c4cd763c9942fb6b947319fe9ea95f7931423b7d83c978ce2761264a8065c89feafb34f755f31d9cdc7c024f949d)
(br 70
(pk 6 22 0x1172648be4dcabb34f754d712fbb889710559e1dcac5af988adfb9e70dd5a1b6df07c6b4c4f356e57738f6ef98b474d3dd5079aff6f5abcb917b0a03)
(pk 9 32 0x3ecfd6fa0b39c78f2a98c533319cd86e8aa4424ac154bc81ea43edf7555e630174bedce561f1d76c054f39b84ca9e2f1d553ebb1db6da992d0c76a91e4e25fde41ad06833e7e562536821f1d8aa7cc25096ee387d1efd17638ea766e4aceab8cf27460b8d0bc40fd533b2f7ba8c8f5537cab4d4f2087c5dbaabba7c5089e7921eddee438a133a640d8f27299ef56dc83c3717215009d57a53a903dc4f3be0bfe9ea65b7bbcadeda7ebb12f755f1a7aa9bbe625e171dadcf20f5779269e05fd547b95b4cfd4b078f5e4cce1b97b841ffb7cc76521529e87479e4fec761f1c46e69e5b170aa0aeea27f92a58683c17c50f4e8ec5087df6ad0ddae71c9786edd070f8a53e285f30bce3d6a59e41e71f0bbc67aecd70dc19482ce2db919cf4671f9731e339d19de453c5e1b917ad4b61078a40a69f54e7d84ca9e2a9f4784fdea914fe77cc31ec98a794277bcbfeaf1e8ced70784e66491af2c372e6b4fb2d6137d7232ab4a7b9935d2ebb2dcfb176a78b55db8e1f8f51e3361248edf3ea91703754f29f583376c3fd5153882e27032dc3d8a3a453331a7d5e285ef850054738d05099151af26ed87c75850cd8e81)))))))))
(br 106
(br 125
(pk 8 25 0xf2669b7c97ee3d25e493fd92fb4586399fa6a72e13b6d4c825f2eaea37937bf54177797e1eb38fd7933fcc66ca7d4632a2c685d529ab52884957b16823b2e79b8a99cc6ad3ed2f19efb215e7be0bc9ec92e4bff92e40cb9d314fbc0364cb3253f1b42dacf69b6f77a6e92f227d6254b4953c719be8a6625ff625e1b9e7c89eb431ccf279725cfc672fca8f5a5f93c71fa497f46e1ede4e0e5f9ffdadbd926d1b9e4e7c10a553ccf2853f0f894a8a7a7fc70ca4ac901ae4d93fde2f26493930dd464e2254ebb)
(br 113
(pk 8 31 0x9f7d6e34f62a8b5d8d092a07354aa278d835bf3749fad36497a5df31729719a7eda871aaed9c83a5c2fc94589f2febb1b92e2fd9f4caecce92124f13c8a11bcb354762a4b4bd79a9bbdcf1c93fc946df319e5c67b909f6f08127907c9b5c5ec1c4e6aa2c37ea869ebf4fd1649e38d713bfe410c733b5dcadf34484e4cafa6f8bc6b998fd6cb4c265a66cafa2be797edaa042f7cfc98cfdf7930a72a8d0045e1f454ff8ec920e33b95bfe9ff1c4e17c59a667417377f4e3f2b9732440cb19cf9c1d72271c7df13b693217a5a7c8263b26bb5309ec9ef)
(br 105
(pk 8 24 0xc76cafab70dcbf53d720bdf313a0fcddf6ecc93e9aaff84f84bebb33a634f34c19bbdcbadc376719cc929a9f508a786a813882f675bbe4db1c7bcbf138a7dca561bf0529736e7afbc40be627355e4dff0c7d30dc7c14fc925eb90d237450b3e5c270bca79b6e6fb7a0e1bcb39b8bf53c37331c61b98cce4bc42df19df34b4dd4fdf2299382065fac963712f64df4555c41531f28fc9b5ca84ce25d9cbf151385ea94fab8682e4a4b9b39b908f7724b8c71f51bbd6f0e4505e45ffb3af319ea15f4b66c928846f90a9e793534b063efff4dfe6e1f43d760437217afdf364bbc27f584e895374fd17c7)
(br 108
(pk 0 0 0x0)
(br 93
(pk 9 28 0x842f69af5dea792f208a7e79152854996ec451a97835b2c937d7241d9c07442125a306bc585fa788bbef109913256149f3cd52532daf66c80654df9f87d935d99e279dfbf42de77b2f13d47faa38b4484e57671f5427cf519ec4f50233365a6969f92f972281f549ed139e67d195dcf95dc16ec944b853c9be666c8ec67aba5e78e4b5c61cf25e8a5f8cc67a27fac9e39e2971c4daf27b33cff1f2afff5464aa9532dfaedc70ab5c1a9797a0d265b52e8237cdda7e4c69f1d2d46829f2d8993c9de99e0fcbeece3a7d299ef2a84cefd9c4a3260f9b28225bd2a456f97a5b1f4fde23b5195455ae06390ef84c54f6ef086287cd32b0355f38074b9fe03779ed66ec977edbdc99552eecca08c71135095bdb227b8e13bb23e0f85bdc0381fe392bc9a089957abfe8b084ccb324212656cf273f5dc38353f250e4c7c0b94fe6e1e7df8a10d22c9e29f047266ee47671ca827ff0c720d1b3c4e9f154b69cb92fe4c1390b76f1153d94094663cbb5cda9ff78e215e399e4aa05b4bfb767fb3c5164b7f5286fc9952456bb8edf2da2d544b041b3f3b2825425ecbfa63f2b)
(pk 6 15 0x4854b29e821b71c519f765b71cae130206fae267adfaadac930939057e13869e667d8fbe2bac771db7bc435e4c836e284958c835209f7e7e4389936d11f))))))
(br 71
(br 125
(pk 9 27 0x11435854a255b0fa7500a1dc4dc3bf61eeeee46843d9f87a5d9d5abe7931d67953efe43bd18b7b9153e68ebb0811eb3d57d5fee532aef69f65b6f86e7dcfdf286cebe866432708951aede2fb066e865775e3b25e4ac37648372d41d3f754fd8f08b3e16956792f54ab893fd37d2bfd0628f419d3a0c843e54b89ba50b53fee0f8a8f6a10a8b4e567bb2b2432b95a1d771a14799c541a7be4c1e66dbaa4367b68d3abc7ec2d8f897c3929e01f764fab85e33f937d4cf7a79e4fdd40843cf2a0dfe8fe9578c2d51a5f2b1de391457df3c4aaa45b1f1daed7e1086e7f7ecdf284cbd6db44bc7c958aeaa95f12f3e6bb8a7d8a1e5657615240a8c6e873e2bb7d14a9813c850adb761f55210a2d183caf8b3ef7c5ffc9bfb4df9f10c6e57b3c54a6df4fa0fd06943bbbc2f24dcdccf1f1422a279be9f4af8b0a1a3126070dfdd4f)
(br 113
(pk 9 30 0x3c5fa249e24b7b5ee5f772ed83d5e392496801f26df2a927e60b7ab6e2bedebb124bb6706db3d7f1c45dca19bed53b64ffd63ba6ff883acdd9c5a43964fd508f56de3b3be3b43baa4e5cbdc9e3b99959076716e49077cc5e33ed027daf271b65ab371d92f9613999a79b2278fabf63c9fa49b74cd3f584e4adaf5a1809fdffad5de4dee4bd510cd87a8dc1aaf6dbe88a264958d95d72979fac91d13bc9b7c9f793aec776996e5c8ee862ec959cdf7da48cefb219684f5785e9f7931f41b8751c53aee3c41f7d72d36492f1ddb7b8e19b90ffe1b64f96902daaf1d7fc02a85e4db2b2454e49698dd7e06dc71477416d1d22d2866ae2d96843263c4b53e8933e45a8ef14b65e9fa0a7c54e5538c4fb14923a1931b8c769a07124373f1d8e4749ffadb4bf670da2c757d4bc8b05ecfbe4545917cadbe81daa28e1e5f8931517ee27f161bb2f224ae3b94caac95f4bf1d9f7ee3ada4bc0417aa7e8f2070bd4cefb22f544f09cf30b62dfa7be5e4bc1398fbe18e2f1164fb42d1ea169d2985ad53abfd0c71d6d29df49f6fb6f16e2d0c434788120e5adf5f9ee94697d2fc672acf3c7dc9f31c78d28ef1c142e390caf3f5de1)
(br 109
(pk 9 29 0x207194b6f751250f5176a38b5d99438af7ccb78810c989b7a92df9796cd925bd5e4be1c4bfaac2a987aa8e2d43256f5884921dc531377e1937372afae4d8cbfec21df1d0044cf95504f7a87d0c434a7da4afc09fcb1baa05b46cd9649247c93b68dde4d1573de4f98e1dc492dc225e0f8dd03876f12d45610333c06c2064e0e097b7c3ba4a5ccad5214aae83530cdc3bd7dc84a33226cbdb780d2c420f5786ec3bb0aa6643fe224ed4fc1f5f82757c0fa8ccc809995aafa26e610fd1c965d972c978b6a8e78c1d84061ba7e5f864d57c8106e41fa0dbe6c8995a071994322bdf9ba9e78bec3ba07254bdeb16bfe4553d2c8625fbe0f9b22819f74722afc81df7f50d92e130a8fee40efa9d51e38bf7787b75491e4531453e7e4ff1dbe2bed228f8a2262993ecf44c5112333dec91d3f694606515bb76c93a95db77cf19f9be9f2da182ec4e13a22dc26c1b8a011e56dbb2ba7c143f50f3a39314dd514e1a0f3db7de26cbf16a5f931df1434176ec3e5f93f573ea74a7b7fe6bb)
(br 93
(br 103
(pk 8 22 0xc981ded2607fb69958e38a3283773fd19e94d08775f877ef1122f12cb69abccf81d12b376def965e72631c6844f1d80552147cb9ed80245132120757ae45fbe57d102af0d1df7d0cf918ef13ec267712f1a6ec15f0ef2153e26563cb7ffa8a822509a2b2f21207374638e6d4a8938c76bb37d143b90d5c21be99959b37d284cc0e576e30f042af1db6a50f93e97e3655218ab7d923bf3706e0700f2b)
(pk 9 29 0x1c70aee9967449b77633f89724900cb93b9aaf944b4cb9efc44d7f553f15d8776bb3b4c655484cd52a45576ce1af92b8e2d7548ca9f132891519935464cf261932716c7c8a0357b24aec5bd66f03881dae754af373c5921a33fc9a10e4f268adf1ca7edaa643cdb5449c77148993aa351217abdf2fd0680c0344a195d9aa36df2756e41e193876d4b21ff4b91b78a7ed95cc9a78a515e4c76d31e6da6b8abbc2f10be54cfd8251b72f1199732336d153b25f20f24bbc2f6de27ed875be0dbf5f32bb28889df43671990bcd54b07cc7b937e7e6ff3201a48360654e18ed71fa432716f9bb260e6f90dc7e56197be67e89ee3d779e3ada3b7cb4dcadcdc1e4bc6ca1df43edd587f97fc87b91385e43912fb5cb7a8273e030bcd904d3ea18fb10a1b39c745755a78ce1026743839f625f9e3f49cefcd9ed3e10304f13e4685e2750283a18db432c2ace04fecce75ae41228d3d929167c432a3a0d0c3cdff933f6f3c9bfe2145da218a884fd671daec3b912d376dcdc6846ccfda4afc0c73ba58ef1c1e19c77df430ee486c953f5de1))
(pk 9 28 0x2e5df83c6514f5fb0a899e2842f7780ce4c5a264b6a33645f97931d533ede2bc98a11d670ecfcfa9e3076944a78f98403970eb96723754083df5367c474ae5450a7dbefb28cdd0f528ba0cb4665ff2bc9e41fe636c5ac2bea055e37144db1dc6e2d37c979aa3bd545acdd2df842045a1935cb3df37d0cf5e2f103abf6a8bc53755da8167bec1b96f7851ec8ee1ea27884955ea5b04e2f0bbf69be493272bc671baf306ea7b9b8cc837278817fc3d57d0bc81c9df519e0fcc84dd5f53fefcd3c326b3777abc3d5038de58f17addefa93b9baaf9121eabccdbd5399cf364b2b8b109aa0dd29d54bc5b7437d09ee44f34d9c0cf928b64133bb2f4b281c28b7dafaefda683ede0ee8912131dc132e427f633ef868cf8443c1204df1025467133bd7a0c670b44c7beaa0fa63a0e09fd2b94f2a7d80a8c3264fa3712c81e566f86e69c3b3c4c840d7601688f928ae2bef92b6e805f25551153e5aa3b1d37cdd90229c54d51d135773ebf43)))))
(br 91
(br 108
(pk 8 32 0x3fe929f7bbc4f4f2cc954f63b6992f0d57a072cab7250f56d13f4909efafd199e8934c80dde1424fb7d5d95dcfcdf631d8527457c214a50f9ec9c8381a0734c0546860e9387d1566e8f0a19f8995169bbd1727e63bdc27257dbbcec9fc0e5a12bbea8153c7fc924e3b5b8a4d3c97abde26dbbc94498f01a072a71f6867dcfafa4af261f1dd445affb25ee26454ebf39593c03670959a70757a192f57631c8a4f93cfc3d4d3da81c27faa8c434af2645fdc3bef3394fad)
(br 66
(pk 7 22 0x2cdcaeca7dca8113229e4096ebf2bb275f46d53c17d77844acef53dbe3a3b69d684bee4744ca81610997913a2e4adf5f78e5329e297931d51b940e25e17a079ba8f69b95985faabeefcb94aa04e3968f44ff629e1eafa5f94f40f5ad727c9546f734d6c42e56a256c7897d3713272b2d8995171d3ef7209422d2488709464178ad8b44ca8abfea16afc255b670c7855dab54f97)
(pk 9 27 0x970c7aecd3208bc6a7e2910479a8c6fd92f12e1940c7e8392b40e0ffd601b4f4deb1db3eb4a6faa8caec2f699298deb329027b908f5b4eb4f44c93e4ddad1954dfec5f8bf9bace13f78bf298a10cafad76ef7ce9925c974be3fc98bebd6aec94becba07ad3380c3ed7006db53c4bcefc4f0546febea3d0f84e4c8a7a5432bb0bf0abc0bb27d325eaf41df5194fd0ca4bcf2c0804cee3a071f84eb91955eaecf5de5308708a64c8fd6156fb9df464b8fd81cec4bc2ff980d5b17e937fe2be300e4ac0227a8c7663698bf7dbd87d0c7e853266e5dea787a4ba070f0f8edbedd8e92f319b6aed4cae486af04eaebf1094ca7b5cee2984e319b6d95e23b7ba292afc8120e06af77b0f2b00c0bfda0e9f1694f0a9d5e7eb8e2d5ca0741cb953d4c036317fdf87edcc7bd66d1dfbc1a17a2e32a7edf1d3ca1deb35dde53ebb17e4c95de1a2103a9abb53cda9769887eb0bc3b938ec5aa655dbdf0881cc63be1fa853fee88a78fc10f6e15110b8e2d139867fde41c83efb387a434bfccda9fa0e3d77ecf29b8e7e8a9d5da81169eb3b005472e1d93c79077d5c735c5a53d50a07207c213d109c84dbde530349)))
(br 76
(br 92
(pk 5 12 0xb69922ed53719ae55a677d8cfc71391e8603)
(br 98
(pk 7 19 0x35d072572b2d35c6be78a6292f1afbe49615303f7c8a1364567cb75dbea576ce210dc1fcb8cfb4112cee570720f799bf3ee64d3205b427338ddb7a18c22055ea1fff83fee0f0dc5a4919494c242576a6438f)
(br 105
(pk 8 28 0x192d357678cddf9b6c2aed161f838cfb5cca9b9a7375b7a8119e7e33f1cff85ff52be7ca65763aff9ae700e8f4ffc83f2dbfe4e05ece5357a7e8c7d89c5eaec83b38d73d09f8ebccdb5793e670bf0b9b87cc70cf5d8dc5b09fbf5f4f9e6e103164a2135579a0bd627b6f61579f2af266ef16d1d6de7b54a7c8393cba8d0c57cb89ca669a1a2ee46720e2f57b9925f2497a04c37d459878ef95c863b0a2cd92736c37f7)
(br 99
(pk 9 28 0x8b40e631d430bc5af110d9da6f59164f0dd15443bf72b2a86bea5bc798e43738a07490133d543cf33dc47986e3371d03f6642a4aafa86f777e7710c4c8c769a0fff05bf718eefcee33850cbafaf7008b4281da71612a7d0f7cfb38b0a391e633ecc8e29267f1c373d0e4cda2b4c849716c78867549909953aec6fa198db7479a88543c37cada6218cc7a2d576f10de7c0f6ffd97d1528422d4772b431ea7cf304049f142beb959c633391e545e263210a898638e3043dfb29a5e5784e3c9f5113f1c2d957423c4ce09d0f52eaf478ee215131a5bc3741cb289ce3df62cfcbe92eb64913c2beb40e6771c43923c94443bcefbed03afa3b20a5e4a1337f959bd4b4a33e3bfa3b7a185b1e10a0c5648ae2d19877436495fff13abb10edc01e39e84319902c913eaa95dc0e31c82ce370a1d3b2b004017fcf721e39bd6dc9fa98d3de30dd922727f075034dca21023192f6713269e178ae015b10e7d149304791246e632090d76b7144567c4ca9b96c424af7a90ce7b92510dd924940e363b21e7e3b92a9b8a885ef170cf2f161dc784c96d4c49d3da0b485ff0854e99)
(pk 8 31 0x5a4e1325c8d3af14dfa279ebe45a21553a88fd25de310e1c990ff8772614f7fb61ea8facc97890f04fd2a7673c7bf13b9bb95f544bf6f0f5a7eb9af64be5b477672e45e976de275177e1ecf8a92f4fcd577ee6fd51b1cb69a78bb36503bfe17b243ebebd68b69b6f4b942218a5760b5db35c7b978a4304dcf264c8d7328859c51c517815f90cac44ffc6cf61de2b3bbf7b8ec1086824a7b1b6a6f90fc26426eaec6510b3a3ddfad8433d1eddb1d16cb885f21f9b664c7bbf7e877fd5e61f1124ee6ebeb95c1d1714b7d2de1eaf935c7b97365eb36d92793278d72a1fb39c7265cad3e71f4ddf8a745b789ce3c7b695094c5a27a8bbf72b13a7d1e8641ca6396de2717fd950d323d66b9e8dcb90894af5b6baa6c95f92ffa074fcf58dc6d08bb2bc9e204927a169dc42a20ffedf3f5)))))
(br 86
(br 98
(pk 7 21 0x67c0e02d1fb6e07a39eac03b0af8a9d79aa9cbf157f8e46cbdcceff9aa8f168c68b7b92f338a9d1e2bd57930b62be42ff104e866710d7e4f537040b6cce22938ac0ebe8db2bf1c439f115ae54e1b7038812d39bd377ca988aa79162722f7cd92fd54ef933a18a9c75cde0e3e44eeaa07435377ffea044d1277c8a8409c863c3a99449e3399467fa88432c7842a7aa49f1399d0ebb)
(br 105
(pk 9 27 0x45085924485ff62aa6f5a9e142c67ae2e13e7c41d4f4ac53d6e3663e8333fdc8236e832dbdea5a615edb43a5e278ee17b4d52635f82996f2a97e27802d91dd9ea6eb77ae6e9cdc8a726669bdd049c451fbdc523a71aa11dc27c15f7ea0db4fa9e27fb142b37256553c8db535f4668bb2fdf2282f1f92f45c3e5314c42f95b87c8387dc9a4ddeb5e6af17fa641c54509dcc2bf4dd4f1a0bc364ee3a8f698da815fbbdf2f591229d79deaf3392b7d5eed38a06efc5caa7a6e14f5345da6a96f57d56569f51cc63b93c70ce771eb06ecb97e2f7d9c79f0a4774ddefaf9316cdf41d9cbf578d99f54a3cdf53ebb3dc1f29abc95aa13da07155e62bd29dd6e2ec6d90277d37327ea93753c2f7fda6278cc4f16117a6af65eaa76dbbf09fea81deb7c8a7cf89e36c4f465f4f4efdbece3a9b2a95e67b256257dc5bea36d8ca38f0f14bdb62947ad8d99f50225e2f139be7b0743)
(br 103
(br 89
(pk 8 23 0xaa799077528c4c5fde6133521ed2f3a7d968e4839b716630b4e4c284264a791327b1d83a898f3c099cbe0ec298ca331955fe19bcf813ea9b6ea573d8dbbcd3f7f46da24133cc66797ae0e7d8cdc132047209b1fc6026db5b4219b85b79a2c949ea75d5678a10bc6813142db7adf21efec1f7d8eb95942830704e7c2d393ef2f3ec97de64fb641319b9073ee8b9baf31029331f884c80536feda67931fd4dfaf093f68b10879ef8cf047263e7d899071d1a4fe14267c4e561ca8fedbf444bc4bfed16c29aee56391ffbe508927d9def3099af530ebc4fb8b22cd9bff50a109b195)
(pk 8 29 0x57640e94cbcef131cb9587d4c4b14267c4ea8a70706efa2cc7c4dcaf1f8a6a312545bea972b1337ebb7b8e516631d0fd14da125bdd5a64741c1cbb026a73e29c0e4c92475ee1fa2b3dd0663778843e828b6484cf37099af37d06bb27cbb6d9455d90239332f81c40ea71ea23ba8e25e75528fc2d710b597b3e0e0bc6d05442683d194c9c990207723e07490dbdb8ea6a27371f8723fbb20e393531023b8c99072eddff62890fd47db6d5d9472657e36df645d28bb081db6a6891cb9591fcdc53a648b2d23d8cc9f581f81c5ae564acd91b6408997377ae88970af8e6edb12fd9b7d55dbbca10337fb1422581c2de36637d5eb57bdd9c1d81c7777abb31953ed3ec915d3))
(br 102
(pk 8 19 0x13dff3646516924329dca3f933ff5dbdc4bdf62d1fa54b72659eaec7494f1edb387713229d774651c5b1e2523cca423ec7e971693e66cf43abb2bc6fc48fa38a6ce13b5cddf2b2bb266895fa6414bdbe673a8eed3971f72ef63c65c74a904290a12ffb178844bd290edf698f83e5a1e63adf0fd5d92d1835077d5cacdb3a87e2054089a189bb978dba927f95946bb288fc3e21457fc82356a43e8393ebfeaec421fa2ab95d994a25a1e6cec6410df9331bdc9f3b85)
(br 79
(pk 0 0 0x0)
(br 78
(pk 6 27 0x4b9b2557370f90d4cdb124fd3665cdd54e2ed03d114e09071022eddfffc4f0fc3d425dc987ea6771507e2f27ea44218fcacc60ef462c975b256f71945313cf5f5)
(br 110
(pk 8 24 0x37c52f26a84efc7a17a5bdf21bf631cefebb1d8385dc50cddc7324773389e1a3d16be4a26c84bfbf674f84f354f421f7e941ff2b83a987a497c9990d95351b95a7c3d442f916863c789e637ae9b83f50c4f1ca071dde4dc76484dc829f5154dd2b20e67395b547720e4f256756885b1e2ec665eb2a77b9be6c9c9bf5f23a297ac2f3e7a0d92f718f075422d7935371cb8e19b9320aa9d78863ba8fd441d46a67b57a3d477d44c85fff)
(br 198
(pk 7 30 0x28a1829e0f168619b9b2efdee63793450d4b790e6632abb1fbf57ac3a8a38fee8b388b431c99dd4611bb072d256e56e6e31d798fdfa907278ccbd6f95ba7d3ec7c2dff82a86a8546d71f6cfc710ea63d76c67284897d92f35f24f263ba8aa426f74fa2887175e0f8c76a9144f0fddb14bddff17966fde21)
(pk 9 35 0x3a3d95ea72609f7ec551ba96f76c8913c9f94e1b3db373cbe4770bc178150c362924bd6a2a364bc9bdc34f63aaa1fa870381a53d4221b5c4341aee0e0eff620b3c69e4669f90e0e3a63151f855f6650a13bf7fc4f43924f503b8eb77dc50cdc670d0987d7d02f433baf3354757da7e7b671d19b9ba1a28508d54bfe133543f071286c663a5a6c89e6386731f8e0e91ff686a6e31e5bc1a838eab398e205466ca5bd52feb9b87dff71cd5c2be2ab8f923c987f7c94263a87451e8cebb20ed70fd2b929ed14296ca9bbfe168a1c916d094ece453abccccae2c3e6aad8897932567869b32fb2a4390731e7c4932b95a9836a67207f44c90651f90e0edf7e85a1f9513d03866ff50b7bc225f6551b4387b169dc97bfef924aa113dc7670c76a903f3720713530f92b31b24132a6efaecfb17bea1fa54a609d122cf6f9152494d9e3a6afd85e1f73740e0ab3d769f1f9af4c88426592e3baa4afab958cf14f69f09887853187dee25e55dea9af)))))))))
(pk 8 33 0x2485af15f9aef5a5cf20b65ca11ae2f57831e5d2f51a88a62d50217acada60f5bc0e1553cc61b8a42fe7deb33b3ddf8a9c431f41c1ea94119b656ed3e874bc947a533fc1f3951bc98ebdc990188b7e94219db61d3d4fcae8f24a8bfe031538dc1fc52bdff438c73547725516985e134588443537ba2a3cc65149c21508a1c91d24a0ece7fc92bf2b9b67d1e1bc26153c8b9e51d840ca2867ae7e0bf9f6d82fc2261323f5d81d3d92bf4c3db327ea51db6875f85b80c3fd54fc51d219241e39cf0799d9f8fd26450650914763bf25a5f4a790c72f94fdaf8514c3713c2f5157842bb328b8b429ea77d15ded45feae56fb71d3744fde0a7897c5efda8ba6e881153914f4451d1eed554b7b4d070dcf9392fcd7ad0d)))))))
(br 127
(br 140
(br 110
(pk 8 25 0x543be168dc57c21797e53cc9b325e4b512bc6f347bb915cb97b8f3ef68f653d50b08988f7b732b3512fc1e3d89b10f6373b20e54d617ecff9c1df12f9a59ed28a4c409f63cc1ec462b92a53c0f3fd54fb6b12bed699b9f3595e134c2f168a11dd667b9659967bff509df6336d599e50717ec46934d635baa5481f7f99063f6a2f61a331ed5d660f143e23d9292f3b4312b1e2aab37b6f8a9afdc6ed72fb4b82499acb6f7210c5bf1e49bfe1789c63a6e644f598c38f20a4ac3414340effbe36f89e5fa9b8ee0e7dcb16907e63d37c6c36ff0e44d97a0716bdc5450b595e2794f311b8f88614d992f29e728550f086e598edf617a0ee52197e7b7d)
(br 89
(pk 7 26 0x2cc1f93bf044b3e38c352f3d69af65ee19fa81c4bc93478f36c8f3b91e7658bc8d676268a122476af5cc792fcc8f3583c509685f98d1d9796786aed038f834ab4cb36fb3a5828e3f66495c8053e3b578b503c7ac9660f31ef3954f2f5922f61)
(br 113
(pk 7 26 0x3386eaeca66de506fe24173d1e7285e551d8cd6e9f06e02e2f1a81ca8552450b592f7ad7d06e331bbeaec1bb41e7264a6ee3c509b7241ae35b8508a969b5ed3e755fef125f661acbd5fb7a8dd6e498ee4bc83927f92aa106e557d29cd03f664bd7d249fad32985ea975564bef78d78514dbe4bc3e9f779670c3f49db5decf1b7349a76fb7ac2f961428383cf64adaaedbff3)
(pk 9 29 0x1420fd9894b62db107837ec630e2853e41decb33332f494bc4bf6897ffc5c89f79e25b9556434ae7b6ca4a1f3e4ee35bf40feff70f24a7df8a5ed58b48951d3e82374607a0a1b7181e2db3325127902f9e720dc1c9789769e597b0ef86d367ef7e827c92bbc92f7789ed047c775f8f73db165e3682314adf9a25519da0717e9625e0fc125ed142d6c34d15699f2a7b08726b674f929a653cbf1689f5083f5d81cff6f7944dd1dc3e285acdd99897b68a12c99ce42eca9c6bd5b65542aed3e0213be54450929f3b42d6d92f11e2dc0ac9bff5e47b173761b4c78aa97fca0b4abde68c42d0b38566ac8551f6615aeedc726ea8ee4ad5abb51698b5855098a3cbd1ff582d274d25ef1c52cbf0bd450acc266236f7a513c81d1ea79ffdda085a5f8e47c555dbd825bd339dc3e273f44f57625f2da62aae6f88a6df49d5e22d582e33502efdff33a64d0714fe50f5153b2585deeaa58a7afd864baeda65b96bd6bea48dc2f))))
(br 154
(br 108
(pk 9 25 0x97029a72bca2e8398cb30aaf9b6ea89eaf4bfcc4b44d9167d7be5751cf6556d4d1dbc98efeaf964e4c7ef4b8c72d767b9ba2a8f75df89f3dd8b24f6718bfef17b9ec6d35eb4bb6a89b244d48f27cba62c8590f67b3164a2b7399e95995d28a16d15da4cf9ec5983a9e1dbe5471b1dd6659312d063caf26a95524d97b692b77efe8e56189ddfb3a50b29688b52dffbd2f44c53d5d8f9f2621deab0abdd2da0b8f7ca96169b47d4f3763ada776f8776d4f964622dddb650fa585aaf0f553c93ee29e509ee3c8da2efea8ef74384c4476fb7b258f95ea78aa5adf35650cb8aa7b7939ad630a53daf476df0e5f91d9c9d4dd7555e2d142f16d4d0eadc76a78af7dde86e894f0c72d9dd03b7c7b9ac2513a6dff8c5ab7543d5e4c921db8d3ecbdfde5142d607cdd9c783a9a8f3fcb236dafd6ed66549f64999def4ccbcf5bf44e49fb92ebc7db7c6d1ef9bd6fd9f2cd292f943db3bd65762d5bd9a8e1f2dca10b5649b5e00cf92a24aec924ddf99c9a2e44bd6af1b1c7fe6642d394923969cb99c6dd53b3d)
(br 114
(pk 7 25 0x27ca843ca6210847494f724e5c3a3e1ced1544c595303c3bcbfd9449668ee3cc32cb32e7ec1cb8ae4e8844a2873c7b1303fdcb99a24c6f69cab9971da9e07b0a5deece7d479ea8b534509faa385efb3fea697e4c2cd9bc99e9f2b94900bdc1eb325cb9b2a78a11db24269aabef997dbd2f58bfe24b3885e4c2ca52baddd700b3de4c26872242f14277166bba3)
(br 113
(pk 5 17 0x12a7db4508e893fb4fb7c949cb67face5c669aaed866ac2f57a1b6f3eb2c8f53)
(pk 9 26 0x3a68e5ea27c898eb53be341d2449a323c8427af142eaafa519a03c3e9a284b243fb2d087684f85ff6f8a629ff182642227fea38dd9083e5324b2f4f8b50f1eb22c93cf929e77126bb0ef285e1b4fbe50e394763d9e94f647b976a8e17a1844a4abb142dabebff85a7660bcc59d2c37d13663a16f8a2ea382e53c509c98c4e58534664fd7ddc966514f8394a74df9641dedf56d1d89597fd9bef18f76387d0c3bc0e728f36127944e33f5854f0943d459c1f211cde7c6cf667107b35b7c653c21c2a2556d5e6f70987f7618966364adf7f8ed340f7e9552d0d508ff27be32bb53d2616baa0eff6c49fc265f7253c55a229e3e3b8f9711727d978e2956e8725f6bc8b5f6259b1e9624ea73f450a8ed30bccfe4c1f3da1c50b686e7cf26fd1b3b28891b5947bcbcaa3b8b6f23d8f7f63dcb8a1112b231da789d173b7fc631cbc3be113f978e2f6dab9798f25cf696f365d95f5720bd78e5594b94f0fb2f79333a1c776f84cdaf766099e23e614fa3ba1d97be34d29e6740f81037f67d90cd56cae84aa3b9e53e9f4425923fe48fcbd8534fbdac5d905d7d8b984ec285b4862f6b))))
(br 161
(br 113
(pk 8 32 0x55f13cbb560d2d14282377ac97e7967ffe62785b5e59dc8ee4bafc539fe0d54a59fe2d41178377c951e25e61986408b504ff24afdbe968673e9897bc9f7986618dd660dc94b44bcb42ef1dd54dfe383722e25f7a1a2d3fc3773aa5068e01256f9b0f64e25902491b837c31767cebc5a16d323faf62a2dfa85a5396fde2840dc5b2c7497f341c2f97126e441548dd7a17ae59e28437e33fe6cd31dc721bdf248bb34e0e2d399e77930dd7e37d66495fa18b95f86ee77fd760d6190dc73e7deb25c85b669731c0fd551c65c509aa82a91c92fc7a3947dea9f4b2cbdab0bb0b565b7be62771df61baafa5902ef6b)
(br 109
(pk 9 34 0x2a901c5aaaa25dbec7bf15dc4fa867fc9d5bdd7363592f790979bcf16eb036e1e44ca3de9aa3b90dd756f40e409fd31c95fd941d1b81f761d04d2f1422f52dc31cbb138b56443513ffb7a2eae09c57c310d8dc4c92dd8e94f06f03b6ae4bf5bbbfdc7b7fc4eb71dcb266563eb690dd4142dd86e8afb653c95c63c15fe142f70d8dd6e75679ee0897a500571d2f044368f053fc025eaa82e1debaddb29aa212c95c972f6f50371b2bd2c8852fa3ad8591029796e9ce3133225f66bd2e60a415544bffef9ad8b21b9422aed0e35b58eb77cde7d4a0dc4c437fe8bdcff16e196e0aa0b8854bcc93a0fa3566713701026abd0664c5c7b2d07d51ca106db9b0de7947a85bd4764da8e3af22aeca098428eabb683a376622e2070c1730fecb29652f0816b28ef695f16ad82144bcda2fbb17a7b132ca50ec6c1b80b7aa077f9c997894133634a786dfe6b58e3ff763fca11ffb4cbe0ef87b007761ab1c5aff6047fb8d0387d2b8355450906dc7fef51ecec9792f93)
(br 165
(pk 6 22 0x1f6979c4d08041bf4aee5941bf6df1e2686dcd90524fdc36c59e6f86ef18376cb58d6508373ad4ea64ae4a75)
(br 73
(pk 6 21 0x2e45a13a8ec55265513c508b4df54954a7bfd0dde548dcd6f73d9281a97139aa53dae072bba251d4e0094f1ff4c98e21)
(br 101
(pk 8 24 0x5ea58dbde55f2e1bbfc9797af422557dc4fa5392e73470b7bd6631c40fbbdea3dd57650c4b397a8eef28e37069696edbee0b90ea4310ddfeddaa5ef044b94262f154a096e82ef77d9b25c375f95225f03b7c7209bbc98e84e7bc0e6d661b5f86dfe6231c11a38a16fbb2d956edd8dc16f51f44be5e1af76d05c6ce32a9656c33dfe2afb2cc5ad905e78f8e73ac836a42bde8e6ec2e551d498595d181d97ae5de31dbe49863d790d6662a783dc6f03aa90df67d8fa31c19336825786ef26d94936f97e825bcbc9720d109fcef9884d50bdde5fbfc2709f0386e40fde4bd794f207431655fcb7acc31d889f4fb53c6386e2d598f998ec481daa5b09d0cbfea827e75901)
(pk 8 45 0xb3622043d5f2dabb8a1502fa78bb0d7c64afb7acd3494bc99b9fa1789e41e5bdd063182e647da5f9224ede2757b7c28659a64bdf5f8226cc7527f320e5a7d44f53d0c638b625593fa4bc2db65df312aaccea4ab2285ee7b964fa542c331c62d915d92f3548404aec6cf744bfe71cf2d7ad37cc4eff8b55e2c90c0e2cf78a782da9e45f6da2847545044bd2894d857dcff0faef7cc4eb2972fe9908973beaf8c95978424349d99fa2d64bede2ef532204c50389cbf615f35cbffa9c21849d4e5980a8e3681c1a978a12a831d5d80d15929931fb252fd4f3d8817fc7d5a64492b7aa2ecbc4e2d0bc9278d76df0d18d98c7e68681e5ce4aefc98d3ca7abb09c9724685b2aa11427f8dbd6a26caf45a37))))))
(br 196
(br 77
(pk 8 26 0x3fd0e9fb3cea15e09b40e3b868e2ddfb8768c61df4b2986565977bc4354c84ebb05770eb1ca78cd776ca57df7f60927ce6ed651ff6e3b06cd2bb6dd20eec75defa98bc5d0a3d4c868e7681bbb5766d874d1dfc990e00a194f35bc5e4c749319b763975d6e595039d5523b4dcbc0caea4b2a6926e84eacbc8346f14bc97e5ee38e4b2add84aee85def12bbda621a57675476a7532366b6ca7beec59498ec774d5b)
(br 120
(pk 0 0 0x0)
(br 84
(br 114
(pk 7 21 0xf53ceccbbc53d12e3c78352f4fc2bb592ba9e54da62741b38a94f9754cd4fdfd4faafb656ede4d15f4b1287a09252e4daec592af98dc53df37783ca614d4f2ad945385e5ccb8a7b10a78f4fa0e5e779b46e0b9d892b913)
(br 88
(pk 5 22 0x4be5dbe1b07aa33c1c72595c707b252df51d84ca7b0a0baf4a65961)
(pk 9 33 0x166626b6ede4deef11442ad77d316994f59d48d78dd13ce53b8f455e386ba940ed363747a27100e2ede4d2c02df5ab1a2d897dda6b33dc02133ba7eaecf7dba53cff12ef95d90e0886547a1e10fa0c81cee3d69f321e903a8be5cc94f251a35cb7bb2aed7d35492f9d5f1f3c2087be891e92f59880724a0710c27e56b29e40e771af1ba2efb2c914f37f947a3bb4c0a1a54f1c21a25a7721ef33d5208cfca413d0d25eabe53e0f2e0baf4b2ef1726ee5dde499bbc340fee0d43a51883dd5130ae1f840f59cfcff3eac253ce36ac86201f7cd58885cb92c90e0e3d9290f2f3df8e01ec65ca7a077fc7aef5c9fec2e3cd1dc7825ef73da7dbb413b32e2ec55ad121ac36adeb112cbc7cd1295be224a8d7df88076726ffc929612cd05bcd7ee9f8d6264b84fe66feec672a2ce187855ee3b6d139d71a17259252f071ad927ac954f1513f796e9624aca7c54275d86b9a53d5dbbd44fd6189f7d0aabbd30554f7cd52eaafa3ba5ddf6643857c5408f3975b8ed864a8938dd50d01419be990e773a9649783abb05dab732332bebbce59640e9772babf512e5ecc07fcfd67a7297a638cc86bfe49176393f5d5139f23e6f6a9cfd754896b611afe6b361c78dc728c724b153)))
(pk 8 21 0x3d7be9f859c99a7c7eeda2cbdfc459e95982f1a0bd07279eec420709ab6be71ddf572897be4f15974957cf476493bcfa8f7cdcf74cf774c144913dacf7d94e5739af0985ca946e434af9a07005adceb924b4deb125526b41c207f4224d37732281728dd664aa6e7a61e385e6235b0875b57d5ca5bc4f4bdbec359b990bd0c9f986692f78b56178edb7e3157f5622c2620decc86e70bcf7e3a075c8d971b2ac9cab324afa53c3d59cb9dfb117627a8be6f918abb591b8960a1e8bc2ca4bdc778429e92a6138d3cc44bfbc5d82e370bca63699))))
(br 165
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 203
(br 89
(pk 6 20 0x1b505bb4f85e3fd17df51c9a6cf9a516c94ec65ebf316efecaecc5f32a8392c2bbe29e978ebf516894ef840ef84c65954544f41d244bdb5038bf3b3a3121394f54566ef)
(br 93
(pk 6 23 0x1fbbf5db8e1aa241ff9af9ca29483d9abdcb2dd51694f39f08974ca4bbcc4aed7e39e09095d9b15)
(pk 9 30 0x42aec55bef98ed03a5c39554ee590b42dbd10c0ed95be14f1ba1f760a9ddcaf76fb68857d5ea0967e662b959b595d9affe4fe98d62abd05d07252c8bc0b5c46e2d0a7ed5805471c6d92560de1da6b335492e3abb2bbfeb91098f7853f952ebf0361bf2b24e5f263ba9959925c75760d17de9aa7ba0fff28e546bb92bb6de17b974cbd4a35f78be8dc3267f85e2792ae5ff355a6fac0e35ba5a6dbd66b906f7d24b8e17acbd67a12eef793554fb5d15529e9f6d6fbedfd24d0e4ab37ad720b46e6b57687102fb97397652bb5b05b5dbfadafb00c132fdd84b2e83b8eb3716a1cb6b32561b8817f5055db778429e828ec6eb70d71de2876cac2d5bd6da9a2d79359128a7f28a76ca2d6159b8eaefbcff97b4cb13bcf263bff8f6d64adbb5f8945ed32bb1650f6e97312ab6a69b49ee395dd20127d5e945ef9c82017df82574afb2f1daec8427d13c923a93741748dd66c21d89e8bae5deb32fdf6d619b92677ac9ca40e774c88122fbb108b225f5f385fee6d7bd1ca641a4af89397a0e39579e2931b00e02d94aa373b08e483dbe16c6e97897c15c86d939279c4bc77de41fd6739073b6671ce7f741598b564af36dceebae49249b69cb2eb34a25c6e7d607d304fce83a99179ecb)))
(pk 9 26 0x3c47192e978424bf9c7225e02499cef1cd1273d816ec4b6eb32debb4149271ad924eb17219cf2eaf58f045b576d949716ebb01608aee371d2f365c0837595f31929312a5f34824bc37a3df3fa5521cf67e15cf925e59b4c897d1c4bce725e5977db5def9954a125cbdaecc5978b434494afb5b96e965142a39fbe4c1cadb9cecf125fec862d3ed8abdde2bd2f738dc5b0dce7fb6ee1d6625f4cbe60d7dabbf903c97e044bdf61acf59926c0cfce5a38f9876edce55da7d92f7a799294509ce76f66ec82cbd077d87d2c86888a76ca4992e952f1db09d3c98c93d7adf64925e716b7653cf5cba08811f7ce2d579e310a5d9cdfb312b1192f1142da376151b3d72ef598e397e51afe62cbe53699069d1ac274d1b9dfb84bb3be5b78afce1e9157a072bb62a22044f7b0f54c425961d3)))))))))
(br 152
(br 161
(br 167
(pk 7 19 0x20a49b654b8de79ff9efeaa87ba9cbf38c7455499175b0eadcf7143de786adce95fb6ce967facfe801cf3f11c6b745fb1142f45cb6a3f8bec1724c0bfc9dbab8639e3a0b9245a1f4b296a27f87f52dd86dbb3c73cf64471a5)
(br 119
(pk 7 21 0x3bde4d9e65e964994f58ec09ae5b28914a1bfb37e1c0def8d43951ae7e0fae70dfd96e3c770fc4f4b29e57bd203a4c6a95f2f1651ead0bd4528bf37d1765ef5becc73df357ccf1b1c97e020bcf469e364a3d7895fa0c3630cda55339cc9373f203954bc1b298c556b431f2f003e2ae2fefa569c80703a88347e25eadf471b70e2fd2c5)
(br 103
(pk 8 20 0x14516573cabb51d4cbbc6b8f73ad9e9e5992c8eac62ed2f56f042b76e35887762d9650b79d43af6016ec53abbfe8f2976a77f8724bd5e7912f972ff7c1658d2b4592f14e49950e9ec55dea39b0d868eefe8b57775c7411e849335dd224f3aee8bb538b73c33ee56c719b25ce4c4fbf8cadfa9a9cec58c7444590f3cbf4785bd4445ec224bb9f3dfe4bdf4a3ee7e6f52ec36341a54fbeb96e2b773d86dfe5bb18979c4e96f5bc4bd2856bb6fc5)
(br 55
(pk 7 21 0x5b80628cf7bfbdd8dbc9964e33c98cd64bf7ca652e744bea4af0ed325a2e514f63af262d531c98967538978191e538b3c9a5a23d5680b8d6fb3cf64b8f4eab79ce204a84297bbc56a5c052d44409991fe8a5dadf4df5)
(br 191
(pk 9 32 0x29a5e5f988b4069645b564234ae43a5317423b90c06591c8b44adf12f12f4a8bd9453b771f7a069ae97fc674192d326f86ae5e5705e94aa97a565ef883f459c7148bd4e12e7989ae5f9b68add95c53a9916b242f4bbccc625ef64784bef5a9cc4a716a645adf11f166b1aeb9ecd37dc512f23e280897d1cc66c6d9cf164374a589eb425a5ff6367b9713f4bf3894bd0fc028b1ca5e78ea731ab52f9ee916c140d14d2e270bc067198ceabbc1cf20befbe311e97b2493cbd15e2a64f75d8cf168ee49533dbfcef3ef53a7e01dc897cb89d5d807be56afcef10842b21f8950c7716ae4d70bef4fb2fe9923c926377cb1298d17a7ea3fb145a4337d8c95f4bcd65423e0e861f89ca63b9175a394b2fc8b1a492c9fe45cf5112d62cb14313feeee99f9d27992ed709e9933d294c8aa5e0b9d)
(pk 8 27 0x1c5a9c863d4fc6bea594e35ba2ee95dd52cf0cfc0d1df65e47a521fec4bc8834a30fbb0047d12f2dc97d12abb2e9005e5173ef7c4bf3c8bfd22fd4448f1f55231aa529b12f750fbf1011261ea28a76ed97809552f289552b3ec69f7fd1b257d5ec54213ee892a29446a7dd8d93ebfea92c8f4959e4062bbe718178a9ff399ed66365e5b82ffb2510cab538f4d705c06a676f25cf6f268affb6f779f71e4af99aed4ecbd4cfd4fb256a705d4c8f55dbbdbb152d7f81a7f8afe20b8973cbfa2d325e2a36c4bd289cd521f792e066b8ead1532751565e6b4bc5843d33d18d69d))))))
(br 119
(br 171
(pk 8 23 0xad62538f69a0e2a3bbbe3c54ce4ad923bf88c43d54f26af49e964fa6b58ef9b7d259e9ae739669923dcf4419a5eeb9e529249a38d286a7c547a3bbe5dea22f35384f1e8735a8ed34f9555a2a3d35c2f39155de4a1794f56a0e3b8a9ae3d5f43cad29e87738a88133a0712f7560e0616ed6211792f4f8db4c108beb406ffa897b1e6723d89fd47a9e13d0e215e8af38368c57960d4d4abf)
(pk 9 33 0xcf068062ffeca3cf2a4ebc9a5e67bcade7c359d7d4b320f7c6877d938362e3bb95a68e9e1c7ed52978cc7c9d1a7f875ce9745f3649f7fd3c8fff2657656a5baa4bc93ce8717f445b67729ae793c9ea764abdf33880f7c576cf8bb0c978e8e57d0bca653c7aef5780d4cac8b66aa3ce30cac7a5992a9fef8f9ce7576663bac8665bef2fc721efd5a9cae38fd8d8e872f51b223aeb9f5f2601e7cd29929eb1cc406bb95d3ecf41c3d285915eeec965e3cc1e62f58cd5e1786bab3fe2679bedbc27cbc8f8b95ab1ce7df6caaf311d414f25bc5f3ccfa91a1e9e4fc46c4493478eb659f069655a1e6799f3e8bfd8cf1a7701f9e94a31c5bee367bfaf266b51de2b71b9bee358768cfcc9310bcae314d0fc6d92af0bccfe4c67df7c94cfb2c95e978699ca66213c5eb49be23567e6a739031c0f3c3ce7490952f53c874f86b58ee5774c87a31e745dbe671769f85ec91dd4c8e53401c6ba9924928e4a67c9baa273a5eb4d86af3f45d80dff51c7a6756875887b5d8c5fe1ddac56d766b67bbf9cadfa8c46b07b24c493fdfb5f95))
(br 105
(br 217
(pk 9 31 0x4a179078b34daa45e4917de3dafcdf1a6fc783bfd44a755da3c42499173f3daddf6c5ce1b716742b9fa85e699dc62a66bb9e286a57818adeace7d2cca2e95f12bcbd5a1548c63e8af5bc601cea61b2b16c5b8a6ba2ebb8cc6d9aec33aade2a9425452198d6c973b9f68b65645adfe7d0a7ce0be2c462be32f8b16f0d98aaec44a71c819f3a50d45df30a28b781457c176786c68b6743e9be2de29c854f19294e78a69efbec3be78682e1dcecb094546d5dcba2c060b9154f1eb3c3de4c45f88628b17fa9e282e3367e9914a7b8c455214f8aef9f916457bfb1ec36e2e9a3d53ce45793550eed39601f34e38bbe02310d4fca6e51388b3d7d64be6e71d56f3da58f55295f610e846c0474d713e29cfbe3dd6f457c4ae5a57c9367aa42de1f54f57a82dfcdc29cabea4a6a98e6b107478d0e27445966563aa8d4ac388de70efcc5fb5895b8ce761b7728776110b94d5e830d6959021d29c6382f1d961bfb1acaaf61d1b0faa79a9de4feaade0d5b9c69a9438e6bc434f26173c92c5f7)
(br 224
(pk 8 24 0x3c98ef38a8b3274e2434bc174fc44f26d372888bf5b9a459ce81cc5f38a6c5b45df39c8729f153f11be93657c9a47840cb3648a775f8afd8ce6391784f26b22d9e4d7e97f51f671bae22d94aa3919afde263612c8726b83cf20bbecb292f176be9dea7c554a7edf3ec74ac072bdd2aed120d0e38a8f6ca2bcb4bc9af20dcd6323c6bcb9d0ef2be459f0634be7f7c3b8b6744bf7c1e632c8da7ca8f9beb15b21b38e2cdf4b19d1262199d0ef284e55f5f27071166315dee70d478ee6b4b49b8889774bc53f7da8ef00f979bf15f0e92b364357a8e753d315ea4ade1e2bd773e1b7932a3bfe6c94b1dfab5425e718ea3e287d03e1c633f353ef9bff6a91121077e4db5f44e590197ee54faa43c716e364916a79167735cd638f9c9f4d0f39e5b7c9f45fb0e95f7)
(br 210
(pk 8 25 0xf212e040339fd6975b4bc7238cb6f1003a3d8c5729c6c12cdcf4785bc5395497c58978d14fd322c979d258095db54fb6b0cf346c97c9957c0de7aecae2135867aed375f50d2bf933bf7a897abbdbc71879f600e3b9ae41e58d4f5db5465e6674d32bbe73d0ef1e69b9de4d374d774a3e2e29f24547bed9e1a4bca7a59ad177ae5d726b89590cfd2dde4335d5e5951d4f2b9aa3b8b72ed4e41c7767e988a2336bb1c853e5c3c453b83c456e0b8d8973c358cc94521358f7e4d3f1b676fa073d77071563d2cd51cb53a55b14e0bbc98059fbe78868590db7ef0db8abcd92a92c9acb60f9a5ba6cb7d8d67b2db655b9cb179e0d67908377c1a44e522c7a51ec356e7182e223c9b1cf3b8e8753b3cae797c9df7)
(pk 9 26 0x16c793cf9f2bb252ce31ce553752f0acfc17b3885171dda647fb88825f5db53a9e8f793339c66b8462e6a8dbdc48567b4e684bcf99d2f1aa55a653c6dee8bbe3c9c1c351e396f8c73d95d9be892b98b538a7c7801c731453c337be914b6f9b541bcdc3562881bcc8a53df1bc52e1b2c53c7774b3c8ba9c848a62d6a65c8979c7be9fbc4d3e934f35c1ab9e8f03af353e4c591662966b454b80d0725e7794dd8f684664276b9d13fbe9a7b25e4b8a2a2da7d14f653ebb22f48d50070ee0331453bfa137eee315925ebc27e98f3dd3e1a4333b597d77a7ec98b2bcd75dd0e2a9fba5be6b3ea874fdaa392c9e878c67b12f594bf26577c62cb8d6ec2aecf631a5d26e757488a50d7cbce8978b29df10ecfc34df679b3f73e319dd160ea56a7642b95474fd9e9a2a3ba2d01d6c3641f7c34c5a9c74c64bef12c59b23b8770df2bec9351c559ed35b2ca9e250d67a8ec850fa29d0e554074fcd514f2a36f26011dc086c576b659779f38b4a7b14ef27f53955dbe6f26cbd79804770bd4b3295f0fa49a1c53d6463bc53f7d801d9e29c84078d4fbc995bd89e333fecf66fa2dc667cb0acd1ae6274943a93f7a9))))
(br 196
(br 77
(pk 9 26 0x597931dcbd2d2fc2ef6a713874cd7a59264e2e593519268b7f95dc14226c33f260ef289c6dd0bc99cbae8722d1e338c737dd753d4471aa5e4dfd99314f49a3d17ce51ab94cfd48f7f8d8c5cf2e7c6cbdd71bea7e4a2be872a68952ff478778b3392ce8de19a2a5d5d528d64e2876ed6fd23f4b271b9de4c5b7fbe358ea29672a5eb743e7871efa8d0510afe7fb9ee4996444c56e7af53b764bf95a53dfc45b25d1e946d0edd98c978d1a9d8c5b1998c00e8749adc6326e0546b7cbc9b63a8e14f63febc46328d0e632db4eddcaf650d85c127352b6531b95ef802f10f3a5e20b95d2c6875978a6aee75dd6386b659700547de83cce8b3a7ac98044b2e9aa3bc52f26a8cb6d4e3a0b8e4cbd2f6caa383c346cc6bbbc6bb8a18a8a5bfa8af8a73fda6535e96d461d4b8d72b299614be29aee51279d9eaec873f)
(br 72
(pk 8 30 0x788af224bc872e62014ea586797e525fe4f1ef35c8bd4e5cf38aec2fe70a7a531c4be3c4f38dcacb26729e43cbca9754c9cb37d4573ca25c229cb92ee5283af08289c5398e0657cbba11dd261d63e2de23d91e7b0bd52a343a52191f163dcbbc44a4477b1c51e76b84bbfa9ca336019d9a39dbf362e40ec2590fd463a278eeefd57dca0fea4d70bcceef146039bce18fa9c038bf709a06978cc4eb1c1725fc41e1fb95164b9dc35172a6125e6aa9c665cc87aafaf59651e24c8b39cc757654f6159a18eaf4ddf99cf2e45f8886a79363c0c8f39fc9cb11f3e962245a3cff3145d054ad4fee458d0c4cda6e5549a79ae97459dcf25c541ec24ba9e9ba5913af434c48bf38ecfc3dbdde4d5e3b86bc41e9fa2cb4b92fcadf54dd4585e2ecf78f1d6a73d)
(br 67
(pk 9 30 0x12d15327166b08e4030f157c48b5d92e88c65c863b806976b3c98b3369909cf4cbde29f05cb39272b4d223143abb36127cad52d378a7d8c330ccf8aa469352e4be73192c2780e2e139f99299abef90d78b3d2f3fa9f78aa486cf2db6eabb6ca45639f8a652f21892d6f1188194ccb92d4c77225ab00fe63d125aed33a2680c9f97276ad9e4bf7c625335aeedf1d319ae43577d525c7a532d67fbc4c9e56acd77cda61af9754494b2cae517516ad4cbe71edf2ec030bd724355f4b87761256c4c243754772cb57374c3de3dfa8b22983d7a436254336fba42f618b37d359e7894198f092fb748a4b3e514f8d22b97a45b1d562c3cadb75f37d5ff450eea69f30e9abb2a2a87ef9bfeb94524c4f3963fdce50fd92962f28a7c63eeabee56d36ad2dec94b7d7bc72b537d49a971f4c91ef97cda617ac972fabbd7a7bcb3d00c03b92caf5eed7af089530758c95162d5dea7)
(pk 9 24 0x74cb9d3149746d37c8aea79f39ad580e59fe1bca29cf8066b0fd0390cb27f93aee1afef9e01ef8b261033dbe66b45e7157d894f299dc8ab2b7bf546fcbbdc4fcb9ec9798dbe1e29eaee290c7fb5aafd78c44afe5d522d32e7365ff21ae63c7b2592f8ae79f896fc26b6795dc790c776acaed65e2afbd3a431c0dbec937eeeb1dcf16253dbeaf121acad17a9c626b1384f846149a64b224c79d3f30d6ac8bd4e74bcdee4525e3d96677cda617853ae48a6b9bced95ac8653338f55dbe6cf648d99fcf857cf5f895e63f51ac2f24ba5e29fb3c971e67393224777cda7844fe997f84d5372b3d89ce4959613585e4378afa270323d3f29a9e06697cb3a579978066e2be303dfe578148a4bd857c75eedd94d3e53869c99d354e26d7f328b9857f9d2de69ec90bfe48a037491f4c9367e7cb4f7ccc392dd90c7a8baeee719868ec5917a9fbc030eed63d73b5395))))
(br 203
(pk 9 27 0x3e5885e6cbfeb99727c547eef13cdb5321cbf53d5f92ee577a9e147352bc9a7e4231530a98d46a2611ebc9cd25e72a9e6d85ebd05ddf071e39e3431ce5c2aeca7869b672deef841d28754a871eb95a7ef26979f73e12f81f09bef71a12f3dbff358f9c31a9e9faedf5788ee3a3a9858c1e0151dbb67bc53e1a9f924741ffb8afe56edefbe6fd7672bedff07bdcbf7b27cf43be4e5c7298d57ca6aedde31bc6015bcd0d1d4fc9af69f0efb8979ebc9d332c2fdbe15c24b9a4dfb14f7b6992cb4c30727e8cb94c2a1ab94fdf7d26daf44a967a313aef4309cc996ef0bcc4ff7da55eaddff9abbba59ef137fc9ae4e73d4fc6cf76fa991694f31abb7939f1d218aacb538548395d897e79b7844f33dca55dfce29fd2ff9ecdf9612f3bdc842598e1e597167c99b27934f9074ae509f252d8df3a5c1d5db54e7c2257f8968cf27a9cf26f641fbc9a4b441e4916a98f7a3e229e25f84e85497df2ca187be50756ca92f51b7ce5cbc946dfc625c231c4aa79cebd1988a88c707e561525f714c864251793255f4d53fc42b96fb09fbf58b353af4979bf2de4ca6bf03)
(br 183
(pk 0 0 0x0)
(br 210
(pk 9 31 0x28a5ef59ecd3d57d7758eeb98e0e331a798d4dc228aa6eb93c6e577baf7d9a4d36f266b0bc9b95a2ef719aee590782e271158f4c973374cbcd96283cd7f2451a397489497e799eb92dd0d009e35dc174dd35bdc4e8aebfd87393a525e7b7d8b55e7bbec5a53116deafb9748e4c7bb09786ea0ec4271e4e298c44734cb3df6636e1c68f29f15077cb4c1767bee7e397e7e622d32744a9a271eaeee91cbeab91379c4eaf1caeed96282eeb83c44ddb18ea7e2d6b8fbf9f11f69798abdf36999dcac8dd4fc026b611c9858cfb2d75ccff130878d5515dd9fbe252207fbbc98e8f62da5e213196e9e35dc75d2df8a78bd68bb7d3d55e414374978d972e7e39a97925e4cc6273ff9caef08fecd3339cc6337186f95de2d1268ba9d7705ce50f12e49cd5dc1ef65124fa4f279e67db88b2ecf5bf88cbfc9eec6b9d031cce954ce53a5e968c64f1547515ece5d945b31ddc592e591c6ddb3c1e974bee2aa697be4dbb67889ca5ef3efa8e33d2f4933c979d229ec9a97dc33d28e927eedf087ea4bcc6255eadc5c78df4bc4ae57cb76b772b25e6dbe6613a6169de8d33ac51f169647aca19144bf9cf6dd99e742ce7f935dc8bbe39d8fa48b436b03)
(pk 7 22 0x1cf34dfc2dd8ea569b9583c8f69f937c60b897dc29f39500ae705e2914c6a3b2f078ccb68772b6edeecf72888af88c63a2d2db95de8f2a96e227b43de9154f6b34da9d0c49bdcd8a8754f51b6500b95bddb747b81cdde073d470752b8c8ffaa1c4a236e3fd4636f7298850edd88f89842e6787b7c43bc9f8c58b))))))))
(br 157
(br 102
(br 161
(pk 8 23 0x15d903a6453fc8f6daec3713c8fdf1dd473bf6ba21d8fd5a6dfe34bd7b57a9b64dc5a2ec87ad4ba3dff35becf400ed6318d5dabd55a6b8dc1153767b5dcea0ba2ab552cf31a09d28ae5a9d4c98c4f0fc424afc785e6ba0af7ea1dc371ee730f7a9ae3b65e18c9b8089e47d5f3f4c3bd19f5b4725d1e421c79e368f1d54b76828ad7ee5c9aa62bd738031e1b91e40beab717697835ee826327d15dd1451fadd0710221d563d5ad37d658409fe9436553fd978355c7fb2f20477698ff2a96253ada1b35c52b495f36a2962adb47228fc3704cbd8c1a2ec7f9e39f6e6780a09e2c667a0bedf5697a9fab377fda6530bce336c4361b2eebb3edae65)
(br 119
(br 238
(pk 8 26 0x73894573da6178ecfd3afb41e3fe3c4a36dce678d360f30e3cf42ac33b8e7f7a31cf86a3fb0a9d30df6978b7360125df33c6c7b055278b1bae3f33f123cf33c4057d0191216f3c74cf1700e01bf4d3c0806ff58e3fad4e676994faa0fcc640ab41b861539b72505ebd69b8c53e5645fb0f5a7f523d2f9a35734e71afb960fc1f79dd52df539dfa4bbcad8399ff66a701953ae1a828f7d9d1871f7ac44bd7aa85ae1b26c1353ef92f4b54834f476bb)
(pk 9 36 0x1a68f7db7db475ff69e554d19aa5722a6181afa3baa1512489ebd4b057fad62a6fa6b4faa151d87ab1cf5a9421366190629241e4bd6e4a9f1b3d0aa89295dff30cf4773fa40b4faa23da64bf2f1527d454113c69b154a6d69c98ec6d4cf754a8a5834eeefd7a3fd2d2baafb4f8aa28fcad2081aa15f5ae7e99c4ff8a8a3cce6fe5e54fd48f7f86d762de28700f155dcad527f9d79f6fbdcf71567c726b25ee566ae2a5af468ed477548a3ba0a7cf482f7d94556199dfa415caf5ee9f019adae3120ed27ced760fa45a3412b63cdf33d762ba8eaa3b7b9b0e834ee54a72a46ce70fc638f62d94204f4be9a7aa15bbeabd1a319a7b0aaf36c176f92f8397253513fec7ec5e71efeb657bacdcddcac40e18c63a54b91d5ee99868f3b8d6c32a8e884c93b87efd18ca35f4a66b578ee03ad6b8e7637dcb15d3eade962bf8aa41bbe3325cd5684fab38368c3383b2faecf3))
(pk 8 42 0x1a665ee743ff495472b9c9aaf8bb5f5de6db9d662788427d59ae36aecd527d0fdff47a8e286e096e62df1ca1d86b31dcf9c28bb5cb38577f4ceb78aa37b85ee547a26e43a3e4dcf72dce306cb9e61facd1e9374b7b95545cff48f0bda66763f520e7543b6866efb519eff5253de0d48217fd893eafa030fc7ab93df9f9b8b2ba9519b6aecd3e7478a734cf455c287e833e39301a7d52976bad22f2b5e9ca3713e7a7f8cbcf7dd86b94b87e390d4510ab48ac5f51be1ba6d4f2b0f59d1ea66bc55f03a24398cfb974fbdd524b900e1f456fb98d5dbeffabd15795a880cad8f2b7ea019ca775763725ccee735a4ddf55eb95a8b650dc778a7dd3256a7d2cb)))
(br 72
(br 110
(pk 9 31 0x3d6ad9ba33c11694d5eae6557c2933fc9147ef6d32ab9b8f62959baa937256d37c8b5a793e69e5513be437298a87f5229d4229a7dfa29e484e717cb245d92b49bbaacf6186f7d749245699cf505d22d72863a9d784ebeba48459fcc7caf8b3edd21fd1097d7f2b15f5a0613abd42dea05dfa1c5db258621517ad5e3d3e54dca18eea5509ef37da4de3caec10c798c9526e78d0eb2b50251cf411f0bc669a4ac8b5a419f518a367ee56ba4f6ce20b3bc4a39eabe06eede69d4b9bbfa9f7ba2c3f4781944cff60ff95f389eb5a05f5a8b73baaa2f9a3db2493991f0cdd2f98fc49bc88dd7cc3f210c72b51baf999cfd72b45d9591e479d3a681deb3a45f5a8b17621270a7949ea4f5e77d94cadca211a33eb4333a2edd545b94a8ecfcc426724fc866e967a094d5d8a431e3dd5031f6521f599faa9150bda6ff914a9037377fc3f4f83fabea34133d3fce81c1422ff736f1f327e6b94783f675a47c582969f49f22a066990b32b19e8c923e7a689d23ea62a4a796c9b1)
(br 108
(pk 8 25 0x12c9216949ff00c9cf967066063f3c87c9f2925de807d51a787cf55e33fafc47289ebbb262f49fbcd3e7573d63ee56a2f9beabd754fd13e6733548f75dbbc3f2c59f907ec9aa1578b2063395dd932900d856acb6cc56b39657affa892466d72c735c5ab2697f62b497baaaecb396af77b0cf5f20324bfefb0fefa0ab4f47acc06ea8d3f11f9ff1f24b119d5e7289f47a666dabe58f64bbd8f2fb44f9290cd88535087ab247852ce3f22d2d1edf23d2f1d07af55e138cc77bc540e686c33d6a5cd3ed5d3e4d8a3d6b250acca903376f14ffb87bd50a1d582e4d26b8d52ef332b4a8ce4d333a7db5c62fb1fe9)
(br 106
(pk 9 26 0x3d9e404f715d71e58c83be45fe944f752c08d86397460d3dbfaa91b514991eff0f72d2897077654b0ce963cac415e2f33e12651a596b3788da7cec624b1a9a6b8d9efdcf10d3128482cf5dcb2a070cd2f20af545fd67bda3dbb4fb0c59529f2b3ef05c81d3e7bf71c4977c8a7bb8ac725e7f4cca112987ee284ec0c14ffadb2a2b868f3fb2583753ee67a086cfabd462066994ec083d80e98aa062843504955eb5d8b2b34f67c52a9268b9646d8fce8396c325670e39e24e6f48c44ffba56038f095abb94db29b4cf6e96b8f1f71db7c555ea87604c616f618a72cc69264bfd0a114d2d05866cb3aa53f475a14200bdb6514e5731b76226f525de1d048f3c6bb7f9a7ab06e18a8b292fdf33c9678d99885bc699fbb54fb84eb9fb14589147b7fa0ab6bb4b549026782b9fe28b2892f8f5699fee82766a4766c0114245363be912f6b897a51f1ca599ede837dcbd285409b6c35181fdea515d7a21472de95258946a298a5ead318d5f8b7df62725e96f2b5ab29d3d57d58e7ec12893f2c06ea98ede33d88ec97d49e2ffa58f42f5177afb57cb3255e87df627312ce8dae65e1a4992817331429f78d7665)
(pk 9 31 0x8a428dd76dfd4e3bbec347ba3353a533dc89cbe9f56f87ebb7dfcc4dd6ad79d9e98f669effabdf6be976330a5ca72be766c4823f1ff328f70fe5f8662bea28bb698664ec2819a72eb463d21a9f7c66f5abd2c95d68a66b95a8baabd3f45a1caca928063ed5a9beaa05798ffb1f73bfbf0b49e2ec81c7e3140e4afd7d85aa3a9cf73141c93ddab213538d3fe7a675eb962c3d5ca077cc0631cfd1998abb3fd46af572aa13387e497fdcad7aaf16a894d2d64ef67bec3450b32b0a9c7c377a8b06649c89ed092f7665922f70dd53da7a8cee4753fc97cd116328bb2726ea245ad3c3323cdf297d274a6fac108f9177a75728b27a9f7c83f5a1efd4214b1dd18bd3606ebbbdc30cc87842f5b4f2f6a12f5c9be476653561f25f8ac9f7914b22c94a5b0c3e3d07cb44bebb77a486c2d1f3124d469f4b7cf4d993ecfaf06f0cf22760514ff0ee7c5a29a241e66d89d29ff977986631637ef46c3eef4daec8a3b142ef4bc4bceae7ae514891daccca06576ef053c3cf365eb0ca4b261bf28b1d9f3f63d7deadd597363967d25c96a6ea78f0057adf515788cdd366fb5427b45a0757a8be5ab7fc42bd248b53572d7))))
(br 77
(br 110
(pk 8 21 0x718d1e2c7ca227aad9467ad0b47cdaf13a36bdfc7a41f753dcff1fed9532509d907924ff0ffc607fe2cbea42721fc40fc5219d3279eab7c6c799df8d576ff0525083fd23eeece543a5e678ea6d263ab9580d5a1f54a51a6f124faa01cd0fc978a11e46837dc3c4692f67814930fc7c037b92f5f795f38f1e90d1c79e67b3abb03ca109cb4e9d303e89e71cece94714bc4bcae28a6932edce6a9fe2745b2f0116a08f9079592b0229d1b951e6ec50a08ee4a5214b39d2cf548d869b2bea8c9f43f25adfb)
(br 109
(pk 8 25 0x10475b534955d9076bdde2ef07eed03abb6fa692f319d5f525519455d98d35463b25edf35883bbf7597904b466379cbc3afd482f725bd0328def2c7ffd8c47fd766efdcae7514ecbc7c0ffb9d5f64beb4a25764a0fb65f7361b7f83e824a81d5aaece365e7267b87bc9f55764b344b163ca89fe8b755f61f40ead01bdf9c570fa2d352f2f4b4499814a293587e4de286c334d576a324868eaaee5af5046d29ab3b80fe830fd2defb5c8c4d3fbcb7faabb61d68c6d665)
(br 63
(pk 6 24 0x26a2a1cc6b933ea77bb95a9dd977966dd723b99c3f74b10cb860d1f6ac63d3459fa2d35cff515ea9972b)
(br 106
(pk 9 29 0x10e0a16ac05a71463527916e90296f3fdb286faa74906dd28c6595bece4d7d36b234eb5effd6ec53112ce061299f409bc316579e4a7f8f904b2fd14ca9ab55282db103fdacc1f8b2d66535ba817ac04538dbf7003b95ae546e5339641fad2ccd3ea8ca8beac5333b568bd3261a8f6f3ed857ad88dac53d6083e82fd281519298dd731793e572b331ef3dd0e8a573187ca2c4d5b59df667ecb1a438b25bd6c116f5b146359459ef1a9eb6c724c31ad4bc63792cacebd4a51649786952965833d6bdd52bd69bfeb95102bb26b019faef4b25754b2db2ddd736cb2c0bb21aa39fe36a35f55269ea841bae56a2bd4b25fb9a389b5898cfd6ad52df4d19459ad0144efeba0c40baa0f1b77d9628701413b3d68f2ff12f2b05c37527788132894eac105cebfde64797ac79b958cb14cc0ce07066a812ca789420b893f715fec3ed7128ae28edb77f9be1707d4bd5abd33e8dde16ea3678160cd26c3aa5a66d256334e58efdfe411aa3b2f2b9d46d524bc3e98c95bfead1f0d94275c5085f40adaf20b947fd1fdd3ad02efd0fa5db8e26716bb)
(pk 7 31 0x1cdd79b94a0c8bd2c46a762c2c15786fbd728b359abbe8353c569af37cafad3dde655ca2c693e87f5a4599a5b657545a31d32533bb1b7b122cda8aa57a1f94df62d7fd2dd55323e77efd0631435deaf789ac3fad9a31532d70cbeb5b2b7696cff716ac916e50faa545f632bfc1698ed35199cfd5135c363ebd4b19d89640c03298b5ff4b72af545d53fc36bb)))))
(br 92
(br 145
(pk 8 20 0x7ccbf5299b57989d50e43cb54853d19f5ad0b3cece0d9f26bea5323ea933bfc3dcd256141719ac9acd9ed953e2872f23cc97f9d23d4617acc5aa9414b7387c6509ef5440c56fd5ce7a4d27f6aaf8b45698f177393e0673e4bfafa9059caf7fb650d942698faa5463719eb369b53cc98f333cce6c7ae728ffa178f653b650079e4bd3e5092e9912f1423e0e4c7e3c8fad1eb4c285a63725b9ef76c5)
(br 96
(pk 8 29 0xcf1c7edeb1ddeed526ecb28eca2a361ea3bb945094c6d8fbd18e6725d32b27de494c80dad722c8b34cba4666bcafe565cea71379d2c63abc66c97ac06537ccfb8f328a62cde87effb0d038ee1b6b33a8ee564e5dc3aadfb19bd7f27caa4b42ccbd303e0356a2ee5c2bf1628f49b29a47fc92f51cd5156188f0357f2a2c81f95bfe31a6ab586ff89ccaa6401fccb5cb4ccff50063d4fa9b5e2d5f4f2a2cf91f3e4ee4797a772716807a6748b31e2849475f5513e6f4cee53a68ce9e572cf5a58ffd3a92592f6d3237)
(br 166
(pk 8 25 0xb32e0ba5eb73af4e53a5ab9792325b6835e41366ad5ae7ecc92f4c6e61928c3e7adb370f5cad3c7b987cf5a684965a1794c718b0b454942f6ded30fd5ead06f1653031e4e996e701c53fa7ceaca649ab5cea24bd6f1e456d34f5e99c7a8b0df538c319996b97cca6e70bd1f4c806e732854d8072a11bb53af4b269e0dfa494974cfd8598f569ac78bd6bd4c9a880b4dcac9658ad64809fe1b825ba4b8fe72b5cacff1bfb2bfea4b7a3d2c63b4df53283747b4d7a8b16be6b91e632d0278b6432a991795ba9d2b)
(pk 8 25 0x2b972354c8bd271dda6ade6a8f91ea66d45d4e6a7592cde21f966b453237ecfad483f672b43e4af9e72be58dac2f89e9ea92caeb8a158e3cd6f45df651d6928dc7b0dc1fd6a993323ce7ade90675a031d532af1ce6656b8cf9961b78d5e372b5121bc2be06fee3dfa8b7f70bdb65bcddc3b959465cd694e569ed770fae560f43b3ffa72b4a56bfa545900c6eff2b4ca1959ff673ab47ce73d6ad3defa9f72b96790b32ecd464a6b1bab4cef972b502c2af4891b699aa530bd664e6d32ae4e75339e195472de066f2fea26e9aab23bb95b4d45f28b339ed7a3294f538dc32cc615f5dc663ba7c63c56b7cd9247ac94d520c7b33d0373b479285f2d7213a587d52afe907f5391ee9a64478f92a7c541bd4c5ccefb2d))))
(br 105
(pk 0 0 0x0)
(br 82
(br 95
(pk 5 14 0x64912f5c57d96f4c948685e6b8f6c48b0300c7a6b868edf3eabea01ea7)
(br 154
(pk 8 22 0x2e7df778abb2543a6b5391ff296a39fa17b4c1f8b1ac8fb30f9ea5c2862fdd7251972b916a647cf91e973d26add00e5a8c4a9fc092fa647ea722cd6c46da3dee3d4b7d4c493a64f1f914c942d4ef1078f45f140a1a65ac6b973ae2f3ae7a8b4d69beabd6a7fb1161f4d59bda0a7da61fee2947aa34b9d3ec50a2e1ecd1ed5d8f43e8a285f30cde587ba65ec5928b2f9620df8a8e97b32cd2cd6a34d3a37)
(pk 9 29 0x17ad69f2538caecf53253510eca27d9e8dc1b8f5ac4cdecc553fbf7e2a86f57df53eba6f11b8ed46b713dca49a1cc6532aa692a994ff2b5772cff45967d525c5e4b62789caca24f8b55f2afffc55fa8e57165e957d53e6842b2e499cad283796d3298a64082a50a0b4cf69f31928fd5d818e567a279ac685a68b0d6a2fa98bfef92b87e96061bbed4c8f5a7039caca8973d01a4d5da7c778a13e7a6aa292d7a8bd6b90fc06b22998cc5a6aed1454b3a9c5e877ee57679b79b248758abb033ddadf6c951532318ba5da9c031b87726e4ac03b319ebb8f5452ec0be5c6bd16534fc78a6741850bec93a646399f6e628f31acc40850d763b87e590a11b850c125d9ea64c4e83f23f0217a51121bea71ac0caf4b806a68f8ba2699e84901d14bfa8aa0ab9e678d5cb5ac724e2deb61ba427591026b85e1432e6793ccf3b91e3f2b88b6b2a4bcb23f538972cd99e8b22246a2926f5d32114aea91dd07fa97579e32cf8b53966629744bd63723c7a37f5f71f)))
(br 109
(pk 8 31 0xb96267b0c177675d9887e314933ebc49abe3e7fd5d9887e5955f2ccbbec9661e9a3e674b11f72cb868462b29f07b95cdddfb59d22844ea36adeee54dfa9e23cc555f248769a377d494abe3e24fdce759960fc1be0516efd57c538c77f535cac351a7fece6e27c681e6d83ec4d9ff5d9f23a6ca6a092a8dee2754357c7fb1bfe49082894f9298ecdab07fc625fb45298c67718dacca3c6e5637a59957ba145d2def8c4e533fdd93028babfe6ff8c5165c5082e75724f9b922ea73b34c8e5b3fa8c7ecb30f8dc2252564bd41476597297726142bd72ba5352ec0b588a3ef18b29)
(br 119
(pk 6 21 0x5e351282674b05c83ca3c54601bfd12494b05ebb3c437e318f99e71d07bec9306b683c7534729481e2bea530fc77)
(pk 9 30 0x9222450a2b6cf962496de0df56fa40f5217a2c67b2be72fb2c40ea66a77f6bb4b0bc66795485c8a1e3fce819039646bfc9fa0b99d86efdadf6788d031142a6361781bfea398d16f72bb06b5e1924b3ce2bb0d53d4e3ad58f8bb3c4a4e5af1052c94c6a97c924b3ce2ec66d5a68a5ca6b85e31b35766757d3240ff519df32492d3fd2dbafe9ec96c61ac316776be9bb6bbd6ff893ce7886e69889e2852d86642b38189afb748ce53ca95a60c52de89df373bed5f1635c4adfe55789e7b1243dff69afb5d80781ac9e453bfaa957b9bbbf4b5f6cc30e5a2f6abb1f1b9163f43718dc81a7d2df617868fc3645596820240f524aea8021372a12907e1c456cf377fc1f05f0398c4e7fb9cf91a377f78645036b029534131bfd50bc5f183c53fbe50c4a52c3ea398c4f2044be7366bb2072fa7c8a1e96ac072c3e27abb35deb7fda6b31b9f2e739c0e2c252900d4d9c72bfc4aa6251b8a71434e50de589608d7bb00a3e33d775e40e4a7fb25f35f50475ca1aefdd57d9f63714abb5c8fe5c543d25432c959eb40e591faccb3bd5cbfebbb539ae77)))))))))
(br 162
(br 77
(br 161
(pk 9 31 0x7e4fc739ee20217bfe2edde5f9fab7d30dfc3e70377d6572e29698e8e297929cf8117e771afe618e81e59ce978a3fe8e4b94c7e6af539647f897b12ca59ad2ec38fa25c9ad5ac0c58b431d37cd2dded4e8f5ea18e7d325ed70c48747ea12b7dde1fa5a2c7bfe53008d947d4e73c5bd645e98e24a17b5c5373cb8c42f165d3459ae5cf394cd75a17fa6bd6a735d0c8f23ef52d2e626b09c04d7a656ceaba517458a5b49482c122d8e1ba6483526b8ffdd97e49fbd49b28a5b0b7bdc539fe12fe70bcb772f22c0712f67c145b6edb526ed83feb8cfdf1a313b8a64bceab6bc53f69ba4757a894b1b16b2513712f12f4add9c8a65bc5d4e5487f4437470084b72a244dc92178b62c62208eb3d4cc45b8a17bea278c5fa7137bd0b70d2c0a33245d42a3806990d88965e954751592996a72eccf1cb2540398bbdac96e76b8eaf3b1ba6ba996989e3b924bf478b4d9939335cb92cb2491a7cec9b93647739e2c49514fd1373aae75eb6f6b25dae391179e6b8d8ee59ad4799eda363a294b648ee49358e53f5c9aec45745e918af4b44ab1c753f47ba5076def1652d7a6b5ca2ef8e4d2cbb17aa6ad65e8bd4ee25e97ab696d4e593fd0d4f)
(br 177
(pk 8 28 0x5196dc4a6524bf7f46dbe2d1d85e4b28a5e2d417f42f1b1c77c53feb2e5129953db75d2fab5c711b0be2ef925b53450bae8a3638a566c871a8e5e04dfbd14fcf478c7146a78b7831edffa51edd2de8f3896dfe724a8cd76733d6e6faa6b5347649fb9fe29e39e566fea702eedffac328c8ae3390def92f2b9467f55a7234399a73b5c3b0d67a3dbe3f3d636e2aa17546d7a4934f39eee390ded6a70dc5c7735c4bf7dc4b716e2aa4bb8734ca64d2f7b8a104c5f8ddf0b697c5c1aa86c72292f1f99e05097df76897cd269539aee9e6535394f35e2c5b4594c96d66e5709a9ed94ce3a54cd1b128e1648a2728bd4e4b8f0af9f1497ad09397df5b949b4c34c89ca65f65cbf568722f28d0ca64ec6f9c9b2996489df23b218d97e836e1b2fd2451b8fbc17c52992d0b52f17db)
(pk 9 24 0x71b2f29549bbcf71aa4a654f38bfa179dfcbb538b3cea3a2e08a335eee0728c9781f76596d4e8b40e3454a9945d162dddc383ea1cff77e6536a4c7125c979dc5f967b6cf8a9a4119432acb5c4543804ce2d20f6ca6c3b2aa42f699aee529e5fa5dfd459b1bb4bd9ed34397e9adbacbdfd4fdee1d9423a8ad4ea945b9c651316c9a35d6c6bdf41fb3beaf74b93eaa15b94f3e716e982339b37d2625e26595b4ddea84a6c9f5a7e7ad12be893b90af9e958a16adbe19e08cad32d989be77cc5b4d7484288953164c5bea7ea733ca79dce917ec4b953e3c2ba9e5f92b69bdcce1798ba65c8f3d7de2fcca1e39efa9b1714d597d6aca617f3be66ba5ddee93398b5d6882c429e97ab44bef33f47636414ac2de0bd6cff14ffeb4e5c924b94889ef20d1458b2d720a2f53a18efe0a8c5a5340e21bfdd725e39738ca9a1a361956493451b2d4afce7d4e1345f2b)))
(br 102
(br 140
(pk 8 19 0x1eb592a2a5871c785e2a016253c1b8f6ec0346478f6b5a6e30bc7644a7c946d92226b970ee348f1ecd12f152c7a3b0fae547ed11e4a35cb87fab444582a2e9a2aa235889d9d41e719c8bd4b3b29ee506ea092f66e8a0f414d5b8cdba66d2aa3168dc17826f1e7e9b6799d5a47be7946acf74cb90119f464353c36372c9907cf5f5f32e4be491705f0659156514f4b0f05e8f25c37473b77c4986c94e455043624c143c62a7acdc3bd1871dbc53e6589253cee99)
(br 119
(pk 8 26 0x139b7ce2a3a28c6a983586a3698bb3f45e0993c1b738e8fbdda6576b944530bc69dc1343cd0ea5b13651f92ffe098d83f2aa7934d76989e5367164c7cff3175d0e9f5192653d97b3c76efd363ce4ca7a7d5095dbeef13bbf3fa26a6778d35424c7a0bbdab5f5cdc4e47fcd126ef39f23f06cb39ee474f9a24d490e96771766b99d28db22f399e6de98686dce69a9ecfdf14cc4d50f50dd1b6b9178b96dcd1a697b5cef0f18fc84f2ecef0bdac010d7c89dff6d69a69ae77ad30c775021deb5ff2999da6cf1d3d)
(pk 9 30 0xfc3b87fb28c47bdf496df54ffce96caa1976a71bfeea9e73ea3f3dcf44bcc67c012fa96f14adb756e39748eb580fef53cce55f62df176449b283cb9b6537797d4b77f39acff9b23dbffd728ce13b58d083ce7ffb94263bb27dc4bd4f1657389d6e6a8d9b7a6d4e739e9e614f208376ee978544a352cb7821ccbb3f7cbb8fc53d2e3653318a6f97635f4dcd6897764b9adce206886e2d2489789785ba5ccb9dec52f3ceb49f6c9a66c266f956dd0ddbb3fc771d79662df6ad286b8dda61784c55f20f311b3fd1ffd03775393fcacdf6719cf496d6bd24a8a186c960fef54764bc5d743894d92e3d178043a364bce3d35b06e262d1ec1e94186a5eb62d16e1c552643926a3bae1d010dc5a538b741a3a36cf4bad83700a24d3490058b6e8b45bc626792f008a91e6cc42f2f4b4df975b6dd392f5ff5c8bb4b83ffa8f42673d68b7021e86e5e2886595ac69dcbfc0b4042dc336a387e47a5e25f2c3586ee786da5e365d9a68f4307e8f34dfee341a20e9fe974316eb4d6d715c94346cb9ad2ca2da19ce3710cbb3fc38edc947e6b886029753c1bb3d6e169b2541f71f)))
(br 124
(pk 7 30 0x72a09e2d643153a8141c3a3d9fbdc3e3725e16e7893d29b2d16537ac595ad9e5a59969bea83b2516ade332a325502f14d7489deb21b958892a785ad50bc548f772b1b8ecf7a328e289e2edb7b0c4b44b42d17947d6219160af351b3c1e496f864c77270f43ed59653d0797124d7ce672f4caad)
(br 87
(br 161
(pk 9 28 0xe4e753068d1c94dbe6c528273be61c7497b58ff81c61f3b568398bd66a8bb010efcb699b90e447b1c0ea72e46c4bcd7ce82650a6b9828b62c31e77489d50bbf6ac62d7de3fd0ec08a49785a02828b3e5b4340282c46e39dac3727b4c081410dd8c38041bb56626ab25de8f19497b5ac81a827fb161b4c023294cee178c43754a2e5cc5be4023f1892f43a070b5ad1686739ce2d81c0139cc7389b8bdace6f1e24e8e1b1334c26744320b5a5e45f714c8716169d2c44f6985ea3e0462770ee5347be63f1ad16379712ed65951c87c0a0730c7d4137c931f928ca33dafdc13d07cf8b2c619f29ff385e62a65ac31e3d7267cb839135429481e2c7ff3722cee0dc7e1b25e93a4bb25d0c81c87a9c6790c50adca6df148eb2158145132bae5cdd0494ff61a2c3f72651d15654f)
(pk 9 28 0x1038fca6efd4dc4e96f6dedd94f1432e1786ed58b2958b31e4bd42bd25ee4318fef07e1baa4046de57485e015ca999a1dd3e539de799de81dac1ec04ff72b0a7f7dd8ddc79dc0fe0886f6671b92f4dca3da0a9e0147d40e41142b23123de3efb281fa4d813a419a78c592e3dde899038c50cb223f763700aa584ddcb6994f6dd2071318f2cf8508ef144fbdc4e135bb0eec5e4510d4f532d951617ea7135b5d23729a3d2eb95327b30a2f3c6297962b8e36e7bf919c5e1c9c63dcb9d8b74435972bd4edf0739f14b7134a526ca21b1165317cc864b814176accf4b8e5ab71a52993b209fa8a6ca65644bc2db34c3e63d89b491874cf78c3b28085e4b0e5290d2e372f43b4a17baef705ee3450e62c97bc56f344bb0a524c1bdea284a375914ece09a996b29fdb103eed7a19e57e5715c94d050e4c9dea5358f3e71ce94495c92c8f493385e1a95887ed33f402738d85e0109bc56e6b33cd22a98ee65))
(br 82
(br 140
(pk 7 19 0x368b23d4fa65176190ca64b9dd2ca7a589c6d89c7ca66aa7e9921af47ad606e1ef1ac5e45be70703716479481bad772d3266e5b8bc1ef989cd3deb4b621ca5f24a9679acae8ab72c9b6ef9a314f57c8ecebcd0a629c5de4d6d8353d47638c5dbb4fa28a107fac1715edc6e458ce15b929a5988ee995020f2185eef1ebe43749)
(br 154
(pk 8 27 0x67f7f72b714ff112794bd8389c6bd953e6a7a313da60f0b936c7761ad8e11ad6463eb11ba53c043f7fc62ce9629e590dd87cd9c9e9e6ab5a81754371e77e6ed643f728eeb7253958dd1a2c8a538f13d2ee6990398b4b342262937534a0d63a2e029c682b5b2476d34b459e812e19af5aafb4c767a96d95bb15387c7cdad8924f94b1d9c9a2da6c2a78dc391e33d47445d75bcd74b3df2bebaab9354925333a187befcd57ba68da09b7ab8729ea5088dd8f1d8d64494974dc365adca1fa3fe62986e7775dac37299cae0712ff48907a2ce4cf9f289f5caee4776edf2358932cbb2a1a31245753d942f7d46b53c3d1fa64c26b0dd54e179cafe6863586e46e8ef99338773dc43e56d66ca3d16178d6a667273e64351b4d3ed949324b760f0dc770797)
(pk 8 26 0x12ce4db0f8ddd08e34925ddc970f1b1dc6b5304b77966dc51d357d2d899c62318a0f53c9717837ef5c86b974faf4776983c2f2c99ca7a2e5d85dc58970ff4fd41ef4ea7353a5c50ba5174d0d5483fd60c76b2dd4f69afa3dea824fb9ef14a791694cfb70d6a796e270bd2e28047a97391f4d6107905cad14171420f1c8ea2c54c46d5bd6eef45d346e67a64a91b61bf2b0be8c8f0bd8f629f6b188fc4f41dab29896747627a2e83a7e9229feb1affee5299a3219eb4b459725c5e45ea77799c5331e6b4badce4da9c6e1bf11c4861e21cdf9)))
(br 140
(pk 7 23 0xc51f16437aecdcb9362a726e5698e353c621e5ddac92c95f44bda59b93bd636372f5a68f29ecf5c9adab44865f93e5337087b514a792b337519c6b967997a9c6a93d3c6d926b4b75e6b6c4a137ba816ed3e0b8a119924937c44ea6471cb12ff93b1b7b2968a0f38d46a65a66dfcc2f)
(pk 9 27 0x39c9245d3f649bbdaf974b9c6e13c278e3591b83ea41bcf881d8b564bb29cf1440e431bb56c324a2bd6bb9e87a4347a2a7cd529ed67322f3e7e6542bea2ca787e448ddf330c6f7d719065bc3333f5c859719ad1672681f6f2fa7985931d04cf4638f3cf5d024fc7f39b4d2f5dbdf3e64739d85f07259384f8fe3ce771b106e31f5ea7353a2c416d274b1d33b9c3f62d3c2a0dd03a25a9d163a1788b9b720de59ac77d21a7a8d89adab618c47ebe89ee9bb9ff30c2fe774ae4b261b58ebcd74a6eeadf33571e0b7b79e2db63ea5729f2c4e6a8abe41ba242f7cd166b43ad06e6dd322f48b25f1e49b0d6cb2d591714025322deed647b6c7a3131c36ff0773fcb249431ee981be9cb0bc1b8db4fc6a292ee7d12edd3fd04f963ce0dc0fd03e1f3a2925a625f57c45f3a9be4fea24e75712f0de58929fae63cb70dd2d72d6569ce4bdc6930aa0ea70bc62744bdb4ff24d1ed30bdb7be50756a1a9e4598be617a292f2dcc4ff36adf4c8f99218697a2a0fce673268113b4ca7b9453dcee54b62e30f66e91254227a5b94c33d1d532ae112c475eb59baa9cdb1db571e39f0d0713b9317bb7539ce13b14923c2f1252841a8577e7ad6a7a327e35d32f90f164ee65)))))))
(br 167
(br 102
(br 140
(pk 6 18 0x35dca245a960b555cbcac6b4cdcadb375eb0b2f39315dfa3da7d0776416efe471a50f6771787c35c149325c3dbead194822f6d59893a64a91ec21f1dd97885def15682a376b3b)
(pk 9 37 0x3172b20c56fabd572975789c7a45ff821e70bdbe0dd6ad6842263a64ace5ff425c5ad29cff952cf0c5a1165d69dd7ac254b53f299c3db9468a87b6e13618f64095f84ce16de827d510b58bd4b44626b3945a7a7fa884dde2129ec21e4ba486ca7d9eef33abd8178a8e3b1d31ad728a924970f1f835c89e76198b96b4e4da9c8ad4ec372a9e2afa92544414684be733a88d3fdf56a79a0b84f7cb32041e152d1d324eec2798a7926610fe58d6265180a8e20455d5a645124cbbaa8392fbe8ac256a9e3cc0c089bf287f52270ef36bc3dc297a497fd44d729ee645d8817d587cdc1ffc8eb2457961351896c284c2dee56c96de54ae777e3719edbd04218a61cf9be361e453b5a2ceb4d095b57cfd1d8ee3d8f07a409ce83bea6b95d675a0bf0c74a855b1e51d24ad4a73b38adc353cb723d97b658ab972b35afa7267eaaf92485452c0dad35b9ba582ffa8ecee61bfe2135a89244ce767889ad549264b0f2b58a7cdf2a3f3283d0dc7fbb0c3cbc2d1dcab3ccf1b6ec4d05ac424fae6efa94f114dadcb622b1dbb45d063c6273c7d69155bc768215b7a3873bf42f8a3f1f))
(br 82
(br 140
(pk 8 22 0x29906d9a2973163b3a78a85e110377916415ad853e0f154ee0fc522d4c8fcb3ef3948b1f0303d64839161fe151a2a5a7cb2948b01951f3a64b2b75ca8d053f41f0327e2a5df73c57baa5546fe95cb24b34b945fc81a0e44b25853eefd44ce17bbc4296b355f22f94b201df5852b93896ae22dd9ac0658f6eeb96515ca4a32841eb330df53e0b8370a491b80653c77338a884936ec3ec2156b4597)
(br 154
(pk 9 28 0x732976b2530f89cb2cff1ad4f3c48514931fa963f1123e14357c8b8a7e78cd3585f55c87e1f414931d9faf174a5bd6b27d437155afe497179e24967ba5eb10ae42f27fe5892eb34d7494f13cae13678842f0f87e062c92e1ece1dc209edcadca05500ed6314b9e3a1b87e72992aa509e21beca5eacfa4938b1474ca2926f5bfe490bcfd614a658be629e37d4e207449faf91094f019e375420493142d6318afab948a7d4d940c9fddd1df2a2e50fd6459acedd09f565039478ae5342451540d2edba9653c63f2a65a9c9357c8a789b1f1ad17fa139a9e6acc6e7ca69268aa2a652e53d66c261e93b8978ba520a2cd98a16a7749d8a6ec4285ad72f94bb650dccff124da9dd2b38b8f03e8f66491dcd6feb959b68baa56ec36de22d1c8a6e992299ebc8b35ca165a3dc8e307cb32f4984fb84935ba2c5901cecc22f1fe27c970c5d4e2cf0b5387e726676edeb619653e96faa8e613b82864b5a3df3079ec823a229f24cf7a9debb30bc3f6dec34d57f887b0fe8e3f4a103e7c9320f2b395a51d126285ca1601e5cec0f6195d3e78a4cb9f7a13651e2985255bac745d34662858681dcadcca5e2c92373d)
(br 161
(pk 8 28 0x97e261895d1ecc638b2a79667724a8a07109e33108118e788639e9e34484607126741bf7844a131615ac3697cf1e305255495d6e9724c4ca23f7573c69aec95f563a5cead7be572d678acc4e554cba4b3d4e31178893103253e6932bc890bcf46bef23c06971b8063f2ce0e59d11add224cab53a9f162dc50d9fac2be2cb75b16de20bbae6d5bc3fcf1d4b2c8f402573fdf217ba4f1a38a7a53c4f3075c6cf58eade4b853c76514f4589ef90bc772a87ef649c5)
(br 217
(pk 7 21 0x248dc156b24a992ba8dbb6a7136bc373d0f52d4802a980e395aa4f52677ee55b95d9eabea3c792c7af5ae546abef977e8f248fc614a4272b8a6ca7b6b2aa5ca91b929d553dcae073c6cc4b4462f98fd57c53e0e217d41bcb2078f11e1b8f36a77fd444f3da096d55b2884af15849303)
(pk 9 36 0x1cad660ed5494ae37395b5b3c3d1ac692c50e33d0f00d88f11b9eb249e81b86b8c743c3d6b6a77e81ef18b0f4d61b8e9cae8d4745eec1d9340d54825b3d248e8fd25cf1fa0322250f353b93fa894453450a24557495d9e0284cd8947adda3c76a3a2e453659104f43edcf1017b71d167c52e06abe6bf923cabe59dd80766a64847883e5876350545007e34745be474423623b287e8ecf54758ea2674ba8c97d225dd8e9891277fc94f1092f57c3ba9d160d6b1b4993406a64e564b2e4bb93395a24f1f9154d9caf764b86feb00d88962ebc770c52ecc06bcd17311bafbca01a485e72f792b3644f5c857fe80e06e559271110fab313bbc1e139ea7dbb22dfe01c0709b592c7ea21a1c24f8f55e62eaae5d217ac8857c22828be574c81d2add92a2e571bfc8519a3736572b3f580dcf65a4c81c37a33096ed6627722c06599e9762a806554cae4e581c81e5a9e358f6af8370370f3c6499e87ea309fd4e50f1b5aab764aeba0389c933a1e56e90fd84206afbd625a300c3c42bee56f5fc8d6770f6e65c3bb7635ac908a316b913c9310ea7a9)))))
(br 92
(br 103
(pk 8 30 0xa31bf2b69c54733aa947c4dc89ba6aafbfa0373b539cb1627b2f0e767cb2485087aa934e83e776d81c425786eb1c3b877131d414d4b8f65e17b95c5394653c87d14a3134a74acd72cf1b789cb1621157eada3a1fa922c77208dd66279b63a548f459f368efbb23c1b93c774d251580e25154992c970892e713457b63a370cc8f83e9307dbb15abe06edb76d455f1673f2b1cf932c4d8a65026c535167723ee47e1d273e5e43147713f163c6ca078b18e1b948b41d850f22f08218ffa8c9e79615579ceae0f1d311dd8541479b5ce6cf291f6637327539162cf9c85f503ad)
(br 96
(pk 8 28 0x3ca7c7707a2e1fcf615bb7c9c61dcccf19a45c0f794999e2651569b09cddf4a4c799c33db35a9a80ef154a8a59d3b291528b2931152e487dbbe729925f4ab4793bae46db7948bcacbd31c770fcae2856e7b64beac307be46cf2d6bb67c93b76a27ad9c748f1f5323e44ee58f96c2e56373e406cf5c87c6556b95a6b586535951f35ea8bbf1dc3fc201b68dc47ed490a8fb0af866341f8b8f98186b243e4787ebd7fe2b9cced3c01f41d5f5c9db5cd321ff148f01e133b96bc8f5ebbf1ddca6169f078b)
(pk 9 23 0x8939ffb5a1b88ab7febc659fd45af22bfbeb087ea78879cfcac73ab6287ef16a74071ddf547995db2b52c76b44232b9596c8b152cc6edd94236661ddfe72e14b93d358f128564142661716e6e7c945922e718dddb4b75f681ee7459ad3e718eea673c0f92c3d163722c842f22eccce0dfb64b571acca73a0ef5bea17997d99648b19bd683706e4f3e67a2f538d1adb501c53be66706f2c7a24de3165682be572b507fe8932a389feb7195f3648a8cc3c1ba520e424bfa992593b85e01d19b862b9ce211271fd2eccb53a99451cfd3163d9e9ac7959df473bc86e3f8f963725cd0bcfaf29cb3741ba24d9259ddf364b5388af63bc5964e73fe6388449cb3392fea448ee1bc906acf48376b0feb40dc63c58cf66a26b2cbea2139f6f57e18e54a9f78b5389efabfe35495363cb2366735837dd8ade8b9a659296da27452c99d86be91f5a0d0ded1b87e9bdb28acc775c9b6faa64d66516523e2cbd5ca593a9920fce67a2d6f203a2a509f760d6b1665263fab)))
(br 81
(pk 8 23 0xcb66e7615ea99248376b1254618f1e32892d6bd1242847c2f204e56700aecaf6dd88cee95f43e94e7410319ec54c87c523b4b72b0bc7e54ba402b6a2a8c79bb23a0f748687e6b76c971ea64be99554c23f40f538aa939a05edab35ca8cd6c4ce0372bdd8ff1ced4f0380d543e8a498aa1e827f87c0406821a1baa5d8070bd5cdd508da57c3ea7d14c707dca0f67b5953bd4b99a549027280d04e5a90f88572954f)
(br 125
(pk 7 20 0x6167b17c95c54e14cbc0e29edb13af48b1b8314b1624e178b7d2be27b95f2be6313b97d453a4afc2bd1380d9ee561e0ba0f2c5e9de3c6245e914f1b8f855c20dfb60b8e926290ff7e6f9260f6ed167c8f3283718be67767)
(pk 9 28 0x641dd2da53c4ef5be6be8ddbb0d77a10a82273e7772c2f55f0f8cab91284bcb84be8d6ec6d8f92c9a06e64946e2583f3892277aca7afac9099ad3ef985eabeddb3c3c7aef4ee73d989418e6ccf2a9e251af141c75bd4770a7f295db779b95e958376f39f76738fbfe72b38cf04e56ccb874edb38a9559712ff426efca961d946535a038ffdd87d3f4c97a1d610a769b6d95922852e1a5ea5542f9b9d5449e56204260a781fbf412f4ef1629e2545b6b6507bfd7afaa0e3aabe1a4b9dc4ad4e57a9788a70bd48b1dc6c4ce71f2107d84a78d7e74fa0c50c5f37a728a7a4d9542ff9bb55f493a48a42251e4ef7a251d8db6541fb66aea1b30171d78f7fa9c7cffc6e5ca9e41e70a16b25ddfcb1944528e5713b3248c5d31707364027f95d47b918f3a9941068dc3dc50fa7fa9931c0dd8eec8bc3095c5cb897abed6964553c5cc585cb34529f6e45a51f2092cfc784a6b73aafe183ce939f76261b31fcdc8f31ce9a3829efe7c10ba9d52251de2c3e0333a4c1b936f5cee5606e79ae9761455321b83c9653ca4f99d72b4d6b22b54bd72d6f39d2600ab8f9e5a319e08eedba4f))))))
(br 172
(br 102
(br 161
(pk 8 24 0x6ede28f53262d958525e09a9ead64929259edd9c9866b1b9b3c52c93072086b199ef149b2f19e97bfa7ca4cb33d532970f378e48ad49ac72712f492f4f125f97a094f0fc6e789e3f55ebc6093f1b33283f00e5ab47adbca632b3c55bb5c92f1290c066c9aa013c5651dc1b5dde924e46c90cf1595ad6ca2194d814ebd1ba5d0d5a5331126651b5b3c44ca78874c6f5576ddb2f396986d8c632e1f91f851e86c6e0dcf4f31b586e0bfc36a2211ddbd4d65723c4c271026514d66427cbc1353c5b1f99f2c4bd28b453ca8b953eb4f96333dae5684e7a2131d38a01bcb9777a183731d4e0d6a7ad0fc97945664be993a52d978aab4b6d612f1baec026b3da9)
(pk 8 27 0xd38a1a0d458f394d96983c42fea9e74f891e4bc337961090eccda331db950759ea715d170a6b038e5f28b6863153150fca2d635d6ae7fa7f4570dc7fa49b1d9acfd8f14f9f2e52f0353235c94ae9708b5c4e7b77a18877aa6406a26b0ee9701a0e3f9674d695a2610ce51b94f56abe98a79ae5cd6924979b6ef5e89eeaa8a9935a5615d77679aa83a7d5d94f5681bbcb32531de37f10d532b33616c0cc4a9e29680e4ac772b8a86a9956fc92cc20356baa9507211adfe59b24011ba8ae753d49e28a6b3d0d962ef36ca78843bb5acd9c7889a08727a2787e0f25e69bfcb329aa3299b2ad0f44eb92a0d156b03ff1961e37a54ee0a2737a3d33bbc6ae43f4b01a51acfd490d344d69463cfd5e8a79dcadb31e95a3dc286e6855ad2c5318d68eed78a65))
(br 87
(br 119
(pk 7 28 0xc4090b3effded765e89806cd46634524a69670472a5de8967cf91f9152449a3625ea08f50011ac36a7142e531a0d993905fe31b5c78bd72a68a167b11dd070fa2aa113a5afb57c35dea7cc62859ea843e4913baa9bb78371e4b627fa6a0a8d3e1fa07728eea60d199d8b352d335cce03)
(br 154
(pk 9 28 0x669426e85e2b1c1e82a3127aeb912f4916508b353c3f24bfebd5cc50a14481fc58a17b06d650776571ee7c83eadf34b0c345c1fa4c42682b1d7718a08b517a9cf1ff81e29c82c67cbd748a1254115384d1572a6e51fe012ca289485ca4e74b954f27da9d24b396085d3661fe18f0375859cc2453da0a7c5087e3dca1fa8ca6ea83ea325138a159353cd2cd87fe3b33d3219a68a17c94f748edca036b3a47bd4e8aaedf34b2bb76594fe99ca257cf0a8d3e1421fc50f89c286592645e90cf15ace91309cd6772e74877013389e22c899ca7989d26d0c571f9acb27cd8e8286c0fdd95cc486f61b3da2d7604c4f4994f5763bb94b359d4e0f8aef7b48a0f4b359655db7600bcc114c9b25e2ca1002ae8a393d8b2c14b2b26a951cf801b30199dcdd81754a79ad2ef109924db3ec27637)
(br 161
(pk 8 23 0x53274f8a99ace9972c8f77714fc407811afbf117d237016f03e977ea64a6823f07f7a5706e361ff784ba4f0216857ab26eba0a49b3d77a9143e7d0a11b3594e1b5326cbfe49a5c37413d9aa43aecf11e2aa8af926d945395d4cc511219811baa75388f8a228236a64355229cd6970dcae14fda6df1d4e43621b6ecd92be181bd086e8a53c5389cdb09cf32a7650dddc50899de318b2ba5bfe81c4f1dd2e09b58fa4fc6314f6ba9155664e9e8482f892f0dc5926820d788aa4ef662bb86f3c5099e3933ca10dc2ccf8f4926642bd89ff4b191eaf1416c51b3c4460ea924c0377be5155d925046ec929ea645563a9c8af94c9e3a9cdac809664fca7d32532f9ea71acec0674cb8f9f4b5398ede18e3fbc61b5f7e1b9ff5725dd3a62cdde593be990dcf21f95c5bc1b98e98ef5282ff)
(pk 9 25 0x6b134a7b191694ae25535760f0cd2f8a25a912eecc28a1b04673eb029b1e6b0054f29bcfa8af8a7576430fa7fa8d533f7890492257e7d85ac8350bea83bc453d6454b1f49cb8636f1aa627c6f5d94c8fc308fda62865c37625764acae53d3e59bd837ef8a0fcc5665361916bb7f4509ed477a0d457f401bbbc5b28847607eeca66af89f45bd00b77b4668afa0ba4b2a327d8e3cc0c555f51cbb0c5ad31d869aeb329e456d9858897f7a0e59125de37114a1616b1170de8f24bcb257518ee3c16aaa8cd6dd98da6a9cf719639bb106ea854ddb7a0eddba124e5984843e608dd9ca653cc3144b57d722a529e2cf15405ec76632e49e1310a0c58318a182133d8667bd9f16574ba18823767b6572886f69f1552a588585155dde87374b7debbd0da662faa298c0be110c84a7aaf8bd8b29fcaaef5398566823374894a110a5baab20cad4616cf9fe4feedd088681dec13c231c522a9e6d596b03))))
(br 96
(pk 8 22 0xccde94f25eed0b09259244bc89df27b7d46dd90db1925923cb5ed3694f1f33b4c5a2a1b3f50f88a077a256a78a7e1107037d5874ca3c907ee4032d33c584feb5a7806ad2492f4f999269e6211862c424bc8bf14fb2769acb3522d9b49c945b35e0463883b404a99f339b54f51807345a3723c3f4c89a0653c4e6751a0eb9728979acccae1f8fafca48a795698a7b4f53265368c9f907aaf8a11b8b4ce69e32b4d4ccb)
(br 217
(pk 8 31 0x152370b40d86abe01a7e377d5cb7a4595318ee497ca19f32c8b4ac63a287e5322eb54c8373d3fc59de86e8a21c5877c0967dfb6f07f5388b43f98b74c8d09f54ac4587c76284d972956f4c6a31ddb7eaca6c21b9a7cd16bb1ed046d8421efc3e530107dfe31c59a09b2d4e3b8da2c07f5ad8f0a3367d50ca64b5a9e3c4b436a72b8aabb7c92b3fc6e3d613e66e485b8f56bea2d4b15b900d668a531d316372ceb5351e47cb23ee4554f22ae4bd61a5d99f5491e8ed4c9941b8cabd6b3ea09c060f41bd5b256c30362cbd6b0195495bc916bb3fc5b7d7e647995347a5775ab91e70865019876f0fb0a5356ae54f17ac31b837ad57678ea73a4b421a64adc20de6e4a244329e728dd2c7afa8cab9d3)
(pk 9 27 0x92061f36d929a69e4d711c679b0a5eed20cb5c91f4c8069781b9fe53c7e7e47994d300ca789e1fa294c5b51ac8f386f48bf9843722dd332ca784c1b8fc4f355668a7fae5f3617cb5396454f133de2f25dd2f1b14faed341f9fc792f4c218bfa8551f29ed6532ce35952873e15dcbfa9e81b666b4d4b6994f328b788639321ea70fcf9d68b5723d22c3f4c97a8b24c3f54ab40cad2a12446ec7ad85b46b25328b6717aa799421ace995a2aa18adb30dd4f6981ba2ce2863e0ddb66de1b819e2e929e5a29e0b9e63c8e3675d8c63cf4cd07cb359a641f59a2c5a4586f7a10af6991670a10ab967723459d769ad329e65448f99c566ad5f4354cae4431f2e54f35c5a7c1b94f20d980c8bbd00c94ad1ba99a31fe3601c51c6f279806fa898b73ee4cad18e133538fa994f80d1221b538f74c45819ac372a0fc0665042acc377ad329eb923e99aef9b8af2de310cb3aeca6c31695a068b6999cd4ea797a57218b25aefcff7c8cc8dcd4ff3065596b353abb2183cce53d166b0dc68b34c81bfcb0cf2fabbf355072c806763d1954c9ac8390cbe5)))))
(br 177
(br 92
(br 166
(pk 9 26 0x3023032c7659584b621c5abccf03716d079fee5656f4afa31c3f7646716c20322deb2f7f51755f13271659d29372100dd90f30207adb18c0b18997a1fd1bc9d70cadf5519a7b6a994580c1e2f39cbf2b98b95bfa6c8ee1a5103328665fb24e57eb36c2f1df6c1f8bfa2d4ee90795bf52180d84146af7a7b318da9e1fab4d91ed2b3fd01c6a73c95e8cb264cb199fe332a286371e95e74f5c2d81999a783c3b98b08cdce2af2a6483b62ea429e73d76ae3321a2d4cbb6828f1e55a3333aa47ae536457610cccb1b9327162bf385eb6605cf440f098268aaf460dc7957533cac8a2ce4beae51dcd90999457479c6c283abc86bf0cdb4131b97e06369780debb6f51da8de44225e34a90f28c4d9e33b18cf5b478f4cf162de0544a9367b0c4a791fcf5a3d45a8907af2b5ec0fe0f2c1b8cdb4a7a596c42061ed6db2e267826edea751525e1e42f9933197e66570b7842ac9ab78f3d73dc522d45bd55d8a9d64d4663264d9dfe4786ca9e5fd6a58891f8c7ea56ea72bc0c7a7cb9cc3bd3fcd93bf1f8f46ffd0a607cac8b0dc8fcf4c9837a2130bc54ce5f8f5cafb693)
(br 161
(pk 7 21 0x1f5604c60d53c5fd48bf62bf3c85e361bacc2de506edc54bc4ee93a4b5d73fc50bfa0a7edfce530c78f1b218b432b9d8c8fa218f394f224633757d17084620353d462c1a8a53cee0d45cb7764d917b1c7716fb63b6c54cc54bf3c8b06ec7b48f1dc176f51b30bfd12f719ceff12671f48a796897994ec12ffa82edab603f4bc173fd775b53c5081736328c743c1)
(pk 9 31 0x19f165b878f64901bb676c346e3fe2d265b8a12d6ec334fb6d48d4e665701f5a532db9450e79940f6d8272b2e5679267eca572a468f516c22bb086ea799286576572bb0329e1aed8bd2f0eae753df359ba9907b95866f21a5b21092e3360ff08d092b0f2e31dc555c62f623d4f55389d3d54c9422d4b00c27625ff6f3c3399c10e9ea78d80c66179e4cf2842e04ee31b57ab5479e5fbb60f0daecede14361b308da9e2a8b0df389cfea4965f3cf59a587953d2e091e1bb33129e1ba089ccf2af90bebb089cfc291653f9591e96d4ea647ab90bd04cee565b6e38b3cad388d8f43764a99f59669585bd0e5f91e53dce1baeea32febb76d2f1326ae822842f33d7ebebe4cfe933ca967db1699f5d8db0bab8a2cd0725e1bae4bf45d4f108aa650aa978cb46679c650868a3cfe9097aaadd33cf253ce31b3daa4cbeb788584cc7561549ed6e2867cd4e32acd4c86ee92fdcfcac8397a370d3d8a116f6c4c4b4bdfd38c0b7f5cc29786fb6feed23cdaf9b95af53e87661c52f1a4798fa44bc8f73ed29ee5716164ffda4c98dc65167b6b1d85d58f64be8c6345c53e2c650d5194205d172d3b)))
(br 140
(pk 7 17 0x30b3c269a2265d2c83acced63867b70fca9ca8f21a8ac71b96e2b5a599942719caab8a93296c5e2a4282d2a0d36c329a3c3676bead8ca43bd3d3959f460cb15ca13151da5c86613de560dc721347be32ef92daaed05be7f856e4c45de8077c69ea595d707ace0e2ae14b3cf9f)
(br 151
(pk 5 18 0xe9e03451dc5a96dead953ea2c29773abcc61b95c7ae5)
(br 161
(pk 7 22 0x178f6a7169121b7e8eeb1d2d17cf24cb3e75497a38eccec8f5be1435f3ccbd7bcee98a67ed6f91e2f63d173c7721a5d2f288ec6e6f92f822cf0c8b452d5e1792d86a6efcfe8ec2f1f88f364e3b9ae6a7826516c772e6b592973d)
(pk 9 34 0x1052f5b8daee4562d5817d4e73ba8767238f6522b563bb026bb6a6b65cf26e49157a54823b678aa6ebfc0cc90e7b6b7c260f15499357a7a0898f29c51dc7ac35769218e788ab592c2ac74b3c64bc1fefc1c220cdc6ebabc63deb344f53b6138d2f14f4b8f1cfa898babb49f0b793f0e31e077c9f2e54f6042e38c4c71eec13739b06e1a72de835d2b641c4dbb1a11ba337c3608a79cfbe1babc26b3724a7ebb0edfe27ef58572541a969f0855df3907bd312b789b68a6547a65a9150a6aaf83cc79ecbd639b2ba9aabb8ee3b7c9ae2ec2f64995d3d5a7b3390dcac245a64efd529731a890d85ca962db9258dc2bd2549eb0bf5394d4e2d13884d57c9fe637d544c50d2e1947e53542ad4514fb94781816f7d4f6d18f3d66820fad6148a2da9edac4e5af2a17290ef584a846e019d9776fcb6ed44ad37d6dceda3b39e5985a9dce3d5ecd37e0d49b28a60610c57f87737c1fcd411a150f39d36283f492b4bd8ffa83f6a72a4ac1cad3d14c0ccf96652f52c49328d997ddc1ecf32f8a1df4b7747fd)))))
(br 140
(pk 8 29 0xb936dc0afb7d6622ef889edde839e678f85b66e1ada2f5ca6759361b0a336d4d699e967057c845052dccdc2267cd0b6dc3e1ada00e4506b7c17cf228fb0dbb31889edc628b7c036be516cb8b2908d60dd0c4c16b94ff513187d72456b6dcf0d1084e9902dbd434531532a78829f29ebd59bbcbd57432ca8b466994fad068ffd9c12b4d65445b4b2a8a8cc6134d7cb4cca0172b054442719655e85a8a204f44eef61179aa270bef45d88a08e3f130902c93976bfe433d87cff31a8d443710e5c26218f70a21b107c843d0bc266508d6d764f800e54ec9aef3f4d6df61678f4b37826d9f37ce31a1f8f)
(br 119
(pk 8 23 0x8217b6ef4cea85df925861af0c939e51ffe78d0273d10db17bbf530ac1c29d98559fbeff83d44cfa61386b194f3facf59a8145c1e536499dff2cd8835ff835a00f3d07ea29957d9c83ce1777a69fc97ad617a89ff1763e0794d4f8a3ea13ad4d456ca53a33c457ad3fc35df4a6a862925b2af484568d15a978f83c667fe0a7d46a2210692f4f899e3b4066328d24036707dff5d8ae7c6631a1126d8694f4bdb750e7c7beff8f95dcf96eff04cec1e31c13ebb419de83cff412a98dd066d83f44132129e533938a3598e68d561b9dffad8f)
(pk 9 21 0x14f35b25f510c523cd3e7b30a792af45ee42ace3ea9f5cc5823fb158c7b0d25e1e33b5d69fec21555f490e78ad4e4163ad169cf6e4bd4ca3c7b34f8dfd3b2afd1134d66a7fe8f515a6675980b93f32635151fcf5ae5647de9fec2ddef8b682dda2be4c6e56d35763717a86a30ec371567b5b53a992bd4f739ca7a5316dce2de79aeb40de7c0263820d5328229db2b0908d63d7f9fd1ad8c55ce73d694c0236d3e936ecad3d51c43b4af27eb40f2a1b96ebba92f47a2a635680bf4ce3017fc408bb8ab733d2f22fd4d68f0db8a2dddba7f95c864ac431d80a2e553ef9bfbb548ff2210ca66b4b80aee978377480decb704d2f7375762dc3a20dcff8225e1f5d08c6ff0d19e97db8ab5a25f1e10adcc64bdbe1b14115300add86ad31bea2d18ca87d31ec03897c10abdad914867b1698520fa9d1453e7135cba44345bd3fc55054f1f)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2.result
