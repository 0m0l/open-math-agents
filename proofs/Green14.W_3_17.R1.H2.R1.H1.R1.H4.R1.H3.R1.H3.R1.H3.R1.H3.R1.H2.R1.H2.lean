import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2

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

private def cellTable : Nat := 0x1000718006a400378f1bc50002b8007d40041a00028779dd800131dc76cefbb500028800121d875cecbac781d58006c1d474cf0ba4791d180065c00332001b9000e739ae61ce72ce7b94741c980068c00114e3b8d0005938ae24000f60006d000e3382e01c26fe000c86f9bd386de1c86ee0019f000d5372dc40035e001466d9b536eda400326000590001e80000400430d7b5d0011535ad61b06ae0020a6a9a98000d9a869e001d0699a5362d24000f8d1b446c9a1800359a067cd9b3d000748006ec00338cdb34671998003e400168cbb2c6619533aca1ba64e0018b0004d322c840024a001d5000f68007cc004520001300004312c418a61e0021061985316c218c60cc6b0500029302c018e5fe0012f000df2fabe17e5ee001725e97931ebc40015e00159000d62eaba1765ce0016d0004f8005c1705bcb8adc5c96d2eeb6400132001545a9698003496859e000ab000b42cab216658e000b90003f8007ac003f2000385795d2beae4003ccadab4581598005b95855cb0aad000188000ec0005600223000102a2a815253ca9a9c5514d8008094c52e00042529498006014851e001950003228aa214650e000a1000a5282a01424fcaaa7c5893d2d69e1924ee0015d000e58001a4003ec9ba6c4e135800201344ce000904c9312729840012e0013d000bd25a9612e4ac97a55000858005592849e000a90007324a9212648c94a45000a6800634001088fa3c4811d80031c0010c8da34471198000540001c8ba2d0010e22a8a40040a0001c449112268840005c87a1d000f221a864000c485a15000ed2128440012883a0d000c120a824002a6000a640901206801183fc909fd0006f800804004287d9f50001a1f27c4003907b9ed0003a800138f43cc7a9e5000db1e2784001e4779dd000581da760fc3ae0017f0004e1d274400198739cc3a8e58007ec000b4719c5000ef1c2704002906f9bd0007b1ba6e40027200092368d91b66c4003b2001ff000161aa6a0d634e001f0348d1800170d033e0013e338cd8003f0cc32c6b995000b5800694000e600070318c518e624002cc61984320c1192600e42fc7e97c4e8bd8003540019c5d975000be80075c003ba001c22d8b516e5a400104599642e0b18001dc003405795d0004615a560b02ac5c95500035800698a829e00165000da800118a428e001cc288a114a500a627e001762789d80058c000be000450010d8000309825e002262589580007c0045a00010248918000189023e000242388d1264609422e00217001071124408a21c4c90d0009a10a4209a20e0006e20881136404001843f8fc2707d1523e4001de001101e879800368781de000e5000650ea3a0761ce001c5000f0800128701bc388dd000e00da36400144358d5000620d2344002f2000ba198658001e40008200017001040c2304000442f8bc1885d8007885c16e00066168590c62c4002b42b8ac190550ce2a07214c3d8a5000a08003c05013e001741384d80064400334258950005f0922404c11e001850007608a224001d6001430002a8000fc003f81f87c1003d0821e0420ee0008e0e839800578380dc2186c1183580046c0026019865000f7800180300be001d20b82d8006c82c0ac188550005b052144001c20018f0004404a1202608c138450005280009c0043e0001a0781d03e0e40040c0d83500019800064000040b82d0010902a0a01804c0c825000f4022084002640781d0008701a064001f405814080098002b4001a00380c020050420203400c288042f001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40010080300000000000000000000000000000000, 0x20022069d21c04000000000000000000000000000000) ∧
    ClosedState 279 (0x40010200300000000000000000000000000000000, 0x2069da1c04000000000000000000000000000000) ∧
    ClosedState 279 (0x40010008300000000000000000000000000000000, 0x2069fa1c04000000000000000000000000000000) :=
⟨(br 179
(br 153
(br 89
(br 126
(pk 7 18 0x36e890466548a2f06f7f53c4c52f2fa53c83efccbf32865f942790dee853e632fb05db26173e0b03ed8ab983dd1039962f19538446bf322b6d4e2f2628436cfa9037454cdd21ebe38134407c2904778df91be8652f232d7619fb6b8a86d457e2d1bf53a3eb4ddedb431f5e7ec2237b4fc8a531aff7cc7914c6eec7922b0c11aea4ae9)
(pk 9 33 0x399cd46c6b7beccf9446fe98e75a797eca3b49c0e0ed8cf17dbe80a51994d077c995ca50ad7b4d5ba5c974b1917812cf80ec2874958ebf349e52d6bd9fc57f43f0c03b1dcd869c32b0b0ffc17d10c8da29cd444e27914a1257fbe5ba1b12aeeb78f20b3adfc7b0fa9c1ed2e654a737c3e3d995894e0fad47cd94437b6718a786090390e9e53d6e6529cabe9de68f850f85aa61f00e34748a6f90c25fee301c3c03baa9e2b134ca2ae851b76bda6adc477b80709f905b0a1d39cadc441a3e457fd10cb10e40e7e32298a9dfe04d73137c2ae4bc71a9d445f1e04d111daf3bd1e50a56d9325c5dcbbe584562f5bc6686df01cfa58dbe248a9b6dbfce30d80bc8c34ee6a78a80ef73957e4521cc918d11c98c26df3c58e153d92e9620a8407152889530ac973e1b0563a1a14c89c0ac487bdce79705b0ca8f8090688df9b284bf4b8d91487a3eba9))
(br 152
(pk 8 28 0x73399430cdf56dd2b5c832e115f8e70f6c8151edea14ff6c919769a872d5bdf31cf9f1299b910f98ec7bf307b655b73bcf8fe4331ce55f2a0857e45e1daa7cafdda17942aa4aa75d8aea3f31d78e6bf2287c575df3bcd45ee49c39aa6ae30d3b655760f1ade70ee3c0af36b88a4c2fd368e2b5d94f358875083e8954aa64f0edfca11430cd25ebf0b11e2f63f3284c43af3a0a8ff8138645acdcedd1ad045ba3cb4ed15b5daf52166db51720b639a995fe1d07948d84a2b83757641e0fdbd4f06f745e2a4dbfd8e2f47eb78457e1f07d13fd54ed08a096620df628456883c36d24e5562191d8654944666b0dd4262f79)
(br 124
(pk 8 27 0xff6dd4d82c5785ebffb63a6cc2d7251d41da4663d9522996359ae11fa04915365ea3630af1a72a101b637d2ae672a21e0781142aafa0f56e71966f9a7c4a08c7ef9fa318876759f1ade74daab9a8466c70798ab738cb35339944a797b14347b1ac9be62b32be97fae2877f312a719664c3903c1dc256f363db1c13f93aa137e96602569c63fd81eaa0b158ea0e2f7cb74e537fe114e37f83daedb25fa72dd2982eecbf2a8ed9d3bc075132a6dcc25fe367356ed713138adbfb4704efd89f477be87b1c724c3b2288325298935c0a6ca10da9)
(br 82
(br 180
(pk 8 22 0x6612538ec75ae457bc88ac3433cce6d40ee0b9d50837917fd0bc50a0b9be8df3f450cbd1288649df076b774aa7915e1997c50e369973cb98f862eaf956e7220c192c50d9b0c8aed897d2adc3a5af946b10e738325f46d966d3a80e1e0bf98ea9b512a53eb8075ec4bba9956e2a876ea34ff51358a24f1c72f04ef8cd1f9e589041d8882e3297fa7ddb264bb987c2604f26aa20b4d8bc0bdb599223132450656bea2d059b4a9ee21799667d6a1503842968ec5a192197b4d5324d7bb9b22e8807959537a9)
(br 194
(br 126
(pk 8 23 0xebe988d47baacebce658d4136448d6652e21d760909536b9cf353c655fdee23bda614df0ca992ee4438aebe80eb7a84e704d5ed9778f833ae2ac53122c1c558fc6601e0e920d3981c8a65876fc3ade6c80eb7bf0e54730fc485525aef753a511f9904956b8b71ac8aadc665d0e8d5ba08d399aaf5a625535db3579bc5bee83554663587576554ba1b36a0a9c5ef6b65853bc9665f48a8398737f1c1a6a160bccb9accd781aa13de65046b5d925def20a80e64a1458b756e41fe92432d46f3ca9)
(pk 9 31 0x3ae63e476195be5c1d89253cb6c453c9790c0ff4a7dfed434ce74e65b64bf5af4356e196ac753398f96dd3bfc1a07284f3f4796a6f6197fcde7c998fce72fe6afbf0ed325763b371b53497e8f9718cd0727b3a07dc63302039426adb1784fe6d92a7bc1ac2ed8e22ba3db64f297074952e5566731783e358509431df5b9a9e52edbdd1e7368ffe671895e4b31ae08641d13d6b2d1996303b645477fb1476a7c5e7928407eadc1b6b73a09aaf63be44879133240d5098edd53e9427918c191aab7e2ba3780ed92a96b1aff431bc48132fb647fbacda1e5bcf7968b76bab712bb2fe79619d1ced1f63f2d1da08d73bc8a3bb20cb9c0966143f4b34167c56d4e6073dfba7d7930a2a954834546279322ea0ebb6b8cc072858e299e408c5c63cd3e1f1e5662f18ff9d52e0f0b))
(br 170
(pk 0 0 0x0)
(br 118
(pk 6 17 0x20ca8762bcf0e86f7ff2f6a21d82e6e950197dd39437d0e9da0b96607075e3365f1ad39bde2c1201dc9426fc1c1d1689285444cf1b754f0f3e9abc9cc4550efe1549)
(pk 9 29 0x20ea1a22f2a82d1c4d25093dd0df79876f68543cf8db6078bd073a88d04fd9b6d9b42a3e070baf0e5fbbe630cbcc2f508d0a1aacfe869b7d6b8089ace8837b4943f4e01bb2a8580b7d1d3cb68ea2e322b9553ebab65baf704932d672073ed8d0453f379653e8e38e0e199a38d7d233b880efc64b88d573bd6308fea84aafa39d3aef57a0e7371aae26a324631b778712e541bcdf187184fdf68bfa5228e4cad950ec73e301f6c45ba3355e50a77ac6757b48a5e3e304bbf4c7d137bb4f9a097b1199b6abdb0cc84a64354e0f7b8a82d444641d70ed66179545e64e37927e0b8a1a2718762ba131239d921d52a9ccd84f74f3fe3c835459f19deadc3b3c89511f232feaa1a84aeccb5bc97a2791f8cbc8d5bbfd8e2ff57e41fa78461f3c9745ade4082bc044878f7ff907279b7cc3446599e51faa99678fe8d45fde52878e8a7e1302394fffcff0b0349ec7014d82e82abb542ae6db56e5fc57ac69fec8d7bf05a0bbe1d24ab7554585569afbfb1c2a53e63533145aa29cc6be918ff97513ff36879046b9d51016ba536de543af)))))
(br 180
(pk 9 31 0xa4275ca996720eb8c6362a0e4910e2e994666bb153b3a7d026ae61b7f8e3d1cf2005f1b15cd072a7fb7cd4f0e1dd100e3477cd8f2027ec7b53e6583258e349b63b47824d9785f46a93f027397146ab925c7c1d5983412e62e8de26989ef222bfe9247b35517185e9b5153e726ac70128c1d70662ffa2a9b0ea8ff864023b26ca9be0feb8e5c6627d2f076b3513efd931a39fec4ff71aa9febf41e89f8dcc070647c77f57f0766bf331eb73a865a84d2402b33109f8eaaeb9944ca9227b104c4a9666b45488954bba21a20cf21b53988761f58d8a598583dd54fcbfbed44aae7f436598bdbbb60c454affc1f625ded4da71343546a9c659914362e9f8c5a2b0383c55d70d2cc364184c072cda7147197e72da3a9ea858bb2ad3090d83cff0b1d85601ca86d49fe4dbfea8c6796d1d44b30d8075235c9a7f2efa6a63cc5bb79f)
(pk 9 28 0x510fb5e27bdaa70d68e01ec6972280883d769ab77d29c8c331445e56070a93538c61a01eabe83e0523ccfae339acda380e4da0f8e80a93cb1069b3999954f6719141dfa63a5877e3cb8ab891a11acc70fb655119665e01db68659933235c24a8a4ba72cfb0c1264732cd6f03919cf6c41f5f3e4b0be5c8af8ce7fe7d5128ff9c6b1855662e8bc63f90e545141ed92980e12db18d4e6dd51cea9154e54617fc3e1f226e8d8e0f01535faaf33219cd82b475c9b639b7454e45233987df47b3fc9a884a9509fe9b6d8bde439df262337d35c0edbe67782a319916b73a472e72fe2d508277f5231cab6cd7e6927d3495a0cfa3331249a71c0804af046a5b64a7b0c7d234995c41e117d32f31a0a8eb4732988b31a4953b8c2b0aa532cb3410cbd7fa527180b51f21ac7127d5080ebcf21b00d109fa28c9e54eb4c4e316d06e63ead0f35ffbb04fd2994ea97396ce9516bdb7760d8138c541b54d4f2ff1304623f2d311c6b8dbfc07508bce70b))))))
(br 151
(br 125
(br 112
(br 141
(pk 6 16 0x30fbb4ced6bcbe67dde1a4eef896b4bb59046396e5bb6134dacd2d792e050d684baed7afa283a538f09ce1cbe0fc28ee58a96966fc13dddbcbfa789b2bff)
(br 169
(pk 5 9 0x9c8ecf8ab12d6f462e1ca0c6dfe30959af359e88e8a3d6af138d)
(pk 9 30 0x722d15d3c3a764bec957d28f0c9366da61c9d27f4f4b6e7febc2d2355f901faf8908c2ba1924e0694d840c95a8a286fdfed33d7797eff29ea15929e53fe48e35e9ed45a1a323389abe4340f4ac294c7c136ed044e123ea2e9138649c3afcbd80a9e1ff71ee8aa12093e1d9859297670e214d28fc9ce752230f8e74eb0a3cc3ad612974532b3fae4123827671bb2ba509dfa68ef35d14471b0a9e325478483f0f994162386da6fb482bb72c6ba287c975e39ca134dde0fd7eb43bd86edae1f00a50d9896b8f209879d89d97ca39d5858a1f2d27276462dbfbca04c1ff348d78fcf1ade4e98739cdf529d98a4e13ebcab4fa3c2abe36714c3a512879047c314523cda16dd86855f5bc2473906aa2d277c8463e352c7875f9a585043a11cd2f9d7231f0b54beaa9578bda984f1e5adb22701c508e9e09138d2ae1f1b09cabf2bcab588ca47b3746f708a3f6cdd84f3b1d8a10ea7a6f62347af66a9dbfc7a5915d824baf2b90ad8748e75f1de5a0fede29b129ec39046f624a0da496b793b0b3298a3ca0d7b1d91febc392520cbe68ccb0ab2bfc5a04d473b103c028ad25647f8a29114d63e6b8b2f5794d48f36c3)))
(br 82
(br 231
(pk 8 27 0x35d235d783d3757b89eff4e709250f8470286b7a3ca4be195a7a4b7e5b5c3afe40efaf4d541d8e6b8f97f365f07969e9d6a45fa97395465771e552d634f421e6ce737de4d726da9e528f464b5a428faf11d7e5f159bfb255b78cff5454d449e531094dad7632af5a0e21d056f2a8887d2e7a048fb1fb72acec1db144194c3ecda82127392d6f4a3471abbfa7d06bd5a2d68caa63bda0cd96399b7dd49f4ac531e5f21431aafa1e5bfff0a4635a41d21aef8d7f7d7bacbe2a0b3ed55da2c77891493754552cab1e4db4705ff9feaa56a1)
(pk 8 27 0x2a6eebad312841d7a79622cda953868642a3aa710a22ddb1c32162baa0e8054c784f3b0ab36be24553d4e8202508cada1a8f29a5128fd575b3ef88ba6f94ccac52f948f485229d4794a2d1f1598b5789a462d0cbc83354a4552e3bd2dd957578498fd3e2791e4094f47168482cc53b557c7fc5ec2382bb6a3d1a9d756ec38ac9575e05df989553f6bd3b2c9dfa3a5d1e19522b07cb7e21c618564f85b9e92d1ed79ce593c3a7638fb857fe15893dd7e4b27f2e3884bad43df0d7d51c46b2fa3fbe6f9c954f3ee268f3ae07a94591cdd3d348ad1ec41db74f1bdd4a761f18fd3dd422910e0ead0fcb97e5fd55a5ce7bff82dc76779f172cf97dca10fbfc490d2ea79e4167a2bad79424b87dfe96f74d93f6b))
(br 92
(pk 7 23 0x11e1a02a77d09138ad06ab3eb58458a1d4b87cbe7a357bda5404f4c43b348fbbec299402a61584d50beb66c5f17d69ea5522ec646deaa09e97d4f08b7f230becfbcebf7dd5e2747b7f7f8ca09e8d8f41b1f7c8ca3cb456fa622145404df7c4d64db5)
(pk 9 31 0xd1ca679cd70d665e732b3e2bd16f8f5a5374371ea0c5629dfa765d888ebf55e4e47a552f39be6577c56253594d4e3211139e5a7620c3a548fedc0eddb3e2a115388cd541c123c940441878a6d6019b1881a2ea55399532517d6f391416658ad7ec29be83a6d4f8741e237900eeed8f5948ca9f67d7e258f430acd8c4549c461183b77c8a23a9f34e8e0b10a3b6bda64511ca10967d291fc5804c4a17ca9f583d3b13a0ad6387199b3be226edf8d05ec6a9feb6b543299b48fc6a9cbd91bb745be3d60208a914b112ea4a9d656037ae79eb454d83c7c047e46476650f592b6854bafc96755dfd14f79dd6a446a7336855c08c8ec69ae0deb1206ebdf84eaec6958348cf695711a71a46e7c330c4b1f54208eeba5d363efab40907e06d7b1588c29823fee110a4c63d9941e9b02058a8c876ec4515fc44b1e1511f9ca0c69ef3b30a4b32d361119edcdd87ae62fabe129dbc12cad66b3132d0d1edfd3b2d387129b23b364e76ecba76dfd6b13d0c35f8741d88c942370eb58f9058b36412ca1afa90d0ecccb79c41b3ea70d37c712d3115e3d9f8d41a3d361e310d695366f8943ebb75b3a326be9237908fbe8b7d7aff))))
(br 113
(br 152
(pk 8 24 0x1f26c1f7ca2bb9d642d8661514d4543aaacd5092e39c7c66abad756f25c9c574e5269f2ada4bcdd394e4b8fbe2644da843fb3775d64c83b2624103cef668f6839d44d2ee75525cca90a1979d83da5f34717bb9cc5d74319bf6f0ca9cac6af9f9cb794358e9ef070651c87ed182ebf4b9cae7dd47e35df7273dc325627d4293704cdeb35268f6ced81a9376ce54d969be7968fc667bdf92e9636e6d8e27394b47f26cb5eeabb4554984d2e3a20de731f903c6c62db79)
(br 141
(pk 7 28 0x55975bcc4494732d05d6336c8c49cdffa70ecfb5e19450caf994920b3dc24a936d404c23e07b354824b25fbf1be45058aa5daf4edb6dd32a0e520b2257e973253ccac6da75af26090fad3ed1)
(pk 9 24 0x5a8f0fbe44ecd1ed10d8659555cca25629e5d3b0de381fba285deeb3c81f890a7c28a53af9f43cf2732629139b04cf2df4df59eef4c2c475b7f6c07b7f1c52cd5a639a3955e6d9593329aa6c926dbd2d8cc6b26df6761b313c9854e14c76167ccaf94c9058a9a8d7d38445ddb3d14ef7349926620c3379114743279354d915ee7a4915ec41f55452e866f9aafc167a342a856f4d874c58e7ca8b1f341f2ea762d5215d53ade485820f9f5465d9a1bef44ef90f84b376cd4ef75826aa65139be1d3a8c6a29b5083cef15542f42a7224c47ac26450b501fad67d559f9bea16397f2d9df0c10a4d447c3949bcc1a0c02158245b45c87c36a4f21d1be1d1bf44f5dc44f955e5a4c07d10da3c3e790ebdb4189b437e3257a32283f6ba8393175f21b193ca9f34cd09c704c64be6b3c9a87d1e83a9c41925e71ed85ccca82993b61ce26d93cb1f6c419b64e521983ca5e7411d7c80914e664131f54411e5e9ce27aacf8451e651ac0f669ecbeeb4ba887c32cc9506aa2bdcb129c32a9f825f53809ce6fb1d3b2326aa84a36f316c9e5f242e6d)))
(br 95
(br 152
(pk 9 29 0x68d476a0dabc6b15b09caa7078cd1e59b1c9b273d2a94d898e4aa4331aee90d48a4741d9695c0fe2c35fc4977e3106a573eb1d69b134172d3daa4b2cd1edd2fc7c1ff2353ad6b578d6332cdcc1edd0f94950ef53a5352296ca46cf70e9043a0f311ad8e72b3496f696d4fbae6cbe59a3cf225ee8adac62732ab11d964949b250c93e7ace75ac269ca6c556b3cee8715f915e8563c4aa114acc984e739d5ba5947e2a268d6f39e9a86cb32909d8cecc5337b71381b35a93d14e39dba98a48a1e7bcece6d1c981f9503f866683f28e0db363c0de6a5859e7f23535ca64bcc76347264aa11cff19707d4c1762b64746e4df691c4cd5aa1d6b1db969bf9b3f5fade28564c389c0fcf7cd37cb2e1f9a9e738615953994703fbce8f0fb1d6f05dcff11ce50cec2666a9b1c55b24a3b12bbcc76a4bdb)
(br 97
(pk 9 31 0x357861d2a7c4fd7d7b60b4fca6d77c89c79fac7cd5ff4b7ee31147cd24ffa691b5041fdb59cec7079d64d6f12d6a9cbe1ae699bf135d0930e7d1330ea1397c8972841e82f8c7ec24e1315d7c5f5041ee585f5f84aefe87ed65b09fafdd6f3afbe66bdce54b9cb3c39f1af46b7be44e23096ba9e28e2ba72bf5a0d296bff7096fbad4f166d9aedb5c5a39d79a26f5c9c27723fa1f7f884d9aefbf2c77cc6bf5810e49b49be540ec53e3b69996cd2332a6d05dbf59e72499682cd6abf53a2c96b5b1c1e360db4ae1cc2660f795ad3b638924d04dbfa9f8abd0a9abe2b79ed1d627e27c5244a46755d99ea9c276a35106f89e5367384e104874ab8709d6f1183f3d3125286fc3a37d4df5be20fcf8d3e75811434f16d4c4d3b09cc2d748262cf76f84e24891109c6f894b34da730876efdf84eeb07e05dd96da65095d5e6119a4611d3ed50451d4f0d9eb273c3b7ff894cd927942bf1a88c97a413f65a5ed5f92d8e50936bf888d5f12e2efa2c3b9d895a6de3e587daf4cd05d3998b789077d672ca14ddacbf1508fda7909250aefb9e846a15dadaa7b4657d39889760f532f65fdb55ce1c9454f2025b6b82c36b3)
(br 102
(pk 8 24 0x3e1bebe65735ed84aafc63acd9895463a70795894f54a75a4582310204a9ea9a3a95f92a6e3c4a3c524e72aa9a4eade70eeb017c96ca126d539e5b9989504aa6bda3c4ecda6fed882451f3d615baf95398b6c8c155ed04e1d795baf929a9c05663937c7b559a5b6b89ceb2d6d89149bebca8b53ddf2cdb662a7237901357473d2cdb7f404ff361d9c97f99cf5d6f0fbac47f1)
(br 82
(br 141
(pk 7 23 0x2cdce2b3dc5de7f536157318c4fb8ccbfbace5a6d3b394163977eefd50f61ed7e31f33e8e954ac1d2a4b906154b10e0b0d78e159b2ce832d9cf5c25fd4b80a6dbb9a6daac10d43f2cd29b64df31f107fa1f6b93ad34944d0eb758e7b566b696ddf2f918b76f)
(br 218
(pk 7 22 0x731287cf6eb8d6ef5d7e7af937132b9231cc8ff0e73874bdad60e811c39e7d7735ac8aa58e293c879af3b1a9cf5ca81f1e0eb9b47357b4665097f12c16463d81d136b09e7613856ed896cf21efe6a866bdaa1d32b1ca7e626a5c6b10e790fa0e5f6d928ac11a9e4b6972d5bce7478834592d3b6383db62a155202b3)
(pk 9 30 0x3c64b93754a163954d4081dd56229116a892acec957b0fb6df49f8b6a918bd9575e3c7b6f2acc258e88bf4c46b0f9e8cd1ecd256d87b4bacc58c9c27aa4a792915a7607fae7a532aad2307c2461de4a4b4b339c97df26c9408eb234fcbf9d6a413a4d35423279a69f3e47423534b8efb58abd67963ad67ad3ba7d8f12427db11acc279d8ec8f115ed52edcca233c9e58c536d44b01971ae68463e1a87e794a55fa2289654536a1f359f49b68ed59a970e989280a3cccfa2329acc2cc4e13f4a17c9c392896f3b6614553cfb874a48ab5b87198d6342bd37b2a919e5ad62b6387fdcf2118764f2983eb301008e954a84f4b10edb079ce1a91ade596fe4b019700f6e3ca509f34279d825b71f79429aa9492a2b362eec791e84e7a46115ac24f23553fd10754ca11449352e3ced9575ca7cd42528a4d63db54a97c79118aacc6ad70e97cf47e097631a6c4616a508da35b4b318c1efbb6bf3f1aa994bea718c145a324830c966d956bf3)))
(pk 9 30 0x626dddf3012edb7ed2a951f2a6b314c6f94da4630915bb30e7799665228f9542355bb29a5d365bc281fb0a2995554d9be622cc450d48a5557b033dbedc6332ca50c8afa2b1e19b341f04ae20b68e77a9e2a0ec8fda19a293f7ca7873bd2e18d049c4d38739af613a5d072a7d50b74277383a3ee602fa822e8c639cd0af692ddb472ec8dba5083bcd5a0588d36977b74d523ef34d8f6f9015f3997e184a75ab4e26f98083b4a25fb1e148ed04bee64a2353acc29fa332f69b539f3d6bf431ed52bf4302f2090aca8a65c3b285f273274110600d533128f82753d62ed4bc9cce6df231bebe153cd3855679b75c9da087b4baefe87c460f7f56609d76e9c397ce6956f0c7d65bf881d89c2e227bb2320cfcd34f6dd9ce22972c8eb827b576aa824673858e1d768a318a16697bd1c9b119471a3ba34b94277a7e3e91bcb39df3a4277d08fafe238768f7faeef936a198b6c95a9cc826aa707fdabf0f2826895de9fad7ed5c522389659a75c649be59afc4abde9a5f02c5f825746f9152f5c2feb9be1f96d6f1b14bd)))))
(br 101
(br 135
(pk 8 28 0xa65a16ed89d1e6f874ef89aa37ccc2089e974d11693026a8112dfa9a450705db2333c47130e272fedd76edfd3b5f96536c52f83c3e15d54665f6e9652eb944479708fa2bfa78b7b672c2c2ddb5e5396274b925e75f9293b8f36c697c3ff412c70df5dafe7a94e6e48a26c28f10b3bc9230b45371e690229a3cf12d4ba5b7079e97f5c273b1af44d2a623afc1e261f2f869efd02ce1cf4075ee13963d111394f5a612e96f6c7bae73264d9a4b4f54f37e09075c9d34a99aee1c2727446bdd94d2861bbdb250872dbf31f4a8899ec785777d6b136fe9dbc6afb944c2936907947e94c24d178b7438bdeaade5135eabdc3e5313249e25ba0c7a5fd577c7465743edd1976d6f396a78ba26a9d68f15520b7f9c3)
(br 160
(pk 8 23 0x479764d98c155d20ed8c21f936b453db36c9a5bdb6e0843c7ee81ba54e912cbbedfc0153c761a23b1eb3089aa356dacc15df76d8ccaa72c245753f2d9deb20b7d67f35229664b2604a6d8e20ded3de6dfcc5df614ef69259bf07820b5bd5742482573d6d964b69711ddf0ec82d48222a7b3abf0366c9954083a02aa9b29887174d5b61166d3c54f5f89e1a253977ae77914167bb7d7e127a7372fac288331511f)
(br 180
(pk 7 21 0x209bfcd3b0ace66bf968eb82cc4a2560e88e83850ba97789ae578c71c7c7b23f9d81e4b7383f16a4e64ce6dbaa6a13553dc49cc76821f0f5cff4f78ba707ccc1db6d166f86ba2b3)
(pk 9 31 0x13f10e8b434b8f683a5481e0fc3bd2b7bbe7ecce8ca24186dd97ce585d8fa92ba61d7952d9f1cdbba421d14e5364aa38435c7d158f9fce71e2661aa1f8d2dcc1e045ad2c452bb3b6fe0aefc5795543d0bbe86627272dcefc76f7355e334daf4628e452ca0e1169a8672d1ecf8f627ddf5f8766bf2b4ecd34492265fdb03dde6d8aba5ae87cddf4ec57516dfc059fcbf4e3bfac73aa52bb0b6aa5c25f5df1c4964aa25ad48a73cae4a7a79eea75987e094a7a54f2d0fcdb94e09aa52040a2a6ec7ce55f9766dc93a4c59f1ecd35443a6c1f7a0225892ac797e4ca7a7bbc7252a2268f839b61a72d0d9fcf1059e98cec39a261463ae7797d4808f69b76e268f55075e8a60e25e65fd3d3b2ba0f80aaa0e25d24b51291c4aa0fe978a76471ead896276e7843de39edd73905e93960e94c78d376ef0ba59a791e472d808a98f9718748445376c45b7353be97f39106238682d7c9d84efe6c750253de26dacc6754826ed286ddae76d763a5ca51e554790ed2294a55fa3580bd0f739cc13dbb0a3d949e25989aab5))))
(br 83
(br 115
(pk 8 26 0x19a5f15d1587f4b4d5067a52825ec1fae50a5b7352d88e2badf2e2b272ded3a33e30d0699abf4f351d4f6386c594fa7014ed7e6929283231aed7b374b4cea2315ec74a22d53f183e34d29b1ad8ed40fa708f7f07efd4f06cec2551d2be8f13ba2eb6fe234da0afde94e4a07dc5f0edd69a61d3f397bbe43e7b5e8a61f7c92dd623b4725820fd1d2ce8d4d0a676830aa975c6852d9f8d4e9b2cd440863a7821c21df3abf49e846668253ed67cefe41598049c68c57b7e5e57cc7a763b)
(br 90
(pk 6 19 0x28a8b7d499b4f886e7f68af4b86b34a967ccaa10121c11e49cabf25f9316b37be3deacecb31a68afc057cf9a794515f1)
(pk 9 32 0x8c4caaf15f8b5e1131ae0a0e02669be1d9944d7e862849f1c4e7a2515ac70df32d11f066cdd2bf18de732948463e61d347893014dbc9a4f912844438cd4245aaef95499a170bca2d9ab7b63a5d364a3194c4f045746d88c5088e0887253ddce8bab4e53968e7114dd3c4a82509ce3889cca334da5c086da84f5a4f1aa2739c632df6879d78ae8c6dd139cb0ccbb791d94ce4e745bbf6f2ee0e750f97e5ec3e7553d06881da7255d9e339650e7df11a430a14c911a9f0d29ff6bd3deeddbe905d879d0a68888f6090cb354f7f901258017967c575bfafd0cb2f47607e8a288a4d4f135f1d71af0c2efba9e3c6b96cfc67ba85eaf83c4ba387a779295153c8af889ac41f0f3bf9af054f6177c5b7e307cbad348d8e0eea9a6df9ce612cb4d39d4f13afcf163ed928f27abb0f99b2e0273b1c969c6b89a86f8c95a54f01a2513c8a754946b53b70765141234dbb77c4834f1a811f53985ae1af201514a13ed8c247bfaccbb0271ad2d79cbcea1158989a2e9176cb28f6b97c3a8b4b94be2861d98a0ea26b3b)))
(pk 9 29 0x7d1494d36493c45611c1c4d85f7209ea55d82706886b0f3128acc3d5fbb7742a5dcc9427ddf252e7035f608f8961f8250a7e1223730d1b70478228676e6f929f68c6e851ec4123a519ff4e68a2477d67f11adfb9457ecfe530911bea9e4bd79043ee59eeb5bd1b09695bf9cc9be88ca53b095fe741b349420793b7f618226738509ce76a0edd6bd36d1fdcd77b3b03c4da3fc87c7a1bce9cb06c3e82264968f4f097dc4a29f46fdd9f8ce74ed3672cc57e6baec5de68f290783fed5bc838907c1e34730df76bc3a268f50859e6534f1129e0da08988cc41f8aeade1250a76bf0d6fe7c0f5d83f255bce5a9e62bf0d0973290d9420467ded3f1beb9bd07ebf1342496233122c30f6fd3e8d3c4b688cb69ca73b1d070ea6fe41e125927ccc71b0f9f529af874e093dc26fc5ba0e2b1ce35441a3e2308d8917e20f9af2887dcef9416eaccf44cc4a1db))))))
(br 163
(br 113
(pk 8 28 0x6aa2670717a426bd6734738a2f56618a12af88423b2abc26c753df13ce66669cedd7c5f22a7949b1f3354f5083e62579e5883337087798f3a6314315120764def4332935bcbfb49e2c220ccb41333114344e63ecd3ada8cff13996e213cbe51e2598713be47192576cf892193e53ee5824cec71d88463b1f88f44d19f9c5089dd79a09d121afb3407e132bac3ecd62e4d7e9f21d0781e627b143e77c4d426f23ce9884e6f8e39cc55ef975942213e2ce2626ad067d05d2709f1518ddc47177d4eeb1278a1b74165f6731c59fbf209826a53a904aec1d5d9a9acbe65314d8f825e45f21093f110d1072b3d39f5be2109d1218935509584c63f48faa55213e893e83f33886890c1e7933352f)
(br 125
(br 135
(pk 7 26 0x1df762b2ed2cbbcf8446f6344d1ad046525b149c06d51ac4d6745728fdd2026a54574bfef8563c4a23eb1cb59209ae6a9cbe156731c351e4dd12c8db8ed6777d3b079a8abd0469dbb4d96287c1ef54e2b8b0aa89632b14f5d3c01e88cd7693b3e2ba2ca65f75ba944fa797ac715c3)
(pk 9 30 0x907b0223250f8c665539ac10d1d8811a32a9338d9eb2f0bdb203efec70a40d1034eb238129513b32085a9e0bfac1fe9afd3b09afc7165e27c713ca1ac67553a094c7e35a830d7ef3e594f0383465c23e0374dc26a27da38a26bf799dc62888cd5ef294b83dc9d42cdd1c714766cd1cb05e0738d845ba5d4e6247293ec366f583a1a4b45e9e91f7447232f4f492fbf896ca03afd3b3def8be98769bada4712c8438ec96038908ea2122a04615899da6a63c3cb13280e8627c05a671af80fd6f5f86be2ee2a7215ef68eef96486077595820cabc4d77d8adfc541bd635d34be4bbb08df28b252ef49c9d403fd3df3b26c0a831abe90516d2464dcec9688469d97bac0f8f1f5043ca23433545b1a29b250799aa5d6cfb38ce0e91bceeb698d10d9d233132da6a7088d65f41c1e0f65fc2bb7da18683ccff4042f9280e92fe726729eb79079011a35b1d1920f37c6dc35bbe6fb1facf9d7a663953571bd))
(br 107
(pk 9 31 0x7d72867681ddf66be22a2e97f6bdba78bad4f3943e24b6bd1633730f53e49079e82cb2f889edd038c665a6ccb8454f19d846881fbf8be135cf2e1358d37f21cf45f2c4638d6b844c344c48c11bae0ed79e294f913299bbd6d42440e1efed11067e3156bdbfa6df24a11598dd0379be48d6f1a3b2938265ccbc26204e9eb3e73a69a5c24558e336bb539bc403bd2f8ef939ce4581df21a7897e89cc03d139c662e97c966c122a59878f8662701c7a5f05cc59f13a7ed79652ef8ced3658f744f1c937cbacd40f75a5021297c0ee6a7d8ed3199f2a6eb314dc781237e893b2a8b7c8cf09e8f40bbe3d21cdd4a113c6a84a0b77da38ba31896c6135986989f8e3c23f980759eb8ad8e7cb10dcf9be09d7954b30e939a5d5f123c0581c5999b5e87a5f10fa5cc44d3627eb03e55f12cceb03a191875d5334791f0c5d2cd4408d1daf0c07155f06989e21f2cd443d9c137eb3487ae8ae96f0fc59bf338c448d409d6d7d8cb34596f7c80aa8cc1e86d7194029536f4d24aef88e8659395bac56caa89b5c669b01eb1da4e43671289accbe0779)
(br 101
(br 97
(pk 8 23 0x7308f57824e3a7251e8d1eb7a080be84744e6d412eaf387e7ef2def9238945bc8f4d1f08c95f107999a43ef9517d8b125660ec0f0feaf2c88e137d674069cb307c690fe9cfab311c7a35bcb3ef27667ae5577de9633b5554f6fe975fade0f1308f5e6bce2fa02112a89df5d423a25f3c51ea101127a2cf9f5cd7d4e1f75a3ca7599cc3c0f7ace84c0bcf066e7623b156f2fe6e93ca6fb1328a854f3b40f8f28fc4a2123a0ea6dd41df5843a0afca6a797656eb0e91d50741df3719362847d8e029d8272326fad4e65502ee590e0b67d4e4183adea7afd440f5f3ae3df4b34a07)
(br 87
(br 227
(pk 8 24 0x143469e8f33b7f0f83c7380a089cf5d61207e8fdfd45af527329f44cc6fff56f718e7bfa537f5bc6ebc59d22b300a88482542865933a3ea9f2dfc24f48c3aa52ea207959c6627a026a4b2cd546140256a42c95d155cc4b325670caa59f2ce9c4b430b9abc8cee3af0b36733398b2a58545a9a328cc8cbe0f38c04d47c2307e753950984a683f26af12c1de750e880be25103bac25934ed0e20709ea80af426cf42a9148dbb281eaac2c13deb780e82b3309999d0175a180ee304942d7ee9166a201c3f53ca7e9a97118a3825de691d807f88466bcd0c03b09999f67f21a0e651ec929b13039671e21934b3138ae334892de27c75e0ede955433b)
(br 217
(pk 8 24 0xfe1bde0054c32c9c6f7897f187cbd233c7bf8daf62bad1f8ecfb04390f31522eb2fb3938f42266615cc667189ec8d357e4d5e35887139a5764d09c17f19f2042733613da239d0df2b30a476590feeb1cf0c04331104b8d44d3f23e077cce5ae8670cbeeb38c2a69daee2b79ea4413f4472cf7f11e242a6bb8a3e1c577f19aaf3d7348a5b753b64e77c9648ff7df90c7c91c774f096d2275dd141c172a918ae1315eeb58c231eab8cdbfa76a10971eafd20ef7f137319e09051f544394e1f294f8702333e41d522255208ee119c3a3f8ce9db870a59d7c0e89d354f0746653b3df8a5e5883566c478edf5e81d52aaf6898ccd3bf82e4e966670757d766af1efea3d29a412be796a7b4d3d0ea72a5860e4ee3c6702330e7efc9661fa207)
(pk 8 24 0x154a228e232899a841d91c7a96dcb3f900e23b5f4f34971b7be2132935ff4d7dfbe221ebda9d61f33134a35738c48079106b3e8a1448ec1d87fa4d4d7dfa18b7dfa840ec4be3bf8a14a12caa8abccf1f9f1dd53c1d19d65af0cf7f0ed76a7a0f1e10613a3c56ce91285f153e768f33d06a79e22387c3f9d54ef889d43b64d41daca441de9076577391e73a3f5bdbab3219233b12d14d99cb30ae4f2edda6feea35f885c7495542f58ed51a798a351e86fc0e2888d4e3b1cac6a156f2c9afdfcaaf4e32cd4f478e5e296dfe7de4b)))
(br 207
(pk 9 35 0xa4df00e5503fc83c2252974dd8c94ea2cb975bbe7887895c304a1c7944bba71d8ceed387e6cfece879588073872390dbf9c623dbc432b0eced5f88faf0594e1afe41dacbd076fa077cea873f36746b4ed642691c16738b2ec0e1363246208ea874e3a7479e2a2f4fa26aa73121ebfa0c0895b087620c0739175451926a9b2526d37ce332b3a620b6bfe228a9c5d28b919fce399be64a6a6fb3fb3a62aaf074c544974c7a09e2c07e6d329be286d7bac167898966029b07929c6523e2abe9429be6a5c54eefb3fdf89c23d211dd965d673dfc75e95579f1a76a79de78b5ea103ef9a27c942a7231f5654f16518f0f963b32a0a2cd43ee329d0c1ee1c7384a923f51119f192b4b5e50afea8e74ed3f88e722c8ed47598465155f9078463f846eacf94a9e86250efac86b1b4aa9d5d63a5526599563c2bf881f4d)
(br 217
(pk 8 25 0x3d3eaab1d42a7d2d31647cce15cb28b7cf307fdfc1eeb2abc44c519dbe8a38ae1f759449811eb9af9558e4ec9b7f8f1e9cc9aab8c71925660b7d50399c96a1bf2885103e9478249a9e4d43085eb164d376724ea3c4d0dd6bfe63e44ebcf11f1c59662740709d24eaeb79cf13bc8e4324af959280753989077a0f133ac08477cbad634887daf4fcef28e8f1d254fc1e02bf28ceca7aa53f5e73a3d2e551df31162647b79224bf375ac6d7a91cfa65103e3d8e77b4daf6fe242315dcd2c7a0787ca5f2fe944fa3b598bfa7f0c20fcc0ef939c9b2b9444a76022631aa3ca34afc0e70e021d848ae7c93a747be8475990a1def90397f3e48ce405af25a3d850d7f47a1d47d539ced423131c4b8f4d)
(pk 8 34 0xa22307f348911e25c89e7debbb131997e0fdd6a700fdf53d2e8277e7c8f7587d9f53c057e237c8824661ce45d3cb3954ebfd375e25bbebf620b0040735f9fe601c8cc524bb29b781e593081e18e5a59641e624a67d2753969af8a2cef430ecf8c284d35646b34d77dd8763377c624d0ac3f1760fd2b1be27c692862423287acd3bf8b2faa469a5650c79d64cb303f8b38e728661c1d955f21fd07a48f524a6fe4cf8f7c3e35925bbe3589e9b1989807233a80807724ec7670e4e07c0e1df582bf8e9a285dbcc23a79cf5e4f8b328b99374c51a0d4f2cc95af2857c07e3b7a248510e559235f81d16ef92cad2ed7876d369a5f4df32849555e351587df250a54d257716bde233b8c47)))))
(br 83
(pk 8 25 0x1ef3dece7c9e69cb2cfa76738b71da2c96750aa35257ebe1c50afc973e095ed563b47a735c35a8ed1d9c231f174233a8b72ca7649250da2071da45e69254ec278bac96d78ad49419631ba601c92d734baa7682a725b4dbe4175b4d79c3e285d5baef9e47a46738ae1859671ec30d5f1df039e24b9f1db7f2fbbfd69716688abc23860d9f945b893b6fbe448bd9a0e9b250eec62875e8b7a2b6533e8673b10d2f29fafc22a703942b79ce59699f8cc4eb4f2edef7597d4e33613169fc4d769acfb5e72f91e6c6f687a4776a78f4ba24d38eb58d9a3b01d9c11e68accd1ad7d1cd7b1698474b125454ed343e94338669fc433be2076bcf27898a9dd6a41ae76a3e4a6c650be31e08e793e2ce959f19e9d76616ba8a1a919c8cd5f2b3)
(pk 9 28 0x188662725b5e4ab2509ce62124d1ef6b494f30f8f5e4e7633999f67d7398d0a0ccf35ed21891e8f735e483ae13520a1797a6563e74c72b39c794e3407e8eb86cd3bcf8ceae30df19f9924574570d9a1c7e4c4e30da27d21f31ce4b6fa3ca5469e1c4e79ab30e6ce4b73857438f347b51ddf7f1890d53cef5d9c65988e272867609bd19a9d0c3de6947a05a5f29cfacb1bc87df4a0c36de3379c781126791213719f4273f32d4f8db94d63638bbfae672b1d9fcca1e524a394fc4e82ea020883c743e332771f4438826715177c9e84d7bd087798cc4fa9c1f1935ae7555d5e8c4f68e27cede6cf849cab2a0cd7867187179164ad9ca228a765476ffae02e6f954e2391e7b67d6613034987dba5993d63f9038073e834a24c3da6f0e6b9ec132e5167199f49f0cf440807dfbbe9143010399ce7ee200f452486c46721fd2b39a5538a24c7c2cb987d4425570ac0eee2bb3289baea407bebbf4405af3153accfa264b9bf1))))))
(br 169
(br 107
(br 152
(pk 7 21 0x19cc52e53f6c368f11fa74b7e4f189dd30b79b4da5552bce7536da436b30caaf59b654edd549dbf8bf11cc7b737f457904ed3ded394547f1cab5f59e307bce751744426ebff12ad744ab3b)
(br 141
(pk 7 24 0x2a88a0f27338992964b5f5a54d3dfa3a0e1f1476d9da11249660f1ecb21a97d2a0db20676c57451d0701cba4e13b3803fb7844e074b924662dcb2a0c34cae24b15e661a2134939f6bcb5a61921)
(br 218
(pk 8 32 0x3b7759d446194c9beebc25533ebfde6d90a8637ca8d359d2eb314ff79663b33b4f8c55a393415df79ffa3e997a33b89575bfda626b347665980f9f0218f228dbbfceaeb37c668c932d32cd9f2dc55f79662ad790f4ede28e3e4648c72afc8306e5c278a2ffd61180eeb37da8e72214b8bfded15db7a0a3e8e03a481927257cb7c2d6ba61da8f7e1272b781cf9096bfac31ae2ff043fcaab966f38758e6263e155510c73243e0f3b7f91192653b53daf2d339194f5bdce49db05d5a8f7f9bed7bacb2f7698aec33de12579e3aa8c6672a8e995362298618c6ab9ce746b4f965fc5779c4d0681c0d231f3995e658469466309927894083caadbb59a50d637a19f5803e9248d8d94ab1efe0ced93114f48433933aff8f5ce7601db64b1ea1)
(br 97
(pk 8 21 0x163f7aae61084df96412072fd7f39cd87c2ff852824a9077d1e4270874b43e4aabf6e22b9085d4ab95c1f2712bd3dad7824eacfd60e92a7673621fa23c99c3e5318d360f7591e2707b3ec450b286d44a2ea158c88e0f2d32f319842565c03985beb306cc2cf90895e48fe8b9b4c5af4673145084a9cca7b2ade65987da2b39a499cbd84b3e2a0708eb300e213e59d4366267510e96612bcb3b23)
(br 207
(br 224
(pk 8 20 0x1beedc95affaedcc2df6bcac4a55e1477a0d846dfdb21878f3fdb58473d9d8f7fa78de719a6c974b1e6d8f569e36bc9498df06f6cdb78cf2b5de5699a647ea1153116acc23f95e56bd4c7d5a8f6c8df07a844c95af13f30c84eef5ada4f92391eb5de57f80f58f47551d1ddbb99a76cb336da3859b2738434f3bdb6c427bf08c4eaf9a4fdd68f1263c7966862acfe314e93174f19d7e7109e4eb230d8f1d104babfd3b13a1b4a0f67)
(pk 9 24 0x8fc9e273491969717f8a82362db50e6519971084a855de7523f13fb8b69e275f281cf9447f22d65aeaeb61df8675508ef37e437a22817b487fe4c1675f849d0e9de9f89abca32670d80e73813a7f01db6edd573388f4cec038c86c95f2122776b4e89c4da71e5989d3aa1ac65afb71d6649b784bcb3b39b9c0f839851e2a425f8d9a566228643603eda1997e8ffdb2286cca8f76e7550b4c6d97110afeff3289ed3106b1bd10c0e672cce44e752cbe4faa1a2339a55727a51668634acf0bfc426fb5e31b3e0b22aae2ab1b4cca755139fda61517b4b353cf47b3b1ebc641d8749a46c27fc91d5d36cd224543ea1db2726c83e33d27b93a1b397f2d6988fd60cafc9c9d89bd0e1c7fb709aa6313dcb21b2854e3c1f14e3c66cf9be65fa0f9b24d012294f9b3294f8fc09b1f94cda65bd607928c7e8f48c84fa7a738f2c8c7b7153388daf2cc66eb863109f37bbfccaa21b1290a76630424e338892a1ba84286e59abf0119bb71d091c5af7e82c59d316918c61759410c7953e5eb08c7c0f36d4233094d9e7fca2ea43092c9422bcc1f7d11be5b24a9b3ab4cb2739e4424505de7a38498994c9ee7959e197))
(pk 8 21 0x1b7cce6a788859998f195e4ea2393098123db601599e7da010d88e790f188c918235080bd04e1b73028f992012988dce8803af62403bb73bcf22ba327a28eb188e751090c3c3658e3efcbf1d195ecbfbce2bcb590e1b7d3117b026dbd29827acbfa22b97e284c91d5054e55509eb3cb1c3e287e9f5e83679739725cb3479d43f324796211ca3afcf687efe5e8c72cef758b69ea119ac6f399db7fe01c0391cef14707b99b6a130f3b))))))
(br 125
(br 112
(pk 7 22 0xe5a387664ed2b588ae463292987c4b0883f48fb183f6693bd5fa3a191fa6c4b5a76e30d846ffbb02c0e0799a462abb01cbdaae4518cfb4186a767d8601d48a4abc943ef4bb2ec8c56b46161bfc0755cdf30dd9775494a47b8d751148e3182d4213af2ad64515d5bdb2cd2d152c80ff1)
(pk 9 31 0x9496addad672a0e0f1508f1ca44e9da6c043e718d37e9482e5c3118ca50c54c9c6ce26871b391c38e5d3b4fce50c86ce237a26f1efcbb0f8e31148ddb9c87dd6f46c7925dc6aa5f9e48d0e832fd0cebfe14d2e231afa62aa52ff4ec4d2bceb01a648ea958015253c77d3feed54e3758ac4dcf82aa48a718a66c4726de8cef2627deb14e98cffe227d09daf357b4d6baa5a67d42038d2a951d18d94bfc48b58c69b2c73b638a8d0ea1bad07394f4a4532e23f1a9404cdff8f12e3229f473dec44e1d7186bbb1592ebb508b5e8e3468ee3bffa231c91d362d6253b1065fc0ffacd1f5e7fdbc463170e5abb01c7d8fd7603b475ac41845235a1efacc84d7fa77361191c1611a86a832d371b5e6588e820b4d8f832f3434b5fe03917ebd76e4a66809be0f22849c682614df30a64c45978c2b0266b2c35fb57eb58c465c615891c65a346f81fe8c5a688e50aec16106653755fef21f1122988a25f28e25fc637b46d518cbb1c4280aeca111ddb92c783dbb0ca29c422319be025503a6dfebf2982c1e6af6201f472fc9b326b067649fb9d9a6693865659b5f1971883f238e1d55a6593c661c0711ca13db5828e1fcec32254e1))
(br 113
(br 67
(pk 8 28 0xc2eb4c9059258579ccb2ac115ea7d2e358a7aa04630739b29cc7c5539ce566a8e14518443459707e5b758cc244dfa7573010fb6d427ccd86cf2673e9d4ce596ca6cc4b682f90d8489d63c71d7b2112d842b29e582ceb21ad32391215f6d24afc5089c650dd5361d543446553aae1d7339c8b9f0e59a53ed96d448aa1f68b54e542a13fb59c9985638c7aa24df4325d94c3b6097386c123e04fd451150e88c743face51096399fdacda79d23ee38d7895e54dadaa386763e990ebac3619a733b1e3c75b5e35afcf19d4b64c4e79314ec36a2f1)
(pk 9 25 0x29c539a7a3e1437186cf7eafc428d1f0d5059558f3620b95bdb22775a3d571ec162a790d8487cb8885db142ce29788abccfa3253f31261490d96da637cdb73a72299d4209347674db6c75b873c4ef324535e5499b66de8edbe6b1badb3ef1cb270addbdd7e797c8a38bd1f3d78a1d3090a1d7a18abbcaa67788f11b3984b8d6aabc451cf0def44a77b871e129ed79e26bde87499778e37d6da72eb1aa9afbf3ebdd89ef446930b9e6cf924f1516396d573139f6c26bd186ca75084e6c97734d9d08b70119355ea797f2dbdd6338d6478d535f7e7da27d29c9b986c676dff2c8a14e67ccc264fa33b6455169aabf34aa61735230d53cc10d87cce0fa9fad6f82d32d9de6524a19143a2a610fba9498632499cf3e0f96cc90ca1bacce55f6be63c6bf987bc3e61f96c36b7bc43239d0db250afc4eb49228ed7ade629921b2dfcfe8244950d1032b2655f9dfa38a43c9773936a6481f47b1c4948e9ce19ed23279a0cd84ef7fa15430fb119bcf6c1332f2064449a18a989e4b6ce6d99da79f0f733ccdf13ac612d7b3e652289aa11ce39c4ed5e682db6bdd62dbcbc462d3a27d1bf79e5))
(br 101
(br 160
(pk 7 25 0x824ccadfda44da76da88ba0eb6cad418694f2303f6519bce473dd2cb4f79914edeec0f49058e4c9c638d632d83bd66711a09efd176f70922fd6db1046db326db15124acc31eb1eb154f15914c5d6fa21c8cfabf312601e882383b6312b98757d5)
(br 165
(pk 7 29 0x8cbf23aa9d8d66f8ccd347d8ef59d3acac4aef30a92250f07eec2332610df6834093b8f08c9849c63d11ca0dc64a118dfa09c4c665a7e84e304fd19672767ca7a21432937e71e7f1285846118c955ee9a7b555ebb13e611edcc4a90c833fb5de49235986ff3194b6531f2abd4f0e74d697715ac8e1a34f32b0459c1f023d9d9ceec678f0924d1)
(pk 9 26 0x1841d718a3b6c19b3f30c9c6358f864686b3388f440facb6c679fc1d314d623b9a925da4db2e879eff7176ced35e761309350709a919a9c63a91f0ac531f3207d17ac3461521a0fd175e7f0c59f3ebf00fe9a623428a3e1fac70d67ceb67719543fb634ed871e9f7139c9efeb699b6b7a59640fce24ecaeb5ecf92a89486f3127b8f79bc4edd5455325567272518ae333fd1846515b602fa1a590588fae957e541c0f52a2871e30ae59fc4eb39ca02a249175eeb37c4e5b24b0a3fbf3013a8687d2e074ca91e24769955cd7e248f6204d5719cd28c44181a69a8f1d32b45649256dfd0cb98477194938641f2912db73bb03a6713324b91c9233b10ced9b64e4ab30499c78a3ce48f445bc64b223b99c6fb7edb7a193e2533e3ef392d627ac893bc473d6d9b7ccce0f94b4c927ac26541e89ef3abe262276d0a57026d62787d85268c2e37b4d633acca252d3788438f6a21fc2ba88f785339e29749b6e6557a0223874e33129a0e1aded1c4f40ff6da623fd3389d392655788ceb304d104966a4123676e7)))
(br 83
(pk 8 23 0xc230b17930a180d52ac78069e2b0f9571cc7251b34d039558f36432db471588e1b2854f01d9c9bcf8055514c232b9d04b4f703a9e769c56d55d85285b0391475a794232ce3aeac7a767bdf98b3e34328f6bd76eb2d229ca1f13fc4e3035869ed91744efe367c8af8a180ef76a3aae83f3c403bb73f8e187cc54e5245320149598a4cea70cc3248bf2e3dba0a76f41f43750b2f2aab61acf8ce8a07c693b7a75b290d6b0b3ebf1381ceb8f003d6f2e3127e24cab86d0c26ce621f19de4f1194c915f1184caccab1e2bdb043aaf427a5b18077515a9e718690515f23a8f81e75674b8f498e76258ca168e23a0e7522a9e1f39c92cfa908eb320edd1)
(br 102
(pk 9 27 0xb26552a7c96f874da086be99bed67f5c50c8a29bac976cf136e3cc4171db312522fbdcd6609fda0414fe68ae915ef397db9b6ef01ded47ae286e71dab789f1c44f50ef7969cb2586dd64b677914d1feb3f9e98fc9a8e3d865925969710c3ae2ef171dfc8659b870dbdf8098bc8e75e8c297368d71759643411cd391e5da736dfc8be1d4d852937cb65903f59a7e07044b31672e1e29026d94a9c8ae6bf8f5b69e39ce4b6615d6b7ed87db2257888ccdd47f88e6319b7ed12d6df1a79889cf59c491a6b286a3d854e86bf388b8f3088ce6857d1dee4f89b7506b698d52a949be8f07844ced1d4e79316a391448d1d6459f90c69e73df0ebf3bccdf894f8e915b2039e89cb5ed093e2b8b8c7cb17bc4e591c6b649433374ce716d42758109dd75469b1122d9eb38cfb6431595524f12dc781fad0076fee4367374d25fde72afccd70e4909270b881cd5356b4cf125da61d096db9ca7508f15b1430f99cdef2d9c6b3f7)
(br 82
(pk 9 29 0x166196a107e38b4714286f71e5cb34b2d1d3fd21d14c535acf6f949dcfcb6cd1c40e69615ce12c8c9c54fe8c925fe1cc7e8c288c97bb3125a0fd7e1d490cb370e08ce7d2274d977a8e78964b61a63f1185db138696d366222a98f30bf25bcfaf8fbefc5a241481c2e91e78b872c8483d4efc2981d3b3c5054f4b98c1d69826d67391f87a0bad3b7df89c9f108c0e66ad16dd9f11209d31996e15d16ea7bf197e11b57fbc97bb3cb18cbd85d4a76ef175a766507d9f6e077d7ba9c94bb509cef90ba46eb3297b3c54d076c27ea6f89e25d16acc72f51deed31eea6a1292cc30c697cc72fa3d9c39e20f5d9d69b415da916c680f2eed915e8a70d194075a107a69e596cf8b1248e786bb0751462f7e966e31c3b3fafd6bf883db276ade31874ba5a3474939fdcd36c995f8c758936e50a9e790a58fcc34ca070f60401c8fe4497a0f7f1171e67b367c4470cf100e7a9db4729d4287ed34729c05c386847b27908fe4cabb5bcf588251412bf4b2dd5)
(pk 9 35 0x69a4bdda54d92ce33c7981fd22265871f5c134d77807edcf8df8e30f0749c3cab4681ffb4e9d84bbb231d7f4f1a78363cf4bf0eb31a0ba3127539d3b1ee713d5ac74bb233ae9e5a75849a1403aedf13bcf4b65ace12fbd5cab9a38911d39a6c47796b2dbf2513bc6a8aa6dc9ddf98a3d2e042d9e271119ca1f7c46fcb99fda1c5cc1e5a4b7b4e33289d1e02aa537c80e1def7f6e75bf1cf3b14ff3123d237d1b00be88ce33380eb33e989f4f65fd50958cfa462c8d966026708c0e0936e5b7912afdf13c9668f0fa9cba159668a1ebca76e68f865239c781d8ffa7291e750f893ead1cb0462a79b3b72733facc367337c07520f94914b320fc956761d0dbc4f44796fd2ccb60ea85f22729a6c599f7e2736fa1f6e2d7514bc43638de8b33b973350cb64b55cc4bb52bf00efb54aa240faae4e4b34dda1f314fb7c684ef3a788af436478e3344bfd09c27bb096691f33c5854d97b18f1c7b5b51e3c43cedce7284470c599e33b0d9e9cbac1b4a79db))))))))
(br 165
(br 89
(br 126
(br 158
(pk 6 16 0xf773270eb7f15c0b0bade2397e13ac82c47613fcb2476c17d247ebf11f4fe1391f93ba4e5f6c38724e7dfbbd1f1d30c73794bf09e11a47f6d)
(pk 9 35 0xcee65ecea8626b4724995367a17e9b79933c6f4661d7bbe25b2cd854db1c34a6a7a0e120df6783cc564905825ccb6599958e2dc92b797b3add865823f447a7b4f799531dcca793dfc731a670f8ce6dd29cd9ffa412893c268e59b997833bd69acd15d17324942b6a9c94ba3d4363be84942424117bc8e64cce86a0d6309b467530b9998486ff3508b6b696b6dcc16cf9d50d8e94ca2abb538ac25dd05d8a61cb4e416d2269a315b3e6fece651b399785b7a1b32a1848a8ca5e3e736966b3e2a5b0d99c1aea86bb58fe9cc662a2b33b1cba25537c40d8d212cf3a20b38cef44df4278ef8904b3bb0da9033bd8345f427bfa9c5b4ca5af5e4fa4212185e5ea48a0d9c4376092a0f2d12abd48ce276889d6dc7244ac3da2cdaf7285ccbc7d9780ffb883b9f7c82fd1d3a3c9877db48bd423ecd945d7a397cc13ed8dee0595924a25424a71a144ec346499f3ca6533e5fcc5ed4c2ff8df9cc83aabc4d399785e5673f90fbac2f795bc54fa9221a79661ec1758e734c3a831791c44fa135b2cc5997bed9a2141298d1c69c389bcc5b1b3eb38cdacea576f899))
(br 133
(pk 6 24 0x725ecdabb53924ed4e85f22dd18c512f24994d1c3d7a305adf0cf23d8cb843e0da514522dfcca7113e795b06fce0de38f46836646386cbfb7141fdf889232b3)
(br 175
(pk 8 23 0x2f470da3b3ef6a54d0850fd4e1a795fa123ca3a39c39657e1a265e6b908a397109b8cd72dc0226630aa857603e8a48cfe94a51ed2edd76718d8257531898e8fb73767676e4f4c937c9f93a3c2fc859f9beedcb3a3b48ead73da9d8d72690d1cebf58c7a768e729534bf5ace09dfb1c4f83f2fd9dc38a75f0ece51c2613750f60f137cbdb99d7c3a9c03d6b1b8d0cfa9dbb72fe619d4f7e5c46307c0b7f1931c6bda1329779ed2a292103d45c7f1)
(br 112
(br 160
(pk 4 11 0x1044f993da5635daaeaa8efb3943e5b)
(br 224
(pk 7 24 0xf8822ea73b49ccdd873b21fca338565d17b463ae7f27647fc7dcf8a1874e74798720ad78cd72a73488df1b4a0b7dd4347ad922d21b138430c9e2df048e3d6144f478049db40d4e99fdd8294475bcb4290dce8fd07009ea94c9614d2c3894dbbe51ce4f06b714783f938a84483069052a6c165b131686dd5f293b2389e2ddd948db845661074cecb61a27a7ec52530e614dbadb63)
(br 231
(pk 8 25 0x179c82d043a675bcf45584c51decefb150e934eccfba1276bff94341a3e19f99c42d2751e9d8c65fe458b633e51c48e274c2b43e2382d6f19b23a5664793ab639db2f730e248889ba8e74eda5f2b14e5631c4b61f5d816b311c795487304a7b9cabaf8e9011a7e8e21d30e739a7ec565d57bbe7d0cec4a3e41cce18ca5a1b58dcccf8689ba884bf8bd8e05760babddf282cce41725fc836332d8454b6f4cff42837f616a56b8e89d0eb9f43733958cca59ad1339d49638f09defbdc4f11d233b0f528356b09488efb247e287a774a7c4b04475bd85132dece9da3c26236d)
(pk 9 29 0x863eb65cbec922a74678e088e415986753d27d8f8c9ee937630367b4a290b29eb614b3b75224a298d87c090465751358c9f89b0aae94c47fa86fb39cb61e2cc1efa0f2b3f33bc653d9d4dd5b14b9cfac38f191d0c33eede521fd93246cecfad782c2a3cc39ced265b1c3c7dd1d9c94823e21158e1ca86c0f2f208845e16f377166ade7a78f3ea78a8acea51c1613b144f1ce3c6ea1ceeaa5f117fd2b5f2fd891365d498b61b0a64b49cc458e1f58dc63a8850d794794360b39cce7c7e87ca45408e6ce1311365d4873b1cfcad3f8b4843e2f35ca8a6c68f25128daf6133d7d088d0ce27d71316899db222a5fdf2a3da4758625b186582f8a91471946dc5b9072613028f0d92f3dd06f61ecd0b266e7c3cfb31a1c89be01f889d878d1b7088aa491e30fcc8f7e010792ba146dd85129086c61e764ee3c236d))))
(br 107
(pk 3 3 0x76e26cfccbf0f)
(br 105
(pk 9 30 0xdf26f5a394c264d0eb3f8a8794c99629f3b5cf2955ed1da69de9f0e5b0e8abe447f68525ed9fce2c29966fde84fa3e330bf13b3be6a78093a739a9d8e238ea13e623a9deac6992839f3996402117d0f2bec109fb7263ae3ac6339a0ea4dbf99a95325a5dbf36b8333c6fd99f42d4707f040464f61f47b8fccb6711992a9d0cfb433975b3f99675d3931ce7e3cd70b12809be5b294ed4ece8d8752613dd2f6f3a762cad8851517bcf8ed86321f7185b9de71dda830d711d659f52561921043aea71ec365b09bd15bc8a404ffcdea3cbd9335d2b0a695332c2616bb12a7636730203c22530111f9e39eeb62110726e3151e3330f285ba4549cccb0a71f9c52eb58d0cb44d5bdb4b3f92bce11674161b5dd3847a0c35dd548abcec710adebb32c66a711cacf6bce82f2e535c91bf67451cef1343ea0d6f199c3885760b1953895af8ff1)
(pk 8 32 0xe79b5eb756d199cc08ed07b0f30e9a326278ac6b24a4466b6a180a9d637e583df3323e273cce7635b63c0793820ca91b1943616a0ccb149087c55f241398ea3a5fdf67dd6dcef4339b4a188524acc473d8356d4e650491b34704caa7433abd0a8e3e0b6711b5bdf1435396633020cf3eb03ca94f9f2086c1b0232a43b59fd665b3657ecf9dea71a7a2ac29300966162cc3db3f99150f8644deaf421c4cd6d0d832079c417e6eb2d808d3986f3f9d01e2386d4e1f35d4e74b78e39df8cc04658e650d6b7f40deb908bb2a0258c6df63d29c600566659a3069900d8c66b68b30b32a08663e1e96cf63694d7faf979)))))))
(br 125
(br 103
(pk 8 23 0x2d08ddb90a5267c8cd6fdda5f9471daa142dedcabc6e91efe1185c76e962ada19fd7527917f59ba6ebad45a455eed479e6c60217af5d8479230852af3abb41b3c8d0ef3a252958d6d0f1a7addb9c66a252f516feb1ada2305e1882750fa55f8758e299b1d983ce332c0944a2268e3c22f3c83dda86256ffd31462eba0a505df2edca246512f0d7d079d71edfc04e32a5062a3ca3186b3494df33990a88627af2a7f6f5acbf93a2f76ed2d4d2af05d373b)
(pk 9 25 0x1ab7b3ebf1ed3f0af45def93e476284a383b719db88849ba1253f11c70cce2fc1a250ea850fb48c943da55075c710da21928e118f846f2328ca32a130eb92bdb9fc38cadd9db8c9d4b70e22dca1523e3aea14e1d0d48a389ac72511be86848bcf271b39f1067750ec5758afe325d763995854871edcc6b4360855acfbe22a23135a38ba2f2842c28e0f0acd8223bcad942ae333aec28ec2d34571189a52a25ad1fe2150cfdb8faef5c363e212579f34be250b8a513517b482efa67d9c479a4e02e4a671a7d08aeb78abc363ef6ff2b68b723813e7437c453e5b8cbe22b0967d0e0a0e7519cef5219fa0d653eb0b3e38996ec6bd532a1b0b3e521638c163254430fda824d464a5f5a3875422a99142d4ce52462a9bab5b3ef7d71dad4e328468d4a94be91c23091b0a167c8c1911cbd91844686c636b90c48097f58658e65610ce64bc365090c6448ce6b0cb7e67192a1ad9f3b72967d1c0686f77b7238edca7959b1ac55e5341e763dd2f5894ce2f0216ebf1343427e2017c56f6399df635a764eca88e1344326508e3ca5e677586fd8f))
(br 107
(br 124
(pk 8 19 0x3385449cc63864a15650bd86a5013cf3b15d6bb1857f9128d98e29b387f5ac222a1d4ecaa3744514ab316373199cc98a88ecfd63943056ce262999174470c736f3f363924f76cdb2cce75fa833d67df22aa29927bcf5475d8e1bf44aa2db33b9b36a6e0e1ce7a4ee8aabce3375c32fcc6db13be4361a39dd66425db59fd833f633e1557d32d193b656b86ac61948dad077361bf4eded3d12d8dae1bba347d67df9096c6346ce2433b46b18d9d632eea76b1b4b5c35ca3384b740887544d18c046413f4f53665a0c4a57b7)
(br 166
(pk 8 23 0x6fe0d8113150b369a6fb94332386b4741c72bc8342ccf8db38efc268ed4262a3efa0a8d035d1b5d7311d6f088a9559c274a6c8c5c4d43e1b32bea6c47ba862badaf95225941de7551987df4d4a7c6dae68e24598498dde339d98b8fc990659d8a23bcee6aa2533610d7f0e356d139b3361edc2649867e9a683349688ed8691f11c35df7d136743e869f3a37d352499233e8dca3ccd9bffb9a4a8cd076b80bd)
(pk 9 27 0x8e88c83c4cce7c79869716d80344374736d660b19dee2eac6631f8de472b18908c2351f787d9b5f12898c1651db08c22aa342518c72edf3347232fc49de646d8c60fa3ed0c63db3e65513bc05ed05b5d661ab6c8c50d106fd6b9c9cfe22e2dbe6e58967e778c673b0ad77b4c96f0d37c92d76a3b3e3d82d22b307406a8dbfa1e7d5be763bc2e3c3b51e19b6249d87b350591e6d36d63f9d27d51375288c4cd60e0d06ad37c1eaa26d72f611fbcb35ac4912f3846e9191cb18ef123470f19dfb36be53519c9837f63382d077ddb39924166a1bf119d6513339180d3e5c7e6463307824e5f20e9193b2bea9a3b6c4e919339848103cab3b3518db6230f93b21e88257ef38448b9edb5d367d0acc599226707fe48dae58c48d6a83cfa5a917cb90d676340bfb1874ec7bcec488ff28db320219bf5137cca1a0b6bfc49d85c449c013cb48ca52ffe9e732b354455e1f12957d0d8e8edd2b95acf7074acd82b46763df5436c741c4f27621d85076387caa93db9a97119db36c98aa1d650f97b7d9a954682b54b59d3dde56f3e37b66c6fe6985259f129e49b1f32bda161aa1df932acec1b44491b28e391bd)))
(br 95
(br 82
(br 126
(pk 8 25 0x19d577cf4b30b5cbd3ba78c667b4db2cfee1536413d3c63a7b41c1a4e77ded723587c4d8e39524d94f471494d8eb7994c2ad130e87c870caf4cb3541d9b4923582d04a5e4653d5bcbb314f635b1c6654d3f110e0d1d13b4724a0edb250f8a6f8accf2766177b6bf0d535514cb7464a0e83ccf8b9aa96676be9e96e695504e1da38a954922af46b6d8ccbb1c3956a0b835f44fa7b9936bb328176af6be8f9cc99554fe417fdfc3ab7a6c55d61b54943ef8a9ec71329966e652795b)
(pk 9 27 0x7523f98025ad218fe6ab1d3b3cb09e8e8f1cf6e3b13f731d9ccecc43bad484c7c167314716e68d6d6687c668f6152892ef219ef54aab65572edc35e94e1a331ad04f4043ef6b8ce633f9c63a0e9970af91dfd3e937ae0b195e9c6cd55790418b68f9b759c6c7aa0ef99de38de59482ca8f5d6520b41696a0f7cce355f89df41335b4b4c652c2a7e721a8f249ccb70a799aaf7c86dfbe90f1c86ef0c6c7f8853aef8bea83353bcd61aca85443bb707ebb758b741d0c51df21f25cfe29c6bfaaa0def9f60e7dd1c2a4d8e7961321ddb9d7f286342b8cd7430d4d92925f1f690c05f555e448263a2abb0d2fec7106edc68524a09482d853c9c82d54ffef5b51e0b7c45ba5357d3bcd9f6acc53166561af941d26cd6ea092bada69cb63a6c43be4a7ca6267c7acbe1ce239568a676677d946572c71390ddf9d97755344a3c3a9a7610e4c56bb70e2d7dbbaf341f13f93ae0f33ade4166ebddb))
(br 102
(pk 9 36 0x82fa493283923e667538db846922aaa39ca4ed665bd810446b74ea4e1ed55f84a1be22a1f53e232cdce6c30e9111b34ea020b939e36e8e9a6875eecd4a38eda0b3671b7328ab75ca9c3e1d04456190ce5aebffa19c4747077db9e4ea43152cd043ea73286919ee24956873be1ce66537c63f69e88b3fbbe124a3d791b753be3b66d9940585387158cfae531f1bdc67aa7924966dd26c09b61da5151a73347034e3e31275022838a94d36cea466da7cce464105a9cca75395b64bbf8637b482f948ada1d3daa6ce36e5b37131acc7b615073e2a7d07437783a0459bc9f25b8cedf06b282c562cdae6529a93994a835b4e33a9de8635e8e0ecd9569c5267230914c59f3328e8e9f6c7199cae9a1e5d19483b29653677f669c6f4f6b4709291f03a33a9b5c9a1f11a094fdeb19ce43943aa7cd3b39c9dfd1a3730f04ecf5472a8f8e14ee7994bae6c0efd2cf5c0754c5372b3a6cf56cf89a30e9667a921c4a61d84b6d7ed1d36a73d554a6d92a6d945271958f)
(br 92
(pk 8 25 0x73551c5af75afa2e9bf22f8bec248c34632f639849ebe5ae71ad1f2488823363d02dd4ec6732ce327554737c231f41c16d7329ca3da6c1e027daa31b749c111de43876d76682d5536f94b6a409fa388ba59b6dae4e99421c8c0ea9aa382c732ccdf67f9136cdd598ea34f777be2465ec6301671c6e6545994cd816718c754f4b7765520b38f635ada537d6db53346c18c795ba33ebbcea70d328abe532cbd9ce6d0c9d5521d51cf7b77d04a98f)
(br 97
(pk 9 25 0x5a7d12d471685b4b4709cc6cd0e3752fe3a389e5b35d1a6cef39c17765f977cc1671bb72d80b38170968e1f4df7cfa55bb6a7d230476c7dd203e1d6f34a0abea841919ee959a677a730f8f7115a5b28457da12ee83c05766826779cd43e36efb7d2d792fc3b6dd3c24bdaf8d53a942796d1c163a91b342c8ecf6876b63d232ad8c256f5b52883f13e26dd9c5431bce9b1512918b216d4023e5bd9a25bb199e1cd3564f7318af3056ab987dc63bff13b4f4ca829b5b5bf8c6edc68508a9fb633fb5335c7f7ac077da7946ddaea782ce32db9b34f759095f9ce363388c51c1ebb0e2230b06c7c3b1e1d3bdb36fe9f5c63bcaacc0ceb196efd0ee82eb6bceeb3a14a76fcc33d524997da257a739d8a894083b598cc3428cae65bf697e13ee76f3b26ca9c417b18fb70fdb7d8f)
(pk 8 26 0x2766a5339c63aadd07bce82398c62acea7ddba19954957e4520f796b683288a94d9246b79da54fbe282e61998c745b4e291f0cca5299fce6f2c3bf4e6156732d3b5b5f2334125357d598ce59bc8d7470d8a50df10a4c7cc134e6a652cc36793b71f14bcb32ce70724936418366a65d1caa3a1ef4fb48ece541d36790417d8e9dfa69d5663334db6b386624e7765b409cc7cab4e2496636943bc7bf6a1b477cfdeb3b7e6ceeb538db8f6491df55f1329661b0132c76fd134e1c52950c3a4d99c7949233bc39f967d3dadef8df894733cabb1eccb19867544eedd3b0112fc59cbf4931907557d4dfc8cfa3c78aa3a1f412cce6041d1b3c82e293f9343e257ff4edc9209fb76e3)))))
(br 83
(br 103
(pk 9 23 0x959d4152ebd70cc8c9d58ea9af7620caabbf9123543c4a107a68ecd71a1444bf9b0abc9bd79d8712d6683d7f418aa5b267b6188d4e6ace16cba4a6bb60e9286726463e0e21f4a0411e6a1a836b876db33e38927b73e360d813ca3d5157bdacd3b5d61150876db096ad3855d6c2dbedc9b268385b4ed76658c67c6bf6908b14fcb53b36ab3b1c681bdb86f9270bce3599d365b089197c3eb994c3df03bed7bbded72d431ac9955ae1aef9d196db62bca44fade47513d22f9334466fb3e629b6b8df0f7e5bc23bf725520b9d215863381ec7d701bee56fe5b706f7c55bf339075d9ab428b88bf237696e0d741994b5ae5d16f25751ecd43e52044a410dd5291f1b39a43c1d73d8c72151183886912e8850d86b6c49f7159d833a0c556d7ca45071317ff70f928546add1)
(pk 9 28 0xa59f41ca995a3adaf96387cf20ea27b3e82544689c633994f29138dbfa9f4db3eb34ec975cf7b519cb711c4a2324a6d0767db6a2671a15515086c389e58c60a4ab35568e7d854eedc34ca508a123069472dbe20d492aed83ee335d666bb0b50ab496df14ec4671b6c359c7c408696f761533aa9e4464c9b3dc67ca856c7222cfbcca5bc77ae76e519dacc0eccfdbb3e470a84d9c8db61db22d7d1c9d99f72edc63539e43e1b0158ca5421da46670b9221cbde44a96661c27eeba811670f89a9ddb9e4e30eced0d6d88c3659ad19fe24e69a5ede741da466131f10c6369ace7941ce3152cf5cd76a554906a9e91d37d6d13431775c63167226579c6604ffae3e1ae36abe2f38d6cf8f63377c5d2cc0a0ebb1506a49aa519d0495a8eefbde3559177471aeaa2cd2964769115b3a366b8ceb46353b472ccd436a409c8ed702916fe6a155384c26733a4d769b06d50d84d248c230da84068e211aaa169dbeb))
(br 123
(pk 7 19 0x20e821f1d08aec273b33a6b8226b0773a8227e89d9d50c7b0efd1302d34d7493ac8e69af41ac2d7e626936bda7591c926bbd1329dd5a6a831d48d51bece53dae915061f0d33e390cceb335)
(br 121
(pk 5 18 0xd71d8e20fc115ed84d2a4d53647d11191c05059d1596bdabb)
(br 103
(pk 8 24 0xd348cf683bce1069ea8ec5bd91b576e331a6918f843b5d066c1d1196c1776e33a0c2a9185479b2d8cf09241741c7b7daec446a4debe3955af3b06583f4696dd853dc743e49023558e7c64b7662c1d6b20fd96d3ba21374e5a7cb282e5baa284ecdd64daec8335198d6c70f812ac79ed346f755137558eedf08788265a20268c57924666fb3a9d9f23b53a3dd6538e83c97e89544a27970782a707ba14579c82e8f7d6741f4aedd6375eb8e46b63a9c1e2253d507ba33b2a90669a3d9180a91769da0f307a9d1eee202fa3991929d4754dbf35e8aec0fceb494e0420e76617b8d5289579f447d6838d)
(pk 9 23 0x33eb4c575c7ada330f9bedfc41a6f5d1ece53106a27687cea230ea32466f96fe711d6f38ad8537efaa0979629020f4da707e1a12292bd70ea6c468c92490aa2db8c2d4d16a9a3defae330f853a23446dfd3b675d61a169d420923da4ce90a69b7a9e02516950b7fd72ec8ca25086a4fd085694649243eeb6fe237be8333ef733f845a5253e3c41985f267a220e1e4eea898891f8a291f13bc24281c645ecc3b4daa938a24ed75c27235fa11426a9169a51c67d4e2a394e22aa1f17798dba7619e742610754a73361494d35a38f096a88c681f336f89b19f5f986811bed76a298cd0769045a33ded5f2f89be231d46a76c287cb26ce1fa2e1cc506b20ca68383ac55170eb7eb88cfc61fa0cf78e2bf42d354e6a231473df4195df8249193bb72d84e237d15bb88cd043e50f5857ef03c83cdc7928eb7507b4bb729a0ef39c8bdc7928cc3ece0d1eda719fe83c3aedd6fd728456230fe7476e4e1389918e54101eb3ac1f1e13957ad1e342723dd682ce39a2bf9b30b4a50854787e5b5d63be63391fdb87613919c96c23eb5247)))))))))
(br 107
(pk 0 0 0x0)
(br 112
(br 158
(pk 7 26 0x1e27bc787b0c3623b4c35f46dd73b6d6c3c963f9bb631e2548f78c3b55cc380d85743f6db9d571e8cf7bbece2dc73227bf37c43b5b0e511beadbee0e17f7339557c43b7bcb2b7abcfb841b73598ff7392c931e2a9d072dd417dbd30ebb5ada6f8b9adada450d488acf16b92ede33696bc4e21)
(pk 9 39 0x3e42c47e8e6105954648ecc6a2fe017bc1ee70fb126ade7cac91c23b8c0376034d35e216331e522a832aa11424785876b797ce3d300854e7e50c465092823b61f350ec2a5d07f303ae71c957a0a7544526232a524a5f17c3c5f827cbd0aa3e0e9253c73be454ce1533c781dd07ae769a0878f102cdf3ea08794bd15509c63c46662f91424c8a2a2b6736cf97a7cacaf97638fee3c4e943ba6d8fff8fb0446aa7a3d3aff87667e3c6c089ae022bfae661d38769a35a9f29958bea5366589b3af7b6efd9cdf17433afb75a68394a28fabf1e15e60749be815518c947780878b5cf09cc68075f57f48874d9f7545f2eb387385158c6a42a35842a946bce5a7a5e1c2bcc67658573a0f19dd8bedb18def138bad1c3a335db99cc3c5704c2d46763b751922a3b318c3e7db1617bc65c10155c2699a6cd44ffcfad77184515c26ec79a57c1a8f70e269a608a6d66b94a52a86ad6c2facfe1f658561faaef69ae04e314afd058e31b751ecfaae6583c9555f43bf5c680b4d68557fd5065a1fff2112a48953d9bf1))
(br 95
(br 187
(pk 0 0 0x0)
(br 171
(br 152
(pk 7 24 0x357b35f14347e61dc9ceb6b7f30ed35a63baa3583b286d627ee72ba1c56473b8c591f1d71f9aa3d291e339703bf913411aac942f27c9ce0ba87488ccdf22bde50a5c79861f1bfcede0acb9d6717c4961dec87cb39e4ca5f26c26ab3107e4335083b738d68f4b87ffc4b39d1f3b0f3a5cac95cec7334763589a907bef2eb7be5419ca1ac7351b)
(pk 9 27 0x68458f878661f721ff88b9a1b3ff1c2ffed437190cc7f76f83b2c9f57f0d6717f4338ccefb06931c78eff28e550dadeb6869bff4621dbe7655228508ad9c9c3fad924734c536434a337e919225b8f7fadf55c7cbdd1e8d0b3ba3b05b8ed6f298ad22f78e22783bdd7ba9e62fb2cfe4ff2937f1c6f97c6d3a0691a5c3e86c72a3e6a9e4053b39d0ccdedcdf339294b51222af62ad61f017fbe9e4a4839a4537de8d66763aded5e598aeec22d53dc639a22a53091bc83b7198aa62f922f59c7fb5f787113deee667d34768f96ea875adee6ae63b16fed2c966340dd93c389e1d53d6b3b56d2c9edf9b78aa59f97f9c654671adf56b62b4cd52e1f1c99b7caa7b476598b7668d82ce1555b5f6f30c7fac9715b58ad35ac5543d608d643b7f1ada3363be9c6ff0ffc40fc8a960ecf9550764a22a84cfef761c58e96152628618dd62876ce72c7b397076c7f92d6a1fb2ecbb6ea2e69f53b0e9424a7ca7eb79c92a449d7d9559dcf79472218b322b7cb8e2e73963c3b77dc674a66fcfbc2fb3bdec7669eef7b365fe231d9c97d34aafa4bf8942b79589615f97368e9709b31aac768e7c62ddef77d2ff16728468d31a36338f))
(br 124
(pk 8 26 0x15732a8d1a5943719f514fb4e5f41de71bae7850779cbe1e9b7dbace6f75318c9fc2f9cdf9c6dfdd63193f9329c376c5906b9afed687db9ccedc4dce2115171d74be93f9342fb8c08864b506a70d5ac1e5edbaf3bb7151a14bee3d712ca771fb4377475d97baad76d89a8602f3b3985f476fcda3357ad7571c1ac2661d6e1e3f0cf57a50aa4f5d9963a676d8ae5072e4fd7c26c1d36f38cdf6ebff)
(pk 9 27 0x36749f51f91e138715dbafb6aedd3626936bb6bb99f2c7661d15df63e399ae08f9604d70db7835761e14c1fcd285309e5d047b4315df6c7fab7b0d7184e42398d5f1330a5c4cf967ddd8f29aff80d70edd068b75bc2759278b29d56dc1a573e9363f411ca7a37d89d53e92c4bc22b16eee272d22691711fcdb70edfc3b69fbbde2f934ef1df0c3f3e89fa9ce3259afd3e92d88ae73db6ce903f97fdc961f4176e778763425876456d9c62bba6de673fd8ef76da0bedd871a9cd437eeb8c4984fb8bdf6b5b4188dfb414fd846b53edb2f87cbf6d8a97c8c62c3f41b6f0783b2b89ffd90e39ac88e5cedcc79731cae029676e63cb9ec23d7331d0bb73e366d1315d3edb2b68ae899f1fcadfd0ce56b36daaf35c9e7be921c8bde6b8e1c6bdeb589914bf6f3b7972aac895f44cd65523f1a424309f3f6855f66a92b746820c6c7feedb7b45d1510a44b2452f89a35bce86fad767398976d3602621f2ae8e456a253389d36f94c3552e3589a210f899187b26c99a9f47c4397d2e67ffeb))))
(br 189
(pk 8 28 0x37f06de17a6763b77e48acda30a4e830b7557ff868048e13ab7fc8ba4908bfd8446719668f0794858464111fc94b08f8ff5bcddcd3b4e31c5cfe4dff4d2a8d7871fe5b83f7d199d6f7db3692c347b8e23b9cf91cee62ebfe3d9b4f39aa9ea7e11d256fd7873ff50638adeedfe5a68682cf9239577f257895434e366a0b5e78a9e555bffde43fde41b6f3c765bf9674cd34351e6eb64eb7a7e37c99cd4b2045d731b1a39bf8e375a3ca9e1f5ccb198049667199f96d7674a58b6cd7e6cf8a4c6a755316bdf295119964a6716e5231d1c66108118cba6bb5185ccba71ff8d7fa9b35d49288d6f7ca7870ccd5559d9d34d39551fbf8a463506d34cb16fd1987873b8c6dd91eff26130d7588ca46369a826ad74912a782d9bf123c157bba5fdef6bb49e2a71388676bf)
(br 193
(pk 8 28 0x1cdfe23c158fb5bfd4247ff21f3759c50a3df5b26659ed9ccb7134738f239b6c2c42863cc505cc921f4ad304aa12a461773b5087e7fbc86c3fd43b653c1adb3ca84fb5e55db4c9435ce7108c6c38ec9cb433fd64e6d3751c11b6d42d47396599d8a1730dc788a2a057c7cc1252ccd5bf8a94bfc5b92522d30b7d97882763bdc7c63d202dfd419ff1ef6afcc267552518f99a8cef69aa3f4d0d3496b8cbb153d802113119b0952932c94cecf9be73f69f96319143c2d2a450adda0e6a639d0ecce361210541fcc98544c56cfb4d18c94348a922407187e101229567d9d108c66962496fe6a242ed6b9e17f966494d9a9887e0f9199c9a7882d9bf10d7fb4c5361f3f2d7e3188bf5480929962926331489b5ebfe67d1a6a49d7)
(br 126
(pk 8 30 0x33845592a0bf8bbe86652ecb754344c50b52cc677929f9ae61b3d19c33792288e862a166f8acc5a68382a1f228599d42fa669e5ab1c1359f0b52e6136ec36f8ad88453ae59efe7c94286452cc4ed252a73382dae6b908d734ba35ca99682db4363868cd56fc794315a0ebb1ef315538e66ea0bd1582c472650b39cd665a2769109a5075c2bbf0daf8d797df15b293c98f04f8e759a66bd5386dae275fb4a4814a8522598fcb3f753a1b48844f3b)
(br 182
(pk 8 25 0x3ce8e6a71b4dcc47bae4618e6be920dbb02de9cd05e24793aef9e273672a1ee6ebc0b3c8b2dd155d966d3732fe8f75afefe21f30afb83f33b34fb1e7950854f2d901059cd4273bbf6f11482a46a95f5b636290e7358fb35a08f49fd1436b5da7450dbc3d1c79c3b5e6bcb2173dedaeb16d50bc4c70d67bf46c1d136dbc8cdbbfe06bfc8ad7130e7fa54bee33ff1c925fa19d1aedbf84c0bef33ff5e36c3cac21229ce31a6c2295622ff3437f80a91cdfe1b84cc0f10a52d9666a7377bfc4d7eb22fe7cbbdb3eb9c26630579d3813fec413baa78ff3b56d265b0c33d1c15d7213c4b3350d6705bbecdf89ba275bbee295fce32cd4e291b3763cf1696b8844f3b)
(br 141
(pk 8 30 0x19cd2ab89f3413e315d012917efc5b9ee631bfd5778ce8a7bb118e2b2a45131f05f590fa0951345014d98b9a90f42fe367cbfa73f2da39963318f5ce64507e26a9d418cc636d9d0c31f404666be743ecf8874fcf0e7c6dfd048af9564e7dba18b355c63e8fb519df6861d0135035ad4319b3bde638f7cc452bc8754e6e31c61ff5baeb30a91687c26af9a9149ff8e6a7bf614cb413e3697d3bda68c43efad1dc636e026a671a2ab106e8e47e3b5cfa0471915d631965af0cbe7d1f34718d047b31f34602fac767148a87c06ae2d0d4a43f68fa11588daaa7250f8c6189a591acb4bed7658c2c4569b37cb25a3197ca4ce1fff210e62b2a61ff0f6b9aa48905bbecd)
(pk 9 26 0x1d6ab8a115866fbe483ba6efbc2a7b98705d1fb1618b77ca76f10b24d5762b4c45ddcd0aa1e10f9285f7ddba91671ee6b0b9c26d4a363c9cd0c556379c5f7576e0247a51eee9c647fd1ebcb38fa4dba02f3b9cb30cc6d85ca4ec6f9e932f8a1142dd3c51e4cca2a599c69186c249396cd0fc3dcd256a11ee51f7f47bcc994d3b76e7b8d88b04728588b54b30dfff0d966d4766a9e0b0fcfa4523976239425494d59c938e2c93b3de86824d761c71cf7a79ff9f1e75e1649e693b238f5142b6a5d95670e22a05866c1b3cad6fa5983f73248716a2a347c9ce5f23aabeb1d1e2e9876ebdece7a7de6d35767c95f73767672d6f3e8dd7a7141158673ff24b103af91042c93ee75e10addd50ac79543cc294e6ab9d0f9ce04eee95245cd5357bd6f9d8a0d429d99e18f75da846b19a0e1ffa75bc91fee62452519a9eb78adb25908a0baea9a99df21f3c9743167410d5f01167079e58e8fdff3423accd7b34c7911eb5fee62fb3adafbb098f86726f239c576f1efbc7913a4d4f7bd8eb79643fba1424d769109959257c5af7585d6b7a1b5efb199263cbb4166d7dfcff93b1bdb))))))))))))))
(br 146
(br 125
(br 151
(br 165
(pk 7 23 0x2d3471a79fa0b3567cbe5fcef3955f49a46d7614d4c58ee4e692306e3d362911b5d761b38c1efa1d7a1189dd754119a87c9dbfaae55c7583759851ebb2d4588e0f2fbb9574a0efe8f26a12e9bae157183db5faea9a5177e8f13ee0575d486c4b544ad453f4a6e7)
(br 169
(pk 7 27 0xe53f26d46823c4a3388449b7a3eeb32c7b1154aec146360fd0d7652839e988528b865fe872bb1edaf5fbde369428c9dd60bbc9f47629c6c9b6113c5c7c961118c8bbc8abc6fd38f6eb6992467fd9f2547936a4c44877415e54fdf47b1b45c7732bf5bd84f14d9894273a98a0d4c6b2a2530bd2314c69f4736b0c75795118366dfe4a26d5)
(pk 9 30 0xff11f0dff7e43c194c329432fffa71b9c87543462ee15c6c5fc32728c977d39c962a7adfda53b6e9f61a0b1d76430f1d695e53672aa21bd1515c965b7e0b88f9727f7156196b653b07b7437571a7d7af0cefd7b9d1bbe490db4d1e114edbfafdb24b2ca189c8e9b1d8f48c6b92ef160dce82fa4a776bdd61a1d89c46d49775b8dfe0bfd13bd238fac44df3e93b3e96dcbe2347877e3fea9195e56bce4c3360bf7196fd2f7851e1f4d9528c2775d51dc4f8d851d7e8f37d552e7386cbe51e38621d2a1a51badafd723d8ec25f28d29d64ef0b51898ed4825f612849207e38a7defeb3683ebd8d5a43634454dade1db09a9e57e94ff18cea8f295397d9b4bd8762392c94c4362e2fc7cb5851e0f2f8f64b2292eb83e2b4edf41e1a296254758454ffd078d65a51bfcebc1b1cc7450db5cbee3129d65475888dabee7d09f6a61dba1dbbe4b5f9ced33e9f54f9cc1553560f483faf0ae7c51a52ac79f57c20c0ba6cc47cd35dec18acd4e31ed57fe189)))
(br 159
(pk 9 27 0x2d66a591a97f18ad5da11c32198a641f2e23e19ecd3f5fc7e209f5db4fa1cc87d43a3f0794bea3d7123df7be0faa8bc3afa8fc1ea1c769195c05c50a3ed41e769d4830fdc36dc7d2e2bb57dd92870fa18aefb659f4436ace0f91996efe93ee9e68fa234be6a6d170d8b75bcc39dd7ed36c8edf9270bf34dccd917355436fa2af75af88f794b4cc9efbf0cec84532ee3cb2c32531e1b2fea8a58e65aa87c3647165ac8e3fdb32e5911cce2350ef89876ba189cbec1cecfaca6c8ce776a6511faccd3ab65e72f631b4cd5d6c2f92d09ccef91acd5e86d55c61935cab3eb7a2eefa19a51ecd723ec3390f3dc67645ae19ec7d6383d9f1518cbe8b99e186dc67bbb82ba44933167b83da57ed90bcaa2daf60cbe67394d97b18dae750ab5dfebf459ca90d9acec3bb9f889057d92d458a5166438c30eed7062a19f8b5e3bbad17ee2ce74336f25f5ccdc71cb284a5)
(br 87
(pk 8 26 0x33a2ea4e332c651d0d8bc12f2c20f13c47e97589e1abbaa157c4ca1b3b5833247906691a48ece2dc8ff78a64f3af6576c2d1c418eccd099b07d543b4d97cf584a7148f096c98a474a12ccb9c33aa86c5ecfbe5b24766a6ceb8f08ee718df611c8f2af874f0395762339189b19c5f8e1a753533f0584861e1b1aa6c7c52f43265610eb3e61db2c2bdd5709414a076bcf1bf1830687c76bf7c50d84ab1e29257bbdacf868ad8a542b36612f1a548c86b3e15aa1b1215718943b7936dc95e81c46b44d8493754e37d81c1e6a1b6bd4382e622355e7697)
(br 182
(pk 8 33 0x14fbf6f84be220c51ce35d83ef58a195f0cb0ec183e3b22d681b8b3c4945ea6459e2756e87ca59f5d97d9cef77dee45bdfac71b15a67796876efbddd64e23cf129b15b2f88a848a39934db24b60c3b29bbddf9de5f1396bbef77381faac53f7969c6750fbdfec6106e3c3e2abb3d27ffe69bc99ce33277bbfed6bc0f8ed5207d3dd6d32f8685f1eef9c6647bf4d4f77d7e713ab7452ced7e691e1d6e313efeccb296dcf96f7a6daf293389f88a87cf4be789e618f27ac2b57a9f47afc6147992915deea7d6f6a0cf115e77ff0db903ee43a490d4791679fa531530b8c461b292b04ffefbca115794c350708c841bd090edbac197c4f3b23c8e6535)
(br 165
(br 175
(pk 7 27 0x7b18cbdfbb751e9b0d8d6113e6729250faac1ad46aab7c4cb3e17c3fd2dfd577dad6c189e273bc920f47beaaf1ce33387cd4953654c207ff555d6ab19250fa6cbc55271d43ca6766909dc6722f58cf78b9253b0d8e5f18f3496ecbe5bf3e867faaa7911e918cea1f34a93575c3)
(pk 9 26 0x176b59a27c225f6feb5bad1e9f99a195b830e8b7e2b38671acdef96f074e49f07edea51e792faad68471b66984bcd4b7b385e23efe907677c8ec25ae3c4ee71bfa3d3b139497d561b616691c7399357c4b70b7436697b4782c37a3836aa507f441a6dbfb65a38b5dc5e6a77b6734f7cf8c272dd9a4aed1aaa94a846708ea4a7a84be2a8d19b7a3c0fdb30aaa8857c764faed15955c655f7c0bd1d3b1946cd4e20d8771d86c5f55242f38d0576752fa3d8308ea5f4a7b38f3a39f7f10d855253b35f70b791e3b09e41efa1a194af404e46552df16699f7a1523a9e60e3ccd4a11dee4b07f1655c23e0dce11957e27122e239dacf9e9ce775a7daec4e9b12dce45c9f6537f339ba46aa1135863381eeec33b0c994c75d8c950f93fab34b53ee8e7923c6cce61863bf78b42341c2088d0583b6a610d1f079f5e46aa120e7c45c46a84e0d6b360fa6cbc2f4a1b1e4c30c865e6a1b0d67c922af89c6f46a18d57351a7717b385e1a2a52251d999d3b2979cc86632423d58a7e85464c3b1f09ef194de8e18cac2a1e297a67c6c4dd5498fbf))
(br 109
(pk 0 0 0x0)
(br 81
(pk 0 0 0x0)
(br 158
(pk 5 14 0x187dc49a47676826fc0bfd84f23841bd30e7be1aaedd60cbe27)
(pk 9 28 0xefde5f87c4e2797e1f18bcfdb14c83bd30c4f264ea728adaf34ce227cd0354dc98a13dd9181de98d8623b3c56f62a509ced3536271c4cebf5bd49f65294322fd2e3cb7dadaf397b8e74c5ec6c576c891efc70f8646bd1a6eeb589cb3d63d47b3432d3a53559f0f8f4aa6c32f21909fa5dba827fc7695655af1dad31c8f25698c4e70e8349c95ee241a542b4e32f4a2e82a7d6f7cad7bdda61113f427ec835e2bb75d52ed68963e527bf1335eebf539be53229ceff16f639ce68def2c92d7ed32d4efd7183eab38ca61a62114c948cd120b9871065f6bcb44bd3139efd6c504b9fe21c696494fddfe8966fbc8a66c0fc5a9f4794c53360f38c35c9e8794d94c562dd694397a1f23c21ce9678b4d4f1a6bfff338cf8e33d52511bdc6589f78f155793eb8c396baf766fc4962304b39f10fca1698a9e9daa796e962c30671f52451eccb13d761384aad6bec121e838270b74beeb253fc95e84e3671d5c05cf7ad3b5f14313b15a8e0e97e644e6cd2ce40f9955230792332f4232baae37d5733849e28f29b9413d7160fd832f1e4ce275f82354f175a3cea5247)))))))))
(br 113
(br 151
(br 133
(pk 8 28 0x1df07c246cdce279a1dee734bdc4c31de6cd2ccda4e39931e21f9a6ccbe2ba77fb9efa4924e81f1e325c5af25c88ee1f07c2d5662dd0913d1fef1e2f74b872f3486ef7382d688c9275727e23dce12e6fc27d625d434f23def6bd2e1861b9d2e7aa1c124ed94ed05c97f63baede3def29cefa7ba7e0bc11c8966d53d6c8602f35577597c26b6a121403edef7a0aaecd8612df3ebadb2d26a2a624907d5)
(br 175
(pk 9 30 0x1171f05ccb6966d4781ff4ef519e5a602ab2adc9a9c6a7191462af4907d9d3ca3ca59b463248099d0f19b526ac65cd4e418abf6c134c3a9bcd1ca3d9ae726ca366964b487a6f7539be71af81df700906f2cab1cf9a69fbb4d15e66a49efaf1699336c5a6c3f2e2eabf79326fc021f83a388a699170f558f9c60aa8c71d3f320d539cd84fb4f340d8787df57ce6f2f1c143192f93c9aa9c5f83ee7383b54839a2fefe0e99a17ef9074ce438c3f056f971421f278a782f2c6a2a5f9b074a465f54e924c4c979737d15190fa9c5627bde4539c57b119a66e905ca17cbe5464afcf95de77b49189dec57b36c5cf8d049235a7677b2486d8f2e415f518f8c6f6496156fdc8c97381476b832edd05cb43fb369de147ee54ceb35c63bd9a73fbc27e9c9b6abfef8a33defcd5ee33dd653b12f4b34cd8f04df1af91ee76f85728c4fb65a4d5047392d65c8319254ed1cf0e5beed35857d2f86d1713cdf3938d9d3555892e7f6851fca28c2e4b249d1b3e5b07ca10db51cb32e739cc58453da5c1b4b2cbe5d377)
(pk 9 29 0x82c5a61ad4938ae9422b8f6d625ac8a765a4c382e3c77427d798ae4c55aab89602ef139f354f89e9db15d6d332cb2d7aae5a86fb830b5e694665b4b144eeb2dc1fc8e7261b30a7e729487cef678cda9f01136f1270dce43c721b8c86172de961b3ba0b64a36bc09ded1f538ad794eed249c28f1cf8ea791e0dcfde23c4ee7bdcea796c96bf53ec8563c5be64721b311de6e08a74d8faf46d7a18ef4f1951c58b78fc7ef1386dcfa613cb6a70db5e4b0141639df744dc328daf25ad1462dea36993f580f1973b4d6741627ded1b377daf53e9c33a619839a22ddd4f8b4a347ec2a6cd41666be31924b5edd31e1c11cbe5229399a45c1d320f589e2973ade4b353f81ea7cc3bacb37944c740af771bf9a6cfdc26abb78a9abbe4de284ee72d75fbc48e694e4515431910a6f85c5b9f83f6f53edd2d2589c3673bade20c38799bedc26a693fabf50801cd0fcd4eb5913ce3393eb9c3c7369e270dadebf2df997)))
(br 159
(br 175
(pk 9 33 0x1af0cc0272a761785cefbe3970be3d7a33eb8e185795538662f87fc417dbc4f15d2349839da45f58f0def3bd4e3bd8715c9f04ff7a76ef82e7877713bc4f8bd7112f64f79df162fbb9696f45df97ed913ee65b693932ce31bd97125e685e1f3396d8eee2e8dbb5e1d5522c5c4d1d0c31dc8a09a4f5797fe27c5963ba843b999512d05225b2fb0a18a943a68632088b8797ccc9a18baaa65a485e77d1c6fec297760cc7da3a18a8d6029b2f915f2aa3bdd99d8ec43a119c3cce3c6719d850fe892a11569ad1def17a44c291bb39aaa191589563e760acee9c22b3b475390cbef423b88b931f4ec5d229170fd39420fb3a1b083e5e13d35a38041f762a8ff68d5f0cd5e55a388f0f45c8a4dac4631dccfcc15e1f4e8261f694f7618ea8d5e1efa2604bee30bc77625a3593ad7877331f0cdbea71d0c330b8c05e42287e2e1349437c5ef099541315da91c69119948dfb8f9355ec738ca5046bf7125dcb6fa327b8bd88673b67c36f8a1b5)
(pk 9 26 0x1ee428669219b122d9c675b12f3e19ccc3e8a5fb52ff4c975a1e5eec43a0e9a7f97cd27543a6cd3eb054ee660f93198b479eff114c3066869db649126fca7dde50e21747e7b50db24b698b0cefcd927c60ca47f4350e38b3f9ace19437c57e4b2850cc7f7c975a4e1e3ae8f1389b33df5e4b26f76a384c7c334b274e45d1249a09fbb4db78f1627bddb5d32cca669913c5897351dcab6e1fdd6b58e2d75af193bf3644911e2277e27adf8309738e47358a4529ee4ca2af8f7cfa7bec995ae9ecc4f5bc713938d84d4674b5b02e2f357c58a72efa444f8ce4bf7d212e5d6fc9eed3199e9dfd960d9acf90c92d377e9cf71ca978b5076f19cdfbf219784c659733bb84ca89c2721b359c26a74ec1f87ee32bb9e433abf609b4549fbb4c33763ee5e831e9c465c2ef9ef9a0ea49f65e1965efcc241fd25c960b994548a32336989df686fad4cd1a65e19af5a8425c087df56c96cfbec644e6506327d320b51835b658cfaf291b))
(br 107
(pk 7 24 0x490c3b3273f3b87ed66dc261451cfa6fb10aaa7df5dbc12ee1b1874cd3121b593da18e1f7965aeb51ce57c9e47331f7924a125ef296aaa762412ebd30270e6d7d86fdcf725e19b6c4b4caf40932db8f033f74bb17ad6353d8e1f07a3d9c6177433de5d4fcdf32aae6d9930c781e3617f8f67bf184c8ccf787aa86cf2653b915e316c1a45df)
(br 171
(br 215
(pk 8 26 0x31074be2505f29d86cf279d9c3e7d07a3f8c7b061e8c766fa7efb553399092666c31e771ef8dd8ce9db2c8f55dbdd63bce825265aa86cf245395587c7b6da6caf30999f716eb007af64673ee7672f4728f5575958243b7bdb25286728b064763343411ee6c1256395fc1dcfc338a38f06aa61db5a6e9544be41762b653fd78677a50849b7059f19867368b159b6f8ad0cc3e508e8f4227cb55a2c665bf6459efbc1d1d8830de43d6730e977bd4f6dbe24d990f943d64b8d9eb5084a7faf093f14fce3048ebadaf3ce11e9ce1ff9263caa94835b9c7b9f412633c592e9220c32c51e24b8c0eb113f90cf37cc725a661339508ce36f1)
(pk 9 25 0x590ec96e719989f10ec483b6a1d3ac664b26668f8d5e9efd78eea117c6c4b45b35ed5a5d812b47cf45a5d6eb5ed476ba66a7e4fd6914df395d84a846a71afe6d9cfcbacf21b0e471c898e24a53f735f45bde6cbde73bd13f5f395ef4593e38d7f0d776ce169e7ec364bc58fae5669ca6d7d3f1a3afbae4413cc9ffc8b45b3f5515199aa841b1caeb597caae75e2b353f18d16112fe72336725c0536670b771f6be75892fe8b7cb6d762a9b6bcf52475bb9e58812f2abb74b436d7a76dfcce3b3340ff5969ca24c55fd2e7209791e5c62d2fe5930e979f826f4e3738c2be67e7395713284f204cb4ee10c4ce2a0b24b9aedf21e24999486cf4679d9cc79166a1b199172d458f948e6aa3c50f31cec467397e4a7b98ede3ee6111fef39860b8a3cb899abdc863b25b9c4eec8833b8f496a125c746a50b4d577bc97cdeb14287af03b72f8aae4b7bc5756817432d62b5e4337b737c522f721be32483ef24b0ede21c98e663c9d7b8acf27d1f3bbad88a11931479e96fc896d348aaeb589f7bdb22df74ec265af6bdf2ed7904ee0bd521b52ae97eb13df))
(br 209
(pk 0 0 0x0)
(br 169
(br 203
(pk 8 27 0x219c59af7bcb57a3cb58e7755dcdee0cfdca1de28f29316112d644daf45d15e791de9c1f65365961b1b6f13236c770c673d190dd5c9c2bf4cd94907feecd3d334cbde2ac29886fbc618f15fddec7aca6583fb649c49ff9bb93ad3629ee96193bd4e1b5a291dc9d5c7313933d3b92c673d79cf2c2aa94b5d0dfbd5769837bf55eb497c2a9fcf7b0a4b2cade673c8ae64896493d53ad71ee703f5bc316dbc7993a8f25c9c3241263e7399225b65dc2bbdf91892f9a4b165eedb53d56c893a48f676989)
(pk 9 24 0x2c93f2e1b09fdbf79a6b2c67738e5627bcb71c43b399ef50b51c711b7a6931f1ecbe4b26f6490c5dd1753b1cdf3387daf124224c19e12a08a3daf24a6d0cf9890b4990c549f3124bd1cdefdb0ecc493571aefbd1ef96a3a9c6f61b3124b6609fde339e83be649354d6a3be49bc439c37ef6af338f5e235fefd1db6e2dc710ec42989242cdb09951ec4cfbb664f7cf87c2b5e41137a742e3854e725c7436df09e7c09edc367c9b4f2c33366fa8439db672b3fef09a85f21d0ed4fcc1d3c4a132d8e4298e539424ea813a0b973c21d5520c92159b66589541f5a3a34bb7ff792fb22bb98578dbc202aa659894b9dc9ee9239d7957ac49d224d237d2e509ce278f113a58831950e4bdadbf86c26333d793dce75add6240fd6b3c943a7de1ce278764c5665aec27eb6925ec9cb3dbc0f3ddaf33a851e321b3dd2450d3d0e762adbd2e5be7f8a4b9844be19bd34263a3962d27707eeb5530bac48bd1b9095a617bc5ae71ec73bbbacf298a09ab8e4be681debc49eb30e94fcf7640977758768f1bd3))
(pk 8 27 0x611cec22af6db0a3369c7996910f168fdbdaf6fe52eb0b5a7846b5507df24e0efdeeb279f74838b8c3eabafb642d1f7c8e33897116a75d64c263de65cf7e0783dbeaed7f4c3f9a63874ac4b55c4ca5247281e25add3692fbaddc139715b49dd9c138b97c4bc22ad2132fbacf8c7bab866731f1ec08c21ec55426bb670d60f09d57671353ef915cbf8e0fe8e1396ffa5ac7132fb8c3309e14907ce64d49f48be115e2a45cccce4903eec561519d57597ca5f31e0fb5f7)))))))
(br 107
(br 159
(pk 9 27 0x4659277319fdc59f7dbfa9eb79cfaceb7bd525e3c699f64e774d88f8347e5933867bed79cb643215d4277d9c4e7bfebecefac8d326465b9a675df12f4dbde408cc7dcdf2283ece32d7737e416a84b24579307ee653947aab98a9a8a123166ce948f9d809f4d4f4bfb34c3c4b5a724becbe4ce36228a8ef732c9981f026fe962bbedef2856bd0c4bd23ba1d539fd18bda6fb49de45611b433617d9d93b2bee7263b521bdc8c1537fddf4bdb09de3c439732691b123dfefe2118ee0da244619b36e939cec13550c549dc78872e9db9f71916567163381eb8a4ffcce57a36bcaa54678f1187c48c9eef2164a15ded2db891391c775fcfb509f6aad48fef8a7a6118b2f133848d736827ecf7263c4ae50a735c5ef1aebda79a396732711d3b698d5e3b214382f9aa177b77d6f48b4cb4473356455b34f048165494f2d318c796a230abed89e8963c4737f3e3c824b55542fa2711c13f667f5e3471eb78a9eea15decb2ef077f93cac8253bf71f96aa551e259de4f1604ec62da7f1bf)
(br 165
(br 203
(pk 9 31 0xc91a343d23c93a7e04999363e65267a6b84577d93669cafb15de715e8b5d98743527f32ca683968f60de669ab02eb36e10ea0e2bbec7cc8669f23157b623cf8118f8af3d6154f97b4de139cef6b8af8e1ce6f08cde755d0c9d67c34d54fb48136c1d29b474332c044f0bdce715cd4f7e846488088e2af2ce13945b750cf6760780f2e33b39d8af97b8c66522cabd0cfeb1c4dbd6bb53ee146dc040f7709c69e472247a4633547aa7aaedd30e1cab5ae6f99425577d9876a3be84b88a8db94fd53a34fcddf739bb8f42cc54b354a433b491e6ce3d2d6294cce7383f09257ba9e363986494e447ee22b1e5151d9d567a1a30a95242717b0e9eeecd8d19512a76ca19b58a79daf7673d10ae6490932a2e9b1525151cbde393b39cf73298763b17ec7b15f07337e4fb218910fed2bdef90dfa0a7f532f62739d8e657e1df4093b6d8652b36be46658c0ad69bc22494d9f125da651b8f)
(pk 9 35 0x7b54e44fb0b35226684e9986731e1f0cde4d98f48c23b799a4e6d9d6db43aa839f71d9b4f47a1edd14c7c29f31979d0cce5f2307baa67791b757e3a4d21f3cb51c9d691cd55c72f44fb2478fb1eaa2bc43b3a1f3667a87b653353cb9c0ddb7c5da252aea6db707e27badf14fdb22739376a9a89a6cf4e502256f459f42aa3b51c3a11ad615ae31aae8f6f69de599e44d3f32c73489dab7be74a7631af8274d08d3b53e6cce489f79897638f1e427473e8cf1e0d9187cb335c18915f732ae8bf7a3ca398e265f0b185ccbe24b4e416045afb1472fec76ca2ce755c7b53c16b7b14e44694b79fc625f2be416171e62a5986d8a8b673caaf58c224461384c7bec59af96824052b948f3e52c8359cb3eb16675c7e90697b5f184686cb32f646099d91cc1bdf7))
(pk 8 30 0x115ed431a4faf32ed476bad908fe5fde77bb92b7f09919962c79a2450d5da7ee118d8f4caa92ef98f1cb38ce0950cec6bd673e69238647bccf31d5649923ed335d121525672ae33edd52abbc128ff73e4648cc26177be5791ce7bbcbd0f5be7736fde3613863d1943699688ccff119c373bbf3988a6425a1df8cce4563c4730934f9236bca111e50cb88cef08de5aeafd3bf714ea8e7673ce374f1f21732f38ba4a2bb4da4b44713b2e1d3670a73673de967c594cb25cccf7c79d4ef13a1df8650f228d84c8fceeb2f2f111404e1776fea7a2e6737da6a18a9eb4fb995b68f6749733d64bb4c73bc4ef11c3629f5b6df28f33a76b38b)))
(br 101
(br 203
(br 159
(pk 8 26 0x484c460444f324fb8c83367c093370e396d457b1495a6f34791f543267623beca587bb51945cce5ae1cc5423502550579a8977daf3a8ccb5072570e821f4bfd3efb989eeea6ccb209f79ca589f79d4e25ad15e025ed55b26af924b8c338b0e6abe42c2730ed2c563bbeb5b3ea75238cf72afca2787ca5a53b77daf6b9c896cb3e47149abd05d459f8df1e66a7cd3a76479a9904a939e298bb24a50e1)
(br 151
(pk 7 23 0xf50c86b43e976c964e37d77c114b694109ddf394d9822ef431ce9120faaa6498b3e83be809283ca71669436a139cc3e2548f4aa97f2138ec9baa1f4b6e7797f016ca649c64e3be94309da8e34e84f7943ad5cda2acdc11ef55e99d614a38fe883e108b4d39cf5485700e96b9c8903839fb8e890ed0cc4c7aa32d2c504cb9ce2c94044aa4ab3b8f)
(br 165
(pk 9 24 0x2a9548cc5520f14fd39d1673ab937dc483eb98a231a394dad165233b1f07a444df60ffd4114e38ccaa34d246d708fe5ee57898cc05f50708d49f23a7bdad3f30e329054aa9dec743d2b4ab8ccea921189e9f82d22f96a69fcb4ea333380cd9a7f1ceb42457a6f64910933cec44ab07fd26af271f1f23f074ed041d9fb6dce527e8b26490983d6b6eb1dce6963a74234d9cebdf31af071185abdbe34ea45a7319fb8ad053b0d0213010b3e3f7089d87e6daefb41df4a4fbc77a185522867f84cefa6aaa942df71745a2532426f2cd5f2c7017d24984ca7648e29076b88e86d35cd5701d213673d719070e8c81fa19554b1f3f955c3a6c92292f6ab3b31f1434730f158fd0be9495e0eed1b986a9c26afd8cfea52825162ba19de913a37c83c91b591c337a0270f37dbce1a86076ef54667ae38f)
(pk 8 31 0x47868e2f725e64ecc8aa4f4b87f7d1bddf2b65af4eceaab9c89896b91e32a426c51c4b4caf955c8e1f3509ce79779d1eaab4922384eceab8cc1f3388c9eb585dd27c472563355c48477784c4b8b4783f11d65df22f5e099d8bf8ed276bd6f694ec7607cea1da9ccd572c9ce722396fb81223a90ec37e8e77184f6a1183c4ce711c5798bea3ce3f9110af29dd1ce32f4e66d8ba4bf91ce64f792c649ce71e0b3d7d4ec7c4c783a09f12bce7988c643e26be68f49257d1cafa8b0135739de8bbbe52d94ec483e264714d5f0832a4cf0ca1))))
(br 165
(pk 9 26 0xebbf88d563a45a4d347c664a2f6d213841d61258f23c3f39005543e9534f8dbfa7619a2e1f772512965da3f063b81b6f123bd3a0827091f8375b8c0e892eb4ff0a9d57e6912741202ea614a09508ef832612f32da9df2eb556a17112c2f69b32dee341c5aa11987da583778d4a141cea1f60d84b42c1dc969c8e0e9de0e558f35cac2fe47c19def68177634c1c04bf9ca7eaa9da3d2d49ccd20ea98967f4ece305a6d7c1d5c6d7135526d3b91727c922426be556ac508e8b948efe9f494e32faed366ab31a309722125c4e4e1d9fdcd48a496a9f7da69b8e5b538ea1f29239f2ef29dc607f99997673acc52a73bc05ed0afae337d2faecb31ddc7d6346719aea56f1678f1ece1484fcc536e8945e92513394f92381f279b3495df663d5142ef02c276a9224accfb5dbe4570955670688e4ed4cef33af918d4e78e254ed0708a3ce31a0f6bbe80bd)
(br 121
(pk 5 18 0x1e2c2c72d11929716d82ca4ef366a70787c044da2cf1739f5574ec9db65df5d6e6add)
(br 151
(pk 8 27 0x8f8f129d898cdbf9f1a08240a649ca7a27dd611eb79eb5dc62bdd627f7061d9e5b75b69b7c87c5b16c7d3f0edbfa767c6d705c50d5da51e1d75a2c8b2716dc65bd465bc27c0a3cdf027c3f38d2c774da1d88e1ba4d534f0edfcb8a76db6b89e638d242489c9b6dad122624a8d1608e07acf98f0a1279aa2ebb2fef95adba62e716de20d7b54db2582e1dade86abb7f2faed165184914ef5398aab5caaf5d6497d4a18d520fc858d2249423eb914166b939a5e25f6e9ea9)
(pk 9 32 0x104997f270969a964a0903c6d539cf119fac1f6cced2f8db8b45dae73a9e5c5684eaae1ce72219fb4128a199cc78b799a3c354e1d988122fe93b778ce8b22c9a91ded2aad4b7bd2a87c2caa1f8615cb774a111cc21433f6feeb5d9b6d423b5d6fee4f79b746a24285a81f5713aa2f9ececaa12041f672771e33fd09d6bdcc9a95b13f735b48aa9681fba1daec8f770228f5b3c4beeb55df19d70dae7a639389f00a482cd54ee31c65b0be6769a62e3067cc9a764a33d52769203c9fc87c3327cf96a244b04e96779296a7627c4b4d55233e96d365960da6929688d17353d24c334d0eee35bd9c2399ea87c26941f2313e493d35fb026d5848cceb7a5cb48a77508125911928ba672e28f5db4d53c9d15a9d3be6729162c1d35079296a2ce3610b1164c4f96d6f63b0aed4e779e9241672eb2d253552a3)))))
(br 191
(br 89
(pk 8 29 0x284b37c5b20223518193dc189c4672f75194e6aac51b8d1edd39c8f19965f471e8e654eddf6e929888d4f6bcf49623943cc4b03e4eeecfadea73ecedaf39016c8d8e31a19ab89d32ce711bba09426532d9d3952a76971dc98971939546f2739b06799e4cb3956fef896247922e6aac04ac99291dccd7a16680f12508f6cd0d55a6d844ce70f948c9e7da6502277ee0d946657d4539c05e8371e1ce1a0793f766aad1e7a01457185c7df5e39a5b106cf27227ce322e7c33f15b1e6199a66896cd5fcf7dcc4cd12299f99ab477396d796a7eb255c306dc666a8eb7)
(br 159
(pk 7 18 0xa70b142e5a7e4b08c9f347785c6a62bda4f0c2762f7c4bd643b78cdeb450d542b67d8fb774b593e9492cf50d556f2191a3cb3738b1ef4b7b44e788d84e9399af2c21b3c44f5bcb7c32da2e5df1)
(br 151
(pk 8 18 0x6689a2a92ad061f69a1e39aee1355435fc590d9af429bb8f776611de1dddbac4e4bf4509187702c9bee69f5be8237df4f67d5de14d3496abc92e291d9688cf109431eeacc2aa8ef795a9fcf166d078f6ab018f09297cd3c5ed6e94c94b446b322d4f1b2831dc7291928bb50cbbbe507d677dee686856faa850e686f1c9739624bb596a53d9a68ed53f00acca14b8d48c1d8d9bebf3d258d)
(pk 9 34 0x5c54f1e2f137f9bbb096d22ab8092e964bb8df48a4b96c491e5bc497e12963bc88cc4c46abfc459a0cf892c34574d994877a41d9156b2591ff155d8a71fbc0992f33908af2b0a6e29b8b4fc46023e23cb7cf0639c13f12dec8e77c4559fa45e2a1d57050af18b2dece6853e652b31ce5255260212f21ca3b0b6fa915c7356f62becd90971aae38e5c13832fe533347cdfeb2833641df594d2e0979398b0e62dce2cea39a69b7076796ca9dd69155e9e47e39a6a588c6cf89ce3cb33c86dd7ba22a9da49662c188d7ea13987673cd119386659092e2d21b53dd6d413d535778d4f7aae1f6975942d362e18230d66b7cd48a7b61be2f408ca14522dcb34369e39119e89f4e9f8eeb21ec969f88d19236e3cb7e71b744e1277ad1643b2fec198762a5d575bdef75b34a153b4b744e87df))))
(pk 0 0 0x0))))))
(br 152
(br 125
(pk 9 36 0xc5f1075d75b8ae65194edf6556d13c624e5909f1e738edf2a183b720ec73cdb4db2276acd22dd66f22c65ddfe06507e3162a6ace0cdf9790ca6d52abe2a3559e93636c1a5c458ea776af23be8d053f116eb6b4b917f1139163b6e916965f92f5b8d0ef3b37be5146e48637b296b4c3c058de23915ae67138690c7607feed32d739dd7e65b1d041ed783b2db693b8b20e28ae4356ea353e695b5af0ed16bf3b9c6658bc630799c6f1d0a3b6ab769fc451be3f75463a8d2ed37c73482d935d112e78d55f1416beb7558c8d278dd4647b1063c6c555ba277c5e7417d93b6755c314d3b87639c832ed903cf7634f1171d7eab0d9ddfeaa1acee5a2d0fa2208abe761de762b4f0ca59694d9c2a672dc52093c58ade1a76c735417c44ef3b75b2ab3b8a698afc965173958a255946215755bd7eff22ce767699ab1cf4e59dcde3d35eb28e6a9022edb5b8d3bd555b3e4b24994e46b0d9a3797c6b60ccb79d070799c5e7a518a6bc83644f16f94b6b715c1714d4ba0aad49de3bbc62bdae28c5a8c2bf6757586865163628df6eb0da2cad9a67179c672194a69bcd96a29791d5969b611f)
(br 113
(br 215
(pk 9 34 0x51178ade775a859d85cdf156edd138f61dbe4d0a2dcedb394571c85d4eb598762afc96fb5b4ce51b5e1d95b953a853fcfde73946b727ed19d0a54add3a05d465b8b16b73e0c5b15c3b0c7f16bf642721ba9bcadce774fb4db4256eb694618def8b6cb705d66c9eb9ab705d7ec56e906da157389dd64b1953a5c6f3ada116e2db7f2150ad831ac5719249872758add05c96277dada1ff73d53872b67bd9d6d1bcaddcf0c51df8b7cc4fdce1ed86f68473a7ed4755d13b6dd83394ee672ca0b5e977b9a1778e7ad424cadc5bfb694dbcef28f0ea3b1391e6220c1ef94664b0fe822786f8be41375bf1b2b7d61ddcf22135aeb71ce1dab77d83beb3e7e2a71cec44ee5013e64ecf4f826e762b64a130cda1b90e545b3a8ca73b8aa9e72a2cde138de738ab420ede46cad94daa067755b29a364597e1f7393b670ceeaadc9a5c3ab9d04d08d744adf5e338d9e427d61d5cff121bbea3077ba29a37a9)
(br 209
(pk 9 34 0x19cee2b329145e6a28cb4ca4b6bc5b4567d4e28adc310c9cde4cc1b9c2d935ac763c62779c5ed27ad90eca3079ce278eb6c51b103b22a44d4cb5547e448d128c1753969ca7ae60f60db62bcc45b1d89cea1f2a338b673935f89c2722e7f110cb671b143b669941e277c4eb45cc78c7c37dfa9c3787755b7849fad6e713ce56dbb7f47ef96bc9651b0661ca38a7b8ecedaaa6685caba2876dd6c39f34b6b6d3c7ba85e3261351bf31175b35b8861db6522b6a2d237b068261ca319eda0b8ce3793cec0aff2b34f786b5b5f96b5ec199aa36c9dc5726d83078ab6645f28a3b694fed99a17219bc9677a84285b39fdef3917afd04a3672b70af9bf2617c947f126275da3e5ccd076b6f229c98b61da199922d4275b99a3e8f6df586166c3a6515335d4ce410ba7e5af892cf184f739c876a22727ba2840ce0a8b9a841e650ea3f7bd6c6755eb6e9c6c194d3ace76846556e77a7e757c41716c9fc3353c9de91552d1366a5dce432734251a9)
(br 154
(pk 6 24 0x321d1ad42351f19bece312c56ce55c720a48361e4119c7dd43b5bf779cc5d6792960ccae6dd)
(br 203
(pk 8 31 0x30a3dc99e8d61fadca61945d41735738e737bce8213b6b5e0cf16864d566cc8b431f2590d4256e6732432e9a9390c2ed6e6cc3b1bdaf0fb116baddc614eea972707e4b0982ea131488c9abcf9a0ecae8279b8312ea7c5955424b6d8e71d916b4270f7caf3ec827ea10f82e59275bee8fb3c68b75684a72d5181337ba85fdcf5b81feeaac276b2b78215e50ad63278d44cdb656e73ad5b51e03e37a09a1e64ea3317231297919a33a8d4f3bdee6509da1356ea3cf2a2e4c457875e77da2c97f21f6274b51b5d3bda8e78cb2dd39c3b14adb0fe20f9a11b)
(pk 8 30 0x19c43397de50b6522c19c9a699aeab69a8cca30a93e39d246516b639ad8e689ca2b82ea760db7f248f59575727a6a1ccb8fb065b5ca39c82b2c189f759b3db14266c892cea72934494bfc8c2ed9c991e89faccbbad6d6f85b9fad36dd2edb27335c67783464f50a89cbe54627e78e18e75b2ba25c3ccdb69c62a4bb9cf1bae9c09ee7978badccd19d6c76064f18ae946d9d6e66c8b5d3b9699def6c9f235ad877f1268f1f2ceeb0760324e71dbec4c97f2518eaa11dd656c8b271cbef56f54138c7cddb759e327ba1b1172e20d0db69b07d9c2bd6ec1bcef21f72eb545ef28d0de731684728765b4ec5b2cb64419ca2b32adc0fd6e495da08d6f89a9474467972b77934256fd6759cfba078da9)))))
(br 107
(pk 8 30 0xaa59be4f2eb175af0ee97510af3684ef1bb4f750d91cb7c89b2b4592db45f2e62751851bbbac8ae79a3a89edd39daf7375b38cedfe18e53ce757586f9719a533e925cd95189ce766992186d56761cf2f1628e9fc427b602ed36131f8adaef89c473e39a379df867e326139df310625f38944eea1f8c9b424edde3a9a609cca76d3133d2cc5917f2effc4776f9f3af1d48ef94f8b90eacef9378ead09f639e2e199a379a137ddf5469acc7873685677431754337d4245be4b20badacd4888e3430c9220de70eb744e6592d3b51db1554686dd41ce7192afc5a81e9d8d9e6fc4351bedd675bc94d)
(br 101
(br 154
(pk 6 21 0x516394d2eb654fe28fed8316c7453d4d3635c1cf7a71943c823e7bbc6d21dbace32cdcca46f)
(br 163
(pk 5 10 0x6965529d93baa298f2ab8ca7598968ade6ae7)
(br 135
(pk 8 22 0xd3351360d2e4796bb8965d9ec1adead3c9e093498370a53c3f11c99de2725771dc0fedafb1b48256eefa65b4e775f708e6dc3684f71cd3ccc0b3b9ce492d9eb294f1dfdc36f7c28fdca7c33423db796d56bb32ad0e2a0cb73b445337cb884d55a634e5da11f3ee6519b950dbf84d4f6f60c2176c8e28d57a2aadad1a1cef30961955a12aa8cfb331a11f47e92884c27454392adb743ed275670cc6849aa9461e698b754c84c5bab3b)
(pk 9 26 0x1bf8ec6516737185b3888eb667ace73d98ae719d4f972684724e3b43aa3aa8ce633831cfe51673988765c19f328c4ed21a8b2292cd4f56438d178b6ba44d0ab75987c5b1cf2e60fce359da7284b330dbfa0876d7be2684d5d651a911623b39d4e43b5b5052eade7619398171da188e4b07c359c8eda69e25e0c9f87f1393b3b7392e1dacc4bb9eb72ab509fcbb9d64b6a8f4c56e73b5e685d7ee11f062d9ce1d4b6eb69fbc594936fe39fbe1c6ab48f95b16e2dbfb4ca43e276977c766983b8b9d92ea3d915ba195b87a0bedb2d7bad16215857c43a5199cc4164cb3db0dbaddd6b6b7f8627417c8e723ee85996dccf951b38b7225b708b6d43e52d316fbe19c99f1bbe51949d45d23813739afb9470c73be43b5b50eb71161ff7d2ce8b73b342dda20651dea47f4d8f9b7cd54d4d095bd38d19333b9c667c651ba1505bfa5))))
(br 95
(br 191
(pk 8 31 0x1e42dbcc59c9a92ce277ab75b4c55f899156d7be683ca929a57d99a4cc7062586f89f6d08a4fbaa4e12bad8e1f38cb313343b2f88e851931abca2e5c5b45a7efb4b82eb69a116d64e8d0d1e29acd7e0ebabe2e63b1549c4e76f7971c6177ca45290fec29e554f4529775353ec6a177bfc58302e27a768fa1cbe4bc89c89c1fc95f1cd3bc26aaf8a5d2c79c3fe6b075b8f4a4ef66aa8efadd698e0fe4e18f7d3d419544f79cdf7c4b2ee458f9dc469c9c67a4d8d8c4f734b4f26a5fbf17e9705df2b0a797b48a6fbcf16d0b9c6feb64b4341669894d025d529acd39c4d6c4e35bce655f956b75587d3b759d6d0b069710deed09aada6fb353b14d53f98b71ea11ddd678c1fb153f05df6b689d2e4b7b9bebf2ca18a5a9c92ef4e34ec535f1dd)
(br 151
(pk 8 23 0x1ce9fb5c4ca147aa836e6e56d39ad3bc0792c3293b4b56dbf0ef4a265278d7ea314ee85b43a5c496976cefca4574ef0d9392eb31284eb59cf0cbf5b62de43ac6cb44dcd6ca13cafc9783790fe0f79d6b19a6ccb7f66c2625303e09c983509ce27639cdd64d5734318e5cd356c99a4e1d09acd2e5187df2a089e0b759e92cb451bced83a376e6b65830fa764a0ba7e9715d2d2d8ec264d9cfaccb39ce43f9d7832d94fab9a0eede134bb1c4f05de73d8f1c4db55518711d5f8b6b4961bf9)
(pk 9 30 0x5a1c667976db994d54267af398b6dae86da58bf3d6389246a458cff2c51ec1914964c94528ac21d98a44d56622b8cdf3d79c1db06b7b1d366bcc3e734b92f04f53f38df236b62cc358ce4f254bb6d6b5d1062b8b7ef22d2de76905d9ae73e4aab5a119c59ac968ce73c5c31556cf24b3c6f943e59923ae9ebde1b05db686cd4bada77b90e5b2b48b9719b1c971f5b497eb14c34134226ea1ef59827ef2ccd0f325c5a459a7a1b69076a4d4e49c8b9b0789cbea1d22b687c95d4f44cb24b2d09dc6db3b4e59a6ac19e5f37e2da1cec6c8d8b6087ca6524b6179cc5833d6399ca6825a19dcf54f353e4e214d53dca76b6728b6b41713b354f55e71ac75e6f7afd42063488ecf4975583254ec3e71a5fe22d827fb396c8535645748afd8a4553b35cc5bf945d539c7a761b79c79c6d1e94e63e33b8c26f22596ce43ff11d54896f1a8c13862debdd)))
(pk 7 26 0x1ee8251a89de337da54da5c6d56dfda43e914fce33d0d5de6eeafc73aca18364e620f9bc73ad8a31be9ca2d0809d3ddda5ce3332f325ceee61a37a1a9cc51e09fc9ceccd28d8434caab25a3ca668426b673bf3d314ecef508363338d9a37b74a6837accf5e4e6a3f1))))))
(br 158
(br 125
(br 118
(br 112
(pk 7 28 0x97adc5b874570fe23aae61d439c855e34d85f1261d554fadea1ce4f1a6d14041273b2dd34b9c15adc9cc23b115ddf6f8aec5928c67626f07487170b72af038c62c5f28c3c28dc38e5ce78daefb2181c8bee80755daf13fa6841c583b26bd)
(pk 9 33 0x3062aadc25764b67c3b8511c5ba3c6f4580e794e4463c69ffd411cf5420d5c29460388cabcc18aa68479e539c55edd20d83e8520bdc0855a8c445ade9e7c4e46f01eacc188fda652ad0d3f551394ff89ce5198312307ef56e6a960908e51c05544df722d832af01f4d3dc64cabe60c972af0111d54164b883077065428ffe078913ff79cd59836a195fa0c124e883228a38f23fd7aecca03c4df91f939df69a6567f4760c551246ab8ca0465ff7c4f89cd581254167381c2728e6c3784946d4ac2a3870561a6d3f13a5d7eab936466b0daa89a15add46150fc963e59a387e622a2733810ec83f13ce09728682652ffe2750385f03bdc6ddaf2c9e328df6a1c1755c542afb2ca8705d577e59cbce971198a0bd33e8f53daf11d2e2331abd7097564561461189969e2af3b47bd220fe88abed722fe2327d03823af848d8244754f8b3807bb1144e0b53a9f55bfc36671f8c449d6b8c84e07091063b3e8e4487beacbff4de8b005141adcd58cbfe7e1be6cab1b1f97ae58d9c3784d52b783c7803d58cb577))
(br 114
(br 221
(pk 7 23 0x11f9ce86438f1463c8e22a8c73fc4d928c8c8651d5c0d59fb22eda28c11a8d7e23aae8f05e2ddf7debc07f1673ab777cee72b5df651a84237c56339df4c4961d942ce1aee50e3c46820f0dbed6d03a881c56777b92d4e5083c5716e1b350156e1bc699d6d417c5576bd6fdd)
(br 232
(pk 7 24 0x1f4a311ca30ddf413be1dfc2a8bec7e61d5779c17d26bcd795ec94446471dfd95e51bc7784d97d0781c1436def9066921c4b3091df46f05cceef9c9a476f880e6be1887bf096e57e6bc2e1dad6d31e610947a9cca6f284651fab766d6c88ee5df2b751861fcd31610c838f1e78b11ca6c4e4072888953386fbb2e245ab7b18ae1bfe2e7)
(pk 9 25 0x3471356915be1a2f396337995a39048b36611bc8cb2abbec27866723d85891e61df6b6fd2b751f89b261d0d577dadb165fbdd0d46095f88c4d77c863a30badd7946f0648867284e98fcd2c38fa1e1dc3e88de51f888c8b50a8c8b21cd3ba3940e56e1a58c35c994470f71fc6dfa1d82eb5c783d0be3f6a6061c325bf80fa7f357ca4eaaeb65bae5df55d6d13b5e0b9ca1ddd97e4e37eea7efb55d6d3748e2b720c7661d6b6fe5fad7162308e47e275e13e8f43d24330ea36c9f68b139870ec96abadad96efb9630eddcdd096bfb19394c27b789df384ff5bfad6d908f481c1dc9c6bce6707ea7357d43347079168988624ee730d6e31d794643d2abf7cdd25b7f4fd4eaddb2b59ced21da198b5e6be2d57f884b2756e0fd6b6c9cef8a2daeabb4b5f760e762dd866909f1f9cebf28c50f7db2777b938a3b68045eff05a9dae6a2a821a677b83f77df1d78a309fb5d9631184e54f7fc40e4580eb6c795947)))
(br 106
(br 112
(pk 9 26 0x228a31217c5917768b809b2ce038de838c2d909d221978ef160a397c4ffa8c5f738be4e45f5e41ceaf89b88830e876add0daf70e28c6c5fbb30b48bc4e5f2195a285e0717c4ef8b5ece1c3adabf20c5b9be8b6bc71fb8bde8784b0389cbe6bcad948bb08aca8be41dd4698423b9cadc9ccf822cf0c2738e648df07ad6d7b710af64fbf8887869e157b92fb13578ce13b8d168fc077d829fddcbc3614fef47a4187aecfb6af4503cae0f68af89eada1d80e37aecce4d309511585771e7c473c7ab714fe0f620debecb8f3a13945708b643b7d89daf2cbdda9ab691f161bd7cd91bccb5186f31123108365b8c3881cf463d1163ca36a6b0995b2a7faaf0f463abd0463c8aa797c1e34128f4bbec8b738ee6f01db265868ee14438396d621d28cdf17c4824f66177df68a46458dc6d6625a14573e3f61113459658274af28d224df50e728aeb58bef1c7e19d46c2c1c97bb21a0efb0388a2c93a24132e93fa873c6b5bee3c388de8f3484c301d761a3a5e51d81b5077209970eec60debeaddce691ca8d0cc58753)
(pk 8 32 0x7fc59ceb688e038071237e12189d6dff37df13be11dc262c6f2caec47518ee27cf9945bce369a4941c041e777c70b3e3780ebb2b09ddc44fd58243b5307437bb888df2a03c4aecb6a8d7c459469d3dc48d803af918c224e75b5f6f88760389d0d7a109fd766db767dbf86efc155180e5589d0c4a0b506f25c1d138446271ceeba4c24197c6839e9e5f58c4711a19eed409d2866a566953077f13c6b6e1106431c625eeab329be239a88ce49c8bbb6204957a9e1d845f15d94f51afc473091aaca65fd789720dfe78df62cc588e1b01c46f4519ef1283bec6f8f3088b5939ca38f0975662b58cb65af7b8731f1624ca2981c3db5146462722cfc61e28c6cf4bc53df177154306b8cf5af67))
(pk 9 27 0x13487df0dec24e4db5c48d7895304eaf115dc70f1622fde7b763b45fd282269ee83af139cadaabb646f17be28b3ba8c158b88e22ebe82ce37de8f661da4b68e93784ca09530381b123d8bc4732946d7a1b095bbd01c28c473d178d92d1603a1b5ec262ea378a356ff1338f8bde2384b871c805ce8b47e459cf6b1ed5c26b709c8bc35b5f6238492cc382d760711724d8c25af11cca5197803bd28c470900afbbe5e8589bc56e74697868b2587623841b90915a9e1b6af329dda314615ad75ba2e23876128a5b50d2e8b7f98beca6b58488ed79464556e6fc109cbf3d6efc4c5af1ee3fa8c3b55c519bcd78911d9c22defc57ecf97c96d78be24abd6e23825895bb28d16e5f1612d7410da8cf4ca623bad75b9efdf0477722dc3a0a7c398b38ef6d21b5ff135eb584af8125e963871d863a4f477519bd7667d6d2f8d6e96d436eaecca0775a22a1e8f))))
(br 113
(br 215
(br 175
(pk 9 28 0x2324becffbb6ddecc78f1edbbcd7677aacc4b245158766bcfac7f72ae3ccf8ec628a2b2c84f6c627d86cdae6dd5f5b03cf7fbb744f3bcb21da3ddc2b3b876f72ac7d39ee2da1c7b9c6bd6d0d5677d30e3c202aa5f16d9d8e07bbd8ca22da8c6c27c712c9af29ff7488caaadab60b8e4b6019705e18760de9ac6dd823ec30163b061b22b64726df38bd20a3e969a2b3bd0deec230b84c89b5eea36660fddef3bdb69f915b21b2706c51f7808928af3b754ec729551ef51b0b3ae6abf4f7719ba36016213f561e411858384c91931e7d7315a2e83949c39f709be3219c2b6cf7d5fb41b28d44507f4abd9f1ad4f9960128e9b3de82b27beac2af779cf1cc355833eed805ce2b2abdc054a3e64d6e1f4cda670d4626ad677559de1b39ed96467b1b4cea5e03cb1af9470ce760d226ead9d4ee6f)
(pk 8 32 0xa5e87717eee541aadf122a871ed8e3d05e18ac5e777387ae4171347bcd762b3b8bd9c9633a8cc38a2a33d58c96fb2e4889aef8f463dab7aa36d4f72a1cce0b8ac5e07f73ef28cbe914be91cc7807a18ecce26e7412fa452e51d39ef732da0be213adcbe7c59d418ac7b17a5ca332d78a44ca333e0c4bb68ab0717bf15b39627d8e975b4567769a3def1782eef6d24bdd177443b60fec0aeed8e21af069b13eab23d9c66b6c30d8acee28f4ddf4bb5e1d8e4bc9cc183f394e5bbda9efb05c3e2fa724e2fb9d9d4f69a3395c348b4d169737936a71783f5acb2db36dc9b60cede18b26d8722c2e0eb17ee915517ac6a1ddf2c98779dcadd1862ce5b68b1c59d4b2dd5b52c8b3b8e7876f4813555b013a82efb33a9ca58feed317bd36dbae716df7c19166f0de4ea1))
(br 209
(pk 8 26 0x2dd4e1fc9d43946492ca45af3a8673949d43b5e590ee1b4cde78ce44b13b0d6ca1d6b6930e729e30efdc03b6713daf15d3793ec85ba45a6176dada25cb9b62744b51fb82ea11ceaa3b8eca1dd21b6da5af28eb716c1e5f338298f2a6f159642ba7353bc4feb75177b4c938cef48fb8e51cf097fdc4f0ad54fdb291124714b21d112514faee13dcadaa33de73146bfee1af061bcac3a43fa35b4ef352c9309f4309f5197f3e7b94776613b9ba5587eecfaacbe673de56b18ef1ebbdb079618de6cc864b16e916d9b37bcefcca1698acb2b19de4e1581ea305c4e8f3fe599d76557b4ce46fd786719eec92739bcef34b8d1e5d99396db5ef71d89)
(br 163
(pk 6 18 0x29cfb44d224e59449cbbab47b9c6627c625e746910960ceaa25b1793a5f73be251a3c96ee07eea5c4f)
(br 197
(pk 9 29 0x7e1ef78ca094239c8f1209db36dc8836904c7e7539898bd449661d2e8f28e591c86491ee75b83b4bd3e2c8fdd03ca15f13a75672b71b488078960eb72b772a74bb5e6786277e225ccefa1b3ba7472f4cd4ffb22862c9761c96ab8363b5b4671247e47e275e7dfc4e326cd9a2e4434e9ce121b3b9c6b6ee87250b4de8cb578acd3127733d519df433a75ce1d2aebc675fc6b0119b064bc1ca4e4371eb609aa83c4b9a9f354d2fe727182c9fe98a17cb47e7a53b6691478ef5532f8aec36670ec9cfecc4efca19aa87f12bcaa1cbe5fcd98ae824e3f52e09b3be97f5136638ed8a2242705cbf9b34b96fe9876fea1c4f1b427349555cf196d43a5cc3c7e8b862443eecd34aafa753c411dff45b8913c3f8baa736fdaef6992a7a45efadc0f1b02e0496fe89e5d4f0feab89e61f640fda68bcd54e2ddefd784ee46ca2dc848135b8a397d225b53e78d36c79716c091f95d7d95b938259c5ea109f4cadce65b38c964f09e55a6c750e1fd4402419886c5747e0c05c0bfd7cae6d78af1ecce2d9312d5e18a3f53a3da66b7d99c9c50b9510da91459ca7e2a3)
(pk 7 25 0x17f4d388ee3bb9c48986c455b1546b0155e9a83c781b1315f17ef055f165b7a2c9de3d874182583276bc5ef885c49d0c5ea35aceef786d6c9640255e20d041f162677a1a44669760cbe2728c36dd6be9c771de5912a1)))))
(br 107
(br 203
(br 115
(pk 5 19 0x3ce7b2211afa2dca9e2ead61d2fb9ca613fd8bdac897eefa6aab82e9711c25a675)
(pk 9 38 0x4b4df2aae913913431ce7f67af12c0f2a593ec3270ef2b1e8b37825f1699170cc8f0ef8af916f47391c07f1545ddd1fbe513c1fa5bdd570491cef53c2baf6c8662c77d3519f151437b86f7bb6d0c488ed930c59e83f230e5d5730df0f742a39f7509ae89665a82bc5f2330ff5b6333ec2afd278db221fd7b88e8b090592c92e63c3fc56d3e9f60eb23d330f3eb2cb5ac6bd8be4661e8815d7d569b15868cf9bce0f3d112898c39a28baecc3df4607d8d9b5ef459f48e7dc703c743f8689ef388f49635eccb30eb68267e07bd4de136c72466468c46325379c66f94e74597b4dadac711f6dcfa915b542dfc27dd3e8bb3fbcc0866d77c50c99a4a6a2d4c25fc6df30df222b017d1963a23293c33f1271cb9d167ca471e847271e848bbe3f602e8bebe511c96b58cdbfbce27898aa9e1748e19ae07f31311c2750bce139545cdd506667e0eb6874cb37cf7696cada61ce48cfb2f7b6e07a9be51be88be23bde37be52c89e2bba7302319cc6b7f1379d9c24996115145c88e1b44e2bb7f4fd6b5b483edfd2ab2c7372662bc3f86dfd72334d9dd4219c7010abe9f661fc6498db83fd89b6719a0fe73eda474a2cb1e07))
(pk 8 31 0x23dcd454f28cf62c4755d3f1a44be779ab641fb74362725ce5bab189cd247e9a8b744e91125b42455e7065f6c71e7a4e965167382efb55d1303807f32c89238a16a1d69e6701c6fdc00e1bccf4d4368f3111daff706dd7061cb16c9ca12ab93a1bdb0d1e45cd16a2fb2f922360fd574b96d238beced784ea369fb8967783f09d6d77b11d2eab98b4c4c0d03a74a30dfbbb89aab34c27c7e272ad8c8ff5e69b9a84276a1b395589a248c11938cd57015109c6d160d91c0f6747988e5cedd6db5eb3144252cbedd733781eaa7297b7bcbe2e988a39e915072ca8533511a7f131e07a8a64fd04aaa3d6bd303e5d56b6b6cd4461bd66a7a2dba03c304881c8d849c2772a876e83f3c6513db69c98b6d2e86abb4daf459cff1))
(br 101
(br 197
(br 165
(pk 8 21 0x1369f9c659afe8b29133b97c9639a261dba3d0b99df67da74d224230e2965b4b376278ce8b8597ce33d2447641db32da2cc8df8ed2634676be5dd12ce311acc6b9c6e6b68d98ee444f89a3d76a2e5b46b4fee491611cb25df8f69fb5c3a5f60c4d421194aa9c6bf121191c9c197a1da2cf19dd6b7d98738c96dd3384ad9f4ee0a3fd321ae6c197c520483d11ad8e331337441ad8e48e16d9d667a3ed8d16a782efb1d2c6a27382e23847727a2bcbe3363a0e358743fcd8b6a2ed8f)
(br 141
(pk 4 10 0x7d938a3674b56ed7543b5eb6876dd)
(br 151
(pk 7 29 0x218a4923b87a983b1c22620b868cd8b6e532f69b733e811c74edb352edb754490c473064e9b6db4cbf8b2db9c04d3b9db6c1a0f1e0ef324ee6abb2610bcb1e24c825ce5b5af743087897d5f04fb6c1bd3981ab65ac482e5aeaeb689c6d8939692588e4961268b6121f8a628f6fbef6d539cb97d8369a84b351)
(pk 9 34 0x23c1d893e36cb4ced03da6d3f7384d7de7048d0119a0f1e6a09528223079cd4caa6707b8ce44eafe2a9379c5797f5d98ff52ec1a0e1d1ac6653410788cb26aa16c8a16ebd3bad8e1dbad7395fb6e7eb69c97f29b1df46b1922a5d4202773e8e88760db23307a082db9d6d05da6efd56ea5d837a2fe4723e0e2748c5b59955a820c1e35a0bda643a233bce44777b2f97f52a384bf0939e9b64660fa71631f64730edd60d2ea141c6b2feb66f83f3bce4ce3d865f22d4b5d454e59ebcbf430911b5e8fcf8cedd2271f75d362e8ac1653732feef88e8b8ae6ddd9cf1d1e7a0247b38e43c278cbecee5b30ed35f88e25b923d9ea8250c16aba873934df68ae318fa24b8ee4e61c0bd33d011ab93aa3c4760dcd0caf10e8964b6d93d059c925a6a715ca15f3ea3c57aecf57e4960cd4572f9cb8c7cb2ea31638705696452fa8bda13e0c2fb388d654e7a0b86d7b9a9e7692eb647935a6ab8ae1478b3952a3))))
(br 159
(pk 5 13 0xd36bdef5c44f7c5dc44b13964be27d575ce52d88e13e2d4f43)
(br 89
(pk 7 26 0x2cc88cd36b69ae4b7ca0b3c39cb24d145d418464728bd03ab76984d446b5e35d9c864c923311b9ad6076bcfa34e5a9efce722bdaadd7635c4d48835b43536021edb1208c6a843ecce45c981c4f11d85a6adefd4ed7aecbf5086c7896b647b8cb3)
(pk 9 30 0x5304e4f322bcf439891667e55abb1c764b4888e2ce0caa4e1bc261817f88982913a447adc8b37de9566c29090b9cb3660fc71275df433bc4e238de4b60e3dce0c89dd12c3a5fdb2536ea454f60df145bbdbde775b04cbb5e56e558f508651646a227e2409e9baaa2f424b881c4fc4f7b1861becee9b5b4c826b77c40e52ff071079127b960709ea138c7b25a7e23b4c7288f5ba5db601fe24e13c25bf89a8c59072875e1ca8b38c489c35af0ec4715e379540ea31e1d563391da1be239a3f49e9bc8fd3f94e9d00e8b9b6d825b92cbece3d22469a705be52c9cb3e25d2594d6e09b0384e17dd563bce0283aecc6b0e95bfd2983c1db6f748bf8990077afad452fba21917b53d6e4c09316e88efbd20838b8f6d87b9b1c604dd47e38f5a89a8be3dec1d91e2bb4fe070fe2cd8ce3295113f03fd3156edb11c9cdb39603a85cf7e349398700ee498f6f39af559f311aca60f15c7bdcc5c37fd2847be1894c955d6b6db9cfa7327728e707aad8c7391c737384c59d411231d446b888f37ebdf167))))
(br 95
(br 191
(pk 8 25 0x22c4e8eca7dcea5b58d361fd5716d3a0953738bb73879de8621957876ab29adcd5b2c18b6f47d89539de6a82d943699122ca6e682fa236c8d82627744e0f70fc7b0d6cb51d7e5c53a718aebe8c4ed26cc4a9cef435f1dc5be66aaad2a11dcb623f88a625c46adfdded2709c259194fde0e13a2853ff64e5c5b36f1f7ddde1396f08b69384eeebe5b50d6487364bfc5163e2f793df9a8e36a3)
(br 159
(pk 8 28 0x3ef1e1918f641c833ed5d29a083d841f9cabf12f067d932ad6e9b4b9e33a9c92eb68b09c09c616b73867d8fe0236e62e366d2f6bb7b48a742314d9ddb2bb41aa6c918b7162bb6cdb6a5c422ad8d9cce7f44c8abf45cbd846d556b71d096c1fb484d0d559d6b6c86ceaadd3f2593c482189fbef0d189106332aadfdab72f6f6bcef95833b4e4371e0996c73adda83ddf1267489e37d9d543aae8b05d4e61c1fe197f3b4e5484be1520b89cab16a1)
(br 165
(pk 8 24 0x2445dbe732310f54dfb189b0a7327a7e489879b91da1db0a2781aedaa72d1cef4feec58f9af8f60b08c8ff9875bad75dfc49c47e96612cc8be28b079ce02dd09d20971846367c42646f4356b8d6ec91c70d6e80449070f1360ca49c5df329f79f18c9149b70487e1194af9c67ace3d6e84bde6aea08c63c883ca44df16eb39381d93b6613a48711187676b7f13b7985ca2c53f625afacc1d83bb6b74256c19dc86cd87f1eca6658cd8e7a023ecc981a3bfa59becdd4dadab613b943a13b74498f838f)
(pk 9 33 0xfa335c5b6b1a99484ecbcfc489e61ca10eced3bcbf8e6c3f62d8515be1aab691fb919e18e71ce175b4e412972fe72876307656e27492e2756d4256e72509154fb36996596119a6e0ec1891735bdd8f19cc70d8f2edce5fc1aa168e0b3e8ec8fc251c20f175b98e614989555b43b2322d7e2d89aa82e1db4896ea4461d7c2c70c4f1ad056d05c34ea25ba5f593bb06e302e357c79ca9741119483db6c1b3ab7598ab76d48f23df4c3ada725fd6cd5b682231b0e54b74e355068d9ba920b8b63b3ec3695f983addb6f4091d0a74b5ee82e1fac64bcfd2261cef390ecd99dab69420b2ffae3741b6e99deaae73847767d12aa5bc76b60ba2c97b25f92db6970ec47f10bf95d464bda1abb2853f3bc3b2de6b8b88ef9a3ca453850e867f1f89f36691f947caef7717754a44ef3284d9a45831fc1a364fdccbe72cd9a449e5b5cbe2fb77cb37bced27))))
(pk 7 27 0x59375b21344b5f331198d6c7296f898089d59fb803f4b2e28f1316e9d73125fd7e2baee3d3923b48472701b3d4ba743d846b79d6303f99b32ccc51ebb11dc60356d673e8673378374e068938dde16fdf5e1427a822dd1fa284094b7f1ecc5844d7ed7a1a8df1))))))
(br 170
(br 118
(br 125
(br 151
(pk 8 21 0x9fafcc7f8c36cb74f8b94c95ad7c022ce97a3bda4efbdfe3a669268d2d3f7773e2effbc6eaece1b48b7039a5f115bdcd2074da8b3e72d794dd5ed9b5ef4ba58027254d2f47aa11979cee309579ce43e022402a3fe01299b2e65ca3547f89fa28c37d115a04b158ef7d2978b0bd95054ea1b038cdf98b165162fad34b9387badbf168107df49c5fa78b6a857491c5f1c96a535229e9bedd394b2973116e2769dd826a88e5a78d5b713b1f0b14123bb119255dfd3e3f282a55ee4be074af5c622263bd0d9173d31193bce5e7159699557fc7b364fd16ef968a80e23929c818f)
(pk 9 29 0x119bef4fc97169769aef6a0c4fa669e3b3e2397c4b87f4ce5ac6f2a13b1e677ca1fdf460c9150f8930bd14d9a72c3b13b65360b0fe675a1cad431477d1bbd93a239be12c199cf44ecd2fba84e5785bd12197ee5b212563a9ec7bc137ee5174dbfcce4a021d9711eddf53dee0fc77d3639ea2fe27bc5d98edff16861f2744af475a2c19176716df85441b066715d443ec7621560c9c8b5094f238eaca1532b197c5669bbecd7bafc643686b189ab823b91d1b4e9987cea7be53de3f9463f15cf5a8cd73ae6e854722dcbe6fb386cd42b845a677a15270ab28ee645f3d4a16ec89f29856d60ffbaefa1be572ba8de37f4823b9fa2d6c83f11df63782ef958aefa7ef72589da7064db5e3cbf79c5620cd1994d72afac2379838bfc4f7894ce96a7b656b7ba2cf44ed5c8ff745090de9c4b5b942b46c6397d14777b7b9dcf789ec65d9ba866ec87a4f47607))
(br 113
(br 215
(pk 8 29 0x25cfb893c80b743e7a27488274c775b2d03ca1864592f854474c47247892d942861d053f87e12fde4dd3d9d6649448518d5add8e1cadb0624d11c89552666d16fda6f8a8971dadd8e62593256e3977e26c184a44122ab4f7d32fbbc2f8e4be22272c92cf22d124ddecc5e74c9672187f0915d5b77caf39f5dc96779d56351fb136658f762d7d02af8b05d0d6933118d8c963d9571da5447625c111dad84f089a2ea3cee2dbf6995b97cb2c27249430ed56c28910c3f48258856e9d79d4f05d630f0ecce96275dfc47a1cb725669fc4de0ed9f488ad762afad2fb3b9ef3deee242797511c9bda1)
(br 209
(pk 8 30 0x2cd6e5b9a5396c33ebd1bd9ed0f99688799721478d4fa44270a28a74a38f6d1fa30e8b3362dbb16a5976c413ef12ce599f2ce698bdfded831cb25bbc8677df86476668135b9893f1d3b99532708af3bc5602c710aa78f054c451cee7932ab73553ca17d1bdeb677b87547719d5a590ec16b593673ded093f04fbcb4c41672ccebbd22d3662b16ef7b5d16dfb492da6078ed76673bfc46a79eaea291338996cde2854368e9b5155c64ef339d4e5ee5acd27)
(pk 9 27 0x3a893665082c92cd489e92e4cd984ad50e9f8b543a587c6b7658305824764ba486d6cc45bf785db1d6d63331e43ef609d21c49cb19ef8bab85b5713a22db501e5f55fa4bf34d83a5af42744d4045f451242de71525c7c6247c771e8fb10ef2e367909b70fed553113335b90d2ed09561256f1eb588feb72c9dfbd92cb189e2c8bfa13ba9e8274886e554b2b4776704e192cdf3b9e866c66a672ffd81f12670482569332aacd7e23b9699c4cd5f1391d89109398edcbe26a28425166850fde61ee25f47e8f37865f6b19ce6df96b3a33aafc5f694dbdebf3b8ae86df475b845cd3515732c8aea44ef12aa1356e7515df88cd4feae323b076d9506f72f87e2c89ad87d1d26398b79d9a45df8f3e68aafeb704be23db34eee6ea00b99927c6ae3ad10557f16f8b29170d68ee8b684bb245954e7937865e767ccae67a078e86589ee3b30d3808adf0cd8f62bcbb77048dc78abcd7c5543a50a778a989a129e184fef77d27d3)))
(br 101
(br 191
(pk 8 24 0xd46a250704c5983adf4a5c5382d76d2dd775a1944f4e6a23825a156f7e56e8b306c44e23a196c6dc779929d09cd4085a1e09addf554df2b7624194e6a26c510694125b34272f732a9e4aa75f0d4def42677839159e843b3bd54e47b0df22d4d62fd58ded79c77651061353be8af5bda0e20d8a9426c553f1c063c4b489ee9fcbb06bf6934afc76138609adcf45a8fc718bbc4e6113b75ef137caf74baded09909c3b8794c16972db74b49fbc683dd8eecaa7808af5f9e97c7c60f497c4e5a83d1)
(br 203
(pk 9 30 0x12167e2fa778f6b43d91da56f16a5b3efb0ec66d7c57c91192f2be2e55b98528768392d9f1f97f5681c03be35b72b70164d6c583b2f87f6847f670d161db0af7848254e1f33a8b6dc2259726add3795641d2e41d9c32249569073d8de56ec280e67d472b703d7c67fb30e4de23b12d7baea0799b40ef8fca156183cdd128b15d6becc46cd5116a3d8c379445ace0719eac86a141d68584ee9710cdec5b6e0ecce0211342b7b517bd177d56ec50f8cebe55b17219c7f62c596f01fe230edba2d5ba5d46c64e07b08039753243ef39aeba5cf2c41808446fbea0e623a3256f6b07e8bd099589becdc4c2d51746f03fe808f6073460b6100ed09246be14920b1d9e994732e20c23b12c6d4d7379cd18ac03b28e8ee3975ccae70703b67733d2df88d0b4ad64eab6e78ce547e239682e591cfc5ee86241227161c826189d165ae64da5911cf4070f05d6e551576377106fa0283bce67f6719fc0fae45d16dcc4adc2df67a644aaddf101d8a27c78f)
(pk 8 23 0x770459cb5907b59ceebb8f6038cfae33939174f34d0bd9cca9b07110644e383e6c8cfba64170440e6db9394fab8e832d18ce13f49ad054d55c256b7de0c6e8591447093656df1351d8e8d883b684adcb1aab5df2899911cb1c59aece25e2d4f72191d8c5a15383272cec2c756e5b11c0e13031e539c8f283d16aa3daae75354a30aee0fb0a222db197754d44d8493447784cf889026855b87c670f24af89763997a1bdad0cd6ee41e3d8e7ebcefa360dba56ff153cadfbd98becea39f796b12684472b70986391de9)))
(br 112
(pk 4 11 0x2deb743095596cca02684c50773)
(br 191
(pk 8 26 0x4b0901693ab97b89d5358d5b914df4325d666a3e69e811f35dc7b5066536602bf00fb8d9685a32d3ddd6c37a1bdeae0904aeddd9d04e96153c66933d6769c2607e2259cad22e3df61cc58aef19e82eb1a9e5ce560c7253488aedd2cddf58d839f9cea84ea9a443fbbe2dd6f459c9b3122ec4e92ab4e39a53f3a96ca6697a3b115ee9704e9fcf75f132dcd3523c55e53736298aada56b0774f86778f9416634e59bf3344ccd977d1adeaa3bbe8989315f8d9942df3371cc766aadd8ef7a479c8ae9654f2ccc4ee4abf8b22f49a5ad6e6961392edf716d08d09399)
(pk 9 27 0x87aa02c74d967637ca262cf5cef3905bf35afb690b7774781c73ef4648db83b265f3d31670eabf0edddaff42fc0ee67e58d2403b4b420220745a9e6b7e36e59a447762bb4b1bb7f0c3423436313f33bc5ab3132498e0c0edc97cf49286d748ac72e22d1e2bb750df67a493107ebb69fc51d2f630ef345acd120fec2fecc0ff55ae965ef5bf98f7e5394d8f525e707543acc5ad2efa4ac192ebeee72ea50e04c7f3cade7b33667160ce543b0ad6ba562c6cda72fb5a3b2c6973d37d362b33bedce3c97c712cd50d88b45bf61d87f66a7ef7ade453ec79a89025d46d6c4fd6b629cc7a5c13f4973b924b322810f9ae25c5755d4c95d4e53f50ebe2aaf6121f7dbf638e71f366a26c3e59be9bdaf2939885bf45a08be58f9714e6c3f9637261536947720c7747811c97c7cc29bf396b59812eec472c0eaa6b764ba6d55e99afa36b9c8438fe5af1c17a4095ed2e62fa4eb7))))))
(br 114
(br 125
(pk 8 25 0x2ec4feb715e7701c45b4b9b58b61bfcfa3bc22b896ae1b2eda83a56f76c413d89bcc230c5a98ae5911c17436685bad62e9869c2f69ca4abf338ae56e4d355e848b6213f81fc32f601cde5db7d4d3a2d34d6fba0913ffba5e70793fff63ee8762a6537c16ff3fd8a1b1c8a03dac62bb07b1d8a72a7cb48a045e099b16a52ed9c09fa0b4d9a7be09d337c5e4affcf95b95c0edf97f6987627b74ee2f01cce4ac733f1218def8fd8abc59762be6d8c197d77d6b27b4cadc32a78eb1cd1b4c5f0df25a238126734add3a5adf1a7c28ecd0ecb44753c632b9942c77f0cb40e56e17628c58ea24a136c623b14cbf66998b0c24de2c641b98f3140758df127)
(br 113
(pk 8 30 0x10cb63b1582e2b53b35ccd5e7b324917bbd809427d0f1213fbcefb1d15c9d3388a0887bed57274e4ceee1ec8ba72bc09fa5225b58c6379d57bb5bdb0a9fc74d8650f1966ccb0ab93153e6763ed8dbc25a752d8bf7456f85a823f3daed6f67293ac522dad851bcee2b8d3770f6db1feb753613fce4d997630759cfa5e61731e2843a3adc7b7bd22d30ecabc5996f3879e44f3685a7075f4c8ae179bdf6677a1d4c5df3b93d8ef883bb199ce58aadd9adb2703a45b3b1ce53bb4fe9a156e45ed985173d1bcd56c5fbd09f893)
(br 107
(pk 8 24 0x1c807518f5086d6328bd3c99cb4367eef79ec59d45ad264724e01da6e5309e4def8a893d633e25b9b7f43f985f6df3105d8a4deebbe238c24f684fbcd308b76edac510383cc464ce9b2516e276eb91a1197d2645bbfa61cb3bbef3b4df4f26f21963328561bebe20731131bde91632673935430d8af3d6eba9ba37a2c4c48a126cc5cbebec787d300e36f91dc9b039c998fbf)
(br 101
(br 203
(pk 9 26 0x1b70b40fcee18630a840e3a90e7701e53508ac176d8893664dd1d8d24bc2241a9922380ed08b4f62c11123f4c931cbdc1777d8a1d80e5bf11e9658a4b0edf12d45ac6ddf90070ec47ec508ea72f4de06a6c7abdfbb6c1ad084a2d9f7c46f374ac530b8a113fbe8245337b11dc986ffb30a969c1ca2d9b059926a1df26842bd3928bab190c747b6383c0796dd9d48849ecc651f8070af0f2b34636e4fdca0bbe55b762943ba2762cb5ac641963fb1a17c42b1203ac67265516d984690e47e8e4de538bac29dc1fe78f099882e916ba6deed32d106aba5fcea3425713cc7610744536393780d388b1d56e5d3ede81d9bddc71879f65393039f68f310d62807777c5162b3d324e01c03c328403fd0fe629bc87cc9b723b3191cbea9d45a33123ce4494ca7f88e528a17567)
(pk 8 25 0x8eee3b99d1fa694226dd7d81c95b6b473ef23e1be204c45f50d85baf915d3c1e626a71ad9f4e3bb11fb75b8ee5b62aecfb23a490c472d8766dc38d68936c47271c8fbfab1bb880e3b0fe75275f17bd0c5b0edba0ba19d448038ec9c0c9adcd09909ea21d943b38ba271423af38af07a9df4c408278c8ebd096570fe09b598bde23b144e13e3c3884ee8a6b5c58071d84f6e80ed08a10681cd0876e5324618b752c7f60933c309eadc1677ad6c708b14e44e6cdf2095a1dfc45103ab76dbdd23427d05f48c78f3943342265b6eab73269cf83b47b743c31d232dd134e8666c1d6384fc209264e8af298886855bb10247a84d227440f258b6a1539ca8b48a9e86b447e92852945e84f5127d3))
(pk 8 28 0x2b706b969f92f34d44f05c3b12d763bda9114da17da180e670986afc36addba8650ad07633bead639abe3630683b62921c8889cd81bf1275174d8f638a50c45b1d99ceff5364a4e82e8b0984f7f663b0c07041fdd8c3b89a1b6369fcb60f877c82ec5135af7413d6fe8c268b13d5bac620df5cc78b1c88fb03dfbde5a86adde813f8836156e16ff43686b4f49269624a6fb75d4493ea2c8f5c4ef432dbdcd41b5b85b7706fd5a911245b29a427c7a523c9d6966a19a96df4a7630496bdd0dd45ac4c578f3aac647fd94c76132558c71896977c9d352db1076b59177eefbd02ed0e986841d99df12789b4fdcd3ef9844e184fa7cf7cd15ce527)))))
(br 106
(br 125
(pk 9 30 0xf26a03a7e08e2855bbe4ce2a8b997443e5f5a37988c9a896c215f4d5bafc4709063868bce1fb5a199f5f13f37ab711fe4c2f9f886f2f28b38f612e12f9ddf10d0fadd22f8da984ebb98ff9e85f1e7bcf7c5b8ddec4f7ce932c571c68fadc47071fc7fd4e2a86b49447ffb38c59431c2a63fed6670ec22614fcce1da1fbccb25668af44f88ae7c7cd6e79f35e9857c38e2eec2a7a5f6681c71aedae8e212c27a58d8942343a943c3279bc6558ca6325e5d85cbb1b1d138863bad10bfe6f8654f458a924328a7a2f539888a571e7b49c7356392399c361a61790087af69be1dc2c78b0d09674f8bbb8c7922c2df0b8f3e1c6622718ff8487df13ac588e77cd3091f0d9412326537d9a2725aac4751339e57cf959a5a1d58c4f3343696e989a6577eec5fe987d8a1c57db217fc4c5284ac69b8fbe390ad7e9e0969ba84f162fc30e84ef4de258ef4fb51421f433b97d4e5c7527e69b8c9d6b7b9175a38cacbbcd53c86a10681c62f44bf88cd7a69ddbe264699c4e596435ee5acd3c86df15f0a17bd68de246988e2796876caf715b3425f11945c79a6bb01da91e66bd1397cca6b63fb)
(br 113
(br 102
(pk 8 26 0x4ba18e3d3378ac645e8fda3bdc7bb42b7b64ee4b5f66887ef8b56e09f88f89bd0d164bb92dff460efbd8e49ca0f4c3795e2f26d245e58cf9a69aff4702f5bbd17e5ff8ed8673dfb3ec9e89f633fc5ef78c11675f9c825ded33962e7e31ed0722e861e22b8cca554d03df8f084b6dbbef7121d934d333e6855422f0cfef7bafc3b38ce5794cadb6132a72de2770e7cf8bd13812e33bcce2b82e5e57bdc9e90ccbf661e6f98b0b7ee1dc8ad)
(br 174
(pk 8 22 0x22b8d4e0934745cf8916b6ed7e8f718b4a7c44c8e317d6b943d9b8f983fa83150ece57aaf62dac75b1988e31c7854b8221762a44b19d69f973959f2fa1b3569ea3da3c70a75ae34797c71a295e1df0a68e7735b298e5d8cf8568cf4548b44a26392ea2e337cd6f3b6c3adc47c58f851c66b41ccaa0c5b32d116cbe7a578248af0937b8c64f4b4ef0cfc59a3bdac358ffa6342f1866c61e3b9a387563699d58a1fcf44e6846f32cef8e7b1948b614be620fccbe25e3bb5)
(br 182
(pk 9 25 0xe36684a9ce427f15bbd3b9acf18eed18d18b53a27b06cd62e14a707dbc091696cd4c4df33a1fbdeccdc42e638b4adc1e1739c28d189fd633711ed9a6a3d180ea69852ec221719deac66e2cd77b29fc30ed9ca5fc4d31010887b0abb15e67489945f3f08ae345c54f4c438cc44b348a2a5b3df88ac71b381eca3475de74ce7bcb67666f9e5bda6491168ac309fda6190d1e10f3384fe7738fe26e22b787dec742c407dac55e9645dd8ae371278e88bb1cc54e4937d6b47e3d849adddcc78b0f178ad7657c781b7c4b5827da9137ca1539c9ed770d9243eb73380efc51925aa76c98b6f0992b7652f2a599b76be396843de2b71be58aa78e22f5fc78eeca23d957c2bb79a9bc722b3cb25b471edb6b1bdd5b9a63a677c4f6a2c655b777d7ef8e68e569391e19639e875b26c8def887e158abbc29dd8e86ef9e58755b9d42e228cdbd89d03ddc3a22274170b6e30a1e6a755bd8751fde531cd66c98f845e6fb15b884e9adf1228bcf4081123cdeeec513f8f50c24871f6331c0f03cdeeef88bc3e79613c74b49c15d68de0ec79ec59538c9c61b0fbc60bceebb53fe26a398b2d82fb64596d9e9f)
(pk 8 25 0x3cd37c9c92cc72d7181ec47b35122d53d7e3b39ed98ef45e29ff0e6138deff7fe1d1f3f5e843f97cca7a3bad1dfdaf387dacadc9ccb20e640781e27486b0213da167cb68f7c82e65e3867321e50f79db6653bafccb36c1f5b9a1027f0ff1a7caddb2a789ccaa22d5b342f39ed22aee2f0a63be4be6147f6c9bc11615443e863781f4f8c89fc7cd1316d876615456a9f0aed63d987a8330e681e576e20c879a12f13f1ac4299e3d761fdb256ed3d20262684d31d737e21863d45ce7e2b53e5a02678628d6ef462cd0178c86ca7b1d))))
(br 107
(pk 8 24 0x299660735313344f868b168900ee4124ce504e5a5086cbe7a23fb84a44d5639725c4f37825d41bc4e332e5a4a398b06798930e68a1a245bd3350d6332d0732b9b14554426d09ca446f8f0de99cfe23901d22cd3db167b891dd661b048d35db4b6879a442454cb2ae18cbdd1fad6cd0bb1645fc4a2a1142351fed6b4649dc36890df1db13039166844f6317d84cad33925510948ad25c9d1dec5a494e5e4791bde916f7899077ca2619db039c868df1e45ba84ed4d31bbf)
(br 101
(pk 9 28 0x16b4a868899eddb0ed1639672d86be237beca207139448b56e038df1ed2357acfec578a3763798a988fa3df35d76ab0fad7702784455b94c94358ed7bf08a618399e8aec6f7b73e5fb0a0e1d651f65094c4500f562215e7c298893142add3684fddd134e98c5eece5d8f9b70f78df7ebba27708869154e5b0787cadd88ac07ce9ae1d9dcf788b6cdb1abb0f94cc8ab3dc98687d6b3ed760dfd9b51c1dc989eb5a9ab5b51f0985be4b83b01ddcc26846d2743b77ce56355bb8a8ed716c9a240932d7863ee1b080e3793ba41af2e3c7c4ca9d0c29f4d43b1ddc8b53ccb141256ab60e3c27de5be43ec411ddc64072711e039936e09192d8b635161de748f134888e751a1864934d6e0e95e47e7435d318f2cb5c4a45dc03f51c3f85075318824ee654ea450cd0cb9aeaddf1192701efc123b992fd16379367719446f7d99563342751ad0cf719c440ef896c1ed35f2b7458d18ccbb3a5b15ef450b0b1cf465f13df5c3b3b98a3c47a5c8f7b36c841bd2d0f6387f0749d6337113c070d01ec7e43ee303a0edaca613bb8226f03c9a1afe5c66501d4e509ec08bb1387c0771b5)
(br 103
(pk 6 24 0x12e1698ba6bf9747b07ee5c5637c4d7475225f77cea26a5cbfeec2628f0d3cb1c59a023a31d9eff130a55dad993df4b5c3236e6a251adc6f)
(br 191
(pk 8 28 0xe31c62471c787d85977d874e53dce2758b37c718832d9a377df659877e253c4ead0986167858e1a2ba877da1a44b734a73e2e36cbbe1ba47bad23d666fa184b6528b64309977913aef3defb03f09f8bbf7e668489969be86bf1eeb73de79684bb6a1b0b2128f685ee6596873594b5b2288a13f759812d0bbc37c31679a5f8dff11232f5b8247bddcb874ef5fbeda46d7c0ba1ade12d247934b58f9d5226a685b23b0966857da41dc5a18deadc5b53a1b8c8a6ac425ddef36b73a3395a44f77cb4d57e5905df1164de861d9385ac04e577690f3a989debf32cca1a866846f08d1)
(pk 8 25 0xd1cb22cacd5bac7164bb7c5981ccefb166c24d19cb514722760c3b62392457f9bb66d9284d6719e2c3bf688381d854e4eb5c3b7bcdf69ad2ea0116762b355bb0ac6720b8986f303af8cdadc5744f05db2265f7bc3b3abec491ef6ab786433e8da5f289e1fc490e8715bc322a2e5fd43dbcef3a9ccbfa748675339debed92dee844e2503877f10675a96c5435bce43b4b897addef455b17f16fb01def4897cdf6849725fde910ea077bdf166988ed0c3bd8ff12c687aebf8c3b7ca913a892c6754ba1ad31d6b3aa9f3913db21fc27f07f1130cfc1d78daea87188ed6c97685c6334989c5bd67162d81c8bf7ab769791d4b356ed4125b1b)))))))
(br 98
(br 125
(pk 7 24 0xab08b7dec505c0ed33091cc30cc4622d3091cb28b4d93dba29c315f5b8c99d0af02f456ea6d42ef758583190eda50cca5303a2e9f3385a1b039793f339c8be3c28afd6e6a65479de9f8766717cb8051ec2322f153bd574fccedd3512299a79f4ba184e680739479d4de58cd4cb0d9dc67ecadde5f1)
(br 107
(pk 7 21 0x142322a599e62c2a138b8f09e9d15c8f9713a0bb15222bbdfeddf34b9a2c8e2c71f9acf8a13df1e72f3b987d9b4a7633941eb799d83511a73cf9a86cf2263064f598aefb038073999cb315da7a4c4f2020f37854b1b2bdde985d419e626d945df6d31bd2e0f60cce6bf1)
(br 115
(pk 7 31 0x14396bdefb1ecf77232f38871ec8f2d9e5a6a5bde9fac64bac8756f12d6beddf4cef3de9c33a5575fb6c3b34256f1616af9aeb3039a6f416df69f88ed73429b3d5f0d15e193d866de8bb1d457ed2dbf70ef988b9f3348a77dd8b30b35)
(pk 9 32 0x1422bad7baed5474598849155758c9edd1bc34f18f7a4cb1943c0580f58f745b8f8fb8eccaccc47b6b8115e2195fb0ef45e745eac61688d61d2616dd8744e0e096df0a78c7b2af75d99d45b9b7bb85071adf60f0d1331bf08bd10f79def0d7428db8badb6b98887cf8b184fadcdf669a6e44384b1d39359961a5996c720701a2a7c09fc99900f074dbcf1e6988713675e86920d4c6a183aee0eeb9668b1ac5b27985a353e61839a6bda5c4aa6cd85f0e34570ef7c3cba189beeb469c3b612e6f6a6cd4fd9b5f153ebf37c347cf897fecc9a57e9fac6d36b8f62fda36b8f6075e84adcecc6b2f8ee1efb0d2a0f75f5a64df24876db45cc4558e3da8a0e509305ad353c28383d362bd27f53e2b89bedae342beca3bafcc5779f01dce9ba4396ca97ff6a7dd0a26f4f73ddf167f56ebe6203b5cbb1f3d03cc3076311d2e622145783fdc0f87274e078a7adde819cd32d3f632b76f9dc0257b5df6f211e72866413163d89afcea5f3df7639e59c343b601c68b3add2ecf89b5))))
(br 66
(pk 8 29 0x168f9a2455083c39272ddb35d9cdba717d88dbceb4ccfb553aacc49211464d6e515b7c43e009a876a3a6b30b5666aa21f719f180fe05aecd0088ab75a66d6218877cddf01c9c03ab7bf093dbb669fd8fbe654cef8991f65b69d10b3089ccef20c6b7797a3e27bf2a876a7f09e19233849cdac3b2b76dba5c1701b78f7da5af343d78d6f0ece505c1df680e119697db56dc5f129f8082eadbbe548adecf2c3a1feb77b4ce1d95c9261a277c3b6523249cadc56ef6324ca12db36d6c590da1398ceb7bd378db5b15924ca6fa446f45b3e1d13916f4d0fd9cc37ab77b4e1382d4e6de16a19e895ff048278cff61da2a77d18de0f7c402e31876c3b1b77ba2ece9be652fb5c04ceb38758e0e87be8d479953e38f)
(br 186
(pk 8 30 0xdeb3096c87c1d83b138e3ee62738f97551c97497b62cd3684ca69fc4beefa19a625f4f9adb6d5b8b448c32efd999176668dcc4eee83d109c37d457d4e5087c4eb5969deef6621dab7d3bf059a6f26a0a1021a3118f2f6656ba6c27838cebb35fa2a70784e0f159426a5f55a9c49328ad17352854404dba737c37b3becf98bf4584ea1a2dd15ea716a983d0713f97ee300e8b078be67a75994e47b467196c351700ad3116d9cc9511e2250803c79567ddedef22f16d9399bccb1887a0e088de3e47a491eca3ecc09b7f109cb5a6f8bbe0fc071bd666a792f2fdcde8e6f6adecef0ed7e37bd3dbb6ef61f8dea1b34f2cbfdb0b6b769f336c48b664cff118799393627f19dcd5b83fb64521437d382ff8a49a8f8e153950abda0f615ef1bd0733d1ff)
(pk 9 22 0x17eff8671a4feadcadc68b74c3e0e993127e6b889fece5301615febf01c04c61ab724be5a62873e93fd11947eecc2ad4bb3791dc3b2d9154e02867909f6cca6b4f89fb16b80e792f1ab2c73310eaf8bfe20c2d6e55423796cbfd33b9c61c6d7e6648bf88ef4e65c790cf72db08af367c3109e6be490582ffb942ee00e37b4cd09532be41f7e1fa279142d4862a039a849665e0a99d68bfccd46fff17ee63e6272a9cdb599c66bf13986ff89b6b667f729b6166a6db29cf4c4e62718c5e5445ef4338cafa9d4f8bc7bccacce6a384c2df19de4d42d67ff033f6fb32ccf18de5eceee33fce333bd1e39f864ff5f8f99c59f324b3e736216d2ffe7f9bc077a2d771de9c547ae335f89a6a2512a6a432f3c945661f67470a5fb39380aff7e6d39b2fc22684bc1628423447c7df2f6c730acaa68f8990459c5534718da7c5dcf8c9fe3c2fe3cd36247fc7987bcdb3b4cc4beb30b35aa647e385f8534e9c6709f98f8bd9851171855a865e41de6d8556493294c6dd9d2b4432ad6dffdd993da3)))))))
(br 125
(br 151
(br 126
(pk 7 25 0x961bbe839dda65a9737cca535d8f4a6074d914be1a06bdb689d691b2190d361b5eb4cb437af0efa0d1708a6c944be25b52c4b0d313d2297ceebb0dfd0b2f89464b1eccb07cdf126a7aabaec070d1da1155ccb21f48a3771dedb442b11688c80e3da9ca27a34771b8b)
(pk 9 34 0xb2aba180e1aa9bfc545ae3128f04b1349d40227f391ec25dd47434975f306c7e86b60d7f0f635b2cfbeabc93fdac62220eff8870fd114d448ba29f667a622a1137ccbc292adab588e8b4fc35eabd6f5d80e3da8fd14fe0d63d98527fd150d3d371015d97f01c4aa63a2bd07c2611acbcd8d3446b1061f25deb7f45c54578ceb8a3259862cb4473be25a5ed61b0d698375e28d692e871e11123b95d6f01c94e34d8f8a19ea9e027688e5a7190d467dfecd76adb9c8697b0fadb2e312bd10c7e95e29eb92ebf8785ad27a3a51bc83a264c5c64bff4d4f4979b0740827f3a3e1a4b467ecbb5c04d5dc7d0f8a9a93ad78928d8a727bed04a1b09e40529ae1116bbb368095e3de064fb5af7f87dae24975ed36a1d8a72561f65d6407bb13f13571a4593580ee536a783ff2849dc61d287ae536068805f43e2a4b11cbfb14e543aae2ba8fc9d69513d62a46af9452f44af2c19c61b06af97963df12af76ffdd))
(br 91
(pk 5 11 0xa13d04a3ced39f8949f1d38435765f479938dba6535)
(br 190
(pk 5 19 0x27c46dfddf30ef953f1e49ed22df792c491229eb4261a3c2ff881daf5bda6ff)
(br 159
(pk 7 23 0x2f307fff4197df7a9249c9aa6e1b5c2cc3239dcfb39cd32cfa721e879c94cd457b0be859d344041295498706ea43518fc4f77c364a795dbcf573487da88e1efafa44985962ffd4d984d436fabb093211cf70b89e5aee461a8d4bda5fea30ce41e52abe9855f432ea1b34d13b848ae23dbc230bccaaff106a50fbc07eb2e45b573effc311ceeca7b8f612e3)
(pk 9 27 0x938d6824e68846ce4a2a258f09e09236282ecd2fe76ade7232718bfe211dd8e5e824af14d048790c11dbdf45b97107eab93c922a37f86498b16e69a7be3d2df70cd2338c57d2153aad122981f2fd12338c369fd3cf784fb792c4faae5fd832748bf777dbf8e4cdb0d83d2284f45edfc92d719352a3c97cf42ecd768543c4a5ff8a3c0e511a4f44f698cba246ff47c583c5358a3db6a196994d5640d8038ed10f977fe2db6b5e6519dc8b4a69a9a6f3f536abdacd222cf59bf4a6232d3a86cbe64fb4454ca6a71cb82c4d16fe4af8995ef6b81ca60f169c6d737d43ad62f754b942c19f1cd0d9a8b6ed1e7d1691b35834fc960f38d43bdcd61b5e38f4dfe59fb034f40e1d0f781c96d76697c8cf789d25904fb994ea61d7823284e58b09669a619c66501142eaef857dcb2d7ad1674d1e0f00f6b4bbec8e7bc43f78f723690cb5d3f5aca665fb62883e91986b475023abec8671fa1da27f4ad6f762bbee45a871e074b81b74ac91e5a7a4ac50f4c918ae8a87d9a2bd474c754312d7a9)))))
(br 113
(br 154
(pk 6 15 0x149dd4225aae6a245bbdeb6f7aae719deb6b35ded0f4c2d64e892cad8b799c9af87df28bd30e91a61df81e5e79)
(pk 9 25 0xdd0f95af3aaaded77da6a72a038451d5cf701771deb89a890cb0a773930bccb879ddc50cb04be125c47bbd22b7456ab2f8070d6e51ab8ea6482091fe64345924be6f9a128dcaa105b72ee51b381f2b7518a7adcc9efaf67c9267153dfdafb2fa0e0b9877337b248a37c60f9930a4f9aad9ccc3073435f3f38eb733a9d2d3ab34cefbbf1aff78b0adc7d7cf6e17de98939628fa313c861f82a3458e70a65124857d8e482b7ed30a15f696c92a2ea20f1f87f145b67d9c7267e64b8499cef5b57c8b28cb57f9aa112f5b946497d9eeb66f8a36a432cb06d337c92fb66a2efde83356e24cedd77b60cadf5e7a655fbc931466bccf165e17c27a8d9f5b4174b817826717f4c3f827a8cccd449ca9eeffc4adcd45b593bc25bb99c33af9317e88f7f1075f1db017bf69b4b347b8630879dcdf5db99966a7187cc293d4e1b158999c7bf69cda66722b6c93162b7146a47496d35103fe5351ece18ef2d4e81e56f850cd75e34c53f87c787d9bbc3afb5dd39a6361e1d6d0d9c7c65cd4cb28cf607a0eba612d8b0651661c96b5b5dadc3f89efb66aec56658ccd41fdc64533e90b71738d6d51290d9f16775f71df0f6997fd))
(br 107
(br 141
(pk 4 9 0x4bccbe6a0703de966d7b4ca3)
(br 165
(pk 8 25 0x987dec9e5f6e844559b74867e62fd17d2c87f7b59bdec87f68b19c4e934994d96f79d29190c3c4c4bf7846325f396152c7b614059f41d6b7db2844660f9339898784fe8e5118fe66c5825f61fd9bb6e7d0fbcad1683bdf91c8cbfd27c627de7156fe2f8c2729193a012fc307df8bfbff30979a495c4238f272b59f1345a8411cbe5b0d6b05d6db7bdeed1ef2a45968bef0fcc23dfc920491bc8b40ade1972fb8f2334796fb14c38a85d737e7bf7f1e7dc8c05e80f929571a46d7d20226d42fd7d44a14948c6c67730dbe541ccaa2027dfd8f08cfbd2b3)
(pk 8 30 0x1e9a71665aafa44d6d4da8479d78ccd332bf3943328cde766a85575a027329a5fb4feb3e3caf850c3c18a16a7d0b25fdb50cb59f164baf2e62392c8d4661169319b0ac18a69e97dd4738626545921bed56b692df847a6b7a6c0451b514d19d112a897f1651878e5ce3c5a868b598a33dc946629aa1479a8d8a3ee86cf8c88e5f3cb98a6966ce157dad60b9876d9e433d23a87e39fbebccb0ad5c27b5ebe13e8846f76a0caae03eff2864970c751193e0759aa32b94459e7a6157d7fbb4c6c871e2416b4cb38404c4471ad10da851e0ba5c35f64b1bef3ba10d2ed2b68aef78931329cb4d46509de452187d6d2adb15751d10d025e4e7e945f5e8fb0e3c51accd5bbdf)))
(br 101
(br 135
(pk 8 28 0x6105a270daf5b55737f0865c2f423cf8483d88e184bed6d55c4d5b9ee22cfcff98dbe6b6611196f4cc2ef2da26a3147ae51bd8623bda20c87328cce4072d9ed5afb30b468fc223df09289e28c8ccad225038cd9f3dfda5b088e984774a5d37584331d821b89af5722fbb1536adc7c721175ad37e1261ddf86f762986876bc862313518d0bb8d3a7ad8a3353d343f65f9deaf070b6c1039a8cca6118cda4a6687dca6d1146392aea35bd2ec2e91eea36a6bcd56ce6d086d328cdd8220ec15f0ea438923aa70d354115e5f02316ba0e73dd6163c266129a1e0418662a3539de5f3afb9367)
(br 165
(pk 9 26 0x249f6f8849c65f072962c3a5f6ebde6ccd49fd5c17adc5f23e92cce53aada5b0278548bfcc5f021988c26b3111ca1d3bc4be8a681d47e089e2ebe887256126d09ff6de881fbb07d7c4c1ed3766737d719f446bb628223a0b9c98b1611e916cea12be1cdbd5b84bbc5f08b8e0e2d9c9d4e356fbab43d8a4e229a692339efe355b60d36718c80bd049499ce4dc4f5463d4529a311aac565327a5231ad6b41c22838483b9af98a68cf61cd28fbb907336141f6710cfb06dc3456b06dd61498661e047cd6b5c923308d29e8f43ca25356d614698486befb3dfa19efe09e1a703cd1c7985f16b8f69b339368cc922664738f693d0f874093f628f445b5e09674969efab8b7ec4ea58bfd0a274af8662dacfb61c30c5d6fb6e7bc6170c109fd98756dc6f95df2ee8b7fdb14c3a2e3ca2267716e10888eb5ba9a4c2bd07899ddee992db747b75ca9023f4bef880835eb8c41add6d5ac04a60960f0d48cbec56772586be8489b5bf)
(pk 8 34 0x4c3afd14d03d658427af398f97e07e96a4c25294e652be16ede467c59c5a52d74e53c39dea30d7a8d16cf44e623db1c3b6d9d34ddea73e2b27556e7188e5b6a254d1c5ef07e77a581e520fd3f193bc975b5bade27a9ccfdf0474fd6fbf7bcd41f9de676bca3865f93478d65a2b1ece8cdfccc1e7d98adfea1dfb368af0eff40b8cabebc33f35f10e47a2f48ef04d3bb23f088c8fdd6d90738dae3e2b7c29453451b98e75b937ca236bce6b620c0f531d65c75fa4bafa9da66bc7c57928b66bd6f0426048f8b16c2396eb77cad3772ae28c23bad6e2bbded7e9520f9f74928d20aae3beb70cea337156e877e2f813e5118a6b75f6ecabe13ec7b4c9344fa08d46ef292d9ca2671b4dafb893d)))
(br 95
(br 191
(pk 8 23 0x25a8d5b848e62de41f531ec591a1687f302351ab72fe4eace0d1e2db9b8cf7cd14b42131dea3864791f87e29696a32fe5338d9af8a7ec18f67516f99893a15e3c2d5928d3f275573a98b35f11f56ebe5d97d5bbdcbfa6c535a51697015987947892d9cee8c57ba0a8c25a9a4a3116235fa1f353615ba5f56eabada28de51e5b004a3528ac19be342770d6a2de6a8403f1274276ada0b2febf38dddef53b4b3516519a8d9ef0994e948b56fed2fbce02a114eea094ec4ea45fd3756c52d4df0d478b63611e6be271bd)
(br 135
(pk 7 21 0x7300f7ef7b74db1322d488d1fc587f41431ef4a9b5d8537ca309bc9575f17fec86d41dae56ba468bcd2fc46c1b747b0d7367395f79c221f2fed7516bb41350119988f61ae6795b12e5b914ef6db0673cd01e3cadeda1c3946c1b156c2629a4a530c355fe7efb3bc279ab695b9158b160d1b5234fde73ab0629a0714810d37c236747bd)
(pk 9 27 0x56e0f149d53b5ba8d0cf954ba1147760f93c7431714677ad06c05e428eb76a4ff5d12598b5893341275518682dd0ad866ba1d316722d6e849d1d0adee9a43a15afa456d89e79310d5d9aafcef122ddd16d6672ce1e56c2d15c5bb6d5bacb943ad7516778be9d7690d859a6275737d96c5349d5fc5189d20eb56c535a43676a19cb5d76e3376da06a836ba6e2778444b089be9c6a1fe208b270d5766adab7924bfbc9f55badbce82627538df1357a1a5483ff9c4f097865b32c4f311d41d172b77727584ef0dfa4ab68950e7a1b7ca599cc790da10ed2d94966f97ec8b69724b20e17017d357669c63e56cd9a0b1d9aedf4ce71db45b3a94d0599c89e824d6d1d98f6bb0fc18d9cb6bf2fdc8465ba7fcc592cc343ebf16eadce22cce5cc08cef2338470a14ba967ae1341c1e75395b55bafcb7f4616b77a1d6fc3d919f18d822fa7ae31e94d5a3b5f162fbc09ad9e1cbfadd6b48e848d9a29778ea92f889166677d8bcb5b892dbf160c52e514b713d7cb1e07)))
(pk 7 22 0x1bf177c1fafd9a7ba58eea2b66212d6f9836a4ef01f457ed27786dc666bc893938c4fdc368e3c54b82e0d9e4a7eccab6aaeceafda55bee8e671890dd3846a316d9a472aeade18b6cd7daae128f32aadcd4238da1))))))))))),
(br 125
(br 151
(br 158
(pk 9 35 0x3abfc3c864bc5957375b496721d97ea35062e97c726f0f0c435ebc638e9dfee617f03fbef66c275b517848b5320a295702e1c6787eaf0de7a31881d11c3957a80686076d7b658f7cf145a3f512c9a4dc4117d17365ed446be5946512728d38d91a4639e2e11a2945af7f91464a31bdac2a27f573aa2df1faae78ce75b52e8b229cb28dee377a865eedd0ea0e73a5dcc540cd980345c6ff3c59e4d009ac0113b74e722bce2b5b51705b3c3cb68d77146ab8decf1ec4b970dc7cb271d9af78c28ddc5adc9bc58a36bcef77c3b1979cbe373c76f0dfdc3e578ddc41767f79d57377b9b35b46f5aca3866913b5d15d5bc27328fcbe09f0b96139ac0c1d8c40d9e0fd6b77deef3b0a2cf468ff38f09e36cb5e271c7570c9192c7a6f0c8ed647a718dd765f0e7af09cdcf5897efcbfcf79dee3d576358a3876fc2b27c4ee6f3b3c22ff0373fd188aca626946e67ab58c9159e738a82f5c139bc964503f35ca9a4824e356f3df5eef81860d884f63022ae70deefa4854c5abd4f88daf39d0cee9b3489ea8597637f53080c592ef10deaba8c768166f8b9abc277a88de707d5228c444a3fa5dafd0c3170ee730c5b5dea9)
(br 152
(pk 8 29 0x22c8c0b5332a7f2ea7d36659465d93a18164d9381c8b366dfc220b4163a2807724378c1739d6d0c6fc07758c48def28d4e27c6e450de890db3aa02255498aab7ff51ec79ea975b4479e772189c6316eb1f145eb5c8a62eb5b557fc8b4b876bf05c4e7278d6d1b71ec16ebfca36b9dc3ecf01d361e2ecd0d16d35076e989ce354e0f60d2eff28c6e27c551ef53ab5cee1f32139cee373)
(br 164
(pk 8 29 0x4ae614c632e27d9d4ab5d139cdbfc56309ef1714e88aada1da2d76c473c2bbf52dabb18d17bf43e47b9e78c4fbcc6345fecf0feba7d048f965ce4347f43b0d9b543aae4f8763671613faeb3e115db130d3e012bcbf8d99dcaecf6e87837314bae04fd0ec13e25b301d44c28a39c0708b77d5367d024b54a31f44a5cbfb5e5573a886fea41c6e658af29a3f519873d3639c08a63e097353dad43aec04ef3947e1d8dfe988e75356dc62576bcbf87c3c1bfba53083e650747e4651128feb8e71fba676de06019156b0ea5d76651ac7b4d8a807ccc41e8f08bfd542c29a2c6dd6b0935e0621ce7aa09113b87c03816ba89e8d1ce0d0dfee928bd15edd0f9ddaee3)
(br 179
(br 87
(pk 8 31 0xb7b44b3b351289ec35e8ecfe67fa72f87b4529f3c29d39518915cd36dd9703f28ad1a6141e7389c1631b74be2aeb67e3c6af12c35a2b1c3ebfa25f0787952e62d37472a0b2518ca22ac2341de29295639edd5ed3527f08bce25eb67afc572f8bfa3b3fa1b3e3186367a0e4567d8469ec50a631e02c6d3e25963479bef55ebb4567d7e2d2a2fcc92c7443dea6835f42b710d18b28ca3e73a9f7b4085f1a512a628f5335787c5a4d1d9b3a6507f515f28af686cf83e354f81f1e3190528e9a380807a166d48c86128c3b7b417a4947daf2744e7cb27e4b50ecea9e7283f0ec7b4bafc16b5d652bb67cea0f8d2318536633658915e741ccb4147eb5b3c3a20c56e60fff)
(br 97
(pk 8 25 0x23410c6a0ccb3d8acc2e8ebe21c0376a7c6dc05985d1f16df3a5faec8a6515a884a9f53209579ba834f1ce12d784293e1aa138f8042496454b9cebbfa14c21d9d138c632c482514165304c1aac2b128958065cdda788facbf264e1424438c7ad877f208ae7865b1014d8884e1e03eb5883ea7fb9473e39dd1d98766274a2a9b3a58a9edfcbd9848fac6142d9f9f0e6769f0ecc6cf4d1205afd7c0474d6cd7a368e5fbd08c462a22221c21c48836fe73b746dc559d53e56cf5204e460eafbea0b1ddf093be1f97b09f08f46357e9b596b41112d7a609f093413ddb0aabc3d9efa446d987b25be518cc2256d0f6460ec5b85f5d54b99)
(br 112
(pk 8 25 0x6cc245d5acb139072bf5cc3d816229c753e1f58ad821d4d862b51f94c18f5adfa54fe1521c65e156b53e5215a286f1daa0469cdf175a391507232fc2b1cfe9bd68b722af852b7fc6273012fad7f94878c44db15a026f8a846becfe51a9f0e996c20f1f01f8193766cdcce1d88eabc5d2ff473bdfe0fa297c47ec6185567dc5a864b7b54e6f92eca5918c7e16dd9b8fa3639f115eef69954e544b328de9727c69ac46e1f9cf47189979d16f7c62be941b8254e1da58fcbbf17f9ad08b4e4b13e8b270c5f9637174a4a7cfef6959b2c5228abc2aa45327ca7e612d6f581398f6d52b3ca1dec4be451f39bdc6f4ff506f68f4e358f64a7782dbf3cb41d17cd9fca9f5be43f74d9941e1f11bfe83)
(pk 9 28 0x39a9cbe2a25df4d88dea0b3cb67c347fa37d50afa87b27c4198afdd7f4cb3e21cd32e752c89c468396b5b59f38728cbebb5f87847897ab5e65adbf73c1609f39c4ff79827d07fbfe9b0479eefb98f958c3bbe94047fb129856bebb32914162282ca96ba7bace67fa9dd0961f9b8247c5f290f8c4af29bad9e973e814da082cd60fa51b32337463d7df026d6cfe75010f94a6c460b5913fb863541e51bda31a0e1b3628a2332d9e9b2f9281f8589bf51f14b4afc6ecf0f90a1599d08fde63118f35b5ba9b09ff04eca5310e7383dba7a8dea43e8f7f815a7b81bd070ef35a2fe8e6fbda2d6518c236169aa7ca32f896252e565387fd298b66ca7c4651a0a6ca60f53ba8c55528aa5f6254e63ecf2285f31a9f68e1d4b9d46b3472367a6d8a53188112f9bda2d2a1f07d17d462ff678dd5424a4a62a9b2522c78a7f518dee654787dfe2b418ff1f47b9858bbf5679cd882c54ca65bfd1e0f0118d36615308eaa099c7))))
(br 118
(pk 9 22 0x77c54e1fbe07e243e4f8ae55798e3d8adac5ac9f0feba9ec44d6980e311af69b5eb825e8092b48ab1506214b8e116b7a160442c0e2f80fea43d31bed730b5ca39bdf97e6cc070f9ec58074345a5c4d4fc9c271590c2c8a5c51702c25ea9ed3458d03ca6d1dea4945c8a1a9b69b5c6502cf7734807270de5c2b3d22be83f16ed328e310231110ddddaedd83ab118813be903eecc3dc787c2b556b6e8457a883dd67d4fbbda3c22b5e786cb1d2312a698baeccf4e567fd21ebc31776bff809b5e91a714dc31bb779c89cff03b5f8e7a8a84b5eff3d047dda6bb53db321a6e5c9535af07b65fedd0df5d2e396cf67f0f7f4962441825c89d3d398f2b8257e6981d76d73aa9ecf1ab42d07bd0e52d8863a4f420e6f06439f84ba62cffd30b49ddf970161e9b3d8f0692a2c563db1da7172ec9516dd33e3ecf4db4cbe021aee6f)
(pk 9 27 0x34bd005c6f500afb9ad60bb5f2f8e32e74c76171d89bed789da67bfe0e88857808744bcfe73153b578dba7e2a1520d9d32c57844f6614b990065d2fd196314b89c57ff15011905bd5144fcc7010d6e3158c9ef7620d1f9cd7e5c63ad694bfa69750f1cdea4a32379882cf4747ca7f3c0cb4679c223ac2a9f60d175d8c4ded301c6ff41d1a36203b4ffc570c9a53f62a7c1715c559e2473b5bd308c65d8aa7c0769b282e3cf59b04e9a79fdc21138c32170949ec532d2e0b96e792e1e2ba9800589caa7bbe4f1b71060b8aeceb8d2e5ffa32274d82db6ed79e8d09634b40689d2b597b79c6f62c71c8de2c5afeafeef83b360b86234ae0dbb18b6e5ac5a1562246f05c770c79af690105c57f5157431a944f540cdf8bee35d914c25451d4f058dee65f8cb9b4c1668e6c12944a07aa25373d3a9cc7d2eff7aee9baa715e972986a3c6fae2d07be61e113294d76453e57c8f6bb139af9fa3d4f0e337176fc5ae5114a6110b8e3efb13d74c47df81e57160384f03e1ccb2e112f9de03b4cde29a5d4e9412f567990496b5e3461569289dea3edd77))))))
(br 159
(br 103
(pk 8 24 0x116eb196fec2bfc04a49476f167565b4964e9a1bdcbf057d88345cd0dbfa3c05fe4a0529758c8f6f7123fd6b98ac0a2f7d88eae515fa088cde0bdcbb77f8254bdcb50cdc55cc552b465acb48dc2caaec57256fb7ba186b05d706bbf2fcdef719179282ddf2d5932e3b4725ef18461799788392737bed64aaeb69462cf105db2d7ad616ba25776159b88b1bd0c3cbc864d30858edd72afef3b)
(br 163
(pk 6 32 0x11a25e38a18482fc72a31996654d8071e17d3c6391bcb288fb4c2f97675bf80bfc4d154bda38ac24eac28f24e7c2ba725e2e82cf0d9e746765f05f452806167729)
(br 169
(pk 8 29 0x53b988efd545b8f60f4d929be757b5765c544045b572fe765d8280a55a39241640ae638b153b2f77e7d1f4307de256269928a2977171e7347779d98ee49d828e66c052a5923e5a3669726c8cb5dbfb4044efe8f6f9339969b79ddb83d14942b325e03f99ead941c6b32c579cac953e6cd058f9eab8abce3d8bcaba54baa85867fd058adfac95167ccb1159c0494bf31c799e788a9da9da9)
(pk 9 38 0x50a3e4c65f228a863fa56cf82be79d1f5ee5c5171c4c6659e370234ed54a69b339297b99d5ae3c6973073b412f9168be4246b8b80deacf29861580c14e8b7f3976e12457387176794ac806322a4d063e65202659153b67995fe2a2f1921576158b7e88a1f77d64b6613d3dbfaded78197da39de07da397ce5be818f2df9e23dbde773e9f5aea2b5047b4d994ac1f5de3bbd818cad6ac9389762d4b542bbef3f507d64a8aa90a19470ecb2fad079ddf278c0936fab23da2b5ae6553b2480300d2ff4acc9ea7a81e9806f507c6e2c99229592618d7ad76e78cf1134b2753b8240f3a8bd385a3c799be5f32a6c7c8a6717bfca5ae2aaa16678b6895f99329482d178f05ae601fd3e86cfe9141ed710e675bd95995927745c48079d18522897bd9d7c9641ec753c04ce77a2029e30daa7b1564b7f3bd5cc67ae7d1e6567a76d35d8ce16ed))))
(br 163
(br 158
(pk 9 32 0xf552bbb628b9870ec77ff00e710bfda976eb063b379f987380ff5d40f650c52e1e599b1479b3a09172a61a7076d9ab39e79ed538105fa4696f2301548c5fe22e5edd4d80a5b8a8348cc68a0b3ca482cf73ab14acaed4e926117858f0e34d16115c05fee8553a0adecff3952fa3b977debb1880925fe31838d6c1a5c8b8766c28b8ad892505dc77ab0599d4fa6cbf51013e316e07b954fb066705a6cbc5799381ec9c1dc5feade69076e6cf80feb745e17a49f444f7dbd4e1e69ab153be35c607679a03fa59159486af807e932d574b814bd8f4601febecd35be3961c03dd877444d34d068070fa2622bcd81e51a7cf66ff56358c403d1414de11161e047239a202bb53e8b37c6b1edc64d80aadf7a14597d41231637d038f460b2ca5cc44d0b336465e0109afa07f7d37442cd12315c5eabff02ea20201e2f989bc282fa2ff3bd)
(br 123
(pk 7 33 0x739dd0427721b5e7550f8c5544efb6ec5c010ede741cc77d8072ec4634425bbd3fd6e80463820ec7c579801fd4168e37b62ce8bc5435561cfcd834be9268357c9739b78c762f4a71adfe72b7f4b97fac712498555a683ac50c1b85d1bce2e9be1ee8341d4edfc7463e532cb3dcc5473af9aaf7b46b3ee3985cb7f819713b9e8ac716689)
(br 173
(br 116
(pk 5 18 0x68f04be25ba53175ceacca31a8867ab8b98ea4920f919ceec45d290eff)
(pk 9 33 0xa27d87cbece0706ee98947ac57944be7b4b8077f9598f57183c713a2df22add7bc259af3869be1f252308d04343e02f792e1314efd16db86a0e6297478099db20f9b07756f4960332892ddc7039caee20fc49a7c7b9b007c76e918752e5fcb4a1d81f577a0adebce825f10af6b38925b94c4a9a72eac7a07120adea2e1255d5c9a7f84dbc01ccd2b1f1ad79de8f6325ed04fe3adece80b0e7c5a4d0ec92d35162deec45c0ebf66aae963fd0d8a1af4532a6f97f4cc215d1ef43b7d010f874ce4a4dd137cbfd0a1ec12ef1cdf2f9d9825ffc1f8edb725e3cef1edeb4623c4856340cab0497e03c777d0c962dc4bf79599c73451717c6adefb016211b4d6552aa3e88f499d2e2b674c451237d153117453724e83c574bfbcea314dbd03d54469b3a846f7fc7a3e1ed169a5144e59afb2d7d7b6a92bad2e04d33d2681fbfaacbca20458fd5591e15fd0f97d5622ed1a569a08e6a6c15fd31eab381c514a7661597867d28c667089d51e5512c2074b90e2d1583db2dd4bbac5a26d310f95a2e0b4c5e1db919c3b7b4220fab8a7d1e6fa2e2f0f9246355a6caffc7df69844a5cc4767bf80398c0f3))
(pk 9 34 0x62e51677bf0ec96ab80dcefa1f298a9a7177b43a0268e7a21c7660b314a18a192a6c043ea7036997cee8b89f66bac07121ce56d35dbacb4f5170197522f32c55c5cc5947bd49eb387bd6a19caae4b699571db9cbf8ca03971cff627baf14c782613d2ae310918807bb2f81a64ac68be3b09b89c83c3b81c06a63465e1d80f0397fa7b774f6f58570798bf527a29622b090eb744f0ce240c7a0aeac0c928bcb996346391eeefa26b9d59ce0eef67d5fcca318ef4e298b8247c13044182c8f4a730dbb156eeb5873c2b33cc68252251a8f3384bfc8f6344738fae40e7532b6718c3add613e83cbc0d4e15c10bba2d1c823a533382c1ef381a6ca857d645d7da67d63d5c059fcc7597a533c767da494d53e87b32ca62bdeabcf2ce5bde2e88325cf2744eeb017f968bd760b5551b78124e652d0593aeb37c7b4d99d5545febb23))))
(br 175
(br 123
(br 103
(pk 7 22 0x13fd3e5064503cc6f38122ccac99fa1a9cd9a2c566e45b2c3b03ce70b81e616fe913acfbe4e539cc34fb644e53f2e0bf6e539cf566153fd676ff625c20ccb3df6ed350758c0545851a4ba9f558af22b7f19150178fe956026597b45c17513c6c722fab75ae1f)
(br 89
(pk 6 29 0x37f773cf055761016740399155f9f61d61d20178cbda88d31c9dd66f8758aedd5155c69893fb59a5cb0776f1396bce2ac7aacf036bbd403e6ff3a8dc8a971ad561f)
(br 164
(pk 0 0 0x0)
(br 182
(pk 7 24 0xf69d7bc33bfb654fb0630b85df4f6e1cbd3b6e9f96bc74589d5a75810c3b4ec92706d59282a7c2e5acd6759eeeb13f6e72cb40c5e50313ba89d76ee73b7f94d24b3bd9a7cb3d9b64e5f2a2c044ff207fdfd)
(pk 9 33 0xe8e20d161d396f7b496bf8c1bbb0557037462d73b5d3b78b8b73c03f38b44ecd79d4eb687b1dea68e5420b3fdbb7f6eb3a34acd34027b37c8af394cc2658ecd083771515a2e01f6ec41161b26a9d7cc6eff3aaac3e0b793ce77b96bbf0774dfe299b8c7d568e7031900e0aded418b71c443b841888abdeee6e8cd3d7493fa999e563a337b7b5171ace7638c5bef930665bf8ee7501aae6ff60c3f6ed31062718b9df29d50d5716d92227b1570d03f8713c22f39cb7c9b89daa7ce851fcc768d9e60df3851851dedcb5d6dc53aba7bb4c6e2a3bd5324068bb534f2da39ef48065361c0edcee41d077b7db75b4ab93a0e5a9b343b73e933ee5f2b3d636feb6987027ebba67e39e4fe69f916dbd8f5461c27cfec934b2c0f53ef51ce6b7c98761402a6bf2c97741ddb95e7e1d3f592172ab0a39b241773820193e10c2889ea3ab44eadb81ff61b445703486c64fe49fc1bee5a0653ae22da23640ce5bf8cdf1c4b8a581a5a066300fda2b3b8b261ec91ed03abbe453b4b64962b9c557373b70ca18d2d1b87b22868cd5cb273ef9518b8c2e16c9ac6cb15bd64a9d0d9a327afb917475d34868ff5fd)))))
(br 97
(pk 0 0 0x0)
(br 111
(br 146
(pk 8 30 0x33e56b5874177d984155722ccbda276ebfc215862e67cc608c126de8ee571e81536987ac35817196dbbac57a9b57e7f30a51d6a6cfb11f53e5f1ec1100f567ac72ac1e3398ce505cacabab9d62b6263fb46e2d74e57b5a6abb3eeb7d97c07030eea63e0f74f83caff41dc22a63e0f1cb10eaae0fe1257f8ca9f2fb3bae33be8a653e11ecc8ae188caf4716a70f309351711701e1038ab2b2bc2b3bfd81ebd917d717bf68bde7bac67d580c5621c554e33ba317b1e1ddc3aded3028ee073901b3c9403abd5)
(pk 8 25 0x3d2c900b7e56eb257db4aacbff46487ee15aae5cbfa7208152e39d2323b34db1129f6ac656b7da8a5f4cd225c75380a569719f68ee26d2b3e99366198f0cff8325c5630ebec27f1efedfb9c67c2bff3cb3f2da38c59de737d41a9c6af15993198fed3dd7d57f43181c0c7dc74163c7badee2698f418c57cc3fe7be7f674633231a218c0e02c5cc71ed45ba5f79c07ab99a04c767250c811331eee19d3593544b3e98992dcb8bfd1755cabbaa6c3ed78c601828a94e0432970856f4c3ba2bbeded5178c4b018067a2bc51d6f7572c874bec2bf315b75c3dd2818be8b9dd6b7da5cea83b1cce2af68b7259ce10a0a1115a3dfea75aabcf))
(pk 9 33 0xa6d767a0ea7613ab7f318b71bb67a5072fd16fe0265936e7c64ce33db5362f914f69505544633ccec22a02dfc6e865f16f9fd4987e9e58a71ecce2a339fc9a8b036380ef78230a702955aa75ce1cdf33cc68b22f542aea32028c955e838dfc745fe823d75f4d8d731b3959843b7d7592823d9ca918d6a9f67d0732d36aa02147028acf1d11933e745a19c2a2cfeab915e8329b512f9599c42809e3773e9847b2b1ae95f682fa110ac22fb53044f69759278e884a068a9b0dfc200a56d356eb856c38e6149a5f00dc38e1c8a9b35ad6547d03028795be73bb7119177555c3ed74d9159614febb82221454c88ad74d948114b0915eb12ae13968dd2e5f3139f0a2332c4eeb7c8c8f6973cb2d01c53fb4b4ee374b9c3c5988977abf87e9ed5276f045b40c1db9db282962dcf1744b00cf70b3d6dbf30a282bcf9d0ada039243b190500f361597c3e73a0e03193bbe71c8b3b9e5006377c8ba5636eedc64623674eeb3a9246b174becfeedc8ba698608f280e9b679514d9c2ae65e13dfa04076cb5b4be45c23d8f73e94a70115cbe82c75b4ce67f011fd7ab))))
(br 103
(pk 8 28 0x4598b06a3f45edd758e276a0853fdb8a88a5e45d41e9a5ec0482cfef3b10abdcaadbab6c96bbdcf12c978c3e45987b7674a59f41c0ed926c03d5829dbfd2fdd6f7be9ba0ae44aabb2402d58762bb65367db260936052e76e507365ea25176ef100ece3162d64a28276c96213fa0e61edc5ba836ea19e2ab5397c3e4571adf509e5aabada5b60ad65f75b49e2f76e87d0df6b28f7f9dba0e492f663817d876d26276e07155397d0ced3c4f1bddae1fe63ebbeab9897b0139cd982e7de65f97ad0edbfb49e278df6dd0fa5d0c73c5e68c316653b)
(br 205
(pk 5 20 0xcfbf33a3c04eacf4ba8964b8c2faad38b25c6876069d924a4464ad7)
(br 95
(pk 7 31 0x7d8b19ec78b0319ac27f522ad6bf2b31c2cf8b09fdfe8f75acedf52b9efb794199cbc7d5ac17bfcd7597c37169c594dd61dc787712b5dbad6ff5ab3d41785f87eb4c161827fa82eb6787da60f71ada0f8726b669b379dd626976c556a738c3b252ffdd91a7f4693b7599c5e4a233739eeb5c677a81c0c03c5c71)
(br 71
(pk 1 0 0x8b)
(br 177
(pk 7 37 0x53ad8b62e37b5837c92df6eb4b9e3faff3e82a6ceb776e82dae2acfe65f228b247fd920675e63b332df2373c64b4b8145e040711e553d92c59f2fbfcbd9a37b4164525b745e65b3ceab5176f11656b256f016ec780a3eab00c0e0b5df82dfea74155ade76f3629713bde1d80eb24bf3b1428c2c4e34ed2e29fd6e8565eab876aacf031c5a3f6e45aaf4c630c8b1a522325)
(br 179
(pk 9 35 0x38dcee3111c78eabc59e368eff63f4face0b1518e05d4beab15633adfa31a6c1e2a0a298f85a61759395aaaaed9edcb254e4fbdc00a96c45556560b76e18fd9704f17649780579d882c6355a6c3b2f80c327fed3b7cf09c632fa89d4c2758b9d863d92ff6ba7553d85df5a4b02a18753bb78cf87689c6ff41c165f1555b3ddb87f74cf4bcc1582eb9481cf3b3e87c45768eade18713e7c3b2bb7f0507655ed905d6d0e582bdc175b4f0e27def826cadbd65f00ff67e97d853b76e22c46e29c8b542252752a88cbe17a53c3828eb6287ca6bf03f4a722938315974d05139c65f058ada66761319bb1f985f49404d7eb638bc1f9c66ce9e134161f7d38cdc797a40f8173845a2530d698ea2754b9f54c3ec221cd75f29d4ce861f05915570453cb5fbfe8c60b4d99c1faded36fe310217d5914c71f4e9f45ed2cf33ade08b1229183ee675678ac4382c8a9b29b1dce0acce0ff492d4f8c6cf05915373b05e4fdb8271f51aa3827f79b985e3144bb21ca2c46df0a750dbd5ca7f68086ddd602cb0852f4a55b1ca73113b041f808dd6bad4c5fa9fe05016bbda864b89d0c637d29badbf80adf171e5fb3fbda319285e165271b4c0e458d)
(br 124
(pk 0 0 0x0)
(br 87
(pk 6 34 0x2ae14d15faed57179f96111e522b1c14e3f562234d8069c51f5058f8acb273cf5820fbc4cfedcbe016ae029597d6f69bda0265679518816acceff5ae69d83c52070d)
(br 203
(pk 7 25 0x8b178aaaddba9dee4b01fe8685b16a70d01eaade374ecbe788a5443efa796aabb147735597d0c5415af5ac17175a6cf76e1e2c39e67ba8a97f4b83e2a82c753e6767d493a3b7fa7881c2f310518d18b1f62dc6b53bf5)
(br 165
(pk 5 20 0x3962e513c43f410783fdb949ca05b388e2eff18d835ab24711c7565176bdc55d31a05)
(pk 9 39 0xbe3d7eb9ceec1b756f1381d8bb5597a16522b2c46366a5852f829a319656c54f0c6099c94c222b28117d9203f3905972eddcfa05e29d155b2aaefb623665b8d9eea08be46720ab58caa27713eb5a953d6f05f4916f1063fa0b2fa6c97b7053faa223228562f694aaab6597c5317abb74fe365056bc7122cce9f88ccab5b3e0bbe9b3b24fbdbbdcef370d91d15ea7ca6c57db49e2dd3a92d2e5fd3400958b60d6d759745456533a8d6a0c6ea7d7a132adb04c1e7d76683aadbaedda4390fe2b89ec5856953efb2999556bb36dbb75db8adce453c4ee5ff522c3c22ceed22bfdd348237691b73bfab74bf1722ed2372f7b82cd9b7b8c29e5e4b07e9b11a5cee83170bd2948ab5eb789a020b55b9e982aff545ee2bac1829c61dad66cfd56f0174dbad7a0a5ddbbfcf186055db8b76bd07f533bceaa1bfd3d4ad9f411ce22775583c16e716ff6ee78cf38ccb7d55c0b6701511c68b1645a90bd297c65cd83c03ff50794bb78b69d5805f576eab22a6cf12f99dfea252231deae0f62651f0e70ac7d9d41314daa808a929f42e96babb9f09566eb24b24946e9bc77f184a3ee6aa160145004a392bec97440b22c32ac5bb29de71fad386ad)))))))))))))))
(br 160
(br 146
(br 159
(br 173
(pk 7 19 0x5202ff6bb996627daf1bfa5d665e197a1313e7e7bcc748479e1ece5d439eddb5d1b8ed127b857decf0fa7ea1efc23cccb88d7e330908eabfca49c737a3d8f14acc264f1787d3f50e57)
(br 169
(pk 8 24 0x16b58cdab39884ce227cb4bfa189c5405d67223aa7712e67bf2dcf09c6af23c51f0bdca065a8d63cddaf249b3394b5b27698aa89c483385976d4dd499e7daa536f33c4f178a65cf56f39d25986e0dc2ebf1b58a134eb480aa86e13c5faa7c4e1c5c97ef7bd0bf83b3d6f1ecdc49f4629d395bcb367897865cb796c3098dced5fade1b8fb3d4fa81e1f19090c9c417859b3cf3d199c9af3)
(pk 9 27 0x1e92d22388ab56c898baceaa94bd4b4eef69b89c278a73f49f2cd7b94d2ed18ed5ebee1baf867f75d83c058ef6924e4f752aa5f674d4c63d2d137a8c97d9e77ff0de2e3b6de6c92da4aae4a4279310737b6a5fb9450aed1916af8b79bc30977e92c4f72d61223012e25af3c4f373b97cc7394113ff2fd48e4bc1f1789feafa31b79efdf02e6306ee4232a2f7f9cab59da13c4b06f57a7ba3f1ebef6b3949d60d22dfe19574175a12fdddec5b97c56550cb52f218abd12cdc6727c2baed0a4dd69efb783e7a25dd8bccfea25bbe2ad966157658a91376bade2b9dea7bbed7966136b66eaa02ff478c6a7352cdcdae9662c304e917b061b85e654efaff6bd768f3be5c624e25dee31a59eb48c9642712ed149f4d7498c67a87eaaa6c8f626c55e553ffcb2e62f53adeb)))
(br 209
(pk 7 32 0xf852eb3760d54045ef72752d88cfa85ebe7d2dc7fb1ab3d747029ea5f5db1cee37028cb3924561a0dcf1e37e8f078dfac9dac5433fcc80e1a0d2a43f72fdca8f7bcc505317063091b065e6c88d684c26e4f7ad5d9efc265244f67bbde0709f320fd07eaf43d789047d0c96268ddef6145d1975a0e8f1c4ced4176fc4f1efab8c5a4b1dadb75a44e97)
(br 171
(pk 9 32 0x759b64c8a4b41248e2326e919fee52d3fd88237a48996dbac4dbb54ab8e30df811e814681f80e6e7ffd1237e0d23523fc15dc7203c78bbdb19cf3dd9e01de9a9cb3cfc5e4b2989edd69aa7d9f1989a0e7708b0bac051e1f2d18b5415f4a59fef0b2f4f7dfb6c9d2f88fdeb6dffc9611ad1eee8e63c2c7a91091ff436ebdcd1c435ef75968a4f12341cce8f3b80717828a8cb3eac26521f013b4bec57bc59372feabe9dcce13db1c4351e1bbfce85176d8e2d47bded9e3d5a2da792c2e1d82ea2ffe5f9e97dd62b2c9bb3cd45e1ae3017b585a3b73bac48b5bc4bf1e97e2a44e51c437db0de3c965bdc84969dc67cf75876ab8b314e5ee492f9ca32910ec45c987c170ee18c5eb07cbb162d0dc7672b7f60d220ed7113e72247ba9395bf89e0212b5b64e53a313dd6b9cfa1232f08c8cc4cf6312f1d64ce7db5f97e373dc82ffb7bace509489377e5bc2e5ac74982356fa02aa65048deecbb3d9072f37f411b80ec8e4b5b2e709b8c3743325fb3bd07cff4326526a39710b968324cf61315e4baa674bc5f8f99d36cf3955771161d85ccb13dee653953f14e288d54e69ef1f5)
(br 204
(pk 6 27 0xa62f49f2ce531013eafa3cb360c1eaa1a4b17b74f16c8982ee62322c4e8f2f869ea6c5ed227cf964b60dcdb20b88f1487fe691d8e7dd9a05)
(br 107
(pk 5 21 0x3ebda5f733ba9e8b82e625fb9d831192cb30d07b5e597fbdd9a05)
(br 83
(pk 6 33 0xbac4661d275a54fb3c6b68e3d9950577164555faa9cb307b1c8b02aa05deb5cbeff11a3c35ee2acd)
(br 113
(pk 8 25 0x7a73ab3109bf57a456b8f6235567a3cac48ab011512e335cf55a7198ce31979d8ad94dbadba65a0b3c462633b7815ee1fcd1c7865d68c89da44f412fbadea27ede03a9e057b87c12567bf4c2a91d6676cce1c64b8aee7138cb3c492e0a090ee904a9399dc668f6798b39cf6c3bbf1f4e33668f1c7173b8bec4e709a332b814823e2333c63523901de8904ec7dbccb1919b640af943e9711b74a4f13b96522bf1d9ccf5b75638c13d6671955b5e7a7389d9a0537bb35)
(br 175
(pk 9 31 0x14c72547db22b9ca0b8cd2f7e27122d76fcb471339c80e2ba2f1e71f31b86588099618951ef8b90745f36c8a9902ee7fa39c55a9f36a298dea8d181f01c66554c4eaa1d017d1698cc7dc38df46475e86e7395e35248560f0469056c8af3da6e1f3d249af588c0fb1efdd682495bded613d33c14d980b56ce9a98a91499c66a731015e9967c6370ab9fd0f809a93014b4f4c5b61f155f073cda08fa9f58d851ecce0f7840720e83a4172ffd3e95e20e075201fdc611f7d6147b3314918ef3ee132c1f23cf19f876d541da6f6f0449edfc647382e1fdbf98e1249712af3ded2dee4329d0dc5bd6be317583eb7dc839077a522a639d33a32e301339325ca45a3e13defd65dbafbd81777916e72f897b65fa744bfbe0c5a52e4bf2fd2c9c692789bacbe8b9c6070c63b77f534bdc9206db88f37d5a02aa8f11b5cc5ee292b8c9522c1473551ed363282d7312ba424f37b7e731d9f2b664bd580ab787c713bcb2cd433905cd9af8d)
(pk 7 21 0x7d271bc884f42a7f08cdf41f5397426c4ae99e6e4501ded7729c1f2fc997555e20ba3ecf1514a28ccc60e39c034fbd29e2653d953a1df4b98b34b6653be8094fa75c2639dddaeb3f507bdd9a05)))))))))
(br 152
(br 151
(br 126
(pk 7 29 0x7b99d547e03a0e358dfff2289e645d328747b3bb75aec54b8160d5b267fd5863f52ccb49752678f6a86a0ed73bdd9070d27157fe41e5cb33522b4d3352445a78d7dd056f3bafc3a7a1b44a2aabf0da7)
(pk 9 35 0x3163fb8ba26a6ca301d171e5db19a9d9d3d2d0a83e896c1d578a8edabc072d77c25dfa19b8671c0ba981db1388ccb587914b7ee5361138cc43b1d9d13e76b3f9b353e2665a18757e0f17688b798723b39d45a50ddf674b54fa9c6d512efb3ab031f76915ca353e644f8af674071377ea84d7e6ec1b6d07516a03b155b139ced251a1a2e27cf96a701ddf05a8d5490a8efa21d39c35dc3daa77559a8ab8c41a2718f82b0e79fdf883b95ac1e68d06893f1d07eda2da8ca24d8f80e5195cdbeb3343a642b87db6ee5fe0c0f01f37465c32e5209377e1755264107b179ffc5f5982d8f9bfc33105c0381da74ed432d0e82eb6f40b9cb9cbf09ff7db21bdc5d51864111feb16d872e4cf7598f6ed4fea21edb65ba03bbecd0ece3692d36cdc332ef384c69667ad5a648e379633350b6ee545fbbbce6a03a189fa70cc136ffc41b4729fa2bbcf09c3f91eb67ae914c3dba627f90fd5cec19bb9a39f3c7bbb4b6d2863b33ccd0f5e51ecf43a83a0b489e5c55821f697af5a9))
(br 159
(pk 9 27 0x7b220b8c544ce8faa3eeaa8c30716bb3a58c45da70650f9ed8aaf51eb4371f0b651820a72a7bbeb7a9cbee6b325d7ec220c1ea2e62cfecbc5383f96aba4953f7e728db996af136ab06db4b87cb373516a1eec499943e6a2f193d2a2d19c98e24b28c30cb512f6ffc15c62a593df6f71672e0b98ea7ad07dc8b7fc2f2da787337e0e9a31acba09fcfb33df0dee9709732d6d32c4d673b66a69b6e6b0746bfb15d84e4db68c560e4d4576a70fe20fd5e71b6640b1f25c156d3712dbce3316acc1f2f5da9c3f9ae78f47120b5392d271662cd9c54f4622ad42645e7f33fc9c2758a4c154862963159b6cd4057a17990992fd42a9ba1c527a6af385ca26af793ad962d504cc897f70cfb7ae79c866f3b0bde1b92d0eaaec9d77b1c4b272fba831789a9fb57d85467ff2f9dc4c5f442f1359855f6bb6c92fd44b1d0cdea195985ca30720aabd5486a17cf5b066ce327a029ad5392706e26d4f5527a99968d73d6f3bb6c2b1784d9d66339abcad18b23)
(br 111
(pk 5 25 0x8c58f9873cbe2a5183b5e5922c0e861a7aa7260f7bbadfed2f39cb34a6827ad5)
(br 87
(pk 5 15 0x770534c3157f8dc162f6694d1e820f3d0d31)
(br 90
(pk 6 20 0x1fe338a4d67fc153e2e8ffaba4def3a338cbfbd72770dca80a3482646296cf4585d392f5b6ea5de7)
(br 215
(pk 8 30 0x268b174cb38d363db0b1cdc41603b3ca67fd551694796637394366a08684c3e2498d17bc7be1a2cbfcf83b771dd692446bb156108ffd47d4233d8a2623717934506ef5c65322f9e1a1ee7246bf32c323b314b57fb2fb18930c9989345ea9ecf245c6a7c5daa138f3d41b8fb9345bec1750e3d8e22dd1ec72c8dd9e3332bb299c60b514159ad8197fb6c07f516d122cba1a4c5ebbab05b7abf15266f82cdc44e3daed36c73b9362dff845563e4b193fe094c1d71b6c34c51f070c58e3db0b49e917cf55677d453f57766398ff8165435046ea451f51c7569de7)
(br 107
(pk 7 24 0x1ecc758e3e722dbff54bb6d54341f7a6de1299aa88cf76d2371a9cbac4f0287d833209bdff1ea4cd73c06e6432f546ab3df6b63dcd7bcaa3a6741d2e0cbed22b67adb26462447b53c97eabb2c94c6ecd516e9a86b8de7)
(pk 9 34 0x141968152272c7f9f6d9320b2fa183b67aa59a3cc53927ee551a71833efef2fca43b7bce347c1c592ac8953ce738e2c8a80e719666a67191f0b2670faeffd9d1ecdd1949cafb479962af7aad15b4b9f1b4bd4583b4fc9d62b51fddef77d663315d48b082ebf2fd6aecff19aaa233a905ab64c47070f665a2b9c82e4d4fa6cef09ffafd76a1c4ec23e2ccba2d5db1d562b059c97105ddf138e2f79dc6496bf03b6c0fbdec2f945aa6fc8a7a2a3dbb55771396d472e2dfc6462718b3de3db1c3e247deef8ba7273876db517f8b63132db51177dd2ecf1c498b6a4cf8b158b607862d3de19662b8f4c576a2abdf0454b6c5b16274ba449f03f9c88efe9c7a3d5ae307f77ce74fa82967076671063dbbe5d09d122cab3ce466656114c1d8ea7f50872307fdcbe492c88b931547a89da5977dee490387be2fd4c94c51f5aaff6d9a86a0d3c1c86476a22dcf6611fbcb338d6d1ec70f81983ad937a19268ba52ab4580ea7cd3fc1183ffe0adcb546752a22c951caf8a4762f88dcb2d61185ce734a2675a2c828fdc43b50e5f9ffbbcef432f8c715b37))))))))
(br 173
(br 159
(pk 9 23 0x3dfed6d6c8678af79ae770f8d69b53e64fbcf0cbee10c7e8f637198aea1ccedfcbc627bf145edb0f9b79e3bb3fd46519599167a2a7f8cbf562aa1bcf5b2fb670f8ca578b35f0afb6fd2304bd4771fa0db6d6da093a12962595cb6d0e367b217938cb193dfebf67e5ec9d67a9f6380b6dcd1f8a09cbe6c4327f727833c508ccb9a3c4f5f8479e2bb6c254c7afd8ae2798b985ece7a3ebb4fac4cafdb2dff4905f62ccc8fbfb9e1e00b48ef19ffa9f174f7e7fd1e896d8fa66ce07acc33eefe9f765ef33a6fd403cd1e6947bfd1723c49f7e534ec9f66647c3013ebd6d9666467193d2bcb9ea7ac52d9eec4cea40f3661ae97db52ca5071bc8b1af8337989e1ddc4bff78bab7bd46e1b9665e48b3c5e665cfb1eaa966f52744f2b77824c4d98c5daef7ee192a97b3ced8613c6e6cd6cbf2feda4e89651ced2d8def79f89fa58d1db4fb36153e9b1bc249d1f2fc13eda96f95163793af7a1cf7489eece27432c7ded78de4dd16b89f19e9e3b8df0719cbc37e78cea41aeae878f79dd889e7aff7a8be65ee27c5ecf41e5c2dacc6f31513d1b664a66c8c6cdeeef1a9adb7fa319744d7db306bdb3def274a4a1eae9b6f4f8fe293)
(br 163
(br 111
(pk 8 24 0x37476bde18c7299df81cbf12862f8ec774b00eb8a5c2ac113d8329a2971259c3bc519ded4da19c574c4f42576e541297d175fe27a5cace70ae8bb01d4dfbce839a57e244fb4750e67cf12c09525f79c070dcf199507703b5cd99e87c5d14af8ad14b98bee9a14fea5cbcf79077f87e2ddaf489da3360c4f8bd7e0e80f44c60e0f6fe82c520bd7b54381fff8938e6213e66cfe6389bae07e3302cf07cbd9ca7d7c8b94953663de3b2d16ea7b3c3f9b31aa695c1dea3b35f686dd48ab6ec1b1c072e8369cf541d9ea44493)
(pk 8 23 0xc5138065c5bd234425dbe5fec4d7ff5366725d24269d550d79c33ebb3c921a461ae9747703dfaed1723c4e1dbe8904b5d7c09bf1974d6e924bb523684c47890d01ccb1987f3c3bdfcf78d2268e7414bbcb8835d9940719a6cc45609765226045f678bea59c34eb87aec3eb3146452e5e3bb3daedfc6626678f892359d1dfe84cbcb3230078b92424f0ecd04e7c236250ece33c78bffeac674115c9ffa3c058e5994be8ac57426be5bca5a4051e59bdfae2f9459c5152266915b36fffdef2cc69b46a8a7a140e7429ed67332af9cff232de6707bdef3b088daea2598f84d106f781eb35179c465e107ff6bbe8681c2329078098a5ede0cffd9673bda2b89354232f2ceecaaff13b497c483cba20711a2cabd))
(br 171
(br 119
(pk 9 23 0xa142ba9643598ed08fbdba6cb75e8b36718fd8b377c0e1db3d3f394be19db741c19f720ad7afb260fe11be6631020fd11ef395b6e6726ab01fa0152a7b3c77fdc0e379f0e27c384db7fbed9b23286771ba9ecf0aea5b6ccecf8ef17aabd99682772747a7ba5991983f8576c767808d94fc46d993a03f44b17968dc3bfb2ecb497544b3d5db9c65bed10af32d05f7b6314988cfb543a73b75f602a22f2d861e9339def17b3c5f23556719ce71cf36fb53d0a22886b41f4b263bc8aecce319decf7c3099edbad94daee2e6bbf67d021e99aa1355a21b84405f677521bd3c50a076781f190897d9e03935d8cea437a21dacc488fa89b309fbb3c3bdbcfe2d168b34b26c2489b377b1977c96dfc0e373673d7ea796d3d4892317f7922d94da9ecf1ec9687ba3dc9beaa808dd77447684f768321966f79b3319df7700bddbfaab0a9e771d8ee137df6e9f)
(pk 8 20 0x1ba3f975ee33f6d54ce4c0f4e9175a0ff5bce2688398c5fe9b6cf2308ce1c0755b7466269dd36cf33992a954ca7edb2d5145c697afd562b5b4675a510d17ddbde2def65fbb44d3f8cdcaa2f7fed82674744a4ff235f944dc52ce2dcebbe07068068a2867efa443f0c039fe632fe19907c37047bbfe4e83de77d0d2f60273ecbdef667d51293d989e1dc7bd3ecbc6e0f7db74072d3bb3aec3e4b4104ff15ba64bd04071992df64631020bfe83db6c7410131ab6794a8876b3))
(br 119
(br 187
(pk 9 27 0x671be7b65ef00a75ae876d2b329ed2071676f3ec1c59c1167440facce77bafda59eff013b914556f52c26520e5f1d986e8a2a9b0accccad1c05e8ce933d4319d073332b3c8c50ecec732a59dec65866726896339598c53541d857a448ce4ea6c158f83e829d7d0ae9f18cf49aa98ea4cb1604b55edd1046e4c05b309a90c79e3b80e1231de507cee462967ab1dc4e71f09a0720e7a8a5cbd99ed92081ced00f5a54d6100f9fc2548b3292306f178395517fd9a4423297a292cd059e23dd33c24ca63097f43ea2656c8f5488c8bff760dc2ff7857563eff13b04c5a2f71ec1fd709892abc2fe6d2c732b0aec5db667393aa793f26d5ed7096db857aabcfbe67bdcad232d076e2b1fd2ec09f75402a44fc98763daec65d70dd66c19dd8e371a2197f555e32ec632f4b98084dce695da917eaecb1)
(pk 7 25 0x9f93c7c96b7a0e86f73df2ebf33933df8405767389da43327e4fc852619d709c5c6bf5ada19976cc5f41f99cd9c76dd93f48b4fb8cb23fa3dff46623cf19f6d4313b48c7aea84c83a443bab5b517696787c4fb620eaa662b92e4cbbcfa21ca277e620fd589d48eb627393af7434b89d1faa89f9b9f2ce713bdc3b09dae97f59e31d7427b653dc4d207))
(pk 7 19 0xbff769270cc3076a66cc63d619d91a5b2a7d7ef73d9b5e03f65cd9b68669209ff5ce18fda3addeacb44bebd7958319b09ecc3e1fc3b14eca08c89eb6e795627d6d3d24d597daf22ce9ceff553c389791bf18fba7e39d68b47639c093)))))
(br 118
(pk 9 29 0x3e89fe67a24983f7bd8e1d6907fcd2c37906b19ff9e5589d39deef99e2d279a2af3131ed070f9e583f615ae1d1a3942c263b1eaddf95603a6326d70d3d5389058f56ddfb7855a6cef737e13f88313eb7ac61db1013fd94634f04876ff370ff7ae69b33df8dda84bcf09994428dcd982cc4d7fce7dc5fb966b989f77cb5633fdab3deef7c31366bbdff10ec2e653117c70b2e213f91425e8de2b4c93cb1748ab19ff567d4daad2e21c8a2bb12ccb7f309fc3c55ffb4609facb93958353df43c986113ff9e41c830c4bff58e454dac6598e80824c58e3e2ac9a48692e1bb35ef3bc969f9246f6f72d8913e378b6d70dbf77026fc4cff2fda4636f37183127bae97e16ef96fcd0f0f8373b98e96f7a9e77bbfa52edb777b05b3abf5a298ab9f93add77b3b9687ad8966f2a025cb743bdf9b8d38377b394eeceb75aeb5cc5bcd5597f2e54164b9bc0b9b367775b85af99a958b07cc75b1a6ecdb72ecdddf3d7fadadcc25d197e52ed7c3b26c4187bfb076b8244d3b8dc0b87feb09664b17404987ae59c12addeed7258accb0cadec6a709c58adcdcca86ab458b68bbfcff5)
(br 114
(pk 8 23 0x7d2d62bc9feebd6bda51e616a13c70d15cdb3d3566fd9632fc77fb05ce8fe86ec2f487a5df2de7d9dd6db2a1da5ef1d85d5fc8f2b80b93a7797c48d1eb53d775c61cadbded286d7a3c35363efa93669a83c576efb81dfa0dd8b8db66a260b6db9be8f6bd4f8b0496cfbfaa603a5467875f4f6fc989f17b79c7b4fda43bfb19eb7dd0cd9827fe869ebced79cb10744fd44a9edde60cdfb6daf2f19fba7f9339952ed4d171c4ff1d9f624de9ff7c9df84b3cf765ab6e1e9cb3f0ab6fea6a1519faaba195fde717daf531e813eff94e451929b5eff2d36f3ed667ad6dbd24795c47dadbadb3d0115cbef39ec5bddadb612d25bd95f1cc22994fedd0f10efcb6cd011354f05cb5df6db5e36b7)
(br 102
(pk 9 31 0x5a4ea7ecd2b71f059563e843fccde65249cf5cadc17ee55ad9f4bffc1fef98809f4c8d617acd163feb7192d99cc4dd4e04f7dff39bba2d4e359c80ad1dcbdc63ec45af2a398cdf8d1c63755b98fa6f2f150d19cf19d1b3adf5e598c988bcb667db3ec9d25bbda9f0be24b6433bdb2a1cfbf715d3a21c960fcf2c6e3e2db387963f166cacc07d4adda8ffadccb328765edba1f1bcce8b2482db69b1789b33e3e3789a5a796b7b33ff8dc6b72620c4d6adc578f89ecebfcfbfa7ba74ffcb321916feba1169cb14cb1607ecfea16cc8bd66616a1f5b7ff5b8bc92a731458d7af334ce378f61de6f405cdcd74e4e847163a5d9e2409e6319895c2bf67d866cc3b17e24350c6fee1b858e6555bad0de9e13d9efb1636f3fbe1ac08643a1a02f75b2b719598566cbf670c9c6f4376a60cce6f8f)
(pk 9 28 0x189690dea3a7223c8a3a13cb5ea3affd733ad183b8e0dc74ac341d0ed8ef95ddc63527c48626b5f3383e718767424e8e335eb78659991e81f5bd58be0d2e34332c76d6251e670cf7d56d7d3e0f63abf82e7abbe77c4f6b9b3394dc3b2fcf8cceb7b5c4f9dd4f1b876b65c1f32c046d6e30f8e9c9a966cf0ae3cb1e298aee30fa809e9c82ed96293a8fa7cd99ea4f8246b5eb7a9f163484f2d123a07cfcd24f8631dbde728b3553f98e47756e6e0b8c6f9471430eddf3397f274d5af2cdcd4cb5812d7966d77ea1db2c5391fe07c3b5be8d8a59a9ecf393bd698ed99cd9ddecf5ef9ef9705c623bf70d9ff9fe4fe3c49694c123bcd287009b8a3f1df8f2fa9f39679a804f78427f0fe6599cef6b16b1d4e856e38c9e838ee10faad765f1efa9a966679f83a34a60bad8174bb0a5e2d12cb24ea2cef390ee5c623e12a70bd4c7ace679acde1dc47b36bab4a6244fa9eef83bd21a157a2d8b71aac772594cce59869a8ef566f2ff9867dc7196cd4bc27496fa31918f77a4710dec6f9448bc5ab687ea23dc6ff351be686f5ffb)))))))
(br 165
(br 151
(br 152
(pk 8 26 0x12239f98e75ac575a2c3d26a25a0f5b36c2e1969271ef15affd411a2b5b483e18e312998215e26599c67a6e679ce88dd1e3271bd4a813dd82ce712f582fee86d36baadb671b509d9a5a7ac31b8ad50d996cff6cefbba45ee78c87ea718b43eb6436a73c18f45b0c4d5586da2aa2d2b9310db64c2e558ddee71b17345f8c3ada9e0bb3499d4ee8f60c418aa88e81f41e1a648cd8441b473bb34e51ed1690e8c8ae0bc1317ac4ef3ff86e273711ed4f94c4d7ed4d7302c56bd97cd3fe6920e4fea7a82e1873faeaf3feaca2b61ad067e8f5517b1548b5c73e0d1e9fafc35cc27ff0f128dcc1957fb95486ea1bd669969bbe530cb56daaced2d15e35a702ea8c526db268d7ce35598d73c353234c57a8dddf2fdda880b2ba923)
(br 166
(pk 0 0 0x0)
(br 170
(pk 8 29 0x2e2f7bd58c4f53b47149ea9d1fcc52ead93757f0c8d141d52a0e94b0dd8cb0a88eb9554c52d4559e5f34eb8bac2a4579244f1329aaa3c874e67bba2e32155b06b358a1f3bb5d1e04aa26536a13eac2bacc1e95cd4f192d16efa1dff34a20f7e5599fa1aee69b2a3734e78af2fe78d4e320e93d2bfc5607f15793a4bd2c5079e37fe131498a67e0be0d6b30ad62d3140db8a9d7a2a4ceed25319fd3cc7acf2f9f54eec73faea1761f5b8e8b432da7eff1cafd164c1f3baf8f58f5613c2a41ee3a938d564e293d0213191bfa56638c77c20b00ada70eb4efa2757d4732d15d760b4782e3a7ff7d8a599a8d5cf759e12ede2bbbe8f26437aa98b5cc63328ba4945c5713ca64a266abb7ad50ddb)
(pk 8 17 0x7a9bb7e5b55dee1311bd435cf14b306a1afddf719a6865fea9ba125c5eeab97f9f946d6f577fe9777e372fedd7b8342c1fddaff38cab93f618754127b8fec51bdac770cddb1476858dc22f55123d237235fa2c02b36b8568956da12118fe1bc32fddfe61bd597e5b69bdd565fffca202fa497b8ddc66741f08538edf0c945b32aad35582c32046fd0601bb2ae9fd5e835df861d6d297f0db643a20eff96b8b8f))))
(br 163
(br 158
(pk 9 30 0x4ceaaa0d526a20b4c5fcfe677de879a7de7350a352234ead6404d4e62655ed174668ba20a83798aea89945a96620d9e0d3ecaa9675ed174263b4e51098392747ba2f382946ac3c5d53808ea57069545f306dbddc25f3539efd1485b1acf28548b09643a8b34fd30e7372612e94e040f598bef403526a012b47471877d89c4f9ca73170f496cf13e8ade2fe8b3c0a827b5614548d67d84661d017eb3a493ef4cd59f07056894bb8b787e0c61ce50c96510367a7e7382e4f5c7bd8e1d7a1989d7a4b390f34fe8080ffc6387899a86ade160b3394cf391a1b517125e8798701e9d679caaa1fc6b87e9fb03f5f8160e8979a7f69899dcd2c39ca277754ed9138ff0f30e27c19cb8c2672fb079c401b3d9a2f7f9259f02d5898d3838bc6874f48c8380d76187258ba13fef306d72cf17e4b01674ef1bba179ef72acc1aa4bf7beac146e87e0cbb0b0cd4ee6547875f24405f7c5cab7d6b8bffc1a0be4517ab2316c276e82a1a2de84e7167)
(br 173
(br 111
(br 105
(pk 8 30 0xac4b68e26668f6bbfa1629e1cb8bbe428a607df95a324755a24e3aeddc7e8449bd0b3f954a91703f5f9c92a0fd4da24b94752697e5d2f9e827bea3d360f292e26eb9d558a72842a2e31a506d3c3becb522755e55497714fb4270e9713d5f7f1e7c318183ec197855fdfdf6e8b70937f03392d1630fe967203f742149be8ae52e5df99ffe30afa8e1defddf16efb417f19caee2037bda8eed1f1a3d0767f089c9cad76a38480c439259fa468014a5eb3)
(pk 9 27 0xcc12bf049369ff9745dc994f5213cf1d4a7da3b86e9117772e8a419bbd136e29515f89dbf8dbb49e8cd8ecf5f0cc4f3f8eecf0dab07d9fd9309cdb471147a8a55f15e83b7fcf2fc98ae68cf6e0ccf999172eb097e731e0bf452d5148abd1e678d00eac662468da3b06cf8cded7a0929110f149dec78712f7fc091d49ebf39d8a03261246d52b048f68a3c08340d83a5174bc4a15a91dc5e35bf9240f3333e044af40fffbb0945f83456614c9e3d9a4be5c49f8be3693e247734e0f145acd77cb30303cbce70f69412042bfffa29806241a946b4d80a3c4ddfb15f662bee8b06adbb1d1e024cf5545d2a04efdbf97b5da9f0137d56f6b079f3071718d450412a477131a67c25d184c973c18fbd84b065d04b12c577c5e2b7da7e0f0d77fa299174a332a7a1309ff1f))
(pk 8 28 0x739ca15c5c6627beb349b5f67de71e5856bece15e633ff4d7b4efa53fd240faa5120e920f12d51a1b8aa89becdf2d0ae8510f44a59d4db06d1f14c5dfca2ff0232be92b7f15bdaab76512eefc7c256b83cdc54845a3b7f017f87d553654291a1f48835cb248919d660954b4739d9ece9b88af79d7e9b41d76ee296719d525645c3cb72a9ff0e5c5d9d5f87c48a2957eface89a122bcc67d29027a03e8a0e126715bbe7aff5f16f8ba08becf12f399d9d6b9e8d0c560e3c3c24ced282078179d762b81ffe9227c3d17d2933a087d675655956922bbe8cffe25acd5424579be52467d8488fa56981fba07bdc197d7611142be9eba157e3d026708d13affc7b36c22cc99473c128fe98445748bfcf48c724a7bdfe262319b3d52f))
(pk 9 28 0x3b984fa5a2dcb2116115a9fcd1e527dff1483dfe2b361ac9e0c71283151ac4f3a87c670999c3e131d2dbd24ff8f6a8a4830abb8ab3663148a8d0a4ad3936d42b9e2f9eaa978f747398d51ebb2a20e0f05a9737a6719ea9ccbd28e59ccf59c5ff6fce3022115fa2c2a4a20457996839af9e82c717dae959d29f4cd71a265fa8cd9dc4f0ed350c47e78d289309fbf99f024af78929da89524b314966165104a90d2301ad48c6b7efa332f8464d6fecfb3a0d24e78463a11acc4dae7d0f245aece510230a4d52f148483cab230eff8522f0d30e79f6d6fc4a069503f3e9b39bf2990e5faf9ae6a1ac3040d671129c5e0dbb38daa69eb2ff7f0b32f022d0d3561262ec1f7f1e2dec6abefc6b169b2f9c8a468d43f199534d597e3e06d3a74ab0f17c08a7bf01339322c5f2683a499ec2b7b19bac1b074a0ad9cbc271f44a213f65d64fc9c671d53c5f2e809073db7f39c11cf9287fe85615b385ee5ff0e5a7eb2bf38706af898353a2ffb42b2ebac5f69dfc5f022cb5ffc59f789e60913669a87d562ebe89a7feb925a39ae5e2ae303)))
(br 171
(br 123
(pk 8 26 0x2fac90d09d4789048bec905bfcee015a1e910f4be2555fe72ef8bd0d8a359f8f7d7b70b6c922de32ccdc5af5738340d7f070e8dd04b2ff058a8f65367a3ced25a2d64869dcb251754b305de21bae5e8f61bfc5406372c96a2e96607c5ada777acecf77ab47106ef9dd0cb29145be8db25fd853b628bc6e5980ce73c4c80bf53c4561a2fd13d432468f74789bb09ce7a9ead2980c04e1cf6662d925fc7c3fde23eedc7beb)
(br 119
(pk 9 29 0x3f0b1443e7396844f18dffc5f0c3666e9672aed83592f70b7b712435f0290deefb6e97b50a26b3e65292fbf8ddeceb2746e522af389076756930a7df1cf7969e3565f8ddbfbe854c9e333c58155e6f075a16193c6ec5be2e83116b2498c9eef1893fca57e26d10982d0d36655515e52bb5b4b708b4270c55db978a1410b17ff058e27fc325169b98e64f73b30dc562c8b8b42d9cc543bf0fb305b68fbd0147b15e6fa2cf10182d3b22e94fb13673ea93ed6acc7a41ccbf45ecf639f602afd7cf476eee5e11014dc2fb2405cebacfb033ad6f27c7ab2426818d182fbceb2e93f316c92d716fb05c0bb9c0ab6ad1ebeddb9dcb42544f64d3b0982c3e945ad9489957e41c0d649e33b70b0fe2f82b0a76c72545d4d576c55f6e52aacf8f62e99c2a0a7d2f13513b81)
(br 103
(br 100
(pk 7 23 0x26c4f75a08d648afd6f26ec9fb275a673a1bcb2de3ac1932c913fe17a53fc2e430978cfb5920bbc44ab2504246b0202e4cb37de3bbe16a74fbdb73b7b24cb135e71fa1352567049d98112f1bac92d638148c3776f1604e39b6f7ecf90de27b9b964964a7522fb1c5831d982c46b4378b2501523a149e0aa9820f1be222921c0465079784d65d1)
(br 105
(pk 7 19 0x49db8da0596f631f6e37f70dce277df70c7d85ad0f66285a52a89b53b78f21aabb70f2ded8e73b751e2b7d130283d66639661efef9cbf1c8589a53755dba9daac8f870509277222fcd8be1e7bd920ba92c92fbdc92c577c7fa9b7b1fa163d10a6c976e5c45a0a2b3758a6413269c5453b0b7bf2df0ddf4e87105a89294c582ffece7dd8a12efaae0ba1a2cca8948d)
(br 90
(pk 8 20 0xe4ceee86f0cb51e3939c0ff47ed573dde3ff3fd4549db9c96e9891bf2a5ac53bb649649ce171ce78c5af102ac917b6d7f8add2955da6f7314a6c90b364ade5c4f10b8e449e377ffc590d09307fe889172d39d85e9d85ec5bf098617a766dff82fbfa74d3487db93baa51fb30fb4aba9a4ee831295e19fd3b75112592a27b1260a3cb271c640887f58ad31901599453b2759d2497fa63186a6c4d0522388a85548ca3c24b38b)
(pk 9 35 0x2ba2b246e865a2982b786e52d32d02b0a42af8a4a9cef686692ce8a5e22fc995e6af384fb705aac4616c17d3ec165ff6e7be1bb89e58cc2bdb2d1e31205d920ea91bf44981757fe2fce59d05aaeeb6282e5a86db6fe33071a1b6e16dfc660e9452fac282de776edb5062bc24651a233b30f152a316518f0a66ca29457a8309148d0eb6d6488eec4a2302b4c27ee739eeb21e5ef9368b6e21b9347b84516eb595b4546837bf86377ddb226a84c35e705b0673a0e77d543619aac95117d493697082416ef89b912c90bbce2a3da968ebb7d9e77b919f76c94cfd11d9a2d1eabc73b775b081541be8126c4d661364ddbb1422fb32e2e4a4665459b8a0e5ed85e7134c95751c559f19b06b682c61231a19c73ed662cf471e72355cff1d77b2feeb6c8158368e8b2cce776e65fa5ab25b67da25f812f))))
(pk 8 28 0x7f9649ffa3942d596dc68f1d761d5b4ab45d2cc384d6708c89da723722fef0f82ed91702fd13a56eb1907c5533bac53901aae0b9656f0cf5a182da38d036888d83592bf0dddaf13475f86c58edd64e8e5926e73bdc04051ab467a2c8da38cd9f592bf48bfc02c5e8e9896eb2d306fa1ba5306465b5ef018d394dd19e454714915a0a33859ba91db36e1acc62bc5f6edc353b5b466c72cdf554bf1bd10105d78966b6beb0664aa78ffac96db5))))
(br 123
(br 175
(pk 9 28 0x6dfc99440af94eeec715aec18c5f10678d577466abc78cafaa3c79ec2d758e35562aa8afbe50fe27aecab4ef42fdbf965164b2d4ee9c1c3e0340cc9766393898f1c7bac36fbb3a8b3cb1dc584e5a18e2cd321b4ecf8ad172d3dfa6a2def438c369b5cee27758096b0fa94e699d7e80c3e1a29d5612ae39a9531d444d856f759e1d1e35861f69a55ad3bb348f2bff03c2f8df7a4c543ebb05c562706d16879dc3ff4f5eb01f30ee1e538f06df391ed6c905f3266eebb0e8d3a1fa75455d6f76ba67e380fd3197a3522796d1dae83b086454d1d8e8bfd9dde732d0717ccc035314f0bae3c158fab3dc8fd315e0e94cb44ed913daeb1dee2ec1c7872d7b86819ed8bfd17c064c737a030a8d6af17496f702075050dbba4e5488b715c563301aa97c6b7b9ee4cd37bc5c07d4f718c64578089b745556eb13cbe2bff23df59f6482bd92d7b7)
(pk 9 36 0x2c95a869101868bd9ef392d161e7306ac92c9a7f6117592d575b5168603f686bf41dcc2202c51addf35458934e268189243d117b3a796ff1505932c9bb2c99925922f20c5991f649ea446e38fd1e87f472c93fc354eb706010be1383a61f86c1aed07175feb25f487575b4170bd2cd51638bc6552d2982c6ee70cfafc91432f10775a45972f76c887679e2271a3753c2f2c80ce4085e5d0f592ffa25bd83deeafcb36ca44c390fedf29cbda9d08b081ef11ba2e2eac9262cd4e2dddf2fbfc1682022b7641da886f59d15352cfe82eb69a71638cec556389a3cd411faf5171bbbe01ab9b37580fb70f4edc3e0b8be99428aeb6aec2f8b0bd2d0555a68e2f71582bc11eddccbec73d39dba51ab4e0b3b72b1cf173c46dc03260f90e3c5db817fad273b160e21f6ee61f6bc107ffd64ad01f5041cdd7e5ed85d6a79b8b74bfea26f38e7e6b7a2e0b7bbfc5e02333aa3c6359269a9deaf15aee45a199))
(br 119
(br 179
(br 87
(pk 7 22 0x1ed29a2fabf6799c574685044dc52e507e21c2769b4e7f735a0087fdb763bcd26f654d1ec9055e862bab694b657e5b84449bab5bad7100a3e0f8885a5216e66fb7f089943f194ec5acffdb8bf0c194a335b53b515d867dbb954eb3014056726ff)
(br 133
(pk 8 26 0x1685f763e490578fa88bb1ffb5f73435b58a3ea0d36337d51678d63d89925565f4a05d0492c705959f59441e6654d9e2d3584df05d383ea721c5f02d6b9875a3924ca2eaeffc265989f759954ebb5bc766336782c7bf9e125320449b0a9e7619022650dba272df79959f2482d4189168ca9fdb27b35bc7b5f5d9293bcf33cab3db4d2f6dd48a6db34e7596925760b53f307c94ca5f26d6c8ad41beafe04da98fb47a5d65f1983ff47b25132fedcfb63d5)
(pk 9 31 0x54a7afe05db4e55f8bb856f64da0586e794ef26d699a6e477b660172e38230b335a0eccbe9f964a2eacdffaeb21f3338a652f13e9e3aa639de32e1cb891616561560e95e134c2c94438c866aa6c54ce5c4531633a7cfe19083f405556b4d2e20b1cc05f5699c3ea45ae519d393453fb5f29db9befb014d8f9e3418c2a4c27423dadb0df6c77d09f5f2d017507d9f2621bb75e8d55dc4ca9b19df9e355d394bc2ac56d277fbc4d7d7367d2bea7e1126d4daa887158528fc07dba4c5bf00c12af3096ff3f857649a39bad057167940fada0cdf0a77686bf70f4e01735c45e27440af707c2f33fcd694e046446fe3430080455e1fa234d88734ae2b68f98efaa4fa53cc033b00990c8b74bed00548c8bd9e237285afa37568110e1f251369d41bdc5f443c4c97c99566785aed473f9cd0c4a32f10889a029dbb729d4a4505f47793670f732494eccb5758e827bcca1f9cf0936496719528be57904cea452460ab30ab025251eb76e8670e5f3af7f41690ae82772c05711bea6fe9c4dee0512ff)))
(br 187
(br 100
(pk 9 28 0xa31cbef71754928af179766d70b370defc738bb373b4cbea5d6ee3b9ac7394c1c5321c6952222945cf60b08dd8bc314ff80bb9cb345becc574286b69312d774f7e3305b5dba4a1ceee21f6c5545850c24058bbacfa223b93417b8d3d20b5980bffcc2bcee52462cc5f4f1b61605d394fccfa24e673a9e3767cd98bdf1d9203fb9d6b08a0e27b14e417d26e92df99602f99c9668b9304709f65797f0cc28bff8a4f4abc4bb02d4e2715075de82092bd7458d9d761db39cd9e8a5e23ba0823af5630cd918d7fb55d16127250a4e8b79ba2efd9b9930ddb227b2477093bd8a914fdf6270892b0bb89e8dc2a5d437bdf8e85166e2d94dbacf15f89c8be102e8315a79b68b3a16ba8ba19e9297827bf39d6f4314c877b9f8743d2eb4114c97ecf57f0560b269b175cc25b22a05a5a9fffdb8dda716741a9ebf15ec57b8dd64bfc0a7a26cf58a3702acc41be97a0b1c53a23ea9998a654c73581)
(br 104
(pk 7 30 0xaba18af4108b15649efd4d87bbb3a7556e956eddba5ec22822bd8ab7b1adeeb2548758e752af443d55d92d2c75f9ddee24a7513b999649ce5d1db9dca54f1b8af62d3ac93a8f6c7ce8b245d67d069d8e9b43d256bb9ceefa2ea9ef70935ec93a85bd119edb8eec21631c22d9a75159bfc4c5e05)
(br 113
(pk 6 21 0x164c1c49944d20f767397d49e58f7ec6e13db558f42c5d26ccf0c0d64debc425a9a23daa2ed077891bb7)
(pk 9 31 0x664a0a860a93d8ac2d975b746bab19aa9e221d37db9dba59570446c7253382e9c3c4cffa3bcf1c51e29621c1667a745cedcadb243a24a82f71660ac7522ccd35e2f8c598b305260ab77bb7db77f662feab2de9c95ba7c6863c3acdee73053a89b9cd2c2738af158bcf8d8e2dc4dee057a0cef6ec238e8e8b7bfd30a50fcb523d8e2d3536674b2ee2e1cff45d395baf73d2b26d85663eeb9982d044619d52aaecf1c4c39c55fc6cf2fa9053a8bd44dc61fa654d97f53d558ee678adaa3b6338aa08a73df61cefba70efdbb9bdc5dbb2ffd43076fa6ef4e87161a3957d52dbc713a22333a9ea88a34e7af113095b45e05bf0f454cefa05d3cf139e38968d381426edc49f1d9209315cedd613c4438e7b6eb39157bb4ce7263c44bf62c6e7a1eb9c2c8b8bfce09cec92ac969c752317ca259256f45496775f89d8a0b39c5f96ec5a7017ecbf78837738ac5964d3d4814e973366ab5fbf665f73a89a6c70c113e8ef4e565daac4e094e12ef2090ece97e82c22af45216138655cd9f5857f2ac179e19978d713fa7a9b39d846bdb33d06c62304f6c26f52f6f07))))
(pk 6 23 0xf1afb5d0974eff11e914715ee9c9cf4cdf158af16e26125a7db8afc23a35f3b786335b4ede2c7a058f7e73b24fb107bfd2aaa24e69afd48a377ee2c94325dbfacf78acf41517)))
(br 111
(br 179
(br 133
(br 114
(pk 6 20 0x3382c43c893a29cd9a70a9e6953c0a92174453b05a1bacdf2f130bb6715ec74ecdf7d97a0898c7fe178744f298af63bac4cea866fa08c7f45b64a3cd4cfa7)
(br 146
(pk 8 24 0x8b8f30eebb63fcd5faa8e4e9e1c4fa9e59350bf751fa41925914ec9c91d344899479368b735134633485fbc13b761e9d9a8fb2343c43c5ec72b0ae4c53e8fdd62bbeb78693aaa381ddd4a13b926d7bc4d158444c1432252702a3c164daa715b484587056028d32916c89891b24a76be3eb02d9d489f18bd3bb24592a7b35f672c9bad1ebb488bd9f7d2c9ab7b45fb9551f499d4a1a121782ad)
(pk 9 35 0x1787d9aab18c91c27d08af758b2343cabb1ecf2c32359f26d18d56f7bb41e52f0ffb46921c67ae81ecd0b30c11ed2ca9eab0d1997ad168b3320b69acd61ce9edb24862e89f2d1201dd2ab68dbfa6de70d53c74a1123f6e8692f9d86b749dd3cf2c3cb5b28387f3c63a5358ac3a8cbc58e028e816aa38bc3e7218eac2ecde10f6838c69b2b0c8bc561d6f859ce8d05dc21f12196e9d1f589bc20d31a505e161a66090ac2cbdb4d2741d1f1740a910accb389d0f89a12910e99c0a3196e7c178b2561596e61768e8f34349172ce85f6f25325ab3265597ed2ce924673436e3456d4cd24bde3315a9e8b77d6d433c6273b10e1e6a6f8c61a13053a8d620d0774289e24c1759687c1a10e5e942344dd33c3dae8753673a44d556c72d15ecf8ce3c2fdef2d05bc4b263c5a9172df619ef9467610f9f28a76b684b3fed26497589c22d21b4e0ebec1e6f8456b2ed69c82ed2396902969a1432eaeb16c30f9849866acc76a1ec4e3c1eccade6b23d3b530bd5764873994789c343ea25ab24c61912264bc662b7f42b24ecc158a3933c3a087de75bc94663cabb63a440f5aa2ce2d61f7bdbf8fe0515ada2789badf65a4aefa1844df41f3e15d3fd)))
(br 161
(pk 7 34 0x5a2fe8b4716f043a33479a381157d08ad5dd3b4ce5812a79ab47557936ac9259d1a15df2e23ca16e5f03db2dd9175971677346abb63bacb44927eb69c5b8a958b4275c0a5696e0fddf396f7df82e5f3a30eb3aeb016badab7b0b20afdaef8c83b5d7d77c28f220f16e0b2fefe104069e53c7d1edfc4fb35ef69beaecb73deb89f1bbecefb4020a9d83ffe2f)
(br 175
(pk 8 30 0x5f133a36fe0145ba7ee8df2aadf57ec731d3a1f13291a0146bddaa69aaf015ee2bbef3ac0a5f7bb3863fa1a7563ada8f33bfa17f1a324b2ff16e269b134c9e5b3e49d705746c3015ee275d199d6a9a9b4d1c630edf74cb1df4ce96dc14b4a5444ee90ca8513ed7010fbf8d0ded3cb67c852fcabfeedd1e2dc7943ca0a495163bda86cfb51cac068987e0ada91079aaf08964aeb7f13e21c049b4795ea9a50ad77bc564943a7026be675af7bdc0ac73ff5c5db3a13abf4794eab6b1cc863868f3c38b7249743da6712ba993c394eb80a4c31baced3a94afce1cf0ff672c31a4b1d44f75f0173e8f16eb89a5aeb7f7d87a153b4c05a8e6abcb22ebf8c4d7b4b8bfca97e2b758a394b4cb45bc58e1dfd08e1eec1afcb437597118d9f6bb5)
(pk 9 32 0x63b50565beb92451c2de2d45ca2a2cd6b3e2e34e34d1472d16ee52685bc88170d9c10a5b8d0a9afe310c345753a153466f73c6d73b4b2510fcb32e24a32be2f3dec56ebbef108a649e5b0b51061d5bc8b7bdafa5f49b1acea3da38bc19f1f1985c5b146f6fb396593c384a5fa3ad017162d2f3f2d9c7d5b6d19dba8f490165d864d869504c3c657c15cd459e592451c3ab7b3ed72fa1968be442cb3aec0b2afa6a497bd56323395b5e9c1a13b4e2e8094e54950d6bddef6b8ac4a5e0d8b06a4870f76d4d1c5e3f46fc5f0ccceb30f8cf072895167d6d1c17c5e742b468368bad6d6fe02942f50a512b1665b9be33974bf3184aed4162adebb325da480fcbe6718c5d0fd191050bd7627a7ed930eeb62968bff4bd9369be76e16e4c67916ba5aab2fbcee50f9485ba5538a82cf2c33a4b5d15e3dbf8dae5f31b471cb0fdaff))))
(br 146
(pk 9 24 0x2c97755f741d23761536e69479742a9215cf2534a985ecac169df818d1edb0e936b3f8851acceb7dfe932eb0b75f053ba723b6fc22eb06b7f45c549278725bdf4dd8822deec9def30e0a3d0a815ef668e2ef77eb273a394985fe98af7b4cd492ffddd62e9e97eefec6a7b4be633d020da4b3657e1ed26c95e036d9215fde7b0aa589e0e59294bf72963cf8a73cf7ad6d2bf61b79576eb4b35ed2743e72cd2e52c92d9fa66c89c1f13b4c7ff734ce8d6f5ffdad1571ed6b751eaa72976ee347841fcf290ac99ae5decc899e67fc29d6b35ebe9dc5a04db53c785747e388f777d25758ccf5d1820ddd49a85d1d98f85eddfe509be50f6572b09a45a5f2b9453afb1c3f9f348d14fba596c9871513c64be33130d2935cf03263771293158e2c709fffdd5876adfa6278b)
(br 235
(pk 7 23 0xb4f949e261dec9d316a74c3cfc17458cd2d2c927b4efcfb56532b94bed6b434892cb7affddbf97e1683d4ef7249303ea80a88071cff522d0bd922feedae1a5415d5c8a1bede829ab9fa4554e59ebfccf7e78ec92fd56d3ce964aad24bff7036d93762d83ad6fb43010994bed6bfb1e5576855ee61d9af7b068387c5713e861fd56fba461c4feb)
(br 164
(pk 7 25 0x368cfbb41611ed366f8baf7014af6ee97ec3b497e45e0edd1b414abfb0ed74655dd35c9f41cabf68d68baf8d4c3f63c0dd3458ba2b5387d9a5934d2d7e6719fdc986355ff97e5402df977baf755c175aec909256cd55d6d5ac6f628ef7690d7b4544bf60b99abef4f6c3)
(br 181
(pk 0 0 0x0)
(br 174
(pk 0 0 0x0)
(br 173
(pk 9 24 0x159cb61c4e3b775dc4b72d20aefc77319934ba117ee59872dc07976ddd2b4a3c3fa497e6f613d7675a6593dc4bb7bde1c75bf25b4b3ac7db1335c4ece89bafe9576f618ef4230e3a8f057d5e7c30e63f79f4be72c1ece9efdbcfe3ab4a3c3e91139ca2a493ed59593e7d69fb877bf2f81fb754bf124ade9fe18cad48ab3b98727c0fd30e8369da13d32983bb8bdcceceb5e2e6e83a3bf5bca14b76792fe512f7f2edf2f713a12fcdec54aabe5fe744b28ec71c9876e8fe7d2530e8227a68b8c3a912bdca748d13f30eee3aa5bde60ce530f7e15dd19765f2dbf51e1a261e55ca444214f4a9f431a913ff01ee5cf1dc34f4f0e6a9aff7bbde0fced45c61c96f73b49f6717cee2aff2594297f9d13f566987f0369d4192fa35593b3f72ebb79bab19decae768b72c7556f28506dd3278577fb4c7c7b43c661f020dafa2790715c553f5215d2c3748e53d7f8ae942aec1e1f0afdc4b6fbaab495ad)
(pk 8 23 0x34cfb9a9fddb5def1594c9f9347e1372956a46f6698fe0ffeed909ec3ad77eeb05c16e7b02e61c27b2278193fc76f0b7bf2fc3375dbdca05c4f99dd3318973faac56008dac23887cfd9bf8d7e3f8be37b151589f7f1845a61302e585be787237b0fe4e95c574b272b3f6c1a37a36808ba132f875573bbcec28ba5104b70f7fe2b55a3c4fe801214b77285bb6dfe8bd59fad0c393a4ff76fdd60befe55bdc3375898ac228f63b08dec1fc21c6d7a19812ff6d6be52aede6996ecf28e4796fbf1171b5b27421f61cbf28eb682eeb91))))))))
(pk 0 0 0x0)))))))
(br 170
(br 105
(br 163
(pk 9 24 0x1241da96b94eaafa0f8243d8eaa56274eefcefbd2ab2ce53555c3de68f262dff4a51e1f159346bbd39ad67f15a9cc465d59ca26aae7710627d7c947961addf0fdef3bd16ab68e5589a923d8f27626b335ca88badea576ee12d4893bf54f7968b4ea1f9ebda2b3904e87bbd5314e71cc413bf5f116a5f749a5d08c7cfbb09f089498e928b312fcec076ee3ba5b5e4f9897c5ba2dfe5b571170f9595e60a3fc9bce1f32c954e6aaa2a0452153fc9f3099344fbbe8b29a9cc45356d1cb3352545c2cbee62a29f3eb82c24cb53aec633e355350f8e66dc5528787ab4ed2e7c6ee227ce5845ef1ed41fd39b10231e5aab89a31a9cd43e599307c1d266aaa52041f0c7f4fb9f248bec42631d5ff04ea5f53b017f9cb1e5b781855c4c4b87e79071f03e77cc4a534eccbc7126ed9d5bc53563bbbc4ef9cd8283ee7ae6a1341fe8ef1731011a068eac701e69d82cabc5ea898cf89829c9f6670e114ed2eb30997e1f0545f3c2bbb07d7cbfff2f)
(br 171
(pk 8 32 0x4d8a4b18d7e0317492edc3415d1a97157828760b3dfff0c970b96b2575068101e373c438b8f8043e7a25e7c71624ec0bbfd3bf79299607c1cc5b2b27e80fff6cac92cc3548557ffbdf66564c79db928098be94a3eac1f0dc9b50d5e8d71f6c2628e3d94db6c553db2f3bb701a76315e8d065660a0252cf353b92d57ba2de5999bb07bb3ba536392be8dc054f4eca4c4fa0b079d43e4a02135262c747c31ed59f180d9e775f0d9ef9c8763d9ff6481f8ef3a3dba599286bedeb3d56024b5a364e5e855efab30996afde245cbd8e0f81f504efdee78c046e1d8297ae5ee728f678c3b6c8b7b7a3d7662324b679abceab63bb77d8689)
(br 99
(pk 5 16 0x7545892ccf163bb77fa3db66a628b9ebce1a0f)
(br 161
(pk 6 26 0x1cdf8c7cded55c5a046cdfbdcef4fd2edd0b806ed856789149b99ef19963d6aef8760b3e949322ad05c928bb3e7a9fa872c876c553ccb058dc4eab89f355dc58bd3b)
(br 103
(pk 5 18 0x1481ebfaffe4c4289f12f6b0a495d9960b313c434d53b19)
(br 111
(pk 9 33 0x26ce4159ea700ab3d20bd68ac641f94a5dea1a4b59b6ddf79d4f253c62eaaed96e832969db3ab7a1928bb3f218fe25e936dc8b3d7bde25a77160d4b8bd16f78d64a52262559a4b5c9d8b777dca4b811663c4cb5fd47afb8ecf53952e021dad35ca828187bd0cc8c76c531f25297a81bced70cdd8079eee2cfe2ab1196b8c6f505a5ef5037d7711c5a8f168f0f9495a9c0ddb5aca5248b7a8ca325ba38953b966fc021f36fe83f5bdef76e310f678064ddc4ee312fff11f0d7c528f0d1497664cdaee6d8f8051afa531f7e0c933937b219dc9f16c5894a8cebb99dff15c5c67f8f4d8830f9f9670ec1a0e158880d3834a5241abb1598fff9f2a8e6ed4ec7f50a9484cc80a342dff318319907c343ac767d1e57ae0c828abd5fe8b74608d380818030d050f8aa2ea7010da25bb94feb5704c0d55fe27ca6d7809d43ed767cb4a588c403cf18828caf89026abb7254eddf06bc5a8e1c4e2ce3c115a775d9e345c6455dc4710b)
(pk 7 27 0x35cde6cee8b8cacc2629038b1e24fb1cc72145a160fb5eec024aea29bf2ae65a762ba707c044d3ba6c64cb430534fae062624521303aa04a9cb301a768b53f4098b82d7cbfedc0fc597fa845b68f350d31)))))))
(br 95
(br 151
(br 102
(pk 7 22 0x5b7a036b87c56a1d9e33f6efc5f4ac51966d544a34ee0267a6db6b3008ac4b9e0bab10d9ecd1c58355a2ce4964da6f84a9d419de3dffcc00c63f725f31ad16127796c6e8b9eafd898a37e19de4b698dd1603559ddcfd4dd1ee59dd1fc4f1b86b727755b064bafdbb6b3d21ada2ccf4b39acda6aa05971f5789cdb6033948f9b7f808755425577a9895)
(br 114
(pk 7 25 0x77c25ba6a5bd1f85f1d1277a2ce56699a71006bf8fddf530225ffdd6da6347b80c6e113daff483b76dd2d8935059ea76cf77cbfa87b58949cb59cfe97b7f66adbbe8cfb358ce59e0779906ef9aa6e3c348d3964b0313ab64d03d3b7890c9be6fa4a03ea6afc7)
(pk 9 33 0x45f9ec7b93cbf345ce697b1bcec2a6cb60740c56d755bceb31530bcffe1388835960586bd18b2e7b8e20e1155fd638ad76770d010064fcc3c0dd5740c0ba2c577e313884e418c5ca770560687ea456b8e5ab3d56fe88705b073b1cddfc2d310e0b2d84996c2a6cf4b36a7d2db0a3e616b9dd560bcf0273c43a6c0416739734fa8f66ac7027f32cde70feab15d23d82d9acf6283cc2cb9aaecf096d4c4aa1c4f12c37893f075fe668f6065b3d09da9e27d29fc3de39dce603599f49e61699eaacee0bc28878362a7ec72d9a82dcf3e5c3dd0e65a6e3cc27353e8b30c7b5781a0e73d753914ca8b9963ac52fdbe315b79c340f7faf87b79c226b31f3d5633cc3b7a54c5f5fcec1203312ddd825cddc976baabb068b3bacfe8631ebf4594c24161ae65453678f94fa768b50e374b96fd40da7da879d8e20d761bf43de985e36b1873c05d3e35cd00ca1f3799ca122cc0806be2f8ea51cfa91eb667cb99e544af57affdd)))
(br 171
(pk 8 21 0xfa5992871929f1afe19f7fe5c5f1c39c634635aea8ea24bf06ec5fe7f89013dc830197e1824624c5404bd8c696dd0a8249d500b4759c799a0fda637157f87dee771d8e245eac139725258173c3ea597c144bc7616e82e0b1c425db9e3ea6a76e7e5ffacfd0ec0b0d4396bdd4d81a1dc303c354fbb7135426b59781f85c7bbde2f86317213aa5ac77df347027de3a9b359ba0bbbfb26ea525c1d935d89775663b7fa27cedc4b77d425976a049f2c3b71898d6c76287c2cdc6c4f7f51ec563892fd97e1da7ef59dbd)
(br 107
(pk 7 26 0x3667e2e9b37bbec1b7a339458289602b877d4305efd77cd56cf03f07b64f166acc8b0f461fdb5589acf2ceae869b5dfbbe66eeb4c6eff55729f6bf272f91613a5ad6dd69bb882e4b2e59033545d833d)
(br 83
(pk 6 24 0x16b0f8ab6c4ddba54d7710305d8a86fb13df9cb13e0c7b713e9ab789f5dcb8c4dc3b17606b7fa8e2551a773d)
(br 175
(br 123
(pk 8 27 0x312df83f77b41a39a743b3da5d075f2a9510febb77317d892c5d538a80ca39844cdcead755813fdd83019339a9cdf1d1530b37b718fd8343ba38375c4ead6cdc72184d8bd29eae3c3e3d23c835d8d6d7309f53b4f87c63cd560435c763ccb18ec3f69f1ad56dd0f827f31bb64e5bad327f4668f9e01d63cf0a0e1fc55f631c7678d6ab3a8987ffcf73de1aac96e68bf5155637d13bdb9ae9b84f74f70f30e7f13463178f0fe7d026ee78c6f53abb863765f15c1745d4ef7b1d1fcd9ad36ba9c341760cee1109e766fb2d6570049f1e13ff8c3dbaaae3dc74f0e02ab87f4c26b3084f7d8d7abd23f74c2309ed8508fd3d078d621dbb4f83a3e727de7e90f62de4f3987fbb615170349e7b17d070f1cb2fc30eff7edbba44df28874b9d403edd8ecf53)
(pk 9 26 0x3683a1da5c9e0f1d1afcd4ae5fdac1ff759e1fe64781077ec3659a1df300cd74c766cf392ec0a1fd2ac7e935cee0f03799a32f69b79c043f768bafe9029b8a187f4fd175539811ede732d367d0f1b8c795422868b8dc4d79d365f68cd2545df31f3ddabfd888f18f9d581063abb1ee6241ac635fe3183a566975352d6530763d9e347a7e06b1fde6f385318f3fa1ab183cd4080ef99ccecd9e742864f0f828075603c0c8a7755aed171597c2735d869dcd19579e2ed711b5e73ce1eaa868b80ffba3949e39698dbcc77025d9acfb568b8284fd9ad7abf339fd553b87d56a745c6edb5f072f305971dfed1e944b97ee4172cf30163df61d9f74c05cf39ff81fd1fcc5c57c543b3a1033e31b94e04310ef9aad4e1a67ba1864c727bc27da60a02eeb0677a744df6b5a2e5f81516537d87fb18b1c7b946e02a3d7c0ec78ec970b80a03abb67b71b24c4d1522b4b0bd))
(pk 9 33 0xabafb056d87ef383c6204fb542b72805fadb05dbb2eb5bbe7c6d309fa7032ca3c341d018ec1d8c20537d4f81fa8a392fde7dff8344bc5bbe02a5a9e1afdc9702b944a9a1f802a5de8dcb05dee72b5ed85bb6e9c8bd30b71d9dbac819b7aef304efdda60bb92592ef50f42d36ba379f9de1dbde71a9c0cb2d9b063883b00fc14dd97e606c1aa8e2372ce69a6d42dc4b396396359a27e4b4bbb7e672ff4e86b0b8cd8ba1ccd1be5bb8c0c6903a723f6a019b8970359066eafd20bc599a6b7717a8dccdd748b394e5ae8dcac630b7590b76a97396a7fe334c6ed36b1eecd4b05daeed85bbef747101cfdcace58857716bb7a367f47988297c3b2cad63738c0e18f795b35aef7efc3df081f876137ddae8ae967980af117c04db7bf326cf117cc6e5967917de71818e26e9c61e85df60d57257bd0c712c8dd9e639a6ab32d6aa59bd2fcb3d70f17313856db13e4ad74143b0b7cd1b9c6065945c716bd588b310b731539d089a59b6f34cddd13ec19ba3b7f99bdf771015cb2fd645f8289f861a62d9a2bb74b207ef35dabe638bddae1742e4589f6db750cbe38bdc4df545cf6de77))))))
(br 90
(br 151
(br 113
(pk 9 33 0x3b863852280e2c4b23df7e5c6f398931e66fb3d09f96d4d698dce4ca7970c97c550f1e6143fb5cf2c059e3d9df7750eb447f325a1e935ce3c70cd1d62bbec768e5b97346be478b7cbb5f98b6be78c12eed31713865314fc6b6d3c24da31d71bde8612f95e05ca7f37cf51fac6273c6d93bf4fb165d5767e0ca7cefcbb1cae35cef840ef341d9e78cb6be3ecde93fa0eee82d563285d0baca3e9760c5492728466c267a15c72f758f1d07229ca650d1cdbd1a3c7fd13972ac9a01ebbce134ee1fc7461ceaad3668c3e78b1023f51e27abc1fa7c3766aad364d87d8ed767dfe92acd99ccabb5669cfe724b5a7a58e5cab669b35fbdd2e83cfcd5e60f49a34dafc06e61f627b8be070c7ab625499d16c49c6620b01785cca9140462f1aa9d8572dbbe1f45c3f1ad8e63e5d3c68f1342c92098583f2dbce5f68e497d030c2cb96dcc57ce844f19f87b593bd5ef3b75366587d885bf4484c39276f77da397cee78c246e8bb5d4f2498ac6f3d593b13bc27a12a1cf196ea7f3a31d19e3dd15d1fd5db)
(br 101
(pk 9 26 0x1e35bcf018aec779dae6f83a35766755ad0747b14db2605cb87c16b4ed9e25f2fe3c732e064b9bccd7a4dc59287c8b770de71e635351fb69b0e97b1bc34f5a6750fe0ce69dd58a1c3fbbf9ff46e93aeec51bda3b8c3c72e26042d9b6f44ebb01aac560c439dc2277e5c3e2650e1bbbbdc27f1bc0668df28d6d76288769016eac6f39ec7929e2c4f739aab74535ac0c7f4b83499a63ccfd3011b890e45b9f93f976ba6e4fd7b77b458de6cc12d8c7a5c774e96cd997c4e92da61a7272bbdf7cb6fc2dc7affdc16f7e5c0cfa3cb83b3ca64b9ede70f97c3ac73ecc35f464e9e92fa3883254597ebd95c370874a1ae6d705afcb79bcbf3d86f3f12c0d9ed4dd231efea9a42dd26ed317fa4b40c5dad77188af1e6ccb634dcbab155897fa455c875acf6996c47e9d58f4b79896d98da2dfa4599f92c59e67501e74d2bf8b129da9)
(pk 8 28 0x1672e3d87c2d7b7ec2d1cbf1f8dee754e0187106dfe746e454bcde745736615d586efcb0d66b4a915e4ea9c6f7a4bacd7c7a692cd7c37dc261ea9732adcc9cb99669e7b487c447a4395679c55e7a2e5cdd7ee6ee1a70cc255bd6389bdd175dafdcce62634b6a4cf7e59a6eebe2409255fe79ea48f427cc086b9d8cf3926f7554d68e6cc24b6bb45da5ae457d0ab035bd7cf44392d9ae6b30d24929df6c4a0b36c2495633769926a8599bb8c0df7e35b473b96c2d8341ce69404cb1348a71aaaec25aeab0d7d24b1)))
(br 123
(pk 9 33 0x1cc01c5926fd1760c028bd367bdc5b371782f26bb1b80c4ea7430efa637cedd694f033a347e78cbcf5ee8605efc866e31fd0f5ccac78f734c40e978de03679a78b172e39188992c3eb61db98c7be0f8196f0198c624b0efdc5e7d2daaedd6a3b5d3bdee373e8eddd7ecdff1cc7a8faa02535f1b9d5562e9887df478c4b95fb70dcee379d7ec3768c7dbfce91e06d313a1ac72f6379d4edf0b4c6d6e97c8f2afdb97cea7a6e81aa1dc6989d4054c3e3b77723f99325c4c1a37bbe78d19f4743da99ce92a23c86c4e787e84d2a4513f3c76b7d87f15ce59d1bb4d57cd23f3c8ba3ea817474054fa0f6b679ce923f1cfa6f55b744c8b8f97ffc484c3f2da69758a2fcd9f32b1d5645157f9f5cb5cd91215eae1fd68274c4963b534f197b346a7ccb41c039d4789bd09a3d16edd5b705b1d5744e95c3f8f7e5012feffbf399eee8ff5a76e243fad85af416977caab96cbc7cb1f9e55c7bbb545aa1dbaea6780b0a980bb75694c12571f3b71064e9145556bb32f668cb6a7afdfecf67cea2b17b5cee53130faf8f56f739d8f4c49ec9)
(br 161
(pk 7 26 0x367fcf1a870ed762b47bbe0ecb41737016dbd3ba9e2ba9dae8b55cf5cb4ca152e58c175a277da4fde1c266b2aef464bbc66e9ec2b6cc5bb22dff47e7464feae25bb04c4588b44c0f30a4c529f7bd53a9e2b9ddae8b55f0a658459597fb624e8ce64d69915fecf92be9b6632ae2e45829b7ae7c60b53c6f9e538e5eaaf547b3b)
(br 163
(pk 9 27 0x9826a66c559b1113425570773b69154dffacf89b114c59f4ff9d8117d660884ddc4b88aae014a7f123bc996d497e6b0cf05a2ddd4e906b123e04a5c4ea5f287f1ae3f14f53fe14939b1ae3b9d93b1509623b9f4ef9eea0473efa13977a31598f793035655ccb328e5930f9887434a602598aaaa51dc954f8af4d874c402f47110e929cb3108fd8d59500fce55ff9ca34d5afd831382a0e6965525995605563c1ccb806971215bd09e99fed33ffc4ea42b1d07711bf17dffa66993e3964380c98561b54bf07c39a314777c27f158d6f39d5566c26c4ab9dd28359302018ab5d170d397d15b3dfe3a9aee8ddf0189f131dcec12063faee2613a7a64d5d5406bd084d2bec0ff7645c4a3f3ca7ff9ba263a6eb3f472ee7601869cac18d6f39d555a69692aec3b9b29ec409ffa254c5d7733ea5f60315ec2267a9b310489d064dffa9e5a13bf4eda32b6e09c73d139ca02bb97069512426d1312ee269f1a9e6209bb4ecac1798ff6b826223df3098f620d5720f9ed1ca6bb8bfd01398fa6d1fb4b74abbd79d3b3ed525351cc53602a56ba033d69014ed6655752f)
(br 87
(pk 6 23 0x3b7e6f694b470e824ad174799e050edefb6157a3dff2c8062b135fe8bb4d4e7aa7809304c309b12cd85329969d8dc16ab)
(br 179
(pk 8 30 0x490989a1d4d92a2c5b97f5dbb767df985d43a5fe387c8b526d8880b2e7889a6cd294135714934a8c612e349b26f7506257c2ddb0b2cc2b6222cf795df978bf6badd155397e5bedbbe27def26d4b4c6234db4b7b9662ba5f9d9b616e250cb331058973b1d80b276c4b49672058b25249661a6795d2c89af72f9172e15d1dbe30feccbadd13bf0bbb617f6b15ca4bf868c716cd6989f5a1d97cdb2facc274e59a78c40b35f3bdbff0c67ddb155382dffed12e4c0f3)
(br 203
(pk 8 27 0x5da64ab58ad0c987a55f4b5a3fab1dd7f992b6c5d0f1d582bdc562f9526247bc99b84e9c7a2b8b39dd808353f3c6ef9dea98e5bd1cdb2f39b6d69d5f45dad1a0fda6ef65fcc3af22f495068a69d9f137d45d5876154a2eca44b5d2d0553ca7f788f3b9e3674b24953e70ecfbe54312d79e25f5d95b4d1be78ff6dbe86a3da39c3928a8bd55ae8aea758d165af70a77d6b3c5a68f0d6af174eecf25b28dd15df6f4ee31a9c968b2d67b2c1d17cec371509ed8e29d96a2c96c41e8c8f3715d1ad6f7a31b4da3aad9e4b0b)
(pk 9 37 0x15b71b74c713949f7d82e2e876d7bbb5d367cce8cf8c6b3c42602bcbb5ad78daee4912020a4515f6845cd9b5e9e844959e96416c29966577c6d8bc5d5db4702ad82d173b8aed792cd779bbe09995e8cef37d92c2a6b0ad21f26d5db4d125bc5d0b3e35a0e65c3b5b3c677814573b92f4cb7b134eaffe2ace49b0a0b77dfe65c78b797b9d522e0edcaccdba78f4e4b5a3aaa9e4b6d876126e7fb49fe66b64220bdbcd99de27c3b175a568b529fe31829feb2a7897e7b6598b33705bbf9e2c8a5ecec29c516f748f276d6cd6bc3b04c3d60c99bb5d50eb69d876d7dbc5b143addbd1e273060ad7888e568f53b023de0a8f6bc3b059296a779e02a5b4aaed386049c8affe773136cbc9669be316e184c5e6e06d27eaea7b484ebd9d8f42734437a9d9dc9612d20b8ae2dc3bf7fb89705018b))))))))
(br 100
(br 146
(pk 8 25 0x4cae01fd83f85d848b7899f7a9f9967fbda775d8aca494ca65cd97c6e3d29017097dbd135f59e77174c43b26535b139173135c29666130aaf85126eb4a615d3a6277ddcdbc29f9662dc33ffec6cad8b0ec3b32d6c9d1ade9f82f5e09bf0175a5f2e930496bc22f5f8ae9f96df77661096c93afb3d9a7e869614d847f3d9a7e5ff3c5b05d5aee4ad77bb4c560fe86dd1b5e20dc4f0ad62bbec9bbb2f8bc3b2da7ed92fe4e81936524fea34db64a5e11a785aa60b7a97c4eff3d7d949965b3281)
(br 118
(pk 8 25 0x77127d99c96c14165f4d936f427f10e4de73fc4c2bddf0a2dee4dc4d932f818239e2a1dc96b79179fcce61621c046e746d33c4b6a64a7bc5a151f9892989d9f64813e7362a13f977f49fe789de7839f42ccdd0c24fa3622cddca667cb6ecc5d2605c5937a44e6145f262a0645cc48a0b13f87712b275c5a728b8ae6cc17592ff139eb3e0e818e62c175709bc426438833e9e26b99fc731f6dd16a67d4a29934fc9fc1cbf9e03ea30a1d592d2028b79c55e9e24ac70d3bb284f420b6eea776025416ff67cfa4e7fbd0469f2fc99e2059e88a5443a9f7345c05280dbf10736771525315f18fa445dc97b0e966d2d97329b3df663bcc930a4e4ddd984c36ea6f11a54ca928a6438e44e27f1066394fe8ee07d6b7)
(br 106
(pk 8 29 0x1763d75c8a599a99463b8c9dcfece76483a2bed60ed6e7aaf9fed186b111cdae6b1505de701c22d7cd43996cf2d914cac57dbb85f67fdd585468f555bfc22dbfb2f1f63d9f325229959a37bb9cf0a1bce151a3130fa979f6b634b5d87d46f0e914ca6a71868bcb604d7b3ec92eddc5d615592916ae651515ef3869d09e36143fade65b159efb2cc775b019cc44371ab81055322e7f862b7f6d7a2c5d6bac90be6e5ad913ea3b9bc875b9562271836bfcfb3c683a7e23cc2f592ff7a8bad732d4e5f1bb1708b35fb3c693)
(pk 9 31 0x26c5d9e203e660caa2ed302bce37e7e9435386aae9b530132cca4519ea6d4adcd5361b4f957b24dbfb2b75998b852d8b337312f9cde8b67a5e03fe3e915dd0afb32c6b14f5d57179f667a9875b22aadd0f0a1b95e7a32c0fa87aad96c5d438de175c667c873b8059a345fa8df9ffb0a8f8aa76b87fe7d8e3ac2fb38d077aab20e7daf85ff531c57b0891bd5bff86593eb6e014127ad702a2fefd7e53ef143d6afeddd649acfb3d3ede2c52fba1468c6d62437d8d62209e347fe5945c5db21138c6f32978b4b62f56eb3035ed876fbff2ccf16a7a8059348bb7fd54e5987611559c66e78a9e56ffe09ab45d0ed4e3784aaddc0bb273cff0a0ffc42bf185a0ea73d44fe3d3789a15f563290e776b8bc376262ace6c7aad848de41c2bc76c59b03b87df17b3db23c5c6112d26dddc8ff2eab70c6de53638749b7d5a602ebac90871ac3b67bfc4916167fb3c9a05cdc4f10e8888bbf0e86d53e7e45ac909595380ecde13fef43f1ac978d3683937ea2f26c9a3465d3aa69eb9ea7c9b0b8d60587f5e840a2684b5dba3a3f0f9eb5e0f0f319eee72adce3350182c693))))
(br 161
(pk 7 27 0x3b93298089088e7eb643b698ef5731e61fc8a4a3702b36c9953122ec62dce8494cb55de7011245c209b6454563712bf5f3649c2eb51c84b5c4cd5e8e7be61a1cabe29570b53d3b)
(br 151
(pk 8 23 0x8a059ebf248d68b9dd8e654db6c3a5434438af45ce492598093167f40b62d73d09b3dc6257d6f897ce02c9c302bb6b5bedf8fab5ef6b82cee0799b6e69b9d829e102cfbde6f966db228acbe7a8386bc74db3d8a7898ee8510ecf4d9149dbd01860bf5188f46a163af3bf0df6cefe689d844ebcdf4d42412048a061cb8d9e753509863d154a3578810a4a177e9d9ea2e718d04454052417c51dc625dfd30493b2a4d0a8bebb2d01fa7a7892fad5)
(pk 9 42 0xf5006dd76f7ed1cbfceaa3c489ab7bbed30d6158acea2e376b995f612dccb21a24ca09021cf62799971cf6889dea5e739c1caac4aaad3665855e9f1759ee6722d55c3b7bdb2c7692740f6e9ddd5b5d8f9ea4ab726fa1857cc49d0aca6103f5478ee22cd0dfa6dd3c8a01b52ab1ddf2497c2278b5cd4359af47de73b18bd51737dcc55c0623fb709bf655f2fd1beea8676ef4d44924be088fb2a018a8d2fcfbf78e73dd06b1cd5f6189aaa79eb3b7198eaadb3b915567af50b0a66532c2af3da76c573f5089ea3c0ee01b710eb1c8a373addac7573df5314da3d5449a8693bcd02399cc4e9a6c5665966c1a5c3bd5e79945f719a8bec45f2926de994d71c71975ae4d97e2b094bb3f99a808b5076bc07e8ef1739859cf5c71b13080ddf6ea5df62b82c04be8b2d41d171ad3b38dcd375654de3a14f695f8409538e867b40cdf05854baaa328118b849ddf2f87b852cc5d45c9235b1c43b3d54de67bb9e21acd4a17c0477bfd3674d49262030ef573792b6c1638c04874ecdb098b076e76625c652efa9ed782d3b248ab05b6c0671957428257c1df7c0798e34debe136de2093717de93)))))))
(br 175
(br 105
(br 119
(pk 8 26 0x1dc4c2d052aa5a910a3713e5b8baad7e52dd7f996824a0efd29098ff367f38703691fcbb1b4a49996d29769a4a455da2e82b4279d1079bfec92daacc602bd051dfbb84a63348ff32abc3301a4557265f155eb61596e3dcdec33bf7a09f3ce8ef57db83e00c9ceaaa27cca4aaf675565b2d0c716372f9efd85226378bbb73b75b16a59dd7efb5580cdb837b24ff037d8b67a4967ac91ec5b5189b5b52276915f6ebb55934fa1f2292b5c36b3a5578dbb497c2b8b0c7765b3d55bc61de053e30dace935f89d5637292f9074da0924be7226876057a2de18ef00c6ea4772e3f5055625c367452ea1bd925f33de345c8a7a26d380c74fbec5d55b3a956308a2c3a66ab8f6aa52825b1344ccb0229fe928dcb6ab1b73dc7)
(br 159
(pk 9 27 0x5503d57fc463e98f1e06db321f2f89a4a09aedc0c5b8aafb24b46f1b7263b703cf31d9e0a3ff5d49ff443b4d4db0f3226b5cff3781f44a61800c9a72d4548de7d99460eab8a7fde72f8cc6588a544654ed7b3a37bda4a5f6796517f6c71b76d9514a3d44959e13ff539aac91a89f6e3889f3b75b1b70cf9cb5e3a4964964adb3da5fea26b9bd76f38ddf65a27c571701407d6d48a4ae72c4d4787f32db3649aec5e73dab244dff18e380b571f970c333784d7e2b7b48af7415a5fb52fcc8edfb7a0e24d2d81e7b4497f7bce5572ca246311fc94f3b53ef3ca376f19db9dbc5bb83a15a265b5c94d51eff76e1f293b81056fcbf45dddaf1567f19e9656f689a7a2e8c66f2ff5cbff743052fd7cf745ffcbb7bbc39fec405cebb88e25a2d1684c726345958335a7872fb13bd9cb16e1fc4e2ba5c4a151678713c4feba05fdd9e639eb5bf55cfcbb243262497b4544c38bdcf2b3cef6f1244f84fdcf75a5935df654292b1355a70c6a36494ebe6b990cb52c90643f6bcb4ed16e6a1f2ffbb5d881f3)
(br 171
(pk 5 18 0x12323efedc4d09c5bd2d5175964aae6e9f87678c6a78fecedfce1a027715)
(br 185
(pk 0 0 0x0)
(br 99
(pk 5 12 0x679654bea88cc0c36e523453f61f73e06be38957770135)
(br 211
(pk 7 23 0x197e5efe42b480a0b3e2687cf544a4f7aaec4b4ee8b83b37864a9ee560a183f7bb5c41c95d77b436bda5ee0a76e8b3c6542b9d1dcde15d5acf9a9e97efc4bbe8694a182837ad449d1386353e2ead68f63b3a3798eb80a1b6f27faf1aff434c74856b46a059f19f62be1bc7c0f9ac9)
(br 87
(pk 8 26 0x10c2637896f7df88b93ceb48be920da5af7ab9a8b249959b6b244b3797ca9bcf4270779c96c73aaaef68a73db6028f695dff8055fad1be086602bfc9a443b05da52e7f959afd069923d767a11412fbc65fc3128565d09a6415a9ff0c6b27e8671e79f1cc72a15a71d496d4879d67cbe0623c4e4a06525ab79172a379e97ceff60fcb057fad6b2555ed75b429ebdd6f2d34959fe7b4159e2b01b48086bed0f3a16e58dca443f8a3ada019382e17748cc052e7bc37d856a602e7fbf0560af1806643cdb7f80f0d1ac0cc976032ac72fec967cb25e9dcbfdb96489bac6f690194d9f3c68f029fff58f3)
(br 97
(pk 7 34 0x567463dbce83a6d7ed3eecf413c388563a2c3b7d2503b3fbb031c3f6e77320ef3aef601dbdaf67cf46f2de60fa0f2b6387d9f030de2173cee27cc369e8edcc99b3fb3ab7866ec32c4f737b3e30b70fe25fb88ca52e1bcae47f166ffaf76ed203390df0c2bb9d066676c7719f7b3befc8a1aaf776af8bb5d15721568280b4d)
(br 92
(pk 7 26 0xc4ffccbdaa2cf35539e9f57c1e2fd7cde3e99f7806920289ea9a4cf95bcecea8ada5aee2486f775300e084ca877fa3e249a9ea52a928c47d22faffb24db00953136cc7fdef248cb3a6bdb9fe71e623)
(br 75
(pk 5 19 0xfe780d9faa24a955dbf97ef1bfcd798c94fdb809298996231c5e7)
(br 51
(pk 7 29 0x14bf75932547ad16afa443b771ed5a5d33a062fb13fe58d0a49015f4396b43b3126254ba0cb2493571afb248f3d2e236e97bf1bcf288b8297e065403592f18be5f889e3759e80d17248afb8ee016c9295b9e0c4ee4f930f8c6c915dfc5f81f6e6a0894eaaf6b471add6522a1f67c6f773d174c4ac3baf80f485f268f3238f3)
(br 43
(pk 5 18 0xbf5aa72f8decf1e517d172a15fb971265f98d925f992ae925e673d1cee7bf6e03)
(pk 9 33 0x5acf0cd89cb16ea70fbdc5256f6d9202311ee74715f1495e6ff1181e2d3118a2e5fb254e18ccbdc553618c317b5feb6c967a3c9454eb32f7539e5249ff2c710a87c0532337583ffe7acfa2ea704589587a5603edc02ff989bc41198196bac710fa2ea70cb167c5abf7a45d7c6d863332f808e39d4119ff1ff41a5b7488aeb5e2b5fa5c713966f557f3260239d02bad0c6b3968c9134c636ed5e315f2618f3d4e6a2fc5c26922a17dfe7a4daf4882ed26acf153784c83ffaa8aa9cc441c996e7b4958e215678ebff478aa08097c9fb8eadb50664825f3acbe83857fe7ab24b24065f5a4ca0cded3f42a37a502ef701f6fcca3806029bc525447a3b4d104660ad9e660f2492a0df84b2c91744f7b59f7973a821d8a42eb5845a5689b8b952f8cf314f6e17168f64d38a26f025ffbbec31bc6ee2922e01a4a9c31836c5d9efb3d1694a2e3316eeaaf64e740f53aaa6c26925667408525564bebce83a2e82a70debe15bddfc052f96b3a01e7e91fe13052b41252f9dde3351f4ba3ca839f4cc56c47122e18d8a9f3d253bfb82bfa75256913bce333553e5f325f80cf5d68f696e89fb7e67b)))))))))))))
(br 100
(br 146
(br 119
(pk 9 26 0xf68d6db22f4d0cd0668cbe5a5ac576ebacbe1d7ca566d939b62b9b30a6c026b330d6279f18dcaf0754863658c3f43a3345e1431ff99fc665f6fefb15c6e4a268ac659f1b8fd1a3db3ecc538b32f3c15c1c359486b8b61cf1f60bb74d1b3ed93bd5773c7f14fda2714df4a5d61d41c288a5331866f6cd81d3b35f056fcb7dddc34dcfbb0ea2c4e82337bc5474d8965621ccb197f9de2e18c543367c5c27cc9465f55ad9851eeeff466027bff996328b2fb13deb5bd03b37a21f0845f65d80c7a36ea0948ae1dd2a0cb662465fbd2d2d946c1b0a1b406cf0b8b49e28cf77f02ec1c9fd1f9afab8962bbe52db3e9d0462c2bb7f02e0627d92274f4fb345bdc2bad0194f4c60c2ec2a0edb713d7b1e97ca341d051fb2c7d61455e110bafd160307757855ea369969794ae6592c5470ffb255c066bb9b4f4a300d3a4b13f0862d92b8378b6ba3f8767dd5c9d13b0c451ac0fac0b97b0afbfafc0601b2db2e45a52322b6980c965197d84fff6cd93)
(pk 8 31 0x14cc7d211253499fc3a9d04c76e23712bccf610f074dc75c0227f104d64e0775fac0316a5519ed0bb866c67dde9808a9dd89c33365acf028de6373139bac9865172d7b8144e466b92adecf0d5213d58c73555d76330542e5608e7f3228547ab698dc6dc46d36c90873539fca52f4cf5db093adb709fc4e0265a6ce8c55f29174b35229ccc887614c7fc13593fed332ca68392a08853b5a688c6e030d6b98e7cb2429b74a37de78cd852ac9b6dc9d139977e67e9914f8c29e932592c5d667a9017d69acf8d5fcd56739b0aeb4d3f4ab02658a664bf5db74cbcf0519f56b258532d9fcbf2b6dff97ea737771d6325a020f55b4d6f26dff6af0ec5d41df494c4ff52773d5373c356c3fd56624d840455f56d76771186b5c06cf5f))
(br 161
(pk 8 27 0x99b86fafea7c67a988da1bcd856fdfe67d58bf6fe0297eb62c9b4c94f5d70ba4e6ffd60e92aac1f84cfbb0342939ffd35d16c1f69e8d316e2b3d27fe07a095e60f4d0a65878874d94d565204a271e7cab7f831adf51545988a40ad9cc5d01f38223145d9b5ead32dcf576c20f139287a43bfde741045c9ff5717f3d48b6d716eac8fd466e3d7181e04264f32f1c3317eb75d698da3581504d5e4f045e34d9b654735ddfdd64ded18a9036a8cac622a394fd17b151d569bbb228dbe7fe151c096da697d9f77)
(br 164
(pk 8 31 0x1fda192df5ee1fddeda49d6bc0ad315e012a2fcc618e80d6d074f2a8cd756c7d9d58be863fa9c542bf5da59e7d61755113ad3a68b2ae2ba8bdaa741de9179b0fb3d359f6c43f9afae9f664c0a93fa9d85b68b6945db880b6ff56bbb3ec668fcf4c3a6d28a64a2bd046607d4099eaae190fe8ac8bb7d6d69515da83253bad7eacfadcadc3de71dc0a4a35aaeb682e29dacdc50545ba45cd73135dab45fd4628b32f6930761e25190140c1e8b66a9f4c5325510dafb3eb0ea7dba0fd20dad277199b00ca9ef307f3ef32dbec3101f3320234e628cdde61a644cb6ab3d516a193d2743b3dc9a1fc0a3dc2774daed56019eaad37cda5e707588be07fc20bd15ed24553e3355907de6e23d1fc56a76bfa9ab3ca6e60f7fbce2a021ae3)
(br 179
(br 118
(pk 8 22 0xa2d7adc35f36783786baf9a981a462a7668b0bf5bb5dcd895b8122cdc1121ca72f95bd597411c281bcc147bb9bb8beca89f7bc2ab4f2d9fd0ce74e9b34a28c6a315747fc6febee673cda4c31b1adc63b13ca18eadef15ed4d7d20e4cbe1315e7f0ac4f5c376915fec2656e56fb0edefdfcfa76c31ae053ca314b09a2bda5f2dc5113d6e4d20b5d8e37cf0983a266379667be808d35a02879fe9ccf16d3a6c05bf89ab78bf5)
(pk 9 31 0x7bb6d762b55b74c463e675f5a64a2cc45725530d63a25ee914536f9af36658a657ea56e65d128b9ba13ee39a8673cc3e712c10095053e6cf4ac71a6a6ff8e3c285b82787f1bce5b74147f888154eb6fdd605cc5b665efe519f18dc98cf2a1e7d5f1febebb6bcb432a3011b667994c2d1116a8c8a3233398e8dccb5d86f4483d619e7bfc04624d19656a7146dfd4cf72ddbf5399517f747c6bf270a32d25fabfc8a3355832fff522b6d4ebe379a8d77ecc673c518decb3ad6f157b3df2a7e61dbfb8c7c6718093864a6823797c8a6a942d0a41864fd2889ca30f3993f3fa11d13fd51055c66a2b7fe159edb53edd29e91c62637ec5388a4fd4fb327516534dbce6a2eb0a88d6b71bc8cd20b845ef63b9898ba2b56ecf4db5e315184ce36dff956467328da84e88e30f13664be0a7d378d5298e2dc5e8fe88a9c4b2f8eceb257420b71dcda13077f5848c3a1f7adcade89ef37dcd476ceb135171fa8add7dd66ae60501130cb8c6c3))
(pk 8 22 0x188c4ab2bdb6f7d941c2bdcb49712fa90c67e66294a26ccca4088a45c9b2cab5d8b72ee2e8b32f3fd42789f7b80b3ffc5d1e8eea4be6f1e88c9407ce3fd461773c3cab9e99e7dab88fd451878abd6d45b6d36332a2fa88d09b3c34c8abfe1ccfa7c27d5e5ed3f03f9981174314a64770e9d4f58eb6957bfbdd9ea7cd3326af62169cfa987bf265bc3c32ab899d4771d139d19eee8644e18b5a42bf53d0d1bcc4e8d7e333645c369503c9fd580988ad36cfff1ea35e7a2c4e759334b4eae317a7fd3e7fcd99ed2954f3)))))
(br 90
(br 146
(br 133
(pk 7 16 0xff132bbfcf7da74991785226759ec21b6f2ad3684eb933ec9bb2fc5a0a963d3eadd900b9fa44dac2f95049d7ffb83433ab275b282ff59292371015ff1e02959a7e898352b64c8ceadab834c2542b8eb240a156e2822d26cf81f3)
(br 66
(pk 6 26 0x184089afc66331d479369cead8532ce3ff18ef52fa38145d228d1954591e56033980b11069b00a53eddc8fa700eecc641d82cf)
(pk 9 26 0x770c9569b16ca7f6693479177732cddabff8ac0622ff50c064a20f3cd983a9c34fa275e70c7f507106639547a197b13556345f2b1b9f5571723d88c5baaa6cc065f5aec9188110759220cc7e97de82720e64d22748b1c0c57e865e964816e97f08faeeef6b797b32c04b7d924c5ad689df63b927ff769adf1e0115e7b7fe59f75d22a3f30e7bda31b1c6454c24cbffee300a9d84c5f6e30115b1d050729a9c3f96f6952de6330d58efa638c0c71c33fd649ed5c0a5ffa38c98c99e34975c5f09c117492dfda5762b019d18e577036aa2ca88fd3a746c38e7fb11997f070cc22b589b09882ed283a6d8e9732693da3315e747fe839fe0513aab4bdd7c2b20ff6643197d6b5fb5d7b8cded5389988192e7180c4f648538397d9f4113bfc4c2ff43203150297c32ee8b9a3638bf56f698a5209287bab92497018e301aafda5ffac719130228558d1fe78ff02d59899ea61d5ac96f76b8eee32c9fa7a3b8d1efd8059ebe15e541ad7454c40c3be9ad697558ba9b157f9a30e92e061762cc80a4b2f9c6022a32b7bdc065ecf564fb45923fe45c674602dfc665cc2063bbefde3c7f3)))
(br 161
(pk 9 31 0x4d880c0355cac3f8721ed89e37b82e52d34b86b5a4ce8c3dd5c27fe0da0433770f77e11011b71b58e4da164c49b46d41ff2fdcb53857a5cc4ba47a92ffd0a6fca8e41742316b80bfcbe2ace8185697bb0abfd3e937bd045636b347e5fbb5e5de980ce85bf836b97ed0e1c7b6fe2a38f609324bdabb0197c3d957f809e347e7463fa2d7e4162523593088db9254e416cc8f2e8578e6d950afda15b6c0c3776cf4996e746ff0167f5d90fccab898cceece87f4532c133d2dc621fcfb1e35bda255362e7b93b4cddce9175f458977d479e58871b43fa2cc405e9f4ee9b48b03e67d3d2b39e384d4515718a61dd84bed7478f9817fa3d6b718e38b9459619a8c55850f6a58f541983f9897da6493c64c06313dbb67fe62a8f55614cb22a5097523b8a8e11047e8f61ef7f18a0f045a1fc22c36d07f78ce846b264fdd199d3309be9e810af13abf31b8e67a3fbceb1a3d44c407fd9f69ad7ab06d959335c0a632f80b1728b8c1b4f184609d18a71c58d4ffbcfcc51a51a38adb7ce9c660db76750172b541b65d292ff353bfc996e457dcf11683957c282c73a120b9616f6f09c7aede8171fc9544cb198f6a9dc7a05eae54e313f3c6f51fbacf5b)
(br 164
(pk 9 25 0x7a23c68e3fb1ba6ccd56b8e3264a38f3ccf2492a8ab7bb20ec4370d3dab0bf1e06252acc97413a2044101aabb3155b09f68bb807af04f3ceea2a31e84c5f7d819f66d2bb16e67406e36984de96b1fc7b9a771c607e917ab30d56dff83a92ef5a6ff01fd96c7a34bff4fbab616e8192d2821b407555b929517d761a1b777f4c84f3cfa4f8e32bc5f49155da5607195ef73f97ae925071997cf4a8e31519f684d5b8cd9e32f78adff563deec55287732aa2bb74bda6d444d560282ce9e928af62538c95469283331fb5192f84d31470c3b4592e7e177de53ebc8f3eb16dff8ea540ceeff2cb5fa6f792d2e4da27c27f3a8b56e4a68d846649158baab31138bf30ea86d78e8f3f75fe4515376ac6204a6131b4f5ef375fe65be50da7a4ed5c87f46eb3df43b4ff986d7bf485729aab3c7f05)
(br 185
(pk 6 25 0xf6d6e536ba913489c638fec0a01a53ed510c0dd58ea256f56152289a9d7cffcf831322b71fcbebf4163b472a337d819c6a700e89594e71a3d44092251c5a2edb2fde9dd2e5b)
(br 171
(pk 0 0 0x0)
(br 95
(pk 8 31 0x20872369dcc64fe7547aac3dfd03f26c731c672e55fb4ab35f35ad06a97df627def355ec779c669115a6cc5ed1adae056d946973abfc38f49073df62b8ef18d795f67191f1f815232e8b311475487bfb644e13aecbe051bf4adca92e268f28dae04d74a56f5628ca7d2ff5ef5b4e8de719863d715d36136b96e4a3a347eb6898d0b72709d3153e971752ee9f4332746aafecf71ec09aee78e8cc3aeb5e3ded3ee38dd1fcd3f631bf8c4ebe58cc0afa5945a1989a48f1b6b23daaf639d6af3033d)
(br 173
(pk 9 31 0x1ea9bd49310da8283af4268d22c192e4d9fc3aa0ded2537ca300d9ebd0b535b21b50728ce55767f5da088329874a91451bdc5d3cb7b59e2dcf7e97c3963fe3189262fa1b44389b3a457fc5d165aa469ff2ad4944f5fe3d0d3952274900eaf0c7a51810acf6a9171bc633d037cb91e57aae36bdcabbf0d47e2e8340cea0db68ee274de5b9bff711de2c6ea5e7ef7adaabbdd8308afd68ee040201d5ec498a43db754f482bfdabb018698de848f18fbb49ca833d018a4eefa5abf1a0db54772e958524c04be032523fda543aada624d7e1693030994953da040374606818aa2fa4ab271fc53069dcd2954916756dac653dfc772dd851eb68af3b89343157a444a7e08e5435b5636ff2eaa6af4bbda7873a36fe3584554ae78773752eb4064d9bc9aec277a1690147aa98ff84d7e2b678a83a7bfe62aa533b99f3)
(pk 9 25 0x89bda49d298b721f715fa6c4c6bda31a95f0dee5bde4a5a22da38371c6b539555a5c538b725e799e2f87444de5598d1668d4897da3317f9d258cd4ef74586b2b260d132fcadb7042669898da26956ff7985f4afa3334716e875b899f96cfe56f9d34718d9f6741acea0a9d9f32c666f17d2496264b5606a915be8e546623ae0d19061bf471989f34d84f6c871af17e20d22dfcef52fb7b4e589f6bd7cb4636dd594621d55f18b51439784c3ee15eb8768b0d6256e0dff4968f5e84fb76cea2deeadf9a1924664532cc554083ce9d1065325a2c6d543228873abde2eb3ad70113466ab317d17cd6e30c38530b8c71d11e532d8863ab09687ccbe21bcb593bce7ee7d0234fd3948a2a8f6c8f28ae74277aacabeb707965ac5eed91c7ccdffa591e57bd8e267baf96e7355a3ca4de433147aec63516397e8316b62a2ab48e7c315354fbdbff))))))))
(br 146
(br 119
(pk 7 20 0xbe13aeb272e4aab6d9849d033acccfbaebf25cc21da1aa9ea2ff49d9e15a8dc64b37c8a612a2afea0fed2ec74faabe6ff2d60517119ea6d5749d67196c960328da541b3cd607bc2b5bedd6336ba519bee655a9fd45d54f69c266ba0683b136cbbbf32cdc4667cb3944e3973d36aa02f6bb8771d83bc2372597b1346b2de66138b1e5d3)
(pk 9 35 0x25478bd9a353be9aad6c225f4d9e8f174550405db31fe9afed34da8d77660fac1abe2631da634d1c4daa4afa83b083f15a3f4b94d3634cabc3b30ef7c9fc1dc71a19ddba3051c96e1cb215dfb966edac041518d8e9bc2a726d008297c9f28331cadb88d65f93068c66bae063eaa8cc630513e35928357db238b344d8f3118dc49135fb3ffc29a3da883258c68b99682629b33c07543a4a02550509fe611ecf70f2e024aaa3db65f6e5894d61591862d7fc67adb64e263bd1884d03251ac9a8c55fa029b7766109d29a754e1c3ca42bac68989a31a9df7997c492fb11aded45cb622f3cbe6e02ee18c8f0c6eecffa65a08ef546dc0418f5c359e135ed67a1aa8f692fe8e84d022eba314f1c0c3bd501a44b286f3ad6d74bb3d7c4c8f2fc69506aac5caac46bad7f5d663bb98b4d1341555d8cc06025f370e283883198f286b34fa1c7daf3e980bd041e15db349b5046662c72f8a996aabf1368ffe35b8c1597c4fe8d0a3b315668e226dd31bb5c1e531dbccb4179c613b9f664da557b4d2ffd159644d0516dba739999f73ce78e359ef8ba6c1dc176d298edb256a45d6c46ffab))
(br 103
(pk 6 18 0x1ef5b8d38c49268a8dea88df613838d6f6a5cfbff1c641dbedd414d88d54951fb4aec0a33f53d71de735)
(br 164
(pk 9 26 0x348bbeaf80aa97b71ad6bb159ee8fc680d0719c789d4a2f91805d427ea679540a8c5f348dc27a84c37e828e37b4a9f6ac11e7f9c71ff957b7aeef172f655518d665bfc0e96fd5aebe2a93db88a38247816e84c8ba75d5e723c684cef9e15ed8db51dd8aa06dd79ccb1adfe83b4df2cdd3308f7186fd1dcbfeaff6e9f2f49f48cfa94f3d5fd8c30d7637151aa86b50eeea35869a83d9cb8ae27afd6d02a58fc225186d60c3b9ace3fa5304f1d60c043d18d74d4d6b3710da3a86be9d1ada71b345754772ffd94727f1f4d6a7c344b05fe330886d38c559e6e3074d83435fd3eb6d46a703fdde91479e02826a9b38f5c5f26105c64a7b836c5bb4bb1dbfcd5e5748980f5d0cea2e0e29fd854ffd130e5985f7dc36eaf33f94e0e25a4bce3a13dd1984c87012f9f5d1820f773cd5f2f1e17feaeca3147b68f35f6f3)
(br 171
(pk 0 0 0x0)
(br 185
(pk 6 18 0x1d626067586bb1594623155c7f6ff31da8a356f84f3d5a2e6390c9b0b740a8bfa9ddb697)
(br 126
(pk 6 21 0x262a0631b7d9edb45d84370aed9fcc557089cb228ba5f7b4eadb28c6b13ed77ad6e0d759469167b51aff9e7ab)
(br 124
(pk 7 31 0xfa130310d0714c3f82b6c69dca374606d7472e355f5ba6c7269fdc739d58a9a3aed8541ca6fafb37f3c7303f68cb55ff1a3887e6db56ed4155a43b69ab730e97278eb7443a0ecf07e77559b8ad69b2989f3c239d57d996619f887d1cb892d9fcef7b4c7db228a736eb3ece5ade4c13f98cd9b49b507cf6b8140551819b7fe77559be71eba01f9c0e9381408069517)
(br 113
(pk 6 18 0x62bb69a5de77d97e86074596dc36bf316e6d84faff663b107f6bec83be72198d6e0638d76fb1c59acffa7f5564be3819b78583699c620dbafb35dd59e2aab0ea6ccd1735)
(br 179
(pk 9 29 0xdfd73ecfbf526bb13915b3f536ab04e35874c7e813ee13ed6e7db5176fb53bae0e7db110c98e9366ffb6a33eb08101774c73329f3c337b98a5097c283fd746538cf5c0ff858ed45f8e8c262eb6dba3017b46b4aab158ae13f1ce5a5df64e1418ae3f69b5d2ff44bfd6eb5151aec9eda76d92f8e7dfb1ae7a6f4f307587ce1631a64f6ca5ccdf43369eb089ece1ca65d87f7db4dbfa183f7dd746c8fed749a02e7f339b7130dad85638aa6c044c680b7e626e13ac7f69a4bb640bec864d8e72c0fef950dd191ffb988994c6327f151abbfae30ab93f09576e8832ca2ca64a9b5f92c56624e828e71f5fba2ceb2b7462af1527ebe5902827dd69275361109ef9613f58fe5f307e0b94c7f04f1ff5d1b88ce4fe6bba9a3438fac959b5a60b9cbe55bc75a9f747ba3db497ce5815cc09d65f6e9aafb587461169a0ffdd3f5f96455aeadefa912756b2fb4fd9b26393fa81a5fe70c2e27dbad87dc545bb4d431a9b355e10f8e456a3ef1d460fb7c63a1bf4eb8fc98fb51b4d09e0ff6b2989a1965a6b6ab707e65a08cd85c26f9abad5)
(pk 8 25 0x1af79ec4d1cea8d7b9d43b39fbc1a4d674f6732b146438976c33f695786ed06be931ac96132f89262d5e8b690fe4e89927f757daa13db1ac1a35a51db0efd176ba1dac4137ec1cbef683deb8980a536c8745fd40dbcd8ef691536312635afe59d0a2e2b2e251aded63f9cdb2a8d4345d2ef38352e79556315dae7d77258097695ba5c43b153a12a8fe3584396e7d18d51acf7cbb1d05d4bbcf1da4d168b93e3e9587b773a1638b7198a87f6eb4d6ba2ecf01ab)))))))))))))
(br 123
(pk 7 35 0xf5395924592df5df53fab061dafcbe598c5e26ad70bd64bd169c80daea725dbd9a91698c4089da43178bc66bf9c4593863e6e51adcb24488f8bd5ba897d4e7a59a183ba4068f372fe1e7abad06a8f0f2e2d9e286912751e5a0f81b4aed2ea7dd4ec6f3bbb7)
(br 180
(br 105
(br 159
(pk 9 30 0x1283c6272bf4da9557da09f5967d9186f2faeded251bafc92f42f32cf617fa811acd2beaa991ccc8cce45e6580a08cb4a23c753effe02aa292312ddacf8a4c665bbe73c7114ac2a0a25d392924be77c0252b3f50595496970f92978b325ce52f5139fd03daffe25b0aa4051348c4b0b3780f979ca9d1e82522a23379cc2d64598975c46644a2319db0312beb50a7b118df8dc6629fd8e27a5d540382b43355e2ccb35146a813ac2c5294ff2329cf45a6fea3a97816c92ecaa97511b72f32df456370de2f0f75a09f7d44d11bdc16255aa7773fdcc921bf5cabedada014df22025f1c462fb0ce61625d396517351b97ef4a2377b964e70c9f01e35d7fa593d43017faa990cb9a8acc25f377592f50e4661eb250c05f289e0b2f9d80b7318bfc4f334339d3e1ec74030f21cec0331c7aa353aa509bae7716cb96618fd8f71c8ce60b2ca2e8b53e35a5dea13fb4d07a6c873b6d9ab6dd072ccac0f1f00f95a8ad0345a93ec1e07d12ccbde208ac405d7157fa597ef47ab263a3dcca62c768f14b2687297df1da05c0cf1598edeb1e201a5fa8bf8b25bb8599abb618661f4eccb25cc43cbfb7)
(br 181
(pk 6 24 0xa3bbe19eb92ce4f44f699d87c46fa0a6f3df8a0ccbd1e946b8289f62af9df0b0ce2d5735197b8dddb9e291)
(br 103
(pk 5 15 0x2aeaa6ba90af3b198293b1a5fc59a82ddb9e232f71bac9)
(br 158
(pk 7 29 0x14accff17b068b85f9f150ea48923446aafaff1983d0c5c19b5ddca4470739b1155bc1fc465e730edc829aebe6f1af23ea1517bfddf45d64717b82f01454a5f457e6620b7f8920b032c851c236f0e3ae779bc5bbd4f17ba58569cc73bf224bdb399cb745e1aaa6564ada6a37)
(pk 9 32 0x8b257d2aea4b3417f9167882df61f0ad488dee4a16fae45a59cd248b916d9165527bdc92d718c0416fb6d9288f1c8b2575a5d6487c1e62d701119794f8555812a9d3ea0f118942c4a04c566066b814166e016a8d116b5f5966e8746a0e68d1725dd5a798e4adae1f39acc6b13439dd0f7f872d5d4988e525ab056330d675dcbefffa7ffd9cd56086627c5ba457e7292b0af8cfa8bdbcfb6ea0b5d966b92aaa4422ff1994918a44bab1e458512a0567d4fb3a6bafa9639583f8530a67ea978a408754ace8ba5f47a8aac5f0d025982c4d330692355962fa0ec71999602c417d52af5ffc52ab04e658d5557ff5bdef15256750585398782baece93434cbfa6ba445d088a949d61682ff23033786dff427bd22b315d458ac144d1e3ea6584554166277df6318cc3a659e20b17e3bfcbe7d6da6cb38f75aac460d02641d410d55c251a0ddb6381e1b1e2cc08299f1f7a99617c379fd07ec906f588c8b0d5245d5f6e1cb02d64fbdee0638a830d11a2e76faeee23748b5)))))
(br 100
(br 151
(pk 7 23 0x3145a8b5225dd13c0cf34acfe2bc562d0b39662a21fd565b7ed5f7e54e1cf151328d6259345b914035626c3d7c2dd66a49b6a6eed81ad7326285948bac70895744c48c0c7591504f10587f6e81a6c0043bbb2fa081a2e1be2d1506a45247ea3354b982e32f54dbb9160f13d36dd1b40f0f503a238b06a7fcff6ec3)
(pk 9 33 0x330ccc3165215eaefa23b258ab6bec9678b4c2b0317445615d708917f4b248c4576b51ca22329bf2a8f22011db492c2b4582bdfd5a6156a0479ed8543cf75981e8b0b1f6c95f18ea7fc34d231b25cdbafb028086b3544d4021eff2f032ae8b4d88df66592e2e08fb73c4a5febf7bbed8ad37a1bc331454061a5d8ab5d134347659357d2cc53563b91ade3d01af9575f945ae08acda60648e0c4a1e7a8b9bbcc05d65e179cc0ffc5fa71c4de17f16658ae68cd6c2a9f3575bfce6ebfa2f1199116a45e77198cbfdf4ff279fe57415f86446ff29fb136526b0231db0d4bccaa705ff6b32d3ec23f50462faa5fe2cd128ed84ba1f649b0206013d549aa18ac16c2db7d450d61281fd8a9dc16c22b510ad4a0895a8bf98629682089ea955da6459bb643c713d433e61b82c2277237f83c5aa6c9399cd4564818cccb3530a5eff4db089ef11167301516db836a95a736a29faffb248bf956f351d6691431bc97d67a85ebf0cfd5ae357a8191936048a05164cd9658317f5904bf030ca53520d9273cc2cc74d4152f3be11b845051722e1482fbff39bfc0372a4f5019abfc8a53f47339255927d9ad887f6ea3))
(br 151
(pk 9 31 0xb689fe6c1aaeab0da18d525136bea768270e7583b4387f4fca7e0a77541d2693f728c5a8d1581736759ad5655c7096870d5983466cfc16088d50eeb4df332c576c4a0b538ecb24b3bdf2a7f439ca750fed1d8eab15354ef5c0c010309b54dcc7610135695555b36816963cf7867d3566b5c039dbad57fe166737592a7665fa7555819dfd40309feadd437f8e2c1a0aff4c06b2d3b2dc03ae912764b7e1b4ea38b0650fb67aff7aa3da64ec7f433b90e18e50f76519d4dfaafa35619f8d6d70327643984dc0327d5605ffbd4f4ee4602c07743c1e6770da8b4a86ab08cdda6f51abd29f0f0ea7e4b7f89e9d8a8378fc54f9641ff69866750e81bd40b00efc43b4cf5fc67cb13e7687f489464612c0dea4daaf11f7365c4a0f125f313e916ba575897da7d0f34b11bb1c97ff3eed8348c7311b51583dfe16065b7dc27fd4541af4fa046bf38fc5)
(br 191
(pk 6 20 0x2c8dea11accf50325a3cfb971fed51f7e35388f503319ed76eee25d39f646f53bbbe59b151e7bf355c0a7377c0d4628d7c51d17bb0d55876cd)
(br 99
(pk 6 28 0x116654153996788ae9b50e028a2dc6315ddf50e4da4ef6c6e1daccb24b05d5712ee9d5d62a0b47bec319e21e256a012f63b5c46ff)
(br 152
(pk 7 25 0x972fe0894bc3f907ece5f29d454aad417258753b119db92bdd8a9f3aa2e87542f230ea6d834b8c7d4df6b9dce64d08f6ce66b00bcdeab3518d4f7fcdb0d3d0f006d43b1b8abfd2e1d178d65983d9a053dc7)
(br 146
(pk 7 26 0x4b47be8192e2cee39cd22e9dae89f1af98b72c89d80deaa312fbe4bbad576eb944b8192e2c345b806b248e6acc7109d3b5f5663b27e2cfe8bc34e49fa51c39512998d665ed8c6188c1b542f2caabd25ca36a30b6d9a1ac755118760616759aff9ef3711f8c52ced153961781bde35bfc0aa37a867ae4be699bb6028d147df1c491dd43bf)
(pk 9 28 0x1d1be01d518dfe8b35519179a018f6e86a180b832cc09ea30c6c5a39e8dcbf01ff9abac5fa8e2cc5cdfadd2ccb88b60c15d60b539d4fab3772fc6e71184340dba01cee6c4e9f5663b05df35f828a84ec960a62a7f2e51aae59e64505d43994cb7d81817c88acd4b2a1c72d5ce417037dffa1bac4b1a7bf46e0b4ded8315da6fa5a87156baff7bc04156d05dd682a73982cf9bafdccb39653fb78417615555476b9f4ae6db7c4ba7031c431519b89f09dfa1fc368b775bec03f6a0f167a7d860185fa8c42ba35ef3946b2c967cc831665aae06771cc0df5633ab0ab6aae32b145d832f17e03458e3cc34b2b693c3993c966fb15f68207ea258ecd7cd105b7cd2e279cee851dafd6734fda8fb05aa6bc7984972f37309461617c33d4a0fbea8b96522756f8bcd50584c7aaa32ccee6b9349516cd0d23))))))))
(br 105
(br 185
(br 159
(br 107
(pk 7 22 0x25396bb15f2b3c4b0cbd1a2ec29cbadf64d66450583a3e4397166b40639620fdf85d3c6724a68d4fbacb28754ab649ae1f315fa0e26aa4625f57f8e4a7c0f78ce4c3cec2dfdc9da2cae67eb96a5c3eeb11d1)
(pk 9 31 0x1ef3c966a6ce38592b3a99f178b22e46ee2359116bfbfe25758e85556d7e3c405525716d6b0fe2dfbcec91d95d90deebb22f3b444bbdf0de379c518643975dbda32055b5fe518b723a8656f1c26c76af45a7db55928605d74b436c83d4f771396b6bac3e67c8ade43f690c9f1a974866a918b16c14a5449564b5cb75d095689aedde73c6d75aec735a70107ab68b84d68588bd5ff0baff48a2e8fedcabe709811feb6822b82eb6ac912cacb52e8b3aa44043c3e2dfa02c713a13d26d75d69108d6a0a90cb1d05f60e1ef3bff3fefe8856bf050babe25ac9d7621367bec4f76e4ad73c5662a8ea1dd620d361d394bf8f25130155320f0d4a3aded7bbe1534b2fa31b692e18a7fc0fa277122b64d5782ebf17568f1e7cf7accbf1f1e3a718afac90316afc95ee72ddc40abb01b5dfe16fbafd8ed75e7288f9c88bae515ec632e7bbcec73975254b16c889f679654e543b786524d7e5f5dbdc16a0c8b2b01153b7a716e39d7d400ba8ad6c16ff47a8b5c023ea72d77))
(pk 9 33 0xb33ce64aa1e07d1257887c05ea2764af6ad9e363914073e2ceecbdf4a54f67bd544450daa5f43b5b1d9aec1b4ac4a0445fd456635473d5c8964fbce0788df51603a388b8ad9e5e335507895e36e876fa6414f7edc7a92dee52faff1ede7eb63a8876551d6818f55b5f0940f4b5e0cbfdeab65105638e2772d410f80bb729317dab1ef295b648970f7d8b775ed9ea637e12e3d3a3cd4057d90c0fa3e1fbc5bb14f7ed92eb43b05db23c7ba3c73b310c4b5c34582ef102e7605b75c9ef6f60faa07fd3fcf1fb01365c6d059df72c55bdac905c3b02e2cc4991f96877ee82a48b55ab81632d43d8954f9c72fadb739446b24b89dad905c3b55d164b8e638c83df40aabb74b4c44d661651e2ddb6f7f793b2b14d925a8b35a21ee4edeef8db89ad955d3b2fac92d02967eab6f41b48b776380d3b397bbb7910b3678297b58c3ed2b582e3cac732c660301d7))
(br 152
(pk 6 24 0x98b242b16eceed99fdb8c4339d5984ffc79416fb73be650ad74b2a7357711afbc35296626f380ac43e3a8796a76ff0e99677bde23512c97b48180b1709a96ab3d)
(br 146
(pk 6 27 0x3dcb32599f330fa47997dfe8f290aebfd70ce2e33e5e916b87ca58828e277965af12c76b24eeab437bdeaa7353d)
(br 164
(pk 7 22 0x5eff3562a9e4b1501808690c9ed92ea897f6014a721df37f1bbd96f7ad75170521fbc4783c056ec916c0a2f017bddf19ee277068aebb539ab5d2cbdfae0292eacb69428e2aa0b7bd7eb24f7d5af69)
(br 163
(pk 8 26 0x2aaa263acb5665e5de7ceb625135d48ad7ca22f13457566a731a068b96cf5af17c88aea187677b5e768b43f3d5f9b292d756f2742f031ccbd2c49cf29f67cec5ae41a913bd6f310e43b7d9cad2b5e836ae4b67a77ae2d6b8bef493567d9f467d1f31b47ca577be4ef3c7a4630e17f7c9e3fcbd88b6ac52e423244961f8fe07f7afbd74ae01e39a25f5556d7075481a5e941dff35c36083a460ed44943688d6f5f8093129838b8f8344c92c44ec66824a8b8ecf985e554d59aff3ed755617967aeef6ee506d73baad3b0faf96e0a0663be789b14d6aa5dbf80f33fd884cab5d0775cef5bc1b9d05928e5ec78e64b9783fe93a35fa083d43943a9554ec0c55af259dcb7ef)
(pk 9 33 0x1eef4314b1ee5e027293bdb771912468948eeff5a12cca770cfb0b79d8ec149d951e92cb26a52c50eefc529dcb83b0b05c5a52bb015dd4e0bf501e7a520b563dc5b89f5b15d560b18c3e52bb512c9d634b4bedb539a8185e869160c715f92dded3f05cb7ded79463da42c8b42c9da91358af44eb518b3ff7aed1e05fa8a6ac5705c06efbce770153d9219d5a9da9d4a192c5eb68cd7e5f05eb97602ff690a3fbbce72cf6d9cb32838ed07e95ea911364b87bce3332839587c5c748aac967c6d9cbce59ac9175ea1f1541d6f134c522820b7653e88080502b4d71474fcc5443e6de7ca7c3cd7d25900ad2f34ac9155231ff0310779ceed705488754e0b2c9283d7c315bae8166562ccc60a67d897c59eb87d445f8231d2b58185f76528b83f4e2d6db5f57353b93e47fbc09ed92c72fd964bd1c3414bbd4dbb7bde064a01c8ad610f4e35376c174bad65f53a3eec1fc5353bb5ed37e30e1acf988973f2856ba31915381faccdb0dbb3dc765fe95adef359d9ef3))))))
(br 151
(pk 9 28 0x6a37df53d996d4aa0c4a51a902e9cf529efb35e700c3cb330b509c5c5b5635d73095188c3a40cc8ab3dfd5d0a2bcd5418c82c0d86ec51559eac619abfde8d4a0fce7b42c5427fe7abfdf5b662df1ea0b5e27bbe8b2d1ac5541a507877e928c27c0f3cf5156925a252cdc507f11b5ed4766996fa291d8a917eac2ef8ae1d3bde7eb098062d68daf67c33d759ecda4779ca979c2bae13a7317063897e1e5629391cb61c5bb7f2d78a278a2c3bce0f6db643b551f48c3a8c31482e224365b3748454e61df2ab6e72b7b5e51bbe62af6db5b55741714879968634a9dacd24f04f66d5f263f847871cabb5e5b1345bb956ff0b7d125e9759a5da1d945fe4505b740cb6614f66bdaf2a933c06c39ff3613861449bd29bf098ba7745d6d66bcebb6b988ab3f6c0355b6d366785accff32558b3c56af131c2a1da89aa98e2f7b35367aab00f5dba770781)
(br 159
(pk 9 33 0xfb07a515c6706b5bacbddb97d36d7576b3228a8980c163e818432dc6ba07f6b3511ac5c165e192a462448efc4d1171791b3e77cf08ec916676ea2d62c598089b1ce21deb3435a35ff0bcac15cd48cf1592822a388acb57e0bdbe8ba22dff22c3c32ff07814bed7edc86165924a05e803326785d3922eb2d09a9c0495ae0569f7bed76a4fb08eda2bb5d3656c2f8b2d1c4c5bf0176e52130b1660629b248a3d25b1ffc2f8b81d07914a505d7fff42b512a2fc3a03ff05a094d362b6b88c5e17a5330ae82bf7d37c168ba2ca665888a67fd7006962f3defc742d92915b1d444cb70bdde4508d361780cbe4edaff623e88d6d86edd7677612689f06686e8454c7291302cc7453a8a92db33b7d95f99e63a2eb84b3cbee06b44378c13fedd0b656d2e2c7293896d010af6e38d920be1bd364cfe2e9e935faf4672fe312e18a84cc929e363b3c2f0316e12e2a2b67d3919678988c26235dafeda2b829844c5a5d6284ec9290e2e54f94e946b12e3a88bc0b161785e0a29fd8d713450312ddc17fd5b3b727cedc96b4ede2c78ce2b3f5)
(br 109
(pk 4 10 0x59bc4766ee8ebf01ac967b6df4463fde317)
(br 179
(pk 6 21 0xd98b758b6f2971194a31267bf48d1ec97236d6ebcdb5f0ba566dbe529f5d5bdd672c5bb6663eb9e37b96c6dc583f37cd99e315bddaeaba1d97daf59fab34f1)
(br 161
(pk 7 24 0x117eaff2fb14ed53c5ecf6c82eab8a49b55fd4575b7dea7aae7b350e7ecdfebd1b64a1eda2b83da64cede44cfbb72955e2e3d5900bb7a72da7a465ad3f653b7eb036ad7db9484513f55adeafc4b8a026789d51c1ef39b38b1eab603440be6ad)
(br 199
(pk 6 20 0x6cc192d347e1fc9e0234285780eb80bb20bc152bb880b5733d0d576280b5eb42894a8e62dbc21ad0a0a43ad62e82ef7)
(br 191
(pk 6 17 0x5e2907e4f0155dfb12cb73f55d16b414f79c4f121df80a3b117eabf0edaecd3c40bdb80527e93669daf)
(pk 9 34 0x3d05343b3fad50e0b9b341fd4e7b716ca9a05fe8cb8943e79eccb35b178c85dbf26a70ec95761164feae0bbdce407b717bbfea174ad4ec1966bf07ada1de116e6a89ef3ac3d5e3261da833b72a2dcb296dded3d983c2a9483a93d5965aff7a62e7ad8941c5cfa9882e1d5f09d17d8628bedca5fe1d9c964b35166d3c5725dbc75817db0b45dedd8b16176fdef18ab6ae7b326e9c5e2d5f5b4e7d46478c8d443b255bd9aee05f1dae3d09895f70c132bca2df014daad6f4163eaedc5b15d48f4ca4b3d99dad74ef87ea7806aedd5b4efec8aed98baf39c84b26f38083c5ba8b75e303127f7ea4af3808acca15f577f87da19715b4b79e2e720f76f54710d6f471eea38f5262abb55968a793fb63937444b2bb65e707bb755f6cf5156ba2dd76edd0544a4ca4a2b22aacb73c434fcaf6c9483f7d5d8dbeb85e86642d37c77fbf53c62bb65570e49a96db5ccaf3bb767919f652c2027736dc8ba78c7694b179ddb8ab95efb174f1bceedc8cf54a16fae346571e30f3eeda12ada2b309aac8a2f67b662c13d3f6fed75ef27ee4f198715012bc64df79db20f76e13a25bd49f71637bbf1e8ec1452b78bdefa5af07662a265a097fdbbed4f259f6959ef1)))))))))))))))),
(br 151
(br 179
(br 133
(br 113
(pk 9 34 0xaa27a1a9f15e10ea5c22eb7cbce318f609057c7ba39be358f594c264b5072ae3a6ccb3c9ab15561f510d607a8b3e2bd36eb10a33550f9a9b86e54ca07c2dd70427412680b82e581182417a3872761e6669b3259a9c89dd78a1ed50166e10b04ca3dab3f15f0c538781f56ef1ee43136834dc11e577cb5ae8489d9fd9d19519856689eeb28c9fb935f2ec7f93e41fc91e7ba275b4c38c3b96af3e45a97cd5130e724b9f9f22a171b98502e2a975ace1e7eb6a9f863e42ddf335ea8ce631f9b95067ecd5b73bff287bfa332be50473b3c7f30b361e4113b36eb05f15e24c1524be5d68354562158aab0fa8fb42afe5e58528d3f2f83fbc43c4d1a9d073441de2c23ac153cfc78bbcf9518f6da3466e4cab2648ca9c9682a1f99478e3c4337adf33d8fe70ddf35415e6b3d554f5a2afe4f1b48acab53b2aae9b639be5b44789449a331bb5e91c535e13720ad4199cfce1c6b559f2ef0ac9a395a67f9c73cca2e6df55862af34f93255bde1b52303d3f32aa9be2aeb5879b92504f6aa95864564c2642fd)
(br 101
(br 114
(pk 8 23 0x1aa9dabdcca65387bcef9dacbd8efce97ff23884492fe3399468f5bdd61d6cbe4cddfd7fdf2ecdc0b6850f093fd27a72e765b0e9a14327e6e2bc3879d9386fabc69b5bbe439776f2da23f5875610b823af5796f64d111a34bd57a46edd6a7b0ad168535a342be92ed3693b2702d46d1ce6dd8f096eda8c216ce9edd61d17c26e13d184d76ff46759fc2823d92a9ddb9a14326d68e5f70e2381107a9e86eb1a6770a493b0d7b418226687b1c43a779fcbf087d2cfecebe469b5a99cb12faceb1177cc702c9a6e75b35f58ef95af579ee1b0c676871ba1bad681afacea08eb4344111b8349ca347b1d1922e96b3f994bd93)
(pk 8 34 0x946126506c710e6ad1d9f05b4a98669cc21ef38ccf4d2d74dc53f4db3fa54e21c65072da997b6fe2bd55347c78d3c7e1d28f43fda6130b49e2ebede649d626b5e6d09c114c654f67de776ea7139e83d7e7b09466ed56e1c70f1e77ccd8f9df33bd85185e2c725355d8261613d34947891cef3deecb6a655784e3dd6675763bf763f425d1367f4782d19276e262ed3b3e078f93b75f9c76f76d7344a2522a9c223d9547325f534b99fc9adcf0945343cee789a09ea8cbb33a4ee3f09ebdbf4266af21e466ec16492fbe8d19b1e9b274f184437f7098d4ba1817a55534e1c6953559871989a3c7b4dad6eb61e61bcfc9fd3ccd5fc78e64823f20592c10e49b4214d2bbc22a6ce42cb5a5f2a32afed1))
(br 95
(pk 9 32 0x208d063c2132ea9cd4663da762ef0fd26d0e8d6a6c6610a953f25ce44c223ef69769b4cd3188e65538d27f6d107265a1aa7099d4ca3feeb58e2bf36623b65e762a8753e59729dada3353d0de20d61f534dbeafe0d07f4a29fd12cde914ef16e97f53e6ee1299ca6c26a7cbda6d6d5adfd053b6979c6656047354e31aaec268d6d2cf587b2999a4db29bc709634d35abf1c56dfe6518d1aec349b4f130b659a96113bf9d30fc8b4f65de3b3f94e16538f11aef8cd04e1cdf2b0979f58d6ac7cb53e8d1ede41aa7329316a5d3fb68d4c3f2a3232f9f2539330aca1d4ed6b06998acea6fa7e9763bce82faedde84d2eab19956e1c6ffd53c82a625a5cef32915566fa53ee3b0a5197c3c214a72678b1465864b7c8831bbce49199e92c78693356e153a0f322b0a691f3094e478e14cba1e66f5a3cc2a32f84b9a9f8baf715ada5b56b4ff0a0e5f1e21fbac68d3f38705d1f4e7c97b51856c29fc126669aa0e35788b693a728ce6668f1cc9a45a51e9625af8f12f8f90a39494edcc34fddfd1146cad3943e78c167d8f5b7093bf3987ac1f789f87c7335a9b9f43ee6dfcf)
(br 109
(pk 0 0 0x0)
(br 93
(pk 4 13 0x14c959d24a9edfd3b3bca32d1751efacf)
(br 187
(pk 5 13 0x15c1aa7255abaf392899dbe114f1a97130f4787d8a91)
(br 106
(pk 5 20 0xc2934635d9a350ef3ad6cf63aae6859d19d509ae856742233230fa447b851ec5)
(br 124
(pk 5 12 0x534ae69da9e6592bc4bd930ba6ef3946a9ef9e49)
(br 100
(pk 6 26 0x7313e4abca8237b396ef947150cd08dcaaf2332c5794cf11e51e2346b19aa0f997b0d261373f739878973c4fc2deec29be7a778f2b346e1bdb89d79)
(br 71
(pk 7 27 0xd2289b708822667b9d60904c6198457b1cb21c5375a7683ea9a87555635364ed4e115acf216a1cb6ce8ad4fa7674212bb8211e38f3e715e6f964d0a19953635a0ef976e4b843a93b5576edc950cef397aa69659f19b34a33c4f21ecf)
(pk 9 27 0x7590433d2139b9d74f15e75a9d514748dd4f8cd048d5635bcfa4c7056b346f389c66838ac6b76e4b845b6aa7e6e2edd7e27118d6ced38651a146ec691bcf8e3a8a307acd188c6b262e86df3e0851a65616941157a57e262ea091bc41e6f9b42944cc41aac2bb7b469ce111288f4956fc6b2ef1c1bdac6b63930ad0423df336acaba6bd0cc68c578e9faa8479f18d856b3487857df37f11299bf8cc9b578d341d584d469c7a69b4e4acf944dbb51ca75578c62e9beefdf8969fcca27cc10fec71a68c36294528cbdf5193633415389b3ef3bbed263f3298f5e20fe91c268d6d398799a0fab09d0e51cec6506e75c117b9da9e26b489c26889a7578daa231aca33da4a5d06b0d3895e20f0cdbeab792a9ee973c0d03708f63f964e59a11306888f4d08c70436f760df3d829d9677f39c834f1bafc9dddf7c1a114137c1b3b174abdd9766306d38bfe9edc18d8576d4d83f205741bbe2397f1e555d84693694e4d29856b69d82c3cd5f8e1b93e1e7375bc17138e24e8c635a4d0b1d294f9d48d55f)))))))))))
(br 126
(br 125
(br 112
(pk 8 31 0x38783b1c8390e9b7c98e4e5dd39f961f53ded3dc9656238d37cca0fc12efe83f845d7429055444828acfe6be74bb6167f342238de2ebbee6d48fd4630b50dd14a31ec5d32d779e08777d0deed5e34a3613af985bfcd7219071568ba1a0b077dcdf3643e5bd93bdc473585bfe78c55f5f48defa5ecdf0766cd23e2dbb08958f68f86a9f7d1748a7a302ccb35f09e31ecdf7d5d9061be6effef83fd62ee0f31ce3f7fc5bd)
(pk 9 30 0x52cf969e59f8c41a834599632da99d83b5786b9af1d07ff022d4f4c83eca63dd83ea6057fe6aa0d1632f4df6af3f188332a0e533dbbe63d38c5794a25eb1fec71675e83af2b57b0acda65eb994a623aecd092c654ebe1ea0a9e20f5d7953f37c64d1bac221f3cb6af29a288bf40e24edf16b9e63424d114d56f6bcc75ec4723f0b146f2cf92bac6f77d763db9bff3c0afeadaa0f46646b387059d54f29a6cbe3cff8be9be62ffbe11675ed459946e35b3f97ca63e32dffae3929c73e94eaf67c251f268a51422ad77d046f059bee6ffcf0ddcea9fc63f8c7d4f697ffb8decfe1ac66836a0ca9c7c795b429c386faacfe5dbcb5c329433fe52cf86576343cdf54e82ff28c9d758ded40c9433a11be73ccefec9eed4b7b3745bd1abda9eb5ea77db195717dfe274f5ae92f678d2ea0dccd60f9343fc27589a2715e452f936dd0592aae3789a5ede70ddee43843ebc3316cfa19ed11ccb1b7058de2bf09d76d04d2777e77544a77d7665a84ad60e2832b357a9ac64ac52fe386ec22b1f07b15fd41de4aa67c164e5f823cb14bbfad78ecc5a56f3914be0ace1c327dccb63a2ce5e8d))
(br 113
(pk 9 26 0x39fd17ff4df4ec566d32a6c7da7337c82c66d2672a0ca36698e6664756f8dd04f6b1cf10897f5cfa6fa91e2a0f3e16b7129c2dabcf2c66526fb5e88a72199f0b0934344be4daa0c224c6e389bef694934c2e6661978b7cbec71313e0a3c3d709dccd637c51dde15c10ad69cc16d7a70a3ebc5f37051f9295a389e2c705e1b75cc4ed9196f22627f14260b1acc772ca30addef394aa89f2fe7c72face6c7198b0f46f3968b2f7331ac1667c2169f99441f96871efa929e7c39f424db9af437293c89a6859e78867447b8e82cf8d8a461fac767caaf08a89b84fed3efc8bedf249e2510b412fe0dfe99450acb5df1b9ed2bde73ab98b48a376ba94586d9b562ae6936a6cfc66e2359f2333e4f664579aecfc526d04d77acfa9134ca35f36ac5229cd4337cf733a21e9a332fc924d75251a75b4986f9b9946ffa53d22fad08d4dd714762a2b5)
(br 95
(pk 9 31 0x2f2875337a796293a94c02ef6a8b54c36af5dbebac6850651c6e126c347c1abf9ca7e5b3293a3d9c3b082c5668447f72e2efb34b46578baf98f2f3faac0a3c33cbd73559743a8d5dafd226855741df2fa52592aeb9a30f8d6be6b8a6a4f155a29ae0fb7cb5418f6373c554945d55e78d7453d263c50cf7aa68cf25908aac4c389748a0fe78dd9fe9e1eec3546ac6113465916959546678ba9de4a65228975c70e4c5f437a13257923250cef6b92a09ac78e747bbdcfe7e1c83c1cf0963f560acd0b3fad32cdf675565919fda707ceb0d1e5e9d5e5dc120889d7e723f3d85fa52e2d74d8ddb234f2cf79de2a7042bbca35fe1228348e7a5063beec5d2c8fba9af69ba2c794d1f34f9f733c97ce1cfcf59a3f3138f11a13c47bbb7593bf68d1e27cc314713ed7516f6b35d6b6550fbd1a12399897f976e61cd3d6298a7b45b9986196c1eefe8333ad088e6b1c39e99b9d5d842fbaded7e86687be6bd5b5)
(br 109
(pk 0 0 0x0)
(br 213
(pk 0 0 0x0)
(br 99
(pk 6 23 0x389b9f8c795df396131a69fb44e27c565a5c46b8685a59b345b34470161fa188e591c5af4f0914d14cd2ea7649)
(br 59
(pk 6 28 0x5f94b9957be79159dfcd6bd4e6b9acf2c6dde994e65d09a9dcd9e377e31ecd0dae536789b5e65134f2d288e5c4cd5f0d85bdafa27cd08374f06d14b4928b)
(pk 9 30 0x4120ea73e8d957aa912f6f38eb041bbad906d2fb9cd644bd0ac57c87cf726417d63a9e1f35c6c4d7429a3523d41451be2522beb1445595f9eb35f2e62389a1a366dc1b2afbebca708a96b39f29dcc8ad09761be0ff5c8a7bbc4346c42b0ada266e6b8983e8b9e28d4eefa8be5439f8ca62fe6a44d7aa52a27e326d10ef3a0b51c3ef4a7c226acb5e79641f68669610e8252c236e9437dee38dfcf057857ebd09945d1ecf13cb6386b6937de97c21e7641f6f307c6e9da0b0bacfc6f6bbe26896574f07aa58ee62ba23acb3dabce5b5e0fc4d6125e7c9dafc967e33b56d6bb3c3e52373c9316323f9da0f4ed90f9e44c41a7a23d1b578db948dc6826eb8874ed04e1cb6239cb5391fa99c83eb235a2845f751615513731474eefb42105a5e2348ff1c6635941f7c5d39d3dbf8e4dc1ae84a4d19449adab1929ae21ce67e353e2f6d4daa269b6bc128883371c3d8c6b7a58c6e26bf53a0bc9873c8b0c2c6f94e6f89f16735a694a2cb5e8f2b3f866f2796a78989a14e38f641a7cfb3daef686ff4924511))))))))
(br 112
(br 125
(br 118
(pk 8 31 0xff2bd707bdc165a20c3d2b2e89a5ec6f8eaa9aec54351a9e712d4587428e10f8a1204e54f53ecfe68c41b0a28c3c73077f82d14ff4d90a4d835959bef442e10ad8aca08a7137d16215e995e594c2b0dd05e9947cd73903e6b47e73c320ad13aecd0a2c96aa6529b0e7cf729a0eaa9b1bd762eb505a27d73582aba1fce441b0ad354f87d76531a1cb143eb5fd9be558c3fe3853e561bcdbd5f80874838402a7c6b4db1cba05a8c7adf0aeec2b015fb906b286ba79a94dd46516be4cb05762387d9fda3be5674d18831743f82c6b0137ca37fb09aef58e220dd14f2c5dcf0e2678f88a4186976cac2aa6a942d276c9c836a88a839be274bb6dd85fe96cf197e4d27fa58f8718beb)
(pk 9 26 0xd5d81299593a0f37c7a33aa8382826fad672b4755d2eb6a2fbb3f95768486cf2e88e0137976cb14e0e1687844cb7581f6b7a22b09b886b4d0732c238e61299514d0c6f10ac29bec211078f46c77e1dabccb0e8a897d6ca0ddebdc36fc7a3894dd6b68b67e010fe61c934370dca97b53e5ff5c30a2b4726bdc1fdd83c1f9735c091f7e08abdeb87c1f04691b89f68e1d7ba1a3f414553bcb0db92c05eed789cea861f4107b5c68023786fa30c3a7cdf5d8ae8b7bbbeeb7a29bdda8976f84fa4a65aeb1cc1e6946bcb8df4fe0ad61c7acc21fafc45531154188ed1d7e7515058d734d9cca30f67cd69e3283bfad766659290aa70eaef5c16c2ce8d79837ddb0ade26a3c4e7ba3f9bbe0d5a5aca8e13bdcb457d4d30d54d1cbd654370d63a1fd31c379378f04ac1a1e17b430ae15a37b4946abb5781aa759be65ff))
(br 113
(pk 8 22 0x1ec107a9e37d466b92e7c93cc3c3378b5cb199846f651bef6bbc7ab2077da8a6b9ea9f47ed95bd8a722728d9a48879b81e570ac444e565a685f4ef7c85704570102cef10dd1b902cd79f328f121462eba8c2b7acd209eec50f2d6b848ac4bfba1a324e74dfc905ae04f7436869ccd29e0ff5c566f25c05f23367c686accd7a1f6a4c7287cf556d20b4d9a9f2dfeb3dc04cabb30e9d46af90e9beeb77c1626c16141e3d1f20e7c519e8444e0265c72459f5a4935d0cb6ac4db5262af09ce0ace39f34d3e9724a28616fbd0e89a6126eb0f8df11114b5d65183cdfcf85686d7ab1155649174fcb32bacf58ad4413599e16491355e6e6d52132d7205abd3678c572feb59be7d392feb59e5a8ccdcfb4a64bda7cbc49701c50de4187c27d67a2d1ee095)
(br 83
(pk 9 31 0x2a09caebb9955e0fd06479be1e15cd0773fa9c29dc3a3d85aef2d4c371b76b9a1175ed12e6b19fb89a3629d590441977ae343715ce555cca75375ad6f41c04e472a8d2e6bbdefc3dd393a49088577894ca878c1e620e51ca6fa3679d4f10f93ad79462ea9f3f8bf839bc56155389dee67e9e341e33773868f396efb34e7ee9b1bde9329e47934b83f7b5a9fd4e1b69730d0ddcb26d6c57d600fbb3e37dea831747a41e74e3ded6ef8e2aba27a454e4a26c36394c86f91390e08d1e84e33088746f15f3264129c99461b4f1ce9fac37139caf42d5e668d06fa9ad0904831e2a6d2e6591ae3a21e191f826e93421f9cabf81d83f23c437be4377c1f8109e2602f90d1e7d4d86ae8710dbf35c4c94f129e7f20bbef4822ff4d299e2a0c2be903f027284f37de9ceff595aa3e587c83fc60d66e4d360fe95ac1a222b0d60449ab2af09ee1e8a1e9046995a66bac92d221bdf8a338a9eefbdc5d738667f08861ac87742ac669fb4e79d0880bd77d9ec76af24a9e821f6f83fd60d75a2a9)
(pk 8 23 0x6875c2ceb8eb4b2bd578d53a0dd89a535d9da7907861b712e4e0b3af126fe4ce888a6279fc2f61baf9f09c08f15b0f9605df0d3c4bf89eeb5ad76d229b7d24d4d00b5c2292e6eb41da5771e06df8dda5e9ae3322a9d9a39c0badf2bb69ab2724a0e20c27cc8a2d537b4f1083eb91499baecbfb643ed24bb7ca7dac6840609e9cfe5d7840e906cd335be66ea6b145701156f92fec5a74b946a6299b9a6d67cf59ed1bdd62b9a1346a719994a704bb1a6af4793fa730fb774ea66a66bd3993427b5d8edf1b9a4a71d3640c103b763473876184f55ce4e7378bb53c2872fdd4f15d9d25b349ccd7b9cd9a8637be566d6c9ce1fcb64172bffc9cc9b59d33bae4cd93e31bf58f8d4f2563ad6eb66b4e7f20898aeb594673cebdca6d0d5))))
(br 175
(br 125
(pk 8 24 0xb4678973a3e33dd79d52299d9d403fe75c7885d729c1fcffee7fd06aa1d7ae53d1ca79b6a4783ef41e451567bff1cc72f90def31e9a8d01a6e838554a673c7fa146d1feb7441fe81dd76144e793937e09f71c79022f7d6a40f753480844cb3ab3ec26976e68496b6ad60f3a89e6e68e6c79078f5efae2af45ceceb5312c0c9f714718d1687557cdf41d1668496319140fc729ada68dd67567ccb6117fe8f9f5569c1065ffad717deef4d77500fb4fbd655a70fff9ee4510626af2a9d863c347fa8a5edae5347aae783e53e3f32b)
(pk 8 25 0xd83edda586dafa72abd5f84ff927fed0ffb9483652a3036f75c519db8d9b94eabcf3967c0fd2cb2e676a74f5a7ddf2bf9f9a751da39effc64a0fec3804dc4e4fdcb18c51dd645366723b71b518379edf342cfc32493a751390f3fa3c05ed3d77c4abb29eaad17755cb07c9f35eac27f92ae390cf5a83e6a7a86a0de4abe62a9b80a7627696ba1bb9c68cffa1f1a56d3857c79aa834116f33c86b423e9de1f357b482f20fa28387abcdedda3c4fdca8df34286518542b457f197c521f436bfdc524ddf342eb3704fdc270d4e130f55984837315cda3bcebd72faadcc7787a832d722d75b1ca4be15fba9ea9eed44648fe52992d789f7b8dec7b0c57455993f2fab215823eea70f9d4a367cf516373420f3dd9f7337d4eaa3a1d251c315350dc1ff))
(br 182
(br 63
(br 153
(pk 7 19 0xc242b3a0b1bd9f4e61f6b3e20ffa28a9f46815e674645a7edc61276a734a3515bb3fd1f817edc04ff26a31879aeceaef97c56f72d79e41ff21192f87c8ad5e53022081c767857f49402340f2667f98439d3edd865aeff6a37a9016a31b)
(br 169
(pk 6 14 0xc6cf83f4e616f92808a514531afe984cdbfe536a19d5e058d1ec78a49a5d86b7a2b1bc163d8e7ac4e4531dbe7d8f0affc84c71b)
(pk 9 27 0x53fe5fc62ffbaa4a64905a45cc2feaf1e9ad2270e5ab6df9f63c73f9a71519ff2c2b59d089a5d9acf5a84253396bb9a514ceccf23f724c9f9f2a31afbfd27884384be737afa15268e5697e536bedc6ebd1cf3ef9f4f4a472cdbf266d272f42a71127e5ae58a42182a31e5fb4217514b50e7e5e3fe3649d69f96bc78f7d6d5ac8ecf5ad2214e51e0265079be37d4fcca74a3c5a94e6ad75186bb50780a0947497b45ad77b43a5fa5412a1534328f17b02678fb5ffc64d94699270e6f87daeedc4dcde8e65307e87aa5a9fcbf8c8abe9ed029b1d534e840b51899d5bb0428e08f90456df3eb48a44d0332472137a61fa6530ba87d373f1e87de214ea687df5a84c3e2af6d07fe15390ae79bc327337cd5edf76ba8353b5e45248de0b1a6141017f987391aac68383c7235846f059946bfecf3081146d1af468f52e62d6f4a347fd218676e02b5b99aa3cf5f41aa56d1b04df7fd760b248c9d433db9f8ced25291481ef478997d1eeb9ccdedf398d39bec78a46c1bdb6e0bb669ced39c51494f3da7f69a4f4044dae751477f86ffa258f2a18c04cdbfefa1a379d42bcce7dbb5cd)))
(br 70
(pk 8 28 0x1052ad69fb7f4ec92ff011b67c0b452d66b0bbe26860dbd197c8a8d726d2a1be186dee5319228ded7683f47ffd4fd76320b414eca64aedd644ffb71a3df356b33749ef3f13bdf2d7594faf1ee95f54e9b0dafe0fc584c554f684139fb5e5a1b29d7f591ee64850942c5618df3bf9bffcc0ca9fd411517f4aedc28fee3869084f15337ec784229e37dcb249037ea6cc9287ce61e32e15ae19358d08d9e8df35c3c4e59639f8c6b823ae7c4a8a68c05a991e6415c37ae66f86d8f631aeed1ad4f5e8cb89150cd1f6e7d6996ced259874d94c944ea7adec237bb7010da8c45266389844ebfe17cf5bed21b7f8ba4931cc899a308e6a9)
(pk 9 30 0x76e5339e69df085ff139a17526d223842c10acc914fda55e15aec71d7fe9f8c94da8a6bf8c3db810cb7c10fcd076144eb7966762d518d628c043c8a13e3cedc845190c7f864fbbd758d737aeda8f4d5144d1be45191f3fcf4c635558deca6cd76eeb7b8c914bf84d710b347b77c4d1741e9da9e49638caad7b31dee6bcc9f8f61804850486d08bf9a1f55976d5d6451a3526a47aab008d4787c6f539a9e23607c684ea7ac52cb375c6ddf06f98451b73fa3dc2114e26513e2e9a16be74685f524f73df994ca36be18983634b55622af9141e7a8b6bd8e358db0b7f628f61bbe7bf321d06ab13e73cd21e74925bed1163c6859d690d7b4f284380836bf4e6a29f6975adbccb2ab0797cf128c29e1cf26e3cb46b14a286b67eb8d5ea9c67a2933275b0acd3c44d4e5319576345ad0be9cdabf4a3ca33375ca99d2faecf4d5f419b26b7589ccf342275181f1f84e4d478e56864795488a7bae2f9abdc690a5)))
(br 98
(br 203
(pk 8 20 0x1cd4f6f9943036346fd50d8d330f7575e21a8d530770834d7578f42cf72b817df0f1aa21d1efacf350dd38d62fa9f1c78ad3dc7b0c858f2a3d9e61daf3bd0ca7ae2f96d32e64c1d06a98f46a70438ef37429ce0875aabe0ebc8926a4caaa30bdd5629a12992c4d4ec3aefa1315dee0b30ebb11dbb9e1ae7c79506b18cefd7431ece5b98ea3487df638996a93920cdf539947234965f1eeb82ce1c7a54a62fb5ca379ea9f63c18c575f3c3dc2d40daafacf3505e385fd70ce79ac61532836faaf321)
(pk 9 29 0x5237c680b4b1ec1e21cc3adad794f5fdcb2363ae788a7959d47b99cb0455f1b0c7551e1f7310e53167acce9e5788df863dcbfcc938556779a866f39547a5ff71ec3342fa35e6345bb7964bbc28f3dde4e65b6abe946eb342319e52c2db5ce829e16b9ecfe3599b560b2d30a288a4331b0a3c375cc80b1b3d73433bd5434d71cc29c9ab5d54f5cc984399d6af67f693be419a148a189b55ee531a46f353c7aea68c7a685a8d71cceaf9cd07249a930b5ee1399ea0e66732db08dc7c6a05e91373c8a6affa353370be8763ca8ab041ec5d37cf2c8b054809aeeaf381f9d708a47c531e135a8d5d6c2528f229e7579761a350d3d94fe84bfa5355b78a65bdcf3053295b84bed7aa9ab988eefe783452f463c703aebd713455419e594c65f5ccd59e6b21))
(pk 8 27 0x5c70b4d19bbea0c34be51cfc476396454ef39c7a648352a4f5c6b3b096558e23a836b94677a997f37c65908d628c3c010f615fe6af22183484f46bb16e758eda145d0f4616490dffc020bcf9cd55e1f132d6ff6a1690bfcd75c32b182dfe19e85614d187c68c9bb7d5e1d0ac2ebbd0f8c9ad49ae779a1351b0c87bb429d4190b2daded78854ebb1b6b488f73f985a136853dcf96b8f2198ca0ce20d4b1e97632345f214330c7b9fc7b9d1742bfec7293e8c842b1eb4497314f5cd73238aec6f6a0d1b06468d6761d0593b788164c6bfe662939bdcd4d2a107857cb3e2a396ccb32bce34f79114c5b37276f16bd0cd0b517c6f57d5)))))))
(br 146
(br 125
(br 187
(pk 7 21 0x299f907156b29b3faec3afa2b39366238a7efc2fa54d8dcae15f0615e5c32e521b66551126ffdce0fbb92fd62fe72bbd213a8c1730948a75797b5505dd60fab89655c7cabbd73254b9180885ddf4db129693918d53e95937fe26c857b964ef366faef82ef4a70dcad4607eff99fe6be79de67e7d04d27b1ea506f9e542bf4bca05cabea9b99a5cbe4d74b2d60755ce89)
(pk 9 24 0x8b359e9dfc2320fbb8f57b27c557c329e3427c181694777386e773d5f08ede367c93c5880e1e918ae398b28dda20b130bd0d2f8dcf1725af28c073b4ac0eeed27fa6cf8b05c6edd31eae3de655c2c8c96ef9cf7614dccf786b52f615dbd88c57daf14c35da1888e866cf084e79e212c5f24375bdeee48ab9be5ba3b52c6cc9cd0dd8659fae33c2cd546ff971f4be092727d167a862f7c92c9decdc3562f128c6cede45d5c61f789c56efa19656f28cf1236bc6cf5d01d779d02a072755cdb739deb984ed2d93424b62731eb9cfde239c2e7fbb88607238544f2e4a77b3bc49439e20bb486f570953cafccd56b3bcf4e53b9a555f4c4a7eed3274b2a1d2e722baaed782f762523f6962d78aed980fe1b4c967701cb2d7928afc9392d2d79a101def11c6fdf28efc07e7afa78965af13d43b749f11cbfaae2762857973954f82bafeed0dcd99dba4a30dd16e480ed7557bb04d5eb))
(br 113
(br 133
(pk 8 25 0x2fd0c78a5da4d58a0fbd1eceed7cd2497c0babbdd9e09df8ae976e82e37739572b1ce9609f39daf56247b54ab55dc94892deed9bee120deb3e5fdb2f3aa8a994ee318cfbd2fe97678f5ce5615f3538326ecd2141930eb9b97c4edb755c9d4bfd1deeae73bea5c326775cddef41bf2fc6e158a9a3bcd2564fa5c49a411fad344ecfe972febf10aa773a799f4bd584c6e971f18e463c499f5cee4864e1d9f79c9d6e8f6f4723e0fcc90ba546695d3856a97c375f89e4e0f85d2f6f048ded0cca0f73150faffdd68b46e25ebb14df05f59849d66b1dcc339b03ea96f729eed9a44375a17c9c10e37e2d3dbca2480be6d24a6d236fe49f54fafeeb5b)
(br 126
(pk 7 23 0x4e376962d585b2652d4c55a6bfb956166f946e6293245d7c5ad37b49282dd6920ad8e864f1f398e35c39e4ed8af72fedd13b4da59e66171266b7e3c8daaa9c04cdad175ccbe330b785e5ae3f193098a3c73ce7c6c90a6903d38b26bc3aa0cdbe2d9acd20726d6ba27c2cc71b3da6681eac4da6cd9d5fb57a45cf10896cb4df45)
(pk 9 28 0x3d02c13ad39ce4a953cfc0e05c10dc1f78ad8f16a1e33fef855de2fed980715356c95c0bd2411ba8c51aa9a85c1bfb8d9c58499b26ddc04b24e96ff686faf2f81f86f11a8f186b7b947880b5ebf4fca478c15fc77dd1dc2eb6093eeb69b4316c9f246ccd41b3c5bfef0824d9ba8d6f155fad6efadb7522d37bc67bb8d893a4bee492cf127c8bab0a327e64bfad9c971396596bdc93b89f0dd3ff73424b5fb4d56f7a9d69161b271ef5a5b45b4aadf7ac911bb492c73939e282e484fa8cd0eb87beee489a31b3c7b3ddd4cf8aaf29339fd3e84fa51ca4cfef7373e974e4d7936f113b4bacfa114753e2e9462aee1be64925c54f28deed477f78efa6a76be6cb9ae685df593e85ae8cdaf566bbbe0709ef54efa0fcab2a1b84fb3f35a84f8dc072b43022b592cc39cad09f2742e7c6d96baf7a0925d69d89dde6f99d1bd50d7749ce8756aa0b9470ef259cef9471416bcd0a1b3d6f69735d36cc376bc072d5b09e60f5d04926f89d55a6fc0649de560bb987cc3bdeef6c1b5e2724b4dae9bebf66fb8ef6ba6cdef16153de2e31914f54e5f6bbbd9dea31460f883f73dd7c0251a8367cd556ee7b939af7e3bf58d89)))
(br 101
(br 99
(pk 3 5 0x13c4e4bec23cb5)
(br 203
(pk 8 30 0x62ad2539c2d09e7ee9d8dc1662342038df5c2702312625330126f77f42d29b753b0104e9bb61411311cd084e1634739a6ee5c1186ceb19f9cadb711ddf254c96cb14bdb0a43d27384ea8ae14c4dac4a075a316ddbcd2738aebfa7602ee79705e784e03923cc95a8fa5d8ffbbbdbbe7961e859f14726d1579641bd85d54dcd2f74b0151826d56c6b95e0f731ac6683a5d8e734a026dfd28de8023e2715789a9e914305b140da4ee709ad857bd04e90486cede45b3872abd26c7c26c74175b69674472d396b9462725cba76260d1341d9e029126d67f2a7f346972f6bb0fe8e3d4a772180eea26482f0eafc9)
(pk 9 33 0x274274493ed21576dae26858aecfea777d761a1f7d25daa7e23b4878b15569a26cfe4a3c42f3ccf122458bce68967bc91db57025889be86955e2745cf40504ed6b9c936825e53f3c3b92e6cfeb7ad16b423b492153416b7b9227d4601863924743554ed05cc94ed3c946d987689039c906b6c669b10e02d1dc94ec969b47e5bd1893e1eede9a0d492a859b79e2dfa6a6ebc92ea32a946256c4a4faabce992c182c7b5313bac62661293eeb27e8b853b410e86517fa6f8d61dc2e0b6928c94572f65f414ed8e1e650c7ac0b88946753c43a2724528dbebdfce46dbede133cc8cc980d611db0e9dcf139d8b9d5af73e307fde614a6da6d2f8a3a45a682f5c7cac44f4fd0dd627ef173cb8a6ab84b0acd63928c73eebcfe0fbb41f01fb5aaedd4fc64963da5d6ade6178a768273a2e2775ed9858e32c4db1d16bb9842eec27cbf367d020908705edbd049d4b7ad1a3c4db5a9d817aaf736de99e947ae4c1a5d460d02b65dbac4ed1ded67f1969a519ea5cb6d41f35d8bbe73a188e91307f451cb67c6b7aec1ed2b3de2322d5bc68f8d22d2ef8e232ed017317a1631771eb57937)))
(br 111
(pk 0 0 0x0)
(br 95
(br 191
(pk 8 24 0xcf29cd336197f367225aa3b9c40391c172da73d2960d85f5ed1e2df14bb97caa711e39ee72284eb229d29de03f597ed423811c1d3da8e72be539616e0e1b3c43637e773b4b203f24521399b834a772fda843b94bf625fac914595182f76318b22df4d4e4a63dd58d44ba782e2ba6ccd088e318b1b84ad5375655a28e786bf3ad690c2cb32eab84e53f3453571e8f9dd5653c3f9e29531dec4aadf0dd1437316a53ced972ae2c33d68deae276b94679bb23)
(pk 9 30 0x67b3554cf28d6c5b38995ae3d8b78ea789f2d046357e5db545a7ed2c708f3f81c0d2367f69add614bb3d836bc36748a6b86ed8ac7e30b5b55d1603a182d6f6db49697c5196a28a6561a29b113bad0536650e9963e2537c3c450c73c952eb50cb651a083e468b7580e9b0e9944e5f8d2608d366b54231345ad82d5712ba8d60f79cc44f8ad85836da5d8e1f22bd0acd6acd26d97c97796a7d8e8baaad3d25d46316a15d28744e1aabfa1309b2896a97cb23d4512b7c567712d5834be7737de77b4947c97fa08d6e7827976789f674f4b6d427c7ab434560bd22a9aa5229de5f62b3fac4ad2c548a576c1a9e0d5f39cb286113121cb915f5a4d4a307811dcb4cd352d91b5d545b518d589ae59bf1a89d16b5a9e0ba6dce189df9b832fca334ad865fb35be22c8d140d5067e32c94611389be8b9dad26a77eb79))
(pk 9 33 0x1a4f145c56cf759e478e7c979f807cd61128117476bd1d6788db7c8b518f404681b4a1acf8989faa00e4f7e3ad46cd1e29fbd6bd6c1391a453f3c7da4fc715f97f56190d9a7709c6d574beb834bd1a962253c948b711ced60c0446bf6bce713aae78bb8db3584275bcb69fa2c0e1dc8c9468bd9ae1aa66cbf7e30f54930a3775fb100afccd7b545b552986312d7169db5f9e12bba8327fdc0d19b3c4f92b759f6bb5e2bb1eabaca66f88c1ed2789dd85221fdb068ad9f558ce91805832705d3f28d6f1b7d12aaf3c238900ecd4fd9f095a3b4b65c5180eb66786cb663b7c6fd52d45df5646f80b6f8db119d0581d56cf3b956ecab9f31036aa9f4e0d7bfd12ce23b65cbb14f3d642593e0b2fea789d8a62d7bdc53239ef2e72cf7389ee1748a7e3728c6c66b1137b96965af366aa0386ca355f93a62d96f1a72dd199f189f2f613b111caba41a46ef8abba276b88cbdbb4eec2910fedaf8c75f1c81705851af8ed8b55dd63e28d2ed2a6623b919b85f379f8ccb7d58a32e894f67797f3d1b06feb081b37d717d9e4cceb3e2e0255bc9171a2f88b92494535))))))
(br 152
(br 126
(br 125
(pk 7 36 0xaa0d411768bdec586116747b37d767530ed92a95c0edd05c03f312e9ce6c4eeff03794c681c1769b5219ab1cf4c98eb2d7837dc41d6bc651d72f84f2e077239965edb21da236e3235ae2bbfdccf7ac11fad14f2cf)
(br 113
(pk 8 31 0x1bb9a72322b82ed205b0a0f566399cd53cc5375f8ba51b5defb662934abf3956d9a5c26039bc86bf01c577bd128bc673cf317ac1cba99b156caba1c13c2f2aa186ad4e1d4da5cef28c7bc7366639bdeed706f27bf33eb609d68de4d81c224ca75fd100be2c36eb6daecd372196cef6dd0e2df58b63889f6b9b32d55bc67979de815c366b75832fa9cef21fbb65d651c53dcbff37af3a0edb67a09e5be55a28713ca0ea70fed1cee4950ecf1955bce451355545a807317dcf2361de0766a5c26e51e95c97d96b807f728a450da98a9b50ed95b25facdb5f25db6e1729cc8d5473c8226f255877578f44ecd1eec92ea86c5b45f9)
(pk 8 27 0x2fcea07e662bc92ccb3cf1a8868d8afe16d3aaf389798981fb525b3c792b55991e3a2392766c333ccde72e1d5766297e66a78d45dc05f146c8607e07317352ecf37954f1a499a138d734fd9f53a5cb4f18c9cea89b6c8acf5f1e46b559e3ca4b11d3f2d5f9a343f950e2d0975522e6359680e72ceef91ca5f722a886f8a199763864b58a5f518d5e48603a3f60ced2752e2dde73bb9bc66285cf9490df3c5f05c6d6cc5137ca4554d59e6cdcc37a1cb7d621941b35d676d1639b7563d6251f687685afea8b79d05ba24a23b7522aaa1ced6d9c4ba4fcde27c7bef06bb96bce6ecf24bddf26ae7df)))
(br 114
(pk 9 36 0x4e51968bff7da7dc6e1395c3f85750ea629b48df0c1a1b9945d7fc321e7d4e7cddb1d1e01c6dc921b7cb5879a816bb29a9d1e37908369203c846e0b8ae1978c43b5fb886d644864e3deda7abe0dc6f7c5b46a59462fe6f0426fb2c40d433717f2d70ce4f4ed5b407f706ced6c322d82bdb457865cec4b44cb882cb6ba83d1700eedf70dbbe379e90ffdafe616d4c4197dcdaf15eef80e133707a5bf0aee686339a0de6ccb43f8d2ca451e6ae7d62984190585533df4950db921bbd20fc9ef854e3304f1c4419519b109f574b590e1a768de16d5ec2d71344f9369e968a7a69bea772466220a8de17ed3dc50faf05ca26d6a4153f314e9e287530eb2cf75aefc3902dce276696a4413feb99682d34d56d3d3753d4ef9261ba0be71c150bd316c3acd32d8e1b53b926abf15a9f9d07813c22e7350a91c1b7e82a639fe5b201cae15e60440e4e09c6db45b4a8e9043c840d132a5fd282bee5b1353c6e1301dcd9a530b2e8356d0ed3e08e424893b43be45d732df582a8236ea7c5365bac683d6d614d89ce51996c15d4f1c4d9a4acea4d1)
(br 125
(pk 2 1 0xf4a3)
(br 102
(br 113
(pk 8 23 0x1466287aa39b8278c652da8706fc272a26e0e1417075a9bf227f0dda327be8dabcf1d115e6143e7e510fe0c0fc3e5168c7f0d1a0d115eef2881ef19acc2adad71bc0739c9661dba2145705d8f9eeb1de26e885ba96dbf078172ef91c4631d4acbe0782de845bb3f53e2bd8e1f2895c17722189b8642cbf32ecc5b3b8f4966f974edbf8e57398a6e67e0c7a173cb5c97f70d6b7344fc073342cbf275ad6d3c69ba2c18d6dd0ebacea2bdcc3e0b9990c1477ff2975b3bca39a51ceb5cf9ab60c6e26b5010b3f0b4b8afbf158e7ef99ae407e685c5ad9bacbf366d7bdcae00f7ff227f8a4f81eef8aeef30a726ba5af14e702f2f9a07969bbad4f6bd597ea3db)
(pk 8 34 0x78c3b8af556d760da6431fc579f9ca76b6d9a775b5d744db8f316441728cbf590b5391457b3c92f973724e497e5b73228e5eb4c9fbb9685a940e23922f2779f20b47a8fddae3153bacb7355608fee4a7b90f98b77e61d1718c964a23cb9de03e799e6e2dfcc61cd769e92dc943366393df35ce77b5c07f0c6f3f33d467cdf80eeb55ed99037b3c9585669a31aca25d4797cddbfa7651825162590b3cbe4a33bd4e497bb9b93df351f20dce72593cfd0cf75a3bfbe1badaad9da26cccf519a9a372d1bcae4a0746bc6d305c5783cf91ce11f35881744ef33f5d3660c7f6fe4a359f2d4e5d6c54ee3c1a378ccd4c5d413f9a5330eb69de725189d440bbb556eb62869b3db33f8c51e648aefa76769ded1dbf9dc946f6779235790a70bcd02d4f995))
(pk 8 27 0x1cc546e0e86fb6bf489cbc97c34363927265d954c23ade7eece92e1673436edf8e55b34e8737714750f3cf1e67d59e92e3a643bc3fe79b8af0c47f28762a5d7d9ea7c6b731b075e453a22f8e65d1ef3b3ca33bcbfa9c92f73573727be28719725f07e77bce6ae4b3dae1bb16da5b66b9f59a6371ac5735392f67a36f74f182e1a1bcae05f32da98d3cf07f2f678cc3ee994e5e7629e97677e66a7f359e76a7366a9e372bb4603d8f9e35bce2b9eb15463c3bf34bcd99d1dfdf92434b8e84b23b3c072d8a79ae48f6e7d6337ada4f1b7f392e59e68ceef25529cc6e8589cb697430b6a673cc2ff4f157cd351a7dd673cf00e92516a0696c6635fb8dcf5ae64a1c4e5b66a6db6efa18cbca582ff)))))
(br 158
(br 125
(pk 8 26 0x6225a6cdd1f8d2fed26bfdefc613738ade6cc37bb4f18476d1be5383348c6dadd3c65925b067aaba3c8e1bada6973d0627e72d26e23809f2c7d106e682c4f627cd982e4e61d349f94cb8aa9652bbe486e975b4ac1af4b11cef5aefcbf3bf3f3bfdc4b725f947309346b0f28689cf4a5cd83f79c90fc372b00b66c4b276892ecbf0b678083d2e4b154833d39234492b35626cf5c1c9b9e40b92cf2282ca60f7fbb955f4eacf7254e8f3b55729095199e7d233e87915fe9b3c9847720d4aa9a46f3d1a018f1a49f121bc12c79239b10d5528e9e290b8b)
(br 113
(pk 8 27 0x131dc3726c71d66c9b7afc39aff293626925a38e5a6d021bfbe45bc625f246bba8eac6a4012d8e86d6b6b99a8bd3f47d539e77c363bc7a3c6d7adfb8b7136f7da6a47bad946921656f3a29ab3bdbdf5d3bed9890de7a2b19a9ca70b10aaaabe6a1ccd0de7af72f956ee0b2596f2f9be1d1ed072d92cf73e3be3a902d568a2f9e946c73bf9ccfb0bbd4e0afdf991e693a37b3bddecbfb92d7157bda44e6fbce51b5d19638c39bdf3096cd74b6f77a9924b28cdfb784f3cc35473f76cc13fcc6e254e6a1bfddb)
(br 101
(pk 8 29 0x312d80878d65929b0b3f9dd9d1bccd756d8f1e7aac62ab29b0bce5b2f89cdcd436eede4cf0b8de5b4ffe8bb6b1e1eebfcf6b9c97f28c9da1ca67a750d0b024086f27cc04dd82d2c172f68f05b7557b5b92273669134726fb8164f8b74f2fc8e77b3a17fddc9623b74ca31b809646faa7d823d970b64b6eaec48274ada326ccbfa446e0b28c7b2e09818f08fcc6cf5d3376cdb04ea87351b53f7b9a518e2238992d6d768cd123728c4760c4b6273e9827c3cb6e4e74cfab25cde0912d6cc41713b2e379e31bd88e69392b6379563da3a6cef356d97f3d11dce72964ef7fdf)
(pk 9 36 0x66ada6eaf96d2769a61f692d166dad8489ad2a7aae1b1bea9ba0e354399f793bd1ecf292fd77c90126579ca6aabf19a875bc7b416105afa9f4d1e26fa7a62790241d3606fb88e379b35ac6601aa5b0dc677e0d3d8b6c45901c2be05bdfbe55c7036f63d4e4911e246368e63c906aabbe8f7d5fb934f26de4ef1eedb3dbe6682debedf0d9e52a6bb8acbdacf7bc4f9954f3bc4cdf3a3923ca19536532db08cc4c0acaf84c688d4e77b6d9eee6b816aa53eecf53cef3b9743dc6d7d6b1998924ee1a028a078d4bb88ddf6119869e4f5f424dcef316dd59ab99df3d0d08d9e62d4595b1cb4b1dc975b451e85a9c79db55366313d692fa5ca32c8efabada5b53df8b2cde4b98b6df8d735df736ba724a32f69b13a3c460b351355293e810172dd2db9cb136928c3fbbe9638afcef769e31a4deae2fd891c77f3477c8b5d2f88fa67244e73b6d577b59b5a676b6618aecd9a925d1ed939daef38b068e1fdde92fafcf191696b6b4ce77b5b67a5f939896d238d01b37c963a4466826a31790594d9e0dfaaa610d11cf2cf0597c8c29f256fe628c98a3772fcb8aae4b3d6ea7417f4fe5d4809dd156fdc679b8ef4591d599))))
(br 170
(br 118
(br 125
(pk 8 24 0x12010075ce4738a20cbe6e5308b84cbf49211cc93e0186e4a8b6e12f4a1b5e271a12d888ba6bfc377fd500990ace5e8c4f46f9fc2b19d72889f21a51e994b9a6248512c77fd1d6880e6bbd39cead1df2999faeaa72975a7c6494feec23858656b395a2ddd50e4b0935fef11c5b44b8b64869d35ed0f7c027bae311ac796bb90d3fe48e40e6e88e8f33ef94fdaf25cd83f9ba5cd0896242d3762b195c77aa9cb14e5270d0b921d156dc4bfa127511d9fa45ac05df2f8d6bbde685765edb3bf0c65c9424070d3d7256b09eee2c027257dfe770d63a5c97722fa50680874b880e0fe96aa2c5fb9013d3464a49106cfa26f)
(br 113
(pk 7 21 0xaa7a5a01ceebe4fe9e4ff0632cd8b4dec97d317c249dbf0075a976bcf8c8ad3248a3fbc4b8defc2c6ffd18b6261bdcddbcbfd200ef46c0266cd938b6992aa2dfb537c91b30f66c65c70789be9c9adff7b1aeadf9a2d37ab27e68d9e72fa266a6f0cdaea9fd584fe68cf18cae44d41dc930bd087021d1e879ae4c9fe7d1)
(pk 9 32 0x4c7a2755c6a9e37bceab1540e4ec515d693487ea1dba379cb3c6ef96c471a6712d3bb94a1bcfdaf2acf4489613c918303e69c9970496ddf24b482c0d80e6ee64f836fcd96cfdcfb1712dee0388af8367a48b4d7c259d2499daad71bd8813ba81d9ed7916880defbd3280e3dd20d2779d1eab12ebb3c8b0cd4ef34ade5a03b3c5b768b3939a27c1a5f61074c4928b9ded1c4d557ef3f24bf3bd9a7a23b501c8a11cd089bbb5c2d3c6344e8b16e7ed2aa428b79fc4e9cb489cb44b55a625bbc978b22bfa16b9a166dd89ff72ef3a21cb969de60c8ed7556680e27cac2756c7ba9ad6744e778b60700ddaa976d4f57b2fc03a1915a6cdf700eb68b0b2c616ad9a9cb2589d5bc3f6689cd0a2e5cf2abed1dc2fd6d2f6327ff289fb9ef55e708b0fc1627f7753cfae05fb41a94d3cd3be6c48a53966a5cc4777e31dd6c2d81de93f25f697e5ac0f547a3bac77edf4585b3882c2b0393e2d4533c9162d4253badd26e33de74a02fa45c63c253638ef07e9ba78444b762b128ddad599)))
(br 102
(br 113
(pk 7 18 0x16ebbaeb59a1ac3df25b2fc2c5b49a2012ae154fea7cbe3181ec26dafcddef7336e6c241fd53f86587a9ca9fd3745f2f44fe896e781edb2f8a3b5d366a29f81e5ab6f973fa1bbded4fa61392d156bd15535378f46f3bd9a9b550969946fdf3c9)
(br 163
(pk 7 23 0x1eb154f1ac5d7d3cb3c173bd2227d115e0f3c8bf8f13888239f56dc62be47f24a234cf21ca81762a499da719d63ba069547fa54ae29a6da817d0a0a97d8a6c0829d12b830e4df95392e50d16ef86f3f970be559ec2e6e480a5054dd2e6844733d682e2bbbe5f9c8856bcbf1e8b77)
(pk 9 29 0x444bb1250bdf360c395a3494188eaecd9a5c4b6c20f1bc9f76b9c9028f16a7ee4be83cb79e73aa00eb6fcc8c7bd953fa88aa0d720f2fb348a6840497c2392734607c796b35b12a7f17dc95b33fb3bcc62f2615ae536297dcf3cce9558b344fb623efc078c9189a17cb7584a9fc4f730d6a28b1fa546157b016bd169fb35deccf0f433c868c9ebed5936ab229a12580b3e79097b868c1af697625f96b0d0894d8aacbf9fa468847e991cd0afd84077d6bef0f19294daf7e629b4bb6cb65f190b2a822579a107f27c952e0bb3f93b141e1a62b97ca317916fd6e9510a2b0b58a5cd080992ad3e555b36f3c61342a2656b9471464a87250f54a8d6556858362b5c2c72040f51fa1905c05682ab6912d0487e688536cae3ccf23cb4714bb061201cd45c225307954303fe9e5b6321b565147aaaaca6d34b6d4311adae8f0b308ae12dd45b902de40393c625786be914d5565af40f04f96d50883ca8c31e35aae03a442c03bd23f14ee455580af99f432fa9e2e9856cee457d67969de6baf37)))
(br 114
(br 78
(pk 8 22 0xeae48f73132392d2433b33295041c30aada9f26d6aeccdf8b44188826dd211724b65448ac699d1b72f8ad6f08b985469a4cfd0b5bbf7ed725bdaa1d68b73e684df0ac3638ba6a6e5ac6c621b9a36b8459eb5a6f485808e90446dd7e6e63b0e74bf0b02eb654f6a49ab93b65f836fb65ff257f5e16cf755d9ab486c45ba65d81cd082c20cde2d372ad7d128b4b3ebb62124aa2d90495c172740422cedf97b1a3106f39cb3ea7c0384fd1ba1b3df278c175a00d12b17c2c4a27b089a510d111b936173782439637ed3ba2ef4b521)
(pk 9 24 0x3d02cbe216389ecf4af39b89e73d9e421c2ff3926bb63d1686e2b7e342a6f2fdfebf8b4ba2d6bc367c627c97de69a48f4342c0b07bda492f83fe1b78b5e7c733a378f0b67febf08f1ad45b5cc2c47521c371a354da2c440895356bd3c9230bfefd8ed70b2fdaf3dd317f3f8fb59fef6aec344192be422255f350681e496b01731582d9d0897f1eff7d211395ea23a8ea6ee64d8f7a49bc23a9ebce0b6b82a6ef38dfbae60872a6eafc6f371a3f97e222d3d09fc4e5b1597c6f727fc08f9c84699b5bd8ac929145d4e1b09fdae1ac22dbad1085e72ae22a21bfa095f8112835cc95d4220227335ea3df4c8946e0b8f09fccaa7252ecd241a9e897de73ab5ca86cbf53c6834077a2fa897e54080de57534fc736ab848b78576658832f827f1afa7af3888d7372b14417362bc7b4786c5620cbece86bce62fbcc9b1b86e21150587a11a3a8451e377b69e2b09f92640b34f33422b3132de73d01df415bf1ae4ed8b602378c6ef84fe2b0a892f86edbfa33fe4f1d))
(br 98
(pk 9 29 0x10cae920c375f725b6327bf984ebd9812fea2b78dccfbb47ec189db1b924b0d82c0873d68074ea2c360b0fc5a2748cf01c221db75e5531850b728a1c85566a1b3d4793a29af8c9ca271ed960c91cb764f205b0cd85fc1fec96d0c6e0d9399eefa7cf396f1b8feb1b64192e451435307ebf963df0daf3b83f45d0e5b5e530b928810978c370ebcc6305aac6e8bb3d4e2fceebe3673db18b5c37f24a8cfd7fa34dd9cb6a2d135c91c8dc96753c6026a3d90d15335dea3c4e5709ee4b6cf51eab7d350d8dcf25781bccbf72c9613cde0a8d66ad8f5d556a70d8d254482cc2258d2106c04e4bb32217bc171e31cf0ee368f43228c88454dc8f1ecb6cd30ba5c917f9e5b327a615cb50dcf45b3de6e4aaf6c651579dd3de3aa8afe1ad78735f342bfa2cc89cf51e14c47216bf92ab0decf6bd561a5f010b23cf6649df0854f0a12d36b5c91eeb6ce885be54a26e678eabf83b446e277dd7188b75cdf39205760b558ddf74cf73428b1bc533425556d7b52fc2b8501628049c271b4167d5f0a89fcc5b18c5c294e88f19449cddc84fb15dfcd0b71a15f1b97)
(pk 8 26 0x66bbd561adb35678f6e60eb98b75c0f5b1bffcf203fa3853fc7b1bc57b3dcc36db2faae7e01ed722d1248aed30d5d8086dcc74bebf8ca5f07908b59a64215acef248dcd59ea2796bb0a2ac49fb901b93f08de2b1ef49962b82effcb0d228088a7e5fc5d7e1da380fe374fc9e2bb149b43749507a0e62a2c6f6100844a86ff6ba1421ceb3507176ec1bf4a496e886346ac5af0b52fcb4ca9f16cb46f5f2ec5b84b6a2d786ed8c20bb5e2e96c27dcbea237aec07986d4c15452fdcb3437eb868c23595e1a29fdaa9f190785568b4359be42ab07b379822e6d71b8aea62fe343ae13f9a2ff3fcf0c4b40ebc1080d17a33f34e54f8af298686fd75f1146c9f8059a9fde54589c428ae0e9bc9f85cd31b89cd0ad6cd6bd3fd70852ff7e0e96fbc5f1bff97)))))
(br 126
(br 125
(pk 7 18 0xf71b89f29a0e4eb3a9711cf7123d86312b0f947cc64c39e5f39432f56d0d06d506b99caecee7a94aa1733c8e613d5b54507970dc3699d7a03890f652f22919ff5a0dedad7aa94b9b5d11cb24eb48038f9e59ed79a16b9640fc6b553728eaeff430b1474865dc42944ad543abca7953c53376749924fbfc62221f8b)
(pk 9 31 0x2cbdeb6a18356c47093bda68accf2c97d6d2e27689e797bd45b6b4c1bdeb790c9e59092d81c324196d8ac19de0ddb7aa73661bb11ed58a47ca7cf13e0d6aa2f78acd0f7c7af7b3caaf229ab4d0d817a4ba3b486b4d9bde2eada435184eb86e5b5db5cd0b3c36036a9e5eb3daed2db32a7352daa3146b890cba4355cab6d28d4e596b9a10db3c2d46fc19ab99ebe4a6ac21fddf77b11d6f4b96ca3770358322aad2a5d9e6a771e5a10da8afe4355342a2129d2eda62dbd8b184be5b0feaaef9a11eb159ed2113122aae19466e77a9c5d35d78074973068be26c50f9dc7aa4ddcc8acf3502cbf52bb3b4cf0d3cad8a546e6733d3bceed76297ca31baecedd22db516c8e0b89d3d39b513089962d37ab98a622b34286a789b996e2c8652d251a2cf419354aa37e19ab9db4c8f6884eb4afadae66a7a3645803995f4914622b4d7ddf5517f6d0c926ae7aff718b05ed24aade7678075f551cf337c6bbd3ad39e729519078b105ead9576c69390390deb6d9e6f987da6426ab6a1b06eb4365b0deacdf3545ff))
(br 118
(br 125
(pk 7 23 0x3b516de4dace86e4f865641a25fe7a312cdae2dae684a306867930c1bc5a1e7f0c662428257757188084f891928caca207114f38571fd859fa6d0cca35929473ce41f33ce5af872e1ba5df46cf2fe7cd3091a1eb11e9c554be77b796f26e5cc9573dbb5a1558894b9da471d43fbce239c94dbf97d9d3b8446536cf0d0f946ff43550b)
(pk 9 33 0x10c389a9dda4b5ae2b55c22997a4bd595625dec59251b17cba3b53f5511e9e6e1468baf13f2761b422da2ddec24ee4553c697eef724124fd3a8f725a4477bd9b41fb15572fe77a2d0d4f174e56f129c40e0b6199737bdc9175567788e2b3b9c912d79a1ef8c21a2b2f9699725ae7708f16d7914258a895655a29737c374555cc5ae8711b6bddf4310cdc35df6953cd303df9840747ad97ca1d46162dec55fe7e6a450fe775dad6cf3b494b243371142cc39de2d51990e2361c6872fb740711e2f63dbbe48acc97c6297de82c697eee395a2fba11dafe33d310d6fe028a05ae2b605989dcbebf01c365d11fadbe56916d6b3cee7791c8b22e5f4d5734cf57e2547dc45879e436bde77a3f11d0c66d862b0df244339f7dd34fbe51aae1955da16bd44161292147441168ad96c1c5bae430390c44a23a770cf240bc2147075c46983d5c0b41df2c83ba0a35bf7342d34906b3ad106ba307d5e436e80ed319f683e431474543933501dbb9e20cbaf8973f192ef568c97cabb937e7725f99ab94a3564b8d99e518b5e9a8ea4c03bdf5da66b8d83692ab73124fcbfa87553bcb2cebdea7b4b4d561b8bff))
(br 114
(pk 9 31 0x3716fbe6ad789e685c911c5b4327dc55e16f769e01cd56f69674940b03956bc62e44a66727becf16f7a6a8f397b9b8552618b5ef766eaf86ca31e42a5e54a2df74379b77d6ca1d8733cd09465f2d85c5fc5b041b12506f261951b91c038e509ecf6bced2e251f7426bfa77e5b42db12ad36bcd5aea7a9cd0b9203dac6a1dff05b2a3ab683ded0db44376e8eaa231279cacf79c04f20f2affab944662c5aa26a27c175ad16ab909ee2f845df159a40e343190bfcd23ddd0fe750210ac9ee3728c1ab499ee1affe610b3e6baf06c58418b6a62b23c85cd061927f1b123d189056c164a26aed575f0f6c26dcdf6908a3d9f35f3acf2da0586c30910e0ad8459d17f0c6fae691fc43dd684a8ab9b9463311ddf2d928480e411bc32e89688b6925ad9e5fff057e103f3d1f8ac6662f69286f30a9685a56fc9233255d83b1e435197cdd6842a24f7d780e27c2dffef8b6de93f93dc921a3f0aadb5db)
(br 102
(pk 8 31 0x20e8f865b08b0a5361312f9bb474d929142c04ef28c62f2a73b93a5a4973724cda2dbc97225f98c6453420f5ec6383336a749702824ff3c754a45929a101779573b4238517b8f1b82cb6b9237518a63a11c046e539b6b83505e45ff25832fa5de9934c486e315a4b84bdc4719874d9809c90d88e68c79453a768e56d04343129c360c053651964ee4a038496c5ecc63d4507e499f5662bc9514d565b6a1260b3c24b43f8d6a1c4d342778085183d6dc91341f5a7a6844f3be88bfcc9f95985ab04f24dfa0998b4c5cf0901249b35597f5c862684b927796808d0e15cdd402d7b5def15946ac975a492fb92dd722db5ff)
(pk 8 22 0xb6ee84a2c6cbf8ca5c330cd3c24bb521b42617a059aa5c69c9459179e0b090d93c590cf250c863ec26a1fc3a3d817316ad87d6d16dea3c6e6a8b07c653de48dc8b6ab6cb990c858d5c9518bfc10ae9728c471b20bbccf19d722d0c070089d3f72ac32d79b9e875e4a1c51c362906db44c2e480e6eb925797ca321e904c78ea07f259e72cee727165cdb16eeb1556330af8f3702799863da81f530d14cf63a437939b0c114c572871d0fadac5a22d47edd35558680e773c97d1ed095288af733466859e323426e8ae1fcdc9b7a2786ef21bbb9a6370390f98e6da18c332b47794627dd8ed0d47b087cf2ceb931623d43b7f3b5ba3202a67a09e6793528c63c927c7691e7a3de6798b0b21))))))))))
(br 153
(br 152
(br 146
(br 133
(pk 9 34 0x86ef8b7dc5a29ba9b9f6bf8e76f90dc99e05dc91cef1561f371b3dd6f7bced12bec8ed2c21b0f847d411fecb52e3bc993823a5ce4fb5a2ba871c85c53110f7327984f0a6f97cce8d9cf48dc4bad6e49674261ce514388cbdde5fc7b05c5715efb0a8ca9c9e7854575f86bedba29f3178efd267afe6f9286fd473bbe21d27f14fe2f34676b670e7b988332d5667fa9850f37108bce8399e7b4d8adf667d386a087455a51b9f81836274cfd2c5399186e1730e1b196d20bb91ab7c0c72372386fb0ad756f5e56e819ca4eb14e4228261c6eab1ed36f7861b93b5f1c3ecbc4fcf1311b6457274b2c54885ebe11416e9f66e1240d2a2ea70661b50dd2cee3ba1b9cddef86aac1956ae2d470d53ced24bbe068197f31c8993956e6dd4fda435df7bd9e03431786fd4728e5dd432381c4bbbcbfb9a9ef5eb)
(pk 9 31 0x19f037588e4c1e5f538a8b5dfaecea96494d5e32465f9b96b82771a05f4f1bc3393b885ef28cb7038d560dd662bf1a5767a45cce64be7b64e4e67b9de4b4e060b863aa239a7f0a819398311afd85ba27019b954f30d69f621d521bb41e5a5c4572f8aa094f37229dc6bce3be113b4e555909fbd22211d011f54d87dd668c1f0dba592d1197c5e7722aac03e6732a7ae0ce722cf330469673bbec1a5dd6217bca355a446607e1fac5c058c9645e21cf21f2faec33ea115585f7e5f9b93f771a11facdd0f88f0602cbe771b88e34965611afcc6cf4881c038b7effc976289dba9b733915c3a597f82811eb992a8c4cca80ad78b98e42ff35eac8be9a118577fdf8e2cebb842032b064a8dd7e1124b99daab3b8d0fbbf7fdd89f1c5ef75a1b3ab23fd9f7e6297129197b517ffe05433fce20b3117b064b108679e4b8bd64bf1d00a67fd99661dbac5a46317a7e519deaa33396ca6c4e0380dfeb403857aa1d75becc46ba81e6bc42815280aca2eb4773249ca1ba9efc3405626a0192978c54e05aa413885a5ffef5014df1b8cd0402e752a444bcd9f5398bd48a6aff231b))
(br 126
(br 174
(pk 8 33 0x17e4101ddf6962818d1988715e5ec42113bb3a658ad6bfc63737bd222601b560c198ebe422c1b75aec41b0709fa8cbcf099784f6de70d8776a262f45deae61b35f546ae61b8daaade4ff0603bb41beb0056203a5dab3cb42b5f4d280331d73ba9cf935afda9a210586c9fddb9aa868cf9fa9f32aec6b49fd8a83a64c1371208fe356f996312f0d6648d66e28b440daa1decc3f86d445e4a473c8d4a25dad01a9c647b679f4754a84de40a5f108b7fcb2f518978ed17867a694a7b78ed1b51833a20322bd5fe4acf731146c4cdf190dc7)
(br 173
(pk 6 17 0x35488dd8606357535d7ccf2f1ad167c3a05edd256b0d88cb4436cf734119b106d28ad9f7fa1ad0946ca3c70bde4d7019304fbbeceb5107a2f95a2157643030e95)
(br 179
(pk 8 24 0x73a70a3c311c2d4f5d9243a8fc6ec137a0e69c708541c9221f9864bfaf8164c6936bc6f01cdf6c9c8aea794eeaaac7192fbcffe450abb2341a548a91134a7c8c9712f9145544bc3226fa9b39e4d8cc7cebb5349aa868720bb4b08446f551f990cd1432ff4921afdfed23715ddf1c992f20e1a2f4a3152845da137faa99682cf328ac8a1b9f6a0d12af9efaf5062f115abfccfd1731b2197c8a2a214373b469b21b6fb3fb4cc3b4896dec3a5af25128996c29744ca328c10ae7cdf229762f08b3ed1dabd4407159df456a35490e86e6a82346be75384a16661750c6b53c92cfe1d15844554e3329f1cdf3269094a8cec82e2d5f82e9d44c72f365140b331a90f9e17b9b5e36245ba94a611275f2838c86b08744d7c1a821d79c8a1b79db)
(pk 8 27 0x36c372fe21058bfba9ca471896e98471a0dcbcae25cdcbe0b917abffadee9f946bf3c6512a8e4dca37e9f8d007a3b6450dc99a52cc34f1ef0bf73dd473cf21e3a7ff0dda679137fa9e51be5a8162a66169b8f3a7d634d5176392915cce1d4f7b8f1bdcc88e2d2a2694635d33e58d6337ca45885bd6ffb6c345e563c7eb0c15dae91432d5bd4435cfac97430b09ffb1d7ef54fcde53d2e1b57e912d1bd3f67be5836c85c97179465adfd7eaa4563a09e37b82eff1b))))
(br 114
(pk 8 30 0x724b388de06d169360337df9a8324564e47ea647e0f0fc2bb945e13adb97f7517f2380380d28be1894eaf185588e64dce01c03babde7237259e44739c9e21b5cf0ae4375050c469c874173c63c6d473e79ded62fc96865f8d1d568eee762432bf61a9797d4e1145c1e1a3780e034d936d2543a25058f1a86aea9536366cf58d91360951a1bad2872b076aeb1c1e21da631b3aa70ab1350dee71380662713eddc877e018dfcc6abf01828546e5d0dc6c2a1d5f8eeea1b2f06f268bd8e2773410deeef900ce215055fa4fe0f10e151d174374f3e45bcc842b8ddb2863785645a7d744117db5d8a7701b4c01a1f31a31dfc6dc2fcebfce6641a961bd0d8ec28b857eb6fe4da2597ba146dc65fece90d8be5225436cff5)
(br 98
(br 136
(pk 7 26 0x9f9905351516bb98e1700cd4bf81da4ef258dca36b806e46f1ac531ed83cf16f580697238dd32d2051bbae18eed2778dc6b3928dae3268c9c3a1ed9e1b041a018d989dd9e1e029b606d3198dcd43a8277946d71c99261999464c50c3dcbbac4cbcdd32c531d17b27099ad3241ffac1b65c0b21c5ee0813fee87a9f17d1)
(pk 9 27 0xdb512d3b80ef3a0834429e73900ce47f5330c88a7440a39b7b15f99966141ccb328f60b0d0698c9805e6f58b8772a0df5379ef1b9176dbd5c8370a65b1538550cc40a3792c6e1a6d9917b504cbc13b87329f97c6f6bd641a208cbce2997a9f391a390f134c9e69125bd54fa6390bd931ed36a7f999838c309d18f01fdcbed43d10ae9709fd3641a1c7b7df3289bda68f539ad43d0e1e35a9e3c7b0f8bfa1ca1d6ed93f9707b5b8487a7f1a7ec3f995562392da7f1ed438da287d376984f4607dd9984b55676b4d469f36d6415fb6e419c2d721bed89b6632caac7b0cd3b4c98e714f440cd785da606ee72b1e5f82bce3d8eed46bac4e5da1f02d64ae00733b66aab82479bc6ae6d747a1a89cc3ce43e679e7a89a9c35e415cbfa835d99a328ced1bc473537c83440702e7868bc6cdb00cbc3466f38e8c5d70cfaa6cfbd27973350d8ded93d40fcde5c86d9bbe21e9afe4bb0e3525f4dde6291cd92592e4734c316ed86cbc6d9bbd46b6ea1b925c36e6a2488fe5fc7169b7f01dea5725c97678c9ca2eb43623bbef505eb))
(br 159
(pk 6 20 0x55f66a37a6c712489e438f7a8acbe321f00f6c86750f8acbe388cc1179e57e0c8aa5cb227a1b534db68fece58544bfa725c0cc21f3c6d3f51bcd1fff3c2f3505)
(br 87
(pk 8 30 0x1c6f373a80c172a6505837dc5a0a4506e7c0bd322e5d2f86eee018f8c92432ebf533f9e6798c37e0c2dff7b924961f228c86aada63aade1f0d69c36ff4e1bc7715e1168ebb31bca8ac92d473b3c87d71e3ae1a3c6305837d465b567b94c1985eb7a8741e2bc43996c76fe3787c2a34ea82a73b92ed492c42dcf2f144dcfbeb393a9a90fd76cab36fd40ad31b7308158924631e656eaecc3a3341538ca2e1aff35bf)
(pk 9 28 0x6d00c68654e1aab00e897ddf3b89eebdb00c37d51729dd66f0eadb394a8cdd6c76997c64dc7386db069ba9e738dec43cb7a8b73d88286f01b536c05e65e02a1b3db62f8f117370285d037b8c62b0f995bf8c837fa8ce79469c87fed33d4699f1e6dbc9fe55956a3ca49b62a78d36d1d4608573ae3cf2ff0e8cdea5eef33a5a559bd44668b86853ba8c73c4f2d0fcee5f69a2e6d9b8ead9310ea2e64e71e432f1a6b4154cdb7939b51affdf8c28bc34f5dd3d4de5a6a7c8af2a738f56dc8fb58197b7b32d7e1d4f86d1578bcd5febca0b6ec5731b9649661e5c038630a55baf19dc6ebc6c40fe576e92c5474328bc65165bfc7b38f7380fcf3bb64cadfcd5fee6750b8c2bdb6c0b65bfc3e7a85cd45e4931434127047eeabc0eae8065471bc3b9cedfcfd9951c7f2fd40a437a8aa9cb2775bde32fdabfc15d4e064378cd5b60512cf1fa857ffa215c91db69969ddfeb588e2f312444e95dce373673c2bac8e74b17bd5e0522f0e5dc392e8f25c9d6fef92ba1f5b9)))))))
(br 146
(br 159
(pk 9 33 0x14f52309da6370fe490589bbe5f0dc15ee4534969b3610dfacee54772f6ef61fda59b584fbeafb2f1f5db0417e7977eac2389defcf502c41e4a969dc777d2f6ca2d889bf091bbb89b31c48a495bda6052ca443b7d6189f2d7b46204be6505e7cfa0945aece4714892d9f625a0f04bb48a6304824bcb42b7e8baa18bdc259d5d89f69bead71dcacb49a0f8c908effa819f662863eb5d22b4571992c4e86eb33d88753626542b0421456fe7d4a0b0862c0433569c638992fd8b8241ba0a447ca7bb5f84cb83e66237a8e48517ff85a065fbfc498ec45b1601b4d16ed521a4ee4528553ced2482d4ec5ee72d3cf33c1456029918a501a1964866304c5d364352388a62c9b217500c0901fbfe855f173e93ecfe5fc884f8ef76571c456d312cc85676909f6a144b092735ffe2dc0189771248c857aea2eef615624a50a2dcee0a12c0d6ba1c21eb01406276ba2b16eff6b9da153786016ed64768162c866be2c5fd64664b69afc69c59c84ec81266062a5ed45acbc665f16ec18dcf7917a80bae32f588a067b8bd69ea71014085eb2a73fda80a030151f978a39688537d4e27dea246cfbade591bb5e6a1f9eaed1b)
(br 166
(pk 9 24 0x1eb0db632a70d058f61b354bade050ae421b885692ffe3954844b5d0b14335669ec8a66d6f2529d711ac5cab373b467ad1790b6c2ff522c2f1a167a8d8254e4b350495cc181589da1d0be6c12d30efd8b528682c371b1aed923ebae1f8b5b6faff7a9511c629f4a64ffb6db814d9b64355ee5dfe3b9af7cfa5707b537ac88c4b4941bf529d70bf6d857f06eb4550cd3728850494662f0e99f6a29088bc57e8a463f4ed179ca330ee94d861ced6c896148b5d53a18cb4b066cc6f9796bc86f95d6f1a0495ce2488d8d91bff0162ccf55d0d17b6ef0bcf5d2db488c85e212cb14071df2fdb36da6d95a32915f34b6dfef5d34dbb7832fa8d3a85834ed6d884e217f4c565c4d467896d9bbfc42b79ea179f3d5b6367d55c4c14121ad475bded249a8e232211506fa88d5)
(br 173
(br 175
(pk 8 25 0x5f8d74c1b37450ac389e57106597bd0c63a6ef35dcf8501965bfb06f79be37b11dcd0d2db969582bfe0f4b6ee6d32f8ef6227ce5c892e5a3bf754c61def9b00cb456dd0fcd72712edd77967be311afbcbe03d233f56fa8208b5188db99be2f03f0daefa46c663189df1607e1b6935d68af173493a2b8cc2a0fe90d9199e4f1639702346ea34cb878975ed28462b930c63f2c62657526788d9601eeb900928a9a97e3ee7cab4c1ec42a0663a2e3653e319ae4397d5)
(pk 9 29 0x4d69e5fe6789aaad157ac6e6c45d24bfefc5ad98b62ece8ac791d19eb44d9d158f2b3e79620d36a4cf489e588368e1d4d914beff2dc3062162cfea4211f6a68cc6369a2b3cb39441a6eac2b7b8575d5667ad7fc30cf13c18ada9a820fc3af7612f8fbfd541d2522bfc2fad3911daed5a919e50a9113b10ebfdeeea31558b9179b7713f29b5cbec4335629728660874c7aa268c2c50d556f8b8c4c62b17d55049fd07cd4bc256ab24882f62cfad1b26c0d166930ec53085667b101c58d516d98a4ae261d3bdae7f8dc8923ba2534b567daee4310dc7e58f489a0809ef07dc8da0cb12ba318631c193fcf189bb758ab413727f8ae7732a7885ba79350dc5c29d597def27eb4df5d8bd6469862993e5918c06d7987396f71785fef0d9c864a14e4630c06b6fc030d9a5691e5c30999caa8dd89b31ec63ae1d63915fe03179642f2fecfa08cc945f62d780daee66a4912c88d8eecfb5cd68318c31316f32ff3bc5826336a72496740717b756f11da697dcdfeaa1d01b09523))
(br 180
(br 114
(pk 8 26 0x664ceafa2bcd7865b63acda9ffd83303f94fb0c90984c69bb4bfc1a5e2d6202a7fb36caf3956f0767e0b36e44db4a6d8d81311db0dfa89608b46e4657c011917af823b6dd1b621c746827fab49cb6ddf46d3fb1c1937ed993f86d888d0bc481d27fd15e011b3ad3e37453f86cea0da4c482cfbbf50f04bf6a0689394b403bf35250da914882066a5a222f3eddd7f0684a1942965a6217f8a83589dc1ab5160d15a748b1d1723f2d2aeb3f81bfc561bfa01d4e01e9989a3152ca2e217fee82406d403415d986d0e89ecea2e2fb1019b2fc065fded159dcbeea04403f51b9a96937ddb00d1659539a925a6c77f96a6cee21539f)
(br 186
(pk 8 30 0xd2124591784d92617ad06493b2e334c925e2c5b97c24b24c8b6a191a1f4c90daecc661adea5f82ab8110609968a869be992ffdb70f97f0d951c0197310049fa90e2d18c59647119868a449ea3620d2c5235cf8a83fa413fe2bc66298221c2a9661130c91062963852ecca70d43458bc1926a178daf6a1d29161a2bc36d216410af1f9f8260eee1c9d1926c29a8df08cd8ebd86d766a1cbfb4ed847e4c5ed746b19a0a9cd442ff0db53f871524eedb89775294c9411060c902abd3e2d254595740c241617063ea7f2c3ed9088a8e126acb1fe4ccb7aa0ebb315edb0d8cc953f279852901dd)
(pk 9 41 0x520697539ca4b3b62ceed33560c03df94f623705ff463573548c32fc01f98a993287b0265806ae375a3d5dffc360bfeed8c4c250e83aae8c8d6497d2ad8422d19229b498a4f61382616507cbc2fbbf5189084e9d8edd0ac27fc2ae6ce532aeda59f6297f13dbbea821f5394296884a85ec1717e14a7f86f2e05c85164adb6a3ea4548a52ffe253d9ca1a411786914ee52fff52aed9258324bf9a8d47c7b32c42fb41110bd22bbdb9f8771a09db4897f32929891442c745d4e50a5911cb57c2f106917f8de14fa2922cabdb6992e0649675f44f24536949962f089335049096e1432042dc292e27fcc28d8227acb89e6b733cb873d409039f63f43198d45884035db50e28a22c871c1605ff82464c5169f9a885fe5e7ddb066ff5f328e2359eb9f1b06a2db6eedf06cab1248b65a69e21c16492519aded3f8b77b81d76c21118d171b9dad3258368a05c3219309f512c265cfa541b5a2932048dff9dc261de35496cd8fbfe1ba70a8559f13865f89539dcb58984073b8aa6da62686125e6162a5c6e7684b4b1cb5f76cff1986da8bf6a2a2f21d7)))
(br 89
(br 187
(pk 8 22 0x33af7550db10aed869b6aa5e13ee536ccd5d3682b7bbed3069f46c2352343efa31b3d9d638accfdb0697873b636d7d26dbe840c55db4a2399e6dfd0d01a08b21b79954dc324a262f230f9b7ae213c85e911b71bfb0a7030e964eea48a0b8a88efb55c5eaae61b024bff82adb164d9b640e6b90807030fc20c372ba2161778cf8d83db2c22f313ca9c55cc09a7fe178d0a2748369b98a9894bfd1705c4c96cf1088ed9aa7db75b205f3fbe29690d8bcd34b34cb9cc0db62a292177b7f1aae15f75c89)
(pk 9 34 0xadea370309c8ed9be2322b3c6bf6ede0d79297320dda2e0b35c6c53c0c0e35eabb61253f5c8a6dc3753c075bc369172c27f3a0da44084fac8c86eee2f083af6e85697b65291730119151b965ded6f507df19f73134e1ceabfab12dffe3b90853c0d3a8fc05f6c19ce8ba9c36b7f1b8b777b366593b9ba071798adefff70340d035389f1dc2ecf77b7f77ce5bfc48ccbf9154f7bbec13e9d5950e099111d6f1be9803db2d60fcf57d807876ce58c62160d2c6d8181ce51753bbd954b706c2ff8fb7226d81f819b67681d37ae55770abeacf81a9d834bbbd8cb5c5b9dce4071a7fac9f4ce97a0b099fe679293b8f6178db80a9cb2366d80e7712c5e1f8d0bffc392b1780e5c552a1f678bd2fea24150d8965eaace8c80bead6351d2c1f95c8fc7a11b6ed50aab0a9ec1b910301c420db6f3e01cc648dbccf8ad39dd8377b77116e59317785467e14174252aa023a1fa0d9b36f535574e54bcfc2cbe91448844f98a9e77a5df6091f04ba8dc4748e9e9))
(br 82
(br 201
(pk 9 23 0x7390bd5fe2a09b7b3b4f2176d9ef55f494f9114f0c2cabafe55d23160feefaae473648b6d87e4aab538438d2f64d86eb87f1ece74d82e3715532284fa9485316fa4255c176bd3ca7b2c5a12cda37296de740df5290fe046b04f20645a1b3def25816dbabaecd20b9792eb42a2413dfc5b733efeec71159640522769e5eed24b4582fdb7abdd4e1a820279030124cf203ea1f3a9b7f5a6593553d5948596a692b2100c1a54792f1b7174570c6de7ad2ac5ef739d4f1545bd413df48b4ffbbce65ffa87b3d5f9e215bcddd742ba7917a6d903f4b3bbbe4baaeb4ff594123f6cb5d4da444f39c15f5024ba5078479e3b5f18466e4300c5a45497eb46ccbc125fbe073f14a083c4c12465a1af6ca601b42e46f66db2fe27aaea9f6ea5f0a18705c4bbe47f175472feae29a50530be157b02ee71b7851192987658d4dc46e32e04111196a09dc2616739294808d0bdcb80d8c53d5a1ac6dd1b9a88c422a828fceeefa2e0dab5fe47e5a8bcf09e854db89b61e599fb9)
(br 170
(pk 0 0 0x0)
(br 194
(pk 9 29 0x3eb48ff3c8cc5b22166d7fbd42352f7b7476869b847eab4b914cbea0b1345ee63b5a8df791a7ab91a98cbb410d05d380f978d1dad4a48c4bd3ade561196c8873cdef36736bd46f8e92ff5046e2785ee7ba7df683fb0a279f87234b9aa0affb60611f919cf740cb24b43078ef793b807eeef8d4dc05f4e63ad74fc799b06a90bffcdb4315fa9f447171081c6a1b70348bd4fb2fa6018bfeda191c01fb8a3f25e449215978b71477fa2e3e0383ddecca86778baf73c94a2efa02ff1792fa39046ad007036f83eed003e9847eeb4ed7700c2c77ab03242563da06f77fc3229486b641700e21d345fd4d97ab112e8fd6b4d89e0f6785e460fec8192216770065fefb66387cee5a620b4b808f6fa9b6159e7923c582a1f7dcf0198e72ff56dcbc6b0d55754c5ecfbeaac840fe20d4ed601a7c1e14a58e83fc11d1b0e33d22e57e0300f4c47366f798703f59396872e0a90b98be6c4e8e63f279ef01ee9e40d2f3d89)
(pk 7 22 0xff178833f3a334fdf2e9b25f662c476e98705c546e0dab83762db74d8c61f69a5c36fc521fd70ef07e4ead6ab85db227a5c54cb121502ee7be7b9decbff7cf4109366b7bbe8bdb083ed8ac1e450d439fd3aeda3aac5d089cc34c9ccc612877e137784642d71c8485c6c93525ffd13fe61f7d82658a408e85e453293703))))
(br 75
(pk 9 31 0x2312b58354a5c04970f4172a1dbac51485c974885e24e56dbd5ee1b8b1473664fded3513d059efa751ad8e45a91baaed915d4382e3d9e5bad73d52c6691031511a6c0ca143a3211bcade5ffb94bfc426d9b97feac188fc6e5c2a4d77b7712c8b73100d172248bb92fa6efbbcdb1b8ed03fb0d5e1a06a7d4c537211a9413d7ecfbc18091fb665cf710ad603eb98afe26cbd9e4fc774bbced35579e31864cd36178a91b4c37156245909480a98a4f60185f161d79df4074da08cd57c2a2e14aaf9e03a71f7ecfa5e2b18da60310a2e03ae6bc0fa711ff81f622f7d22afe5a080b9b49ded17ff121dcbc43844546e027784b5c680612f210ed7a0808dcc76548a9d9f73311b0ca9c2bbdf3ccb698c6198479e15c4b74bd05e73ff2f5c3204a4234bff827ffc5c2ac42f1510e342f3b4c4952e36412172b4e7)
(pk 8 34 0x39fba0e2618c13540cd7cf39d58ba15557706b6cdc1a04e7f4aaf2638cd1732a64b0a4555a09fb34d809e55446d760c24368dcac0d0355b3c56ab9658329c56b8bbe3715e8b84bdd49ee09fb958249ecfff054aefa821d6999ff68b638694b9b109ab2f60b89eb59f8c562380efb29aded6f01a2ccf68c4199608ddeeccab328ba08c5d47b0e9168bf363914553679557d21))))))))
(br 164
(br 136
(br 159
(pk 5 19 0x1a89dcbe59132aad1b955a8ac04a46353807a6210d8bcef6abb1164360305)
(br 173
(pk 6 11 0x5a0f257353daf1b55ca22b018851788e181923731611a1fdeefbefda6fb11df2b3c22370d9ab1)
(br 109
(pk 1 0 0xd3)
(br 89
(pk 7 23 0xbf6dbef6c95a662e66dd5d43b5c4c9d13d6b39038c8a8a40c573941c1ee60d1b558c4987cc296fc231b4dbcf2fc2e2939970686c08a7fd684f11a0e9b0f87f05c1ed7a9e2b9ca09492b069769e914d)
(pk 9 31 0xbc8647066a877aa552f1a3298d1736d8aac1a7bbb94efdb6970187ca6f68854fccf317e640e01ee8ef1b48ab42df7ef65f845cef86a928997f44044d5a0bb06dd28dd98a9ca84d540741018ac4bb6c1e797f4f2fd576d8582a039dd56cfbf1313ea794965179f0640fbe1174a5247f462d43b06dd53964843dc8ce5255a3b6ecb5dbd9f05a5c235503109873cdf7caa788e726e7b80c86b588ad2238464dd55119952185ed89c7e9705c5a032288eadba0a5d6b3700e9c47f8504aa2211978d2af8316acb745bf6522103c03a7b486d413b96c5ebc0ba5cb22abdc22523722ad0ad1058d084b75e16992dc0dd7a18340e217960d1b934035f8b724965a46e2105e7cd34e62dd60f4c7b339e15e5550d249ae26aa1109fcdf2f0bf0a17cd94d3e5ac826486d2593967460252b41760d3f39cbb3e06d8b038aebb07cc5af0890a890f3dba5dfd8c283ca6336fe731fa2c0753d0760dbb575fc0afd8c8982ed262b49b1f22c85836e8070694b6c7b5398b06dd320229a2d0f14c9f300f5e9d1692f1629a15058bc8a465905ca7459660e16dfbbe368ae806bf03b06dd1b9a74ffc17ad1b)))))
(br 126
(br 159
(pk 6 18 0x769cc7ed22f2505d05df69bfd2efb0d8dd6ade7b917370aed9dad316e59357a8be1836bf5bddf05)
(pk 9 30 0x348330ce56f77cef7e2ba889bde3710f08e4c2d357131c49d3b6fc86cf0b90cac570bd675e47f2efb0d8b25f1bbddef0d81c2b8b34dd87680fa45545bafb05e990d6f15d3e5bbe0b80e2694b74574586c0c4351db45914429b36ea988997c535eaff1be5f7917d4888031f35e76ed86863b69b5394a083e65df29c0c4c26a0c6f306a6d00c6ccf1da366e8b88b44e79f1b79ee6b7b4df682538180e6de14cf3255ddc345f2292994bc32c4a24ca82fcf4155d9f297913f2fa70db0b9e6781de732c4f97cf25283a6c9504ab9907c2eb784f9777cfbd31ca88c89ea729416bc2f1b698185e17b98bbb1154494ef6eb5d57157d80cf25f1b945894908a25f26d733ca8dcf2321bff1b6a2039536cbc6e512128b12f94548068a01ffc839ed362925f5c98a70a69791130a0f6f69963428af79f0b3fb3e2b17957771a0d9b0d8069419c2368354856889b2a2261cf10effaab4971af0697dfb4cd223c5bfc8bbbc26db4f4d2ec0eefbecbb10e7c8b0300cac36d41b8b88fb4d69bad4630cf789ad262fe31cad8b169505))
(br 115
(pk 5 13 0xe57d4ba14d7822993ca3675fe02794d8f6aa67d1)
(br 116
(pk 8 28 0x14e4ad34e2a25d1c3f9da137717e17dad3139c6e16aac47a75914ff68b8f1ce370b946ae5da3c6682d4bf189ae9bec148b3555d2e8393d8300c5fea1c6a8645ef505cb23755f6c6d818cd1fbe501ce760dea4a0513d575f00da6f55bd8302b6d460dcefb6a2ab2ae3df28b5454b0645ac945a9b67fadab9b65e14f0b0abf1555c1760cb2d72f8dd54a3263d62c175e30ad69193528c58b589da132aa7d564582b06aa350c49958f7a894cc82972d1281906886d7d8dd9f0ac78c83c57b66da3d83514b97c3)
(br 111
(pk 9 28 0x820314e5d69ce23814c497258b2fddaadbbd405f94173d4d4c47f1f6b7ce79f062df2e8f29a5108b6c054e333547894162f011910f5403f28943cf3a900c013301ea8ad2e5232ab87c837f9fe550582610bd6b06971914d16aafb66a558f214326bf08aa3dea7bc153c682797bd456f753c1e0535d30c02969303f7726dce6b0c294ab8beedba1e53406f59f8083498d65f8fe4fda806a9869f3d444f5f95baaf27ef5052fc4a06d53c23502111dd4cfcdda7c6b156de4e893f0b0a40a27957d67e291fcaa4382f480616a5c2a7d9f20d508ed97ebe0994fe1e3c0aea87c5688d67f8ff8b7f182e2389ed7bbe596ead4329a51f943b3018ab3ed48b5521c8f0b00744980281c588ebff50231e1f19db6e22d22c3c534a5ea0db32587116b5b65fc8b8fdf29a98713ebb17f5e73cbb9)
(pk 8 24 0x973ed074b89aac66630cdd5a0b9bb7406e466a8c1d1265119626de914ccf08b5070e9428bc06720a4129a52a8b468100c6da0b48089e1862bfa884abff0cd0760c1e02f510bfc171789ea33c894a311cc2062f15c34dd056a029460f555bd4e1d1c49d15daf1f745eec56e814424b81bfd6e98d6ecaa5abe612512ed8f808b91980e1fd0779c725e6202359d18c5abe5861f8c99ec2bca6ad60f8f))))))
(br 170
(br 156
(pk 9 29 0x3629a5d5732cbfaf836120a02ff92e6a049f9ec6abb0d92c713d57d16db09fb14d574c7bb390be5da333c632e734402015f55d438f68b14f4a8bfcae01691a1bb5e47e68cbfb4cd56f6d92d6b0d53f2e797fab6eaba65e13fc6e86052feb780605972bc0201fdb6c9ccf3501809f744d7a7cef398f1f58af78775edb35e066d81c9125c6d8ad30500b2edd5fc6902374b0dc974392f6f348060b0c05698b0bc070dbeb3cd63c01c786c072bc9701cd49c4882a7e2580d4ebedd430900cd507678086c363c5fc9fec4893be83c272bccb3eafa2da51ee528c406dd67d7631908aea7a2e1a77d7994efb57a8cbdd221b3dc9c124b35ff4451b1579b89f89488357fbd8ee4893c58068b07eabad69fb75ea1b038068bb795645e186027eb14dbfc054457356ba0ac493e311d0190fe4038b22c240755c12e5f2d91ba2eee48b5d7672d301fb8d7373945a3f1b0509f00402d49f12010336655dfa1a6dcc5f1b17c6c7a9)
(br 116
(br 201
(pk 9 26 0x4fddf3471f55a693fbb0291f9f6ca2d85837a81ee62f1acc2a7b66147dac8f29aded8b4453a7c35a2e5cf71b0db93fc202d10dbcba3c2fa7c6ffa47a7ed7298bd454fad6c243837faefb063582dbad6f9017ec1741c9fcbaad1ea7ceed71369e43db22268e55fbff03db2f918c36f0da61237a2d4e6e21786e4b6982ea71bf0bbc8aab3ec3712a1c14a2110b08ec5089542f1e0282e9736c16be861b9bd4f7f2cabcca3fe4c551c986f1b82ff5b24ff0ad68f36c171bdecdfe09bd9d3ee4bb06e11179ecd16ab91fbe4f464f0aa2a9c941e61d5e178de5710bffe9871c178fefb55d8ae6d93d9dac6237aeeacfb5addc5f8e2fffa02896c9dc4a5745b6d6b6a7d1b47e935c0f028eebb028dc843d83f1d0eacd96a83897081e63f405c3c4bd926018dffe156ee4d4e6afa2218b0c5be68a9)
(pk 9 32 0x281bb53543aee7e55d0644226eaf30bea0f3d753709f21feecfc395f4996c505cd7fb536381145a9d114e9f2efffe89f87f39159dcb89cc4e915c945c44a1e1160ddedceec311fc5725b7b0e74ec86f30fabff3e5e8e18c57f441bdcbd7e548620550e8b55db2f393c16770907b1c22f915df6a71c496a8f7a473e2b7da8762b067dc3267f857a57e089bede0a4dfa56f60ceef71781bfe8ae7760f4848ad889af80963a64514fe1ef94fd9a9ebf1c4b89acfc546b6398e03aa5fcfa5ef914c30c42e4c83d10445f5fbdd438854c7e7d133d9dacfb21a2ef2b4b06aba5ff149f92a3f27807bd985e9f8f08718a91b015270efc4fa2c071f77e28ed74d9ade4735309909218270e3c641e5f2f0d87d864aa638b1cd436a715d1e06018dd76612c7bbdb00b6e8b8677628af3f16e2386c244df2d997))
(br 111
(pk 9 35 0xa4054e3794405014cfd530094939f63c16ff151368b952931350153823f43443bfc621133542589d16901c16ab01a9c624e327d2145fcd36ab50a7f6394df5854863f6ec629fc795433f4684f67d1e2aab41c054e31fa29030920f4c316dd4cfb5dbff5ff4aaa50747898792e02895f11e418c24f87324b580bf5ba62553b9f1b64bfb06a7e983c53fb6ddfe3253e70de34c98fe6a1b5db1d366b349fd9e14b92c5705db247efafa379dfc669d59f7be21e903cfc0bb64d1a6c3f0873590ef283c4cbe275526e9f4a1ac9f17a9ef76e8e237a1bbe916d86de7610d00fd33e53a403b6e0da452825f420b82cd3f23f84f5e13a7c053d997c221a2fa579ea86b974c909a5c3c4a5edf8741db6970113d6b69048a65c44838246bd5b64a256a021b128755e23f4cf42028794868df454e7e0dbbe0d95c6f218180716b7a46f28c53f8f057d4419dc2427c1405a262c79446c4326d2033292d226bcdeb786f0386efc110bddc8fbf01dea6519db23e64b7114b1caa45818aeefb6c5ef1c3f814a20705c1befd54168f0af6cc4a8e4cdb1ad852894856993b9)
(br 106
(pk 9 26 0x27e795f88fd7449854894e27ca3fade7bd3a1b8286e654380b1623c223ca1d559e5ee549645fe34b1f504d8d104a7f2e00bfc492a5e9d8a09b15f2fd2e35911c54e4e091dea78196b6af711c0700f5669a1c3316c51a0d824a0c331709c2a4a795e612a7a917007d4a93b8436ff7c93cd34f87f2ca4658ea7c57bfc449f8076b2a38d3eabf86436de7a8695cd3b66dbe65c1b8901190d9af4bbd76dfef7041fa84b6d4fe95f3d4d297c21b53ec56394a515477f86f557c996b134bd10444fc22b8cb8a809eb545e312613a25fc9c4e8a7c5bdc0c4edf8631b29ea49462975fb15a8aac77ca2626aed741405c11a24c963dc834f72a264a2f0a7a5f27aadf54742f0229d101c532b0d0a6f31cd6453d44dab35d967a95e55f4293c552a1b7f52493c2399704e8a2ed36a6a9ec1afd8a4da215f69717ffe97abda452569b5c0628ed341ec71355bde2f7dbfd2e646d93b4c0465a4952e536a136bde41ae18b845ae214077f8c3fe6f5580d48f545f0a5c24969f0797d5f626b5d175fc67cb1591403564fca55465c8fb62928b7f83a265e3d4aba3160668e62d4145aea9566a6d8d1d597ad7f63583d4f80814e4314bcdc994c7c3)
(pk 8 28 0xb58d748ddfc628ed3422b789cc294f969107e33b637b3e47fbd4e3de3ffc8a7f28abf20ad1b5c01c7906252d6ef6101192fed2797f9be6b0438451e418d078617d1a9ebc57478bf28bbc797cbf0b8a29d124797b1c6e4c8f2ae9c08be426d97fd5071845e2bc6bdb5598884043cd7cbaec2662b7a7e83bd576f7638bc1eef829440a618f4a324b86e11911062f2fbd58aef8388c92cd6476d3f55c4a172461938419283da9a217c80aae8afa42615e8ffb908fbf309b8145736d7ea8d485f6770780bfc64f3e7)))))
(br 179
(br 126
(br 159
(pk 8 28 0x1aea2ffa76389e751c5ea7f9ea797f95fa4a5f0accb4c37a59ef1c5f4653aaab4d9fd74102824842a4b32b4c7143269ed3335d24334a261bc13ef5d8e3fed46a1a8882ebf69b1496550df2faed09bea8767504163355511bb4dfe7d325f1d0afdc2a3fe3f096cbdc43af296907e2797c2a64f0ed33b4ff1915c33fcdceab4a71b814d46e83f6ad174ca867689ad747b7cb4705c66329b24817542a942abe388649857e865e456506496cb55bcc7251bdb06c4b152523f1ba8847eeaf0eb1ddf2d2f)
(br 173
(pk 7 22 0x3312656bad92a45771251928515d6117b507fe874198d7221fd553f6bafb50ebf7b88ff2229fed4d256321d53c1f98bf213269365f162799d0fb2a7b51daeafd077f6648d5c3a7afd55d69fc57757865ccbe2a2f67daf6f247be17bdc1b7ca45a81cd27fb98dad1a85edf793147cc8b517bdda6ab9c9875bd4396beda6183635bf48b4ddf2ddd)
(br 187
(pk 9 32 0x14181d94ca8b657c39429dad785e6ed326d1973a36e12d735dcc53e16bb534073a94fcc32341a173bf366dc1bb7d0ea1f1a5e792a5dbe8697e657c3c835d59e52646dd44bfac6d33b5af090be1e88c8570834f2a9efd548714b9aec4e0b968b2886be9bc33ed3cb36c9a3286ebe362b0359d4ddda09d44c66faaa378357f3e6d86a29576eb36a5c567873a130f0c2f77e53e794e6f67f1919bda79552917e67e8997c3ca5e7966d935162b2288855ee1d6ea0e7363afece9291fb74eadb5f347865d8f9de3594e221869d77b79e67eb9f435499e6f29c9bbb6b9968265290dcf8c264ef6b9da86652b0ab4d0dba9922b450dba0b754e3d92e3e1a363f18abdafb55089b79ed7228ed1b2f30aec5ef3a4b182b3215e3fd3cb3a84b5c2b26089bce64d09a28a34e546e7c97c6c0397ff87256157330fd5d8c2b3b7e6532c56d322d1a70add469a725151267c1fa77966134c7c95ae4d3b45e3721)
(br 194
(pk 9 29 0x6df355197d1090fd5fe0d71f915ba331bb51b6ed7df71a8576cbe373c82dc3837fbae39eaf0a8d4179f33459bcff192f8a866aba9b6e68b26916a4128b22e324358e8dedda70ca56322774d2f9efdb7b82c0f846b8acdbbfd4ecea08d845d77cb114c39eaa1d731a80ee6973cfd36c6dea15c59f2cdbfb2f797d7329a6d046e768491454948ff6443adecfb0730e7c3a3589a61750a9bc6bba52c7128d9ec1b19a9c7b1595c3967799bdc33db398d837d7fd5efab18cdcc10d3ee44d153ebb426b57cfe3f23f526ca448fd8f161b39edbdc379b9e425f66b07c364597beac6cf85e7b1dadf13da62a6145b3ed42f120706bae178d80eef0674fafe57bb072f99a9d182cbe1d410398e662fbe59049acf865498466abe85e32bb1da82d4be2b1bcf960b7abe9489a3e04afac636615515d171f8d)
(pk 7 27 0xa883540779c3e2645db0bd3f73b3b64b0eb5c6f27ff25fce8465d5c6da7fdf974d85f541bb51bfe8d60be11f20bbeaae1a703e5e57d783933c203b578d0bc17959f4de358688777f5eddb79062c521f32942a456f638db91495f5b62f1b05edb05b9a097c421d17e9c533715d17af0de7461228cdccf7c5b1d546f059ae546b762ac5fb8be5faf15ca71bff0699)))))
(br 106
(br 133
(pk 8 30 0xbdea5a1b5388aaad787d6f30e2bc7b416a6a9ff5078dccb132f2d5c26a25f0d130aabc91fbd44d6ba76bed5544554628d544c30a3f5cf8838bfde52f8f0a83c5f760787c4c27c7e913cadebe4128dbe27348d4dc2cb8dd27f1adeabcd1a87638dc49c53f83d8a07c132c170d8272b95e55daa8f0dc982344264f726113f531ec96b7bde650492d781d53f55db3e8f13f31c94c0f53d539cb8b788a5ca6be32b528d8e33cc9341036ae88c75f1b75)
(br 119
(pk 8 32 0x1a42fb7c99493cb8d2a531986e77b28a7a8ee4157788eefa4451ceabc83b090468aebfc6e27eb87da740e3d08a65f50a35ca93e4176807089e5317f8ce585f72ab213781c4681f99e582129245cc9d2ef787176b98b01c73f4f13e72cdea1d576ba0bbde2f47e2b1c89459e4f2dcf5e15fb92c4b9bd9fd6b19b1d5522358111a36e822ebfc662caa240f957b51fb99e523af1046a44949aa30c151b80e269bf3c2a03a1e989f9ca0a9ed719fab7337c5d6be913a8319c2b197cc615847ec5697718656b19c8225e7be830cfdc15d5935a7165f37c55ae0a190240708cb8e325f2b0174cdf6b92c56ec72389de31863151b9cb86f781576f77fb4c645ea30389bc941713ca1516cf5d81c7b0951249ae6955925453f45d8ce5fef70528cd79792ced1b)
(br 112
(pk 7 21 0xa7f00e86217fc11ab174364a29c147805ff9f1e582854854f177ff167780b28df9f9467ecccb41ca7f5cc2666137aa94cfb260f559584acbcc53f0956ea864afb134bc2b1798c01c6cdc824b822ea268c60f62978d)
(br 175
(pk 8 21 0x364345a9dfe2f8d67c363acf3914ffed21a72cf5c41d3c904695075e5855142f6a2f46634115828a7d729ca95468c68f7300e360d82876c33de0a1b153da0777cbc1aca9540e75fb17c074302a920c1d6ac83cf08c6cf698a88a5e6a423bc2f0d3c814789d8ed7074dcf96fa37f9cd8c778dc362645356b80a2e9ea3b997c6eab9d463109791f0c5d06a6d0630f050ad4ed7ff3fcd4710e9351eec11d34922eafc769b8e2d1976d71bb3e825f02a1bfe83308685ebecf28dae1b03ffcff4523ca3866b82bf666bb3ea73461d2d08a09e5fe26cfe1a63a48665e35ef951fe975f3fd6aaefb1de4e34fee3c1b459a82d8f47)
(pk 8 27 0x29b4ffa457b7f3930e0baaea3f398e948aefb629ca370c8b4be537b4d51e428a8d638b4bc038bc0ae63618cff35799015be5f3fd245461534c90851bcce66f29fd739978e85f73028e8de2a2f37c4ed710bfec60ae9432df010889bc9a5c86fcf11f90404757c5eff1b1283bcce74eff2c63669a9c85e59a6d792c4d5d8de61ddf5ac5705d1f8f295461952796cfb685a7137dffad0adcf578bef22e814923c95109f79e6af0d2f14e795a9117e7f3578698cff248d90cd2868b0fafe23be567f10cbf8d0dbfe3f15cc3227a33ec491b358b795378b19c8aeb7f4fc5747e274e318bfbe0a889ceedbf9a60bec6f2682bff6b8c89becf221178e46c866bd6e78de43291a08573cfe417d1c2767f159467fddaac6f1290835e586c4a5e7d9282b597)))))
(br 118
(pk 9 30 0x133e40e2f891ca5356b8d8cbeaf91917c9836495186f9f0852c13a6258f1b2638b0dc6497084a36f5a7825d97c9c8c87f1c4d847f015ea377f8cb5d369ea22252afd4de0898e95ae7807037ae3e2125a2cb5fed35522a9cd1cc929a80c10bfea3221c9213fa5daf25e9cd469fc6457bb5e0f909a92405da538de6a02dd30fa83449cdda0530a547c307f3463a01e640bcd561255a57f86c8a021f20cbd1b4dba976c8350e08d60f9b03ffe3709a8ced0ae18ba024aab22fd425cfc2270da24599fcf478946c561d6bf9c5f244154e55908748af7731ef9b3230bfd8e38be8c631b8156c34590da64b2754f3bdae6fa2c4a03af8dc8ac28e2651a0289c653f53efa3392fe48e8e4ea2d1e1ad4ff45a3cb42b5f079cb4700906cf17d294f227ff3056ef1a24388ac271bb3daf228175dee328b2ac6a1834c602f3f509c7ce1ff4894c0a5a1d47e0f257a8dc35ce8d8c0d32af8365ca7f71928c379c4aa0f41dbb0c32aac2df06da8365a0a768b484c7250d8f65ac69effe1d3675d15d01c4a420fc1eab16248ed2d5f3fe2c428624ab0856d175)
(br 114
(pk 9 25 0xa31688bced2c20b0e8d7b928c17174ca27352d63ed84c34ca82be21eda49f2dd9b06a51699124c2272f6d78bdf6b59e4438d09e8874db51fa8c28c9aa88d25d3218281ac7dd1324892d183cbf9f2e42213fec1d39dfc13a6d31e4104688376dc8f6124ef95ac13ba53079b2dd13e930848e805866c73e7087696fe1d0908c782414262f0095b3a3302875fe32db5a7b456337c84b744c278231f97922438176a07c13081197f9160a1502fac304af8be97991e23fc7db31c9e7da515c73a77d9e5ae3726179a99867ea2d3ce9bfc6b040f20c673ca70b42a39bd4f83dafbf0aeba93fbda350c560d04568dea7c1e4b44a3245a8140e2068c59cdfe15a1b3ed7260f49fd44544835f6dd0dc9a9c0ba272b7f07968be0788978b4870223749af6948b3eb589b0c102d464a6bb6ea67c2f5f47946388bf8e2f8d350ed2f7da9ccbb6f51b)
(br 98
(pk 9 31 0x6977440a3907f74bde11ed8a0b98468ae055330cb8e68f314feca26e0f9a9087b1ad3269f29f826f94639a73c976363919539e43ebe2ae18af8f6b853e65f34d460ec79ccbc65ae7926190578ca19da03997843e6bc1e0bb47b6ab10e372ae8da8715dae0dc125f4c24b6f0b51992e61823730f441bfb0c9b74e4c5fda54e0f7dc79e73c6a260413c1191e57bb1c5e353315e13d4da4c25df31a5dfd91fcb821f9aad9d1744d6918c64f20567ad39af8779257cd782a9cd4dd2f02ce2360d54cbd442f20c2f1b0af2a9135d7c739f1f630bcdbc20d82a9c1b5f06950d6532b8dcc204ab778a6d4df0de42821ef3c82cf15ccfbf4b995563286c2a71510eb82bf302a08dc6f3bc045e6aa729930576ccb53c6f354586c3404a7dae1b2fa213c362632a375)
(pk 8 26 0x478c30cd18a71e490c60a5f0fc13cca602569e887c6314f6c8a6d9936c27c3ea45829967a8451e920d47eb80a014bdb8761e7041519faaf82abfd4b46a1b6ca78f638170ae41d1d386d1289bdde00e153e050589cbe1f47a6d94a78dda6f551b087ccb6e8cc046ee5853945473cb0e925364b3bca36b88b0cca5e15a9ffc77bc8a3b626b0ad70928ebcdb479ff45af4e096d8b444c64b91e274cdb8b05f1e82742795ac47b0f575572f60b81797c217d4631a2d56379b68a328603b4dafea14ce62c173c054789c347b4b8bc926740bcc53653e8d1e490d26d17a5dde515184d7382793cb147b662ffb50570fc2434532fb0a377fad458bc55ff8cda6bdc6434be2f2d7791631e78a7b6458ae29e2e88c97c6e4b8d199cd9e65ed95742ee432a2a375))))))
(br 115
(pk 9 34 0x2453ffa6e038cd3683a2fd4f7ff82febc893e7bdc85f0fb3e8f01f5db2456535f6f3643cbfef517f4d518bea61190e3126d2e8eb9d04f8f86bc7823e88d14df19b3abb0f995a9f4243c41faff491ae73f4970f01c4f0258c9227d36b7d58532b239aeeb13e23aa14d1713d6322a6c24c40644cfab1b91751aab964df30f789d7a9eb7a876e85f5f0f9eb789f1ed562ec880e8b733539623a50bed901c4bdef950ea7b74f54b8dcdf5513e6b227bcd7b1b748cd7d7b99cbbf164e4a30f7ae62398b6bfdc3ef1c1ff44188722ecb2997e5d1afff17443eb905888a94fa05ed674035556e744750ea57a57da5ca6f39959efaff01128ce8927f63a2ec67f8788c7dd3c6e026ab19284750a07134bc3fe5c41a0e268bad5ed34cb60fe88545dae8f7b4630773e796ceaacbeaa9b0e58df1c21c7c6536e3187975ded69ab7b3a39453cb41230905eabb2e68bac61bfd558e54a3dd6820f22a8b5d89cd2ad)
(br 109
(br 181
(pk 8 29 0x674bf8ccbc6b4d92af46a27c617d5df9cd55e1bd5cfb23b4d34a7e4d2ae2e15128b1be62a3156f0f223111f143195811623ecfc464a33479f48a4d04e911d16ab132f416ccdd27e5ee42a3a118fd2f0aa51ac136345c2fd342fab3dea524a2bf62a45171346b19aaffc4ba8cc389dbad25945ddec5162237713355c677de5969890c4cf5ce1c1784b1269439ad560abed88dd5617ea6aaee77e4fc1fb92fdef23d065f9d661c51d3d8a6152ebf19e922c6719219812f35e2f698c4cdf6c5d704e9a8b916569133dc3847fe31153583e2fab165c9bd85e199af560fc56d7fd90715f255c89577451ff9ca2f5d)
(br 107
(pk 7 17 0x2cb98b7d8dc8c7c91a8c8bab9a61f84f75be9472eb199e977cd16ea3c54aa7514cc7e929f67e316bc965c9723d57ac3e55ba7d34f487d36d76e80e37237c89031faab4d9d444b22545b2fb50edd67f7cdf84c13f48a7716ebb58c58c4e0df64ac55133)
(br 205
(pk 6 27 0x1636bc9d30e6cd7965d3f9113b1442493bc254589dcd8a77a8341ab13d3393a89afa2367407eee9b12d15e8ce84b89b36903f8f8710bbd8dec493e6faa9a6a311def)
(pk 9 29 0x5219846912a021f244986227e9affe199914c84fb561bd0e6bfe48f3bbea5bf15bac0dc944f13c7b110bfc12d155095fc78aded190ac8f223197126ae31ceb534bf6977c2541df63c4cbf8cc8a5d57415dd5835e9afc4d1fbfdfc65c44734d5841d895d1e5f95e7dbb26fda5c58b239f28c729872bafce841f97158d22246bc8ff180e30e976744d54f24913d7f1f8c53a0aeafc4722a444d5c695f97f62325b91faf34d0e31d7497c569fbc1530b22531362b3a2f692c556aa6635e1cac5af3e5cb8497117bc54fc4ef6bfe4576512901eacef35efb16e27aa62eba51fc93e489277408589ca8730e122709c259f3f3e48d54ef28da64fc593f2444d9fd72511def04959c9be518262cab8baabe88f4d17e7231f7aadbac518a52a312117ed9d77307e9209ef88fdec4883f0867e56a226aa77946ff1525699e1d7ed99ef3bebf189cbaca8574dcc3ef686294d318df93d6377129cb560fff971108c75d1211fe58a18f7ded6280b5d1b8cbfd76d728cad4397fbb41891d7248cc691527daf48856d9893d6790ac9d43827e4bfd76eb9b12fd633663707e28e1f2dded7f8cb4d45f71))))
(br 169
(pk 9 28 0x52e62413f5419b353d0def328cade259128d04e6213cb3cee3369ad1ef3665ff9ba85f54770bcd3650bddd685e8a33232a83b8dac283cf6978f808ba453a308508f0bfe7daa41211d72e3ab497519fe55e60fd0449f6acc51dd56125fea398fcd9599e233caa948971f297de66cda6490ac4885eb9f0bd571e087efff25c0ad11daf0907e824a78700804bf99ff56210bfd4f8c5511c465e36ecfb9bfe9e29e5e12ab07eef6cfa0b9aa885b31dd223bf341d30cc655acfbd522ab3c39f187cee524ad3bba27d0e43f731f7ff2ed2329b2509a9aa9cc4ad24bd62e51618f55517bb155763b3c3e0f7d08e9e4c9d202265e3909f13a67d291311e7cf7fd8d35b0477bb04f892d33ddefa6ceacd744fc88bb12d79def7493096990bc09e873f15d9ed3ef10ad5586405b30ccda085ec2bd8795ed4498b7ee5c126ba26fa452f29f51dcd9bec462e89d2e7bca3b14f5f71b726d3e32498ba61d4bf3a02829125cc83f51b1)
(br 175
(br 73
(pk 7 19 0x9f8addd9e3b90adfd9fc7762fa6cc3e31213e324b5c8a2f62f6ef645d25487cf2d227bed5aec679375ac62325047e872c7dfea1bff44cf21f29964a315ceeaa16933caaec9283e13fa436ba1156fc46fa97434f87a269f92f)
(pk 9 32 0x2aad2ff9b5e156ba77c8a5f488a3fa9df13e3bee4544c1fb9ac6ab9875a72332f0aad3f2cbd09d99f7d4a0f5c658f8e5f8c725d0bc432db85de627e766be2915dcbbf1df5a27dafd67ac8f7b62733d58bb86f7ed0a85d1687ec5766f9157e8523ef1a5aeb9898d691147146558c3028fccf281c5a3914ad0f2ebb116bba08b47df45f5624aed55d6d79541195f7a3d560ef6995f3c4f2667dd9e4d7a8fa83719f42a084222026597feb103feaf7c37b73e2d3be6bbded8b9b5cc383f33c9f09f18f7b6bbef35dd7846a343fe30bc1093fccdf69a779f1bd4927d08a3955375d7e85ae83f18d5946910555613e766c73e55ff9dd0c9a0bcbb5217975aea0ca0e3ca3626f867d5beaab5d8e7c69ef6497f1946d354190bfde5803bde28e9ff3590fe343f7b4ccb22b986bfdf0df2972f2483f3bcf2c42c4be25cbf3c2f50a77b27d561be4a232f7f1924a15df28cef4148957bf0bc9a260fda6be1dcd56217fb3e5f96dcb2f680ed35b3021faf56ba453cb08cbc212f8f9cd485ea20f29736ea44e59f8655eac37262486e5ef7ecb17f99d592b))
(br 67
(pk 7 30 0x3143e322f4797b7bc6dc5d6cb5ce42fa231a0949dc2179aad9d550845e463bb09933d1ebe1b321cfad62491ef4daaaadcd835b6f10d9f555a51c19be470dc4d5545f6f6b4d6749282268d6755bdae52a319d5a72b20df67c91a22623ac6ab6cd8bfdae73ea19bb)
(br 205
(pk 2 1 0x2a93)
(br 91
(br 187
(pk 9 29 0x7d2fdc39b2cf21454e55588e1fd0ce59fbf1517fa4973beafcf199969b07498a60bed4c6795d778d94fd4cdc6bb9e75ecfc8fb7e52d74525732cca3355ce4bfd933e086d6742a644ff3c4c5e970a61297d255d80b3bae67a444d0c2b958f1d5ae82658c8dd8e391fc57366aba72bec5eeb47909637bbc87237750f426986f9aa7d8ae7277a3f4c751cf313d851e79430fefb75ee8a4ab17a3cebfa7593cf7309fe9cf62b75d6b189e8623cbfe8999ecb35d7d2135d2a13335335c4204319e5993ce0c1bafca9962f5e859d1e5a5552ac3cabcc2b04cf1b994843367d8c2ba8fdc84a369f8ddec42abb652efa8213cfaecc611554a87c2a944c1edd55a09cb9c30f72a4c09d64ae6a688a42f326590ccc8acf8dc54f233fb354ab9dd8341dcc8a6532c372f0f88741a227e57545de199a643ae1ec98bfd97207f579abe883ebd97ccb55cf289d43e67e7cd7263cfd3997364a5f6cff923)
(pk 7 19 0x14c326ba54fbef3dedfc2eb18a60e83f7a8c6cc7cf7f51bb4c4750e26dd37df77f44bf8f23f98f94ddf28fdf74f228665311c438087c1e5f83ffb6e87b972ae4617b6f991be239348f265e3e80dfb499f1e1f0cd4682eb0cc442f2653ae50e3dff44cfa111ce589ffbda4472addbf730fb148b9f06eddbf723492df8b73943791ab))
(pk 5 11 0x1aed252b4ced153c9fd5cceaaff9b328c92f5)))))))))))))
(br 159
(br 146
(br 115
(br 173
(pk 8 28 0xd79af1dcfabed19e42f62489ac4b1d2901978fceec187f1e525d6cf2c6332b4c2f62ce9c8799d5532c6b04053f1380fe426d7713ef730ed2d3138e1e3f7296f25c5c68ca46a2f13c8af96bbdda40483af9701d27e4594e5a7fe01f2ed36939394d4f5f26b50a03f068b9984b6713d0e12f07ae8ffc1f7b2c8ee352f6983c059d3925f3c069413a9fc7e274d647ef965fc4ed369381fa64be2c89832513ccc91a1c06735741deeee48ae8a39b35bc6e3bc88bc626a0267229cd3da4972e17a8518a519a2ed7b4e2c31da39da0b5da516370dec698cc9c9772d19a7832d8d7a6df91896e63964dddc4da3335ff230f969dcba087755395a45d6b9bd942964632586f6be2740dbf80ae2674c62e3662fff1389)
(pk 9 26 0x164452569b5e710df922cf584b9eb24b6ba0a5dc93733d94e4cefece4b139477231c9fb7f19c9384a7727543be5ef48b5e712c9da236c9ca5bdecce8909c6e12ef39269a2bfc42989de72232ddbccfb9267094b979ff4e25179de1209a7f50454a2ffd4b31c7c371175c25be7d9d8ba13b31a2979e94e040c639dcdced3398362d40125c7c6957cce53fd468d48f1328649eaa63282c7c0c4299fd89ae03373daee2c846ca2748989781d255f7bcce230e259377a85ef51b98e2f742234a9a214ce654b12dea066bc49a6034ed22789eaeeef6ed3d42dddc077a31dccb17fb1dc2f12d42fe484b9107968488acef529ff13bd5e1e585bb8ee1fff3d22ade314bdfe971c74d0448ffbc44b50e72b79b9831c424c5f4f496023707ffd6812963ca2f310f29c71c25a5e4896ff3bb5105dc24045fea258dc0d6fdc1bff872160fff8d97f8f85ef3cbdf4a65fdcfa6dc429da22e98e5590bda9f4cf4e16d9cf60dd6c51c9672c428c6779654e7689f127f918772f35229dec425c4f62b368ae1fcd98dba45ef37699ca164b0cdde17ddade82a74a6788a358ac163e4daa0c0b623d9e55433a729417d25f50bde85fc98b))
(br 109
(br 107
(pk 8 21 0xd5e11ae209f91772c8b8896b98f9f7d22929fea0d0ccc6509d74c7623464aa1ca159fc5b936a44cad37d2cb1efc79d88e84492967065ac25fce93bbdd0c2367d64b5bd7b53b3da66276c577f494a8c253e4ff9a7cad99baf1399bf5d649fd65a6f68660619199884bfe2cfa346a1fda4eccd83f71ef1632d350ec180c96bf7d012abd2891f926fdc3362597d250fc5b01afed7b269392a63cc598f9f7db3cb28fe5c4e4e92c06d3396907e5967dae463b95c6279fa2ecc8df7542da5c4eee945901861ca9b62a1d832529999f57e7d8b1987f75a872cdad7f)
(br 171
(pk 8 23 0x313d13613e576fb30ffe3950a9713e3d24c5fb8fff7372fc0a64f7d31f3ee063944c50e965948dfb06fa08d2f15d63b65d0cf78b3dc737e2432cf9a164969132d91b8ba122626956d6560dcc8665c24ce453286ec4613202aa652299f64ed2fd25ee4a2bc4ce28b8bbbd8e2d322ccda399d8e29ffff2591b76ba268acc4ed3e4cd594898a5ca99fd29166316e05770dc31293227ded45c5da6cfbe45d7b9dbc9)
(br 169
(pk 5 14 0xd9991c4f48acd6212ff10ad344f8999c4921)
(pk 9 27 0x679047ca555f678ad77ecd15be809e59142333760798211e1014cefc92d32fccaa8f20543dd89b1d1777108157fb0df9965360c651f11949e8cccd3209028dca564592113457762ce997e1982bfc6b1352e6c4b014aeb43338cd4b9d092b0650a37c6b3212268dec146684c8bbaf46d91f5076399ef2aa7cbd394e5866944f62df92405d74a89424e5b92777c82b829de5db2a1c0fc2735f189633a63499a1f89ca9b31914fdeef661c4f15b1496d316eef070e96c56c8b769df84bbf7bccd3c328bbb889da64b2fc14346259a272599ccc2af190b97fded439145b9b8120528e12fa5267133e32fed7735ef77b5068bdf9f8d4f628ac8a2dcba19ba677dfb92710fa3333f8e66e145cef7ea1cf4ab3f86df4c5b8ac8aed12e64285054960cfc691157a9ed33b45b8ddf70c33d6c43263bdfa432968202df835e3b3fac8244dc7e03f2090fd54abc212e8647ceb9acae2c84dac823710fd14c9a2ab389a1f78879326620fc96bbb610167be8ccf12a1d09c3c305c66655db64cfe928c90aeed6af1744d096572a4362bd1b82b82e863e52f69da49175a7f4ec6e2436e7a41de22ab20ae3ece465d8ca508c92129b2299c9404a45d3d159303))))
(br 103
(br 120
(pk 8 23 0xe9c932526c92a2d0c3a4562bfc0a02fbc98b6fc6230e3a4e9da0b134e518a44ae3138be54596fec5a13bf720dd28183f06d947e4e96d438dce53966922e1c171aced6bc7177c073b376a68bd9f5f8c6727fdef3de76d797ccda77d0c68a768b5af7d39210c96c147b31ace618fab40c565c4ddfb068c96bd0cf115e5f178ad9f1532df69dbac4df5640f5f8dbb64becd7b8089a359696c7c66e2dfb436e06ff539da397b80e1837432b7d92b3e13676427b45eaa3b32a2408b3aff333462b4b842641f21c33cf96cfb694da5c64f619cec1d192f0dde27ba1814b89da035f9323)
(pk 9 27 0x194c4be5a6ce997eef0bd65d62b3656c05379116c59da1897a5cb507392c9f8cb624129b60c569d8cc4676fb4552f3fd7f3e028189155055fb346eeb05c71019da592d3217847e7a32f08d68cffcff373b4070cff0190d646e436f858139edf8c06d707b64b6f6a52ded2e16ea8cc8df424c79d824bc1d4a62548a1bbac4e72f934fec77b378b06e17ee68e5d0e6fd36c197e4c3a325e7688b0c9ba5590956ca8c4142637864d98cef9267cb23caef67682c3708cc98c316dbe55faa722b39044a86f79ac46451ec1ebb7d33a7603092100c4b90cd84fdc0a5b21a9dc84c9b23c26208ccdd8730d36f701a50984cc9c4321b90df936df1889a28be26240505b390c0a2bdee2b09afb29ef2f7543b50c859d1b97108b4c8aa745c0a62bf13d700b486d60dbfafda665014dcf67b4e4278b2d96822c79268e05fbc572faecb613fe0140c76c88df45c2c64032c909234386b41e2dc99da9))
(br 136
(pk 8 27 0x1b9de1b9ce8ed91de5ef577b0afee68e5b89514a4f55b3926319befc960cedfb75adecbe6536274137d6f6c3ea33017d1c39c81653e4a6c0555eaeb2a75a53bce4a9335f59fa73e98c17fa98315f92528a9633d154ecec5af019643381807ea2dced1bb35c9179696e18c4ab9aaba0fda6725b611b87ca4ee21724062b2c82954635d8ac8a25b49f7dfd450afa5e019302ef5139d8abf414fa6e29fee38ed5253815646913bdccc59aaee3bc4553fb814a4b686592dc2a7783f2d9dad79c8aca406597bad19e05bf67f22948c6a72c8ad765b438b88be790890bcc3ea82653dd88c6a92cc28a7ae7c94637d3d4c871d32c867cf2118bd5482f120a7b89d073282c5ec3c919e2ea78b)
(br 118
(pk 8 22 0x92d9aef75b122367c4dff013389f7aaeda6bf6699a68d2e8b84a1914b26690bdccf4e22eb792430510c8bf24635386eb5766492022e90fd411127aa299d885b9712c65897cce3188463ead313e2b8582b0232657e1cd18f64a5c5f40a0b2c99d8e4513030248ac5eef6b1daf66964062119724218bbb47fbee386e5b058e2f7b3541b4c9808652864b4c610a9fd42645768ed673dcf5a72299d9ac40a0aeb42617c98b)
(br 100
(br 169
(pk 7 27 0x31d9c2d6b629713bc96653665abb61cf114c8ce461199c66625e312d9dacfb15ee692fe4a09c90210fd16c48434e199ee3ba282caaf6bac4637632671090c67ada7d3971f50ce77885a7d4212f7d32b9263114627bbb45ed74436f2cb6453a5971d47114e3a64b92e6793e28e232f22828b782c377bcd9e7b4741699948b99016edea032e2d318f55a5b388bda8e2d89ff)
(br 175
(pk 7 23 0xa8235322c5ca96f3d3637f5ccf7fe7c8bbfd7c77f501085659172676a18cf81e23ae2295eef996823871b8749b59aceb3eee5da50168e5f625fb39ee56433198e77b0a6ccb01132289dfe0a1deee59283054312ca809b3fe5e139de7697e5404f8c6e05033d45e7b814ed43cf21)
(pk 9 30 0x105efeac72f83da3807353632f244c32138883d9a652b3dddc0df3cab4c04be2f7ab3f9a7ee7bad97efa630a8f102f7cf12f157cf24e4e7cd7fa778e1e9c2ff71d7f87330d626be0e99fda61e6ba50cfade4759b9c95f388f9e498c4a8a7dc105808eb29f2454e45a64df538ae154a3301410afd055c9fb13f73bfd52d88cdcf2105fa77b9a9bf6b46e0b130e96c4e050a9788463230dc647df25ef6ba6c9446f73eb92542aed5d80ab6c2eb1582d2c43172fc5ef70284c8722b38428079d60c4efb1193eacf9948a569b09e04f5e4983d30c9bb349b5b26c141e768bcf56b9369f7c96fece9eab628e7a9b9686e8a2a779f4147df5ef613233939a19b3e5a5e6686ff7a4040305884cd3cf0b3e8f25e17f2416a70188ded0798ceb7d874ed02a6c5e4b81908b68bb3c316dd638be96aeda67789d9a7733c0ccdbf2f815364b18c5e025ff25642d9f2c570ebde4df5afcee27977ab64e5764b66814ce2fff)))
(pk 9 35 0x15f73bc4d054e5a7417bca44be82d36ba37192f97b3daeaec266584e853f0132c142ab46b9575fa86eef2ef1cca6780bd422339fc67ffb66d3b14b33cf5a7d1c63d398c6fb5d6706e3113a0ad9698dc418ca5dfb470189a25fad505bea96cf9246e5b339c430ac4065b6ba1d60c552daf1bb1cce8a1ef4e45622f33c14ac7b8abee0a676231b08acb6d7c5c4210bfe13678a9fc3bf3caa9e5c5e821d12df6d1deec25bf53d40c5b1309bd4c83dae710dc671c6354057ab38f5032116b1492677a8bc97ff0c04d2d3b410148955567da62dc5d33b119ef52ad75df3962e8e2ef677b4ccf7e7e5941e7f3ed1412c4fdda6e1d7cbf67f69914c8fbf52b0188463768ceb218ebbfd9a53af8e2593df9f22b5e37276cf3b4b279229298ec708c59cf71dbdf6bc6e7e333b3fea7a8de194e567a98c5fb16113e457f829844bf50333aef6f7054f3ef9d80c56fb5d857d42b0c05fe5e3ff0b3c8448250c97051b88405327ad38745fd4ffe314525c42325b8b8245fae8318fe5848dd175a0fc5719b3d28cdff18f1cf517d50c605678b)))))))
(br 152
(br 126
(br 160
(pk 8 28 0x354300fdcb235996f465328189b53b5760b05d9d33951a88924ee211dc63136b84f2779d857e0a7baf80bad80c6b5389e76a1827aaa1db2fb3982333277c72d4bdea198d97e2f7a815df1acf5333b4710db11a9cb5ef5970d42bb92e22a389da37a9f261b50ec54dbc821cd0cfb97ced6fec1814c32e0b89e79fe32036bcf277bdea7afcee217ab3d6864662dc7e8391f9310e131109e4d05bd4273962a6de4f963596bbe5f09b38752cff45cc4cf6a137fb39047f0149e01950999dda137fcd8d6ec5f00ffde86f6c491bc2a0a5b2d5385588076f0ae7bbe15670ae749772658871abb85b05371bf3dc2c6bddd9d0960b7e5a3199c060b2f0d99a2f1f1957a3920814a9083a26a7c576c887f7071d0cd8b65d843f89c9fb917ffd1)
(br 125
(pk 5 13 0x3d09dda7b9a2cb56cbee897c769931cf5d4cfa1828b4bc323a79)
(br 174
(pk 8 20 0x7bc3a4c5a963d9d80c2615e0ed5e7251a8d688f6aa7a66cf1abc9ee911b0d56c062885eda9c5b1b57e7728ad1e8d8797abe19da9920904647496a81b5a31319a8e78365eb2018d4dced638cd44791bd780b2603178ed3186cf19253cdbcacc433cf150ad1192885a8737de71a84d2a943de399f2f3147f0cc75ea136296bc9170ce89e929a9da3632d8ef39e4a6e0c02c889e7cb1dac71fc912692fdf0de871da75510cefddf17a58eddb1f2c0c7500fdc64b2b4f51796c31da4b1501a9edb0a93099dace27a18c837ea2f06ffc2a15037f8ca18bdabd98ed0280c365f1917bbeff13deb3f27)
(pk 8 31 0x6128d8944c54d785816ff53c0b44ed37e286f2b86f7500c7475628a6ed80a2f3913017fc5465eecd910b2dba1daf259afcd0b8ed8b98e4ab40bbc61eac8bdaf15a9e3217bdc159acf01899e302ca94385c3a5ab6059f2d1971282cf45e1d02cab4fe50a2b98bb65a78d8805e14e4378ac6f07a2d3028af69fc0b0da1e9e38fc0acd6bad7ffdb1a63faaf76bc0d05df69af289edfc6ea78986d45cb678c0af78e84b539bc9c2ac4db6691fd531324a196d9b64de5e70f71b74a440ad31b816b2f3b7f13ce4f25b05c679e3c633ff944de5b8f42bffceaa267195a16e5e63fac31856d86695be15eb27737133c964fe2ceba152667b390e2e0ce2f9c492dc57128d98a5342b97b5))))
(br 136
(pk 8 26 0x7a6c1bfd9c9866776c8631db82a3c933b7f41029880de87b0cce45d8991cbb94433b6862dd68cef24af219bc98a63f857a1ce499c6632534273640b6715b589e3dbf3b84f3796a9f15ca9962bb344e5369874ee624b6780caf208aa519d4499a6a22a437a77538670f03fb0543cfb7a0b544b04efda593159ca5a29aa2596150e319f6d1a9f252f1f603aa2bdb6c197cfb6c94d1b027abf61dc9aa99c15a895c926e88cb094d9edf1052f9c2583d8e9b627d86c6e053bafc438c81e5e07a9a3f19e796d7a07c11bd84d543cec4a3796b87ea4320d121)
(br 125
(pk 5 22 0x194a6b53bb92f57fb3fb3a0b0e8c6658acbe32f38e45363d7e451787cf53b)
(br 116
(pk 9 31 0x168b69a31b1a3a231c745fec6f28c353e77df7b618763b9235a8a5da5a36fec18772af52bcfb31f2da5b74e0854cec3779f6ca433d18db97195d8f6790d8ae65bb36c81ebb31aefdea687b78c0a4b1178659f959a0f88fc7d68f7a7f2ecccb379f65a57144a30f3a31512582ed941d3394ca4a3d9b8db41f197e50c958e3d9b8af6346efb1c439f66e379651f97b168de03f93369cf96190eecc9131152533c5ca715934a77e58eea7d4d8f2190c0a0f35ff65a33df9a3416266e39de5b48521e740fdfff90dea3207b64c3063bcaef6672b7f3c64c7b694fd04df79c08762db26f934da313cb66987f613c574fda51e6f218af7667cc7ed917f0f1a31fc66a69703f90da2dceeefa2e3760c9fff8ed626518df8556d4e4a4c0b151f02fd4f92f3fcde07e9b1c579be03c2df2b68bd068bce1ff09f232e4805b12667389dc578ad53eca6638cda6875401d5029becec227a5da82f7f7b73b)
(pk 9 27 0x288ca5503fb15e0f33bd58323c4ed90ebec072e39c2f956b05b0ed6976c8de534272b945f2999551e646db9511a819474d841e373442ca26f1780f731ec193104aae43a774d93a1fb09ffb62f3c8f32ee48d60981c7947d4a2419e87c861ec1fcbce36c6f33bd61b067d94d30bd37de70f93c0f9d8e46e4b89e37b06fb3dfd5f25ad921bd3b99cf9a217cc1f27ecd63c6fb7912b5261a34b1fc2f20c5b793e71f66a2f3b46f7a939d83f9f6530f8b4bcee6715e1e1d612f9e5ea2794d28717fedf2f51b02c05c326050a63f89fc8bff9fb3c944943c3713ceeb6adef91d3ee77546b44df0ea5ffc5345bada5066e1b87c1e26cfac99d5a456992e37828165628363b5194900ad5dc6a37875dc4e58e25a29a1f3d1a99621bd557cbb3d158186ed94a9d8d5e40b2502bed3b12a5b358a6aff7c8dc11e92e83c78cce52aff8944ce6884f0605ec983107de8fc84c7426f2130a6bd0f20be5e705914ce62ff0794c4f193c8f8940cab3b18fa955b)))))
(br 158
(br 126
(pk 9 30 0x7f8174e7fa96d94deb4d221988be8c6a76c9da4b3de2e8b1bc056237267d949886d9cff5380cc5245f2599d4f47e778ddfef73ef6cc75c26a76bb6cc9ae3dff3c8ac966389458a46c65b662493394d05be04b5ca752b69e4624ced6cfd458c89a0bf531c1ef1fecc753e709bb825b6378ef8d64de4f194d04bd9f2d1fa6c7dfc3844c445b77a97b4d99882c7fb7a7ab398eea772a14a2e4cdf153b94cf2330dbce1fd1fe78c75205157964656d4586c53abdb6da147a3411989a7a534d8a9ddb2f3d51fe8b93316af5fbdc3bbc9f63796d04998996aa57843b7d9e13f333bfd9b89f74e1372c7b6784e086d16e7e38394c569b1f4668226826956253f65d9dffca67d6fa6c1477670065b41ff55310da2b4d89de8a4c867ce198fdb2d40cfd16c65ebd4f526f682c1bfed385f7a4d23f13cf8662e091bffc05c75078b52b6b6c54ee33c21befa5c454f4d7ec2b1f9786bb5e24134e06bb3deae0b9dd163a9782c826f21)
(br 136
(pk 9 38 0x6b1e3397aaf194db0a83b6c5f12cf3934e677d2617b7c63841205e706f2603090dff54e7699ece8154f2fb6ce4db0b2fcdded339b6066bcde9b50e540336fecc8efe7e98fbfacf87536a1f1c0483bd1dd9e5e338636232c2a73b4e5a7161e16cbc65027a77be94c06a7724fa038e9b3b403a60d34f0f6728513cf96e4a3f3d63995a60a7ddb1b0dbe80414cb1c4061118d1753b4ccadb5f836f45d2f668c3c5f5fb7122d25850a71781698146db649c710e3dbbe322af383e891bbbe0302fd9a36a68ca2cf6ed97d170f0bf92726ecd1f9a398e3824d63061794fe0db465ec6b5e5fb47ebb31e8d9f3c38bbe8b8ca873d7242c19c08d92416322a60cfae513d1fb1ce73d36d95314fc96d9e8bd4380f08fe53beb6cc380a0b6103c981e673da62b04fb3ec6d77b3bc02a6db47fea01bd4653667724f484534dbce1fd43885836a0c7352cf44f96472b67686c05339bd161c82bedbf9da243778d5704d9df6c38847a315f9ba2ccd679b2fcd5e6e07ece1718363a607adec96022af15c53c3c92ce3463a32091b0307401eb8dc425ffa0db3faa9)
(br 171
(pk 8 24 0xff025505ec40fd3eb39f499f68760c8a0bd8be80bc84cf3b67736c54279250e67316a317d30e976d9abce0b229f5e405aae48d8fa07d44b9e326fb1e1bf3c09b13509f54dddf4883738b0e2443783d301bd4e49dd167af7db1a98cb81e975b5c918e0deb6f04f2660f4d2e83c796f22aae2a6a029ab0e7f8927e2f370bc4d790afa807b7f7ec158c7e259b96427831c5a6aa7d31aec7b013eb28be31338437ff01bce35cf18beaa9971c1bfb8911427c9019642c78e6c7bcbc17aa9)
(pk 9 34 0x6097a9745c5e6a8f132ae999327f8c5eb5a7e5ac361e09530b7d79d09cb03c6d3d6871ec3dbc813d4f20f45fd96b1d394727de3cb8aaf500c49e40bec0fb7bdcd1d6412713b41573af04adf2e1fa3f0f5725f01a870d817d93438b380f3d351352fa67d818ac980641d9c7b638e4c80a4d3b4e50e8370fc9fc7e5bf5e132e07e8fc27d5492e4b00c6e24977913dfe09f56bc6fef9fe7fd50dedfd1b7439fe031bc3c2d36079abb8018bc6f127682ea1cf53b5ef2ca9c262dee6735fa4261109aa3d438a1cd5fb665a7ee40f76b644f7d808847b17fd0ea6d83f38723637849dae488b73ea3fccef7521b0fcfa5e7db58c4ccee09b91ac66d1cb28b80c5e770d8deb684ad71edb0c9b6067d7682549e51efb1bfbe1bc843109fa01edaae546383183d36db5245f44b69a2dee051c55703f591ac61ccc62f24bff8dc16776d9b783fb29e09dbf536d7b36f0884fb3ebcb50ce2516c180ac48aefb08bfea7688483b553af2a83790a0e912474c62df55cc7f3fd3b99d836d82c364fcf))))
(br 164
(br 126
(pk 9 23 0x590dcd4776d9dbf603b69e83715595a335dc77370b0ee5b5aac97862b4498a5a73447698a3709596db7c5b564b5f2cdb8fcdb0c7ed6b485e240a73df3ec24652caa95eb7b066ad20b05d1f9cfb8d329e2968b44814c5f3996aa3dd5c2d37093bc4f5fb5ef71a8bd9ef577caf2fc14e41726c2339aef436d334c9a89ee720b9be5b69ffade37cdcabb5164360aa45b4b4d31b5e96d6ab799a170b7dc48b69e09ad4e5df00d6a9e6e1b84c5ca2d3ff18c3584828ed7721357bd47cc5d5ebca4a62e0cd7bcdb4cdc259c22acfe214566aff31f73dc268fdaf5915a9cc6dec6be3f53c5e3718c5f3e01adaa145fc2fd7871ef9da55e7b85c7d82fabddf415b474518ba9d576ba6a63a43d591582d2ed22f16e8beb8ed31028b206f52d8749a7bd6f1b84d59306edd302c0bd5e67ff8ac79320b8178a19d716c9bb60f74c2c4a3d036fe2782e2a13793bd9e6ab23efdd6c21319a6f7057a96dff16d6cd8816ff109a9da5b816d7db16749ac3bf4a9e0ca9137fc7a6e19668ad4f152c930a95e19621092b4d318f74cff2dc298ffd4517a5e1bf9c1b76d6c3)
(br 136
(pk 8 32 0x37190f9de2dd6d6b8ccb4be05724578c6d31c406bf098cfad60b858a8c9bbd3b89588676cdf28fa8e4a887978fb53e79da4e80d440a2782e86dfc3f9bed2f512057ec9b579c157a9ed3810d97e31d319b3daf3547e6beae47fa46e0db438b42e6db90044daca1d6b21c7d8155d9e727a6b27f027ecb5be59961b4bf9dc662dcf166aedfda4170af728fc3ea84f213488b884de881504f6af9246404389ca947b3655efc5bb78e51d1ed380a0169211202e5ab21d2bbd4e4b12fc0632d42dd7011b8da9)
(br 116
(pk 8 28 0xd792b08c56d6814bf92fb61b95c1f2dac9da1ef9471059b61755c4f1bad2d9da120fb1018bd040af529cc8c2b680cf32e94c262d184d4df283e275740fd74059919968bdfe4f860fb08fef39a7f09994e54305bcfaf55d2d9afadbbe5fb0d85fcb43eef65b5f90ce2c4c1eba5bdda1c4ae2d3321ac98a36f955767f4c1f15e03196a23ca8db2bf6e489ec2ff1c4660aedb38bdea4a47e4ea8c295fe0555cee0fd380d9f5ac566a4225e9c03137b814ff378610a1893b56f2ca3c3607a50842dc5de741ff7a82c0a1b67027ff08678b99289858fdaa9)
(pk 8 23 0x3928c1164e546a8ae62438fd6b194bb0620d12fdc932a8edc1afc42d45126fb019aad62bafdf29b96f434b85c264c54e4b2c2db4107fd544261f0c636b4b9ea17165491725dcb6cf66318fb7813825202fb1c992df2ed782f0c72135960c06bf3bb0e942a43f525016dad0f4732e5152822ddfe1d19bd45e13fb8641033e8d69bad84f30b922f31199a8e23537aa021f10bfce4a9f3832c1fbc9d05d6b4b8ae51266bad41e035f96c6a7a5aed55c63291c74c5a3655cabc36ba050fef384fdeef84c0cdf0a87884fb2db5e5f6113c0aef86e420f32c17135b4b4eebf01694a2b9489))))
(br 179
(br 126
(br 133
(pk 8 29 0x7f97caaf7b42c6582e83f2753fc164d4d97b3fe9c9aec922a83b494c3e191942c922bcf1778528506f42c571c4be70ad0fe882c753b9258e2ab8accd3d8cde72d436905d8afafb25aa2ae3d86162b7d249281754ea5ec3ece17ffcc567196f9767f19da33320b89ad26fbed8a67fff6a093f22585e6995762cfbc49a780b69cdd79f7a69f2d2fb3886dccfe164977d57f718a05be4b2f683356baceade123cad361866417a6a5613ada202f14c53a9a9be6dc438bafb2d02be4c7ff1b)
(br 115
(pk 6 19 0x5f3d05dbf8aeb64247a67295919957ff6fb3ad7b1ca0db2b6a8d39aff27b979440df8bae59097cb79c5ec73e4cdf60a33eb26e17b5)
(br 109
(pk 9 25 0x144a30ca4965385442817759eeedfe332ca75c2b6d087083f9fcc2642087df2c6484acd60c9affe8be56d1ede715ea1ca4a6c2375567996ffd5e28ebb3928ed1f3aed37bbe587d364ad5e59262e85467268c92a49ae196108be4fe3a7174928621693592fd1784c2b1f048de76a1b48dc35e7ca8864ffca142babc644b0f9787b4ca5884ed1bcf44d056f652cf84b48df08d2646efb6287db428f46671345ff41097a50fc8609435d8def72107b5d90bd32cb6990bbcf90bdf09aece19522e9052425db7fc1b99fa1ceaf668aef7691bbe9790d4e82b68ac987a6f35f0cd76dba59365e41973578f6a7f728a99aebd9abc445b35a0e193149b60a90a60bc872e141cf7d339fe7a2b24995364d9349fcc7e0de26997ae6537d9fca0f470aaabc267d88a494d0426865d79cffbb1933)
(br 163
(pk 8 22 0x19f55297c9496b4fabce6f964421745416ceaa15fd3cc35f8426f9e4a44f34fbfe4a675f20b169670865f5fa794130ff90d9c47f8e7b0a931f4454d381125b4aecfbae7fa941a70acd94e2666c726c7cef2ec56426fd112455fe3e8cf5fd54495df053ebce215d82cce6e758dcf9c51387ce59be4a2e9495416279a7787ccdd12d297d211861bc93662b28299f3b4a154e3882ef9bb21b1433610affaaa54ffc732d04cf858160b8cc0aa7c7cfa975c05aab4c37d2d0295bd)
(br 103
(pk 9 23 0x538a7bf2179d8a52650abcb6983b3217bebc2a6e6729c83ae9717dcb17898accb9f0720bbfb1d4416387512fcccb58e26816d1be86b7c6bb1798aca540bcf8540ba4ef9b8d35f67c5edfc958e671596ccadf15a22f4dbbefabb02b4daf07f7f1e4eccfad19778e6bdf4dd04cf9599c84aa65338ac3e6f96c42266462bb4b63296fdd4e3702a9592ec17ebfdca26e1097dda2fd579cd7ff843d652029da56a7123b89b9be23fd213372d996f2692e8c216641d821bb386e973969b482e5b7badbfe7f9f484482aff1379d3f8b4944c16d470963b5cbc05c7e0fddf638c8bdad5234f5b16a810c177d65f41f5adfc646fbc8ba39b69a6a814ef97958d77f9fef0ea7c50a3fb84c3a1179ccb4b87cf3bf96dc26a684f9fb92f66fe171ca51fb05d6d75ba31697fcc3)
(pk 7 24 0xc8ab5daf53fe5dc4565977fdc4d3c3896ef7b4e8da4ea6f99fcead377115964ca4253c57343ea589acd10af6a89289b3ab548428ab3a2b3e85dc5aeb5e59137473d59c4bdfc3ad49a32fecfa097d69aff45264556d0add8cffc166bdee0ae7465eefb1f945c399c567fc6492c13ff464b5d66d3ab48af3f8b6d10b0acceb26bafb6f35da4482225fd7f98ece4a610b328afac3))))))
(br 106
(br 133
(pk 6 14 0x20a48791454b6ce86c8f69cf0f329e9add8ac2bc985b0fd425597f89fec7af55da081f8ebe3909c103eeceafb13badea640f0f8747b6cb15f7e7)
(br 175
(pk 8 18 0x3d3bd4e6a9637bec554e0f07fdd9d1b9af21cf0ddc9fe4259d269fb3fed67a887dc4f0de54a22bef06f358848a6e3d2f0bc56496b0c15c318dee4953f7cf73502964df18cf46e3921bf03d8e6bd717f96987adaea443a72fbfd57198f24f3eca8bc3663b517c9ca5b2041c48ba5aef777c2b026a5a5f5f86dda0ab7c042a1e82156733d7c860a2f8af412121b0ad672a669fc4ee586e5f266a6f7c723949ed3b20acce6a27147d2112980a975)
(br 119
(pk 7 28 0x13ffdc02ea36eef94a1844cff841b79661268ca0f4f5f0eefa835b5b25f1d46c5d338db96d3251eb392b33f94712d7110f1cbec2d76c8db896df319eefc6bf3fca8c7a75f86dfe6729c67ae1aca89f3ed69d64ed93786f370b79bd3f5ad6d7f189af78dc96197dee4da322acfe2157ed36bd7642151b931e1d0c960a0c7aea0def2d195fbddda2f)
(pk 9 27 0x3477dad64ecb92d68ac69cb8e9be7687d94e8e379db2e992f79fef95ad1fa3cf2aa3b0cd2b27f9340a7bdf63792845b25f6681454ed2111456d735c57a3e7c04cf6bcaf7fc929f2f20bc35db35b27ca19bca0d651eaaf497437b97118c8a4b029e58c965fe82b5a3f19b505bf70c965e6b8bd6d078f67686dffdef1bcca3ee5c759f3fda9640a361092c366e2cade0edf92d72efcb8146e4b3a8f62d26355b7f9f65e39cfdf90c8a67e9cb2a78be366bdee977fa19b733f7e0dbb41b5b06fcf7f9537c67d36a0b3fb5d1fbbeb5bdd240de0a11d237432b1c909046e116a67f1b9aff67acea092cb454cb384c2a55eef4ff6e238fc94c2b7ec733e1e1bc6ca7c26d7a1bce94d05760a1537194a6220ab1de84504a6263736e6759c4b1b9ca1b450767f2bb6581bff3d01ed1875060e4da536f87bf694417a36ece86c1e0dcb87494cb021bc074d159a5059fd419be79683996cd5fbfc0a3725c028a677a29a0a195176f73e4a423d01f0ffd4f1996496d70db4d252298cd7228096b0f255f8f9872e5325978976913b34f2d9fb79cb3294e87f2436747ed95d9de1bd65059fc0a4a769145e2b7ba4d1))))
(br 118
(pk 8 23 0x144ff33be45159f9655a9b2513a9cbf059a677a323d2c99c9465af5b1c3a8f15c26d35eb1b011d71f53994f545115a317492ff03f4e2b1b9640a21329141649a23d91f9246eb59daff08a3c5d0db52f98f84615a991952e790ca7cf25bdc925b3533c64b2bf338488814994e7feb9af3784a194e925d90b08c6327a1e0dcb216d1cf995bf99b7ef47b4e02a1930119c6ccf4a4903d04364a11638089cb442651d1280fa8b4c892322708b51a9e9da19d64de35c846e26f75a7b9a8915e091b19ccbd63f7519c3a24a08c9e87ade69fd29e585365b347e7)
(br 114
(pk 9 33 0x6dbd7a82dfe5a4bb6cd25a9ed261f51b88217440597de89c83eb02cb6a2270eb390debee19e8afcdc5eeff4928eb86dc145ecaf20b500af4c8171e3d2f28909b61e0250f8e3504e1f38f93e49ad25305ddf53e107469655fcb6aba2761557a255d41265ae3cdb4a2cb6cae1ec32790c377ab482ce3384e89bca717961d1fb02e26f712433be24cecd0edcddb2591e126f3e8d686b9ab7d67d9a70a9c6ff52a4151139c83de72de98ce8de8211a708455a96b07e109a66f52f8c24ffc10ad6d4c8bf3c1342cca05352f8f4945d3bde7178dfac6c1309ffd0812d5ac3a8fc1b964662f3dfe8618dec22dba88bc643ca1fce0972ddf146183c2482046fd4d37f0fe82ef9c957d913af636c2bbf8cbd45ea2d2270beb015b6d71b03c2e36c5545a45f8232f579e871795cd47e1c08661e152f3dc9cc283e099b5d1be8c1bb781e0a1302b6c9e323d373569fb75)
(br 98
(pk 8 25 0x426ff54341c6637193d4c610925a8df671aad9b64c6a535bd8dc63137ab6caf28b6c74ebf397963c6779c643a8f19878d5eca5e61248ded77900ba25b6fe65a6c5fd69713c4c86578c99de73526e3c1ef4eb79c5ece8d8d73acad1228ca2a5a2bf6c4f193c9d65e670cdb6d4bcb1e150f79c37438f45e0f9b6bf7a9735c4a9ca86fea670f6d436514928e9906def394c1ec731cf26732a9f1bd1e6aeb79ca63d98e1f9e5e515355bc6e4feca76d80b9533bd0bdabec3641d30dfa4d2924e35027a899d6cb2f944bcb457bce0f56dc666713c64db0987e78a6823610b5098175)
(pk 8 29 0x13fe045a8bf49a233411ae539368b3ffff26b9b73fd9e5799d1bd9cfb7529cea1e1bc517b82e55a937fe5a1d3e4485608175b3e7515d6d0e8cdfe0ba3d4f8bb4ef76b9da9b0b33d14be1f1d4d4ac6af2679902cff1508b3c4e4d6bcff96ceb3f97b0f866a2bf15653375d46484969bf8cba842b3ed799544acd76c451519c2c3e5f67bfc6e32b64dbfd2e5e0e4eff921545af62bde5a457d93682c562f8f8ded3248162596cb7e5473c6e03ea0b7042c248a5f21fa8b4c904de5384a4905a83d1e2f3a866ad8de130414c63db04f96d98a43db2d6bc133b3f8dffe7ce74ff0f0ddd4241b8de177ec73ad7cdb6bafc24ba6d992290c151e2f3cbd))))))
(br 126
(br 231
(pk 8 26 0x644d9ac56f1cfbbb8a59ef8aef8d4ad571c89c30c7de630fbbf4b6feabb658b8e1fda52eef9714fdb2c5434b7ba45fe2b2dc9134ffeef4673d195917e96f3a7ed9610af57bbeab9ca1b4ed8369b70da4db3d3dfd544d4ada696497bf1bb66132a90edad4570dcf7e98ae1df61d2fb1cd5ef9393c8c9f7ed9fc3e672dabe6af6cc9fcea0eaaf9c2bde71bb533fbee29e77ac4c2ff248a89beded3c99d7683953f965a9a6e2f397f3e5e669650db6677fbd49a69be5b22c96f149137691b7135b6ef9caaeee178b6f49f0c8de2c7cb4bfcbe27cbc482f32122a825f1ac4d3d210a87df58e31a226ef87466777c9a46fe4f97fb1cd5cff259245305a46e2c90bd4346f9abaee4dfcb8a1cb1866f)
(br 209
(pk 7 30 0x4b18cca2133b3cbe7e5864abfd546f8df443772aecea13157c893de51159bcccd26f6436fe8275f70f7953a1622b5b486d22162b6631a2d97b9d4a39a5fe123322311952317cdf9ef1bc9a13396379cb644b32ff5f8dc4d5b0de4fb3437ac8d92f065b3866cb909891899922b62d934d26f7a51770657eef69162ff51db)
(br 125
(pk 3 4 0x7bb4dfc6866b)
(br 242
(pk 8 28 0x29e378ded8334d295f7ed4bef53a9e857fcce3b93554ff1b1dccfd9a669b7c922ad78c6fe884f6ccd3721504ec56967eb9bcb2330c6ba5c573786c9f3ea89a9f6367a49192b218c1d1fb5b1e85c49c55a615eb27286fbf09bbffdbe9eacf622dd11f64f6e215f6d3d6de2cb9274989d34f143f96c59861b4ff9fade97391668a90d645161167d572f107fcb62f3e8dbb23d4c4570c5e2437b3c575bdf6972089dfe965f195b4f75b12f3437eaf3deb21bc9f16d2789efc32ff2f96c5722190c95bb1965b618fe25d10c49e362fd9ff2b4fe1d09d6457515b43fb35dc7badec8324f352ff917edf288e61b14ccbe321bde84b6ca22bb10756c2bdb8964c1e79a33b8bd543652d9c7)
(pk 9 23 0x22c6d376fef727475272dab6db1bd2e1bfebe5df265be8d438b27cc8bb812b7b069febd0fdc75276bbfc64ba1a5837a44bd914d5c4f390adee625b35fea326d9f291d79af379eff29b23f9eedf190dee55735f163ef5eb38367a7edfc55ea793a48b5da1c790f89df35742ad3f5e6f0958e657d8d8deef61fcdff7aae07fceaae42db8596f84fc8d17735efb7a32c3fbe7e8b70ca2a43784fe99de4b36627a196c9a39d38a06e4496f90eec71b0cb50cedb49b7574f41b8bc5315f64f896c53784b1bfecaeab9bf8dd8ad22b197f84f5b86431234eda4b13b64192d212ab9c9f47a49ffce95b6ec706484f86fed54d9658e49c6fe9c5057ebaaa896da46f7fbce20b132b5da7dc66185b73ecfb865b5ca1dd6d9d16edea78dedfc3bb39a9efea2affd787f138d4ff3f55d55722d93f8a37ccff184bfb1bb4d442416dda5439ca5b7f1b655739bf33)))))
(br 136
(pk 8 28 0xdfea2a1d2535dbebb45d44212b98f17f404f48a329b3ecbdb66a5f8bd1f915b267352567b6c258536c5e73b8bbcf31150e8ac8a2f3d090f0e5fb3bad9442ffb3ec3cf9636e48f3befd8ccbf1bc861b49d570d9ca21ce40872f7d44efedb7f3955c671bbce4b330f07f669bfb95312ce557122095c4fd92094395e3f3ce1efbca4f028fcd4e5b3abea8fb679bdae455f8565e7adb2fc7df243d88fb1bdb7c913d0e8716c57b533cc8db276cd50c59ca256c245164a8c8b6d42be48c43c093334f772d35bdbf9caa1c6a57188e8bf227a098b13e59430099ac544944c5d328dc675f19c8472f45fe49bc394dff609c7e1286d32719cd7f51b0e6fcc3ada9)
(br 171
(pk 9 24 0x30e1836b43874656d3cfdade72823941592fd44bf8784fd90d49e43721d9731cbe7725c972794cbe43db6684b27e2950c8f8c5fbb68f67443715e797cadacd01821dc6d2456d4b93f6451ff228c8bdc93cb08cd1e621e01f1f2e07ed92dea01a2e4d977c4d17bd26096547b30f833380b09dce505b3e709efb356da5c6c68cb22cfd86fbb3699a6965b5ab0be4f7257a99cf7a2334109e38de24959abcbcbf9ac334c6f3cf51ba1b4cf4e461ccf0eebfec89efbc520b9db1a7b3447c6510fc4df696396d86ff6f9bfaa002c7144187536f3a8e0c19c533a53ce368d60bfd7e19d451f87ee432917bcb9f3eaa5b2fbf74648b76baa78fbf70eb6495852c82c33244bbb2c9f7a600c37201ef6bf3bd86d852e87ea1f1fb9b6e4b3dc4dbb68f797629fb3253e35fa9f446f1b8ce52a7c5794c3aabac198326973144f6c5f37cd1ea02c4df2fef979c1e699e4d4cfef8c61dfb0e511ee27dc88df47a515a899e6a72c55bcf96d95b431375fb64632745badb1fcbaec50e9636437a592f1ca87196bc5ec515bdda68fdb64ffd)
(br 116
(pk 9 25 0x7a8d9831f1de47ed5747e5fbd4cea5b231f92465c564bb48ddaed372497916cc12f831b7bc893e699a949835f15197c8b7366b24b944cd572c8ae5e1652ed86b2930e246999b6d6d32d04a68fc25f26af97724f9677129355761278f94b1796425572913e0dcbcac6b134985ffdaae279a8d9e2b109aa5f84f7c7f99cd54b644f6d86cf97146cb18b12db4c354bf17933be4faaee4fb1aa90d54df9abfd4720f2bcf5268f7e2cb872f1c498be73cb644f7cbbe6f06f33b92d7228cbd4948fca97e6f6c51662c0fabbddaf77dcadad3210dcd3abcd70cfd4544f12ea7de6f34fb9df5ec82cb190c8df1e191b8cd05ae885fe72c55ae0f0fb7fc2048ce0d5165ef6bd2e4bfb1852bdf2fb3c996d71992e1e7e5ba1757a8a9f12e6e24978b79fe8877f979052e0fdb3ef9203cbca26f3163c8237fb3d47cfbdfcf55241db3edf264098bb6ffc6b260a8bd992955478cdf6d2d758b5d2c3)
(br 106
(pk 9 30 0xa42fb13e58f0e0865fde2b9bd9ae51f857338f6c51092b503f47ed9394ce7cb628f6a3570f572c51ef49a80b578dbbe296b9932c21011ed439cb77d1f93c47ec531405172e7a1b55c03aeb92f05e29eaf72bb3d4de3d99acce47fae6df7c7b7cd3e13cca9125b0acd06d44acef9906da9ae6f1ee085fc083df2661ac3592f1fb15439cbd274272a3c8fca4ae2788bdf55ccb148c63faa23f1b31677c8f633c704ea4422f1d18a6f314786f5239f532c4f7c9304f051e7e37130fcc3b14a1588d60bd2cc662d3d6f15cb2521ec6cc1b550e72a2fec6cc372da35b5976ba155b41ff6315fc217df7b12e5ef417cb849309d57f832c67f65f44d31712e5e17b52b2928c1339076c19aae650ad499608b5f5d131e562268abddb6ff1933a2fd430fef77c664be296fee24a37697a9a5ea33d703f78709891877284f2104ff792b53798a8a9f014c9256924b665345c6629b555196f22109e6f55cceff0eb6c9713f51889bff5d18a93bdfb86e19fbc9d1346b69fb0de29126718cb8c73adb3288569ad7609bdc301f92e6b2ca2d6f338992f440ff151f9167ca24bd43b90cae424d46cfb3399a44c5db77c9f)
(pk 7 26 0x13a30cde6fbdc422b8bc4187f20afefb2f835c3c2f39feaa4f024872e671941c3a4f7da88af1e1f03f4b9a4278985ed4dd174186214a50eaa4f9ee21bf0918fe49e5fe2f0f099a83f6cdb085add896099783deb0f4c2f1bd2e8b914e44a1d55df2916db28cbd)))))))))))
(br 165
(br 158
(br 133
(br 146
(pk 8 34 0xcd2a80f1ce8496c1a6ce50eb5d3f2d9dec3cc7c269f797a0ee8ae391a7be9e3b48ddf09fe97eee22e9676991cff897ea13b926eab16c987d0fd24e8750716e6cc4f66bdeff25b7f6cc58e6cf1fd36b19cadfd3f15ddf1bbfdc96c9640a61c4e5bb78b627275ef559e8c603fb06d0e708ae278750723f6afa37285366d7d23dfb11fd3d7d8300f7419e7dea1bafb083776a777c6b3d31cf44f99df650e4981865a87697a85197fc9cd96e8f40d6c279a4bc1f80c9fb0e07ee9bab6263705911764ee913c22d94d89c6b11a0e07fcf4d93a270d32c573bdae138d80abf1756b67bcf54238e828ba9c2f02b534d581ef4273925aad7cabef8ed09d2fe85ffe7df5132d89)
(pk 8 29 0x17f5fa5b3d00c8cf512092dc036a777240a2d97b1c36ff1cc79f73def03c461632c88cf7faac35d44bfa4e82ed7668ed230bc486e062769fb006a78d18dc96b994bd9dc3cfdaee08ed2dcfb230d8c388c6353c176913c4ed71b9784e167db56ed51ebdf696e81522ff67d8c0529b1d3f00f9125b4df93f2dc05320b77c2f2dffb91c6d605138e2f38ded6f4584fc89a31cfd1e22761cef93da5f6bf3a1396060bc0d07269f432151c9b913557ea0184dba0516ee5df1c4ca31a2e27b48330287995386f3c2dfab34ed2fdae97bfd073be0624fad5ef2ad7e02dda0f033dff4df0d7aba95556267d55ffbd466080f17b913d8cc7669e30912ea955c9860806566a5b45ada7b5ebec030b8f6770eebf4119e6d5896344b05c980aa669788e44ec391f3))
(br 126
(br 114
(pk 8 19 0x176989e7236bb7291cbb7d205da6b429a5a678cd852e6f2e14520ab698729e72697ca24cd4b13c0a5b2440ac38422f8b0bfccd4436dd91ddc8d9e9ab2978e4de3d9b615da32a75b59d2a25a8517e4976bb70324568513a4f1e97482529b3576e2f21c1a37bdd4e590de4f39a7896258dd334dcca54e7724b1cbf4b6754f45c1a6fb786f308378e2f2976e7719915b4d474b069365e489bccfb4dda21ddc4525d13f2833293789b1af4645ec24b5b45d0b17e345e093191776e366a4152157a019f644ac1a2b3797e614b199f66111f66438576961ccf974b7bd313d6f05f3bb27)
(br 177
(pk 8 23 0x769b86c55fe25909225e8b0bf2776893ec6e6f122173963788516bf7d8dc0c769e2473669e4893a036c8f61b2ded2d4f29b7f3c68bd315f4d9f19ade031bb64e56fe78c1fadaef9644710a9e37828a40306d912585c420d658b2f194dcb3c06d3a2717a9e2be9b3e0b1ec6f63794c66151bd842af5c4d3f8d9d08f62c792b8a70639d91fddf1e73f48277a4881916f24b0906979a77f34e7befb7)
(pk 9 33 0x12e3f0da78db26a489744e6aedc378d55d22d4923a637c2c55e1bd646f90923dfd2dfc37a74bdb368fe772f9643679147179b30da2dd161d1b7f4c6ffbc42750b9a73c91c1806f18320d69aefe8cd042f153c5fe05059d5eb8edb729b7d9e27a58e56a3885df0283f55b06bf13fb228515c36788158323afe5b309ab062f2596d04f18930e37cfb562932ef8ccd5e7150378eb78cc5e37fe9e4685e378881725909228b5322f3c5213f6e37050a923855f06ca427fa7913c7b679e3298909de2ef12c6f3c498d304bbd2cf41f96ce501a2cf1de53067789661db20fc4c6db4273d09fdc4eedb8f70bb0a0b6db8dd9e114129a3f13e791fc277709c3248bbc45e138debf3c4840aedc6154f738fcedf4fe93f94c148ff84850716f27ef9fe58a73c439dbec99e16793c4c25fa452297a1b3529af61789b2c1b01a2e2a83bbed925896a79397c0b8904df97e4b30e8b16e6f34bbecb0def100d6cb7db47af18d72fb)))
(br 119
(pk 8 30 0x3e9397c152f04fd1344d045b949dbb98dc47ab3be06147b18d2fc4e7133f228b82c534f5f885df6930ed3fb7454061a7d1269732b9392c778e725a45b3f4d3633961b461fbe0b4e87db180c57a7a2e73bbe4b285b79ccccfa477d9bc096cfd39c058e33551cfa7161845e27e82f120fc55636ee9bb03953aefb7bc5ed3fa0a14ff5836ee91513198bc2972dd13c666fcf2c6edcaaee3bb1c76621c96a405cf3ebb75f067db9798e1648bb7fb3b717e08d1b06c77c694b06b58756f394f19ce0dee80d22fb28545a756cd735cfb3960a00b2bbd8e252a0c6fe82d363229b7865dd56335386f1a0df6e8b7516c4c4bedc37f3639e59d15a9d635d89f679b317f242d8d73539961d15c66f1)
(br 175
(br 63
(pk 8 21 0x493e8186834bf2f7f88798e7a5a9f4a8a73c33fe8b772526f1c93c522fbd1517886c66b97e66e7bff49a5cf6e3bd9d357f9dc43b3e692f1bcbf7272d9ef2297313deedd07f16e72ddbe9933fca627c357ef71b724b99dc6ce6211de72062f0d87b7301ff9041a4ca9631dff5f628e3bc3daf86d9fedde49ceddf45ecbcfb9e732a3bf7c8bffa6c3b9bd9e4c6af229a7e26cf45dfe5f158dfae07908f2fa334db0b1ce5899a4e7b777dcde828d296fe72c7113e2b1ecd58e5a1585ee1b6c89e61499e4a6b6538acd3fa735b3eb74685fe700d496d13d8c26ee73210daec83cdc79fe26178cd8ed71accb29a2da5df5d86dfe2173c9)
(br 56
(pk 8 23 0x2a14ad80dc92ff30aad855e4cb159dc9235f69d0a9096d15056b8035279ab09de6793bc0a491513d6b5b4a7631ba4b3987bdd1a9d7df6e01a7e2ff345d161b02b92777f98383835caf7165f64fd204355cc962e925febbedc046146951cfb77f8db92b6a9d070e9386b00c6f1583dae0510e8bb3a2eb92ffaa3bd87bd2d9985f521a6057dee7a1e838a89e0310ba8aad7729b8f0a71b0fcf0ebfe8f0f40b92929b9884c27a5661ab39e7c0318c3a8ba3f158844f67c724e3d84fdbb5d5613f31a3a8d99ad70de78d34ead9a60534652f717c0cb62b10bcfd)
(pk 9 23 0x297cf3a759e8b8b64cab6a2a39270a81405ae0f2f9cae4b3ea9ccbc5f551a3467de9e9099873e3c42098285fd366d588404b6698d52069a40ae8f746f3e1100aaae8eeccf9d9ad602fb88e557dfcac2267b884bea42f0de799e678d94b90bd767b3756cefbaf6e25b9229724667279e98e50514bbc03b68bc9f93c1b295b20fae41f499a4e0d2d80dc91797d85aa1ae3c52423d138a38145e2ab5ada53b18271780855e816a97d0707b089aacea00cf6a40f217fad65bedc525b558cc5b7a05079e35b56b05de7275c9799b7d037f4ee33394f406790d3ed8c05c215e4a3cf6b345d6b8be7662b35c158510aa4d36bff9f4ea489bc991e7973211849dd36eb922106f32f374f2b59a7f6215b56369279ba7f85e36fa27bbca6e6fb0abee90bda7341e734bc36f417e6dafb71c96ecfd6d5b1d)))
(pk 7 24 0x41417ac2b5c3548be04377713a4e31de80828ba01491e96cc8a46432ead473aac78bc0beaaddb4cd5516d2cd4a805e403392b6d72c948bcef478b75498d4e616ee7aa4f109cddf18775378f46f1879f8dc651b615c91475acef151794d6db199a2cb0948b74fc4c210b675564e16edd3727eb623a9cd2dd03375d4d96e95fb7)))))
(br 146
(br 133
(br 119
(pk 9 29 0x9bc3cc34d901896d739ca6861223e1219b9369af418d65f96e2e82c535dcd418dd851a0b67f2f08ae336eabc95c92d6c9a3724c32df6926c394ff3e8ba6c03e64dbafb12dbad9458dd570953250df92395b33e3596aecdf5d9b77144597b5d0945c41bfc0fea673cf480193b15f64c95a5c96c97f6ee1426ff823e3984a9ac6a7cef1ed856bbfccb4e2f8d822d72feeb13c578d341b5d4cef53e17f4fc6a6d5aca0cbc615368c336db97f1387da4ebc2ec87b17b4b995c0d836330b0a67f5ca633365de2ba9f0c8dc1fadea7db2ab88bac9fd4c9253d9cbb2864da495308b0a0ffda2e0b2da830d97cca53f5ccb2ec338423f47894fe61eb1c9cefb30e8623b14dc4bda0e658dcbed775a9fe48a76334ad6fb358d91f458f6eb05b925e14fece5392bc459df84ee05c5cca5f1e3f2bebece57593cf0ca342156c92d277124bd9fd9d7fa6c1bae67d2282161dc5e37985b30e2f0ef589d4196b3a94e677a716e2e67c35f6fc5f738944f92bb128dd5)
(br 113
(br 175
(pk 5 16 0xcfabbab5b6446826a387267d8f844d24f13bacf50cb65f)
(br 71
(pk 4 13 0x6116ea70e9aa2eabbf34fd75a088d365f)
(br 171
(pk 6 21 0xdd9f97ee93fc5fb1ec15fb09778e0acda27e0add2e2c2c3aaeb585bf6116166d4b6c8f0f0c5ad3fc5b789fad3716c58f44facaa131fe49c92fed3fb74b7c5b9)
(pk 9 33 0x67a7eef4eb069f89e3713aac3eb59d4e715761c8846e457b799dda149627c5bb266f7c2d86153554735159471230dc916ed745d4e5f2e2428559356f15b685396430fc64a9cabcd68a39be9fd3c1c97956b54e4b45cdfe6da155743d7455e12f9b7168e43693a67cfcf554df2a947e6b1a2e66f7c214db8e75d258dc14eb6ea0a6c2faa19b9558850f9bf760bc144fb75b26f87d85628b53a6ad70acdfde3774bec0a3973a850d86167eaa724b33bae9be50aef828ac4ed945a1b2837c2a64aec3607e0a0db924da557a2e7c62b179b73eaacca2f02eb9be6abc6f650ad996f178598afb1aeb43f20b96e9de09d5ae70f89fc8e6922e4ea557dee954eadd1ca74df30e0a398bf32459bb224737e46b935511b75b24e2ed1924f6ebedb357315c9f9417e7bed8c7d1e2b922fe0f2dc5ae72f4784e4c5c23b19a45ec22156345d574f9f7f61833ccca1f1e5c1724dd417d87c161e07f1eac4378814ca4c2642a2eaa17b50d9b709d0fad395bd6b1385e2feb4e64405f90f12f7bcb61b6427571e2fbc530859ce3ed6d381ea7c6e9e4fd63725df37bf))))
(br 173
(br 111
(pk 8 33 0x9758b72fea7b15ba913c49f08bed3f1ddbeefade4b611c8ca3b9ed8e36ab15ec37e0bf84f8d8bb1b55dfeebdeee1109492bfbbeaa477d45c96a60df713484ed356eb134f7346699cfe299306c7717f1bbf1bb7fdf53caa471325bb890a336fc6f628efb53da68458a66e977d6f77125e7465128d9279208f56560f84417f9f95d770cae5755e0aee71c77cd07d6f4feac1fdca25aafa7ab419137dc24da4909353d45cba0e5b93ba7421f2e2ee61cb4770f15898456f2588e722ebe9ead8563532274f6248c60f6744d67cdfc24a1e264ba15933d0903068ddccd85a394f9c84a7e9b7249d5587c3d8e5f8570f0dadfd222b558ee94cfa6dbb3087cc8d21e5d0273ff4c70fb7caa632f34a7ecf62987393d07be8af63)
(pk 8 25 0x5f8eeb619d5bbf5b41d3f11a6d226aee31d274978926dc223debb3d6ac3047735262dc5c67ad8f957e8dc5b5f01f97eb8b6b4cf79cdf2fb5d41d36c725675f5636111d3c0fb285ea1517159e990a63ed2507845fcc9b6ee59ad726d14c456334e383e530f2ec5f54328f95cc3d6328bc98ca26d28388e9b556b8cb1c42c5c23959ef240f3ec37eaee87c463197ac616cbf1c6e36e820ef4f5f28525a0ba159d4a1069e12d190a8b8b624a56a30a9fbb875c901adec5783ea6aa2b248f6ca29fd14c3eaa50afa4b09352524eb9e8d8a79945f1f7d1bab))
(br 107
(pk 9 29 0x61048f98f9e7792354f423fd4fc75f3b7a9fa432cf738d39e4a50a73aab92d473097584fddd26ab1a9e7bef122cf724274aadef866ba6cc927ab1ade339d1e8aa1ff669c7251efd3ed53f9bbb2531311b3c33e633e6719213fbccfaf6321a0f8469b13cc9433d257244d9e735ef086a4e915acc396b655727e72fb138e449a52f98d2e497df364bfa835bc965a273d2e276e6dd8729f8ae61da5ba66fd8946f379cf4366113be5275e73d15df64610acfb50216f876ba1aed77d2c4a9209b58653e5ec4721ee9877d1a7e658a8ec189836e7cf78df83436c75b16d0d3f2ec37985db7be8efdfe74e4d3c73bf78842b98ad3f7d2499458460fd213bcdae2da7a2cf45fd6fecbeebc503d7f76fa5edf79e86f68ccbbef98fe753cd3567333a83bec6631b0b763e9b399316a51cb3c946626163be6754faaa7dd21f2730969859e1d437daae9232a846438d06b4aab575821c21f3f55e83e67c888d7ccf3498cbbfa1d139870a65bedd63330bb29b2579c429bef684a9be63e53c68632b33c5d2323257c67bb44ec7256a7a64dd551e2438c6532d1edf44ee8519b3aeb253d1b1715b03)
(pk 9 30 0xd18581e25e4aece4c5cef29bde05e7c6c562d55d7198ed2fb1c95043e6f8428dbb8b35ef2d4649c9d35e8b67a36e4616cf5a45775f2427fc95b3e35f63b5f3a0dfd1689792b78ae7763bbed2237d7bc3e340589bd55dd68b1b753cb4eefacf7bc465d1bb7672823da2e2713758684c4b1367b5cbe8c913e8bf24df0d7d414d90ab785dce8ed233662b3216be4df8f6c235a0bacf163b3ca66fb487f43f5c9cf323cfc963bbed2fa343e238653d23562555b4d7d61133d5bdef66868dedc95f96c8e0ac2226f2d1922b53efb7588ded07996926f1c3199f69a163e17466ca14f8ade2eb37c6664bf83d8f4e75d527e27f4c71352427985a2361399b70fd3d0d567b525f42469baebef8085c2659a26b5d09e6c75d88cb686cf99556a0d4e49ce90cdce67c6dd2e21f6934e3968699f3761675df7d7a2ca088e269ea9d9f09691db76490df1d22ce9957c30e939422aa3a0ef38f66cc664aeb37d4efb2f897e82e9b7538c686f78441efb41c3efa4cca83cf0a63e4a2bd4e21d057e5b733d7bd3f37c255f3d37cf649557d1b03006cf759eb92776b8695345dc975a0a0e6e9b6baac6dc36fcddac73275fd00f3a6cc4d5424362b2db5)))))
(br 126
(br 114
(pk 9 31 0x7b8d4ade22bb64578276a8b80cce44b43a489ec7a4d2f65f96f75e73e494bc346327779e447b111e9f27b05a759f06ed4cabf1a97976b4f2c3d858f14e92a2e3254771ecb4e24d8cd7cf38ccf43df37caa0d1710e2767c788bc2ccaf915b49a8d8325e4a962dd5c38b345e5aa7d9f45cca0b29bcedd25863d6697b154325aaedd1394cd5e71592d385b4a0b7abce537fb4b9a93e448bb3257abdc24361d2f41298b1a58a52f76fe535bdbce768cd172f80aee82363722fcc06692b458846422a77fa18ae3810fdc6fc7e5863c72982116cadf8b7cfe690b6cdd9a57c5f5fd3de7176b4cc8ff7f09cc77b379d0c6632ad35372eede3b96a7424af8f6af8196c557e0b822f854878b9f6ef8638236e126a8b435fa50b557bb394d982c577d9a8b56cbb037c897162a8664669e52dec9aab9361610ea482bd854af79cf7095f0c97bd17670c01e2987f94f952cee5a2b89d00c9feccdd2275f6f71d17bd9788d)
(br 177
(pk 8 28 0x398ade868e2dd55ddf1ba2cb273cebdc1a2f8a86964f9db763bd4581833032e8a77b56493dddc63f353ca6732609aadebe5e7299254fa769aae1669c31e4b45a56423d0298cc2960d3d4d8bfa4eebf33b8ef3978c25ebf0bf4c21ab136fe241d6ea2c24c7737cad1c932afb2029590cbcc72bfe14f4e78161a0dab1580dee370325daa7b6dc7abe3b73e530ad562f8198e164bccff77398f9579e3de6c22c25f05a446eab9c931e84ee545899dd7b007cc140e86bd558065f1902f31c935bc73f257524880c77c9996e41f8f7f9192f2fc68b25b82bc8bb472eae03f913b4ac0310c585eab120bf4c322d9fa6614a0accbfc66821173538aa5b5)
(br 174
(pk 0 0 0x0)
(br 186
(pk 9 28 0x1aaad6f3c4162b17869161b8e3306d7ae5534e8cd198ecfab99619b535e430e36bfcb1e58e1a19205b3c9e291b274cfaba028a82cbe3221047fc662f697a84c43a0e824bcc4af6630e93c4b73c267a051797c16324da612a296788bce83b710d9871c67c16652dbd67a08060515b51786c55e40332cd403d74f978884797aef96d573d99df61c538e344a4c97a252f3d9a9f6144a362b14e398edc5a3db75d9b741b25191541132ae0b1a3312daa2cc2ad14c7e45dbc746f45247ebdbce336e92d1627aeceff229e4d161a2af349584895be1179c78869dd1705e4ae2d0ae5da94114afb176dc192d241c213f9abc9cd5e4f36dda9ff6455e96af5d9d1b6dcd26b04a443aecc4c445ee0e10e61655586ce8c4ad4d10e575d9fe1c7c0ad9ef510e3f96db75bd86dc283e941252fb1c360fb1d4833c286c060a610dfc399ef131c664b4f84fe290df1d4f83f85a332d766dd53)
(br 213
(pk 8 24 0x4a1b15c3df729e35ef2c9227a5e8270e178d8f7da061787b1b051487c2f00c7d0d8fa5fe560d9b836963d63b3c6325bfe2c74213df890571c32345e1b34ddc6e3bc58ac2b9fbb2ecd4f54ece8f68b1586637572f6e8dc350442111953b0bd46609cf348cda9ba948b0da9c47257c86a184aae5a3e29b783e52f9251ab2d3a3baf6693097da9fdf21227b140c9764f153069ba72a505e378eff33ca84edd5ec67c43b1d059fa58abca3eab99226538f90320e559e2155922f7828ddaaae4b0aad2f94fea6794ff8571c392b3a322b18d0c0a68c7dfecf1363a44bcb1b3c7b34615d292c5eeae67c967967978438f8065fd934bb4c7259287c9c4ac7658d833ff3fe6d05b6e2426d4938a748c63bb5069bbfcd25a371785)
(pk 8 35 0x108215add4b1b81fd6c59b368e0b018077fa4942e2b5ca860fe8bc51a80c5e0a2553f6f013d6f37a86d5740687a4940a6a9d26d6c72bc45991270197166d7bc3fb7f13cdd7424e82db9360a2af079e6f75ca2ff91aeaf0f9361921786e29ff167ca2f64913a14b316ae2fe44ee1a6cc13c5b7f47eed55cbf4b22cbd9e2c82b1427867bc2c55fa49118749640f6dc7a5200f75ca78aaeb625179f871f1b03f81b1455e5b7c9a49b0ffba27b94f7ec8b71c4ed316ae1129f5f3ce4700c6a2eb781bd24a9b150f88e8b87f0896d8568969c72c32aed962c59574e8d5e2a6bf82706679747bac18378a13b64e844f55ce2139ec35fcc55a13c5de50a6e84c24894bb89c52271ac73d72b6dc6ebd85ed2b2c8fd7e0514e92b89987))))))
(br 119
(br 115
(pk 7 22 0x7b5d8e5aa27ad6cf20e3e415db3c9283d58ccbe01a0caa3afb06b2c0f8775cbe6555a99053683a2831f0d532d2f14d56d19771717c5f82945f36434dd9d06bb8eed188e0fc5cd2b88b54f0314eadffd61eca70fbdc1fa2e6f96ccb76839edab2507fac4735ccd9d7f9a5fe2394d057fe8eef1)
(br 97
(pk 8 22 0x16e3b8a593b5d1558c01935192cfe2229d585e7beba0b2fc0d6f7bf49564709c5c032b218860bd76fca145b89a711b32b9560b11d177362806562f6cbdc57f91de2392c3762bddcce5f62dc964f1607c064e13f3157b062b29891dc0623af8e4a7c36cb15a6abb744d09413b808dc068b5b08ed325bb88e22dff18bd5636686d92b0916ed7eb0b64d160b70b022a434ae67908e3ed715f243ece7ef4f3a3111ed6f6cbda0464a78656d30ef1cbbb9e9b15630a9afe31c81d58ca6e10639abd2822fe9b4b197877a9b6556aa51c86213b9b25e73b18ca0995c945efc1353955e6545dc9bf2a2dfa5830934df98b167396ff723e917a0bda7ecce8c42c539c6dcd535ea9a153424559fc646ebf69a584bf71b9dd4f5bda3b3fadad)
(pk 9 33 0x1047df876e994954f8cf8f956e4079ecff56612a0fff41f23becfbd6825f95eb1ad05d38652c941f3303f4e254c1d1519866567b1d673a9c94547b537530be92c56be39d39384f291ad9f15dbafb759cb3d68497c553655be94c7c527b1999eea0b159269f0a0f8c90a0256bfc165f15c3170ad5022c29dc923367cebab39698e56e2c255b366f75f80c4d69aad9f73522a5f2653aadfe4b059c88ed31545d7ef796c8b8554eff3c898f3f708322b8594fa26ff395835f8ad595626a56857aca7c2354d226183e558eea74ef10f703c2df21bfdb2c513e5c4e77ba444284cac43275bda3bdc33e22ef33e7bfd2dcd265bec973c037668e55556854123e4a9b55248099665bf33e6667b4721fdeb2effe9c1219d3434b29de27d259e2438bba97c17ae29c5af745b4d4ce487ae4a5f10a3e5b15550085f2412652f)))
(br 175
(br 173
(pk 8 24 0x2f559f2b770a15e445a1b658d1af66e813d37cd9bbc77be5030570f7212f5c9cef737a62fd0b52a17b3f982bb9ef99fa4078d8e5abac1ff4aaea66935cae918b877b0fef33c50a720335dede577cdec67bb8bc92036931f3e2b128ac06d76a82ff171263511013ac82bef42cb52a2e22a8bb1cd3d7fb542c8632f127fcf6cf1585fcc3d95299a8d4066cd57f94e62bf2354b1cc9f8b85a3e6ae43f)
(br 179
(pk 7 21 0xd9396aeefc634b6e552f24b0afe58a47baebe0deb09f757e4eb6dd6b7caf98241cebe8c92cf1796bbc5f7378704ffb0c704925f531bb9f36dfe56b15dc8421084d7d3a1f93614724fef4a4d4422a48906c7aa1f67bdac2557d150fb3d4c7ba38ebabf25aca4f5ce914f97bdce5a1898a99faa6a1390eb59574b994df2347f917b9041d52e87b525fa481)
(br 166
(pk 7 23 0x5c5b2495386d292514713415580dbaeb8bb4f47a5b85edfddfa62e8966ce69dfdf0570c6fa5304966fff626d4f485b92f3a73d1c82f74c42be3a317996bd19d0bce33355e8b29a6d27f6ba690bddbdf1094eb899e2b1775cdfc9d50f75d9a5bdad34ead0cb64da21ff0be34abc26fe4cf4df34ea937a69873a34eadf1842b89567bae7fa48bed2d98ac1ab6228b80dcdef95)
(pk 9 23 0x1559e775baeaa2f1b52cd6ec927c6dffec2aad0d9bff7fe3d61c7a4b7f9397eff5adbf9872f9f18bef4fbdb7291111c552f296e942bfc2baf223b73413c8e10abbc0ebfc4d83271df2709c984e357c3b49c4c66132fd730ebb2758d576e87f60d5612d7cb604e55fa90abcf5ee72dac27b07f613ad09c265f9a377bebf07ffb5318725effa67b8bcfb7aab210728bc4f56dc9c4729afddf15399110b756bd907a51d8701366d90fa16cdef13e72f75ae92447395f88417e7f393eeae8ae92dee3d7f909cb5a2d3b4a8c38c3bed836c9becd11eae729b1117fbefa32b9f63bb9299de4916e7c17e9e16fe23c58a61c8632f0fcd4f59f3967dcf1ca9d30bdda67df8bee50d5c94bde861a7aefbe957a62f2119ee4421d2a03f297d0d1473d210e4c7a672efe5883a9a3f0bfedfe728ae82113090b74bb77c689cbf3a322f4de97607e42a41793eefafe6803f2f2fae237b3d2ae7b14cbf9e61c4ecfe999ee51b16bfc2fe66a61cf41adf8ff9a66cb6e6b8d949dbee7d12c688eefafc4967c1dfa12eec3dfed93ba6d8e5e614a83444776a5afe4a4768560efd2f157a157d1790b3eae9))))
(br 98
(br 217
(pk 8 31 0x39be88ec2efb34aa1b3c2aeecebadc929014586c86657c397cfc6b78f68302d4cf2caaf23d6fb473c45d5b7bc5712c8ed70b791392aa12242d5725e8d626b1ca56842fd02c6c5b2d770ba653b82f3a1d0ab5eb3a5478e79b90c36a7ab18ce4bdda9a38c6239497c320252f77d6741ab60d6b950af37aab16c6ceb49155e86c58f69c45bd7b8ab7426d7911e236f387ca58ec2860d8a948d0ad39569e5bdee2e8106af859854f9e2d9873da81834c30c5f85f243db28f3f4fa548be64105a59f6ad9e6eb521)
(br 169
(pk 0 0 0x0)
(br 85
(pk 6 14 0x679548b7f29013d0ba6478c30aa5badc9308673d541bc9353d24bdd760fd3335f4df5d92556be3ec851b)
(br 203
(pk 8 24 0xa80eba8b79264421f151e25e725e49fbba0833c91510a08b40cf13be10cd3273ade4b01ad4167fe65d976b4160310a9149e3171a910285b1de443296f7b34144227178bb3c52c6a180bc96a1f6b45ba9e4e94cfdb237b39dbf9becd19ab5c85e8b9cc6bf7762acea5897220b11c5fc14ae138356a45cc1bae53fa678bcd98ae3b333c067e825b6754184ed457179ca7e02bd182aadaea0dfc629b50bc9cb8ee8680c9f8d61bc9398580692138b792ed004158a5c46dd4f9e2cea58788596b926e3643610ae17ac9d7745d07cb7006a9e54fad1e4c7ce8bda32a9e46b393a990e5690857fa0296c42f7194ddf46b15ece8f62eb1daea4650f60b55324caa1ec35f61d10993461f7d1561824155014892217cc2f6a73178dbd)
(pk 8 26 0x4dd6d9531af926f965df7b80234657c0bdfc372e9c93292c842105558bfc5c216a493925452630c978cc53f4669a96bdaa7b7f2e223a474c0af710aac168b9ef327ecd11df47b059be6cd562f298cc9617813573ce816f767e6f82c6b92ee3c478c5dc9cf053f68167aac6e808ae35e9bceab178857717d24e60234d4778b8ef8e838cc1a3b828bf5c7d83d8acf11f4c2c6987f4b2d3bbbd86a9e2396c215f59d5335371b)))))
(pk 9 23 0x97174110aacab5380d4807cc63179854baa4326330a9911c6353e1ef3f9540c023e7256f5b00e9c52eeab3be2af70196d57cc025e0f6cac282255c9791a1571786e6022f2db34c23e2b94ef15dff8147b8d1a9308bca5e5f66297b8cf2468f1c4f0852613e459ace88367ca792321a19260a8e8da150ef9c0e952f05fdc59f18c66320b79aa1bffe7fbc40683922388583a5e768a7ce2114bc8a8afb6e0e9ced9194ab340d5264084c645f4f854cf93d70ae3c6dec54b7bd71087c0609ae0eb7ec6f41bb9eeb656b0849ff303413938a6eb4d4f9de4e69bb453165489cf5f282c516efa31c4edcd0f15b86260f8654885fe79614ef6b9a61d598454bcc2b7b63a0957498c5aaa613cabc2627be4a7b6e7ca09e25712c66a7d3f00fe403c7d27f8c9dd76a402adf25a30a776d30aa181d3b5))))))
(br 152
(br 126
(br 114
(br 160
(pk 7 22 0x136d46c93adfd36fb3c39b4be7cb0e58a65965310e390ade92cb4bd8ab0c11e8ae324e3917e6caf0abb8f454bc2a2e8c62b029dd766c294c921d32c5eeb19d117c6c62c3395fb7f66d1782e7a310eb21b2997f7660dbb97e6f1070ad02e9601ffe5817aba01afcae1d367ac68577caa2cdadfc17fb)
(pk 9 29 0x86b7b47e6f8b7b8277198d2f611069796f6420b8354f2745d19cd8664161d36ff175d43c73633a2511b3487b8fd7954c75ccd4958e72c5208838a2f7592969046bdc470298e4213b8ff621a75ecc5ae56105f7ef18e54cfb2b8f75bdeffdf0aa0a89da728abcf4be1b63928cc4ef598b9a2be921b3ec55f99f2788716ef71b814b62b97f9b0cfc3a4572c969d4366dbe2bddf6171b4e5c33e846e911578b716d6436cda752ecc9e5ffbc82534ed308a6be53b45bb7b4b7b9795a40dbf8ae6910bddef2da44575a371aa390f34aa388e5b14d0daf2bc655d2be3fc283483a436331eb08ccd5875129968563b9929c82f27f032b6df16f9b1d173bdef05c592f02eed691b8ae17e69a453568e635a8e915f8148e05c2bc885a9c48e2bad9a6a3afce4146c1b0cf5818a6191a963346a2ef55e43b23517c6f67c32663454b7b7a155be88f46c330b06f2b895686c06d2fb489c89ec505b53fa1c126cbc2f1be371c8617b98d108b76745605d680c17847a2c950d0de962116619f664c25e2c85fca018165b994ba258ac3215fee44210d01bfcea0b379cc6c1b5f2096714ee2b44fbb27))
(br 177
(br 120
(pk 7 26 0x865abb34892c7a633463df90e8bf9f069509d38ba01ed9245637bfc65b5314d67ca9cd5a61ad2ff15ab79c353235ab6754ed32f82c3a4a2a5b04ab3658afb4a36559686f3ca7610e92436619b7c884222b79dfe6a83dbd8b43635b3a1d02885e77caad9f158dea77f97c644d9f4f)
(pk 9 26 0x1cc69cce6771a3b42c5f534a0d8dc96aca79d41be6b88349b496f905aac3a2b3272da92c0a1d67c565f4105be4b89d46fc20bcc2b7a50cb5e68263d592df2fb17fcc68dc77cf8b61ed877e67d828dc0b32c525be59f433533136c73baacbc0a32c282337d82d6f7cb3f418644463f32a15356d86e9c53efb610cb5153c7cc6c8dd5a19b65e0be7956c543043b3a0b8a6a1e38af37cbd33ecf41d362f0e909565915134630e8c8bdf22acf5c97f0cdb72f31cdb885db0d9254f759aff8e6d43197837df88eeb698a6b414db78324bcd36fbdcd3e603199059f2a6e9b8d26c6ca7bddf68621ccb159be1b5fd388216318754e30b36616f950290cbc5d7a7d96442f919996db18c56490d9ac91018bc962d86c553e1abb332c91375f815f35637c4278d8339248ae1b01b658a5af97dffd13fcd46dc5d2853b873f254dd371a9cf5b14fb3c70c6a0ad33e69e0dc2c6842af8f4c8d4bc41192d7f86ddd5fa9e37a19e33ef1435df91fdc94f3b42e01bdd7e5af7a9e86c52dfa6720b05c9f999d0ad3bdda678c1763e793))
(br 174
(pk 0 0 0x0)
(br 186
(pk 8 31 0x1a86b515d4d9f53c55e9115a2e752fb6d4e2fe16251b02eac220fe1b02f9c4a5b8a7046a6636c4e838df8e5ecc71b34843a19930fcaf53d5dc77828b8a8d06d075b13a220d251967a1157aaf67ca66630ed798f7c71577ccb6146e6519178cc34d5e97e86270296c961bff19678dd64b138a6e286eaf63316e1b4330508a2e02ec89f992cb616bc6111c4bd87f1393b0ccb614bff52197b1499b6e79de305c6b850de78cf737a8cbfc4f62edb97e571386d07e4735a421513c2a4ef332dd60ffa5070571a368b77f80c9272134e298a53417f35b04fcc960a6283fb089dfe03274b74c3098cb2bfc855ef1d10cb82276996894436b0469e94e1af3fc8859ed200c98bcd30cd5fe117c85edf2e2f39b79ed92090e114d79)
(br 213
(pk 9 32 0x1a8bc193badebf1fc9637be5be3b46d13cf9eb0c92cee6e3b6441a5b9a6915fbe545b6ef71b94cf18a692f146ed4f59f0e8abc5b9654e11638cdfe34c6d17c8345e551731f3a37bd6185eb44326d8a354f2d639dd286dfe170bdfe2b2f9e4b5ea1b9921a8d3b8c92bd48e00dbe37b1c146db7f3c15a24ac77aa1d5836c53d7f98bf257886d4561a770280636117f905e58e15fe7ce2fc5e3464aaf7b8af3bb09259d159d47b5d815b2f530eff05cbeab3d139e40da28bb3dfe273dc721133e4415feeb7f7f81897df488ed7902833ba7915c96d3eb0a2790ddb7eb25afc4ed3c5057a24262bc629a0680e8a0927f4a278cdfe793af1749a64a171e40be2f9c1b02e079e0a6e29964e8e221375e3139fe17678ded218ad5e421e88d0d344f20b8d7fb3c4ca60d2179c5d2f0bd17f58785)
(pk 8 30 0xd202a5e61d366c189ef76992cbe2a8b8dc6f7c8858a432531415a837828561b6c56eb17d10d336eeb2f98e64427731e0be43a3f8d053706b643691ab66170bce78e2af16e1d48815ef19b3fd41fefdeeb7a3f258b70fecda0c9273e5c18849d02834966a734e8874c1ff6425ddeb13c4a82dd63adef141bc7f62edb8a69e312c4b5fee9a30daaba29ac5d251178f1bde949629a17e919854e2732b00de4bff5866e815d79e6905e5fe6cfa2e2b153b99e0a0bdd10847c70ebe44f19b146e8fec55e57b9ecd5662e98ae4e9ef27b640a333b8537ae8bd4a2ea6ee0d4c26de92d8f8ab62d8bc09d2eeaecc3a34e6f442dfdfe6c89dd4c2e78946c2ebf98713))))))
(br 154
(br 136
(pk 7 32 0xdde661d6b089da532582efb153dd30da21e77d46694c2cfb2a6e3353f37e49a861cdffc0683f9a5327b9b8aa450c633ba9c9d0d82ff615b586e219bb5e7ea793a1bdf87968511da6dfcefbc6eb06d7bb4dc83a7cb346333961c0bfa9a637393c693f94d6bbca3dff5126da9d69461e3f087e6759d7cf66a8340dfb0f6c917e632ab75bfd843ae4bd4d46f21)
(br 166
(pk 8 23 0x6fe5e3dade4e81d2dc8fed66efb3fcb24a6cd49e4e9071410f8a369cd579c1983528af79d9a359965360cdf9202f1496886e178da8fda6c186d8749c91f0f63f9bf8c9870fe5a278b71436a3f60f999a72aafbff12a88d6ab198647db61b30a4f2dfa8379bb449d25c12ae98bd56f3b99ea3c87be61d54b64e8c9c8560e1112cdb3e69a4ad6278b71ac3fbd41b85fe2179de4d339273dfd9)
(pk 8 31 0x2083a4ea3d8341cf2c730eb677b65a4170f954abee4e969e33d9c16c82e1f5b3e5b06d223aae9de1e5af5c839a65837099a3f9a5557f337740854ed9199b883d8f05f4745c917aaa9857ce6c9447c5baed561b482dd3c8acd18caad443d4f996f51786d1e3cd503f08f29241f3b904136e72ce98748c3554d05d6f41c5bf6f70dd6ca9a7d5b2bf194a7d96b4d1e6a2390ea8df8a2d0da4a570be2ab4568bb6cd436b7b65df7bc1b15768e4fbbf2f1bc72aa4277c8e1096865577e0c8d2f209bd6f860be19574c2e10e08f82efb6cff8efafc5f6b2fcb7ed6c41c3f0fd79904d95b05b3782f72588e9b63b08da8fd072ae28f74bce108f8aab67b330e2dc3fbbeb58d693f9fe5bce2d8fb9b1d57457275b2e4e6fb43559e8bdea1b0eb0e9b063d57d1dd32cf24f)))
(br 114
(br 116
(pk 5 12 0x8f353bb535f282d859f45c7da53adf8bc42f9)
(br 119
(pk 7 19 0x3bd3d137aec9621d9d05929cefce656dfdfe5f638bc64f6822bf5b0190dde3a9b2226f11fc315deed33afcaf93980d8af956ddf7a41ee1be57c89bec5bb4c86b66dc031876c9bfac53ddf37afda62debf5aeaee08eb4ef2f10d7eea1616e5feba192a17ad03f2b1b70a89cde9634751b)
(pk 9 29 0x65731505c5ab62dc37ef85ec6a59254f39a0fb86eea1b9d6f4d54f11e1834572fea7925cc5b96c059b93079bc1ede8be34d58e6301429fcd0dd49f93c9cf194c9fb9df290ed6d20bf9b1dc85aca61d757b8da82d33339be8df2875a5b89043c4213f142730e96f91cda7fc56c8de4b3b4b23330ebb355d06d2feea739cadbeefc5df3078ea57e11c9d47501dfb4df6eba70f9b5a0cdb5357662f39157d8740b315645bf59dc8318a9472563c20f3018aefb39bf7c8bceaeb1b1df7df36bbac7bf2867d196dccba7ba492cb58e6bd78a6f39d1fb3ec26527496fb37113c5bf963b0a5a1d2fc6dae0f174f415c93ac065ae6341afb0e8b609bebb7bd857ee4a6dae0f06e99082feb613dcec905d7f248d5d47e7bdac1bdcb9cf90da8fdb3a473e9bec378e84f15c9cd277134fc36bbeb5bdcf1beda67389dca2d9cbe5759f7044e01fc8e671a7854701ad8654d70e4f18ae267ae85370b3dcdb9ae43837a19bdf8074f0deee1b00da8065d248141bccbfa70ba1e75874e707afceb8695d41a110db8230c5472a155b0783afa37a0d2b351cc6e61b5f97d1)))
(br 98
(br 166
(pk 8 24 0x1a472afe0dbbc0c9661cc53cb9724ee6d86cdc03d70c9a7997cee23ad39e68f46e6a1a8b9dca0dc93ba2e4bef951eae532978e57ab4c8871068195c1bd3010f9e854d851a86d37ab161b15221b5b2a796b4def669de23ade25950a9b88767a0e9a21a4df34e7df3bf0614dcab61c45545830a65e35a71e393658b36dfc4d90e61dca5b6792d4f1b9cfd4cb478282f194dc7f15394b27bcff2c0cf2bf96bca5fc72828ff2ce8d22ce9ddae0525a742d17b3a1fe298ab603783433b77fd306b6d87fb)
(br 136
(pk 7 27 0x36ad53cdf45ced1dcde7a0ba1f32fdabdda6a76baac341a6a54ce9b6ee55dc39e1582735f02f63f8d0da82a63583cd1a835d98bd93616b8cd4e8b9e990ee0a6af769a9dae825f150d612bc2a3a6e9cccc554ea237fa821ee83d3244e379e8d61626a7e897c64dc9f97e78d043c5feecdaadae1d2d8d6f51b)
(pk 9 29 0x22fccdb261d9e382e7d98c7277e3532d3ccca6913f81a4f0a03db6989cf427f14e1899961b0b4c93c82bf9b6c3665b4a3cf2a21e55d3c78ae40a63fb485b94313a6cf2c521cfd7f39b9618e1bcc43a1a9f9c195479a99e86cf24180b726b187131ad85a44197f3d984fe9b3974f8355301b831c58ef76da9f9c4c1753e0d9ac1bfecf9fd8547058e8359e44ce6f199616c21dadb8bd8e534ca65f193dbf5bd80b170a8c83f1a48dbc1b0d5bcf41e23994c3b49c798060b45c6f0c650ddb610e9e608f39b2570578cda465eba669c121d3e26fc3ee850a863789eeb1d4f9874f27b0bd8302983374b10c99a9da3d192d05a7f390e76eecc87175584cde1b05b8c1affda89f663b33529b922ba6ef8c97e063895603860dfa82c430377c87ea052fed8bf86e6057ac5c86f537eee78d48feecc53e63d19a7041b5a60be9fcf4bb3f50abd4bf8e8a784fb0ff835b)))
(br 133
(pk 9 29 0x431547085abbcdb219d117bc51ddda7ca99ea349673eb15e638782c61e099686e4dd9b03f6cb146e3585cebfb0db7abae5ef1efe7ba39d925a446e0f2d7f60bb14e70ccf513915ce7d66bff9a33c0c5e43efbd5220bb14a6ef07395dc93c2eb3ca140603c65c38853fe0996333d72174a2e54c53bd4e99d778a72745c0a532f8dcef41cf9176cc3a6b3f29c03e67697c6caad4faceb778a6056289ced11cef27bfd9402f77eeb1d9aa30f3ce715c172744ed928b6dd1e2bb90673fec6b6286e14860bb344f39d854ea2d910a053efaf5c729109e6517539e84385bbe658af07b355682059bb0a0182f3cbeb59a4eb36be575965bfade27a45440a0871b764a141722f4f7bc6e4b366c28035abf87fe55b53bc031a430a3df82efb13db2cea9cca70e532f8c8681447e494e05d775)
(pk 9 27 0xc01bb5a67396e7e4b7c9ff0c7a752f7040d75c287a6bccb6b883c3e737b93ad925be41e23b14e7cd20b2b5c9102c037566c313c1aa75ae63ad5b067711c1aa796f37d30d2a031ac43844e707b9a9f32d833b83765226f3986eff861a337ca9e76b5cb5a677bf2ac6f05219f67dc31a3c507cfdb2346e720b64b41ec19ced302b9bd1ad6e88f945e1925833d158babf07815feef0a89ee6238b6f18f1b2855cec28549c2ba61c55740c5ecb4f4960a05b9fe1c7705815febf07887d5e0da057fba8f1d3e00c6be5962d25afdfe0b7c814aee41a31173996bf8f179e46151698d32996c51925a44be0b63944cc721bce4ef458eceb4c643256431d1c9e532c78f093cc713b4da39dcb63c61f0e9b1f03fa8f368c0d7232ef0644ffae1bc5725b4cef35fa82a21c3221fd4a3f634a30706f247d85bd5c92f8c8f8c633538379bbd179f6776a1acf5ccea2bd766c21f19b06cdff0a9ffae3a61cf23d83a858baf962815ea493bd141c2834cb77a3ccd7c86994cde632059b9879beb0ab8b8ddcd1e2a7700bcdfe2aeb3bcdef5a22fdea31d1cf9ea32cde3e513b9c583cf))))))
(br 164
(br 126
(br 173
(pk 7 24 0x4a5fdddfef971504221b46a64b7b3c7f3768377c0d96bb8c97eda0d9ece654e6f44ae66a735906dbe5e2d6295e7bc946e823bdd8baff7a8ad075061d3d088ca9374cb2534679148da2da0cdf6fe0dba45583167be13eda33d6948ff84f76297cf21b4a437571857a214b64cd3558a9de2409ef569d4e5448482cdfb)
(br 103
(pk 8 27 0x6688536373dccafd0c0de456bb0f6df32d5621991b858a57cb69507c64bc7793c61539d1875b444262b3bd3a3ec6c106ad96f25149377b2d0b6a57c5256296f98a1f2f151e48576e425c221058ac4f9821c4bcd8a3d9e4a57f67c6e26d482ab731ec6c821ecf2b4b666b4d3a2a6fff9040bde708ae68dba72942742cef1f049581761a2ca58af2e61abb23f8230bc9ec36b06fbb7b3fa40580333df1a0e9858fc172d8ac1b58705e51c6fbb0c8252f7ff20936a57c822fe16593641338a2fade1ec6f320984371bbae8508f9cbb15874753d99672f38af21c7b9ed9bf65bdb0af3948ba2bcd19bb9d4b540305ac52bce086d1bbec391f4d8f61b58311290ab7c83fe13eac21c16341d0f90904e556cb07c9be852f3fc9d1)
(pk 9 27 0x21d2bf2a2dc631b88e2b05b6c065b1788225f6032d82c5fdb1b8871b543eb68262c0b0ddcb865f84bbc31b3eac1a5277bbe1fc42ab67455fe5f88eaba522115dbaab9d1b14be0bbdeefbdf480d6d5fc23b4c368b3a35db906b6c2456f78dcb8bdc4f99ebec539cd17e1d11cbe618b5382db62bd264295f699cbbd97f4591786b6888431a558b366a22a22c682d7edb67ddc4bdf7a4062dd6db7898cd1b1c9329837cc7b3a84bed55b62a2f2a86d295597fea69f35b43d818bd9f151da6e11cef1ef48d0690845dcb18c5e778f8dc368847b5506d20e545bbdc3f8e6da370b72150613f545d5610a778f8d20eabb6669cbc83242b68dd4e45fd406dd2f9852a839873c8f6261b5545f9e435b33ffc432a2f7fd10cb9b3e9b1b9de211580cbe8245ffcddab5394d55454e1070f4e731b7e16fed0d8c6db14bbc560da273679783fb3f0a7369e28556cdbff18a5e1a5ff3854c51a7b12bb8fd83690dd832a2262b6f15eb69e55700d8779ca2421331bfc5e12397521ad8f600f9ed8e5fd946a88ad)))
(br 136
(br 117
(pk 7 20 0xf8a86b345689dcd424b412be050482cac138519674997f6baecfb39c24d42bc6af2a19df27834025918c569e6a432b090a8f7ece728e33e1f7cbe7aedee82499baf51b82e593d54e6a775de9bdf0a151b97e4f3502b3425165955deeb5c7f547dd5510f8d8033673836882cb79cf0c87f6773506c58ee360b9ca9)
(br 173
(pk 7 24 0x9f83c1b0365ba2e238a892d8dc2dc1b54aec6e77dfbb8bdf9968aef9464541f8ad4f7b89e778b6f5cbdd1eb9c2deda03c5b4adfefdc9d096d1c9311c6e4e8fe0b7ddef944841b29fb06c07d44fc14c57df964d5df7f8c96fba2b7bd57e66fbce1b46efb3ddb)
(pk 9 27 0x3da3229ff0a695a2e31b6c420a4c6361b5f6028b8abbe322168e3706fd4291bff1de9c162d77dffb6be69bfc8bf56d80d29a0276b07a6becdadfd0c4777d7f01bfbaa524a1281aeea57d44bb0d2a5dfa8e694c834379f0657ca6976fbdb5a6ed39aa1df8d35a38b3dfe125b06d6453416a7f70ee5f2eca6fcb6fab6c5442b431fda1a9ede15421155f876889e8265adac28d1983c25b65529a3dad5387cd44409e6fb05b3c4aa412712605c1a8fd8541d9e739ce888473a50c9ea355602724a2b525ac7c45d55eea37e1e0e94ca6865565f1ba180f6c862786c15a05e9f0a89696ce7ff2f868cc7397fba0bcd8873fc7c277fc473567436dd28d50d05c16fe0682ea810be5a06a21e16892e9fe1ef09b9c8dfc0f6d830994becdf393560cc89d0b46b3a12a4e75b4045786c03d7617335514a027eeab99a341d832a25357360c37a242556eb9907be5342781666c37251b5807a6211cd694d05d8317f6ede7bb99482a83ee94ffa225210af29ac1bedb6bfbd)))
(br 116
(pk 8 29 0x11e3b897b89eff7aa2db6250791f56377f84a2c65e717747988569eb4f9da2d0ab4b0e3c2577171caf9448f26b62f1763ed319b5c1e122147bfc371087e88a8bf92539456e7cd345848ef45171c91fff39ed8bcc621ee8482d2f0f6902e18c6a7adeff45d4e03db1313d05eb5416d7e32ff17b489e6e26fb5f776c3fada2167c5556ab89b4c1476b086d05bdb3ceeaaea7bf694330908944bfc8f2a09ab1edae538d62119d117985ae86cfaae0ad6d43d6fc6e211c463192d9da2ef4c3698741c6e2e8854f3b4b68b89d1435a5f3fdaef5121deedae868bd594e8bc79fed45a0aa42fada7efb13cd9bdced11c25efdd47b5d05c5f52c1ba14a2438dc060ffa852959f24ebe9a2ce652cf89f9d329cc2dfe256a2f1b)
(br 111
(br 171
(pk 7 23 0x6c32f518c06bf1a7a2adb199a8eec23e292b01129797e5b443bd3f75ea32dfd835bddf5fa2e2f69bdcbe527a1b4a0a2d02930a694c791ef5094109a3d4a88ac775f8d9ce6a2ddb169ef7e2f0530aed4435ed50dd4a0a8b7b849a97f45360b1acbe8b9e86894abd42dcc8d19309889160470fffc9)
(pk 9 30 0x1b61a061c9dbdd1bd8f46d5ac7adc4cd29a7bd5c9fe287f0a69ac29aa459277e028d9b6177a8477262c29a4583f94d53ea23e839b898747eab8640a7aafc7f5269fea9473e14878da27e94369fe5376c5152abb9c4a8b0aebaaa0339c87148a67e29bba00636fc1fa9c98f48568273f0854acd55df8a388e3405cf9043f09897359f6ebd1ed1357478d1a6d1f4e1901a3da8257eb23b49fddb7cd36f0582e0910bfe2cbf12ad726100c9fabe50ee39d6f0d5f5af94b28b392afd4df3d40c55fa80e897e64f50b0cb5520b52df89448947b11ccabe7a091acf82c063611ce707b341fc4a4f0786d5b73a367df28d60fc4e0c0f22d5645bd7ca0b178f82b068857e7cc23686cbe191d988705bfd9f0f8af7aa914ca63d8327fba53414d79c5442a27da57b89eb406394141b4a4478b28d5c1704f1b5ba054786ce8c1e4fffb310e52243ddd14d03c4fca0e80637d45fad0d7ab9c030db5aba63d0693d05ef6680c7aa42b1e513dfb23c9897923d1e94d9a21557845347b0bb44b7fb4239eb3f808cbfc1fce9522e42517a887922f0337e542140d562f1a298f0f5a307b34228f51552affedad20b75eafb7bca47bc93924c4a06019585c3))
(br 194
(pk 6 19 0x215d085c30782e6e94d1c97ad62b83af2358cc3f81e3eab47becd455c314d3ec86a61d3b8149ed3fa3ce4ee82e2ba509)
(pk 9 28 0x5f1b15a2ece97eee2e8521b7adfddf5fa19b807fc4a4cff7900da6df3517e34f20f7b4df3532551b93a9b14d27ffe5a4da6fd10c8b4957c37ea17ef7fc06326f97eec29a262fa50fa89cbbe860b01355d994a98341fca602a2efb15cb923512dd2ffedfe68c1a3a5fb5d1472e2239649d5bdc906897fe982c29a27a6ce405458316d29f6d457097ece536f9775e87a0797b095487ce3587f393093c661f3c8c80957fc1bea55a226d17aac2c1b34e4661f3547888f5251aa616d17a857a9b141ec1bfc169b092608e347cfe6e2fb5169a0e3aa6c5efc684f3ece8bc3e7a3d0f7f8cd0fbd68c2d1bea2d89e4c3184697c29a1cb15f61234dda35483b0bae55ff017a0df51e998535a83c4a3e09798228b156479144a8e9b257dd505c3e5360dea6be761a3c864c9b6a47d5946ec5abe134e5554690e3cca0b3bb5c659d3510bfc5eab019c917aac17a6ef605dbca2438f109713bdfe777abbd8b73b5c8ac6304d3a2db61b014d826fe3602ff7253a8f5bd6d7d7692099c87c63299ba36c236e0b560d6c5777c2459b6aae212905))))))
(br 170
(br 133
(pk 9 31 0x1cce6047bf2f7cc851ac4a571cd3c1e2d3d538bd172fb873bc866e05e14999aea2d3aeb8eadf16a46c673178cb4ac6111b8d1ba6f8179eb1a57fb28752c6df15fbab66ebd492ab92d8e0ad20b09b1cbc222b18cbb6a1d70899945c170da9cf51a2d392db481f31eba427c9861797c0a37b0f392266ea65f8bcf46e03128dcbe8f3d5b16d684f5d9a75fb31df6c22f3bf9c6e9d43694c275695117f510893cee0513f0fe23a5018682e5a7ab613d8f999bfe58e3c74cd3993f8f724e96ccf652f9e9ded7b58b44ee4b49cc15ae77ce4c367ccac5f53cf9e02b53edcd0caf1d4be1a4ad25ad70299422f5fe16b3c0ad75327ec28f6d2d71bb1774229b79c4f3d2fbecbc722717b4a45ca79e1af3e399ea715e1ad72f8ddf64ca7c95e76b83cbe3a82b4bfc5e7a263b545a074dcb5e90d30a8faa3cb595e2988c36c955d417163535ad55ae9f95c0fcf01e1a7332cf430aecf1106afa990cddfee4b5817ff0d5b3bf8a48ad673bcacf6cbbd97c3234e544572627e1977fae5332aac565b7ac313e050c98cd2b59681887e7cf00c1e5b1eff9346ba89b9c4432f6a09f5c06a0c22a2139bbafdfd)
(br 119
(br 118
(pk 8 21 0x314a65f7b9dc9d721874cd3d945c4c6ffa55afad1a329dc8ee6fe632b99586425e9fd1a67a9c4f449135d69be532fade9b67a7f63068c936a6cd188be1c7250105aac06b19a73e186f435d86fe61bedeb67d73050abb1b29637461fd9d37d766b7b5588303f4b62c7aeabff2f82c3a839a6943de94d868d836730163e7cc73baf8bf566397ffc2b3267405458e4aff19a72440ff23b24eb4d6b0df4e13f7cef82e128b3e030c5f559a64eb7814b68ba8b0b98cdd83f9575ee4ed33dc3f8b75)
(pk 9 28 0x1df7d8eec3cc723f9cc375b4a04e6f2a920af20c256b9bf9227198639f94c34f8d488419061d7da9f32c4c27f639e544946bfd9d05c5cf769c5834ac55c2e4d3895a31ac271549e6f09db345b640bb596b5b06ee80cfb159dd850af5d072ac5d9d197fad63aadd4e6750a93169948bfc56655f376c61262eecbb7db146c13ca294deb182869c3173ab3a2f3baadc967cbea71955cf0beab43397331cacde58c69f7a41d32348d62bed2275731ed632db3a838ad0c1a654d4e08749d08c8dddf6996c4a3273a755b1c5f0c031bdeec72daac5e3421658342e0295f84559ffcda62bc32345f862c51109bf843235f6d4717eaeb076b28bfc3aefb145ed72dafcdf7ddd9ae41cdf5f1b2c62dfb06c7555c42c52af631d9ad178a996322d1afb532d8aa4a050d5a5b0d9341875d4494349e2ba99bc53865da9f27069296d6373191ac56050db1c740fd))
(br 112
(br 118
(pk 6 24 0x321035a274d83da6079ed172575613462e89a9c03ab085a8b5d0a4a02f40fe2737b78f5c90500d6c9b7da7e021dff69014d438c5e78118b3bf3)
(pk 9 28 0x372a888d6d182c341e73770fb4ed1a2e1a0b12dd98d67732c9ed77ca0253b085a56aaac1aee1b2efe9637d73459789714e6c216558ab0e7c734afa1e150d8e5aac61bfebbec5051f6efecc2bb5b348439586308b469517a2cee210596c2b3613f1c1ad5ae2206d545c366bc953bf0d1592c367aab2f683996c7551c3f9572f58c1ff069b2aad853fa02770f1ac16dd396d61df5301aecc6b32d3a6c828dd630ad5c1e1fcbb2106a9c366583487e89cf5d46f8affc650d63a9d3602e19529d0c658d2abd174ab90b1c8b43e7f4d3010f184949c5395fad7751f4bcfa556c55e68b109cdd44a35dc1ae686a74d83d9f47814f44e02ab8af633e83d4e55e69b1ace85753b82ed658c6b5521cfb43613d730aea77d16c388eb3e1d7e37a746d56394e3fba145d6b88856752db353f6af32d852edaec28fc3f08ff8e9ccd51683a186c5e0b559871d4e250f39dbc8be4ad63471e21dfe11cf0b60d08b15f6b4a8e44f6ea9cde35056121d5917e48ac1e3ecd1a9ce4ab34a70235928ac1e153bd5a2c72d343037de6727fc65bd1cb3e867a163ed6a9cbdaac038f02e793))
(br 98
(br 217
(pk 8 25 0xdd0669e5345b35b2910313ca5cc8b0b00eedc933abe45a9e6e95751d42b7e27be97c693241a5aef87f45b3cd41fc0dcbefdc4b1bcce950563df5aad8551e75771a4ee913d0ac7ee8b745be94d8c329512feb3cd4378a46ba9cddcbfb190834af2554e45716e754889e791954bea2c4dd0a351eba993939e3d25d58f4de2d8debe1516e2bb3ca4ea16351bddcdc370ddc95b1b14f554f24a1aad84423d8b6f20f0b5954efa5fb1beca68f14da843c9730d8981)
(pk 9 23 0xf5205c322eb65c5574173bdb20f7f57f0a7e83f5cfa4f3366caba278dcaf149309bee12ecd84a8d2d4bdadec9d05dc955d7d86c217246a9823a2fccf51ea703c6ce6a44ccb1d0f61b3946e5c5360f2962db9f47f12cd6adb8961715132b9f6d90ae91337842139b97f34f98a99629326acf13dd425cfdb2d25fc5a3b63733531bbd8b73954e7906f3ca77532b08d63c2f2fbd074c86aee7a5f5382e2e69a2e6e1a9cc7953e9171a8f1cb1b3ee298a5b85be78989e1bb163f06dd41ba704f9ffda5857374b76ba394ea3f629f49c1a3a27a7f29e58c4e3c5bb3c1bcc03fa91669ba4f299bbf6d277117f2619ae6be7963fa69e68aaa8af7309ddd751cdc9690d8eb3c9e1506e4406fa47e3fa9875b7b94cf266289d544f277ecd31502a446345d1ea78eaf54e570999ea4576eb91c813cae9dd37da5ad0aaab3c73a3a44a63de662dd8356c151bc32d8994a9d9e6a1be486a420a02a3d24d1dcc632986af8c2542c2796c086e6aee60c86a652ef07405527a210dc6d9eea6fbf))
(pk 7 25 0x54f4d9b749d16e0335697f809d5b216ff2957be21628b47f0ebcc6f7ca1fc6b1095cd71b0af8e550f3cac655869dd8e536b8f5ae865319751a358c6c1b547ab6554b6931ca66f92d84355405770b4699e6168d7faac2bcfdf2b4ee8ab75378644e751ecd6c09a69145cab865b1bda81e4d48e763336ad841e659a8bc92d227628d6c7138f)))))
(br 179
(br 126
(br 114
(br 107
(pk 7 22 0x3ac176c8c994a60583567becfb1cd31b28534f32fd682d72f749d77c845bf421c227448d4e5c58364a6a6fa4fe6297fce0ddd98d4c98a6bf4bdb0c89df6da2c74251a6ee3877ec45c7efad305cc3b6c43874342ba4151ab4c3445ff3ec786430d2fcc2f5f4c8650c54f5a8be5d53c1aa6f3a2cceed86d44ff0bf9)
(pk 9 31 0x277cbacb482bda6ded7589d4eddf920f319afb32dbd08fb35ddbd8748241f91ba195ef4f699b7fc6eb6c59f252be3daf4825661cea5f3309d0ec3279b26acb02c8fe1e90d4c90b1f08d73e3d05be5d6ee272cd11c171b89f691c54e5a5fdb628a769e38dc6429c78b134b661db353d0c9dbf263a9ca86f613323f69629878634991dfa7dfb253ecfaa5cc6c15b1d76e627be8cda64e863284e6e2fedb2d8dc5eca9da29f909458cb4f040be932df5e8547692fc854f6d8dd694f9baea52be1e85b99bf847cc14902b05b24edfcbe5b43f508717e084fa40bd37c96d0cdb8cfe93ab4cdd37432dbe47f2d6f2d3b4ee2f467f870a61befe2b2c8849243f582b0aedb97de92516bb75db4c529f1d1d442e636e3cb76314f63363a838b085a70855f32c8b5b148f5d5be490f6195854ea472fda865b0c35d85991a1361af443885d6165a36e13e3b9845845d248e5bec5d6124e97d02905a8d482f7175e814b43d82ca1acdb49ef05edbb20e17d0df8e4362be4e8df69c37a486f249d6345d02d3ca85b0b0d1b99d1))
(br 177
(pk 8 22 0x1226c84edfc27d91fdda0ff4f2745a3b5e9099fdb364decd22383fa762c91379ee197b04b46f0da9e7d08e2742db755d2feefc86e3a1396746f4b42e6d84f223782e591bafd4fef8340b87f1f20fcbe8ddf0bb0ad3f93b8479bca83b74a6a24893af98fc61f9273dc9869fd6af68b691093a3882fb23d69dfdc9b637a44145bddbf6248e44f9f7f97c6f6efb093a6cb7f396166ff6f3be7b3a17dba833baff2d084ddb6e6ea47ecdda78c39b43772cd3ffd88749a5f6158fe72cd9f936fbe155934d11a11fa774b9eb19613fa659c5)
(br 174
(pk 0 0 0x0)
(br 186
(pk 9 24 0x3f8f9a7fc23d619046c7e6ba71069bd8cdadc5fe58f24389d371838f675741ff3c3cbfcbc506a89e54923b234feaba37b293fcb3cb67497c4cbd8cb5fb17e4c265137c97b316894b9bd1d1bb749a565df2f62797d7ed90909fba629bd9d7f25fdb46edb8526f3665c5bfa0965575b23d7c94995cca62162edb83245ee9f759ecd7f2de5bc7f2709f0503596537d02f4814bfb7f07c4e9130efbf2827d964c1b6f17113ed33a3179870284fdbdbfbacbfb4d3e0d13a8ade9169ee26952571b6e051fc38f7c8bd3ee55b984ee9064afcb42af2bfcf227b747f3e844e29d90677ff26c9336ddae9716c8af658347a378697f6ce93e68908a2269d13b64c397ba7c575a19bfdb2dfc79cca51c4cf6fe439bf8fe5a611393aef8deb7b3f4f4313a158683e90b8f73d1fc4f84f89f6cea379b2d27117c6c27b644e2bad07f1bdee5acf059080b8fc3349ebe8846f0589c32172d9ce18d03e82597cacdab78fe7ac205096a7f22d7b2d138b4285d0cff2d49a4a60e068e2124eec84f2b969f2c4fba6929c5c7)
(br 78
(pk 9 25 0xc500b3679d2875847cbeb728af1d093c1926c9da5736ddb3bf89d0b84462fbc4ac2cf82db61b742b3f80b44a4056a19e782e1d22fdc7f086ae9ef6cf484a5b7ca1bad87757b1bae59da523f8d63b60e3b5fe5a3f58f48377f0857c5b8a29f4ede108aef769b6cbf9656f2d093b5b24f116a445df11fb744f67e15e562c31689ed93501715f426989eb197c42866e82ba3317e51aa08aed93a33e36fe11f9010e374978d4cbbe0d658af33d298bf4be0d1b07d49b221c85f3d67ca1a44477bb4cb584d955db7b15f282e4a9d3140ad221291b3a4a5459f0da08d7c9bfaf67b7785d95379a42c320aef8ddb68632fe44a4e89e8fc575f85c4de6ee293ad902f6c7477e3960a45b6d9fcf23f6cdbf485c5d62f7b93ad9d23228e7465befc0bdb33e0af966c3702fad7b377e47f31c332a5a4a15990d8207c0b29d6a2c87b63fe91136c0ab60c8d6daf8f6628e5a170bc21d9f13b8504686c72f156f7ca10e7844c72f87d4bbe2d7b5ef4890c2522c52d2f1bcbe1beb33cd243b75bfb3ed9bf06ed9d7f2351782bbc3f)
(br 69
(pk 9 26 0x1a4cda5fbddb269ae2cdba47f07fef8336b9f07f2910888175f17cd3ba3412bde3fe9b7be4fad2db7ca3fc53e4c586b1a9e116cc50a0a07f0b9cad97ca7437b1507699da597c93ad97ca4f0bdbd7b82f6d314d33225ddeb2ec7c85c2fc59b517a97e341d3d9370dd6d5e114102828e7f85eed63a7cdd415ec91d31cbeeb602fa6dd5fa089e75835ee298a0a1781b6fc221ca4be0b15cd99674bc84f09e4eb5792b958e3b35bdb22bb3e1bc712f9b31db4f1477fb6522bf029717b96749f2dd67d7b09e2fc51238bd65bf4cbb36e8aff28e8c45ba3d2f955749d6cb3aff0b84f69fc52b2f905da6f73e4bc36164e250dc54661106d19b294153bfc6a643dff0d0f97c65538e178afe8f73e514da17a4837d4a27df5379362fce83e33208d1b049ea6f2105688f721c6a9c365f7abfc76a90870dd333e561bc86ec343af54fa4fef3b099607cbfa15ea83be8366dc66a73157df2cebfc2b042f111a90811c2ff19522905793ac3ea21b5bdb79eef)
(pk 8 23 0x14ff81a2fbb1e94b2b3a397fe2e8a4984fd41a922f6493a12a328890e0dab068f2652d69297fbd4652b21c7b56279a4449d86268bb7685236de1d7d7b84b6484084f6ed5744360df579c2b3aeed485356227a8bde7350bc6b29ea4f3e3de43843b7f915fbdc24be05277be07d48c97c5eeb1332de710e78823c93d9e1f1cbbf8177419232cad6d1c492cf15357287c36dffdc4ec88b73688e66deb09fb232c4f145232f50dbfcf3366e87eecff7b8cc34439ff8ad9a22d0d0bfc9abc6521629245464665f2f6f3b744c67a59f17aed4ef3b150732d444c36c7293657b7aa0836be342b95e2f6d9b6827eeb658aa3f27b)))))))
(br 98
(br 133
(pk 7 23 0x878798866dce58d53e21c1e266ea1e7b140aef89cf5f602ad84e3cd345b1a1b5f3be570d3b7754f3bd9af78b6477d6789de720bd714b50cd93737f2f33cc9b20fe7b7461cecdbc1fd8a1acf6ce9eb33cb603ba68bcec5eb0a3930d0e59aa0fac7a35ea735b827586c3e5ed854e0ba99225e5f0b20afcc2650c32b483f9c86aaf47a1e377ad8ef383d24e60a555f75)
(br 175
(pk 8 18 0x14ef66db6db7759b41504049e134e82a263fad9fa3c07f21f9e956ddf6693d23c8713c51ceb0c3b34101677e8e4ae0f97dcd48533f77c427c64ea3c4e86cda6eeff632aa0ed33bdea2158d9b44eb6f587deec109d8702968e5bece85a7a49bb19bad913d795f4577db4df9a4fb396f6189b30f0554ea865afa13e80bae04d233011d6fc33747cc052fd689d9b56d697d15df648c39f9ecfb1857f98873529cabbef534d8621cf)
(br 119
(pk 7 22 0xb68cbd6b6e17b451c71059862d6f1388e73367adf4ea3d9bd632d8d06f0deb1c16982eb69d46af9d655c1e8517ceb1a3609af8db94843f582eb686c2f8b0abae1985e596cdc5a645bc9e5fc17136e82dccb604a71deb47b178c8dd9fd7f76149be0b69d3a1b980898c8dc5f2228505)
(br 217
(pk 9 34 0x1cd766f8be510d6bb297c3bcb171d748b76b3f8ca4d00d8c8b751bfdf1e9bc2cbe1ead4f0df5b1b0416f8d82c3a26fb3f1adaeb47afa48f73a02dea887da8e333fe5bfa1134ed48be86da4a7cdae5aa7df0e1a1bd23df3990a6ba4aacc677cf6187b2d9e5148f21377d0d3f0d3f19d4b4793cacaf53e1c1a4d02e9e8f1b3d6b62dfd674366e22ea94b4d66969e4df1e98df51ee6023ca492e86f0dc6f3cfa0de35250ccb4e6a55479f655eb31d463ca3856321c37a797c0593ce82fe43bd7928fd034fb7a4397d4fe60d0c28d79c5daa32d17a0d263d6a73c22f666ab076edf4f30441f141e5a55860bbe9d6572ac147817f7a4eb7dbce266f8f6a2376105b997f3ca875aca2c1b05ee9f9becd7a021f1e7e97c7529baf09d65b6137c1e3ad3c89d652b5e721a48bfcc9f96d55a8b71e539ae78f71bae64c2411a6599464192d79d7634ca0d21d87ac6575558f4ca63194f799179e22f087be679c6aaaaccad418c34d487c7168eb5a8f013abdd721)
(pk 9 24 0x3621068850ccaf5f59e13c237c379a9cd46ab1b98c621c37865e69b0d3cd94327466c2874d5844d4e5353ca891020a0d86a4804563cdd3162c5734d3d7321539a9cc3dfd2f063e66b9e0ec78d414d74779bd241a82541ae6a45a76a7e4efd85e2ae6330747d160b53efb0f49cc3d02332486b0a5314d9ba475aa1601053534b99780594eb0596e78632f67a3d6510a9d854f8f4699ed608f505851b77d90c2cb26519a9e2653e12f2b567951e8090cdc92b62abd2d2082884540f1d614c39eb19cd63522d26a789e7e75ac71ee50d2f6aae60b4fc1feda8f2db90e86f5b49a3f09e577d8fb7a1b739116fbe2cb9641397d18ae0dec89d1ea7b5d6910968dea713d8bba2d099bf3c0fea5a453c9ddd695b4a65fd0779c68de7825bc50e6aeb494d6d37b074bcbba4f77df44247f1f632445b47f1e6e9386fd27ad45227e72d6ada42aa9aa44f7f7d9a296cb92aea9810ad2cb961b13eeba8640d10a948a8aab9bd08465f59f1e0d53375069c76a491e7a4c5069f9cb5da69ecde8584def6a17f7ac21fd225318df5ccbc5ae6174e642797a5b56c5b9e5b6a93c7a7327568dc6fd3eaa532f2e7fdc3bf)))))
(br 118
(br 119
(pk 8 26 0x16bac1621e9c73a7eaaa6c7b29e8bfddf058e799bc395aab2fb5c11459be2b875362737be8f8166bffe98cdad95137ba87f95d587546c645b0bdda6f2cb655944fb874af46dd58cffeb05b16196326d4e223d97f0eb75a68b5116e122eec9d69046187cb6042b0ad694f9fcc9f45f1133e8bdca71f7f8f6b196c164d3ac5621d0c99f5ed67f1bc48bf2add47662665cf82c42b988e2d3e8ae77ecac6277ca58ceafac34f77cde1d5b2d2f75aa14b5b496f58b74cb612758deefafcb67504736ac70c699f3958a39d2796ff1343d0bbe5f5f829561574fb19399f3a82957d6014da5f26f494ffe63e79a341c67e98f8836335e649368830e9a3fa5b1b)
(pk 9 28 0xdac67a7bbb5ae58c7f377e4dd5b354316a44a653af8d5da2fdf87d9e3a937d157fe7f937b7998ed767aa89bac5f725d3fcd372d739442a09f1baf3a3b56b6e9f6ea04fa7bffe18920b36990d57966c68f1096f141f758835f9dae64381089ec704a706f214375350947b98214caf9cdf843d601fa21cb6346b8acd3ff0e9f71c350c72eb2112320bd20325d5d67333eb21d03e2d7ec782012ca1b0acfe1d4594d075db1d9445d39cde8de3e328edcf94ef576bf1a3d1ed6b30e3747edd6141e5326e7ef75db0b9d8ce64c830e6fadeecd615167d9b1ce53f58de82c7502a71d4870e9363e0f13ff39d59f284f63165f3d653f8437cb15f1bfcb48204ac41aa90734a6a7827d91120b29cb0b487967b045d05ac6c27545bffac755adf6eb3969359047c841a595faedcc4d8404d443bdd6c5db3e2eb74250cb2d3749a568a7f611310e21cf07bf915d7e753953cb6cf867dd485631754f55b3d684b982d1))
(br 114
(br 133
(pk 8 23 0x2f0f353cb742226cf3286ef785c31861c13ffedea01ff42bff09bebcecf078bf9c36c8dd4eb405bd06c7fc9ba83761327028357cfa079febf82238e5af868dde819f3dfce53532c791e4f8bf9e2ca45cc156c078297de74113c51c1617b354e8f0282de90ede3739b749c05436754f4797d97be0ffdd2fada23bebce2f2d1be17dad6f4c51b93af7bd45efa5a277989e77f650ced261e9ba9f443b4f965f69afb7c94f590f6a270ea7269ac173178d088be45858d46e9eb0f4beed674360d1102f984ffcb88ff1dfb5b427fa17c9dbcff5a0d7a9c94d8436e6497d2da233a9d2d0f11c260a7fb575)
(br 116
(pk 3 6 0xf517a3d8e866aa7)
(br 119
(pk 7 21 0x1a42a37a835a694586c24b7aceb67f05938e76423e9836bfb68d5d9cc13c7444dd6c8bc6e0beb0addf7db658a045ba653baeec3745867fa49d6fe0bbe61bbefb62aec4e96afb64aba4e43459a367fd30de366b84e6feb1f26f23fd1c86feb053e84e357672c476106f7dbadfdb21bfac2b3275c59f60a138dba89d5b)
(pk 9 28 0x1a9e978a38de6a77a9c5fd75b47795610282bf7fc3366d67c9b64ef87afc20c08d74a814561b353d34dd183dd4e62fb5c7405ef9093f27fbae4ff699f1b49d1cd89374d2f94493f93f97efa13e5eb0544b96151d685f9f05adef696d5fe196c2e20f5b5df2d4fc4b7f7d1b3682e2bbda23bddb25fdba5bf93e8dfd9b5c4f0d8988f8a352ee0e3855a42a077ec450cdd7ac729ec3804bc75c29bb8a43d26ead887a63f1eec93c5dad13b4d8a72b490e396289df65f93fe516d2a5a72d20f3702d9613b64388ab4a9c938a12e6f9eb068dc05a453c509facefec8349b1df3f43a8dcf7917a5fc6f09c6e93ca8e1d7b8f74c91729ee5aea39bb2a36ea7cc5432b0ae48a1f3d21f67ce2cd31eb91b39a48360a1f202bf7a554ed318c1e1b15b9fd0dc5492b6116b69683fc56ea9c0a866ce97cbd2481666153be6ea7c69f2efba302cb22b9da912d458144e9c5a5f21b53e2ed3c2bf7ac15f913ced69becea5b15b5d0c7a9b46e6fa2c66c70d6a3e86b5ca9e8c61b1589822ec57045e051ae388e67c823463bf4d90c2c2a37f3218de04fae71617868790d1))))
(br 102
(br 133
(pk 7 19 0xdfcf4b6eb2f9de43cf23c77f5993c869aa88ef21cffd42eba90ce632b9a2c6ea796def61759fff99e5a750d0f0c8f3baff05c1ec5cd28a7ecfea7cb62f39d51cbeff679e42dffcc66c2b34e65eeae9962f3575995f4f255dcf054753b1c667bcdd6e1c331b9cf36869ab1c6b32c78d5e1605b2d9eff2d02a3e880ae6a655d0bb9)
(pk 9 28 0x2d29f3752fc850f82fccf2df87614215a9cafb34d4c7fe8eea39eb3bcf8cf9d74d855f61834d3052d0224eb0be25a6ebe6659943aa78dc658b1e7fad89ffeef9a97b1ba09cac51c855ca2b88fd641cf8b74c9d3a96c657d3a8d4a82831ad758de13fe4b7f602878273ad4deec5d71a10e698883f017b8e1f096c47048de0bcc023708c78b60f35face8ddf6cb4cfa864d093946b3abd39a9c657a21ceb1a0877a53bf1d7fc7a72f9699ca7cc3199ce2c7b4e35fac68e54c7ab6c224ff9840c11ca542e889b6ae61d03de96c6e6545979d65f0f9e9a7f5e4a7014029bdefff4417314a7131e511f45e781a2380bbe5f0972510368fd1ca9ebf7d9cb77c1ff3378565b46bbc1d64e1d557bda77bdce84e5bec029b7d93d8aef88e341a77892a0abacde0e445856fd0de16121bffe190c47d316e78e6e414b7ea375cd9e0d7ff59b6ee475373de9e7b9cdf91e05c5a26e8e8af3e5b7f66dcd))
(br 133
(pk 8 29 0xc3eb0f4ada659a86d9eef9d45a7b4782e2b89c6a8ffb06ad9a437ac349cb3ebbf51fd9d1751e6a1b67a1d06151cb7b2208d0af0ebb0449f199be7cb742d11687bebc533f34d20f3e59965f62a08282b6fb0acd392d9079ff8766415b1ecaf03c47b5e91aba13d6db996052fe5f4782e2bada67fac5476784f05fbe61cd34fb0a7590f4fd89cebd93ef14eb3d3d8be5ac3d6cbc0f0769f13c7bc7)
(br 119
(pk 8 22 0x1a32ac9a2fe410384a72a13b0a6582e3da648ae579ae823a1bd0fec53e915ccb45f585471bd575d61d3ad056d41f5ceb8b11dfe3e6122dccacc84e9928b15e6b8ee3904225333f85a67d897b44d1916337fc96dfee6be0e978b4e4c294cf25fd63378be1f0efb4d20b9d5a3e996c2ff0618673f81f3cadb5b49bc754f93c5789c64cb05c86e856d67f1cecb984f1bd8edfdd4b7841287f617cde470744755d2fef7bbefb6289cfa1195ada672df25b4584f58d1ae53cabd2b57f9f053eccf857759bca7491ed760175d70f2978ca4d1b)
(pk 9 25 0x3ecd1cbcad26f18c5d0d90cbc470bde9a64e4f14ed67dad67a2fc53ec142bec9a5d0bd61bc541e050c7cc36d782f680a00954337a49f60f139a9b633a9cb64278eff8a7f3461d3953e029f8cbb26bc37ba2ffd4e2b66c12dbd01fff845b1962d4e658e237bacedbb20e7c75eb9b7208886580a1b29f622cd3d1a03bf2d3feb86a3f1e87b64bc278447be617c78633aa446f13c36c211410decaa76ba989d75a4883225ae67d8deb69f2c5e1e53050055302617cebb5799f6fa1a3ca87e7f8be5e211acf2c734f5cef168eb27d3a210b9ec83ad929ba861f7fb193f079ea3dfe2775b92094fe53ef3c2da2dfc5c4eb10b963e9f93edb2b582e13dcbafbe1b2d22727a083c7f13b6b09ff2905cb0aef2299c96f59fe1b3ca3f5d9e2fdcc82f2ff07b1ddf6cb958fe47feb93a755ace5be59e13cfc6f5ffde8e1de4ebbfa65320fc9e4f913ae4f22779ddf69f5ad6690f30909a7de7dbad1e82bf1a610d1587c1eb5f303feb9bc277520ceb05ebfd73ede544388bcf24f03f53d2247ee3c9f8f74bfcc39e49d7cb6b3494705e189))))))))
(br 133
(br 111
(pk 8 26 0x2447f1dcf7c893d56b689cc3b156f17feb3345723923df19fd7324d2241b0be4425be138535fdbab693efc2780fd23b377c4397b2f0bc8e15caba5ad0bcdedb22f7f28bd96e16dfdbce48d85f1e77f3d8ae475ad139875ffd87295c90d85fded755aff24a0ef7bed8a2edd73c1bf954f17cfc48a9b3d6f258b715c27d5cc3be4f56d13b142f45cf43661c565362b7c91ef848d2a6833f07d8c17f12ba88e728b8977f4125ee8cdd6a6231afd7fb1417a56f9eb1d6c2f1287b1cbc578ba278968eea6d04779112b2aae1d79d84396b6363de92d41b16daa8845848cab9576e91e90ac396b6eecf5d83e2e251dc6cb7ac2f0afc7ff0942bc6d67c25dcb64b0ce459e2e92477a2ef8ac22fb617aba8ca13dd924c21ff42bded5)
(pk 8 28 0x3ecfb08eca46ab2854fce4be53561cf2c18a62684d83ba554b41caa666fe6e17b7cdd37de823913944c4f7246e1fd83c514c7fec6a7d96b9295fe2f7d37cf67ec217cd9e76cc8fc75b09646fb558dd62c17a8cbb8b92358bdef6793167ac24aa473acaed227f91d7f2fb4ffbe6292a7e5b63097af5c5513619f9bef7b920da99f65ef9558c8aed2efb5c3d9a1fef5ae89f168f9a94f1b2850e55f5b67bd467edbfb656f2492bceea1577e6509efb9))
(br 175
(br 111
(pk 8 24 0x77b5db7f1bd577bcea26d49ed29530a695a882b4984f8bbde14d4d8c0fa90f0a6b7e8b4ac6f963214de257d2f9f86f17f585e4675ac7df09e165067e7ab4251d193e7e21ddccfefe67c083fc79712888d84efa45faffca1d49e785a572109e5a37b6ca7e23b92567255672447be2f9dffa5ee412fb4823d752669b558c56efcfce8df20f09feea99446dff9e58cde69eb15c5ee5052abd33d7d15139f8bad2757f8de29f25ef15bd49f97be5df11bae449f96eb5f4578a924a4d44fc6d175f9d5a7dc1bf944c27958b7d59e2d21377aceb0b77737846ebf781fc89ef6fe02274fd7ec715b96f909fdf3e97d5)
(pk 8 26 0x17dd1aa83694f5e734df4272caedd3fd549405d6fa3d825f6b9a75642728a15fc67dabbe53a12524fe39f6885e719a2e9b2bb767e35fe8780fee9ed532dde7079d09cb45c27be8feea26e4a59ca7acfe50a269e5a8318cb2bf053c75f3d68cdf7b8945f757730a7bfe3b93351cf58bee4bdcd992dea6f9a90a91a453baeb7b89e2379d541e26dfdc917e9e78b18779e1cf23655b9618f9267ffbe9efeaa4f45fa623910630fc6fef85a1ffc8beab1c9bd1ebb724ee48ebbce2fbe6a8f4d409ed9f9f2eb2623daa501faac84df084de7577e2e29aa8795))
(br 163
(br 126
(pk 8 26 0x3e1dc7d63c777d418c67507da85363f3331dffc1b6f8ba15d2468d5642aa3146de730e73cd562b87d6f773a98ea4caa0c5d10a5037cfe99a73cfbd149dd8a696acd3d99f0f8f5f5feaacf77f1cf2c4d2a66b743e372d247ce61cef557f99a77d59e9f59a276ebacc3aa8aac6422593ae70857617d2dfc8332a62b7c3e7a3d7c908bf2d1ba9d59d649cd12c3e5ae6885475cd39b92613c4e792560dbfb4b7433eb41c3eab3a87f13fb)
(br 119
(pk 8 21 0x159d58e724aef61f0fc6f6bf2f86d4f3b8a9f58a72279d461ede48958eabcef03f4b0deacfae593f7db14549857cf3e7329109ca852dbeeba9eab1492d95cc2bdf9ae1f2a09e964d7f188b80cfd7e55e948f7b3eb98849673d663b5f063158e27e7ec61172bc4d0754b988457eba8962115a23bdd3e5f0bffd759de72aba50a3beac03573e4b511b06d456300bab942acf9d5e581357d49e5a9ebf6910b98965556029569f272772fb5c0494eae7c9)
(pk 9 23 0xd9263bc3bec6c3a56694d4f0dfad9e255b6fe60fed575f9be5a77b34f2376c89e0295f21fc4227f7fcdae53ba27fcdf4bfb65635bcf22a5b72042d1facef2fed7014fc27dfa512c1079d1be59fa4b1b9e285a4fc54f585b2911b98777c83cd6dd677a51386a94b6df2ff5c72f3452ea6ee2b9461c48b65dc54f5df5b67a3c5766968ef72f910b4bed5398ea09fcc75ba5294e653d61279fd7c904bf521e3abbe91297ca3c9827cfd4f3d48adef977ea87713f7eb61df49d693a8e2fc84c3b3dba6be9fb16ca7148b96c5ca9ddf27cad83ce498c05fd097e45eeffc6f613ef7b350405248bbe5f7ae357c8841eff0179645c92cd3b9de217f420237b6b9342b6f3fde9cc77aa356f8446e0f7d5062118dfe45d6b34fbd709f244a217a2d89fca6d0ca5b6a213a89a10bd5241c651f3da04ef39e3905d4c7211c87907d73d1edbd632b0fcc71dc9fd8d37cc77f9017fbecabf941e67bfdd4ebaab78fb796cf5fa0be516d8df25425e69fb1c057e0f316c692257db489df2b193c4884facbb9e9875bc1b5a1177dfe375b72d1)))
(br 115
(br 126
(pk 8 24 0x2af8e1ecaab4539ecd79f4c4f19ea7acd996c3755a5e7a6736a34f3c7d9f07dd41b56c4f0d79d5773d31ffe44c7b18bc5536751c3372bb9b334c4fc70bfbbbfd6d8366e28b6e42b8bb53eee5f7f8dca50645f4916ccf5be1bf6317db46c9de6a1f7d3f2cf5fef78ac4fc88a7d4dd16b07b2fa36fe27b157f2c76d245b3392496e17d48ddfe279be4962a59cc29e3d5be8bc6637413d7fd115677c88ccd99ebeaab37e48219d1fb)
(pk 9 29 0xe6cf1d66fafecd24bac4f62fd8b73bca56dcf316c6371252cd98bfb4fdf83122b24ec103c0e5a3a6ee9159138b76a39de3766d3ccf754a1832dbbc891cd3ce812f310a4daee3768f833bcea82d735c29aad2b3c4a43e0ddeceaf3a0983f712811be9b3a4b3cb67cf4cab4c72af47e84f67d570784aeeeac77caf93daa2fe9f8eeb6b183dae52a3362505b917cada4b3b99706ab87de7356ea6c09784efdff9c8517502839e87d5672b1897f40c7cddcd5c92c9cd7c5f45d2c6e27e5f25e9c11ddbed71dc0ada7353dc92229f256c824eb920f6bd8c72c7b4fcdf67496d739548bff528ea772dff89f9ba5322d2f943fadaeeb19caae79149b9f6a26fb3e4b63c1328a75c4f34b7f7ca1fcef393caaeb692cca7513c7ca3f5ff9e03cd7e9784f55f9bf04f75163d7fa83a6c13caf39608a5f67551cf2aeb9249f4a7c0998056c83d68b99f3e5eccd19dd7c5b5f2c57b8afea6d45d63ee9e0cb63e197e9be5f2f1a7ae50a25afa5f5))
(br 119
(pk 0 0 0x0)
(br 109
(pk 9 25 0x17e2effcb72ec8c42d76745b32135df2d97869dd8ad1735fa12b85b88d45f25ff377eac7de98abc05f28252b19848f48b67bc8c4d8c9124ab44645442d35aef7c5c8bbdc467d8bd6dd6d766a6defee2017f8ca6cac0fdcce55f85e17a55b291a6bf5b6689f16cbcbf52d70bfacd3ab770094babe9d6757dbe8bd0454c8b616d4d1ff2a8bcacc52ad4d8c3d5b26cbf2a5ed3250bfecf72df326c3fb5d7bc4f8b715ccafb2b13668cad35b4cfcfb15f7567cbbcf92099525596c4fe91c899d09f77488aed22dfdc53e487f3916de7df012ed4be4efbf1ce69833ee6d5855b34f5ca8bbb8b09be4b1ed052997fb5ccff79832f2fc941f2ed2bb843a09b37bc47497c9cc5fee9874ffed6cf97d9785e0688e45e560af7e4893e26ab669f24709f3e366994ac26bbe2389cbc2ddefa669fbcefbdf8a48e909d5bfb2359)
(pk 8 31 0xefff8ab7e7c919498496ed642350a31ffcc3b4d6372c3d22231329175ed1092b480805c9fea15068827fd0ebb985e3190a2d8abcb0a8bf4ab2c1f246e2d88cb39f1e588354ef4fcd9b4b75837bb5d659f18e6c5f77150662be845f214e59f33608cbd2846e56329413ab9887bd8630074eff3475c8fbc60d7ed32f3e84f2c8e7c85ed7669222fd339bf2852448e1bf5a6d023bb6745d2ed29cb3ea2212fdf96e16e6151aa0f7259f690bd9536377bdccace65fe9d5810aa3f74d3608552c5b1b74a2294b049be6732f9f6dd75628bc6734a24a4c26d5f628ac5efa1daa2934a535fffac7da27969b7310a5dafea9505f850beaad93f1d6424a2e8a8bd5744bf2dce7a396dc89d0eabea4aa65e73ef14fb27944632158c54ebf917d57cc5f7dad9c91ad)))))))))))))
(br 169
(br 146
(br 119
(br 117
(pk 9 28 0x16ccf924ca7bf31d6b642adec3a4c3891d4f8d077623b487547325b6a3a9984e222f851427f3254d8513b2dd62bbec623a0db362def76232d79eeb78966e83ad9a642bfcff910ccd931891c7c26328d7934dee790023ea6ff15c57b95fc0b07c47679bbdc5b029118d28341f6231b7f25197fb653b6a39f1b3a238622bad7fad6b7b3e86726e215de16c4c945b6265158ca62b49d91c6bfceebb48d5096729f9d1cbbedd62bccb0e9e494ef07c0bfd569cbb04b9f8f9cb2fe70ec2c5af2499462429ee0f97f62654ec96b607d88a396d3b32b5e1f8ea73fe1eea1c4f693962b56f18dde0f8105aa93e18932f37f1f3badb15bc922bf7674d756a0e7467c69b2513f1cc7e4d6b14739c6b12c3f488acdc377b8adae925a8e7c65c44fbbc63a4379d99437244999188c9953246ddaf25e631bfc22eba738c64a5e3dd6d397f0746e4ad231bfc23542647db)
(br 166
(pk 7 23 0x9a42cf81a98ccc4b65ae61b3b94fdedef06fef8610e79fe0326019740312196425edb3c8217b44121036c8d0cf6cd2c4ee01d394f885b662941a360189349a76cbea8362916c99dc032f09676da28437617f97698dd3645096ce1)
(br 180
(pk 9 27 0x779dc36444f7f8d6d247c396adef088b041ffb07c8c48889158a03527d4a7dbbc2b980834ef6700cf73177890cc6c214c3852f1dd85b600f0e142bc85f66123fc390c7d32f0a4931119480a1bbc7733f889070cfc5a26f28ee31189306b10a624dff870a6724867f7126df3006ce424fcef6986e1c6149fede110985771999c6713324693dc0ccf3f10e5ec578d633185f77d778ba4a8279011dfec558bcef85a7d7f1af7bce75a4907e6481abb6970e467ffe1c21e6387031a48cbc0193a7c1f752ae8d9eed790a04f42bd9332da70ed8c2d782e031f109155754e61db25329486f0a6700c4b9077e61227d4eb7b499c649222032ed486c5e230dc064354259ff4f314dd2e4bb936fdeb4a728e29ea835cb9818c49f3eb99084c0b08e153245a7b4d8b60b497f014513a86429547012f06e4ca44f808d2ed7786321770b47c1b55e4033bdded0ce5bfc6ef7aa8e1b45d671a40c4e7c7781b13b2eef55a78457caaa3a87556bc7177ff18efa8e1318d5db1de6e86552133ef24a1247)
(br 105
(pk 0 0 0x0)
(br 114
(pk 5 22 0x1a32cf7739c4227df44d8a8623b4ca4215388e06214115b058bc943662db)
(br 187
(br 60
(pk 8 26 0x36c7bb4ce8499ce3755c55bb8854e1707d9ed1a0b4877bb7e817d909b4ff8e5577fa9c64cabb4dbe80c56ab6905e7f856302e2bbe9867eff19a0b1cdbabce51f89e2b9fb332cb8847b20db571981732824c659ec77d4d36e6c5bdf67ff62988e521b5576c8ae72231922bec66154d7f936a6d07499f4dbedb272139f9dc8a211a227d1ca4d1730a9a6cf2b184f6d9e4becbed8b4f9848a1d0f97153c9d53e21199954e4ffe86ac6945bc8e93fa9e0fb6d4f68c93ffd5065dfb4e758c94bc17e915c8a770bc7dfe0f95efb118cc977230fd3da08ca537d8bc6834e5fef20ce14abf8451f7d25411b)
(pk 8 29 0x13291170e7384762ee658841f8286a7c943bd0c42f76953aec4be6238cdc39884d29ce08971f15e79ffc2115481347538c8832509c12911b4a9f32b98d06d8cc273facf8f6d94d889484a5a096cc35601bdc0822ee33056d79da9b19b14a4e72509f6bddde25a9d89ee4c3be9e828b885a6c539dfc6f71b98c30a777e10d26dd1c61b78579091c3d86996232529679dd0507a7ccf084ab5c4c9de631eeef10dd8221df3d09b8b4a9f2fe9bc28aa653d9e62264a12fa7b7dc772122978a6298d5dbe8cf533da05ee08e3190f322a0e17f8f62f750bd04578dc5636efaab251ed4e36298a6131d1fdb208c1c77331cafe08eef39cbfbed2ed97bfd53e7dcc904d4c4fe1de6b371a708bd4e29bb8de7e73139b0bec61dc99ec27fe7d821ca5d070a5db))
(pk 8 29 0x4682ff7d8caae446e75294fc06fa7dcfadea71eddec423ba28492e16e9fe99b2069108ee849fb64eef77696cb595d55cd901a19cafe398fc4fc0d570fc01fb89365ce174ab229dc46a7c68cbd3785412ad48ab77a6c8bef1ac66ff73015acd9d301f8fbde0fed7ec86d1b2a149d238ee0fc2e1ecf669b2901864dcfc1b74c1b4dc10e07eea61221e7b9bdc4f24ed85643f87116dc6d9955ea6a7ea7329142f1a1199996a7cea629da0949b2f95060467c7de427ffb9d227f9ed269e62139c6eff098be1)))))))
(br 133
(br 173
(pk 8 28 0x44e47c5aff35231c95ef75062b00c329953cf03ffe6b853dc851c9335ef433f4e67b0c8663f7c89c56d5e9b77b1bd8a3865b3c23d9cef7e68b9e8b7fc65cf9f88fccade37e4826656ba6cccbe9a9ebdd56c4e6496f849ab25412d7d0f9e98a7e6f8f6911b1880c4ea9ef1689f357da9ef78b4366ececfc0fdc81fd257473ae925af7cb144e239cc48b4a7c946dff544adf7733df44c3e248da2e62ce07dc93b2df4fa0dbf8b7dcf99162833cca0c0c9c72deea14250f9ef4d92ca14cbbdb46499f8bfb4c333aff193ba6d1ce9169194ed889b467af006bf9def4b5e472763915d11cce4889d27da7ccb4d97b2577b17b1eb9260ff543c9d9c89c243b631dcb88b57f6bc5753b6feabfb2f)
(br 183
(pk 5 19 0x7cbade70f928dc3627130300c449d37daf00dc99cf554b5c9)
(br 179
(pk 8 24 0x534edf4abcda3c722a6ceaab0fa1e91c992f3e93836a719aa919282e98f1f848cdf2d933a9f4e785e578f44e7b39930d24b6bdee23cc8a670d8bd569e1ef30d84bec10990de9b8ab1d4cc362bd2865ec8a3d92a0a484c274f5d8dc92f391556d27a1b2ffd64ecbb4c9d20e34f9c8df01ff447760b328cd4fd255b1c663daf289cec23cca7e08e6657b0ccd9a5ebda4fcdccbc2085322e9150c56eb2d846926732beb3e4fc232fcf0d837af0bde9a6a89b5)
(br 71
(pk 5 15 0x3ddd6c464a86273145ccaa72282d042267f7)
(br 113
(pk 8 27 0x168acee265bfda2da78853e3674135aa7a5c1fbb7d3bd9a4f9acddbd6bbd9a8ba6f88cee3189bacf5ed03c9f432df4f58cbcf6ade9762b3608b7ec6e4fc0c90cc8c733b0e899ca079c88cbfb167e55824fe5c0b377dfbbe486c2392fe3e824e8bfcb9875e394ba089b1d68177cb35fae9b33bb79869e136693bd6b631de9abadf41f0f1b0dd4ece1193cd3f5afb6ba27dd6bb32b92640fdaf0bf51ce733eb89de36e1bc310a653b8ef1b372d7d3cceeb13f562dec2905cad15ef70ddb30bcdb94283f6bcca1b13fef1686cb66737d56cf9c89)
(pk 9 36 0x393229758d9e0f05df466bba43f8eddfddeddd6b2fea0d0daf0cf7389c73b955cb64b6c97f1b56b1c39cbff25e711beb1d0cf8dbfa299cf4e4b475a3583c4c7c668bbdcf4df1472daabacaaabf7b22827b085b4fe27db22ba778ae970fb921e9a3cb230d8339e1b55d26713beaacdc1d6b66e652fe779bebb18d5538f46c917e58649f3e30893687f922b6bdf4455a2f55b9b66488615dec64dc632f6bb2507e16f69f2c3fc915b35ae92dd6d2d96bd56e65a2d2fb785b373bc10cfe4a5d05f46335b0db64e49797f275cccefb0bf4aadf464179d8199f94cef0f9be1b3bf273a155a676776139b0e788c947a4cce83ee6567c37113093817d65d0c56915decbfb4d5bc9d13e673d552ec6d9f55877272f32b5eebf787be91c41f9296c9d6a38decf8c4fa2e261191096444cd4d4ea9f07ee66563b3e11777bc69432f2755b5ed34b8a0bad9d366d46202eadcf32aa6e656bdcd9f0dd6c374f2ed8427f3496272d89))))))
(br 126
(br 103
(pk 8 23 0x72f2063732c036a330a4c9746b048ffdc0a6f99b8e1b730e6196d22590bda98a2fcf98edf2902ffe6bdc4e2786cf2778dcff729f8df524374617829f180c3e5798e05228ca6d067fe6a79558acca629f80c3e459922937c6e26aac66c70db9bdd0432d5298e32ce21a91a1aa2f84648a795d8af37ccd3d99629ff6283fcc45412b17b0936627c47698746e62658c9683aa45f8e14c1194edff3f14aac699c843d92d5)
(br 173
(pk 8 25 0x3208b9a83397710b4cb4777d9cb487e2d319f611b786317bc81b484485ece371ef324527e916784866ef29846ac5078528224d54ce698ef1a65d7f07e117db46f7506722ba374119bb8bf85e264ec491251933a0a8315d1b9142f6233135dc424069b5a84d2b15aa0ec767ded73675feb7b0a8325ce44d55da46ecf97f5a23849858ed98ba07f1c841223a48ce136bee313d84c0d48a5a58af93c89cdf1ecce2f15d8c6acf2acc51bc1c94124eff18c3b8e53f04257737c7b3533a287cc709312f1b)
(pk 9 28 0x229a77619e3eff5a23b1c84942d211a671deff6a5d9596c1a5e2d36468d62ea092517291b99da633539881ab487dc22978d80de38d46e91b9294a9ea71750c1a2f2111c0cc717928c9ec52624c0fd3c9bcda2f6af788e5a01e78485f6f77bd29d98807046bee4922f8e53a50ca908e14e0633d2963192f300d3b67d9d24ade31b1dcc6939094ed8e452f347a6a745c22823329d7864ba0cb4c0655bc8f8b5285e470d2a63ea7019e47bcf1e514e6838e0fb7c6ac4ab524208577364c9306a4296ab33cd5ee79f691432ef1756f11ddecdcab1ae14b62f1e60b1c666fffe10b48427f49de347c2450c979ce9c1bfc60f9ad565a4912e3818d4cc198daa2d526900c6e28b4dcce1499261de6556673118d8e6fa1bde44ab0935ff0bc6c735a217b48aff0bda86cceee339de4700612491a651a978d799e44c8a330d6442467ff9f27)))
(br 175
(pk 9 27 0x1c8d2920db125b0b3fef15d3ded98eeb213e6203ab2851b85593eb1fbe441bd32d11c35616ba9235229bdb4d767229d8cd9ebc01cb89ca15de7a0a3d391ab5eaae6abd3399388efe32d0d23e5667e99429e98b7f1cebcf7ba15e558c144ca6e58e5b2d1382efb39d794477b4ed6bd6b6cf7b1e9220aef0152ed92c80fac7325818dfa7d9cd789dbfb4b4cfbccc4ce63bd2dfb99e1b6999c6f810a79fee8a5ea71cb49eeb5ef3bc2f0da449c5b372af594ece0db1cb5a62f37d54143572cf45c739f1ca480bccb6a735fef87fcf7690889c51c4f96cb2fa523199cf4d21da4b7fbe8d419712f13e3b49cc5d682f66690c9674cee64ad477ab2d04e5edf53e698efa1ab115d535e063cbd228c4e798cb1cb5cebfd3b34badaf1ecb48ae6ff550fe79544bad72ee7339b5e56ce5ac69b12cbdfb213fbb5e5c5ff9a0cbd31b81457311f4d925f6eb1dd480aa63bb3868ce060f30a51eccd9d857cc6bf47f88914079f560d1a6eb1f0d13f0a9f016a837e9e99b3b1e915ccee5a1ff70183ece3ba52f21)
(br 182
(br 179
(pk 8 20 0x18cc864dffa4b308580b0426f4926381edf1b31dde0cf31a17a2a198e9b2f6bb0fb470d6a7f1ad6d2fa5aab3d3bd0c8a0f179746a6105638bd281629c456fb54e82e7a686c4fc9bd1152479401279f0ce6835be3df7184cdd81f8d6d41332c20a9da91948672fa6ad29b0d6df3269f73de825d0d6650b184c8289d9d85e651308a0b0a3af211c64b40abb3d2839d93b506345375bdcb2056bdcc4e3d9fb367d368e46bd92761e0f6f4d5360cb38d19c050fd4936b749080ba5cf)
(br 191
(pk 7 18 0xf796f3ceee48ab326e190f03ffc4f3a39fcedc9351ac1cb595d3c994963d4eafe1eafe7b313b6b2d7bf978a67a725ab3d561b738b7cfc2e0b79f86dffafd2bcab5a44ed6bdee2ba2786c6ecf1796f439fad3938a3fcee32769ce9d53c115a2e3ee626af2116557bf9bf8ee4f96e91bfe93762b916c7293aa7d61daf7b79564fb14915b37fd2ebcd)
(br 171
(pk 6 16 0xe5c917b57a9e395ad7b3ede36794eb67fc72ee25c289dd7b15047fb95a2da79f444ff265bf3cff37f713a3bafed437eb)
(br 177
(pk 5 13 0x1dbee7b93ea7410d086acf75bd883f53c22eb2de64ff27)
(br 187
(pk 8 22 0x2fe605ff9f8e76f2b8dec15e7e4f82167eb896fa78571cdbf4b14ed5adaf0152cc2856e4840fbbc42a73b44f0d8e67ed7ad61aee0d0cb9d90326237b3289f9f85727b64f3855ad4f0d92cdc72116ecbc6f6621afb434107e39051cd3c9fe93c39b26e1dffe9621f71f6368dd4f0ae72828620aef2dfee13e657310bfe7f8d93f3bcbf3c0289f5bdb24b9e213d0d41012fe329547d22bd9ea7cf2e4ff9b189ca5cc90c24210b3f3f996c80f9099e48339fcef7d029b8660e821918c4d05174aa7cd1cbaa70c988842bd344f83f4e10f254fbb8bd93f7772028112842efee392423432bdce4958f9dea789a18c73df4bc39274149435046e4b1b53)
(pk 8 24 0xce769644ed7fd91ddc92d6b1c814dc62ef09d979dab7b0b483ed31f83ff73de0948c8731fa7eb583f371894b5f4f0e41f9b99e2e1bb3e6bffc9f0ed736794fbbb883ff4e178c5dced2cad6d783f7599da8c61dffeac8fd8e7996bc7b0ea6ce497cfd04044fcbfb0d5bddc911cd9adea427c3c33f4f4df17f29073bb93e6cd0ca67efa51ccf2e8a42f316bd7f07e319ea2fcccf29670cbc8ee33a6eaffc55b666275fbcee117782c88bb6a77b653b3b496723283daf2f19ce46e7691cf40bff3dc3f3fe9e244bdfee6a7b5eab6cc2f7fdbc12d3eff056c9dab7f58689d491b))))))
(pk 8 36 0x1795ef17bae44156f4edf603d9ecdf788e52b7e9436c98a4c16b5904472105c03f709bd1e7130335737b80b5d1a67ad842430308e4e2627c268aa767d8e63b548847e6cf0d816eb77b1475bda388e76af43c90c8b711d88e61a9e779159e6a6e5fc9d1386fa9ea91432a43efacf7335010303f02dbe99de024e89d22a734286e36ab0a4dd9ee4e13938e53b642775e17273a14e1133ad14ba0d66465b935679088243af4a035e9b313c4c4a04ca2e8dd3b228184f221bad85b37e4ad677fb86e2a993db3c4dcc058ee48a8e5b7b86d683206e4bdceb670da49b23223842b51f8ccb22a858d39cef0de7e7275e10fb8164e53e213d86ece2b16da86e22cf86ddce24ec5e777bc4dee0fc4237ff))))))
(br 158
(br 126
(pk 9 31 0x1791f8de4268dabc6b41199dc1bc731db3cce79e21c3a77907526ca87698bcb23bc685fee451ced9ab3cf7293bc1c13ec56f66d41d04d972a5c6b30ef715aec8a9fb3c1f908e5943c1ca40c11d072139638bfe3f699ca35ec9ceac1fa877b907911a84a093e55956420fd48df030626406a737ceaab4bc7ea1ca5a683bfd22dbc28c2d53311f8c734f71bcc8a82ff291d2abd4abfa6f20f9fa46aff79cdf1784234a63be390f857941a52f2108ca09af26291a418fc33558e0199b6c33638b7b3cde8427967aa84492f50da322f3ba0ff611c53d49b329aa9242393c5e11fce7250e291bd31b4d93646f4fe7db7c729741cde179c9886df672cf5eebcabb1e36ce9ada2ba37f320e0600e5da67241f489099cbc809739fbdc0623e1298f66f99c6b5e54155679e4f96452105)
(br 133
(pk 8 26 0x246dfaf2f0d99cdf79c2205c7a08c9ae787b9d2bcad74a1c6d05d2e2ba48b9c91d953de713c226a327947fd550166767a3de713cd4574efa1d555682f78cb4a44dc7fad89392ea3ef920353a6d8e8232ab7df511f84e79c828bb410ea0efb8483c78f45bc07afaaab05df613fe0061ef77da2e6baf63a09899c4fcf0b6c7e1dd7a0ed93b86df627828c8e4b7ea02b3c01b97bdbdb26bc06f7120bbedce019ced95586cee2f19e7696ef797f6cebd43bed37a4d25d9c8186d06cbb030534ffb36bd4c2a6774d80a4df6ea091337ca7c9e605e1f22727797f275af016da12f989724b6c7bd4f28363)
(br 119
(pk 7 29 0x1a0318c6f1ad05cc5da98145c7b0e8473269cf3382d634d83af32b18cd748451d9efb1bd170514f298752e2ead7f505764919731ed3642ff0f6059e0bc23333d39546c21793b9633906d2afe957fe55991c70a7d1aaa6773527d3ef33b498539e211994c5eb1808698a284d6ce6abc9)
(br 175
(pk 8 26 0x67355516e1df4eadf4f4f7851ddcf58449ab16e913169f3050b7f4ab1e3ba284efd262cb39f7099ae4ef3eec6053edd40295806dcffbc15a4ee76b4cb6c557cc26fa7783cc759229ab3c0cbdf6c4cb41cd4f2c28d6c272d94d85e04df5d915175386cf56300a15e6ba8c68baa8cb7a38a9c3ca7922da3aa958c7f0bcb729c772fe655e78e6f56c24e91b1762fd3f63de4ff839fe9ca6a3f80b643a83a6d56333c88323cefe70d8f4c43d4ee48994a0b98d01407b1479641fa9c6b5603334748a397903ffcab67fa9b33548eb0452ee092c59b873c53c9014cd1fcb2f725eed94dd521)
(pk 8 21 0x1f4737a4c1f9be6a5b4143229ab77399482c68106a4690828fcd1e5e3d29c2ff7fa453fd6f0539b50d1f7f46c0d9a8137668e813d56dc1e4c7237f37ca0fcd1883364d7c90dc5e05018f0bdf6f2030c7e9be3b87e79f4ea41cea6f47a0a6dc9679dc841bc840fc0a0f268c8656f627244d5b1a6ea02fd358b675d913a03c70d70420c0acd1d75ed26710a3ddc75614ce8f4881407565bc7707fee3a8280f98e6ee5b0da671335eb428dfc9c78d6bcb9e2dbca90e4ed26d28f7ca9b41019d0b1c1b56cf23ae7c7f2e3b8c8841ed97fd5)))))
(br 164
(br 126
(br 103
(pk 7 27 0x37d2b5e0fe91ad366aaa96aad0f988c576420515e26ba14bbceaac1b8af383e368d7852a8c8e8191bbc8d694d4cb21c1f113398a3630a6c6b32a4212e8cd17a3f32673526e6553da4ffc2fa2290d55964949b51f86d4457b9c1)
(pk 9 31 0x5183a08da39790fbd433fedb7ba3f3bdee213bc8a824a791bb3de75577430aa6e4a677366a9ddd4b6c451b1ec45a20309976211f01978644234111b834b7734314755f4ce653fe29e23af0ed777b85c8b88561c2625694e2508e3ecf3a9151753a8909bef3b6cc292a91e44cd59b44f0de3f4fc8adb623decf21122b34c42771934cddb6f39df7623fd7fb9b302eb61a56f137badabb777696c684fc490994656f53c539e69f33de27a743a26b69b31fc39210308fc8fa4b2378604f27eedd30fe77e90936662aa4e96c06c385c4aba28434ef70a7eaf6b0a7922b4cc395e32978f849de09d3c53e6a2a4e606ff188a6a4dcb7a83f39cdffb66dd5099f8ded07e2e109deab99eb4e0309228d5b84aa1a73178564211f3c7c1a2fa21bb54d89836085ed993f4e8873f61c371210ff96c9f8dc0c7bc34b5c82eb698709fd25be1bff5e5bc6e0359cf8abad47f8a20b977107e31b78b38a7873e30c818c389fa78d7fda42111ca4e5bb8b14dc7f86dbb0bc8e62d2371b0aba368c97f6d9d0dbd4f3949d7f836d5dee61da5684c47366f7019711b93fd355086da778905))
(br 136
(pk 9 26 0x1070bdce069858fa956e75da6c6bfcc4a24251cf523307499844d15b6b43320e4c4836ac93f0f7f511c5ea2db091daba41996e16d84914ce210d9ab3d072add97944f058bc9e145a5341a521b51678a69a89ada03046961738a63a822d975b53f134a394baf29b8b0a1b56d5ac1a4c4ba47c3d5b6b6a848ae82694aff36c0cdf058a6425914fc2dfc3689bff5e27e6e3ef2e5d8238442a39f14d8fc14908bd684b6cd25346dd50f809af29b850437261e04bea1f015aff339a8adaf36629032c87e13dca2383e24136d07f291b099544c497f392f0651fe98237f690dbfcd4ce77278bc369be0f15f6c145ac0cb796f0fe06b4b2d21916b9c36a72cb5fa61dd695c089967d17539becd6bc56658bdfe1f5121029a6aa2f0194c4deed7ad673b54e8b60d5a324dc7e0f0991d545e5afd46197695386cc59a2f108cc1f850fb6c730f29a2913c9)
(br 116
(pk 9 30 0x7f61527f15eb6b4fe21d28df1f1ac13d4f927932c6683ab6ef3b141eb586d03c11da6c63c0f5a5ec6731a9c33ccf51f393af09260eff5279f2a9843d1e972f1cf4957498dc141c3e1726889ed23379c36db0973ff03fcd6b3c9beaaf3b141f040e74fe4d9a67179be03a2f39c9db4ba09da330d9a95c15d0443a0e0fe60334cdd4f9ccaf12e296c03977f86d5ac5f761ce8fcbb307f0adb2e794a2b25c57a3c1e7b23eb6e052895c431f6bc4f19e4bfc36ad6423ff08c453a20a130dbe31776f6988416239646d0b7ddad7688ad4c2947302b0a61f0b3556a7350f9909f82d10d9b80781746ac0f1b8fdd8c867094529561ff507d8494241e0f82b5f853348fa4d21f07eec7264959b4f8576730b369def705b999c4b9926051da9461211b8929c0cd32be3c0322ecfa8bfd68f5c26b559574143f0cff14fd51e8213e613a24a675e50fada9)
(pk 9 30 0xf77a8a7dbca79efb9bec4454e82daf7f8ff7bbd37c0c2e3ef76417fed924d337ff7e494f17d5c63e71e817eeb201bdd1f86d196a02fde3c7febc16dfcb2b6955e82ec5724422d0516993500e9e6f85bfedfc0a26c57254f9f8d991da4c380609e4fd56d2fe4fda528cbe500c864d44e57fbce82a40fce5ab81fac9a8a6aa5342114d0bccb7c030b73201ac9aab6e1b970a68c9f2cb8d6261fa65bcd26ba64303166ec21557aed066a3a79a5119d281eb785314d8fcb429647f56dd79436ad63e5aca68395e29cc9209acd3738e7aba329cf2e1ce06d25ad367dfe021b56b47bd98969f017d1b5cfc349ffa88e2aecfd0464661a29a2387f7b3aa7fa7e510311d4f81473faaa96f29aa4f57b866ee768bcc4664aa7b7f190d4129e10130af667a1119f92ef5dd57883cfeae8b59c523f9a6b223930cbd4d1ca20305179325ffcb7dd84eaebe50582ba221c1f54a31e10bd34c5e2129a14d550191ca26bb6dc4ff61dc9ea4bb6dcb5e7a25550d7ab3e320602131b4f7523d49ff8b4e74c72d5c7adbca69aadf329e058755e3179344ed45c644762772e22f0c6d7b6f57fb91c953e714d5c26b4b203370178da359e80a9c9bfd9a6fb49a884ce2be6f789))))
(br 170
(br 106
(br 113
(pk 8 23 0x2ab9fb32a72629cad9cab7663ba9546594f730faebc73b26de78d795bed76654519ce688739d53daf2ef9878db21d3dbf34e61db59144ce52b66857aabdb20f33a9f82e02cd9719d48579e4b876ec1fcc7862132c0555d40c0348b6c6973cd9a37122d1cb8733d8c69b226acdd31eb8e45d9cc7a2c548aeddec910f19c84a2c7a79a9bc9738737d3f3d6db14c50f55297d93f378ab8fea15f31e7c7674da1af272e379071bc0363ad6779d54d1d45941dbb1760bea1bd4faeb6c8501f4f82e02e60cdaf6c4f25cf67bc989a73120ed116ad60f13094536ea8b7ecbc387d7a9e2b352488522842d3e671b)
(br 95
(pk 8 22 0x3cad7d955cc6a45033945cc46242ce27cc2d98bd7611f4c26659e5a61d5d9ac03051e94f834d5f858f29b668ff77f66c51091fa6027905d68bb5a4f9ee4e3973358b50c5f9e01751eeb7ec273724472b496d91adfd988e47eea0b2e25dcc7b0179ccefb4b56638ca2f6686ec43a490f2fe55b535de65c447464b6453bb14dd76c6df3679e44252037bda6c7b19544b11ded32814d3319b2efc2c530936d9f3173094d3f6d9889df602318bc3148858af97d8988527d630df5)
(br 125
(pk 8 29 0x1d06a9869a1ad5adb344127162728ba0328a2b4707b9aaca2cea9ce50d01fa9859d4a5db553045572528b2c74b5bed571f48a783d9e4553639ebf74f8fba2450473c9556ce2bc117aa94b872a675430c54d2a9e973d0e57637b15acb4e501a5c3aab9e92d106b380b63157863c8f310916e9a299d27e221e550ad9f1c72524e4ff14dc395a7a9faaa188ed3134925314e23fad58ea8a288ed5c4efd949cd566f09e756114e5deac5668d196aba89e4a40faac41bd8b514d281)
(pk 8 26 0x2d1ef2f32f30577b6db90a7cc1eeab5a8762948de17fd852a1d8afb49cf1c932c6fb39093712e5580fbc97370dca1dde5fdcf6c6355dec37fb36c8e5e5137c3288b61874eaaad2b18f2a2e562b98d048f5453f0148a246e72c52f1ad5d334d0f3409a048a1bb106e9e1bc7e1bed845bbd22aadfb0a74f3d478759ac573691a32963374a5e47e6bf7185a75655896d9569554df63bdc3f1c43ec3ca74996269149436ab67096898a18059d10c0d3b6f086f54c25d05786c15b62f010ddde8baa9b72a815630e8f67de171cce263eca5cc620414e6022f8627c060de6ed476389f2e2f6b6c5d6500b4cea2eac6875601aa8badb615a66227a733e7c1c3d394c362f03ee0648df5))))
(br 136
(pk 8 20 0x3d4226aa714d28f60b2d6251a0f32f08064e0de488a270082aecdc9346c3441787bd48a273941755c30087be72e7ab924ae6056d9a9a308991be21cdaae2b83c24bb4adbaa09c28079ae4e97f82ba9814578759a672106cd71c6a191d0289d577ec4ad9614bb939e19c111083c8b575a55c9c088d327f8ce02665c6383ccea7b9a1adcf045bbcf12194a395d8ee222d2af737b9be536509c42ff01b50c404061b674d99464338e26945299eab9ec240dbbb50539a5d548a1155c973937cc5540ac60f66877c2aaeab4472940fcf09c214c9b332e217fac6a7c6b8566aaeaa0f09e4a9)
(br 156
(pk 8 25 0x375ef1d8536533bc72916a1ae9b94e6b582d843f27f571a88895ea067f816ee110d86d3c27eca73f870253e65497f14cd5072d328bdfef5638ac5267ec654d8054da4bf867ec746a6b14d4596394c2712d7a84aae9de7227724f51e4feecc658e8c93c62b5f225af5433bc7da9e7976e76c07e52ff2af44a7f15c6b47eb580c3c67c78340d0732c115314878ac367a2f1acbf91e4f315ad8ece0932dc93c97f0dae6022bad62b55c22ff07807d4af)
(br 116
(pk 9 26 0x3bed9dcceab3dd88de8b9372433545a8f1b41636e5cbc5bf653d2faf2199f3a6bc8421122e3ea0793f975ac5713d4181fe72d108b7ecb89b89f879a8bdb26c8902bd74c7aaac574b9699cdc3737c147c7cc37215ac37fb06e4c87018be88974fcce4c97517dad69f82ec4f98f53884d4441abf09cd110a0baa9333a9f194bbcebb35ff1766e36638c83f8a1e89be268feab279aaded574e495c9febd4d4f868c7f1b3ed4fc5c176cb152a0e11353fa9f5d9b0a3f0f4780f63a9daf48bb058ee43561b7f8ca9e25c2e626098f3140dcfd8545ffa62bb665c8f616a08a8b38e7e51a73f690507b04d5aaecf9ae92f6f3a0e973ff09a7d56b2ad680a29fccab594c8a83b087812eeb5931159c7741d863c671311d783796cba876bda5fea207e94970516fac30dc1ed2bce25c70db344d5adceecd2d46a3de112d3c6bfe29993380ac2221ccfc37db705c980a1e3fa9)
(pk 9 29 0xd4a21a4a2d86d9288650c99eb4627e659c1368cac137bfe02137f97f19358a1e1ad650ea6d4b5874f66f7be557aba1963b47a6273d47866a93f9924ff36955f1865f666f8bcd98f7b474f7f8f55db466cd1766d3ecd4f6cebc6f0d01c20181a94ca2ef913844eeab99c83278d734a4110d54c03db0d9b89e8f6d18d18e8af0070cd4f5af512634619d37d99ea126999524fc0a3f6db8cd0aea694ce6b36c864ffc68c4c5bb627292881fd513c1495afa782f5121a50320c7f006d34b94b46358097f1dc83f94db3d69014786a8b4c679739294576c92d573edf2fd184878326a95571594fabe70ae3232a92893cdb1346f32b53d03c444a578cf1eb580a2d326a0bc3689ecf4a3cf5e7288884d534cc90a3567f573d54425b60b10a3f13cf45e2bc52eedc412a5c354c12a5ecde708ad74f8d545eaa7d4e1b33868ca3cf4acabfe5107810571fc57809ac35b6c649c06df50ccb8e21101be5680b0c16ab7f18ded4704f8f020168bd4d67a6a0140c16ab014df4f004144897527ecffc8f872f194a616ae2ee0b45cfd9b6545876c9b9)))))
(br 179
(br 102
(br 113
(pk 9 25 0x19af6fc8572732914cb294d9f2e582e02c28e58e658d1a890a510b39828efc294409454e7ca2056db4c05c2a4feebf78eba72d07ea7b6c4d0596d9c6d9aecd514fd3aa814cfd5b1cca326a0b1cb53e65ad60bcd01fc399f01866cfb9b62dcf878f9fa339cd5ed9f41e6798632bc05521e5cfb4c86b6358cf9e230cd24ab37955f4d1fe5948233a2437b859142685646057d553e61b5011129f15414af1b8e5542c1e3a81b68e6cf5b431fddb7c80914d41e052f25ce4fa0bc299bb607c314fe27a08d5e46974307b871af970b985411236c3ad5e225a26aae8dc6f66d5ad36cb3668708dd635bda4918c8a653bdf7d4e76d013e50437fa94d50934e7585a08cc1f9de9b1acd556651c381a384eb118c9483ccd72ceb0b2d84d296ad329d64e7f42b051682bcadd0c3057b6a7f7366a9edb6856ca1197bd)
(br 95
(pk 8 22 0xfa3e7d4f5527a6366aa83d1e7d29674d99e0b4a61751e9948c52028c6752f6520b32a6c951927968f7e3e60216bbcaaf52b058d10cf5144e02e61a239c4cf29fcd8a3af65480aa9e9cf7f47ada874e2da6df5d3714fc4f355e2d8214dcfbc724763f3309ac6e3920f0fe827e6ebf52dad91b9dec2ba8a7e6cd1f39bac8c67fcbc9d68f0b01ff59cf45edf2b69dac57b89cf41ecfe0b65db)
(pk 8 22 0x911af6d3601a3046f67c2d9dcf8f33292cbdd4e023799f3ec101496736d9433e9e594da1858eb4456fb5613556d4410b02dd49c67b39a9e4a47101453ad4fb7f613aea94a3c02ea3afb8d2d37f13fdfc1732cb2ce5b329bfd53ae9c118f0d219bca44e797a1ea0db279353d36dccce2218d9e4383fba994e611d1c8f03c47da6dd0e199cb8a6d85a6c9404bc87d62f0b47aacca2bc723404a4f2436799522025237a502dd5ee6d939b6b4d5f4dc08aac319d7f2779abdda65e03bfa09ea9c346e244533aad0c6e7aa7290d237d4366d0e9699ccca69b0d174ab06305cfc10cb053bd0543928bb844390688dc1a8a0df73e8cad917f37c89c6e75e2ed882874f0bcdc35eef699c0deb61450b218ef1a31a93981f5)))
(br 126
(br 107
(pk 8 26 0x7f8abc3b665338e1d1494111f0af6a07e9e61db35f38221f269f199f329775633a43482d5fa99d1f63af2bcf5679669f1a9e32aa4a2eb471348a675111c84d26d992f66a2387ce8cf8c8af4bb3d229c842d5a4ce5b139b9e7228d9cdfedf0dd57614b20875a4219cde19a3b534b0a9f562dfe326dbe21ad6122b2c86f8c77991a0d0b6455b544dbb6f08ba6910b7c1a4e6dd59873ccb034db958fa8a0f9a90888a23524ce37c22457a6bd8b761b706914f748578888eca19b7499cad0c943799a39cf6cca864536c74e784225a0d2131deaacce647d3233d5f910dbef91f7e67ef78d42484fbccfb9a55c2b33544d09ad7bd3386ffe3f)
(br 112
(pk 7 19 0x2b5d9e9ac83f21ac116a451be3d9f2c3e83a4d6457a63fd551eb3909940ad17ff578f4607eff4914c69f7f330fcd58217fc3e83be92f8e779054c36cf30d590548a59554ceb427029fff27a2ea09984210ad371ee27093968e23e91bcfaf4826e3d18d)
(br 97
(pk 7 20 0x5d907d56322a0e7ab385d90aae6fd5293293842f21163f433c9bef69b9a44ed436e667ccd2dd6769abf8ce4ce86273ad4e6aef1da3333964f964dad367f2398594e6df12d6c4b1bfa46e36e7796cca5afb76644b3beda34885c3bdd6d0d9f1aec8ff5796ebc352290d58218fc7ba93cad29d7666ab32c36e6f4bb12da9869da6b5e26b3e4510eab4149)
(br 82
(pk 9 23 0x4ffe40f865e7e70afc38cc958e395fff43211e619d21f2bb32cf3476a1de75467ded175fe659e4caa1df5cb0a7302914cfa8ff7cb91ed525992e6d43efac7251985756cf86594aaf59d39ad16f9c4d2141cfcb4969914fceac66aa1bf1cd9f389aa67320edb477f964e58ceaac4299a71359fcd36d8ecd10a3daa7cbe33e974ea6a456794c943e578657fedb3e7c92b553a49a6b3ea0c177bb48baf5371ed5a669d9f2afa94f8e838efd96af67929a6eca7593d49a7a8297653d58159f32b517453a9a2822922d76a9066f4cb79d073cb3cd50df2450f92b7c352d29d39f429b5e62da0ce74e641f9b1a87cdf7929d286576a41f41cf8b45ae4df732ae79358df52413d1bd1e92934050de53888c8a7ea1905fa9b25638565226c1149a47cd73e34b9bb1aff96f50632da92bd3e9dbf237ab39857abd6d430ebe45d37d9f16fd136a853fa36e7a52f54521)
(pk 8 22 0x2ec4e1d1f661d115de905cbda6c2b6536d4d079aac94539be22bb62b6cca371f0744e4da4a1f1baade9b20b8ae5efce7f9960ba6ca6176ad763779d04bd8caea4acf0f95e36f98de112f64a8754e63797b37c0575493fdcc6cbb14e0e53ec8c99af45d249bea4430754bd338ed1aeedea530f835d3bcebb05c2bab4d97b335d42b53e653e79cced79cce865ec470292b685aa5deaf21)))))
(br 118
(br 112
(pk 7 17 0x668f99d560227328dc55e6b5090ba493ca6699dcfdd56570fda686f7f787cf2d9f3dfcc42d75220a41c0504cae64ab429d58870135254109732d1a10e4502f9bfc1f820f8100d51b90c8a1f256c88505ee3b3091bea55410d73091748ace9a96814b1ffbd)
(pk 9 27 0xf50e9d494f20f4d8c2fd5d92924160f37cd1dea0b2483d36651c4c91468b484b65c1bea9b0d9de0516ff88a921f3af5833f4ea6b0846405011a75d92463c2054114c0fd0ffa89736ac1a410b08bfc3af503445d41e9b346359ec7a968873a8ce155602375ad9c0d755aeae0d3d1d6c3eb561d12869ecc33668c1e30b059cf5b595692046ad36abad63735bdc5aeb0c25ed6347a6b5b01e19557bfafc8fb2ef29b55c839d70443928f4c99476bbcdf2e27a82e9deed307aae34975b19dd6050586d55fe65015592ba87e617ce7d7a9ea35567a4a6f99c7b347ccf5067f97cb559f1b53608dc0585fe32359eb6b3d6ae1d19c3cf97a87e79b18ab9707e5ac08960e791340a2e8d6ff33b5129173cc29d667e13b4841927c64930b51b8211a6767a9808d7fd221f3ab98926d851aba8354cd5eb6f399497ab14ec610a52d7559e6143e18d4c3405f4b6e62db195756baa315693fa9367533c3fcdc7))
(br 114
(pk 9 30 0x69c1044af07981f5474c953e55ca1fe8e835cc5e49058748331fce7313b64ef37cb26a20d944113f9b39b33649fc3f9ea50841fbb4a1cd9e7af073cc9e5787172c1f60a3c94f2e56d38be5c51ccae13d0e19234c67e9f59c5e074330be65a47e1fd10e2a2e59f4af03ea8ebf8823d2bf3db1767a2bc1151db7f27a9c84d6dc27d5d0388682cd63f279e9bf87e47e49db10e62e9fd8e35e1fa7e7238fc8dbc2bca7a2fadb865e4db0f03a4f2bd1e4b0c1a0dce344826c999e5f2c555d339283d1fb632f55b10d45794b40a4f0e24e14c9e1f85e25b64a0f7530a3cf20f7cab6edb55dcf1cc3c0683e19b33513d771fb6c6ec7085c87e7ab3b141d7a3aa190e596c8210f639e8cdf449e4211962a183d4fd303f5b04397849a99db39e2d6949fc25b602a1d8ac7187497f5db14ce1e097b57412db8fb594e33d10d85c496238d1b7f5289edcc5d28bd19cdd9e53fd17848164a05bd08ed9de7cb50d25e23f305047db3bcb2a79940a6afa494d84b3deb84732f2fffe107d55744b1234df33bce8f7f9aaec5ee6cf2101f8d433bcdf1bea77a0519da99eb)
(br 98
(pk 9 27 0x274d81e0ee16f8df1a1386d6dc6f9788234d5228679d2283f41e5b67e14d3cd2083f13b0e0b9854fb90d6a7cae43abac7338b40a30c33085b4c5de79088733764e634c2d8d07d20afb205574a22ef4e7e9fc67dd878342e53f054ca0c754d1d98871ed4d9ab6aae99c162bc3464b6adb8bf1429848abd22db2596d9e9b53e2bc4eb6b163f8f074826aab6da0e13d9f1f9cdd709cafe589c1e67629b6657a979e413e19d5a627396758b44823603f6a04e6341f16b4c369fc25b22dc534ce50c0a0e610119791d49fe82bd9ec70e9cb4ff0d8a21d36022741e3c8fd6e5c35b196cb46635bce657d3c8c8b4bc3c997eb98c8e9ccaef43243f410aa634bd9969b20b38f677915b66f835a8d63575084e73c325d1aa490c141be70a6359e16538d8cd05bd40a860fd8ab1e92f62fe1d6fe23b945c74fe4d938ae3599f981ff48b4425ff65047793d1288271ad63c797d3519b6c3679e3c3dd132c4e79ce4dc37f53147c77892feb)
(br 112
(pk 8 23 0x47a9e4f1d69fcbf89d0706f59abdbe333de870779842a7d078209f07e41e75a0ec8a639824ee29eadb669be673d6748ac71ac57078865c7cd3dea0a08a0ef9138d6d950ec5198483c5732d2432879560f5341c923927a5c41c461b15438ef41fac4e3958dd638927e421639ccbd0fa14d913a18cd4f9bc8fc5e335589db2ce8e76c7109370397a455a4265198744eb1c106b1dd6b594d074120d3834846637f5d26902874d2088bc87de3799614f97fd2b4cb6d0a673e337e0aac662adcc14cea719a49d66ef52e82f1c90cb96aad3f068bdead915c97751ac8aa669cd3e59607d5ccd27075215a6f9149304530bfe4cc0985348ce0f213673c45bb7acb87f0107442b29a68714f87e2872cbb4bd7e473d63933c132c6fbac5ec29146b33ff)
(br 133
(pk 7 23 0x18a32ef2875e7298a68fe3cdf3d6788f67cb9ca222bdfe0bfbccb6bad30cf202f77b26914ccbfd8562b1fd44e120ebd5fe430f370a6cb47b4d0e53e9f9be0f8250e57073cf49963da3d8a67eb)
(pk 9 26 0x25784f6b2a3c4185e8ff786cd59e8382d2fc2991e4850d6ed4c21185ff1da71857672a7cc3210aef47249bd88b8a29f6fbda6af1adce3879c29f94d6b823ca9cd5fe6f5594e4555866457c978dc6b1047c51dcdd653283d1c6bdc9afb46e359088ab1b3ce5925cc5769885c7123c8210b54cbd6b53bcec707c78a7c1f2e2bc42f265e8e3089491da6e1d410cf31a3ff4701fcc65043484e6d421198f3143b6b0db3c217955e699d31d075396c750441ff58cb69f9ec6665b3c1d8f7594eeb6aab1246c6aa6ce048d08ee441eb2d8f85665cdfe778083bdc8bcca0fe20c5d48be6ac6e3222eb7fad1ac298d138ba790e809ec298d21487ee330c8baf910a8265437f849e437885419964941c6408cbd3985827b4c6108930af209ebab0af330570cbc05c42b58f679111b80adaab996e6108921991a39d3fbe106486ec17884a636e632eccbdc04364092709944ef941ccb758f6f70d6643a82561b7f8ae0a14fed09111953e4316b9211bbdd9c0d67d9d8508515eca394cc35dac046721c7f5))))))))
(br 163
(br 126
(pk 8 22 0xab32989cd5f3316bfdec51649f2b3cf4f15d20fc863a498a9f153459c26a9a37b15d7cd061260dbc491f2c9f4d48a181f81ffbd6f4fcce49134a356791efcff8a6673bc575f2a2a0cba2892e7e724c4bdbc7bfeabb9a9e26655a3bcb59eab9873969f516963f53725c4cf7d5c1fb3c6792e950e27b90e5e9d78b2ef6ba4bdbcb7f9c592fe6a27c5098e815b527ce598bd43a5741f13f92ac27f2c555cc3b4ad0c5ca9e279cb3777)
(pk 9 24 0x496bc4e374341353d31283fa1af72ee2d2391099c9f10752c387e1d283fb3a98a4e3709f0c67735a7307ea0c61c97ef33ab5889202373143263b8d8b5ed10e5ef6cd12aec66f8744f3a8e4b43ff5cd57fc3b8e5670fa4f0fc84fb7633c5c77651cd584f3f89dfb3ec7526821f67d3e412e9a9e9f683ff44ac4325ac6cf39394accf20e55d3946d2afcfd0f8c528a59c86cf263392f9b65690d9e73af3da15da7b5ef0fea1cc05eda2cf2fe6a4a216fe7ae91295c3f33dca7aabc933db2a7b48decce8cffeb402f9778c3b67d48fc9f06d16ff8e7de027c6dfdf29245b4fb7892512fe7a27c07de52790dbfc6d6cb3c19d87f79f18decb77206dca1aae9eb789eb213167e99db25b8a130d99cd379c88a662b7f274f21b13dfef52d67b94b037777b4049bd4729443c9219f49f1b873ef2155b92911cffb597))
(br 187
(br 114
(pk 7 24 0xfb0c52d57584650ca54f724af392c317246eb6ddbc37910327dc61dd743843a49d06e978a36842c7199e92b6c4cea1d8fc27810873cee2698fd576988d9e72c5e623f72db178782636fc9ea321b3d796c82f198779b0a824a211893adb19bac1ecb0bc9bdc75cf3df5d18fc9489)
(br 78
(pk 9 28 0x72b657f1d665f6867f67ef2e3bf1477274950dea796ce299f852a792d45a65ba8747b90bfbdc273fe62bcd9a1df6f3ed8d911d8a917cbecd9d3d3f69bc3879fe69ed347e13dc9ce7e4aabb143f25c84d907928be7e8f6badb27f0c5792d633dfb2e4d97290d3a339483eae29a1cd939eb1a7b38a17fe6193b93c3f93a33ec923d61382a1d6362c7e399955c5d0d94f9c2f72472d121314397af67e4f94796f970cfd159eacb0799436db19fd8da3ef6da6a2a1d6347e1b1083cce51fa52232afb225e295755d7782186267783c5bbed5477592e5cdc7710949967793af77cb3c48b884f87e72cd92baabbdd22a797f3de6e55e3f1cf5a8717123b147219223fcf86395de7dfb3ac97322ff901e1faaeaa8e86778dd8a0dbf6f9b1e90ca7e37b58e8f0db92b18ba453b95bce214d9d4e66504ced325195481)
(br 105
(pk 8 20 0x7cb64bc3e17a5e6ab3e514770f39990c84c3c2497eaae1301e4ccb11d4085fe73eb3d572108c943e750ca3c98334a8f010797a88479f0cbd0d864261f1713e1cac634167cf436128bdc47767c451926ab849895721355ea4772939990993405564579ccb638ee32187d9268679f3c246e558ce89191ec44b21004cc3665a897f2f13a61d8a5fd2e121e67a7f57bcac2d117a9e8fd173b8d62645dfb32501098bdf464a1e415fc1b7acb7a90eee61f89e210153c96eb9714baf65c8e646251952113d1487846c4ff08fdb18ee2f294d8cb3c733319179599f751dec6c731c845356021bf5)
(pk 9 26 0x23d20fdbd3ba5fed748cbfac635843574f21311c3208114f67c6d522768703e5732d1e9fa873ced8524b14c170e5fc9d04f424d4f8af5d9946dfc3b3c3dc9a4dc04283e7e4e3fab99eb7f5be4eb1b37be7fb26d86dfb12f140dbb23a8a41e1921c17f9332836cc947b3c87a405ca6c6f3f3669e9125be58aeb972ae47eb7a2fb2e51f7f5e710c3252de46f72851b59e4b21d0e7de903e9e2ae3692da5ee4ea9029f78ea6f3f1accf657b93f823a123864b15da65c97eb2f283f55d1fa5f1411cfd1f90e5d4447844962bcfda4c39e73d4f50ec579dd6b193c2912fa8a48cdd794f969113d27f0dc3dfec53d5d1e992e438fd7f34867ac975fdae87f3d9bec9fd8c234bf91f8ceab1b48ade77abe43f87c576dec89711e792c36846cb1358dd62421219891a890457cbb926507899a455ea411b4fe3e4b957bdd6fd925e9eeb13b438cf86d24ad9db7385))))
(br 115
(pk 9 28 0x12e33b5d346eee19fde69a428cf9b57b5dd5650a454daaa63ebb4f87355bb39becd69f231b914041efa5613fdcc765312aa7e59674e5ef691bbef4caa390262bdd9eb799d2e4b3952eb1ca11cbfcfa8ee31351cbab3943afa460f4929f5563adecf7b8ddfefa67db195fe67ee27a89fa5913bcabae456f901339eed35ea37cafe91f99ea8ced7cb803ebdc689a66972496da50f8f6456294ce5e77d079240457a3f4bb6e7e4fcac4a275bc04e4ea2b45df41e8fea9de11b393e2537c0473ea0f339f7b6f91965cff8fda69897846f907b980b51ce69fb94c555b61195b6617bd1ca4ba3fcf8f2ded35517f24329794b9233a5c5fc8db20f310fed7847a611bbdb6755e50088dcbb8ce2373aa339cc79ebd48e0defde1fdeed30aef24d9bdac29de2b1cddda6e4bd6a8bcebf939673230093e390f3eb9e799e3959e6793ef719dcb3bc7bf3eadddfe6cc96a455816589)
(br 107
(pk 9 27 0x3de2fec4b2d785b9af166a8ef3b3b08ee1e50a5c4774ad33ad2ebfc8867277945fdef1f7575e743133308f09b6e8c1f54abadb29e39f63bd52ec03ea132736fec6736ea92fde3bbecce4611aeda65308fedbf2213118c491aaee0f47f7975d0a39aeafe574f7b935d50e02a7bd5de7a1b613cdcbd8aebb58daf9f8cda6eb910ea1e4ae6d326bca09eafaa2ee5dde7f91809cb661acff48ddfecf7b4f2c41bed8ee679ca65ec4ccb7dbda3e739b07808bffa8ee94860fa9eba36653db3eb6cccdb8f0083db6237fd19139b933d589fe2be5ef3176c4e972441e07b16ba729945758e332fff66998a46aadb533bce404269093e3addc77b7323366e4378fc3a3336c9e1bde515cabf601260cd44b3a8e77673ec3c367b6fa3d9aa8b652bde778040230ee472bdb4b5fcc28e5ffe4d7908ddf72e390a3d51ba1884ef3380956f9aa3fa8d5b226a229fd0781953ab3530e62d2773c8991b3cf402ef3d6f2b4dca4717b011b31d1a996d3552139b5e3301135325ddc3d9d4efae84fb184b6bdef72377f9dfad9e75fc803aeac6ce6bcc5f246317789)
(br 99
(pk 8 22 0xd7c8925ea866bd8e496719d642b4b19edeb1922d98dc6bdead9099143109246ef7a98b7fde9827b657f19f1c25a6bca269723843ae892969a7d09dc6e972e2db195bd4f07e37b0c43fd350e86e411c8827dedb9f8fa133a7e0fcd377091742b3211d3f6292d7f03ff510b418243f5bdaf47e272c80b91ce289242826831ba7e0498e56a1c95caaeb78f6d797f2101f87f61ec6313553c3e350916ee4f4a6728ddffa662a876907ea79646eef0a52442ce135150650a6553d6f7f8dcba69991f246f7bae4448af2e798a292741c3e796ba2b2307fade725ca56313fc9462e23875b1520f7785223916728a2e6707a5dc81ef9db3ace45b81fe9a0e2711c4f3bcce2405dc9f)
(pk 8 28 0x1fc2656108911c6e11e8355283d30112f2212358843f047371232e52aad32447f33c9064d68fd5435ed929549a83510ac4ff18c7233d6283f3951eeb2507b920209493924733097924d67b1daf727e44c1ea2fa4af7138a495d40563096458a4fd2e6404466e134527ef477ce9de1bb906d6fe4b7bdaf07f6f2a9443f19d31d5a6198fd3f25bddef5d96f231383f493ad6330ed322bce0f390574abb67b3a021f523bcba7a2407e8f497d8dd6f6bd223379cf58ece1f4ada624973913bf8fde26d159b808c11ac4be59a64d27f576bc656f7247263f55cced3239093ef5)))))))))))
(br 173
(br 126
(br 101
(pk 9 35 0x510c6888bfc9453c71ba0b096c1af85f9165bef496537d1a0e67559240c7ae42d0339f5553e73ccfbd59e423d556131c6613ebfd9d976639de729b348a874fdbeab15eaf9e536292b09ca7941696745d553aa6c7b7f9b89e2a27a72210cdbe20d11eff9aef2aa73ef0f2b467aaaa89bef7fb439583333e35567aad55e2d72ccfd3462bd312983f366bbc867a4dc44201935555741c30487cbb7a5bcc6b9374466069daae6e272e6fa6fb0aed94a2789af9f629cb3ccaf573263e73e6ef37709cb7b3ec36a0e1fe6b2089aff6ab96cccd3ed306c383f9d1b9176cffcc5ff3e27aace6e8f74cfb713da246e2c9dd6f66b93a4436b746e5ff142af3eb2423c3bde03698613ce56e80cbd9370cb607ff63157f9f8ef54a7b1737e4dd6797678a2125690f822667ce13ded30cb7ae9f27714d557e9fb5ea1fde8661da46e19e2884d7e699bcc490885bb7bbb3d55acf7c1bf0f57bec5d13084f66be8e66a49abf1576758849f047e557eb5)
(br 125
(pk 8 28 0xbbab299563e2e83ec4630e9a9a6b34eaf2f655b2c6294925d9c87d85fafb55c73e94bfd04230731cf66cab6a34a7ee4c38ddbaeb4d87da94deaff176b2a6ac5d37c633ebd0b8bd293caab3c5376b4cf4a69623463a13fe455cfcbfb49de55acbe46f63c218d9e62f97d24bd554a482d4959cab1a54cef1bbd4a71d04f11ecfb631898cea9b55251561fc2f967da9f58e613ee3f30ebe46fa69f4e84d583758f6b1a6cdf3aa7ffeca19cc6bb0f7e9fa695a6ac4f9348f9ab2896866e7d63a6cca9263ffd1)
(br 119
(pk 8 23 0x3967cd59c989f39fd7134df3bb098b15363b98f31f31c6cd733989942be6557998a4f28cee6c25262ea112715d5bcc3823f612f91cb3ca8662488f2aaef4672c51b9e1fe81f6b9dcdc492aa26e7c6337dfe65184ef56127870afaea4faea1bd34757c82255d9c7c92651aebffd3e46c117d6225bad43aaedd30ec5697310fe5f57f390dd5fe1c33f5c7c675219fd3146c672acee3e78707fe4771b1a3fb9f399ecf174219a519e035233b7d57198dfd286f93ef36292d8c55a585bbb892a8760ddf0ddcb526f80df22979625934396966300d6f7cb77ec2bc5a0c15df74f1df9aa98ece728cc95a43629ff3a9fff41fefc520dbad7fc183686dcd54a5f44fe4032955ec616d49bad)
(br 113
(pk 8 21 0x6c37ce53686d0737165c73e9e7c737cdc57a361209778e10bae652bca0d6cf919b1de219b46f46777248a5f42bde9310709a1bc8ba6e2bb6ac739338e53b3541130184fe59ea4f91bab156d467aff20ceafec3a1b2d7d5d99a5fcb4daabbd3e5dcb68219b39c8b69b6f8c55db7cf71c7266d5b71a255b1e198acaeb033144f135761b4b53cb6614935c8512676abb3d049fbf18fc6ce1eaaf1f3e55d9eee7c98bef77161199be4b77c6ed2fa27dad8c6f9c97666838f6199353f1ed5339259e261998c5a27c96f7b359e27046755bbf3)
(br 103
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 77
(pk 9 24 0x739e63e78456f6f95133d5b087507526f89a3331bce3f4282c29d99492ef619b1c429330e7c1f69b566389ba99f41c3a1f7ca7e671350549bfcc2749a88ce6c08bad76ce9be651f0e89a7519a8eb8538e6f93689a110eb5c66753ca737cac6fb4ec3a333a115c3326659d58831f34a3999b74cb67a76c28f2b3faed36f932b0b5cc5e729aa29734da9f07c6572d1aa99e65a265894794cccfb18a433e6ce1399cab68e761679b7c6767fe41f33a9f25fb1b2c615b1134d9d584f9a26f8cd5495e597e31349c95c9d6ba2af15d4bb15f3ef2ff740ffbc6f6dd139124543f7cbf4a62a7e13b96bdf650ad744f77c6f6dd06f6925ba4477df9296d64cf35d9c6f60e5f1fbc27cfd5bbef96ea44f9d34737e5bb7b3499ef9339df630cda3396ba911bd9afbf6e96c6cc5371c8cfd2b23a3331495ef38f8f74336f9d7df35ff61bdafe44915b167145b37399a329f52fb31558dc6ca7847e7340f8ce830a61f0fe5b15b392895958576bf977ae6155112dec66cfaaef96b84524f3d8cd7a234fe72b8aae4a4c6e3386c22a4bb624fb5)
(pk 7 23 0x2adf65fc6b1ec57bea6c94dc43ac71be33fd8d98bdf3a8d688f2624d610c49a4c310fc3349cc39f8c24a6c56ec14d9cb3462756354a13a21d1631b32e3a930b558c7bfa8255d14d9d4a4df5567d9e67288bb8e19b3fba3c46c29d5dd984b1c1134a31d9df4744a43f312e270fea1dbaaa65a5b14ab6e944d658d4aac120ad9044ccc21c6df54ff9))))))))
(br 118
(br 119
(br 187
(pk 7 24 0x15943e7c3fe78c484065f1f611e518734b97da7ff47b4da893fff1cd513f1b49fec9327e264fdc80d44c3c3399dea7d9e86ce3670811de61db29f9c8e65dd686775117d9dd472eb431367a529f6c9c97b4fcee829b0135c872f8059c4d31e2ee6a24b6319f630e8f6ff5e84ee9b5500ba87c73571f79feb019ae794029667251b33fa9f4377b77c7949625fb5b)
(pk 9 27 0x17c23f51777b3cb3c39dcab639b296361cb4b6c8aedd6797fe41dff873ab067e1c3f15c22493eb90e8c536e6517bcf37ec600fec31e1fe4cf8beb81d7e7aabeb99aeea2b35dc9cb3bcd78603fd703f6ccef397a8e2c611d74362d51c11fb05581bc3eb9f322fb50a03fee272c4d1b48783e850ee272d42e79dc6c66267e1554d8c7acd7866bbabfdccd7671be7f17b3b8812fe9b195a333936a2e839ae3e4db5c9b067ce1a7c2b861f3ce7628f9d70391130deaedd3b8b925c06276ea871bbbc730e54d157ae375bdcdaf0da2b0192ce59a173e3b8773aeac075cab723710dbb8c7eff73551373e4b1cb6f8787d76735cee1b37dfe83b99aecebd09569679626a2f4f92896beaaf1f4e563629df5cd71b75a2ee6ab1ddcb1dfbe4ab79e5036ee55958997c55fd0aefad5ef943cf35d24ea6f963650ae2e367fe58d7f3e3bf31dc9a4ba68ee58f5d8317e5725b97d9afd67d1373252fbac97175bc3395f7df34193b5b))
(br 125
(pk 7 27 0x31ca63d9cad35418ad7612f946b1062699ebec1fd0ca0fef9f2c6b3cb1065f47f6334f587c391ae141e49c2c50fb0672cd2c282d34f2d4dd61ab1cdab25ca6ea3ded4b59a1f559b2763a04d8cbecf553a9cbac3ffe55c86066a9dbd338048ba50f83ffeaa316716bd6687688c43fc9)
(br 113
(pk 9 28 0x67d58d4c79bd7010fb34775b39334b6d7945c80968ef9f35c48c3d8c3f1942d9b977e1c24e5f61feb3be428ea3a39e6fa21e7d9cd5e77aaf5cd9fc968615d8c92259345b87cf2c2655b2b987e2e39823b99c8ba48df82c2b51c3fa9a4bac672571e8e5e77e75b52c7f24ba89cad9176387c42a64be44199f3c3dc758de73cb10672671dd8ed5e7953ef3a189a6daf5fd587f3e6b9af2e671ce38d90d63c1be86b1d676269ca0355daf1d154d33c510797eac36265a215c91375de70e9aeea3ae6963cf9044fac5fd6c6adf35f06678fb98c3849f8d9f35fa0adef13cf9068b5d9c7775d528e21ad2c6d45f3df56c72d10a5b0fb92e60fb7e2e55a8dbd827062f8e95641aa8d409564d048d8797e8eece7bd9a026aab60f3ee1c0901917759b35c9806d5cd54d71d1aad806abd66be7956cf0920c7adf13f5569770067e4cd980cd4f5c87226eeab8e75b3c7c97679b2ea742d7bceeb397340f131584eded8e027a752d1eb9c3b4437f08f29ab1ce557eb71)
(br 103
(pk 5 10 0xb6c601f5bbd8064c9dad836b16ae1346b6973ae26ce1dcfa76efb5e6f96d9b7e1589)
(br 71
(br 99
(pk 8 22 0x26c94565f63afb48acbd99ff6efbb96372cb1b112ee4be6558c738ebf8f2c6ddf91cb23d8c31c810ac9807843977e61f6c42bcbe780a6f346aab89b49de67c18d2b2412b131dc6df6dd35de587acb7b0886d04619cbac9406880f1eccbaf7594d36c24a86110da03fdf04f7d8dce2e0d8a67bdaf2e62269cb73cf928d73943e3cd79b0125cca2eb3a029b2613669cb6be119cd7cf863be0d45f33f0ce1ea7d3259d3297c951708b08c408bf832831272c41fd)
(pk 8 28 0x11734d7c8450c6b82530eb3e02abb57801c5770eb0bbea2358bafec6185b1e39585ed1e739284bce9db08ba21d05b428a7abc22bb1adae798e02ef8eea6d27286795575b10797cea6bc3fb18d6a0c3d5536827e337d64b1f7b3da9633f633d8eeea07c303e893b6a67d9ec477eb18f7c6ab63ba5670c2c7d5e025f6203f3eb1aabad4f97d9cc3a092883fa2fd9c6ac4ea75af809072f80b1cee2233d13c99498c4679586d173a89a9e1220cc4b61e43c1aa8ee05df1de88023704df19d7d9ac2c73cb873bd9ef0fddf0192ca2050717e092a9ec265268f68792ec7cfaa8d663cd8cf9abb932af4299f21cc7650770853eeecf7f427d99947953f8ba531d9fee245fac773ded74d1a86d36672575e68ce6b1e63fd0eec772651103e0896ec0f3392beaff3))
(br 181
(pk 0 0 0x0)
(br 89
(pk 8 18 0x22e1f25fac3a820300ec62c6d760ceaca0f66aadd63618e7dcac6d7d589a20d1777161cf5508518b5f564da5faf6030ea9f79f984bb29dc67661ec6aae6eb25c0d9ee53984d858b3c5620dae13abfa31261b0fb3ce85f29677bbe1e577016baaddece4ebc4836d732b921d39c5c4d60c0626942d0dacaacc5ae45d2c3aeb8d70fdc9ed7775bbd80cbf4b0ad6c7b1749de0c77e6639f67)
(pk 9 27 0xe51949f9a6cb8562583395e71becfcc1f2bd9fdaf06df96d75939c594a0cf9e3760ce555d3b19cdb86d41b3fa9ed7aad662e3399fe2e72c2bb55b4d09ef613ec40fd0b2ace749760ede67b5e58f0645e880836ea13012b2dbcb12b5ea786c276659fe792d58363e53f5c797c922fae836ea67b49d5af77dde317329fbccf7e17e670f50f9e5b0e8e57525f98e7aac2650119e6c79d9fbd85ef3ce73abceaa83b5e5bc71636bcbb3555cdbad21fd07759d4b6d7aaea141df2e1ec76bd4fa6dae4c694fd43e7a45e74dbfb37d80be8c3f8e7adaf55c7c6758f065bc328f99f56f7ac661d6fbf675d6734da5b60c8f2bd54ab0229c1d8ac73e13eaba8748b74c3df84a88a389fcf30a533cd667a6d550456d3667011c930b79a31f3cd7a527c54d164ddab4d8083fe3a8725cae6760c24e548bbef8c5b23c99de03c912b3d855665412acca8fd35f7d60c3dfe399da69beaa9b0113d7128c714ca75b915f3a16529bfb061fd3f7dfca3f1de4e62e74e49b8e5a1cf95f2ef8b747eeb50fb255be5a76ab93f127d95cc57267b1b5))))))))
(br 114
(br 175
(pk 7 27 0x3e801e93955d02ea72dd6cf1dfde13e7e514b6bc574d99282255c99ec39ca30eeadd375cb09297ac27e44ddef99f2832a063ba2e7ac7ff0771116e4faaebe3afaf339b57857d64219eb9d633e484cfa4f6e98892d4597420f03e3dc9392427a167579577e1857f9)
(br 203
(pk 8 26 0x4e189ee492bce512119ea71e0245dfe6239f51569acfe66e8673b130ea6f3e137bd9f1f8fb9ee509bd7cf9efe606298bf8cd0495b22a8fd24422ecab8769ae4bfda86ec30113e438fce5b92ab8dd4dfe39e7af1575c95c73274b22b8a8cbe755c1ee4e51b9cb50ef9770221310b67e80b95f057e63101fa4fe8a877ca3f47e683f84f696e92daf0554f5cd5c986cd1389f30ff66ea1f7c5f13725459af49fa76cd3968f3d7d43259c9f7c95b16d439655739eeb578dc9fad79ce53660315d9d7a807ebe5f68fc6c1ce572fe9fad1cb25d5c15dc93a3f09b0e513704fcc57ef8e6180748d20608bfaae032dbbe8633390f009e988a99dc91cb264ff3fedd45a279ced26a4b39203ba3b938dce4b66778b696dcdf18cf26aab8dcef9af991)
(pk 9 28 0x2bbe5f62b5b5bdf6d71b0789e021132cbeee9d89f638d525fe8f01a19e893f4c40321153aeae0e9c9d60f16a57dadeee5bde750dae33ba9571af32a15fa153772413fe8b3d6738fd571a8199bdf3afec846739c94c41b48726615cc2b0ce61f4f03c6fa4ad8062de2b77e47743152c8e484f2c09df7a398da0cf36083bef138d6190c44b4861567d27db2c41893f44918c561b03334dc49023ed243c026903751ab77e40321b29081ec5abb968886431bb743fd775b1442f977cfa7572c72e2e430add497982bf71723b8d96c5bfebbea1ce539c6e10e7961028fdba3bf586355d2abda9a6e23715a201c512c5b8d887fed2772583707e4c2a0c7b4d99c94be2a42b44a512bc9f50dcf53d60fd35758d751c531b8f6e48af612da9e2627baf579e775199e79dbfc47907ad3b13df65a6e2e53a97cfc62bc1ebb28561133177365c8d51e2115ec7135db92a798a5cf)))
(br 106
(br 87
(br 166
(pk 5 13 0x19d44c4dc49260dbe7fdbd042bbea07ec19decd47964e4af21cb923b2691237)
(br 136
(pk 6 21 0xdf68e3ca839895b2bbd8ba2a7ac5c839e5927efbd34bba1c92319f636150ab643a83b0beb9f0abd338921e0e84fea72abb65173d0913156799c1e7cb255f)
(pk 9 29 0x9d87953d62892363353e9f94ddec95170cdab3d1eff23e899c13e72fe26a1dc849a3f6154bbfcbe4a1d339ef6fa8712c49cac193c1954f489a0fc8cf8100df8f292d225f7cfa86798a9e0b6fa4f4df7ab17e4319a7d69f02ba5f66dcca7a1ef38af03c0857bc99d3d1d1eaf0ea792cf4dc3767b3bfc600673a43f4fcce6bfe4b8d54ccee7df2c3ca01950f94c2b9e4d3d545fe7cb3d3515821bbd4d455043e792613253ee88dccb016935679e4ce18037e2ae7ed32ef39ca9134fdbe583cd185a2657b45665a9f67c977918c9f90c56defb55c1fd9f53fcf25d00a53fd9c871e7a8d8dc69865bcdd7665a9f413e7d73c15f7e0cbeb44be9011cbc86e02659957e26aae09f7af27e8389acf79c1e1d07f3b1748bbd43aab55cca335db0950abd29f6a8f3d4cfc1c92659be7ac5613c9aa3d88926555dafc182bc3a5362027a9da44061bf78f549154120bd1bd103f19a09960201f54fc579aa77fe12fec66cf434a247e44b8624d7b3a7dced2ea2f53d7fb385fbe4f32ec197f2f8cc3fa09949d55d43a4bbcb7a8718df65925874245f2699cd3f84b673d1e6a1adbeff79cc38ccaf63)))
(br 112
(pk 8 28 0xcb3f19a5c93e3703ffdd69f898a7d2609854a73330d65d5f0e1fee49f109e501e8226b0ac24a3353c6ebb0d9e9949ff6863e14364fa0e9a09642264a1af993ed34661b5304d58a6043121778ce2ea9f411bc329f4133b998b7cff0cd9dd65fb91b98bc3807f63d245c1e8633e61ac22ce9099d2e86590c1194c409f6f4363d1c8df4fe1afd97fc0895b1d05cd5719b380f86b1b1d57488e8ef13dfe24c5c3691a78ff08cfc87f64c13727a67d7896725fd227783acfd7ef30a63ea1084e8355b1c6645cdf558dc9a55d9c04a9f2313390842ef21cfcc76cba96cd2e41a148421a0efc5fc34153db25b299749f9b9f62133ac8ce7221ff3da2b5d86d565b310f084f553e602b4258ac85f20255f33d77c278a5a372effd2224ad8f496676395cd)
(br 102
(pk 7 19 0xaf5a0b72e1e629cc3cf3d53ff93ef0639f786f4f9f79a791b2c4ce825f659ea863a4bbd27e0f0ce8797dea2bcfb3fb39b325dc81359fee9f20b2ffc0f0ae1893528719b084f0433c717de97f2f3431b53747350cd8e97d5eab328220f1d2981292270ebd6762fb35058e2bb1456c798e59a622ef34ee5c3fb5eb793fc1bad0c492f8913be4cd6aceb140f378f)
(pk 9 32 0x4ec68f9b3c33af80a3cdf0f0d8b1fd96db2cf3bdca82248c6113edea3d4f80907e6832e4eda8262e2a17dccd484f4118f45d9d010d6dc454df62335ae0c3ed7d9cef1533398dd28b42b67f512fccc4664b7603686e6cfd28f15f2e72bfc97f519b06fb3dedf41650a7ef5d8dd9ad504cb091346b6392485f202005252f3078963c0854d769db54883c21cd0a92e86a79e337584a0809966562351ef6a43830c79a1a458e312a31b51c9f8967c6665974615ae9a7a19b3d3b5f33c09e65318e780c8522563bec4cd00c66d345d417291e6506f419d06940326e8e2fc440f83eff3c056f01b3a82d1ccb5a248492824ad0474074859557174d1b3c6655a49a996f24fccd2fe3bfe13c67aae73874ef531ed070e7216c8e69f55d43bff0ac193f5b30eb4cb39884e7accfc127ff2316f9d6f29dfae1))))
(br 102
(br 136
(pk 7 26 0xaf7766b1db6e725ec06fb175849493cc4fddc3c6eab8e6ee8b874cc9b512a3b8128b288baaea1fff5cd95125a870e83c6ec74132d36ceade670124b102765170f83d7c4dcfd8edb73999becc54380f249b17fcd046e6762d72483a665726cff5f32d9d411b9298b92d75107a1bd05362fb4eccb77411ba1bfce6579cce5439decd1750f922ab7bcf)
(pk 9 26 0x53a3f2fb250e9e5833b99d9a5a72dea62934bee48279fb1c9fa2e4fe875300b3bece48f9c97d90a9d8429cff97c6e2d1cca0fcb53b50eee512fe7f9bcc67a115e792a51314cc3e65b962018e6544d0f9e7dfdf488772d2f92aae657a8cf99e4c4ae512884b07cd7ed785a548fdca4444214926ccef615cb3be6e357365194d492d72be3c722ba3cca779e5856b878a2158f33bfd061ab6e43c73b8bf090f433efe4a3fe63b3bd5875e61310ff335fb6e0f92ee57ef91bb64ae1b946fe871cefb9de783e50e2b4467628f3c943e792dbf306d72c03c966945cc4aee5f7d185df95575837f9428ca175c927b0ad49de7b35438b7d4651f28a74a2bf66a8755d1fe7e32afc668f07b34ce2ccedc886a26b3f144a97da687c561687c3ac5439fcb8d6454c35e0ce5b66b617eefb5ebef7bed56d1d362b43e662cebdac29e4d5c932a8b5de86ee68a892cfcdaef51eb83fb0f5afbf9e5573e36c891b3cdc9cc3e83b0ad4d371551da8eb7b34252ec1b64e5374543855de37eb))
(br 82
(pk 7 28 0xd4ca659edba1fd439a34fc5782b7ef51a36af3aa9f2f6d758e2e0337d6f6a67a97ed66c554da397b0197c92bb7a996ab10a7ad74d9bee4e7462ee163e7363d9983e109ec74dd4dc786ab28ff38bd87608269096a9f412c9dc3e1d0cde8c7853ca50c474ea822ad4d67ce682668f02f9)
(pk 9 36 0x125c24be9b0b6eece19f24f968fcf11b0ce6bc735f0631d7bbe0cd9dccba312a737a2100ff8e5aecf31791a5c99c04669b15ab05a4296a79becd3d5c8ae67b39a63cb22baec3ef7a8315e3da9f7590bdad346b79d56d72c6be67289e739e91eda6e79522e8f4907d57bf8c46b83e8e933ba832d76ca8f66b0a49a23a6dc289b7653ac85e8620f287b9e7b926dc6c2a5062a8bb3f9d6effbcebab0d9b76a0daacb7b6a32bd17e3c1d2a15269afea062fafc87ea667243115ecd614df1f2120e557673d345d18c78f653e0fed9532f69f8ddae6fa5c3b443db380c793296db28f3ab999d45e86c72bb6ea1bac6255a8fc3d16b97b7dbce26a3d24871edcf437379cd71f108a989d4a2f4b7b6a53e5f331966e08d465018f6a7d7618aed4da86cf5560fa27daf99c6f887d44b79163212f8af273a3656ddf6bad29b47875ef37c544f245a5a9441e1bb198be704ff775f9e0ff599e5ab62d83f06271575acb9d79a2fb3fd8ebfb2b92ee41b4596696cf283f63866b7b6f9872fd69ef8b98ea7d9c2bb667e29b931d171f0e5ab28b1fbc9c3bcc27a5dd66532dd5dc9f9636a356517dde672c67b27ee4066eb2c57436b9d4f40a5)))))))
(br 152
(br 177
(pk 9 35 0x3498e7cd16bbce4a26547abe538f989f31e317914f72f9aa53c6c591b408953725b3e5f24a9da4174b8186d6fe26159d9c99c364ba77ccdffe5fc639be4d344176e9da8f758ad56790d81a5cd7f7db34f3656c68163b37b5561b773be5b9443d2aa7b53f82e4672cc41e1a32341aa53d6c722bccee29b8a2db64cf0fef60efbd2a359d175f215cf13b1a4611a8a48ebe73e46cefbb8b77783708e0a6ced39403aa0b9dd3b3125006d34ef24918d35fdf02f9ec1807d6f39514d2db533cea4b5105d2ef913629e4e59da231b96cd6fc47ec52d9bf250c132a29a27ef4534e563a44176fe2add21f7ca79ce909b8a46e69d80af4ba082cafc9eaad8e46e6670e818b6726e11bc8ab0fac23f39f233cf2fc54bf86e4a5caa264b01aca084f3c331d79c535446eea14d730f10dc95d98d6dd3526eb2fe5cba8be59e2a1d611f1a8dff8a28279d2bf67a0ec1a6c3a0bb141b2e0f559e9d4ebdd1d6762d06e29acb3505ddf1a68c6b37c223d9f2570e8b66de76109f2a552d0e9dfde2dcf0e4ae9ca26e8adce3bfc6bcc7cb97a0af3eac06b9ab3b209a6ade4ff51752305704cb1f1a9cb3df2db760d369f82e976e8ae75d921)
(br 181
(br 125
(pk 6 28 0x541662675bdea65847ba8fc513582f56e99c7b2779c352383bfdcc23754db4d7bc237a39c755955e44b1f479d6b5c939d9e0f)
(br 119
(pk 7 22 0x2ba446e48973ccf29f328995c97315d47e5341a277cd52886888353f4bb1c6b47eaa8ba8dfbbee8511cbfdd16e5b4f75b1498cbfe2d45c031a1b4965fc5b8abcb6a21f678b7d54d80fac4b2eea6e99e4ceae7)
(br 113
(pk 7 25 0xe64d9993153551144b73f3387441b75cd4fc1395a483f5821ea94d20b1c6b55a5dd6bf84de4a39e1585bce2a75331bafcb42b7228b9f90de2e374af99ef2dc62fb6ac55e51a78d7a296732d5b05bfbda86b4467d655bc8d73c0b9cd9f09e2f3f77dabc222aa7cf7b575932319d17539cef3a9e821e4133b920bb48170313af297f1f)
(pk 9 28 0x27e8b81fd439467e34538bbf1a5c75957964f9231c40cf92e8726edf1f8cce267389d8838d10e36f14d4ba5831a2f3b5cde3dbf827f44698b6ef43e6e8f6bdf8f4c3fbc2be6034dc8c5352e2e87d579f3e434234e17fccbf818df089f186d3d9b492e8f7c723d03790dc3895afd7c3b5d9f7345c59a7cf3ac4a5529ad2e4e779caac7cf35f1f89f9227ee4e287162919bb44ce1d3a951c3e3367a3d5740c38b0e55d271c88c9e67cf517738b5ba5fdd7a4230b9cc4b6505cb72e416743e79dfca793f5b6bc23d2275bc6661c970b87c1e2213f834494f2627e5a3dc98389405d28186a08cc4f7d188dca28b93483595f23e3aa6147d4f6fe06cf9a355a2e620f338479e3df78f446f798bcb926dc079e5cade5a6735f44a6951ae41fde61cf51e060b8dd0befed277cf7e9af8c2329a0daad40d06df85906a9573a67e9e7937f6a2b3114d49))))
(br 111
(pk 0 0 0x0)
(br 185
(pk 9 33 0x5ba29534aa7eee2d7a789c0615759c42ba8e157928e0d2ecfafc683cceab3ac6c5d0543ffc62a9eb6e593bf381fa7b10e2129c9500d2d1705c475bd9f5f8d674ce3dff79d2e5b5598899e4362e9186507aecf53b199516e078daaccef38baff7502af38b7cdd0fef633eee118547a2033d77cbec1b3e1f14d47bac1af2519719955599c771b16e2ebceef2883e573c27e3494d992d6c4f9cb1d49d1e9779c065f1d5e96f68f044234aeb1ddc8cd3b1a367fe9779ca8375cc55625096a8ecc4d6f6b2ab16ef2150f35e62ce19d6c177fb5c5713b648f269d83ce7ef6276ee365062dbb86f3c2c72395b3af65e76e8595b262b82e1c85b9cabfe130f2acecc52767a5f927f8d5e34ee627873960b8a688e9739c1ab627d9d67956a0d54f07e46534fc5469d45629aff559e8d47d3b0ae2772e4a3de709de41707b3ce721)
(pk 8 28 0x166b8342dba0b99d2e0d47e2bce6bfe59d08b7f1e676541b5f0b343e7819f2e728b960c53426a70596bce1b479287ced3177c358a75bf2fcb2b65ff2403724ea2389c461b39232f80cea6594dd6c73c8a69bea750e6bcea725b135113cb7f5d516d299dc57f8346d567247e9e0afcf7b679f2e704c6b5e278e772ceb3dbfbbcbf3a85fa854cf030f12eff32fac1da4e6af93965313ef7b143aff08d52d4b872671ce97f939df6a29b4556792372429a4f08c2e29b9d9e0f21)))))
(br 158
(br 177
(pk 9 23 0x19c25fe7753c6952a78251f9dd76dd611b81ea75f9e53fbe67b50ea6c03157397d4bb1d439e469579cee3ba91e94a9cd1ff807f629cf016a4448ca1c37233d00a8772b7b102319938099d1e541e12d960dfc67291fe7b75decd7fff312e55fe52b7b9f243bdb91535395b2ab9b92cb7a3e456c55c20b9efd0794d5423791acab1f84e54bf3d47e369a4dc99297d923f0308d9c1aee4ff3c2734fd8f19e8703f927d2580d43b93cdcb743a42313b82cf2c1d33dfec7fa10b3b5d7cfa5477b9bfc437653cef331cb7f196d9f15d8ef400b9211a1efff7b1de371b149eb5c7ace1b5f9a4dc4903148114878bf4e012a69ff3ced593e8040c460d3777b29ffcf437018ed235dacebce655e9e0bb65ded6f1dcdcef6793084121d198104930ab10ae78b3ffc975)
(br 185
(pk 8 25 0x154e44c1708e873a83f8177b3d6ae54368b70e581f7c1283bb8ee3658cebc900cbade0fe72021640d8d07273747775738670fcf0eeb209d0fc916eb609eabbecf58e3c2a2301bce97339cecf3d7245d6a3977ce4964489c0609ff9184184fd17fd42df25ce3beacabcf164bece01b5ed5492e58c49da0b5f9e8abd48f773e9189f938ed60f492e3c3bd0915d721de4e9fd8c530b8b193f7c39fb1e09c8d1e120f33bb8d0ac2b1f9e7d7a9ebfd9e0b1511a6cce4f8532a0b8ae777f855ef247f819173496e24a7b9cce537521)
(pk 8 20 0x4c970905c12e472e728777f3c39d24e88eea54e6ff390d94939de39955526caa0d2afa1b232a87f4f03f4bff846b1bfc492a684f58d2ea1c1dfa55de0aaece7848da855f4d73cb1b38181607eb36f0e755bf4bb3c24d4a79253ddad713d173113e67feca9480bd3ba8ef7394f72cf2d8ea2b0e2e4b6d75f05683ef60831bc9068dfa806e6a79dee49ab061d4da5ca56f77d638f0d49cbe2ac9ce4be343a9b1cbcbfcce35313c9ca6ccf63678838d0597d1f8d6388c73d830e80c7b927d390f155ca08f6234db3c54ce2b9af31a7e8ae9b33aad05ef0d752abe88360c16ff0109dc84ebe0f72439d21f8063c02478d079ecc21aea6767a921)))
(br 179
(br 181
(br 124
(pk 7 22 0x21cdc41fed73656b92d11ed56e64bcd84f264de12a87947eb7f012a55cf9559c4a5d3e9f6a9084d573c0afd55674a62e92b1c1f44cb19b0b9b3d681126eb6fe9741c5d2558df4c6248bfabef394a6fa15d1cce376bb52a9ab7f732fc99ba6e02c732c6633b1c679e678794c48aa1602c767b9a9)
(br 166
(pk 8 23 0x1a945defb33fabec54f2a2285dd77c55e9593749e7a83f6ed0e6ede53d5be6eb4d51657f1a3c9429de3bf74e58dc77e9fd2c2cfdb369301fa58167f8abca143f3d65b73d5b31deb2aba75c6eb4b0844d9a3f1fc4f15d6bd69bbef0abd235f579416dc1925fd365a0b7f9d089cb871164bf8d15788deafa1bad0dc9e2aebc7f02c37497968e29850fe791046b7f5205b70fff4d7bd98b279b1aa96365a8899f425af78b2bda876eb9)
(br 82
(pk 9 26 0x3745590fd08c7d6f658c7461ca9f3cc212dec394701ff6873efd197edd590e7389b816e59560b1a7c8cc55e597d3fc2e77a3f13d43afe7d2aeb97c88ff5d8e35874e596543bbef79ca4f2595742e3bff5575ce1541013d7991fd539cf2b183ca469fe73affaf1dab7d8c5506adaf2eabc235939635868eadde1ad07373ea98e63775446be9fc74f57fbeb982c04ccab3b49e017b796542a875fcff0f1e4941e68c6e532af39c751eb56e66f8ba496bfd7fa919e3521167991a89cccc6795ff8a655e63cb8f3ba0d520df507c7e6af3d5cead63151ccb8ef26b744f19a3f4dfc944dd23aba40afab9a5dfeabfa7e3513d42bf5d8e9b3ed579c6b952e9f4fa540856e64c27561379679a71fff6c632ac658d575dd4f53fc9aacc6118aa57535e92e1974fea2bab19e556347dff0e879f56355b3c4c1e7a7e30d3fa15fd499ef53942313aa0f6745d1594af615512837a0231a50e78e560f1bafd9fd9d0affca77abd19eae65434233fd7f7d1507d590ad)
(pk 9 25 0x8f3e671067969b512acc639d1f97b0ea6c04f20f550f85663b3b3a7d0afcf2c541e26ffd3954ce11f32168e15a9c54fcb1329b3e1fd714fb0b44cb5fa6c66d1d633ca5c4dcc69441a3c9cdbd47e8f9d72334a7f1f9a6a9f64cf9142b964f3e53f39bca1ce961c526eef96f697c847a9a52aa5edb325df65748ff5fea4d8ccc2c10f9e43a3d91808cde704455efa3792a1470a478e839059605879aec54b930f6fc919f8cdf3beb2653c808dcac7b4abc6ea93bce4dec67bd55aea7d074bb4d0107948aca24c597528adce86bfbc4fe4a14b4ba013168fd1a688cd55e741c1e0251c2a8219f7c0b2e8ca340422fa5bcc0b8cc1eaa34655e24d76a16f646b2538ac7147f908fc8f1569ce83866f20211e7c61cabc3a5135cdf670939fe9f4676eb5d4fd1012920c5229c50f2f29f5ceea041eb99447f5360b352a2c6dfe67d02d3f742507cce6226bda9d42bd7262fe6a2b5426a0c3a2a3ffe1851d4105c462f754d71f7d7319b1c1654cb3529135580a50fa359d569b010f8231a11c17d79c720bc70fa930a9454676a39790af990bd))))
(br 177
(br 136
(pk 7 19 0xb04ec34fa717f4f5f29d9c05d3fda5cd7f7c5972ca72967a5ddf778dc0b2ffb44976907fb0fffaa9cbcefa36c83dbf8082ee9abb99bf88c98e64d299f25cf34bae5ca8544ba25a15590d1bb641e6c83f5219f65bf8aa5dc8359655e7bce67a521)
(br 166
(pk 7 18 0x38866cf353cc14786c10e9548efcbcd9df1117c559c9767e746713371364ffc4b541a6a350f91f8d2a08a93bc1deb3a44eff211ca5dbfafe6feed154a8859e912902f49a86c5d372314e42779744c9d37c1682332a10bc3bbe05a3c234f0cdfea7939a65c21370854866d472c6d107691ac9a8abf4a7a27a6abd9e9b79cce6a54ef07e97d7)
(pk 9 25 0x54be8f67c2ad44d842a795547858ce4108688cf38d56bafe2fe6763af947fc67aba552a0aa8d5d41679a9319c6e5a2747ecdaf92b8be513153bf4bf4a62c7ec262a9489f4d5fe2b10f33eafe132bb3da65dbae43a9b07a790b158ef4ebeb5eed2e2d728ebf5e7b37fe8ca66b8e9f469d098d1af21c2e331449e0efa5421c7b0457a6842a237198f4a86cd7b57d2e8f584f4873e2a7950e913766dda4b91c238fe7ce284f0782fa0bafe35175f4f7485524cfe239b719f9f02f0e7476843044dae6a68d445d248dba446ed34f8cdb8568b451f90fe74652911695f369e9f1b7f1acb8dda4447a4935616fed20b1a97459911b9ae176286cc77d3386d4e7b9fff1a842f42b55b3f986ca7511a61792ad9ca626d73e5abc4d6b86c35be73331e456b41a9253f5e7c8d6894fd2c5ff0edc24a2b8dd8e11108d1e9628cca67cc1c3dc5fa19ad30e784f43899bbbf95107e4bf116dbcbb923)))
(br 207
(pk 0 0 0x0)
(br 193
(br 125
(pk 8 22 0x3bdd61f97f30cfdf2615da9c6939ddea6aae69fad7ca67df2275f2aaeb33a892ad19cc64f2adcec67311aac23017faeb84b18494c9fad520f044ea3e6728f5aa95804f90448eaca2ceed2094d8e1f6a309596c78ca710ff49f192fbf87137fa552a9f87152bf07897fb6325de443bce6a299b055550487169b73a8cbf54a551233ff4165d887aa77da9569cdfc4e56ab0570c12314c4e1594ba810a6c67575b38d)
(pk 9 21 0x93bd44460b00ff5eef2d35feaa29777dcc13fe3bdcb39b51c8c5fbf329cc2c4d88fd4c726c68ef1f67e1423214941e0db18a65ce63abacca02ee3ea1b7fb7c2326ea930ac4c1bea3be5c0b21494ab650db3aa600aac47ea1f13257d6789a0f58f5c3ac9fd41e1f130448cb442ac675a5246ac3613f3a34fa73b51e0f8ef7a8488c07e9cb1aff49941ff83f8408fdf90f9d761faf6f9c1fe609b3debf491118cdf344c2f97d1f3393f2d59146ae384d5fb51c1feb8d7fc85702efa710689de0b3a9b337ca204a3cccf0f79c94f36304fd4d7826f842f334a485470b02dae6dc41f5fa7abeaf84385323aaeb19bbc4b630dbd11946174afcdbb9b083df5bfdd904fb76f233fd56b8b7ade73be2563078cdcdf2223d4f3b287dd4f2330234eb5519f3e3ca9566fafc2758c8779df466820211511a1b7cf47867d62c82efa977c93eab2a08d2ee5959636bdd6aacf15891df2b9d33b5))
(pk 8 30 0xef77ce588e670d53c74211d3ca2b28f7f83f237a89a3da3c3a9b7429edd7aa67f72cd78908cd6ab0ba793bc27be09f3963417a848106bcb339ea03faa5acfe1f01478d6be7ca2d1944cffa9998508cd36aa3dd6dfdea1b7fa34ce959e553a87953ce0247e35a853ca68f10e5413ed2d0ae29ceef99c04b2faab1a756783c567a4c7276869aa9ea4ab33e768cf3958ce38fea1cfa82fac2a6aa8ef383cf2ff19f53362afe94890ab38a5e9638f251e8abfe8856f2c2b63b50ed3da20f3a954850120fd558e58a1dcd3fd411c7ecfe540fc54d00fee63faa020faa39ea3a32f7c53362891beb51b3bf1568c78fa6aef854d551c46ed6719fce3bceaf3ad08d630aee5e4d23bfac4976aa7953ca43dfa80976eb65338ecc821633fb4d528d21)))))
(br 181
(pk 9 31 0xb7be8d439caf3b5e7ed78d6ab3d13b48b73a9f2fa1334e792b9b926afab1e7c83f4bb75efa733dd413657d1a10e8fc2247fd0985cc502724af69723e932709a3ccff9d13aac9a7da5cfb44d6135e953928fdba7d8f6380855ea60f2fe72b4aabec6b3d7cb0695836b7596297d315ae4cce0e8dc4d154dbd0993ff84ce4277eaaeb0874ef6ea876bd2ef9bf3d98324f96cda5fdaeaae8abdf46756ea8713c97de8fc4e742ef67a6ccab14e51bad03413c995e4be89da41bccfabf8365ce4e79d470ed5ea44b7dfb098e54adf502ccf2d3732809be753c94a9dfe5ff31f19345325c7973c6ea1d8a9f92cf8c16a0c9d698b8b4ac8f4923e9f23d962df5314fb4b3a9fea4e52fef5270a3f498ade753e0b1a07bdef8d79ef4b6eb15a5ae532db3c4bcefcfa1a6e72c8f28d532cced253297cb3e315b92d4cf0e59e7293f48065c65fb2acc58aa5fe0d06c79b8e49c2789d4f2b3744ecb23f77c22533112a3f1a2b296a3ef3c77f09a6fc9e8f60ce527543b146e275a257a2d67b9becf8cebc921)
(pk 9 31 0xc57a96cd39e5f0e51727fcb670eab55fb13b1d7683a6ce7849197538af2983de70e92811cffa9927923f1a538a634f660f4d8365c3a6296fe99e9137c4f4b87437ed94c5a1cc2aa279cb3dd427572b7e67bbc7d67ffa90e52ed2ea673ea8cfc3a2ae65fcc706d29b9724ae53ea99669392a64f13bba33cdffbf653ce7fc841854df7ef6baaa3f50e2ba72c34b6537eff23d8b2ec1b92d49f9ecc9fa5836b92d00be4a871c4ca0b99cb56c9fbbdfea453830493c0d2bf4dd2129ee513835539e09211ece8760cb748775238b92c189c9f9313cb44357052e4379e021fc5b89f2235ee487f13b9396742913506b7442553672b06a1cae53dba27948e8962a0bcb80da0f42e75e6f9cb3934f2d885483ae493c2b9509d2827d0ed78747f0e47f14e8753c5b92c88e4179775370be67b14a9b813ca9b93a23bd4b58aaba77bfb2feff294b9ead85f611dea52c84df7bc53338ae5b4fcdf69d91974fdf)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2.result
