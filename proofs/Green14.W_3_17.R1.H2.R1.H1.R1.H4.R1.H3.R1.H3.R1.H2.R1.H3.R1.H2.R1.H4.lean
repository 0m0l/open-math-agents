import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4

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

private def cellTable : Nat := 0x100030800751e879e000d8799e58002d9e478e000970009f3c2f04001c4efbbc789dd8004dc000f8edbb5000a93b2ec4001de001c5000dd8007dc003fce9ba50010a3a2e81d473ceab9d00041800749cc72ce6b94759c980069400318e3b8c721c53aee21dc70e0014f0009d382e0400192001126f9bd8005a40025cddb746f1b937edc40033e001d7000e536ada40040a000386c9b1366d81b66be000be6b9ad800621ac6ae000ad00048352d44002220018e699a534ed21aa68cdbb44709a180065400264cfb3d0006d33ace40038e0003b000058000699865e00016659958008619464cccb2500100322c8400442000206398d8000440040e0020262989316c418c61cc7b0c669858003318460e00172609818005e1805fccdafd000468006a17c5ee000b25e9798006c400214bbaed000d58001bc00088b9ae45d1718002d1705bcbaadc5e16d2fab64002de0006d000388006d96859cb4acc5a96580061c002d4b1ac45916180031c002ccafabd000e48002c15c56e000a8569592baac16055cb5aac68155800224000820004b001058007a95053ca8a9d000158000214c52ca6a94549498003c14851e001ec519452a6a2400298a1a85000c58005f4002449fa7c5013d2829e400172000af0003f800741384de001904d9352729a13a4cc9da6500051800251304be00081000d625a9612e4ae000d5000ab2529412a49e001e30001624a924003b891a450003d242904000d08fa3d0007a23a8e400182001db000f78008b40042c8ba2c461158001691444c8ca25000f0222884003c887a1c4690d800704002e885a14431092368412641c98a0d000c28002710440e0005500029800034000087f9fd0001b1fa7e4000847d9f50002b1f27c1003dc809ed0003c1ea7a4001c0799e4408f18002f40034e00067000e71da764003fa000343a8e91d6740ee39c779cd000dc800248e438e000c4388e11ca700f037e00077000ae1ba6e40035c6d9b5000cb1b26c4002d86b9ad000c9800124000be00210348d18008340009c6799c340cd1a66640010e00058328c9196640d431e000fe318c51aa620de30c82984550c18006f4000ca0019a2f8bd800228bc2ec5f9750007b800680b82dc5c96d000b88002e8b42ce00099000398007a0b02be001c300023800820ac2ae001f02a8a915a540ae29c5894c2c8a516a524001da0017a288a1800308a027e000eb000b113a4e09e26c51935000b0800764000ba001df000148007cc000020003f001158004d09023e000062388d1224640043845914248891264409421c4a90c2588512e424001484190426081800664001a03f8fd000a10fa3e0801ee00117000420f23c4002ec3b8ed000bf80039400280398e41d071800398701bc3a8dc1e86d13236400196000e9000a50d23406a19e0003d0003a0ca324003f0318c5000e60c2304003042f8bd0004f8006c85c16e00180168590ba2c06615e0015b0006e0aa2a400156001f5000f380086c0005c2789d000138000784c12c268950001980005400426000221184508e2204810c24884140410a2204000c6000500f83d07e1e4003441d874148390a61c40023e001640d83580026c00218198640d03106e180560be0019d000df8001ac00452001fa0a8298000602809c1584c0b0258004f02408e000a60882105a104002be001580781d03e0e40011e000f8068198003481805e000cf000da8000c40003a00025001120220840041c0781c0480d0260640009805814050098002800801c0a80c058050360202e00c3580430001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x20008500000000000000000000000000000000, 0x14115d640a00000000000000000000000000000000) :=
(br 154
(br 174
(br 136
(br 108
(br 117
(br 188
(pk 8 26 0xde22c4a347d1e895c66da991dde54d96427b16e0a7cc39165d193691d816af8c9e7fe9c778d72c379027b7f4d86f22f0c7ba28162095cfe3445a8a7fc0b8a6238620ca5055fe26196c291c0cbef8ce423a9dd64f3f9ff6fa6f71189516dbf1ea24816fa658dfdeb38de0bf5cb3916379ed1b5d9de7e619c8ba543d7fdc5b254ca7f8cda4ee1a333244f5738fdc40cf9631514e21739f9)
(br 204
(pk 8 22 0x15ad8cc8c0b712caa7dce7553b9c3aeece3755893231b9f894e1f2994c2c0b2994a344f08b22b71605ab9f0e88d6592fa3d27b9c0b0afa8b74cb7e5da516ee307c8d0b72c2c69949bfc9c5fc5df38b57c5f55db51630b29c3e756f2167a0a2537b18cc4adf919c84a45daf56a0faa65db98cc8caed98fea2e9d18bee3307c5d46821cf85bc1a7a189c9c429c2c67dc8b8d8bb1c6c6f20a67b2468fa8976b7b63315ba9a774317dc8c7d4e96814ac5bb788a4f3748c1f1e9b2e26652a2a94d381f5f2c8b3d42d6353f395)
(br 236
(pk 7 20 0x8e4f7dd2d7a852e212ac5c4645a7e5f5d88fe7bbcef6c8d2d996561168a0d77b0e4ffd07a3344fd2dc54d623d4ead6731ac60c6353a85aed4545190f815064a57278fd62bb42dc47d9edd5de70958b1fddd)
(pk 9 27 0x63b6dd1c91b4f97d2368591d44de3d6190bef2d959ec5a0d065477999d9116e20f9195303fd6c8372e2c5ba7e3647e5bbb42318cc34bbce7e91885aa3472c4a7e732c8a7788d62e75f0be32859a5c41f73a3e733668a2e91c6b0501b1893a8111fbe9f7d79c784636c89b47f788e3242cbe7e39f505c059b36c1f29ca7b61adcffa874ba538c9d45673cfdc317d5c7197d4e7a16a2b1c8653606c639e9d1d626363f514b2e7710160cbe318d6e855374e5df5199b65b773fa67e101da64baf469e2c9776c9e6c8f4f6b5897a974eabbdd1c9d7c8fc5d8d07da7d972f9bdce2b3d965de53b9fa91f6c834205b27a058be05d63c4fd9ee8a753fefa32ad88edd2b99b2dd1e964720586a8a7b2ef11fbe829a7f097637d23dcf847e6cba91407fc29562571276cd3a5bca63ad1e5df3875ac788561ae596485f79de7a6531586adc396cafb20b9a5c4d97f2ec6cd3b9ccc0dbb162840b711c6b2a28b2be257b378b2e23217c6abf539ccb7522db11cd36a286a94b8bcf1f9b4ebce77833b1a237ad2f9ce451fd64dd73b18eb5d2b87))))
(br 112
(pk 7 24 0x3749b05b8a7dcc07c4e234cf7e8569c72db28270d9dedd60733733d05ec733ea74b3d3bac848b0e4699552239fa75af44acef259d099e1bae9fc4a505ec81199129d9dfa72c0e31758530adec83f9022b73a286eb6e267ba8e5953fbcea96c2e0f45fe22a657e9ee6365f0e10c8e0ffecb673858ca56a8ea3)
(br 157
(pk 5 14 0x27a3c8de4fbf5698ddfa19548857cf607455b)
(br 127
(pk 8 23 0x1bb845b759c4c4cf2d9cd3a40bdbc89b7b5b69a166c9f86e5418f89cdeff4effb945df4efb23d6202d1d7642c633dc2ad89d61ee16ec1f1e84785e25d792d89f8a91dfd87b891fd9cd5278c6c547954471905638b536fdb32e58f753067c84a667bcad086b62b5b2c7bc48b4e6fed22788de981d6cd34746e8d3ad533d8edfa9cee37399fc17efb1e4dad28ccb1a62415fa5d5b07a6e197b23c37a9c31a455e4e5b75aaa9114f654839dc6e0badc1)
(pk 9 31 0x1ccfc0c694e358ba9ee3d2fab8ad4855dde4f10dbeb7e449517f24892f9ff0c9264a6e07cb1e11a0d3ac934d8640ef64820be362bb99dfd70a3adfaa718816c7449d4323f1a0fbd8e7990891a22d525f48118b7d7f057538d639d91b92694315975bac6cfecca245515f94f742d45d992040b18a6dbf0a58b55188c57cb4ed88e8ae205690db870c814551f1a632c41f0ff8a160dcb87fba0cfeb9ceb763bd961cdb2fa9cb10ca79dff73ee0c9f7ea344f8758eb62c97397c8f6917d01e8a8ceafdada160d4764aec8a7126746f28e87bef538166e790682e955a9ddaf3e5ea8fd639b2fd8c5ca5f50eb326309e8ceb38c8ac51c945da4fc1719234d20d3f0cba97d1c83784170a0504f9faa7c1764a9c622abe02f57b08bbfbcab84a055f1a37421d76cd2fda8a2b794cee7112354547b4e0ad)))))
(br 188
(pk 9 37 0x1f85b686474d9ff5e678cfd024a5c53aeba675ad87d7a740b1f5f19c6efb3ad14dbeb8a675ac21b990ed39a5b698d88d508e4ba18fc21a675ac879a42df1982955c51b094b43658b6d39a012d92919a58298e6396ff6a0f2fa9992c8da2d49b356aa944e1840b7e19913af549fc625a75b1ccf00b431375e8db986c421b4db52a829ffe05c0fa97876bc8de86772aab9f64fb29566067af9a570ced829b6a39acd949aef3d00dde4a6d51f52ccf699dc84736f2f91b0531e816556bf2e19d143bef4cf5194538986e137b7d3a7f1c84a73243bae0734570a771f9c402f3a77e2eb45da8ca14c9bbe87d766ca659929a6d526781b1c15d63ad45d31f1af81bbc6fdb1f829999d73d23258c8d5332d6575cf21c9bb51e66a5866b4dab28dab9e5c9ba65b3d2ccd3a29548ca8d515330640345210816be6b4c14d671e9dc7e10c96470461dbc39b79453afbd14cd937cffd459a79faf33cec50a09982535141b3a74d9b27599b7e825733f29f4ce9473010fd0e54302c0e5acdcc5db3bbd97364020a61b1331fa685f05033799e99dbeb9ad61980b2d16a10d040b2a1b4321d1b75c4d7365196324b7b)
(br 196
(br 84
(pk 8 36 0xdfe569c12520f3a76c738ce752bb57ad48b454ce7753b75bebb34868f91b1be3f390df8277766dd53a3e67b1d94a2fdc22a3d67398c7a65d6d439658946418b48d7c06871be17018df2509f4db51ad575ce76c828405c61d55be451561d2d9538ce6b38a95582115451b3169f42904ac824d9faa7d860bb54e642b101b10a1d58852d59da6231b34ce3ea587e46a7ef1dd3b27695bc1ee847d0d9a6d0ea5ebc46cf20c37dccc639d163292769623295add3f232935e32be69b5f360c9be171e5ccae67a6c0d74576bcd79ff9e2f8fd084acc8fa7fd7a4fa6c7a06f3c22fc4814c636fb1d2e8cf5ad319e5a0ddc0b90ef2142a8933c636f9a6b1114560b9741609e4638269ac4bb4237ddc1b0532cbae133c17116dcd)
(br 103
(pk 5 12 0x1345769db2dd4ba85da69a4a2b00d14a2aa8876911804873f6bdbac7)
(br 104
(pk 5 18 0x5486b6575142ed7baeccb2effc8cfd834a5a3f3b92c7a69)
(br 113
(pk 6 22 0x2b90db7785f7325cd65dffb898ed2b391bae99c23138fae52f8ac63a64dd34b2102ddf60aebbb33bbaa8afd7333c4bb6b388fff2debff625a1d5219)
(pk 9 28 0xaecf829cc8cd36f8068ab392d525d12d6caefba6721ca2e5fc9e70ca2daa196bcca114be4a37eed8a472c4f713a52f843328674dff83ee775c8726ce745329fd79a5089da6ce74511f6775548c60ca2805992b9fda5aafb8656ccfae8d215dc05215a772356ae17ad9f188d3e5525732975af7dc32b64b6587f0b8e0dffb77a503638656c2e1ded25d549bcaffb2593bd316e7cd35b00f928a8759c250a1728b0c9a6cad56bc57c772c7ed148f54bd65d2300994171685797dcd7e7daa191cd2d6c3dc7df8f29608eb5cdc36ccf34369329dccb59dd5ff91a670c96cd0d96e130fe796ff6fb2cb9f7692bb4c327b299c9646065656cb6e102c8c1f4b2175bd0ce1cb8673e5b73af84adfe7c97e785fccb49bf57385dda6fdb7c59c4f82fd99fabb364df8930bdb2defa472b9192ccf650d2e6cbace4b230c9945aa73b96dbc9646b13ec7ecefce5931b6a659948e766cf0c91ffe2c4722acc97e275e2ef4c426921cbbfb05dc28f0174791b841fa28d24782e31ba53a6da90e5d70bee05945b54320c06b4a8ae6228fae12f83e7ed0e65212d985c2cd)))))
(br 68
(pk 7 34 0xea5b9a3f236bb25316a102d1fd79a4871ac1f05032a8fd0386f8390bd86c4cf0da6c6b07cd2661a6bd28687340bb7d4fd250d8226db416991b75050385ce19d0dfaf41c90660e7a4d03b6a0a6c1d37c4e2a7b34a0aceffcb34b3430065215553a43b4cee3f42ccb5701b33216496257411ce698c7da164be2399091b0dcbe1c8d4523c45)
(br 204
(br 84
(pk 8 21 0x1041f6fc05332a4106fbb5e73a32596c0c96942a4b233d12a8bb5029686c71bcb0964ab6aebe39b3c4ac36bc4b12ab9f99e0b9dd6214546665651495bcfd411f857948e4577962b653e4a46679c4cf15e7057850e96ea219159f4a287c4637f09e9e509cde47d3f8647e9bd7ad67ec17666791e0a63d588967333dd756afbed406e16d4841f2c516ab5ace6785c6306c7d07cb23d0532bbaeda9e4956b6647eb1b7346fa6bee45)
(br 103
(pk 6 29 0xacc61b13644ab25d33cfe1705307c7a66e2572321c3e90a59dc7effd4508665358becacef222bd669)
(br 122
(pk 6 20 0x2542f259b1b5ac0da4693f766ad55275b1d42ecdbe8fa06f5a6d9f664badfb9485a0a7f9a2d42c908a95ced88f011fcb4cc3f709d659805bfffdf64572ebcd9daf)
(pk 9 35 0xe733d797c0de3bee588a95c8705dcc5a2b6483e58a248dbf5d721d08430c86919a2b7ecf8aedeb60a09482edf18c95d75e318e642f23199e3e8de17d7ab52527b206ff48b1677d1cc51b6a863f33c7da25beac46fc5a872cebd78e78fd58aec14074b4bb0d9cfca42c9adbe2ae529d7667b3af1f6ad4408285cd78e5df4305302e2179f0feece37ade75e9b448c6ce10b155d9ff5ec748521b7d3a0a5d6c8eb112be77515dbab7cd0e2d47b3a046ff667397fbec7e0599e9d56a0a7c438d672242faf2d114cf188298fa75ffe5b790aa760d9ecefcd971da87d2edd729f1fe1d02c2bf71899e58b4bae7e9af6f8e1796f85d0e3bec2e90c620a7f75c7e43ab8c1de13fba8fe02ede3a42ad5e4e36fcb6589f6571a78b29a25ff8288619d143915b89d5622baf91287189c574e1ffc144a855a99ea2baedf4218fc5f69192d9a6d6710fcd066d210c320a34a3e7319d1418669a8c152c432b73a6c9e84d03c759970b1cfe679cb2e8c7692d4d9755e74ded02ad417224cf639983d9d33f1b1a4cffb219e7ca2b1d365d44b3e0befd52fd3ac14028f))))
(br 160
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 110
(pk 5 15 0x3e9bcee6fd391b7e98d12588a91c331a30eb21a4a5891cbea2d0b6eb2f343fc7)
(br 122
(pk 7 26 0xb14a0da24409b2192247fafc3bb37fe59b0c5fd79283e6f9a2754ad659b0dba840de7c54ebe749b0b009866bcbe3107e69666be746b30e8eb324685aa59f6fc0d9442146d75e85b1f4d97194070d86454f4428f02aa8cce216e9a2a636534db2e063f0510bdc1f0e5983e3d00a16f669c1)
(br 72
(pk 2 1 0x9a57)
(pk 9 40 0x1ecf2573e3f350c1a167bb24365721257b1ac0b07d976d43415336c962e2067af0d8c8e61f86ebc6b02c1f0c962cabb0e266b2e72c5e485a07abee37a1f0e0d539b2194d9099e859ba191ce6377a162acbb99bc1538cad76487e786c320c96e9d0b1ad3b02d97755fc3871864af871506d64b6ea8e16c166eddbbed36e6a28916dcdd562570cbfebc1f9a01bd41b42c8f35363bc4b995c33bf75c6f84edbecfa24362d02a2ecdff8a986cccd0ed91b42e689b6c1bb502c85c4642a61b6fbeeecd6f7e1294742a61925c38ae69cb18af9b573e5c3ac0dd3a3edd23cd717dd93d553af33d8e06170641b70934aedd77aa5cec7793ba24073f5b23bafd302e4d73c31af10e7eb5aa5d40ce742c1f1086dc4cc07ffc334d548195ddc0b59f0f042a1a4a7ba16ea0f851b22be99e805251aa702dd51242cf9dcb4be2b7feef0373ee2d33b8363ddf9bc4a2b3183e3d3332f0eaa1c4ccca99dbe9620d666e675b66f0321c82aa57165ce634cef596b07592f205a6cb12b819cd9759d9f0b80e7b8759934cac733c0b216fcae4d067dec368fb7ef235816893af437ddb5c3b0d0b65c9a324205cdfb38f6b30329a589d6c36fd361b072dabebcaa3d9d23)))))))))))
(br 101
(br 166
(br 120
(pk 8 26 0x6465f5d3a858f4710986462359ee3d4e83fb503a580447dff6c19b396c35cd4502e7696a46c7a1da8a87472590304bb38990e9d12e16a296faed918c94ec8e48d8da7a7bb8c8901d2f8863ef3dc0b60e8e16339538f4641cfbed96432205c4041aae0d0cc1034643e13e9e0961db96c2a1d4b50363226692e43ab206b1c109f6f8c63d6e79de2b8583e8e35e073beda7b896e7fb786f02d3d6b13a09de14b7710c86c7e89d44564a0adab98b345779c4ff2ce8b80314d6b06ce94580ef4e10093b6db2069cc6cdbe059362d7fa5c9d3fd7a06b3ad87cb6a2bdcb63197a1b73255ad67d78bdd79fe3fece96447f853ac865dfedc977132cdf37a7f5)
(br 108
(pk 8 26 0x2d91631c811ea6cf65de32dbeab384a8f83e3d25c817302c214aef0ca73c33a702f75fa540a3617d33373d2b327702c4c102ea6646ce67b259c4c974db25d7a90cc269a14cdd63b94623eb2ecc8f505af4eb8a58d91b80432ead7a75c567399691b09bae9b02992e6a79d5a41326f5bd08b0cca8dc56191d746f88967d9cc0b1b3453dbb8f51cda4fc1f9ba194a5b6d36e22d0108b54dcca94d889796a3ec1fb9fe816bd0b4fd6e8a081c5d7ace1fb5ed21ccfd6d1b2212cb6d8fe3e99667b85b25b6d994d829b6fb6bc84264b1fe9c8118d4fd734a744be5188ad7ade664d2039fabdc54b21d2276271a896e5a3587d4d892999a984fb19d73d04cfb3e33306f8a322b54b3aecc899cdcb6c0d5e89f51a5d70c8fb5ac2a665ad2e741902e083)
(br 176
(pk 6 14 0x31b59a9d3ab665b95ed80ebaee235dae59ef0df892e67f240a9d852c347c6834de7a1babcb74535e6fb48b3dab99454f040db19)
(br 114
(pk 7 24 0xe01dae195ac8b7ecaf1026c95336440a791bef12911603a52dd0ead603cd0811160113a29a6c55bcaf63953194edb27619ecdd706eb645a299f87fc46bb4819b61cedc2d6b06cbe995fb188fcaf711de6d04b459a360ccebae4410b6cdb65d3ba9a741b0c96bf60733)
(pk 9 27 0x884c116901ae95cee6f2d0b48cd8bb9f0dd0e4237dbb3b08de865c7239dd9915a9008d72bdc47a5a0506575ebf4d226b317a9d9be5c34acff6378deb3d78b3eb85610ce3af3f0474086c7ec18fc7dbaec54ec44024dd7a78df0cb24de4a1339b898a01f8777d3f098f42762cecc54ee2534cca760c27c4b31dac4b46c25d9cca7d8df736b87ec76bc19cc819bda425cec14940f73c0c9f84cd20704f58df89a6a58fc597ada4e28e0ab25bac638b189909ee0987cb38a01fc61a4a6cb8896544f83ee329d7806d30418ce41f09f6b91b0ddbcec653c628b79d99b88fadf4f657a59c873d6a2f8c7d0ecde66965a9b2bc9b9a650b79db98de53850621deb13e27684147d39af4fc4b13dbcb7710c9cf5e19c1370e27edf237d7073408633dcbafd2c99ad68f8de1b0ef4ec97ea36420ca7b7db54d8df21335984caedf8171c59bb8b31b1027ba0e0dda8f4134f01c367795e0d8df7d0dc8b983bd3bf49edf8a637e016f8fa9b15836578f5b20766e132d1127b7d02d04183e9cdbed02413fad62609f2045baf4ecd028e619073f0e61ce9cdccfb301dec8072dc673211f4f707dd6f84f8a90e03a54323a163d5408811137864cd95d725db)))))
(br 161
(br 145
(pk 9 26 0x73e9f1bf54a9afa714a7ce7cba763f0325b1431da9deb7ca739aeff86738a38bae74ed6e7105945c92b41348054ca4ff89caafb26589a0e845f63e9ff67d0e9a44bfb89e9cef4d6536a1712c4b36b34fbc43f2fb6b87ed5709555318a6bbdce7f0635cb134bae1359c4e0105dc4b6e7fa157ee205aa8740fb5d34ba373bd089dfe7382cb6467df89fe27412b96237a28becb724e7514b5362ab9e9c565d1aa84b2554b39dfe7393862d215be3762bec7ef3836f4f1b5ef716a8576cc3b5c6e27a30292fa560b538da835b9de97648c54f3984fef35f2e37712fb01d19ce8455a73eeba274bdd1cc6d75e551f997ee5725dc48d8f49aff15d7d8bedaa279ea30ffe77dd62779b88dae3fd046ee2549fa385b82c19f73fda439f781919abcefb9985793d4a96eb8b323fe6c6638b9a5999d52d2dc650627d72bfc660d9203f53762a28365ba5a91b558a4cb0e6505ccb6495813f12dcbea3b544f1ed4c31ef5176207c9e5613ad88e966f2c6a4d3c90c416dd5f64d8567e474b91)
(br 117
(pk 9 30 0x19902b79ce2c89906632e8acfe2e9c66315f38152c071253ac53fec94f44fd9d97a7e27966d89db7bbcfec381ed45f6132de7ffb25b816a25cf19b2e3f4edb50d88cca6dfaa369f181cdbf647ed561cb3ae7b6a6e35c664635816d7bee0d97445510551456b5c1112fb6376219d532eb4c26d790e9d35e27c63bd778ac7338afb6f3faceb62fba71fed66be0a8a02c4fa79d96c2806ff515969949876aa09fe5d30e9c560bd438ea8c60ba25d4d909c66d7eb0ce37a59195d50ed385bd332b0e33635ad9904f1ad56307016625b5d211b6f46e9d8befa8521d7177f3ee8147ee7412d3fe73b75af4ecb7113ec9eea278c57d839732fbca602a39fee15293299fcae9d03ad5ebd63fc1062dc5ba389f0888e0e13e133fdaf4e8525b945687fbf3f9b415d54ee7e25ba28fe0a6551422efbd30e16aa25f6a76f19972e271b1f72fb5135c45bc0a4fb639e5309e5f63335c1545bf2e0df9e8a09f376d609f5f6a2cec73b7f51cb709ccbaa52eb127f8894f36be37502d0e8d6439623373b753b5b512dc7375cb10d6530a0c225f635a76fbb9dbaea22ac9443eb4c6ccccbfca34ec6cca662ea6983068383674a4c6c286f455acb)
(br 112
(pk 5 11 0x6ec16f96dfeb3a6709a74532922e665a9ca2f5)
(br 110
(pk 8 30 0x13387f8307e82ff6fe1d2776aa98289caa42572eb4c893aa2c99f2e6a86c0ea77387faf1fe5773c6d047fe2827c1c84fb82c9dfb262eab0ec92c87ada2701ee9c49627e711ece738d538eba163102c9906cb18e244b0502d4e42fb96a6d93de138960d1a7936d7b7e577ac84bafd8040321dced7ccfbaa703acc0581c969db58b2e72d44936b713d189d6b1e966a76bdbc2ceab9e8a06a79669d7dcd0c373b36a15f79bd8732c15aab581f5)
(pk 9 31 0x5a6f8b649852ddaa7f59cff07098d34c187ecad7c137888a91efa8665738ae7d14faa3ead1f86bfd3b030f42a5ba816054ec45d47e6fbd12c0f12154569dba8892daf83363fc7ebaf58026058d8258db6a1856987d6a96e0c57bd63a9b6bc46ff37a9d121713b73844fb4b05dd40d33bb332d3a6f81599649bdd7b58044b5d7ad3643b4dcc052588e6346527fd866d2ddd4be9654444fb3d4e8fa6f82e2588b7997b596c0be1a897554eb9887d82e0c21c1b1b73a9cb265ad66fde8179b1b521c18f40c60dae460da8f13776a7fcb7648ac1c4382c07c301d6610cebbfdd4572d0074caa2d6f8b624975acd0e6d16a59916bc374681c57d50a066368f6c3e88933ebcff5b4b82bec64855ea167c7e85f62b2a88e7f36d32275d6607114ff5154d3b738ddd60ada9cde9d32e8aef)))))
(br 171
(br 143
(pk 5 16 0xff5149325c4cad077868753db56e932eea2cfb558713a08c56a8ecda42457a69)
(br 145
(pk 8 26 0x1f74b50cc469eba07c0b2fab33149eaa7df2e239752e23938e361a9e1d01f23bad788f5427afb1361c332ef537c8bbe364b212aa68cc262fbb6b396d66cb9abd43da73ab2897f64cb11ee9d70e36a42442e239963339bee4bb141dafe110e9269edd07df719b0e1102d5303a5dd445b2ed7b5436096e306d8a474f05cdf9d9452da105f7ef0e8056dba076bc94e309ad1998aff02e134e7e1cc52fbd50cfa9aa42ba1f65d9a1143a0b027d41f06d4537c02c514826b7089bc9f9c858665f61e91e26fb5e9db0ed57519)
(pk 9 28 0x822c63fa281cff27b5e58bee0200b544331bb5b0e07f74228e30d6d7db5efd039fec3816d5395c627874b64fa9c1163c2251385242b5b8586c756f9c261e93c4f4aca7c4584fb0d53739fa00a5c70efc026d4ad79f736e1aa636f3933999100464e71316a3a31c5625bb9a7671168e7eb21065be62b884f89d04fce34ecb74a6bc36474b0f4554133ea088e36fd3d8a1ca3e11c60fed485a9160a7a8648a78613ef18e8e313ad51162a3367e04e44fccba288f5300528d0dcccc19259d81b367bd12ea398980f6b690b173a5384e114b0c69429e75191cedf8743d1328a44996f0642fb136bd054519b405b8ce603f0bdd11f10365f644499bfbcf5a11dec66184ff083f3b38417a8c6ec41f755b9c40d8f689b586b66827e07e9544b7e20cf55b589c4fe255a82a3ce13c2a3cd)))
(br 84
(pk 5 17 0x4a664523e24743a6c84d8e4b4ec32278edce0db6a69)
(br 172
(pk 7 34 0x3148d9cda7dba4f7e597d0ece3391e89c3544b20b02d4c669a06ef1eeff953193bcdc4f3cb2e955af61da6826f9c61d0738baaa99041ad9c428ba4e62bfe2a7ce464ef1d9c4dc25e334fca9e482b95eff67c0d35c417ce04f8b3056ce325dce0b648078a719146493a788d927a267e3344a3b0cafb0fd1c82960d8c6b739dbcb1)
(br 157
(pk 9 26 0x1657aa2b249adf23710cb54344e5b82e1fb0be7c47f249d7ef899f4504e696713e214dd785bcd33caa0aba6bd2e7ac9da2de8b29aa29fb5d0c99e669461d2b49c5af58f511d3a898c5b2cc8fa84fa2f54db627a34ec1fc39d72e631e809cdb600edba2a16588ddf64c6e246f54dfbb9d7ee6fd5efd0e2e17309ea9b4cb9b975de63231e9a4cc71de8fbf527af4c646fd6592d4fce2683e9fba2b5e19dc3d794992622c6f71b17a57eb52333d5bf1d8a28facc9b4b2b3bf7d43201729966673b496c7b4560e867728c4664d1364f55e8299622ba342df7c398d44995392dfe192e7eae6d56d46a89ccf4d82ee16992cdafd1e96ec373e2012b8dc32a21b15dde0c73af5450cf3fd3d7afba8a233d0f5ae43945891af3447f8ac42047a58ed426946376c2f54b52644fa75131afb)
(br 143
(pk 6 28 0x3fcaa3b12b2982d5363bb15112a5da6438c4d3a28fe84df8523a34d3a19762b66dd4ab39cbc389da55a7ddcfaf0e3eaebdef7815a4bd372bb55c58a8227)
(br 122
(pk 2 1 0x73a3c1)
(br 181
(pk 3 5 0x875aa735a3375)
(br 185
(pk 5 19 0xff4712abb9c8fab14e2af15c360a610c26ca7dba859ae3338c0237)
(pk 9 31 0x29c471b57fb5e655b67d672c46564d704cf413ec5fb165a47f89f09e0c7a4382e4b83a38c2b55046291d6b06c27e9d5c13e72d854ed8d61a2536064a238d93d2fa4b96f9c27d129b032c57d95fedc8a114947a0a8c0aebec94beac40bb8c6497099a5ce22b7c13094ebd676ea764f47c7a116ff370f42048eff0cb0e37a2814b67a13e571b9a5eb417dc238014fef2ccd215eb414a1beec6c5232c817ab3e0a3f2ccca3d2fb0089e3bef09f00608c6ae0edc62091b5e025d13e6906ce1dbee7654e8e31ed4ef6917dc536a9715c3f7fbdc35f0e85c1dd4c8d88e8b7d099b8d3d4644a4f029bbf2ce7aa05cd21b03233336d8df8cebcf7164044a07471b65b57ec3b18c14c7ac525cd217bc9a1b75416a95f744623097a997d1d96d5ca9acc943746d04252ff1bfaa1fb4873b519066761b86c478a66cbad14134de704a6d5397d61a339e698634131480d8ce339fa95e27b7cd96287fdbd52886fdb9141602cf71c8766951504ec83ec33189465d700b5e5884a5f75e1909919fe1e82c9707cc6d70f51d6e8360337014df14dd5154e2c529a4b246fdd535e469e237cfc4132339a0b54df349de147ff133)))))))))))
(br 91
(br 161
(br 127
(pk 8 37 0x75e8a3b38d4a47a38bfdec8f6ebb5fb5adf8690e449f40e345bd62d7fd36b59d62d1373be33282ec311e44d1609ebd30174c5b8c6148d94c63a288fbdceff209fe267c6341331ad04cd6419b1fe0bc334056918d12ff01e08ffe71fe93bd145fe332ff892689a4f8faf597d115da499a4cc7f9ce311d86f7a82075513ad2b6370984fbd1dbd6ed051152c4d7f965c2c6dda7589aff1349f2a92611f5b78b72ec28157a656ab1b94d3a2e71f5eb413fe4b194eb39b9d45aa823711545075acde9a3989ab8aa4b4d964be9bc26ef02ab876d3a9)
(br 110
(pk 7 21 0x3fdc48dd8de1b26e1d08d4dded56bc99cccbd9d3d92e2c544b27b37cd732308545c75aad78ff9aeccd57396534df733d667d43fcbae621dbad6e73aecdaf7fe7b4b11b25beed519b76761fee642ef25c148c667b0741)
(br 145
(pk 8 22 0x9eb6262dfaf9a892d06eb73e2695cd86f9ab25171b1d6ba16cce68984266931456f77e48b404a2e9a6f53da75ba9dbf40b116d5450cc9c7359b4caab70cda622e72c8767daf2e9552c7313e8a213300b24b769b1b6bc1c87534aa572ebfccf80e734b39c87333a9fed702e8dd73868a6291bd27e7c4493329d67303b5e7fbf63100b4cba37a11b36e88ad6016bd94c8d9d67369a9cba96131995d135212d55d52e514ff258ccfb81dd57aa2a788c1)
(pk 9 32 0x53a8992c53ac7fd110a5953a28ab124edec26d7a4373baabbd67ec9dca593188af581c172363584533a906c27a5efa9db4d9272a1752dc22dad445643baeed8210bd8555744ced76d573913da3d792e7ea9b05c7f998afaf09b7884157425a172a8964028951427de3fcf73d9d6c6d360b89cba5575215a2ab5e22e72d12c8345a94b80b4515d92e2e537bfdde5902a5deb4dba97456e712e96d782fbf0ccbb2a8289cba334b41bd0310adbeed83eee98c31a2b66e2a71ba16ed4a43d2cf3bfc7fae8563588c4c074bd78b66ff144f66215f1a6deb5292e9c74d3b769d6e58dbed446ee10a8473965fe3df5c84eb21c6b2eb5e332d854ec739b39e1db9dfd4175a0c5d5fe3ff9c1b21c5d332dcec7fdacea3ff9d1e3fc2e0d8ad60e53d144f6c827af2dad8cd96cd7fc6313acb6a70393c87e15acaf3a71a26ab5e45bc631ce8a9d8276cba7df5f12166d8d6875125d7583343966677b9c05f9cca22b6de39dce8cd3156c356639fe92c73d323dda4da768a3d9eaa4ab9f))))
(br 166
(br 155
(pk 8 27 0x1a19cd6e35b2e499b788443ea74ec00b5e27c3603718da9e93e07fb118d05370c7580d8daf5709e27db238d34162598c521fe2577e29a5761dd8817ba1f6696bdeb4102d6ce62610ec6c6cd2137692c4799867fb18f74f5ebe16ea3bc27cad053b75187fd539bc0b5b9b405ba899eb35c44d247ad94e021302c642dda4ee7fab9e87fb788b1cb4e5b15ca773692e06dfa080172c103539a93edf9c55c458bb725306c522dcff009c786032d6d628dfdf4528a22c525377804a2b3e139b516088656e7f82cdcdf8c6d2829aaf)
(br 127
(pk 7 27 0xa4096cf68a02b9b48e69e24c94bff1a66775d6b7ec5b3a39b7c5178bae079b0763dda544cc365c55c32f5ad6fda74eb4d8cc628f15c96f4574e8dd452ca2cd7088f679bcba1ae2b9bcdc2bae4f4e9a5da2b8cba92c4c5b33653b10dd523b04c69993ec5bdacef8914e6e636f29d6cf840de31f027de37dd04cd2f7268292ccabaff2d84c377fc1)
(br 176
(pk 7 28 0x39a8b9f6e84ccd8e42ca64de4ad60a8925cba479879da3e2de4f62947fd3835b45929ed9e80a266796b5eebbb41da167cdffad7a5ba29a7bc195149b065c3861a19dbd120d3d2e96c2cd1264b86769f7625f53b47c62140b6a5dbb5e5d1ac1b0c894d64a99ff92b714e7186acb24b73ed04c904fbf14593246938ef734d8f4d2af)
(pk 9 28 0x102c9a2b5eeb8029438a64a18044c62a689bfc514dd8ae12b864ff65111b81646cb2fd53876b586e23346b7f9d6cfb65049a6fa7aeb83db1ae10db3dd4505af399b8ebad44521f666904d8e4282a94486444d2df713db89402829a359c68ab70e3b6678c5fe09fef7093702d420b96ffa931d260cb798e7fe640737a1c39752141d898accc20db1acf975d99bad7b32c9425b3eaf52c2dc7a34bea9dc2ef5141933236b5aa423c4b27173065bd346b65d14d1f02c9ad94780048db7d9214119d15d73996dbe638988df10cdffb8b2e9bba5b169086fd934875e37bdb8e7df524b8580a236d52c97b713a240a3598dbc0b5ea091e139b28a62b4164d15c4d223d2c970d84b05ef2ca0a8a69116da929f0d2d869eed904e69bcda77a9c958a6e28b6c3607c94adc53c278996605dd1990a088b11e1b5ac5ba1c219b2da9a4e5279a4eb2ce746b9cdbf3b99e63b4a09ff4d0710b275e2dcf70d5712950ca2f14778cd1426b9f7a89cb5146fa58ffb275e5b131bdaec541216ab7324b77b95e6f3b))))
(br 176
(br 158
(pk 7 19 0x26f29165fee20a63fff6eccdf2daabb47a1567463736dd149d578df82462a9fbed1459b6d043b479a46f27b54567706c5fb064ba21bfc7a5790555da2d8bfc28ff39b48191ad71fe7edba0a061954cb334a71a3d639543be1bb1fe499bc1a849d691adbccf18a25df2cb1552a770926e6578e62d13dfe99dc68a499a668e6edfdaf41a15af57)
(pk 9 29 0xecf5344dc2b734b668765d479663fc4a4b67f9e9984a75e2ef87f619b48bea31297d6fc29585638c2a4c0caf3db8d39c0a332ea522833e7145e79a0afbb0daa06579ae1bc4ef0ce8b8ffe2b2050ed2e04cac9734bbcd704ed9260adf1bf7dc15fe165ff45448b29326abdda066bb8ab83df6e35954bafb995366b95e72dfb709ceae4bb8f7c330530eff762553f76db537daf25d6e25373b129d647f94eb2b665171b32cd26f7cb713c68668f18a6eeb2325c7fb4b895c64ed67d456fc45c91383494c85b9ee50dcd78d25321a98670b67a1acfcd4a2b2a977fb050e73427da11ebbbf3eef5de9ca5b9e170b734dcaa89a28267fb48a29de696643a74aa06f590b5ee55d9a4155c6a958761bf7988b61cccd5243b6ab593c4daf5e82e3bee796d546fd152895a4bd7f976ae2de50359033f8ff6b66a90adbefaf1dd94fbde8e6d79af9d130872520b968f4dcd7b965b5eefc3d5b214f1dd5cd7aa934ae1bce89e8a26b98cda41ba8a463309e36bb07752bd34bff9c693fc326f9cb6bc26591bb7e5a44bbc2a5c7ddeb5b6bc7185514b484ee955310e135b396d79d6ae10abf69455ef7e4b78561985dda5b9a4d73adaf0c84cae19db6492e271bc1))
(pk 8 22 0xeb802e1665b6d790b6f0f7896c3ebb2c504191ea77466b241edb1d86525d4d9700b8b55dffd832d79fed261daa0db88d905f39bae76a9bab71169d62b8919629da52aa1b63b715d92edd6984daf76b3e0a0ef7e715d8b784be9bd4e4987638d773b9a155fe25e14b1c29a635f4da14aec70cd7ed92c6d76edb6df9f44b39c3a4eceebb763df0cbf3b9a760725c73632d769541495de4ecf592195148da49a1dc14f24f96b12c67c273425b884b7765d28ada73cb7e79a19b7c5b80b7e874013881b28bde6fe12d80b324d5a2d4b005ffce25a5c763296cb6e6d5fdb40b51f40a0b365b51761d4ead6dfacc0fa4ce75db188f5e9cf247339ccc734b4d0526d15a425db8243a2756a0b91e4ef08d22709f67d6e93e49b7e4bb0c5bc1ef91))))
(br 161
(br 81
(br 143
(pk 7 24 0x47f3a5968ac6b12dccaa0b9068a3db4a6d09644e4b8de835326ea52189bd55140b7e9aedcf79e1abecc617dbd7646c75f70d11778c4b273486694dba82e27516f483bf17a134b53a1d114f6eaccaa5f77664b816479196ae8f6a2db090d547622df974579f)
(br 157
(pk 7 29 0x13d6ce3c34e1398b73c3383684565ef53964795c31ed111685c43366bd7453af75e4b2b80e62709aae64f21d08268f3ab48ba46697ab60baa9357d884bd9b45169342d0700ebe66a2bb4de9c3389c45ec4da2efcbd3dbb5992c9cb25b84bedbf2bf2896331ac8f7686626a2bee71bf487489370cccab8f45eb9b4aecbe9558c4fa900ed20c97)
(br 171
(pk 7 24 0x4d4f1f8883ea29559f211e89e23049308cd90e2dccf852a75f5a6e8f41db9ce5f331349ebe9b4ef68b1abce5b852a72c53bea6293dd6ec1ea15f4c625876cc84da69d03bb5bf34ba974b59f4b8429ed783be767c7e63ef1750e87b04b1e5)
(pk 9 34 0x1e78efb12e79679526135a4ba2586ed54da6d7974b6840619b191e0bb5ebb752faa4eb3959485b9ea9bb594c9382550fd835f65f3981ccb70b07468b2e9554557348635f64db4b5e3376ad80c67088466dec9b1d8455db9e19d4c4222ca21659074cc534598b9f2e988c6d33f17defc6e9685336d79949e03290d6666a788bff328c46e75a697d63a65b85a69d664e627b4b5e2767caa5d2119926729fba97ef45f137d552d3212f8b7bb5b4ec76570d13daf0391b483b499baf74e16e85bf4ecbecba630329cbf35451ffc605157d966d5115f7099a46fc66c7edf421ad6d781dbf486a997da7045f6467fc976e787690dc27353b5e690ceb56c043131a9c8f19b54b56d87e77780e0f69d0e94e6fc53384f9738a53e2d59bff59cd7955941a43a3ce207ba27477de17e9c0dec3f630ff7e825e8196b54260753b3eb69a13f8bcfd79af3f77afb0fc4f829a450ab7a441af827377a9d9f5b4f09afb769943f0723f94e523d3ab74b))))
(br 145
(pk 9 27 0x199a1db515c4b73fc7f8352901c3a035526e1db9746f12dce7623153ec5bf9c3da90bef9e6bbbd4575caa05d19f97acfe48962d06ef2eaf934ff2a81cff2a4ffcf7690e6915c85549d97cbecccdeb5c5554eec69fb953ca9611f38f4ac9a2c8c69df7cf8b52610f7a5967cf3f9586058c48e2bda8e7423172a6c9cd790db1af4b0117cbecff76aed52b65ee7c62a2e4865554ed532373a1d2f52daa134d02c19f75b38668c59f5d945a98d5b6267f99231a93481b787e3fd2cde0b8ab9f0364817de9e2a7ceed2fb24c7e475396c7e56779b9645d7f97cb16488cbf7a3556830cd6e175d6470fbc2b3b3eb5840fc627d291b94eb77291febf37a9edd2d4964a6b643bbf02daabb1ff530c5bc4f36ab313f287ecca1d4d1268eba628189eff75cde23e66f4da936aab6d3378cc0b5933eb71aabea1d25ab6b0eb60596e565ee4806894d2ede9365deb9687a561e8c6d89ff1b325d818fd5317694b87943f8745dad33ec45a13a58ccb7034d77af9117d9fec321d363143aa9955456984d125d5391e97)
(br 117
(pk 8 22 0x43a136e31c9b5f763739a70ebaa9ca52bfc55304edc1b191d6e4da9d744716add6cbabd486f8c26a997c84d62dc2eaddf70d7f96e6c854e477b7a23fc623590e134d8be595aa2be37381ad9145a0c41894852a76bd7a43362ee65126bfe309a43e117d8ffcc88eb48734a949cb1116b18b77eb69602cbe56739f964f16ebd8d53486da2c13bd223321c8c173366e2c6df1af5532fb3eeb45294b9da4bd4d9ac7fa882e2b428744f35cff5d17c57e7356d97da8ba94aca4408f69cd79fe1325b4cd36b6f)
(pk 8 36 0x9b1a53653a589d08449bcc97c8739b546e6b92c170672c4b34ebc2ccdefce5b676c48857434da41896ff28b12d539c3637019af4be505c264227e487e5672aeba887bc4e6fbd1bea4663fc2299c0b22c6dbf6988b1f5d41bbc8c2296016bc75065b9767318b548918c6cfd2dfec93797da51290c5f2b5390844cc424e072e9e7afb1b82eb59f13d7a374ed99756e790e85896bea2bb44bcfad8ff6f64a248f17a336f2d258fc4b571388ada117d9f0cc44bec023f3afbc364ec4f4b75690c6a719b792c456e23c441ffc66ceb37cfcbecae07486f8cca4b769bc66bd065e9fecf8cc4f69137b05a7aff3da8a8741b6196ea705d36d784c8f449bcba9712c13bd1541a8a45))))
(br 120
(pk 7 23 0x26a432cf7a894d9681b3e5d33d5a9cc444bc723d6cb6d79ecbbbae21dc51133dde5bd14d7c104788b6448b59dd721dde6ca164b0102b4d628186a081caec6594f71378ba965bb7c82071338f5)
(br 114
(pk 8 22 0x2530657aa47e17d0b7b1cee82365058e1965040a1e6c59f099f166df9d73e19b6312435eb7840cd99e2d6fc1d072437db7928f1bcc96cab84d9024591010d94dccc43a6f2f86bbcb72b9b2fd81d3aee103059f1993a7e0216b3cdf50fd70be6e64db1f99ec701d1c8cdcc22c02332de49bcac3715eb337a69dc8f031f814dfb44818fe74ae64c108100910cd9e56a379b83832e6cf889b229d20bb90968acde2dc93dccf69)
(br 78
(pk 8 30 0x2d18acd525d21d16ad0dfb1ea7437b6e1384ac253ddde6e22da1bf62b128aed857c27122ec8b5992f9dccb54ba90e5d5b37d50ccce28f2799e1f6418c78a6bf609b06453b6c56974cf693849a6e42ef3df5e1a4ac432b82ce0d9f5b998939ac518fbc353a25eabd1d66f12da795c9d15b480d1e26278f5da331b88a8b389af32d6d6b1f5ca90c872bd368939508c4a75aed16bff4a6679b9355c1b99831281b48875b1bedb35f5e9e42ce2451e199697a84bd06ed71b785f4b28f89c34f731b74264595c379b99ecf91b2bbb41be26bff635da5fa4f23f2e199bcbe4f0cd6eed011dc22d2cfe48669b035b3f)
(pk 9 24 0x712689b8413c7549d615db32b248732c22841dd26c9195495d3b77c56eab30b41ad6e1649d6a932c856e6c43ada5bf63b8089f04229daa5d4ca2b08675965c2fd9df01332683f71d795cb4ba4a7969a96712d1309e1bed1a55e258313436de259e8cc62f7b742d06344e5f0cc7ef712abcc90da69ff376e9dbf407f153c4a078b956523e9e5a9c0db1b0e3906eea6a589d8c97dbc9da9c976e797d06c725f253fe577113e5ea695cde4bdf04d867ad70198da98fb43a9a43b325a5f48d8362ba16b8d7efb247d2fadc3b80a765f664cb03197edbf07d35ae4f10b795c26da8ad926c92ed8be669a5a237673fe964d6f12d0e3ae76329acf8e72dbf4d2bb7dd70be96267712ad6216f31bcf032853387f0e99ea5263ef1f7b504026bccf79ec741c91c842c9415f5b83237b7dda9a6300b24963edb0debe394ce874b733dbf2bb0c97251f504f8e68ffbe4d1f8d165ac7e960caf3707))))))))
(br 120
(br 151
(br 127
(pk 8 27 0x9a4500a25eb6640b6fc263526b3d3b2dda6310c9742a269146bd6195a197588edfa735e84c1b7ad3b750d162cf5f62dda11c762b450bfcea96ea24b71ebc9b40b76e38be9ae770b74b736aa45409afbd6a9369296ecfc3798ebba03e2cbe1170de614b69a351c2ea793e8d33ce5995125d7fbb4f2263112b1e8af62685ddf2e9ec1ab58e3116d14dd5516a531f9c9a4a4539)
(br 122
(pk 9 30 0x3c8d257edc2cc805cac74116857e6d906ec5a7e31784b77f80e2b6f87094eff79c0a760747da653b17e2ef8646a16bb470ac3dc11ff28ffa75da3ed3d79c5cad73d6c77931b158b23aa88eb65565c2b7f88eda6bac40660829547e4c95988dd7fb4c7fdb5dbcdc53bfb8e62d4eeb5d50bb13fcce58a588c7753b62c2b9aa723f380514a5674f4ec268fb4cff825bc5b5794479ae72c54e01c28d659a6daf3fdcfe4f5de96c9e655517ae582d71a71f3ca80769b9775a18c533bccdd2b11d7b329be2c554396bd107e192c58b6bd7a3d1cb4d44ca34b739a3e07eb1192b2ab54d75dbeee79d18c4f0fb0d3b157165973bf66bbcf5d81fa26d7e938b153b1c14c5aa994d7365f713af9cea253b9c1f4edcacba579ec99ae4f7dc27d76471386c56aff39962655b1ad3a45)
(br 117
(pk 9 28 0x38732566bd74cf00b15f1516aa6c14ff5b8202d4e1f8d2c98d120ae31fe8e2c56cff6aa24b7c3f702e2c1a2c51dd43e8c817e40f9d7740e267acc62b3900bba2923cc64cbcf238e5d4a82b21cff0ad281f5f738aaee9cf3f70218ce98338b1d7ee7e399d05639f7e0e6b8e30be4be4dddad89e784f2c1d1ef85df5dbfc487c29d2f893ca67b0d77cfc3cbdbbe340b8ca89f42b1f72b733fde415df11dec1670bc88e0e266fcc60a54c1d0577d6ce45b3074afca672f99e3f0d414e74ffd35a2c49efb816ea62ed9aed52d32c0f70a75fb3a8475f1c6e2059598c64722a0c98bf123bf5ec5f1628eefb84c607b5f5e0985ed00eb3c415f7738f5eb448d6da9b2c085219ffab15b3887daa043d34cedab547f765b02d6602c4c1ad6a4f69816eb9a658b2bfc6cce8d1531a22d3a7648eb0ed53efdf1cd3c136bbcf06bcb682bb544944bcfd409dd81ec34e91e0fad944161c41c684ceca798bbc93c7a0fb5c5a7e4c9654ef3ca9d7cc1a7245)
(pk 9 30 0x3fce1fd8f64f4dbbe6a277dcfcd703bb505120b101196e816ea9b709bbfb1a9969df587be50a19aea2eef996c7d788f35c4c822b551c67fa748a19f077e0d5fe3ea8a5991eea14fd82e2b6fd12132fa08020e58b4fcc3b58e2a7b4da18437ec0b254eb5e15bfdaa7eb2c0c95d15446f951efa9bf51550ab5c4e7127852ea6fbf7ee390e30a4703c9360e8f48a02e0ed3709cc8383a7e114d54aa2b275e7350e9fc89ebb224cb2c774aae102dd53afdb5f8b0a983ba3f1ae35cd4122b058ca943b2fa76da88297365d99cd3b0c8fdaf515daf658833d425c667431c2f08173f5a0d56f98153baa3a8a84c454bfac35c8afb82e6c8644ec51cfa9d56213cafcd3aa70ac0b1d814e58e28a7f8163ebe3751f8a5efc809065ecc9b0ef32ffec1739d7eaa74e81641f25539962412c5d468b32dc267f68168af58149ee0a5c2c7759379b02192fa754576857a9cc73ab8bb6bd))))
(br 101
(br 171
(br 172
(pk 9 26 0xe276205e17ad048cdac75683b6eb8977efd75acdf2d96e0b2906f4bd6f5516fb16991c03453996cbe82de67b2240ec3e05ad63a04a531696bd21d1a5ef39cedec9270e68f347dc3e1944955045a0b26e2d7aa280592093d9882777152ebe35ad9904a8a3141259629baa02505d89338544b2403f7636c592b3e6f92e23b662e8a26e9ad6a2b786f89550b8096d477731d9455acee5bd72c40ec240294013d024efe607deca28aaee58b7ecb105be0b824abba05c13345b8b162009ed8b5a096ae64827f969954562cc66c152387c65dd05c023177bf35ea8a0c48e0bbae1f79e2c6c8d97b13b15f71eb9d34164cec59b2d79997fa1d5ea59813641f0d8e16cb020179bcb750a80b1dbcd53ed7929ec1db1a30ee7b71ae783fd3798f78bb9cdafbba91e1c7b236f8aa7fe49453fc8b302d319ef)
(br 196
(pk 9 29 0xf671239c40f8091d187a54cb899977306e9ad1ef6a2ae19c6028d2a85cb7e65b0c99746559d96c7b46e25b8641b4a119923237a86feda8a4a1305d92f8d19cd3b04973ce36d5e60b28a5569b16f36bcc4460f8165cf6d51f2511b02b49c3676a0591bcd4ee271fdc69680b6f8c5af21d1207c4c944e02c1f71b247bf5992291ec6454605dc2ac53460b90ed79bf517e31ef0e6d5b23dc7c1f3fc263b1f1bb88c4619ca7d690e8f829164d8eef64382e180bf310e515d75ab613c585af6cf3cc26858362711699d9762c6f82dcc0a9d62d33e99e6c3118efee0cf5ef06a741d8f49d7b75c459135a9beb382ec5515aa0ecb4584cef6a81e0bfc607d2a31286c0db6829ea75e71384a7eede0351a6c1c0bde65b32057b33cef9d73ba8164a017dedd59df653381e0fb8b16f8c9318b07454260bbee21c24767118bfc37b1b1702c72c937bd7846173fd6cbafdc115a83bf6731edbecc80b0cb8c33e9f88320a134ed29751184f3e052a09ed4ebf081f02feeb66807e126ccc8390e0a0ed99715541150ae7c0f9edffeb999138c40e2607ecef338c7c05c588edf9be6a0e985bd7d516ab57300fcba3e55699b2df0655ab5504aa273983f3b4b)
(br 176
(pk 7 20 0x4d05c779db899e0ba08281f1f199e123cd02e8c1a5568fb8aad6f269896c8cdeaa38a3099c6472ab25b54ec16325184c47af21cb135eaa658653bcb88c77d7895ffde0f56f174529c82ff09)
(pk 9 28 0x2b551f02c6c9872abaec9b0c3e9ddb176e058d2684805db3ec6aa3e20d2361da7dde458605c68a685bae7641f6fa13798943c3a16d903e96db5e097123116317b33214b8e4c949703d817988b1f67b05c1d1f39b4302c47af03ed539bb201e6b29dfcf971be7b16ab5d54b23e12905987d7fdc06e1de69afb92ed82eeb9540fe4d976bda66af104a3a3bd95af1ccf60b59dd734c2e5b09250f267dcc4cbfef6a0efebdb236130f918f665cbb8ace1edd9b880e35ceb462e6bd23f3626c3e82655e9548fe867356a9605c16250938817aaff3167b129e2da7d1beec3317e607d6d811a62c8b3cc1f7b1ca163fe1bc99876982673ca75b9d8c59ec7afbe4c8ea8b134dd1b937dcde517b511ce32523adaa9d933a5ba28b4c5db4d4e92ac46fbd11a749d5baa11ce90e14b77884eb182e55256fb4c12477996cf409c9710581f2c52c70cdbee53fc670ed497698474bb0e34da31b8c4725a0e2c6fbd0f6df059a6bde7317aa59cf6d3131bc24b793af0b17b412eb55ba058c534836c9a177126f5e01cdfd761dba85b5599605ceef5b2a91816b4d53da587b5a26ff19))))
(br 186
(br 127
(pk 8 23 0x23a321caa23b6190081e5b91b7ebee2053c174c737f8e7e66988bc40efbc0244ad4460ba8447331197977505114a8548ecb9ae4f2abaa9cd908a8d5c22f64d39d88ea715410a414e63142c6b2365af30cbd9f726f788a319108bc40ad7394ea9647b771edccef438229ccb2c7b63dbb8c505660bb353cf622b5bace894b35b556f85d63b6a196e804f653b62c72ef3ddb664218c4876987639bfd6b4113)
(br 117
(pk 7 19 0x525b2648a722bfac22b658b88ff1b7e5b836fb9930c4af50ad389ea76ea8bd944b2a75ac63cc8325cf4716f529c8a718df23d4c46fe3064e3751ae8e7fb6a942a17bc0b36d79ae8e0fbd63f3d6c66fc6f9160bbc324ec762382bd814e4eff8cb21c88a94ef11c767ae083bfbba80787c8a678168b1659250b8d3cc7205462a5b867318c7de827b0491)
(pk 9 28 0xe24515364324f1ad048ca2bd8a946b58d6c5c1f799fe17046ddfbf5e07f541da8bf646fcec4aaa517163d8990e090ae158e4a1906de6e77dc8e515d5dfe31f89d94ce59bfd367c0d9bd9cb70b25bfc70fcf79921cff0e323bd8fc2847771f82bf68a63d065ee763e8a96f85c23a50f8f6e605fcc0577c59a66f87627de11090ae14478b55152c982a79c6148d6dd12cec47a6136d5aa22396d979824ae7b4139088592b8a9146736abcc6b53916d9e6c528b14b71e8f63422a30a6b86708a7b1496447ce31644ff399880a723208c113d29cc12858376a6bbcd8b0086446f61defc4a11a78d6bc338c58a18d1cb89e1144b0b546a22707db53da389e1b09903cf6272c8764af30c8958b9ca8888d1150b06d8bba3fd469c2288f51ccdf7e9c52fdc6fc8e3b065ec47c98f74e3d851d71743b713a51be1522fdb5ecf85cff01fc5dedc40a764a7b7303e07c8b26192369f98d3df89f7ad)))
(br 153
(pk 8 30 0x79bfc5a8bb859f1f932a7779ebb10d9be35eaa627db6eb0ecbbf607368d6a74ecb1c581a0f4639b2c47228738e9bbde14553fd8b61e89de4b25f0cdf01f120d272af3664eefb8649454acc9e1cf7eff1183b5e39b7c2262510dde11a5b91a5139264b8df91ccb3e0ae0f42d48aa4ee5d3d932be366407a5039bf002326c9c60e7303e6fee8d0a37e67a9de63e8d08bb987d6ffe37f88977112be3db1be87326157f8b9ea98505a972a3419a3de10e32d789c73fd37c273106436a3972d822f677f898324b8465432f306dde6f8508b8c19275102c2cfde23f5189845ff3161fbbc9469658a9d96ea22742dc5fb65ccba7b3e9d09a9c3e9604ab1b644b25b9d53b144eef4ec8dc40e6cb2f457b)
(br 165
(pk 8 27 0xc583c69b5ce5ba6954b6714f01e4501f34b7619dd1c0b4403ef07cc462fbf17758b5b15d1c994d97d4e96422b0d2c4fef61d35af0629e3b0454107ce7b512a63463bc294f13cf79313daf3b18bdd11755e64a19269bac57b264da3db164f0c5fed79b51c1ae32091447a20efbc0a41c64b2e71640f0c9b4b72c5cea25535c4577b18f6338ff234a0d25eaad031ef11534f654df1cc0422ab84f824c522c0fe1c2ae324c7b6309e45078451a36ea80f9e8767ba25bbcdce192522c7)
(br 192
(pk 8 36 0x1bbfa858f981ea2a5a81ad8b4525bb1a2d5d8aa643b1d4e657b37e71b89281e5ad39d052ef5396209265c4d70a62e23ef47c12c0962e26ba8adf3bf0caa0b8948b9df71ec9ceb92349d7784da64990e0afb9d5cb2b8fa820b956f475ef476a87b2c504996d4940f0292bdbbb165353ad35daa55111acbbee2705dba47c5014958a77938b78937920b8d3bf74b1112b96e5523b0df76d0634a3595c876284c27dd88fa0a4b926f8d5338d3b25f72a89dcebd1ade3dbbd4e46ccb74da4ad79aed56fc8f44ef31)
(br 177
(br 176
(pk 7 22 0x22b18f9c4ab7e37c4487822d4b9644e2c46d226cadf5cecd3b4d39b249e7f84dc4f4c3709684fc7549a22121cc229b1f5884cb764b8b2ff726b791f1121d936bc9ee2b384c12cb89f162c4761bfc412962c4fc48876a76484c12fb9c72e5ba76941558a69ae6b79993de6a9fb22a33bd0e81e4aa5235b16cb945852272c90e137b)
(br 204
(pk 6 20 0x5b052e2c683ba58b89ae6f8528a4ef8d7a62c88148a6e96c8a9d91a9c4e14c9b3a5422a72c545bc3b2563beef3)
(br 158
(pk 6 19 0x3831e9877b08b86892502cd01d2decc6590ed8ee72553db02f8bdd03f44cb9ee760a7cc44238a11675af47df7)
(br 194
(pk 7 30 0x2d823bbcc98561c87425811f7ba03c8db096defdce77cecefc55a3b323623d76fa7b2c91ad6761c129dd174ced37165c6e7f5f74d92ddc4aea71290a40d8b21daf28b279eca76c3bdace8f9cd2cc5fe945d19c6882ec335df7)
(pk 9 36 0xef2f50b5239693471148512d81471b9e5736b0f2e0a4cada0b8c4ba9993ec4075b0b88ec9461be47970638c9c0bf184f7bba9d2dc27aa852277147c1f23a476d43b1fd59d1a77273b15c4e6e7af60be32dd35bf239102a68c3469fde2d139192e9b4e543b25003f81c98fb6dafef33c4bbfc0f01c42d726159f5399e773fcb2573bd1d684e124a61d6e03cb2a989498ccbc477e4cc6b68c23d38df008ef9362fde35997874c0d4f9bf0298fbd863d1aca74703d18ff3196e29452243e6f8a4cb9d915d19af206745a2d4703d532513e1b3fa122d057ad457c6c762e826cadcd794e12a525723a1d65c8d88132e3e1de9d45236bd8ba0a3fc48f981efdaa78945a548bd81432a2344e2c30a46ebbff4a2d3c27bd1ac270f9d8e28551b1c8e5b9874e0ab1b02a764b141fcb992e33b2c9ba7a373e6d14e9bc3b256b987c51f54fbdbb2679613eec58ec08d687545535392e6d2c8fb1eb5c8d945811f9c7ac090ed34f5e952cc3d62fc457a72c98ff429485c4ffa3d6048d9551f3984c6b7fbbcc3c504d2cef73964c66cb147b6c412ac3da88c3e2d9d1fa0e3d38cd7259fe9d715eb1cc67377b6ad3c389a547a0b88ec539b4d3b5227e18db872cb9d6cc892915f7)))))
(pk 7 21 0x2a6466ecd2d2c4452ba0b54338b15891b5f358b150c7e35b3eee61af29a8a79ad01f7f537ede1553d2c22b7efd6308a4e65c58b17aa04a7b4c6b7e83e75c925b8819bd3b4a38f5c70544418fef4231db3277032fa0788a091ad3b2ba0bcdc583a58b15f7269147)))))))
(br 96
(br 176
(pk 9 28 0x8c2d2e91045edbb9bc8fb4a2952cc474e471a8475e9d8d7cd37981b66be9d9327b4fbcc8d3b193b4776fe531731777ef0d42433fbf24b626159da3ddb1c5669c56c916e0464cb28a149ec58d38f5187a5435b987b19271c464566f64a6df195ceb5eb3e0c85399dcf64459379933de506479bddb31d965b1eac5d8ac4d94d799edaf3ac6a9d1ddcce1b624f169e9292e1d9101de9db926493c7c3511d15af324afbc6858db26ebdde22ff8775141ed0315033da5723db1a84d4563865bb81f289d4e5b37f78de1a2b93ce2df7a9c0a9a656381a8bbe4715ca857ce23ef64945a709977b45f35845cdca9d824160d37835cedd06c7ac38fb515684c17169a9c72679606ab596653adb2c94dbbd811ac9b46fd8169d8b1035631f6e8568c0b0167a2c6767fed825540b9922bd7a8a9b6865984d3b3ac05f27d756a9d0332dde733d96397)
(br 161
(br 208
(pk 8 32 0x2247728d60bda6561cf9675a6c968b511723a148b175deb2ea244b8206ed048368fb4d5455cb907f69db9c0f81a441bf6553af1207decf64caef37802cb9059447b33fe76e1ce68f9052d3b4f04f820e6a2788cd0882c7283918247d76b43086439ff39baee702caa26278141c44e7aa0c404cac0b24de4b4d9d65884cae9ac9bb5be88b2dc6a76544a2cb14622c39ff3adb509f0e8d6b51ad1f604dd85905ec557969d8561b0a2b82c550908b9754e76c2d1aada76a9065d9d0160d46a25158ace7306d3b3d8550ad32eee8ab364ee5d35ab9f)
(br 172
(pk 8 33 0xe30a396ab740b3b7f48d5306c3b2c4d92ea6b0d7a0b79beb91c4e7b265e2c0aced36af2bb51948160b8019b72c14625f394d0fae4647227b56c4d30adfaa4d0e4f9ec82e9b18ad09deb72829ec97552230b9ed457c64b966653ac431455a6a2cc1668bfaf03e2b4b0edeb89d8de04972d0ec1715db3943636ac608f60bde67deb2b8620df1a436fd53516e9191d7a5d61bdcc3364718c31a7e5e2e5907d5247e2275bfd15db587186728c71958758515ac422ee2ff9869becda1b01ae3e25f5525907e3e47cedda9ff64c38ff465f5d860b9ffe20d9efba197fa9e3bc9dca61a3058da2b47c2be5139623b55)
(pk 9 32 0x273243e3545ce2b4ec12476d35a6605ed3d8715899d6732edb4d2d710a279166f3644e35030343f6e0952caef09fd673375da972ceae055d20de9bc2d0d0b348707019fa8c4ee5858e51a5f0e7b7b302bfe0196966fd8569bae6505c0a56c3b24df97181e54142c7d65dce467bb3e9a5ad34b3b413db5da769f1f0d965c9e392389c62ed514d827bed407c8c1d6ce6cb0a90a075e8fa897acb4ec9745a5632c12da5a6d1a3e5cf6d4367aee304b4d54b6030559dbf69b9d7a4d98762d82f8d18ae8a2dbbd9f6fa2a854f4d20e5c4745104276a73699b2e20b01677ee8159732e569aa22d7b6483e6d3dd186c7b30d7a7b77a325bb5367420cd4f29d5d9f5ebb75e1182ad4e8c58618b5f354e04f2af40cf72f88c166bf3e7ef9e230d9bd4539ea81f416ab5eb1)))
(br 171
(br 98
(pk 6 26 0xf9d63149f4ecc63521c4e4b2a877056737bbc1725d995e974cb33c2e8c6dbec80e5db39ff0a7302d9f)
(br 172
(pk 9 25 0x155eb34dce1f6191f79e5b8bb83b73154e30599e499745b9f18bcc6785d05aa71003cee364bbccf188be1aaa4d968ec18f1c3274770118bd8e32db38e3730b5c60ac3325543be10be968be83e94974d9906b52b50a27837453cc16738c97ae3176ee776056d27168b382718770fbcd7bde38dde874994d96e6d7c61db321a0ba8b6cb6322a82ecc96e1a49a6703cb52e2ef125a38bd3bf131ac44489d926788b962efaf169de6802b60ef120265007e325d83a43a8e32d297af325b0a06c9c2cf04074c7767933b4cc4b7450296b78e36648e13e6f18974cf7c6c3e1062b7bc5ad35b23974da3133cca37eb42aa89497c934ccfd7f687ff12ee550c6ec555d33c0f82e156c332b78bccf393e759b2b7d73cc7779adb39debbc38b621c10d9772391fe241ffc45d39e0ba2991f7fcd3e738d155a8085dbb7105801e3aa715e876e62d3debc5b77ede5)
(br 196
(pk 8 32 0x432f6239db1f1eab53d97b38ccaeba75be88b3a2d1dced50161f0c80b6cb953b13bbb26db88ecebcaa2d268248e0c86b9c9742c4f6e096c09193cc6837f631789c1d06bbed8b3e048324b99ee7ef0106f11383433cacb92bb835093b2ed116c306cd969b8aa8ed77c9dd024329d18e77763d8f7052c3d8da289496de25cde0687c0fb264325d675141a4ee4325fbdf1912e2f644ebd933bc348e0b7712ae8026185e08aa967392e82e52259a193183e8a6e2475a0cbe4ddf171de259961c77ec477e725c9bda498eebad784f89c17188b4aa4b5b8225e48a2bbde8ec356facf92da6b3817d7f9905455d976aa07fb43525f1107f2d1cedf8c77c9799e80796c554c3f10492b85921f7662da29977b03ff181fb392daf7983a3)
(pk 8 23 0x1f23216da99371834245dba311639a564db326ff88e64c24161b20bd788c34ff88cb78bbec564ea9aa964d327af027548eb6a55cb84a7a7cf68c77ef4d709bccbb958a6f05c1b71e4ccbdda163b5ddcebd21cb73424559d11ea9bbc4bb23a16e7717982c0684db713cb4eaced337ed402ed918beab9227754d511fb76acbac4554b1deee3bad05ccf19fda75993475e8178209648c75e32076b4b14edb53afc40b252abbcf745))))
(br 100
(pk 6 20 0x1da8968c5ec7b220d56e2aa47b822d415f3d60f08fc615ded8aded3648f69637a6f78efce44aed924baf4eb2b9bdde5ada77f545af7)
(br 166
(br 172
(pk 8 30 0xfd08b8649de2394196a751d5b8e53ac333d8a1a46efa899471f0f68edb75206e6cdeee3dfb1059ffc3e9d18bb71c4b571392e7b74b29b3783607b647158bfe2b86aee2da2945b7871ee3df1ed88fd5b1f0e50b8eda2dc5a0df1168c92cd92347cda4e03c779b63a38e20236c7c1b604ffb0e0f864b600ad32f6a6cc527258e5b3c622d6644f6c608ee709b2e3ef1b2f33982c05bb13686cd)
(pk 9 33 0xb49f04ed462c52c7d708c44e6f77836680de513850c8fa22e47597131c53dee733fe2da2802a91ee5af34f5113b75364713dd9f138dbe91d61cb11abb8cb80a0c04a16477af2eb53d19b53b2ce96f3399fffd8be070d8ed2782734b4ee0edf42182682965889f4542c1b0f86c8504f2ef351496c0825662325834011a945e17136a376b0e9aa22706cb1258cce8ef16ed970b26c5cb267a7a75ffa36048eee9b03ce582278640f0151a76079c7d991c68ca9653bbe68577741c39c2b1768349cf4f7309c4de636b027301d06a7a165afd9e6ee76f79940513ad43906818532ab567cb5eb079e78e0379b03be832b12587cdf4b1a2832ed6f28bfe2dc120fa16c7116079c6a21bb63ae7304813044f6c0f37b89c67597388d6591932d452c63e0c872d1863ed06d6c5b2f595dc2730f7cc290c7ed32969dc2b7d03d070e0c93db4d832821207b3da14ee5a9d1a9ded913dbc98e65bfecdf68a0b))
(pk 8 28 0xfc11ee71aa9924a5bbba7630e19b60b314c4639125e739ef45a12a773ad8bcc9644cf5eb1dfb4eb0daa073b9db6d4e730b5fab6457aed33c68024be104f7c7bbbe4b130286423a69db268a045c5450484d3bc981f4f6499ebd4165d4ebe8e6d0171ccf4492e64867e1aa416dd24372a8bbbec700fac0e0d4646a9480b8977002173e0399ec77ac4c02d1d143b035dd695297de110c82201efb55fb03adad895496c902c6b2303d3b1a0d91cb6166c38bb9c4699e0dbb48cda0a45bc4b37d1))))))
(br 161
(br 76
(pk 8 25 0x118b45abfaf7792c17c160f9d6c9ef2225a4c059384f1dbab0f9415afb79afa9039af4d8681da6c34b9cb7a2c50e0ec5f74c1a965897c6b0ad6b2e65c0f8d4635c8e762b82c576f5517a44d35a5f26ed81ddecbb54319a0b90e05faaa49364b3e4509e0da897d6c55cbd22a240e3eba81e2b9896e6f5b54844760c463f13caa0700a256c876995d3b53be32c57a3b1168a09f453521d6c074b1ebbc025d5e93734bd0323c0bcb9afea6f7b26957b43f26ebd351cb10ed765f73bab5466cc3b6ab9c359a1491f7befc45538ac0eb527ceb698b55512014cfdb7d962b45ae5aa64da5cba6f5397d5ce5f8c39e6ad039d611d30895f945aaa729ed186a8f0d75e11499df5289310354f9b6bef42c4aa315a5f738441646ea89115860b9d6bd06ff)
(pk 8 27 0x12e01f9425f2ebc3fef448cfaa816d539a8aa74ddbc324c873d89c54aa8ecbd5d7680bc8734d7bb5bc0b46f6e76eaedde9b9f6e7a8bb4cde4b1e86cd21bb402893192e11316fd68e55496aa8aabd5389dbf03e9a8acf914df8335eed2d24d524b81b3e263d919553b10203b2a431aa69cba69b09e0e5613c6bbbaa13f941610c03ad59856be270ac366a8aa57d4fdaa646451677ac90f69e553ac26d3086469613a3eed05c627cb2f836ea05b548f5e030ac0b5ad3600803365a1723f94aac91ca1f4b2e93605a4318969389675acc72e8655ed1a8aa4b9d67b7697f5e0af5f348c1))
(pk 9 29 0x136441b159cc0f2dc0cde77189450719f5bfb2d8ce8cf858432b92cdf6e86a7e033327e2b76832110b20b798cb1708c3a708d350ea45615ee809da4a47b3fb0344f9162d353170a5da3d2c83e652c4058523f3743234be5a56115b818e425f77941b372d48a9357bb8ce53dd5c461adeee67db00d526581e499bed8d49667af574159bc35c445de6849834b5b5016e8b36fb329bda0d89c969b02c46084d8d9893e578ddb2f95ccb1cbae3bad2de3974ed9a7b8c4cf5e8fc24b66f37c12cb96e77a8825a588d15b6aed379ee1bd3e8aef1397419ea8716862fca7fc2b6891895c9a2b05937ab1ce13906aaee52d770687e44dec71c968fa678c5dabd090afcb0461bbd19c62747c72ed6e966a75b398696e892d7bebc3be6ebc59e0ad25d7a06eac75b3dd9f13)))))
(br 114
(br 186
(br 165
(br 119
(pk 6 13 0x1d83cdc293dc9df298e8748672aab8bb4a90a259a5f0e31935c6e1bbdb89ce2b5d929eddfe51ae5ddb3174659b64c597d76ef7b8948a4ebf65df7bf61e151bf6ad)
(br 49
(pk 8 32 0x2e38d76b4aa34987bce5da8176cbf62a778f518fd3b7e954a2dab0b3653a190347c0f3d96e234ef2976341a6338dae5f1b29d014f274540206b31b227a377dca05f54aa5db8c7a62c05fe573545da7a3157b8469ef5a77b454a33b24c8053623bb129f819ccdf2fb6aed7ebbc8a0cbc8ac199ad376bf63de277a767b578a30f21fde9a612681de80dec7b0a73ddbbe3d876be62c3f73a3579b9527298b8506189f8d3def203a22de7486397c82de8b373a5104aa6854fcb4ca7ce90e1d08ca945efaa77a6bb58b1f958ee82035a6bbd65734bcbd9dfdf2f91)
(br 56
(pk 8 32 0x14bca1e5534b9465c3bea764ef8b26b59cc8d9a632cae6500a64e623637e2ff277ff1ec8d8f197c743196218e679d37cb275be35c374612946ce643acc878ae9e365fe8f0b31911bcbff162d16ce8ffc580fe73cb7d045ab321d3b2a32c32cfcbe8c2b8bfd98b2361118320af7da0fcbe8c7b19277caed6d50f712b0ef859b2bb15233e59cd8b2366143c1737caa9ee26a11864df39a7804aee246cc23513c2e36f28bc13d1e1d042f69a74a2c8a02eed4ffd)
(pk 9 23 0x562377864bb4ecbe6c954ac158cbf76a7adae9e77acc1916e3cd71abd7ca72a6f902e00717aa6a9e95c5a9e23fd832cb2ee687fa78ff4cb0ea26cf7c3c0c80452ef61135e45242c32631ead308b5540257151787fb4c948da08f9793152cd21a339d8435d5399bedabf48a64d3a9bda2362d0d4d07ce66c9beed7ef5789ce0346195786146237b1ff349adf7ace70ec0f2658fe46c8028cd757869f399784f6c72bc0f2fbbf8b08d761b8f37fb4a3de6e1b83cfce58673088a5b88c280f54e3762dc51ee9407daa98cb2bd8a5ba0f386ee79a5f16f7c06032bca5103ef01d9ff7959111b1cd5223dcb71ba8864d251149b2f62a755be111b8d1fe85f78f71bf1089589f3b2a6ae5bbb31553232280a0d8b1ff340704319d11adf93cbdd7a2b4eca8f7df0ac6e22be3fc6ea2d54111a77e5344f028a4b4b7060f689296ebb7b88ce7fb01b89b2550c828dd52bf0f89))))
(br 183
(br 167
(pk 8 25 0x1e44e7fb647a757a356390bff2765bed07d53232b0aff615e2e3256e0e89586c5bc95fa6139b9e4567e15f2a78567a42c8827b0fe456c569bb47a94306f1ee501d29d1888c8c92cf0effc6e0169b2e2d9f95a799a7e93a9d52ed23c8a1f8dc6b87873df4446ef2352343c6b133f91b89ce68788d9c32ff18f768ddf71938f6135918afa9fa62db206e740da33cd381b3d09d5eea2269831ff0f69)
(pk 9 31 0x1567dd4151a858dc4a611547e41b7ec1bdf08e2c322b0ec2b5f0a86385ab3ed306cd21d8adaa8d0b0ac64e371138228dea0dbb118ad2822a3158ad10ace65507c15f946573dddabb2f89c889e76bc91114958b1385ec74c595c229fa60bc68bee38711fa8dfd51195c7822151be4326e07cc7a315845730afe44e192ddffbec9176b16c77f0b3d5faf3c6e2a1a4a421d864e6719a4bec713e482bc5bab54d91b95c2f63a2291c1bef8371ae223c5bac3d688f0d183c292fa5942ce306cbe450dd964a1db79e43f8bb54e1bd108a9447fd0e3eafd07c2942c1b4865f511bbb5c7ee23bb21f8b1f7ea71a9d3b06d9f18689e5865a8c3b0dd7dfa4f2f6eca9f77b779e14bb5a6c5bf48c9e1a90d0f5b8ff43c9e611b8c90e9131845ef82f05ed35ab631b2cfbb8b08a9b459e56f50f4c4efe2ccbb57b47fc3cbb70bb488d585aed44be2a4a291075daca57344713d4e2a7fad89e8e43cdc957cc60ec96889efe43d3adf4aa576aada299fd5a935ccdf63c8a6a91b1fd44418d527af91bb4e35d9ee14a166c8dc7ad6f16bb538fc35e49cc642eaa2af))
(br 75
(br 219
(pk 9 22 0x4a228f4fd47511510f5f3170feeca8be2cca87cfbe5cebe4708bcc5d3cac2b233d3f7db349a321a8734fc1b0fe8a76c617c33346ff537144566bd854ed2b0ed76011b8553b7b23b1e4bb3ec5db2f9b8a945fa94616d317d3d5317c5e5103cf3decb2bb0f807afa8bd64518ebefd87945fc7b3d08a1db19d5c529b419f779e3d8ca16bb4d91c192bef976ea859b45f4751711ecdde55e3f41e230ed44dce342c970dd8c3262a8f11e8d2fd593ee2671762cc6bb2b104afb42aa2f6009fe453af7c94894447878dc9422192b07eff0cd4ca21de1ddf0fd7d7a2652eea38c8fedc2b2abb10b2b2306cd71b88a1f9a0bb4c8e3f5ad6d36bb2d6544f2b0ad873ec5fef8d2442bc78448d44e31f8c8c5837f1323f6396f9316065f2538d7630b4f53a8afb717ef3ab0d8e5f455aabb5e81e592f82b3e1d9aa97c9)
(br 228
(pk 8 33 0x14411372160f01d7e59ff61965edd9306d3b38cdaf60deabb169c6858bdc4a26e069b34bf58c8c7de89ec1ef6ec9905348a5f4f6f861146eda354dd6407966eca21b08c8ac98369e71a76510d23ea36964eae3318bcd5750dbd2ad328ada76149c6591911a5044d3d7be355d46af4da19255d88b923d9bf0f28abc3ed12ed0dcc27763c377b38ddb8b9e5fce11b853841b161f864feff06676ef8b3d4c5fdb8ff63cc5853aa31ff6cceb9f308769d952da77a6065ae7fc3c2a1522d230fa9ae372798d7b9208f554996fd07c9bdad3bbef3ab544607a79ae0f8158f3999435df1ed8f499b86f760c8bc9de23dbfca3a6fb88a0dd8b69efae30f1134caacfbf445056ceedf1c60307b2efb88aa2372c955f)
(pk 9 31 0x2de98d964c8d92a896fa91cb6c2fd98f1efd7138913af6b24e2b64f2b08a4f1b8d67a63df79d8570f164d97b1ae6363dea114f5949e590b59710adcb6c4d53fdde0dbf66b9ec52cb8b5aac61ae48b585a42bcdd920bcf6315eea6697b72caf86eaa06dfc9b7a1bb18f7df17d282f471ec88b7c947940377decf427e5cc2c9752fad852560af883647751b9658b82f5ffb98f2531c8de5cb530dea48e2531ef67eef97d926faecc7f506ef70f0deb57e9e74c619d9d4457647690fdd7b41495f78c83e5b0a4f4d9dd058a596988945b57caecda06f926db326c134a7654790a82aa5b07c9e6b8f5e798d76c9712a9b45231f6f1663c357c9432638299e4a694117817917be38df731beb0f3abbfda1b88bd8170adeb1c1b01e4579e62fbe2fc3c3f71aa662b69d4f45963052941497c5e2fa0f68bef60c4b8fd8e9daa6ea192577cee87bc85e47e511d5e13b0bedc85e2e6936422a30a86d767ec47a9e552b263cf66e3d8b28cd24f4ec642aa76c6bd5db94be063f4864392659396d679e897b7ac7b9d067becb18b7fd30dc8e46012cdfb4ee1e00b4cefda05c9efc3)))
(br 66
(br 219
(pk 8 29 0xc913d8b3fcabdf5301e4e11875a76d3611fb9be42c1b2b0bc0a542aefa905e1d9f8444657761def62b23df08fbdcaa70bcb23715bb7a8878790f0bc548a114f704fb91fc435090fbcdf1580e8fdb577c1bb6469bc7acead5fa23d35d86bea82e2ed1916f17116291c467a0daec39f7b6bd446aa110f89dda754122b89652807beea77697dea90c931150f3bcebda56757688a5b9ea1d0ade82bb63b0acfc3f821145e7959385def663d0f62cc598ad83ee10ed76e27695933ac9d4fc0a542f5f0addec63d8885e22bbdebefcd0f353770ec1505450e8f6316f66ec7afb89dfd4ef97d64c63f17c16ec272a8bcdf5798f11bb5c597388ce2c2fa78370f119e88a75178eeb235cff5989e27bdcce157bdfc23bdb184575a20ed04aac59ec883)
(br 160
(pk 6 22 0x31f6c4437fcf924cee0103f1e08a3ea63dcdda79d32ee6ddf10afe198e0c23752305927939bfc1aea8fbb529e5de4a4e5b1781f796104734e7870f)
(br 201
(pk 8 27 0xe52254d91aa9d8ea986e22be234711fe9ae2118fdc4d56a67b4c0cff3162ed98b4ea0ab55534ca982df0a80f954e5f64fac034f0d1eb241b53847abf885a32c9b4ff365c2c9151bb148e555dbdc1a9425cddc7be0be62f635a164614fb95c5faad5a66fbee1a327dc2a4435cbe4e20d83e7b76b945e385926ca1d1fbd9be477106cb7df270186ebe7b93dd44efdc3c7b63c4a8c2941309b2d3050d1efb47b830bdf753954df715dbaabc371ef1e94306e8f9297db5c79113cd4c96bbf4df11cd61a278767f54c9ddf3be21c363234c33fa29f3be61ea01f0c917df1e3ec40ad6fda75b535d92ebda278360a64f50dc9db21fde629b16ff0df6cc3c5b7b2f89e320c92939458fd0f29c186f0e89e54ff327a88a3ef)
(pk 8 26 0x5da7984fead5671e8366bbf4a9b7ce62a3cb647a737e9ae3f151a779117de269f7c037a6c66c95843b5303cb71da08365f545765762d9346138dd7c0c2aaf8bc371fa33a6ad440b0e6c9ce1e4d250ddde32e57ec8cd935cff4eb6aad4e62b1ef526909d4acaac70ac2f27b1d7c15c7f7854320c8fb41f037b6fd76f7b1429252dc56272798597768049a615fc786a6c466a5b1babcb67f8310755ca811b985c63247c547db14074ae9d6fa6b8c26e444f6c8327703d04028591d0f7ed3a6b9ffdf4537b))))
(br 57
(pk 9 31 0x1f7a27b3093d6d8ea9b154e272395e4a27f79df929d9c754ef3d0dc365111ea75ef98e691f8dcc7e3a6cc7a7f784f98534c929cdc0d6894fe84ff31fca7630b0ed22503570dd5e233d3268fb94b7251a251b86b958aa771bd86fdf5d91c63d7aa998415e51f1e95c9e03ae57b7e9be4a1a5f5d910dde4efc9ea3ff1190b23d190d2192f91f7bfce5997571fef60db263d9b89ffb6a9ef0f11a68bc87b26367248a0f8542b6c5f138dc54edb14647a794709e377b7fc0f9106a6c8dea61dbfcf6e5419793f27736bbef0b3925f25c8e691eb26ed2b96e148ddc7a8c932429d467bce52a4b92b5446be3d93b88d33e7b00f7c27a30a8ff3522617ad8f13277c977cbe64c9c8a2a51c35c91bc3c3bc3c84d3f2757f712dc7f2a2c8ec45aaef8fe687e5f5b63c5fc94ed762764dc4b76a88a2af71ec0fcd178ff1960a54a7690c98feb2f8ff228f4ef151ff531ddc2525988eff6aa16ef216a374f0a47ff17ec3c591febe3d17bb4187a3753b147b470d0c48b5576ef96eeae2afc3)
(br 48
(pk 9 34 0x612a476dca4f08bd9eea72506c06eda50c31f534f462f955d8fbb09530bd48591bb4883bd3ef2dbbcfc4d91d52a7be69b1d048a1ac3c3721e6a0ec65954621e6e1b1144a5da0dc6b1eefb6d50dfa8f62fa14450d2f96e27bb9290b9d37db50dfa910632cf687a6c0f64c07911fa76d577cb74a1b8bee22938271a7b114971796c48c2834d85e271fbd8044096e9d9c64ada86aeddf2399224f16ed254ec140217afb4ed816f1efb2f6d30bf0f3bbe84eff11b0bd931bf511b0bf54ef878470f3db4846f6c26f8ac2160cb5198cb9e9d9be4a71b6abb238ad3c462be22dbd8dc172dd6ab380fb47ed32f98576d51ed6f1663fa803be93cdf223242d6c529272a7d59730d6e0ad506cc363064dda6fd9ef8b3545e230f832840085e0d91c6e02bba6f169d89daa7fb4f0d769eaf)
(pk 8 23 0x3bc9f8f09fde27e1d193ad21f2c562760e9cb279671ec2d5355f73964f06938047e6b9be538bd8a2b25d7cc591a162048e6337c02178afb45f2d6398c7fc4465bef3d02f4993b0f065bef9c2c708d68ad7dc457ad494078377c697f0ac5e13abd6dfe30c3b5ea8a9d7dcac53f8fc0cae46d34df31fd447e5df371f72b778dce24e445f08a74196715a2c298402f8de71e3e5bd9372167d9c631f6539276b1e37c7b6a1a226b89364c2ce315e2a69fe5779b60ded86856b402578a26e0c7db961666e1bdb796493c076b50dfbe42e7663d6cfc6b9a8c55aef3086202d203e57b)))))))
(br 153
(br 136
(pk 7 31 0x15d6a299c81ea9f64c6ea7594a306ccacb96eda973d86128e4250f983babf968d5a9f967a1bfc647aa4da7f54cb731a9c19c627a381f2ac389c57a25133c0ec59b4b4a7465b8f48f1ab267fbf5edf70dc6a3e250301cd48a3d9e4e455877dda4316f3d3cf65adae5cc5cdc238fc7d973ce31e867512d3fce6daaed1fcb8394ebe1a39317ce1be1c4a56734bee35ef)
(pk 9 34 0x1934ec3e1a25f6e71bbc295b64f1d79168b20e9362c903d2d48f81ef2e2da3ecb21983845c409f3738cc6ef7147c7d81c2bcf64c0f3fc4b935301d3897f4efc50c51678a78c9e2d4e3ec91a01e8e5c0761a9d18c346615b2bdf9603a7fd932cb15de1a63e3e28db47f25fa6d9d8d700c4f823c360c9e441f8fb24079d80cdc223391adcc331cb56c0f2de4b16b39b9b58afd2dc8d4e1a4e324c9ef2b9b8d4ff7ebcf53b16061abef600ea8479cc9232291f5b0b41ceff24ed080e1f01adcca3306d45ec33bf4b13bc5f4da06ca36b09102877f922cf92ea72dd13535e8b706ffc0ecba77860c3b644343ebd0323dfb8b3c93b7b4647c4ea21a473f09cfff0d4ef3df73646b7e83e464ee8ea87b8f899028325dc2cfb557a5baecb258e1a76cbb144e075386b8c1a6ab6b4866efe70c2ed07d9f0ceffc6642356a968fc8914a86e0dc1bda16c081ffd5130b54d23d250635b8dd45faf631b48f422b2bb36f12c43722a763de286fde729fec72d3b96544c63d2534a33bd1cbee739))
(br 165
(br 192
(pk 8 30 0x2b3d4d149656526b8aaff09f13e16417ebb106c300e7f8bcb42e13e1e5979e524f9be6383ed017bb61008768bde56ab89acf9dfb40c344084f853e65274fb2ab94c2c7db1b4dd181e0fcfcb5f9ab10b40de468ad286e8243dc41c87b5c3eed8177f9fac20792999865f252c56c9e23ed30a388c3fd545e61a22db882f1482fe57905f0b394ad19c4cc0627c9b570768e616d67657843b1852ed3157ce315c66b635316fb738adadd7a16d14a5b1f92af58e5b819fe616d4d718f88d004ac47ca2b8ad44c2639d8291bf7dec0096c020a7f9e5995da6e6954decefaba50c7d8f71f27bf41769955810023de3dd99ec8432b91e3505d8ed334a36c08fb3155789be71bb01e7bf24413bc5958dd19c64a27b08f2c890f3edb511b5d87ef)
(br 198
(pk 9 28 0x6b81f2b0ec32b9858b0bd188edb14460bda63cd44734878a4465b9291cd75f4f1af3b5d8cd44b3bb320998665af5b1ef679b6e71eea4475161945edce5f43b2a15bb6048798767462d957afb4c264c3b5b3de2cdc239ba8abc3b3e24a878d434af2aa79c6a29d91cf43751ef15234e1f0b13d86543dbb63cb666e335b61c5b17a09a7cf46f9315f1721e6b93d9365817b4b6c28ca9ef228635b4742c2f0045223c52672a6d2dcbe4a7193789de9947c0f6a8cce6efaedb54ecac2795897886b9c662d3738944aa3708148a7621e85553bb1c372d7ecc2d0daa22b1ddf259b3aeff13dae36a55865f1e87690ddf250adeb1ceeed9d1b56d45c2f586b88183b372c92b9ddf639df9472b68dd8aa2592573856aac7f23b40f3b92b94196869b4c62d3fcfc375eaa7df0ddae2b792cbd86e26ad95c580e914dff35cbb4c8170eed3dbd4f7910e15a8caf2b97c8ee2a903114f6b1)
(pk 8 27 0xed1538d76daa165f23b022b2a98c4a01fda3d93f94ec5656c63f97540756ea231b698be29ca8c8862f9534add17ce716af9176d52391d2b233d3f7bc3db4c8c8e4bca551acd23d6b80c8db235e761e9ae2971d523e14d76995ec9bd6512271bbc9eef98ba391f0df247dde9dbcf77f0c03112a1b8a4a5f738d573955b9181e6e3949473ce81a66b31b518db8b370dc67445ad2fd2437c6a9070f53c57aa659ecaaef7ee1e1ca8ebb738ac7cbe6b8b51ac436c7c87bb4dc8a00e8cd71ab02bb03394cd8b9656ddbaa2ece37398cae8f9ccc3ed03c56c5cb3aa7b3176b97d3caa2f)))
(br 177
(br 192
(br 166
(pk 9 25 0xb11ae63ec4ff1f48db2e03a66a7da827fac47e2672e3eab94ebe9d9939b0a04ef4eed25c44c24f29d646bea64d8f29faadc03b5f7d2c5ae14fb3eec47d62cff7963d047ecbb1cbe0229d6b48075bed53a8984be3f3fd3b462bed464d4f6c1f16bfcb7349850452184ff3177e2b63a4f1f98c0c0eb44fed209100f111b00909686cd0e876a711ba91fa75453b70f2889754edff9848b34f787776f1094e164e75625f26497a729ece0f8f45f2b233194e3b9fbc8cd3606023af697ff2c3d079c688ed015b87e7ad051f63aa2874da9d349fea9012d62c1fe51dd8b33c217eb166122dc669ef1cb76a435b54ba2df181ea73e39b5e8fd5c4f85ab62b24b828ac94c791d4c0f30b26225f0a58a4e3f80f2717b37de0ac98ad8a148f4b73193a2d270edde6f0503c7a23b64c8526362aa7c6ba729c5fefa275edc9)
(br 171
(pk 8 22 0xe247562c99bc66a251463d00bbcb73182f76bf41f3fc29fb675c91dbaa0fb891d3789dc6752dd9246d59d88d929d992943b008f41f2dd3c5a6365cff3b5627693d6df79a2333729cbde8e0fdc69d9c754475f7ddca277780576c92769fb507dbbd3b13b6a8fbee0fbf6db087abd1f93704550f9dcc6ef7dc4e61ef84f5b4ebd69a7e5b84b555589849e6923befd458bb44f85b6f160fb71718fc9e5b9a75402bb1ff946fef9935f1391)
(pk 9 42 0x77c4eac5fb93269de9d6caf7dc87cecc23166e4e43a457c55138aab1257dd1f38cb5cbf961ac2f29e1e8f9c7673196e7eaa69a1db94b0c0ab1210a56dce6376b94d753b6a4d377143a5b9c68fa777605f761ac9df71c7f2e1d3bad88a9c951f2dce3c509490e9ce37dd1f37769ae6fbf2cd2c098cb74ec8cb15b6f1a5fc0bff53b2380e9aee2ec5f776973dca5cada9298d1f5396e7f4f0de6c4ed39feef80bc49d7f2d053b84f92e2df6876e5943ae74b577c0f36aedaae527138d3b81ec5935886f34e747477f17d71bda49e6198beff28ff3bede4e5f2237fdc59879931df0cd66fcbbc5cec17f1f8b611845e30a3ea3d18b370ec7a615b604c65baed3b3f85f4405588dd92b297b73191d4e469d8fd0ff231e619d8dcc61afbea747c359160713645b5dda3f3cb3161f3fda6a21fe6535c3c29f09d1bf5ca233d3163b29c9d53b9d8f21cff62fab489df5269ad4e75c307c7afd2770f008769e13876464fc5ef)))
(br 210
(br 172
(pk 9 27 0x2a897b40f23a476d4c5f94c65d87cc207c976d4df4f2cbee63d766138aa19b86e4515457b14d309cd77d44e77c3e23c8a4f7e8b7752b7dcc78af28c7ea543115fa337ac57da751b562f67531fb472d6efb845371ef9576ef8af431d457daf2fd2c98db51bbee0f88a7a07cb109716474c7855d967898b557dc2a6e1b9dbd53c6d2c43b4b9843722ffeca2dc94c5f6857d891b3093df7114b3aa2dc272a8f4976502dd857aa763ca611d78a785dbb2808edbb6d0add42e75fb969764509d64ea6e5b0dfaf91cb2aadbeeae163d40c636d1b953a2d52afe2382e07c2a9e6e5afd87615b68574dfa5889e63750acf6da37ed395c44f72a398d1e7695c541f229864f2523f90f5915ca2a4f1f7d754e5474ebf72cefc9d252cb487923ac5932d34bcf7dfa9b5764f07dca3751005caf659138f67f796f31befe3a3cb16bb2dd62477291d1b84edea23d7dc6fed1bd3ce202d37e8b9e1fe7)
(pk 9 35 0x2a6d74db6a1d8502a9f1acc2fdc57dd6c0f37d14cd26f1fe7a2363f7dc45bcf6d5edd53e149ae27c3de2e970d77fb16a9b1e76514df70f8d7472cb24c5d3bef43c4ee75db029ed50ecb9493db52a63e1e37dae139ae07116b66fb64c3f68f59721e66e2c59b88e56589da22c652be9d3b236cb9862b557296854ca6f2d62a789c589532aadb29689c9e359142392ffe22a77f7195db92109953b6dca27604da2296a5c651ed2ec5ef1946b3730e7b279fe37365da7a63cfcb2a1aeec7fb8cee3ffbc35adc58b64e1ffc2b927b76f31e7a63e1e29cab958ef8ddf65d872c4c26f62c7ad264f68ff4a7dd95c79c5a639a4ae4a7e74b75305d33ad667b9c05c71db34ad7aa474cfe5925b374113de592719ae376d504d223cf5549b7a03c65b635c5b2e3db88543d7b08ab108a95816485789a8dc0a5636dfe2d1fe4505dc4af348acf6c201e54bbef1bf14ae25d1c2af12b91c45a526f2447e5cede7fdefc7b308c7f3914ff15a76667782a9ed2ef94ee17b07b2b6d6225dae271ec4eedc91a754d55b610b5624516235decaf571c49e6bbb5ed76d57dc4e22984af179ce2764b793b01ab9b8bd7b3321e336d5f735cee719c674e2c2d51b8f5ce474b8ef5))
(br 216
(pk 9 27 0x373cf319fe0bb4cda0fb8aec0edcd7594a8a32ca36486fde4a71a9d44de184ddcc31bd8dea58a51e20f8f42f02b246e7f81e6f6d4d2c0b89be3335d7c1c17eabbefb8f20e2a451ded50719b88df37879875893a714ed1e228f7a93b2b06e5f33717693dfb348f46b7e91efbb162b18ddea74a19858a271984f87e2ec9713173729dbc54caea89e564d1da33171dafe62e5734de6aaf93b2a2fe48d7370ca54565f0a914cc2a0c22c8f17d4592f8ad3b03ac44f114662f38a76e53174662e3b3193b27165c675c983e87bd9da53f78dd5f860ff35bb5dfd44d8795dd42934b169db5487bf4a8768c9ba643e89d4dc775f0dd3b2709c45010be6e6cbf2d7647bee3d7e8e3ebc47e9fa451e8768cff887e2e3d9db02ea1bf10ab1831e48a0f0a8b7a97f24efef8ea541409b955df31a889d2199e3d3bb79edd5e1348ad32d512bcded546b1e7)
(br 166
(pk 5 18 0x64d861489d3a730ece351e2715b950c7d80e8b7c3bbd3b43cb1)
(br 190
(pk 5 21 0x2387bdbaf48edf98b37d535cb47d0dd84aa27729a48e719539ff42f77c56588c3de3d75)
(br 158
(pk 6 17 0x8b862b3698647abc8041fd5232b8b7df5713197d44b7769bc1fe70e32298644a82bd4be2b07e9c22ca618ad5461070561ffd)
(pk 9 31 0xc983d3d1b950e8d60ac93191cdae525cf1396ea738cab6a30c88764a61c50de2abb73171f72b93252396e71e18454637f10a88b8a6e61f7ce7a273af86be1c61efdfe1157d8e88fff51196945f331df5f516f0df16fdc3ca93d13c9a571eb0eff35d8b5d9848ee2a72dd443b2f8bceac58f494d943cefafbcb240f1ac23bf3269cda76e2854dc35b0e9e30cd6c51392889142bfa110f84fa703d35e7aa6c5d9307d0e98c4e1d8f51856885fc393c5e13854cdcaaed4e633594ed217845fcb14ff74613e2cb22dd4e9e63dddda1d928f41c4dd858b3647d81efb9543c3b1e9285f44370f90ffd18b375f1feaf3af7c6f7095db9e2293cb77698c02fd3a98f15448f3ea8ea5baa60791c2f25ffc3b03eea6f0bdb9e4c81e6323aa646cd95d852e30768ce20ff287fdf389c64e379e847f422caa743cac63e1e3f61e5cf1e89f6fa0bdfb7292e79858a9ec0bb5c5b52556ac962c37d53163b239c6733496e25ab97f4a86076edcf05e82bb62d4c8eb296480532296f864b919b8ec43ec973a748ebb078b69c4e7eb09a4e32a618dcf3d6e87929a43b38cee3d6f1ab6dd163f2b0c254451ed177c1c6197c3b1eb9d189db5ef)))))))
(br 183
(br 192
(pk 9 33 0x30bbfdf63d7ab63318b1c9cb9e2bac534f295f7699a7fbc89c7f471ead2a73bfb472a08cc7193f15d973c55c5a69843b7e805a6ed7783e139bbf81d93b1f971c60766efd53bb5927198137f12703c504134bfde4aefb9cab700b1553318ead376e3302fbae7b4c1f1bfb4effe81f7ea17de4534bd1d9f61a4375dd94f51fb958aa70ecebdafd009fe0f9ac589dfe51c2f32622e2a72dcae4737c4580dc5629a695f03e21d372fb16474d6943711aa0b26077e93e1e594bf4b172a9c2813ba09bc6ebb34a308d7e894e7a1183c14a554d45ca8744a3f3f955cbeb3b7bc779fbb17dd27dca44e53081ec5b696d35da3f4216f6c10e285bf2c2815f47e8cb9e4af266526d47d338ec718c0f10d9a49c6fcfdc2c589ccbbcbee271dbdb90eddb3e5b4211825b4a9726919856e37dbc770cb2765cb103daa87852b49ade7ef7f7c0ed68bebee01251496e2f13a1d9871e0f96e6587ddb08b8acfdafd3fd04cc70b68b5127aa6f6ee8b465cf25116fab63baa7fb17689c0f25cdefb9c45ebe561c25f6a9bcaccba3a32ba9d45f70a592ef43c4f3b)
(br 216
(pk 8 32 0x5123ca8f4568589c2baa0d8425584d6c538d8647067e3d87a8ad047935a538c7ccc271b9647a0d92e04138d6a953b0fdc3780137ef06c0e22c578f3fdb2289bf680a6debe159d8ed9a2f3a83277a623daa06f8c872561c56d2325848a3ff1623622ac41678f712f88175ce66ed323c0e7fbf66906df762e1e1babc1f1bd3c59041874b6671ac2b4bb0a432ab0fd50f4ecc923b0d53e9e30c2bebc23598f54c35887a2c6755c15eade19933cd638672d5f1d8aeca9b86987a095dd5a6c998c18f22b61008aeff1bb4cdec70343e89aa13f84023f6d16a9f3fcb3712b4cea73e33761cae6311529764f33c94d2d516aa18f5edd93712c48e709597c7657a303095b16c7538557d522370f0bc9b762da9f37a788ec99e921832ba3115f71995e27fd)
(br 210
(pk 9 38 0x2ec1b21d34e2c9763acf909aae6c71f938fd168b66c4408fd936a939fd68df8716b16ff0af95e49a8df1388b79562196f21b553956e729e84a72b7876c362c58db4d2b037fad43790ad73cb6b72d89c058e9e573cb29f470ed4f2b7e804ff69f42cdea961fbc0dfdce26e442ed84aa8a6516c3b4cb9e588ddda9a5722b672a36fb8567b446b364372289e3f8976f158de9e5a4a442b7f8ec4afc85745f71bc552b69269a7bced6c9f1db3c9beb6ed11f8f7b7359de1dcffefc3c90f3c5f722c271179811871e451937fb896e2b329c2f23faab949af2b48818b58b6f08b08359a2f08f9e251157ac7a8c585a2f894595c0f0d51c409dfc39bcc5b8929b9101b236c471ba7a167296ac422451e9b2fb87c0615f7e28de270520d4e4704e4bf5ef1bd6277914b2308dcb20dd126a5a89cc2229c6c31bea6635e9d51c5665a9d875176fdc1f7e9508d94eef33c4ef3c171ea088b253b9bd3aa96abfd8771511bf5114cb1fe660fb4dfa2b879e41c87beea33b)
(br 151
(pk 6 24 0x3ee9e569e4a6cbe3712c42b0b81b9948d6a77290f7c6c72c68bb4588a9147dc5735ca4b128a50edfbe44f0f98c03aa239d9f76aaf89cfba38beaf)
(br 190
(pk 5 13 0x16717d18ac3d6ccf1a95faa3ec9e3d2c5fa232b)
(br 136
(pk 6 17 0xebaa452f9d5c60fa898e681c715f08a1f31bbe95fb12c1354f4fbb482972b26331f66f349ff2b01e22fe89c468eef)
(pk 9 30 0x2a233367c27aeec22fbcd03984292b0799cf62c89667fbdb879e522c5ed166c95b24e33429538d638cb1119579ebb113fc4d58f10ac7725a7e65225cd7d446c7aa5a4687586b6ea5cf34ba2cd92fa589abda565979e2a14a9f14220f92ee52cb0ef3c97be117290a8d6e3aa1172965b1d5aceb4415fbd48570e75ed53b78b707c5a2dc8a1d461da8cc656e2b116b647f3363a234af3c473576358c67a716a86df70a54ffa00244fbeaa6959aa6614b1d8753af8be0da2de5eb22b1ea6ca9cc6fd7697c02c9d522822ac4452195cbe0f805a6c5318308abc22f2c363a9a6142c1b54803cafa2f16f3d76332c40caf53a383b57d2b594aa7dedcff46e52875df25a86d8aa961d4e22f78d55f19b89dd761add40cff6d1637b18df8ec3e07eee897d119141ac1f0d6c6bd0ce2295f24f385d70c0fe291dde23fb9c63d252bc44dc0dfcb7aed0b0cc36c75e782b42ddf22940fa7b0ed330c949ec3b4d92d3e1df6846883b17cdd4e4a719a6371167f53bcf03c9e1b0ae883b51662f0eed64ad16914d26c8d615fdc25e2f3d46f20d15b2a18b0d9590b6f27fe841f58faeaa38b5786f1dbf44515ef27)))))))
(br 192
(pk 9 26 0x604dabbeb16aefa6fa764d073aa784758c2cd5ec4ef80984efbd8b111e24a3da3088de5a4a47bea5c66199872401ef13576476d5faf2b16fd0b6492e2d2c51bbc37d1b0846ed60724ccc58b1c32112e71dd9be62ff5d8a166122649629425d18ecf2c9011188b2c5eed88e2247592ec5977dc47da5d8bced0134b6a71a9c3ec8e9193db50a5d8bb49402cbac47764a76f6e27a3bc58a388e8cc58094ec21488c7676bda1619bbc8ea9fc977edb8b18254f5898d45f73b6d89b4737eb5d4b138f29bf692dacc9bf5a0bb4c7cd229d8656d754675111b51dd80f9a48aec8fbc690bd44ee12fe48f0743b257f8d305c4e0fbbd2190e073fd1d3b2c4433bcc6020385f0f11b0d405ecfc06e8bbd6e696a167b06c3db0e4868b0f93c63179fe13aa7d7ca9f99c2d47a68290fc864ec61bb4b9da7b2d1618e77f18b2954fb9677de4d216b4f601714867e8cc93b295df0b725debbea2767a0f98c4fef6d51c53868b4ce6aed3b90e5a3bc8623f7e690b7b4e955cab10fc9b0fa6985a6c581f13a16d571a9872ac70d8fea13b177609c3eec535d4b15f3eec7b94f42c7abf84ae323baf688dbd88e43a4fdf03f443f5db191e1)
(br 84
(pk 6 19 0xb46aa33f5adb5399fe1edbc8e355db26d98caa99cf8cfd9702bd817e14661fdc47274f2ec4af71f13c07d1b3087b3b46c536ad62743abbef1eccddf)
(br 75
(pk 8 26 0x95c457a9c519d7ee06d2faac9318e538d287c0a771108cd613a98a5688bea8819eece364f5769f630c3fde2ffe8778f592fd7685e635f4c9cbaed9346719cc0f962941b4f357be1f81b08f687dd50e9c5c6c981e11c577cb172a380f899e576934a969164b8b2e2325d93d5df6d1a665b880eb174f3183ec9a6cec17d1ad7eba2c1777c3c77ced6d6b77cef86ccb9fa1ef62512f7f7f7a543a0daec3fffcef6d23c36cb57296aaec992a7f23aed7ac63ede2cc6446d1f933345b4f4d6c8e5bba2cb89e517081e1d8a8378b95445932fd6498c1f778a447fb869eb8a75ef9d4aafd30bee9b3b3561f1f)
(pk 9 30 0xc5c4f6f6291d3beaef6498c9a4d4f2c40f23ac93798d6b26db25d1802c938cb72387c54fbdec37cec29629b4b7239dbf72a89dde85b2ec93d98c1f8f9aa4f09f363e1b1983f277577df772a698bb605ef3895484df658cf7303e6fb8b72ad6b673d338bd8c7bbac467b16ef92e6367d8da43411537caa013d8cd6fb4b65b9a7310bb96e4f876b5bbefe03edae29a5da542d8a5f230ffb6555e828c50537162aefa64880f3da762f0b6b18ff296cfa6fa750462754daa98bfd13b4c5169b3fcfcc5cd04b8ba996e16fd4dbd937c447f69106713b793aea6ca248f76962a9863fb7acd0aa44d49bc9966fd3fcc2037537b0444f1f6f76419c7eebdf11c4ebe23e06fbdca4eb17dab644b3309deff0843edefdbb01f1fa6bf458db1296fda44b30270fbb70d9285a74d90cee2a2cdf3a985924751e07dc5bcb6f607cb1364f64adaa16ff1aca19049947dd7ee5dba897b5faf243ad9daf65f333f4972e13d7d54fa8a9d93176e1b13cf576cbba9ed1b281fa3778d2d5eb870f)))))))))
(br 108
(br 186
(br 117
(br 136
(pk 8 23 0x364ef475a592e9b2d22387cdf8d13217a311c4aa9f7964e431f8c10c8eee6e9df760f919f5442b327de0f9c6be1a8691df739bcce3e10688ebfc439efa477e9b22393c0f388d46d52283969f13656b0b97623392382e71a3e2ff179b75d5aa6b9d70e193f48c32fbe5cc65ba89a55cea75bb2383ee2a2715f399ceef69a711dec73a32f87a4538dd4d9798db6c197b7905c3dfb8c6467b7dd7673ef37)
(br 151
(pk 8 27 0xd7e26e2284c115af658d77ff7114c63d77c55aa8fbcb23d6c6fc4d443e7b732d9c97456098e6d70536645685a7846f8ee845b3bf4fd17df71aefc13b62b9c9ec737b2b3a3e9bec2865d5a036c864c9813c9985877c6b387a0f22a9d0b5171318b4adaa193d8b5f19b8458213a6ef6c315b55d5f77eafa31689efdc2d8bbe35acbac5b481b3a59d3a6e274dcb68b919763f06a379dc58e9cc2623fbe45169583ee74642bba34e2f4c0dd7c5fc37dcdbed298c2b2ffc6ea8d8b944fbf50c93391bd3185d93efba69e4c0ab98a445d51cd8c732337e27dc32a777c4562e85b746e05bc28d7c560fb744562f67151306f6b8216f0a16fda0b3272cd9449958bb617)
(br 101
(pk 8 25 0x2bbf029ad2a4ad263bf18b450d6716831f7ea13ef36fb0b8dc8f9141334b160a65bb89ac03f8df70ce6bb170f8d0f7f6cc74942861d8d3df8637f999bec4a7e9146b6508fde325d13ca2565a158c8aeba3710bc32c9fd448a59c0a6ba4f1162dc48e372d3197d15f3999b68cb6cb8dc2603f8cb432577b2d67b823982e511966ddf9854e55e653b28fe2b5b24cc65a228cea2795a39f7c33ee31ad1a2c856895e224a49e3a2d4eb7ef605cb7f7664d23d62e59538c88c326e12373c8d6cb2637785222fc65730b5e3d91824b2c582eb461826939)
(br 96
(pk 8 25 0x1188c19ef0b8f5c4619cb4622e5f30a16124f1eb5e5719184d605f6a15bab64ebc59404b29a6333a7386730c521f17da62aba2ead0b42419ef030c675a41965cbbaa1ab9814a369bbcd2732c95ce4158176539b0c8dba96832725d65c24d235dd19746730c9b88c46d977dceea22e0bbcc65e25a5f42b1430c9a488145cdf3277096bc453aca6cb751f0c4e4b6f65df1de371913399a43753f98be355d17469395a1bc17b)
(pk 9 32 0x4d8323ee70c574079591d6937f184573889657a37035f0ba5f5a2d1b306eb41e6d6bc85120b94a66cd3f8c31595ea9c670bf9931e18b4c2cc82ed34d8f6ba3b0f8c2e1939a6dafef1cf848ede24731bec6a132dd44aebb1329024aefd91e651b8535b410d3bb1f0c83ed52366d512fa07bbeea7323c1d910c6c5f77ee1266415dfd33ace819dd5a7789f16dd8456e194269cac450b4adde4a5f4b2651b98d454e8c2b0533481bbea2c6d04446eba159bf358aed282d31a18df7908525d1e964b732813ef2c9cf74246e46048e598d11187a5636eed3869df57417b23e0c42e5619365b9e85824c604ba81ed795c34dfb9fdce7bb1688a14c5ad2027a864c66bb9e9d045bdf08a6e07c4dd1881df388b7e575dad18d3c5a575cf16db331b6141199a2148c0631078badfb9c8c261713d64755a227de245a6283c46d4190689ed766e1183c1f33345de450b41eef6ea88d3267395cfbbbc474a7a8c41db8288b93cf6635dadd3957f3e32d39)))))
(br 127
(br 123
(pk 8 26 0x1cb097bfcb2bcc26e7316ef1b954e472c2e399f97d3168d2ee85285b9df7f27300aedc5aa5f4d409ea33f7e1b9ee09e43e9c99e791434d8fef6c58aabea0a25ffb7ed20fef752770a12e2f320d0fd554efbba8bc7b0bfbe1f8466be5d4f722826be0d29fe593416fcf6c5a246eea22e2795f462d3cbe8d2aa133fceb32232286a14be547f29ea4762791c8c7a137782b846e350cb75e667b7e7f3b92a0b16a9d3)
(br 115
(pk 8 24 0x18e5d2d05c7d2ab4dc46985caa3e968dcc62f06a47b0747dd31b2f66647b3eb9801ad574af3ff3d92377019dfbddc4aa0bb54e6278b3264f7b153647ad51cb746f8b05ee62e911b217e9a4f8fcc3896fece3984dde0bf7e1208bb8be46c45ba3f7b91c12943178bd6bd40484c2f5a471cca833af8e5863f693a85e4522987d5b7c671d6a5de2d122d6384ece373b967b58268f08bc4aa0b98b6fdde7b1b995cc4777b0dbf3f9ec26d30f)
(br 109
(pk 4 6 0xf6a988b9cefe5f2d3)
(br 113
(pk 8 30 0x154fba7b1d0535aa93166c6eccb17f22d1d93bb7d99e33c50c19635b7fe5d0cff2ca18b8dcc4cf3956ad86cfcbd8286652a8d6d3155e4c7298f254f2f6d3f8cf21569ea79228cabe06ba8651cd33736429114722f0d4cf54b32179df94cd2d375116a63d9eefb91b9c4439ef6aaedd4ffc8a5f69a50c446d3c74c662e95c47bad412736df65f34d94cf0d5cb1e7e4171437fe5de108d68670ef7e18dad35664f656b12b9868be134ea422cd832cf2e9c2f3df8e1d36511b4ed9c2f637878d3692ab7d365e6b62282e5d7508a6aef6fccbdf)
(pk 8 24 0x653fdfe4eaa2d52a715a54e7134db4c230b1ba57142f6383213ec3bd9dff1e3a2d3cf78691e7309b4d36310bc543fbbc2985e3163be3e71d86def3bf1d67824c50d8df796e1795455f18c6247bef9de397e5a69b579cf04c731450d7c72c892a87b9d532bc47230d365baef1cc6bf19ca9b2a9deb61e277176291f23c8d4627d2ac13be2f39049f2937d989b2fb8f62a395931d7f3198ef3f939e085e5fc3032d31b33add277a89def353bdfca30b5a57ffe3ab4d6bf5536ab3293edd0c9fc31ad220fb8bbd86257b32b62f8c68b3db96778c597231e9aed56e92a8baa8baa6192ffdc3518c49c4becf4134e1fbf10f274ab8beeb5ff90ffcb21e7243f9c2baa4982254f6cc9074d71eb55872656cc7265a360e5ffb15cedd5a87e2c7b358457d1b5c5af8f6cf54d86f7)))))
(br 137
(pk 8 25 0x15222126534813c204e2efb8c7c974cf24d04eebb39828190a5a695f6e81273029cc6b5f34b8b0e8f975ce22fbf5024c2632c8766913a163538c021307c73b6ffd8efe1fc730aef23977a9d7547f3584cd95b6397d05fa2707c8a23e990482c588cdcb7368349cfe158e8bf45ba79ea1d928f4738f8af865d2cb9cd2631788c28915dcb43b02e125104955a435c70e41eb617f9076be1badb758e98c974c14fddf)
(br 167
(pk 9 32 0x1670d4b39a986d9773167d7ec2051e314496787d4cc78745f4bbd82e61b98e71f1c8f7bb698ee5639a1064d3bb3f9b2b4d33de6c367165f2a47cffd43150f0cf987b61d86390c89d8fe6467754dbf2d3150ab64d309ec9a33da383e0cbcb9c7a228583edf5c6bb75008aad32a3da5c87b99a9f98e8f7bf7fe19c5586e71ca742407d1f61f9365ce35babff1684b1d54b26d30c8ec1a8ccad3774cbb10c5be412ef9886a14fc0c5a69d3f47c77c6c931b0121f33835d1728f2c53f6fc5592510963ad11c76f8dff9cb77e6c97098d35acf0d5fd4e39e2c72c728f16c490b487e8991c6e2a1df3881138642b27437c82ed79a9540b98846c1d2ab7e313fab535c58577623679e6243f87c2849a3a9846157c2a8f08facd819f27373b48eaee1239a74d2f28442772fbdb09361671d3498be511e6fcbbe0923f124c98e938291ed3159df4981f5f0d5ecf2f726d8d9f8591ff9053909e3ff25f23d125486f44ab38f27f719bb9247151b97daf77decb614c47a6159d1fd1e3fde8b38579893c8a7c73a325ddf5bc58177d21ee61d952126165)
(br 97
(pk 9 27 0x34951dc2f18b2af3572ab1c451021ceedd58efe3f84a09052ace39a3f0fdf98a2b0bcc637190fe73251343cd2356e88bd9e6234a22193d824e40bc7bf35a89df742cc7447bf653df91c8c324ae73d8e5e6eafdf93ab6fb179e715a40c8dc551d9c2afb9ed45dd9865fb090e4250bf6fb46171a4694ef93d9708f73926521508a7939c503bc77ee70e2e637bf37fe6e64e88af80239e66d8d261d29aee777c28634867a8d2be34f9832f637879f846cfd1b5e7b0c99e316646f0f3d905c69090d4a817ee1323d6c44697f0ec8504eec5ffe0288e74d49721415b3bb16090ed992ab843f0b84d742b62c27093abb8dc32e71caa53a1fc24d575c553814d1cdf8c83e4a752bf254b85765d8522bff1fa157ce156a734b812e12f8658b34a11e42efdc11a4c5bca37b610e50f1df4a3d8f90fe738dffb7e0bf162262ca88f9f85e15bbe47a25bf738d690dd749d4b81a7e9d62c471c3b41210e58b77d3)
(pk 8 29 0xf623f535d8173dc3dd46b0ae20dd359c12615ea74d2136c74fc8f9591308aa2badbdc620b9261da0b950f54d970a4e45b1a91d5a9fa0994c2450a1f93c8fcc22734b4de7aeddf2f88a4dbd8ce3f8bbe5077444e4b90a08f6b6148987e787e4f1f6a95b9b1a7c90850dffbf48a093615671b2f6098f9944dbc9134af43f7b465f30950acf6bd098d5df2f88ad51ffa9a4c23dc3d1e1f82e090fde47d13a3178561fcaad984bd1588be46a7b045159b7b911ce1e17c4834f99b02585a6ad5c26505d741a5779f38b617698d66577c697b23099e45e5f02c3c7b9d19167bd118dce6272ab94651cb7d07dc2737fe8f8d751adc4d215a6efb9c138b))))))
(br 210
(br 153
(pk 8 30 0x1520dc762813e46a6709f803dec904f9c74e1ff7424baf3cf36070c36f99396ce47fa2f6475db9da6d50b46b0d53328342bbd12f3c0a895e8300d3e75ce71bb0b736bf5ba6c829101bfaa5cee11e8256f542bf14b309534c15224af3e24506c9177950d27b6bf70dac32796ea9ad9c41824e3153adec4f59186ed97115f779ea71a51c72c52bdceb10e20c1235d53ef3dde22c45b559cccef3f31fff3439d00c6ac47fb675bdb02396aaedce47698c8c27f0c257c9b82a1ad23b12cf7864c0999c71427ce3236237e7de272364273664be9654eb62bc20caddec2cbd8ad10fd5c272cb752b0cefe7698f67271471a7ee3580dfa42c0b9d6215d53bd3d76698d66e398fc8b0f)
(br 165
(pk 9 25 0x779eda66904b1c0d3472e2e7b35c5b8cf902c2d462e562900d45e5c6b8f6ef91738fcae778a6f430f90b80cb2635d8f645de5ba531b5ef25aa8ef2bc51b8373bfc8edc277ac81e0a115e87a15ca5b91c734b23cc59a830c647372dc9fe7807ba6365ea605317347b6c357117d0fdd9ba5b89f769ac52efbd973191da4e2bde72d848cb83517b2a27aec56f35b19b9c6e1976235b1429d526817f2062ab132e4ef12753c8bcb7af65e8a5aa79cb82e336d4d777bbe793706e9edcf9d3189eb6455d8079fb5be2de58eefb9c89974a590c812f2cbf98f78a588d2898a292ddca1e8c98ddf4eaec6fd7a947e25ab8296e19b0a0b4ceba0b9da63342e68d3078b37316d27296ef66e958bc11da7740661b4c6b16690646aec429a2349f41bcd73b16d5728526973e235de5aec4d3534b648d81aa26e22daae7b6399ac9a472572ac414959a669ef0d64523c375b07c6a66198ac8ef70f)
(br 177
(br 136
(pk 8 29 0x1eb7e57eec305c079b54e15ba6b9cebb6a963c43f190d3d53cdd715d8f7f42d752ae15db9d6c33ca34938b175f33cc3e593aaa69458bb85688d60fcd6756cbaefd5b62fbc2b3377c0c936764074fd6bf5121f9aad9b2a9a89ddf9629c8bb24b165de62c4645a54e554d5c5887c280aefeaf346c3e98ead333bcb12c88e7a0f9ac367bc3334a77289d5338d28b4331923ad6591aca75883f3af675153db242a0dbc6cbcdc2a944b1caeefbbd92bb3791bd3316b66f07cd9799b86529e691eb13b85a1178bada0b1d23b9c6fd529c53c7ad37e83e45)
(br 151
(pk 8 38 0x1c454cc5c9e958a5b81edd53b944eec42d5cfe73cbead37e81d862bd35958b353172c51e4b85bcda58e125fa9588eb2753d184d60d3d43b5a5dcd2bcc5358c9f5652792cb2fd69fdc9ad7028184a8a502073d9009d60ba67549955a2c4590756b3fec082b26c72dc4f0b68f1051165bb4dccf2d286205975da299b23d59dd4e2d762ddf049b8964d13feec738caf738d6275177cdc943b3089e6a6d7161aa36091e9621f07eb125b747ae754b1d76571ac1257818dc64091146effc326619a695c7edfb740718ed3f6279091f84f833ca4b96597415a4d657b)
(br 101
(pk 9 33 0x13a0b928f58b63bbfaa892c5db98494c66d2c8059707c660a64b278f447dd02e1227f78449d9409c518a45da85427652d25d4ec72511537dba9b89ffa7504e455257639dcea4508984c3a59aeb1048cd94b473953762f118bceef259bcd64e80454ae3e99609199849de22258bd84fe60ac4e4b8ddde77aa98496ca5a32516eb48d23f1583f7b05325bf4d95ad0c62eb7887d3ddb312d944fb385745d8e779a5545baa0ba74de11c299149ab66c9cd8e796f3379b87b5a120c9edb55883835255eb247a6efdfa83d866b9dcda718f43b25d92fd6eb1669226f2c83e5b3a915674f39c5203d8c69a2f33ee589597b8a0ff7444644b9dd44dc370cbccd3de114459ac399aaa40e82015acde890fedb2444ae615ebd87f8e1596ca9ec277e71018454a4f0c8acdeef139c64b8f44b89c0cfee24ad2239ac67d421844042287cb27ddc5d774ebe49ba13f509384122bf1927c7ec9048ced8b11171405d855c3f38b2e4eea6f2c4afe67530824ae6e5b0363aa6475387e772c8b67e8fdec93bdd6f45a4427612db14cdef1d)
(br 96
(pk 7 22 0xb13d98417699558ee70656ffefd23c75b28dee61bc65ba37092f46a3fc4f79a658abc7b0cba8f77a0c77b98299636c58856639bbbe0682b3b28652c0603ffc758525b48ae771deb5d5ca49aa5f19dcaf2b98a69cb8502e980c2422b106584150a6e1ba5efcef51052b8fa0b9d5cc69ffe1225bbfa1b9cdcf06049ced87bebcdf67534c2f04b10579d6d6cd)
(pk 9 36 0x6d22a2273f5e81d120b88a119a2d31b14b1d79084fa60f9349ab4dc4f217b25c7b162b6a49bf1984e20f9c79d4e712b09d8cf2cde5888ac777db52c4d2dd54a6910182aa6545ae65b1f8c23df3eecf2755dca27379f711e100a4ebbac5ce408199e2c5cec215da91458b5c6f4b8d975cf4551aa3c7ee6db648cfa9d456692c4ebf723c9f9732ebba2364fdf5ef0a98cd9538f494459ae07e898bf7d6dde27199b9d45ac2b64f23c664b5171c537e71eaa9038e3d40f75cea2b6c52c4ae37f31ce062be2bb62b6bfa7980f5881994d9378ccd26b2ec5d9b88b8952c4d2e76381e98114ab10a4dee500b1731b25760781b9d971e9d76ac56393dfa2bb8f7dde0fb74b64ea91bb4cb235a88c871b88354cae159d0a45ae2e177b27a8290c87c0a4e3bca9a4027521c9712b80d6dd75a83ba75222de57b7f)))))
(br 171
(br 172
(pk 8 23 0x10b0881411fc289f6c9df77e8aba98b1f77f0aef92d6202db7e92ee23d739dc3be5163340e6efd736716fb8811f7de4db38feb5b24c231950098b2a92e825d318042b48b9e5dba91e6806749ac5b24d2efe98969a9b71417dc3b264ef2ae512d124e63aeeefde80f238d3d4fcef908fd35ec7b1f1b9f13339c94b71cad2e233ea155502efb9dcbeb169b2f537a8cd1c4711fa934fc675316e70baf1799a4c7aa3eeb466f34d8089e4715756eb17de23bcc40aa6875aa692dc9d922164a6dfad575150a9f9dc6601b6729c3df672f4016cb8a0a74b17c65b8cd3583a6164bdf9)
(pk 9 31 0x717f3bc6c87c85e9f0b45e5d671cda47dd1d864a2a22cd97e9f87e1fa5e238a5eaee81f867bcdafcb61d93dd27b2e58b25c5ec7312c9bde9b5142d922b6d67699a716238ef3b9291c999a5b9de5774b1067becfbbbd964d0c9dd44b70a4d47b94aa611f89c241378464fc12dd1783258ce8bebbc2f03c9713985860bcb74b1ff7c4f38cb7bb0f6e3649972aef85e798cb6a9d5dbeed542c9e7a1c23f23a9c629d77cd16e05a669195ac547a731f74742c7b6c83e39e68c92b577592efc3c32a1e8a7defb2e70cbde12b3b4fb26fd710fef635605ce471930e173bd2c7b17b55f74eaeccc02562f6e76f032b162ea76e8f4ef56fb39cb796bf70bc7958b2e178f4b730a5029dcaa8785e825a8f7106a1a85d62e2b3bbe7dc170d4c5ccfbce8cf478fe47849f76f02e697137f38b9eb125309f379dd7a3ea1e6953a757633c5e498a43b1fbee22c8e3219647ac72e2d25327c7020c9a48fde1a9ecd1dc9a9586c6ce3413ad8b29f50ed98b87f0973333bd2e77e4f5))
(pk 9 28 0x32e278efbce37b71995ef3c9586efb4f8c5e5d44b71156cdc3e27b4855f7279f632e5424cbf98d619bee8589c85818784b2a691786e8ed5712c5abf70c4fca9aa8d639b1695e79bc8ec765dca271bbbe1cdf75b35f78cbcd37b1dc58b4205e55c4be9299e5b92e42c72a89ddf77d39de3f579de9aee5d86a9a548eefb8b085d9a3f0ab2c2f2ba8962613282ef3d8b2bcde121f904a94eb1308b117929de656bd04173b84b895ef43991b539dcfbaba09080ef5e798562f3779143bfcb0241d3b2a2178d47d985aafb2e2e6a733ea1546ae139a16655b698c9879e9df74fe6ebcc76e6ee3bee631aff413e4cf29ea965d4ec5258cd7a4769f23a0fa1e61717eb542f6e8c8fbac40cc59bb94eb3a34a59c27e4d64c0f034e8fc8a316b14d1146f7a00f78ccbd2f7c87c77fd6991)))))
(br 198
(br 165
(br 136
(pk 7 22 0x119bcdd50cb94aafdb0ce5c5d04ae032a9a994260fe6e99fb3315c588f754a2dcc72a3033e86eadc5dec06c5cb5aa5cf1f4e3228b42bad9a465516d48b1f8d3ac747385d44b235f24da9bbec71f4464516a74b12a852229866a653f01a6a74067e82ee2d05ccc572d19a0b4f945a197b1a399682e3eb1da675c4c2b89790aeaaee15829a86fcb8b)
(br 151
(pk 8 26 0x12f7cb742d8e0d0b9ca8c14460f74a2cc2729e96c241a666e96f3895ae397741731b150b048c9ca82c59f45166208d8a5903c52ef95c942e75d2ef43f02ad198c71712c2972825cc4d231f463ba6e92a0ad8521dad4e9ae636298688a9e1af8292f8addf7b0674435bf06deadb85862dc58bd7344ab8cba60d0a75e08b518127377cba0a0bb0834943239f12f57c0b44e3aa237df03e694494b742d5ecdc2b98635198504b40a66e27db06a9f671974c5ad359c7d9355d286765d703daac5ce73a45)
(pk 9 27 0x2262d19de14b4c32476cdd332c4469611ad258cc99c8933b329e131614b2e0a5f2c576e6053ca5f28733f0883cb70fc6ad323dd25adaee6c2dddef9c25f77cf8cfcb19d3cb0d0e80e89b9c6078d4c662c048964b70dc95edd1c226bd4c54c1b17cf169f8c3376286fe4b12dc6468609e04dc6a25ac447a98ccb79d2f4b7ef82d4a8f973c8a422561bafbd83fdd11d51143f08ec5cfdaa6ef8cb773918adca2b914113fbd06e47076e2334b107a0dce3e81ed56d4e32b90e8ec1da64e6114da6b9b262e6eb391818cd7a0915912f58b8dd063b54b9fbc1bb5cbe98cdac50a4b2f6e4c96e23d16ebdf90509a158b9cb7a0daa630183ec2dbbb1de6fb500e68ecb9e5eb8c47f3c9a47ce1ed48a9374b2c436b142901d098d41b8af4992ddbaf62309c59532e03e52f44603c2e2cf6d531813ca62c8e63739b98ba254379d014ab553a0edcf2456e797c149544523588372a5531913949447ccf8cf663052523bbec7798df14c58c8d)))
(br 177
(br 183
(pk 7 29 0x53c3a3d2a8af7b0e9547e71936ec8ae529d8eb4bb772dc6cb752daa1158cdd2e78764ba211494ccfdc577cd56f229997512ac538ddf62cde090bc8c3b7137269ac33258d57c375786ec21b8a939450f72928f5edc2931aed53e7f38cb777dba0927b88c9862a9a719ff7b71e86427ddef0670f317dfe6795164cd975c456991)
(br 201
(pk 8 28 0x1e79b932dcf1fa7aa63d115c40f0dc8b2e5892965e62d818abe44579b8e4c45f76e7a5a9cd8b2dd8e09dd779c5ba229bc124e138ec0354c13bae32a7be08e4ce35f0fcbe0916fb28b710256e1d9ff77d8e4f7289e45de46322f86e15e2448c3b2dddfc506e9e6ef16299758825812580f117ee3179d5f0df161d86bdf3be4e117942ad71e993192dc6c958d916cc8bc5c24762cb12fb73c568c5e13c8a08ed914fdb56e9ae5bb267b703d933191cb76e82f34dd5888d7c588c845efbcc46562fb7894ce1e79833de27a39aea98a8fde42f4e7b2e87b73dba96a3d2c429302b77b)
(pk 9 31 0x28beea9f65d926f7297c7a2b779970964cc21d964d72579a75c4dcf2c42f2c9cb930ed44aec94eb89ae4acb97dec3de4d3ddf32e4517abb5f1511373bcd90a91597798251861d2c7e0a357ff8107b3dfcb21db95d754d44ca5b0bb84aa152725c4bf78972d19af40fc9874a153bd047ee11ab6affded3c3f0fd1d05925bb4c94fa1e2a57ba00be1c7a54f67584dc775ca27158bc3f72829b5c17f7c4d87b893f54073a3ee54c26e0906f3ae177d7659252a91ddec08ade658af8669a371e9850f22887952c4565a7f3b81af47e1533259bdde5f056b569aec126f7dcb12fb2e2c48b3427f326ce8bec237460e111975a18f16c5ef077ca62d4c013f1af3af62fe048e5bbbe1fb02fbb153a5f1127b8a8b0e5baecac2360c2977c8e719075b51faed8ba73d3a6bd9cc5e985b9597dc5de1216e5f03cac2972b172c91d8a8cc5984124a466e54c0d765f77cfeb118f4593257e96e2d2b5b3be2938c7a1bd9c5f2732e8c232b4f3d897945e7e97c46c6bf3192b5ec7b71b74f30adc6e29d6fab11ed76b717fbf0f19)))
(br 171
(br 172
(pk 8 23 0x97b6a2f371272f8aa96b59cee62a28e2c9354d933bf2894cc339d0aa9667a26f534b64f7397fee09f163b0cc4e3fae9dcdd9ae5090bbf73f26725c967301d232ecfb0ec7e4e84b75e7de10e2dec0e373515e8fa5d4de13f21006d876619b4a827ed99ce46cbea6d1ce762eef7c6fb8fb4119ada6af567dd64873fb8ca665509184e7e577e2c23a7e215ef2bd82a96150792e732fa718bbbfd5f213af5dfdf)
(pk 9 29 0x94d8b5f0a4c5addca2769ad6b60c84fe8be9717df3185fb53e79c3c4f7283c5572aa7c0f0a44e5fc330f449b4e4a17f0e5dba16a17b73d4ec996e4716d1f02b5bd80bdcebeb26a28d6b53929e8b713f7cb6e6145e1fdc0a770a86a63e71d96e097586745b0e944b192692d1cc34df31fca2968c4b9b15ae5c32c9b4fb9c6a820a660fc648f88423f00b27bc32f602f34e70f174569c02f792eda6c3b61e2cb711c297dc932dc5e779449586e72eb171969c7fe19a05e0866ee21bd133f79cb1539a0b9cb76fd878b0bcf27e120385f5ccdbfae2c5adb4d04e74a238c9fa84f6c5c159b0f2e87e2f326fe5ba9d680e0bd8704b268791c64b7618eb8ca5f7f744cffabd30908256d0f728522d8bd2eec1e899a9f7dd0b61e4c545f25c2d4d913a9c7b4a1d9c60cc3d44bb739b73ddf6f2089eda98b3fadcd99a4d235ade5b5cb82fc34e815545bf28e32dd28bb46de02b2fcc0bc65e6f2e26544b0cb754fad8288b9553a35c98e19a46c5c6a430f1183ce161398ef8a5ed446f2fd3ac41bd3cb53ab2954fa1e3f254613f0e19d3ab597d2c45c465b848b77377d76f3d5))
(pk 8 29 0x16d8b259290b1d3a06158780f2295e2cf780ec45a2e6667706f44fc8c2a96bbc33bcf2ac9aa7cb777cde22b89459e885c61bde8c7fa155c63d4f0df0ca7c538f998477f979e4a7379b4f86f8b076de8207b4dc42f43c9cef1910bcd52c5bee6125bbc66d54e855bf3726818bc4bf19346e64cade90fa717a6e5553bbc45c706455f725275f375e45cf37411ea1e5bbcc327e8bd4ee577d1cc0af5c5df5da758e981335b08a7e7598b64b8bbe82014b0491))))
(br 204
(br 136
(pk 8 27 0x712a0b9c68219cba4a23397dc1c8d3dc6453bdfcc6e1c97dcc1e8d6d30cbfd42f8d270f56e886fc682eb4e6562c48a1cb0be22b962bfd4d8d620539e9d16f09ff01b99a96cdcb639570b458f98ad362a9d3561d9cfc4e91e193908c72b5993fea754c857c4e15caf502a74ac3903735169378625f4acde6d1cd6ace71b02e1eaf3052320d2566258d1162ff9b239fe937d8ace6f36fc683789bad7bbec9ee2f32d8ca8964eafd7dccfe73ab781e171af29c68c8c455d99cc8c0f5f1ae479717d5ceb9b8c31a5761c0e5d23607a89b49e7963ed6769f604d97e8dc8a757dcd7349182bf4de6d3192864b717e9cd63ae6e73349622c567252b8c88a7334393dc399a5f0c8dc4695f7798ad0409a305c6bfd33)
(br 151
(pk 9 34 0x3ee91845e238b99b80e9e0dfae62d624a3d38c4ee57dc645ad22c4ba3119b1eec7ef29d2dcb257bef456521a4f7289c6e19389a57c19358bffa2dcbe197ea30ba8cf4e295df1df30f56e98c7a277e929179c73f51634424230367c5f73ae6b88b7df4323dd389b817091a3134855ce22a7e1987739d4a3ce07e21bb9cd6156902849c518fb1397586196d1e5682985df05c94c33f7529cb1167bb717667f4eebcebdf03ce1cb977f79a27977d46832fbbf5ca3ec4ee311ba88cffec9764de2e659ce1ea66303d5a4823ed6df762f74e7092b062e2fbabb7625cf38d867c73679613ec38fa312ca7788f4c6274cc4b1a192dd048c3309309b9c43772b9b4fa73c7d8ad6cf2cd923c09ca14c476707da305f1662cb76860175c7a75a681e46cd705d6c3262d18cc9bf113bb5b38fb0533588c7d84a8c2e7fc6b2fa780d73e2450fb6939)
(br 161
(pk 9 32 0x1c45d2741485f0d19c5ba3d7fcb6e6d3e3ec1ae5fd2c9bb44cbb9496337c6a20afd62adb8412338ea8ca2340d622f7a8eaba63c59cda7dfa15853bbce0d273a857cec39b7ee7e80feabe05c1a4eb6f28c414c6dd30f84b24ea313910d261a322a994774b219cb770b144e056128e3aa75e8cdce0525dd763ae26139909a46bdc4d1ee0c7eb682c5221173b951b6a02e8f2e02e356251d3e7205c1ca72fa11f38e4347b445d5f7569f7dcdc3726912284b766560639445a94d5b3fe344e0ee88ddc3815cb867b89dcc9d036937444242203e18ce231113a8ae8849ab4293ddf7379753a22f38fbcd6492e23131eb9c73b64d692b82b6fc09ae30cc2bbfb911bdff39caec3308d0290afa0d07d473f1139bd6df775377f25d1a881e5db88b39856b138c5b8a03c68cdc4c6232ea9d86334dea235b8e74719485a8c3616a6e7b5c9a4b8a0407b6af4b201f74b21432facc83069c8eadd2be502e15f573b781f7d79c624e19bdc73a9cda3ed6736774bac52c8ccf7138e48a7e8563f75e2036d6360c4ad3bf737eb46d63396ce2c6a4453ee228d1391040a3752dd6a4b399bf9)
(br 101
(pk 8 29 0x23226b0ed4e9e1496e637984715f6496ebb74027184c6e0b11bace4505fa96ef35127918d162da19c58ae853f51bc422327dcb1138481cd23901ab4fd05993b3d79dcc202e135bce168680b49d72422e5090e624e209665ce048691759c0f332b58b53cd16b0ec5b889dcaa76ea252e23330fd2c05c7e9eeac9b631804b423c426a71396e7967dc4f3afb204b48b172a9c21af412330a18b16f5bea113909f240ee656023bb8af33268d050b09c245ab1027ee2c69ce72d4dc58139212d1b24e609b65613df72b325a4b10cbcd9a2d5c5670a622fe9c586f7)
(pk 9 30 0x9e5b9180b8cd479f7422de738d7873cf9473690b1228cfbe6363234f293a9f723c2465cfb2684d189e47fbba279cd6239b033a05c14f6e627734b94eb7b8d958191cc8834e6079ce6658b249711ea728495bbe22f11c484aeb6eb95e45a91b8342ed3ec084c972bb9c0c0bb8914af1e8cfa8b7090ada422eebcdfa35858f531a30afbe6f1bd38de26869cc8f02e662903c9732e47f7259c4eae6b4eb6c5b35de1ce5c6c89d69caddf1b9ce4a7966c828195e5d1122b68c218fbe2ef8f3ad824e72da3dd2b54a9cda116f1a5646e0d22939ee2f8c29a5f4d25bbcf9c6b36544126d6fcb117f2ee50b137e9a4dffc1b53e22cc63d148c9cc732205dd162735d817e5e708a6b484b5b224ecb84e7ade105c0b8492e73e5c5f70c14fdb4656033ff832b16eb0fffb242e2d3525cffddcd2df48f5b7e829ffa5958fb74588f9ce619cdb4e1188ff5bae2693f7beb6092b1f60ae52db9ddf4d2206ba2379bdceb9be2c6ead2316f29c87e1308ae6060b8b1c39c46b11fd7dfbb308bf736567048b66450888ab1711ff39a5ff)))))
(br 136
(br 117
(pk 7 23 0x39ccb8fcbb18afa740f251ebb1752b7dcfd11d9cff86f79de15f0ee87eb6a9b4dbaef2dc6b71badb1b656cb9ae796c5cc65903da7c6b42dbaef0b9deeada73f117cdc46c6e719b4b7699a5bcb6a75739e88ae53f17b3c9def27e2334cfcb13db02e20734dff2ba758e86fc21f8c4c62ba2e5baa694dce59d45ad9a62bac456205de1739)
(pk 9 32 0x25311fca75bf44aec3e9899ed33f8b66c7ef98233ed6c5a5fa1af0ad16bfe2c528378b0c2d3977c72d1c3ef789688b1ea0c6e2c41bc54456f323751b80eff9a5ecfc3f4d414fb3b60b11aa22b708fa6a7b65069ee5892659bb31f5c48e5fa71eed33ad3aa2655716b77162d82422c4ca7b116478d6896e9b58ebbd92131bfa470268e82fac996ec73e5adfd6fa6a0d2b5bb13c1e79af95c32b251d7bb642f2e8cebcd858bd96e4742df76fa1360415dda16134ce62fae7b26547f64ef372dd13bce42f8f7df39e22e875be995776711f52ef883fef1e6f7a9aed04b103cae35b8ba9f63294e5ba1682f313b2e9b2fa3ffd60528e30d5edff0ac3fef0a5992e9edd5532fb4846beef6e9faf63cc4c8ece0f62635c62c587762eb167b65316f347069edfa7f5b109a25a5d42e8e673dc4eb3706145db2b26132edee14fbbeda97c5f238fdc2131bb5d0b273fa88c8b0d5ecb7d7dd8111f17661f6eb738f65659cc97bf3273dfa94ff99879998d15b78141eeb10a34dadd13baa8bbee71588109bc9bdde17))
(br 153
(pk 8 31 0x4e711ae4e39a980d8bbbfcd3a13a37b605762323078ddde5cf6d50b604b2bbc9b0d4e613488928e57cc58192848f65f1c889b5769e1bbfed317d620b1c5b324f53b1473534e818128d813febb5b823091380ea6ebbdbeeb60499b023f3fe58aef75ce34b8aa609470ff96cca120acb8fc460dec279cf1971769815622c5df9307ef76716245e6fb87bfd3febe371ee7468ebbc97c8c370662dff3b36909b6a6b9846632cfc31712fff10cbe5d734b840c7e12f60fb7b9d69b7688061f614b762e270d7e9095cee135b19aa545c58b292e19824330632db23c26bda9bd8277b615db9dfcb617)
(br 151
(pk 9 29 0xb57a7b057142d7664d34c9f393c8d625b98cfe4a05718b12fb020997fab9d0b049543382e635dd38a7090fd2f945391b6a1de5d1c25a6a0ac7ee32b172c77403a73101a6afa53b9688f619f56d32eda9c6c362da65b9548e9b1e929fc62e56e9b7be5d8a4aa4ab41728b7c682ec4be5f544b76d4e33af0b11d38f7caefbee7e9ec3f61a32dd4e5fe24d0dd338f517c7e0f6e3fa2953a6c8f34bb657dcba25f926d8b2a8ce1fce936f562198495897232703b31b14b24a2738c5f2cd397d0cefb91ddfe22e7e9f394bcb0767b35813b517ecebb62d39e0d462ff51ea6cda6e604efb14e525b9b997883dc34d2d09a6cc28c05d1ce81ea7a3b381712d35df2dcddba557286e0f16259d7e504a6b4fa8968d6c5cfb14588c3f652dcdcffaf43409e554dec1a1bcd41728ac122ba3055bd339)
(br 101
(pk 8 26 0x3fe651bbee0979b4fb8b74effd511f61f85204bab1d5b6385238d296e3fd3af45a07061f93997778522762e139d18bceb2829391a28835b59f94e531394fb027deea5882462e53695d9237a9bd8efeadd1f85c1ac5995520b825c458e2ebd53bf46e46396ef38dd420e4700934fa4d96a1d9a53a03d45ca2726c770e87bba0767d3b8cea66526d2e23f38076942717e88625de9f9fb8b538c353f092fd463bd724e1086c942c5880db22d4e3971172dd4e2777ace9d0ffcd92f6087879c4c9a62c99c8d8c94b153b5ec94485d9934954ee3ba6ef47e3311c9c9be5092b)
(br 96
(pk 9 27 0x4c966e5be50c2ca4b35e3d7fea2fb2df8dcc25b96a31c82eb38d0e53aef04cd31c6b2a691c45670a7dbeb4f88b259b5810982edaa169cf4f31412ff8f6d21a92f9d73c95e671bbea95b33d8e4bb94b02bb3ba50d4e0c212be7b051ed18fff3bbe34417fc1a17bd1df3ade63489ded2a25d4e7f517bdfa64e91d6e91c6255114e7b949e5ef3bcdfab13bc71090b8b1b65a7711e05be8c697648aa7a04f385f0b92ec0b9cb47bdf0a2f9d844e7ac52cef12f8bd9a45385cc2e24d5a4b9743d7b1775a91b2ee14b1fef42d58efa77e6cefefc5ae52c46155776982862ed62be5db18b1ec4467acbb8b4c29be8d7efab16904c6193e19cee24fbc34badfb253613fa2c42c66d38f5924b8f6c2e7411cf34b10b89c47beb4c9cf69268572d9cac9a728309faa9c0369745b32b685aa6c56ebf5a64b3df797c971d519e58d67b7eb0b0c14fb)
(pk 8 26 0x58969bd6da7c6661798d6a723fd32beef32d38d9209f16047ea5a6ba833a912ab9c7b691baec34bdac43df527077eaf6063db2b78b10b8d2691e336bc242c79c0d8e4b19825faddef882271b45a616284b54e349369fab740ec258c4d5892cf6df4281604c6b6779b29d2e539e8969a5bdf374175b3db2468eab6633235b516dd77cb7e70241ef1420a771869c9a3ef7cefa6e1934c24b1da4f8b414efbbcd9df1e8d29c1bc47a2754fdd8123da1bdfd2b15ce53fee223a74137b9df72a8dc7b2211b284dce4e0bb75762558bbe3412d3a9))))))))))
(br 96
(br 186
(br 117
(br 165
(pk 8 18 0x233dfd04fedb51a9b2319898ddf14a6ccaf36c65d3f5e73b08548822e704bc985b23d07d6e76852f2099d18f893b178a4be573844dc5a676bd9a40bf7c770609111911b5eb70f0f6f215ced32f4186213733e30911ce609512f96a435db29ce88eee3cfc619e20cc3ddf3712896f433b55ba1a22a9863dab24db4d8f1ddcc06474ecc2bd0509a898fb609e7fc9cf767c7af34825dfef)
(br 93
(pk 7 17 0xdd83a4995ddd961dcacffda35e57a663e0904e654cf92657b63cdcdc22cf1e095bf8c5a2a15c19b0be775af8ce61405ed1311bf4326cb75eb7c622d21a5cc0e1e43d4e9d5b111b984c47b0481f9)
(br 66
(pk 8 24 0x1e4dbec241e9326e04f9711943ddf3991e05b6399a817f44da1e8ff60feef126563212731ab1ec27edd7b4793b7a984994db6fb5be13b5e5ccf61506ef9100e74e64e84bf6d30516fdf3082988813d4bb33d1f739586fc437577088c13da15bae3ddcdf4c3db77c9434e32393d0f6eb8aec61ea8fb9c5f225b2b699be957edda5b0704932bbcb7d6df7c2b39ed194a24efefbbb7417c6879ce6598de4ae593fbe34124cfa7ef4d1db845ccdf46c4df674df7b3384d415e3c2faf)
(pk 9 31 0x35edf5e4b73185e878ace13d11c262d3b908e3f1afa09ff2561a7be1e5b813a6822da24863176850cb71aaff38191433861f37d818efe7ef976053bd94a1e09b6012c6078197dc39974f4eddf3bc36c98f4b72bbdb545d85e24fa8a1a6de40cbf5936abb79cc673279584ef39585e65976eef33ef964ca6c4da65b6a848d55f3f8f4c6ef93c2f9bec5fa2064090b959cd8422ec9b5e3d4e965ec52049e7bcbeed036c81b27bdb98c97bf1738dc4aebb03d047f593bc6bbb77ac7a470bd0f2dc77c3f9ddf6a9b2ddc301b85df30a885ef34e0b62de3c8704d17b73aec59ea47013c1d0a772d217ad7c83df4e8beefebcefea8ca3e28669c3ce66e31e2de3f84ae796df4e37e82e0fb5eea5f4531aa7576e2ef919c256d54e78a19a4376ca6ce6d3220bff653d45c40f6e9fbd35d8681b545f3779e5bad95))))
(br 118
(br 100
(pk 4 10 0x2d838f77cae6792e1ccad96c767cd265)
(br 105
(pk 6 18 0x3f60658ed954a4f96e858c58fce779cfa8a913d832e73ab2cb73dbb359c21b4c65a1c10dccdc0c95ea8d3e72e84ad39d940b869d)
(br 137
(pk 7 27 0x260801b6574e80f463cddcdccb3be44c78539818dd0dc323a783e3d798db870e4ee10c33a4c39377ac47efc37598b75d32ed8033ac789bd8fa238764a5964dbae71ea8a748c49f7f505e77855500c8a16c9865fb239dd7617b9cbeef825a40a17ea9abc42dc5bd4c15ddf1b881ef5aedaa3e8cf5f2d34b9caa4e048dd3ae139b7544727c6eeefd3)
(br 66
(pk 2 2 0x296609)
(br 127
(pk 7 19 0x1bad8560833ba10c1f4dc04b7ffababb650b1bb8454cf0f60305c5ff910157d05bac9843708f5df77f53779c59adae8b315ed90eef1533deb448bf044c6916d26892cb9f1c5e11d30e5bf0c85e5bb9c70ad31448555d8e67a0975541788ea8c77b1bad8a8aa2f9d)
(pk 9 30 0x980115f997d8eef91c2bbb03256942bf8ce714fb2427f3813e286577c6e7191b847a9df8746350f1b390e4564a5f25ccb49f51138c8e5761c9e88fce0a1a3c1433777fbc2b6af52dc4ddc2f92e2777548c58d95231e659f7c6b626eacc620e7bd26570ce268222140a192bb99625c2f660fa35eb25f7e0505355157f6112eeca7920afd87631486a915636f8c725486c11f490df1876a97edeb188fadf8ee1526678770aef158e40741d8ce7f1e665bf23d058f04b1ccf7edf1805eb04d5c442e25c327bfff1c82bbb98aaba1a4d57737e15bbf3fedffb1c286197539c2f938c814d36c958a9ecef00f7c3befcd27bb991004195f6a9ccb7699bf0a17919ec12ef8a9b8c7f797cc7851f40b9f5481608151e570f7b33d8c7b2d27d05e7ce2fad90aff6050dfc04821720efc1277825ced801b63d95567c55c4ee730298c948f8e2ae9b9ce3df1ed960ede7de778ab9c35a4127254b4c2b77dbf665dcd2438eee6095d5a73856c97b21dbb306c00a364c6e17c4c8c098ce492eefbd9397de730e424aa0bb7e5d9d))))))
(br 119
(pk 9 27 0x5f0aad17c05c7ad6fd86790b7c96e34e45b0f3f62ba68c372d730e679e99846aa659fe9e4f25f5b122af7c13f9d6958efad9b16bbe0bba6b512c761ad9760ac91f57d177c96dcc84549c5f7b89bf2c7159c936e72e804e65ebba24721cf9372a6553d94e8ac6a63ddf7e441589c891e897577c6a0c223c23d97ef1ed0d6aa5dc5b8e7eb9994276709eb46484eb57c6115724ac2b013077cb4f1e75184ad3a05f36717dd41b4a1e518432a85d975bfd38f7c26325b27cec278e41b07cc68f9c623423d5add1baa63ff772d4e919b2f8d8a3972916fce59b37fe454ca134edecdf9ef8f7acb7e5a1b4c95543215886c743c55b62059b77d673d9cc4ec46ecf614f8648ddc5b1776c88cc70ac5d0f39a6d762b0dfc8a808156ce65d9598463ddce63e92ef5b431430079d0f69bf62df239f309e3bb08fa3d356e8dce605392d95833ce05d0cb73a5bef921c3cb68f639d5540b36263daa56d76ea2b398e45b0f0dfcb1e245a231932bca1ef18dbc8dc63c6f09cddd218e71234586bf1bbedd9bf42a4ebc26af22d73777e9143c1732803a62baf)
(br 115
(br 92
(pk 9 35 0x7fe3ba5c5555aa3d07cef273cb513bdb2f8caf0311159868f8f46e66cda18d1659ad9be323d0a6c0dddecc7214dbcb25766cbe3157b984c3cc8a91155c6c6519c5539c795dfa15a83797bbbcbb0da9d0f751de63d559464c79395aea80c670058f37463646e011177ffbe9e449953f2f7415495c0a726abbf049a10ce01c71c9ffa3e79bd8ac339c272ee5779636fd73069cc638798cffe49d4df1a160cd174d8f5baf7deea35b545f519ff832d539b75eeeaf20c771dcaf54f79c89c33898aaffcaf0988d09537b0324c46ae622d8a3412bdff8d62a554569bc79ff95f993bd4e371395e359958fc7154ca57422b5733d92cc4c2e1196622a9329bb1e2725c73420c6571e2b2baa84e621bbd86e7357a9c3bb1a4354832ad5bf3ff39bab87b304ce526033d1cd5ab7e72f24b62fe549898f550652fde286113b97c8e277c67321189845456c7ae8beef1c38f7b3995dba130f7a8ac4f8f8d9390c57436761ec6b117ebc91e01191506eefd02721ab645d467b22765d39e3fbb71747245cc90b95aefc3cb0976b5072e6ee2ee3d8e154263efc50c39573fad)
(pk 9 31 0x665a61317ded5343dba2ff518f06eabb2d1ada65d6d59346c94af26d95960fb542f8300d7cee64f1d8aa70d13bd80eedfa0ba0bcc827b5a2fa501c3c07362eea8f5d51a766933232ef05ce30d065f1eeb51f68a6dabccd97132839372fabc63cdd688fa83e87b753b34bf56632ccbd990b730bedfa79a6c799665a97539b1c325d03479e58aa2e0b91e82e2d318955218a87d077fff1e77f97b699de17174c4c1d550d715d95c61a363ec31517f2541bf6d57280657a8ac6377b241f716e79750e8ac55f1b549ca90649e5f40f6e7975e41b4c2b76eab41b92ad0ce7787cf71cb0cef06be2b8e4f37b0af7b1576e5757ecbe5d139cda488ef0338f277915ba8b4a9d3e517cc7df44fc22bdec882e9d819ccd43761a9c26ef756fcba5484e2b755f1c8a8326e07c8952bb8f1091b730b3a35f1e88957f41956bc422399b18bad3dc873983ee15490bd98f216ef5d89c565b8f5d490cd465c4355a9ccbb3b61))
(br 105
(pk 5 14 0x5bb29597445f6567612bdc40f64a1ef2d315)
(br 103
(pk 2 2 0x115b03)
(pk 9 39 0x3bc954ee52c57ad3a32c99cd524f1cb0bd8d47b251ac769b94d21ec8f1a864b7699a5dd8e8ed52f4887216f44191a5d539291c47c91103c61f23e8c5caf6d569b1ea62cebdef21d44b5a63e82e7318b1dcbce11dd5d879f92213a397b2baed339ecb1e8c8e72d443648f29ee0ce5da46cacc11bf202737fed32fa0faecb305f75c4690d90e72ea9993966e3bda65d03c32730d2dcae7bb848fe9e4d56c198ee70486b521da24fe5a732ddc40f69a8ebc30a4377728c5527f4da3e657ed871bb5ef5b1c3bb9661bd2d21fa9d41b7bdf1def69db9d2e6493ba707cb24661a51cb9ca75b9e6f76fd7a062741b48ee4429ed8cb25991f5af2d65377c623503d8e02d35f1843084b1da64bf7869f20d6cbd5f2f7beaa3da9dcadd6bc5e3dd7a5bb881e470d187c8d4872797a33b5e8fb9da6a2556eb1c7717cd29d8255325193d71f0ce1af3986af187c8c2c75b5521fbcefef968eeba2ea5c9c7b969670f008f089dbfc7994cf4eb096c69a5dc26f27377da60953a247d1882ee52f5ca4a4ec76439ce9744889325a09e3b69aedeb349ccc6897739077bf33ddfef2b04f73964f746fd1549b2befcbebd6633fbbde48833997daf2e95)))))))
(br 198
(br 171
(br 172
(pk 9 27 0x5bb9e4bbb31b15d169a2ac5cb139c06fcd861d9c639df483f18bbcfb32df82bb9857a1c8a9c734cf1be939a88dd8b7986175f0150b0c3b1c8d44fcaf27391287bc0c86737b7435bf64d451f61f6827f6f62632eb0ccf67c3be70796b4970ed5375c931f4ca7f426f3b939137a0a2f8ee58f3b3249bae79667a43236c21849cd4c5f2210c0ee7a14d486bd33cc635619dc420edf9c57bc5d768c27d1abc8762a1a718e4153754e725be379e5e14d98fbb09f7c6c92754d992c490c35125aca7debe533faa33215dcc7b95e59bf32b98abce72e9f06a772705d848652078c544aa7f762f8cc29d739dd09d88e3354f1625533f8f44bd613a14ea58eef609f3e7d176eecf8a90f78aa2ae7d9e04d9afb3ddc7d1dded45aa41e76fc720a07f68ef7741159b6ccfb9c624738c27c1725b0d344bace0d7711e68e5cef8fb427bd133dfdf)
(br 184
(pk 7 21 0xe65b0966f7d4d36230dd51e7352cc9d9cc9deb4c77ed3bcee273bc76f30a49586d5e71964db6bd61b5497df1df774ce0790955ceed4edf65675e88d33f0acddb6d9726eaaf5ca014da9c4e551a9742622e439f650bc85e125b3b53c6aef9085e4b96835295409f6e4d3b0af396ddd7b041a1cc4f1a6c83624c57beda8b8d4cb494b7aa9b3276769bec9933e85)
(pk 9 26 0xc093493ffb03b14bb44e2fbde2fb7f0a6c25f0ce8be9703c6116a58964bf789cedd5b67e8976d6e2d16fce7a25d3a308d4f6c9a4b33c0f378054ec55f47c5f7188f885e73ac529de9a70b0d537397cb769a59d847937b7628522731b54c36a98d971e8526d2501d6ff0e5b88e3b4edc51f6d46814af8be4700a364b94be09f2584fb74f86db01db9357c97973259741d38c253b70b0aa8df111d42f7d605b516e2fdb09d1ca2c0264fbc0744b5f439c504c5e2fc2d1f38dc5b54f0036cb4e2be475887b0d91e763204e76a996e765da0b98c8e1a4b13b6ad573b8b988e3276dce4a2dd502f98b45be33699f771544c77822fcd13e9d1b0e5386866761bc96d86bd8f6e70f0dac985a9b25e5d0f74589d05da21e4e9cf0a6d8ca9d190f9dbbce77606585fb4ea6d97187cd040e42dab540ed18d5b9e6c9c68f8e4ba2da31ca3e5f70ef303db5064ba5f03f26f2d55380f9d5121ccb9a230da76121edc4266ca9d3c3477275dbbddad51de1fdf)))
(br 153
(br 136
(pk 7 25 0x59d09b4dc9ce6ccaec4bce4712a369a59c20c46ee053d8d02ea8d50ab106b56747a1bee897c8848c6e0671b0dce472a3d86479896f616d918d5e40a356eb9d28fb440c91b0cbae74ed44ddba0d58b4d3aaa2644e1a25e1968fa67a6de47add4f0f6965bbcbf47a0dd2d997930cd47d91d1f512c98f519c6e739)
(br 161
(pk 7 18 0xd8ef3a2d3e7622397b08fe88f860e5871b88852eb0d13ba00e7a144e4376460d774722123aa13c6e2761ceef411b64fed0f79c12220f2d7298cb29d96e1af3d8aa23eb9d120d7b7ac1819c8836bb1ca9cb2cfb153b2ddce1ae3)
(pk 9 46 0x13877e046a3ec4ae171a5aa1d13a771cbac92c9103c0aa232610949b32206718dddc625d21a24a99c6ac3b1b1f4625d4b0a6593243bf69d0283815855225f281ea72cb14b6c9270dc96718d44c1bb881e6d22c530a9c8de4c4a9e1139a99f181962f589d8b7a02db2103d4ec531e89649e392dcf86eb70ee9ef33267199483a8a603afdb0214441958b24439f308d06e9609f1a15e6ec57e9cc9c37ef1a9c73b1dcb6370ac32e8e45b7786856481e44b6fd43a392dcb1714fdd7b192212219628365b0101d08928e58a5bb8c23fb109df8a7421c088a780e16f7da095db548ee7232a8370dedd161b2608aeb0daaf3c8cb9ee72f554ee890874b4a2d912fa5cf350451b2e357121d7ac75d97d7eccbfa06c9568215f42928257ac9b0868c9377b11a786f3b539384a6ecf8fb6fc72e738d86f32c461256fd7ae72393c7232438046a77bbb4dda478a13c2835f09d44b723bbdbae53645b38d0b711b8fa58a896d5eeb8b1e5308af0dc1d7b239de5791cba6c9330e8f6b422721406e15ca397bb69b23af4c7ef67ddc116ef7a1d710c96e5d23962394f13b67dedbf6191cb11ce291b5412e72af9)))
(br 165
(pk 9 24 0x6eb568d6654eb1e072fa439cd2c31cf9057407f195c4766669044daa23aa61aef2582553e4b7bf1de0d8b97d04b96f46a83cbeb85446d6323836763708b9844abde279c2f2f8d673d5488e33b54b39baed360c035ab9e1bad8d4b9ea23d5d9dee503daabb51dd0de762614664cb5ae50c816889658bcc44684419c8e6e62639abf604c37947db6018514834975311fbe1ba0bf6be09e7ccb8525f16b2e3535dc2d779d04b1bca0318912f8d536f41916c0f0407c58e371ea4fa7882b7c386f453a0cbb80660ee3c13ba68a910968e372ddeb152dacd4a4ba19dd1dc3747eff6bd8efad412fb08ed5ac5dfb0f56e1bf7d52f265a6c6a0de0b4d129b7b762e0790e350b9e676dd0313c0cf26e6d01fba0b9e7f61bd11a813ed0d0a4636c288d36f4073a3ca88258b96e3e92cdd847095c6f28bc2a8d2f91c8de4ee639dc49852fa78b19d88cfa9d189ca054bc311e4c0a17068952cdc3d05cb40a94a26a3ea75ca0c2ab94260b81e1446346e1621676a2d373bbe0704372fb5496e311cae7711864dd0544be1bce8d4350bcd065fa3d0d327baf70f)
(br 151
(pk 7 26 0x527db6aa9d04ab9445dffa8b818fa09799e6f6c30983814ddce30d1f365ce374f1ade6d5ed4e8d11b1ef41b162326113bbe5e8ed1309f7ed763e338c6a149623a789ddf8263f3816f4460f2c4696e05e1e3106d3abe0d57185628d76985e6471b9ba8c99252bc1b0cbbe276d)
(br 183
(pk 8 32 0x639f42699690e12cdd298402c9ef3bef46a77f5dfa5ef984c11ef77097e7ba0966fde636e8c55e09064be81db90e5cf7e96f74af2553b57b50f270d34b379da891c8d286974323162a1d0b64fa752c93f6dbf5391c4a339a77a5921c373965bdaa20e696f3cde5bb25973add72390ebd4226d51461e19cb777af67625a5c9d8676104cd487b1c8eee0cabd7c0c213705c325b34373bc5a4f46d4321cb77937aec4e84b9e0da1e2fe188ed9d166f2dd0f9d813f791d0ee8859f1a67dc6630d664c97c29db756ce17f5293197668aa799b7a5b5e8316d5593352a30cdc032d2dd3b2abe4af321c7a0d8377432353330f5e8426e44ee617982698615a440f410674b08ee8ef7a097986e260ccecae5b91d37be13b53c3de6bea21928eeb94c222b1)
(br 136
(pk 6 16 0x712f0d3a039aad807eaa756255df799dc4b64af8589683a361e4c954534b4292dbba09b5e5ca9db749e320328edb7b)
(br 161
(pk 8 22 0xb4c3f2b54dd10b9f459b20e46552c4172673cb370a21419a26852a786ca5b2aa09bcb4e325909efb45de4c88ed07115b10dd54196c44b7ba4bb2e4d9b9f960c9daa905b23d2778846ecb18f814ebb29b1762be31ba6d1282d52c44e3ea741c4742f5f91d8954282e894e9fdeb2c5aa426f728dc8c4e837a10b29629db5445e48f3e0dc71ea8f48cde07a89627b0a9d3c9121c6b0f626fd6d444826ee29d236a8f53f7e2d7909)
(pk 8 35 0x83dae54d779931176a6d06d8301d67c772d8ae0e4ef0cefc389c27c90a11cf8ef3597c084712fbc29539c6140747ac3b2e07a68043223bbd6d8703c03db5318138a7bcc0c29e6196480487ed13ddecb1308cebd9c405779684c6eace0e2296f6d31fd6e47f14b6ee9d3bf2e19c0a12a8ede2de4ed85b53bdb279dd9e61dada765cf6192a09b8245ef125b1cb48708a7b2e0909a7611dd0380e9bfbe2a66e89486f31af26b682cbbf46a5a87429712781e4e5918e6f8af3c4494ed47032442965c07593ef8e17ba738c0a379d80b81dfaf9975b79826c523b25e6194753a53f12db082e556d4d91b9de9d05c6e55c73bf7e77e1889bc13e5aa3cd7d8619539bd185771190a4de5b825766cb6acba7646d56e8de894eb1))))))))
(br 171
(br 134
(pk 7 29 0x3b4edebbb7b32dce79df7afb213e8959d1b54ba27728fa3133c77dd1be6c7758b02820b81c843f56c4a4cfefb516eb43ed21d3676899da137390eb32dbb8431dce5928c69fde2dbbb2c76b1d3999f23b852c33431f7ebc4f6902e03d66d7f51e6c242edc9)
(br 71
(pk 9 24 0x119faed49f5e955d7e73cb276f6133c9e99ef2bb0d14a9ced4b49f5e8f4aa9b65dca9d5886b6c763da4592d325c739cab11f58f65c4e14b264663d84239bf58474d5431ad9a2c5dfd78b125d4576c95f3b44f3e09cb1221f43ea59e5ebcc97b2cf219269d3f87dd375c5aa2a98761f4b1e71b76ede0ba43127126184c8f25c91ebbfb45f666f4c1d5aeb32d1225a69f40790c9375ced874aa76e99fcf2c139d16a6f512ef42da2f9ffb2053ceef6361a7b2e9268964962cf31f6c75d19ecaaa713ba9e5b0a100e845b9dad3ffd524cb3f91869e25c8f51544262be154f51e12f6c4c2db6f2b3a16e2d33d962223eb18c6c7b0853b5ca7296f564c2d588d79f28050b23b29f648f4c6c9a73d7664f9ddf222d4e8b1b3cec13dd1c489391f13bb4bef63b63e2c5f2d3b30a6b02273cb0ed8f09db31e4d58b28588d329744ed36497dcedd4ed7ac998539e131c595bd545a6131a6b2e3d73bcddac986ad95518267b39d188baaeddf79bb7bcb649b55ca22d42b3eb17d971699348b55a1df6849ac57c13cb9c4b1ef96e76110776cebf7db5333aa5bcfa76b3273c475e2c5de2acda69eef4b67b61fd77)
(pk 8 28 0x77dbfeb16a9bc02d3ef309b88b18f80fbac99848f911ef2422473cb651bd18f7de110451d970a48c4e11013b7242664bdefa9cf72bbcd56fa9cfdd3bf3b0477d5564c2f92f7d61fd118aa65ef985e6e25b18fbbd93d4419a137385ce5e5470a5d74eb3e667b5620a60da16014a1c7c6663ef2c3b64ab577b748c588140a46bba4fa16ec44e3be483977ef4623bbf342aac63e9b0d4aa0cfda96234276b24024447758f6677fa3f539e58f6600bfef600aefdb6c53b762270edde0a78f18f421742a33bbae032905300876e73be6815ec01cfb24c2ca64a760179b1e8f963e42ff6898628210ddbb14d84d6c42b3e2ae3c83dac90bdb)))
(br 153
(br 136
(pk 7 28 0x3cf56b6c9dd71f6593687b4634653580fd5278a9b32fd5fd7b888e7609ded29ff30de68ed311d3b06d623cf0e375b86fce27617c84b0b44ebee88c967b1bb9c77654eb5e720d0b85a77c70362aec176ebae3e9fc623d898f6465973f944bd69d6999ed7f788e30c2a32ddce2712af9c62c46a744745a6aa0369)
(pk 9 32 0x239da16e2370984e775b51c700b74b175d94095e5b926c22dc68370e63fec8f5af64c9e5a131c9625d6e918d4249d985d76e84c6e971af4b1dc27b46bdff690ca8dc539e0d996599ff42c9545fab6377683332bd32c02eb8d477060dbf406b7daf330910695e223172984270d772e91a7607671c6013ae9e11f6635b611230d9d65bf315e32db5884e7ff885b89f1c7735c90fb6911898caf359d8432e2eb6a9139b853f44296d7a76896657a46392a7de70adcfbd954170469cf2534a5d9c799f645c40a4b73b7ea9fe8c3a3650fbc308f27de036f36ab02e723e4f14fd710d77a76bb23af46aebb09de123260946135d91c239cf0db55e6c0a7614fb6a5511b62561bf4260953af4c2d7a76e70b8adf6f60513b2af581710d1109d8427c379bae4ceee71d304954dc79ea7c983001460a4ae2f6c5116053c54f9bbfe62ac57c7b1eea6e2fd23888dcc7651ef3e3942efc4b3be28aeb116c89cb022bc24aa25b482ed573f9))
(br 165
(pk 8 39 0xed630a46e5946f3d3b03ce37b747d652c1d0ed997086816a6d7a697ca992ce3c777c9447ba095e8f3d535f3b6daf5ba1a079c6634ec14848946fc53a3b92d375e42cfb47c8ff9bbef6051b91069dc129db5e9b2d2aaf454dec2bbecfaed47944e7bb53a41d6fa45a4d5029ba76f8dbabd27b1caa312dd537161b94d2729167fc857556ef391cdd318713d0af6ef9297c8ea2222ce14ddced78beee094e8aa22c2bd3b5a59fc5779c20679770dfbd040e3e859cdc37c0ce7b8a3e3ed3b7eb9429d74ed8f5534846146265b89d73baab3ee534b6a07a169e0b6ec2929c6daa164b4e8299a8f8dc7d3d84ceee5b70f02ad98f1651b9da607350f3ecf101f9f02cedcaef38aab74bd0567db5714f048885c4f028d3db2e4d3d90fcbaf8c74fed2388fcab1)
(br 177
(br 166
(pk 8 24 0x7725e9d3c65c99671331731b08aea79d16f14664f24e3168b41adc6498c0c0713ee2b68cc9653f60824d27d08ddc149c0c1f66a928b5eadbff53824c2cf9ffcec592751467673a458e32d4edc56764f509be34eef38d4504292dcc6c9bfe6bcc57fc09e1cb222cee5f6fa03ad7feace05b63efb725c57acb81ea7511e9074ec85e718d6273ab081c8e964c65bc7c06b6c55113910d20c12bd25c961377adb27ca25030387dba89d92f24461092ff99fab39679d3a9100b2eb1)
(pk 9 31 0x4f6d48e9b769370ea3e6b3adcef2137989e8c1247f24590d7e6c09bf50df4cc777da45beb3b2a65927c3c9d9ea88d246091eee88e00b5b6c91ba1edab952862c84b14294ecc63d69bb545baff8c993b6ac56fcc2c3fdef6a9bc768b10a06615ea6a6ddf3baefa91d6d429f27b946ed30efdf6489437efaa4588556a23f6aefab4cef8309d3c83cac551e24db889cb17eb4910bcf3639652f6e6b01f3b02a388e3b028a98537178b14a30bcc3b2c412e38a16337be3bdafea551169277b4551c2ec84d77d4ea09213713d38c3717626f2af57692b154e3fe6e22589d46fdf799d424f3875d9876ee328b562c9fd06e4e1ba3f398f236a92af5c49ed7a747fddddf698244bb4b15ce588882f370edfa4ef6efc1bd386f3ac9994c9a33f53ddf8786b02e8db52503c7d80b9bf1a2be0504876f2c993c2f855e962d546ed348be4e2fe294ec50ecd2ed7927b26c0825ff09d84e32dd1f23f446e6e93fbe6f07))
(pk 8 26 0x1dbbce21b5d91109bda4af1b9840d6c5a6b1a668dd6f7d537187606c92e792b1c69e562b02308dcaf64f78deb75bea21f35e68c473b0bd35bec93d0e8fb7660ba9d1f236bfa84a08deb65cf4d5881d9b9621b92c45284caf0de6b7d21e9e11c521ed2b6060931d189704fd615f3a887240ed32cb748f1f622588ef8ecb8efea9e7ea58f44b691d5bf8919df350457af81f6845ba3769a7646e29a4b629625f34a39346e094ede60646fcb49f6532098b7ec730af45e1b9a4be17d1)))))))
(br 90
(br 153
(pk 7 28 0x2f816397ec7d77c3c931f852e95e679c2b4194222c513af53af5b5e13b0a6ff784c8dce22813ef516ca6736a966094a1cab9de85129b0589c8f8d2c422549bbdf208f9cf8aa06676e222af5d74db1412e72af92fb086bcfc261fa304b1ebb0590b54ae7f3c9144e06bd016c25897fccb7da33)
(br 192
(br 151
(br 165
(pk 7 22 0x76828d16734ddbafd0df548f1aa6cedb64f06a6ce8ac02d26d3318ac139b2dc6addd780fcd610533b0379a34c62b6392de80d542df1ebd4d8df1d96c28d4c2fd1599867ca169fb1cc71af27906e501d6daa143541bd0677a6e06856117c05b1a6d972c8b33b3e379e769814195331de9af2b81cfe6a3)
(pk 9 32 0xfd18a6b4c6299dd9ebd8e974832190e8923c6a679a6b4165b87f6c03abf1c49d387e0244c3c142ecd166141f03a74022641c30d4059f8334d54fd31701332083fd39b7a012efe2e46a9024dd5e5738574b2679553a0faf58405c995dd5af698196b1c0be6357b70ffbec32c4410ac35530e76ed09e023b5387f7a79c3c167875ec5cb130ad86cdce0f81af4686935da8adc138429c30f209999f346af9d43899a6c0b7561b54fc82343f0af2bd460fe0ac4334a2d8d4f39deb611da61b7bf104fa0af2a210d4e795b1304f29936609dea6c130590e5b598b10d2f45db88a417cea2470f97c3da894ec9dd3a6c71db3680ee71317d02fbe71dd068d40bdaebcb6f269cec7f3a76b8a88165a87a6c14ba82a2e896ea76efaecc66be9ccf3cdb7df54c9a9d7ad50d2d7dce3da9b0543ceb6d5df3304a5f14f083e1a8222ce323aeddf7dcbb9db09aabd745ad86bb138d36a74ec5fbb09f59a4db4dda972b))
(br 136
(pk 7 29 0x62c93b5f4d98d44da312e8b4e4370a679d7c81cd0383546089ab6355cb3ee9dffa053e5f77d5242c3410c76c2b7dc4164d4edbc02dbe3375799596cbe1f1a8fcb6fd765af5b954fc25631396551aebddf1c76c5f475495c7267b1de414cfcda081a4fa756226cdc84aa35eb86a2b9d6826fcdd3)
(br 101
(pk 9 32 0x3a8ea3f4eb0c9e4a079ae6b1a352bcf2c0d354efd1cec9238dc1b2fa39ef460903f1a9bdee79db4cea4454c9e8932dd7133e12477dd4e275156a7f4d8d4874e9df3b616bdd4b2e7056b6e5abbed999f47e9c059dee9fcefc7bacd63b8814af555e9341816081df78e1ef46e2093bd5e069a013f0733a039ba61b82984aa4afd6ebbc882c11e70506d15381a7646136f0695d04c246c36e8e5b41a555880b6cfbbf40b779be9d61539df73396cc3c205dd26c493568cb3626c0ec29dbd47c478e80709d316eaa04d8c039f02ac40276d8e6bcc958f636317621da0af58eb4c13af1853b03e12d7a1023bbce379b842b1a6c6a4f876f59690c3a26d4e8cb11633b69f1102d8e90ea9f645f44c05b09451b944e0efbd7a04b7b1b2af38353613214b86be6a76df5b11a38abba1aec4058a044b44e244d30f96221e6ce2c6deb5e962a202093f1625a6bc61b661a9dad91d4f35de0bd455c92b)
(br 186
(pk 7 40 0x194313febc8ea2e72cdf48693e07fc6a2df91e43974cf098bfeb1960b779d36499042b4c83df53cd045de4a8972a9cbaf59cfdbaf33cc33a21b60ed05ce0105779f98f550c3c2e777cbec75a63f5a2d77a5c6a56778241507171daff9230a74efc79b935643f5b27)
(br 172
(pk 8 37 0x15a8aef5ec75aa4a4797f8b75672ebf5d79a0907dded32b8d552c51382b94050ae6dfd54ea35ee72395b50ce7ef31feb48684025d59ce5aa59f6295ed35b13b7fda21678182cc25df49f07dbb3406e3cba57da57b4dca372aaa40e082c4adce3559dfa0f98527dd70499e579a0a820169ad3b71c1a5165504804df162b527dde9b5e8767e0ace3ced4339690d5247b7ebd7795e064a9b62ad974cf2d2c47eb3b2402576389c1fc7ce9da3ee7e5f77f887f04d58584edf02b9a4a49435ca4df055b2f85705eb30f531f3a04eed2b07f1eb6591bb17da9dada1dbc4ad7aef4da74df72b171b89f15677e8d4ccef39)
(pk 8 26 0x39e68ccbd72db51a93b612dd920ad5419a892d0d2124d366bd8d76df805a635384b15525ce1c93b5bf1a95527c1cd7ee99f75ef934c2122330b2434b175820398428c26494e8f6c84cfaf9aa0a5189dde711d95592011f7e17789c36299c0f25cfa0a77ce1295bed3cc2835e6738ecfca9f07d9baf1fa73cf2d3b2534cea70dc75df324241a6bc768cebe6f745b2e23fdd4e0a094da4fcd00955624d89b6e09fc8f44b3e2a8526b09359e5d098b16f73efc1d9840e6f73a5f1e0398427a316b0e3c7fd0c6a2a908fd046beb1358f07091fe76ef8b1b630cdb743e59c46d798e68fddf75c648079cc60ff6adb6a16dcf351974849775d847fdf9d7d6d32c46b3a562d0d37))))))
(br 117
(br 136
(pk 6 17 0xd339912ef2be19d9fccaefcf99ff2573e3d36febc1adbeea5990a75c5aa37fb829af82479aff31141f)
(br 151
(pk 7 22 0x164b75346451a57845ea9dbf54e62f4497c8c253ebcc6475d958df7ece761cb846261f5beeac5cb4284f1156fc9a88ecf1be51115864abb31a32d615df7ea7635718215ba8dcfc098520b325933dfac3738a57c2db090fe4b5fa0a9b32bb31aa7679733f5be3ffb85da9c725982b541f46fb95b88a95fb40ffcebcb5eb0569e1baf82a37dcfd9ae996cb5a68f)
(pk 9 30 0x260882717fb91e3dbad367c73895b39c4c1df799e5aa739d08871d13cfb9123b1d06d3a1f18ba43650ce72c657f23e935b09b7e4ed8cb4cfe11a893076fe67ad84d74b6425d63add44b4c2614acb2779b82cd97b5defbad974fc686148a309048ad9c82b6eb4c73d39b8d79d974765bb54992fa0da09f70796c292818c29d092bb89f738a32503411aada9cec9ae592b8dfa94e4c9afdd3bd50cec9ae3725470ac2337c3b8d11df6ccefd32200fe74622d31f819be4c8b3b6dd2280f2c96e223123be371250276c286e47251596d68ec2bef2d889aee25a14847d7ba6ec139f27084256c7415bf2e98cb26fbf84d1e65c1da78dc1b11415364c97cd79849d7ed3623d78d896e35ccb8dd1ad64388a03afde8623efb35fd982fd909fca4fbed74c69fd9fd1666a35ed761f74104871e3f2d05fb2737e83e09c39106b8713b1304eedb3bc56a25f5163eca14796daf114ef549b31b8482cf8c4ad6c5fd311bf4d723d6d45ba37131141da12d0304c13c7852d87c278ecbec30981ce89d687a67f6cc0311ebc12cae14eb2e3f31e63c88c512fd5ac5f9d21cacd7e99051eb6052e8996f695)))
(br 136
(pk 4 10 0x130a941f1cd5ce742f369a0a7567)
(br 118
(pk 6 22 0xad6615865d0ad9eecd219ae478188be32dd9265699df64798f227ad21832bc7fe55ce5d03b6ece08cb8e2d41d798f120a917f4e8b592d33face9d2ba1)
(br 98
(pk 6 25 0x16cc36c45f2dd276e2716f504f666defcac3c9846db2a478af9b1536cdfef15fff9bf7f0a99c392cf1e5b5d089c3f285eb08661ce8b3064dde96f9daf)
(pk 9 36 0x1a9b3ce7d994a5f30e54ba0875ab1e37550ec3e99608ab2196d5cfda3c571b88aaf2d98c5ef30b78f55711a071b2bfcbb370945804c6d95ff91f6d990b6b638fc6cb356aecdffbecb8a948af15a3ebb7666317c131eae3e98fef31d4215cd936fe2bece59cd4f2ba14c7ebce6c23096cd5de1dace73f58e6c7854773a11308794615c78fe12ffcc7509cd84f3fb158866cc7ab9e56fcc28af5d10ebe24cf2d85f8e16c4412ef72964e7cbbeffcfe79df9089dd53a30aeb758ef585ee75a02952133e09f217e99de4df941bd2d96617974b5e6ea0c9d31faf1b99435fde6a73ad3777e822cce46fcaf89c48a6bcdd83a09f2779188cad76f3dedcd7f135e0f0d2de18565bffbf4ae5461ce8313ab40413fc85fa6dfa0966657ad8fcb84428722b9b13c1af92eb32376bd18471e7ef7e27a8b04b4c25b7a186ac7ffe79065718f79b6e2096bda62b17b2eaa34d07c8763528b3cebdff9660bfd632bd6f35f08b5fd58f3bc72222283e3700bcedabc22377dcaf155b1ad3b04bbe5fd53f)))))))
(pk 0 0 0x0)))))))
(br 158
(br 120
(br 176
(br 133
(pk 8 30 0x940f86cccdd8ebc74da63dbec7373c7625570aebddf33e594179e2bc3eb1a5f99edf9378eef85704ed6f9dae8bf3dc60d463dd39b45f3b489747e67876c70451afc2f6feec2a7d793ae65ceca8c7c2b196bc951c2b398fa460bc8d7ff72755ed85671fb856d9ec3b3698fdaef91cc42a51465e5aeb935f2f16d1c46b70cbbebb209595c1a3b25665f701f4415583a563136aedba7b77c9363f6257221ec67b568e937e54b74bcbe4dbca50dec6b8ae4522892bb4cc959ccba14d706fddaf33c7d6fc2b2bb16b5df5cb78f641053db7e0d078356816edf723b639ce8478817a4b78f2b815bc8a1aeab4a37951bc6bb4ee2df74791a3b0c97de3)
(br 119
(pk 8 26 0x4a1923dbe6c888af8c55896bc21852a71bde31e3fb89be1499f765e2110e784296e275ebe12b25e3cb4a11a2e97efc81953f17b0acde7976cc5b54797c40b6dfb59daf3da8a8b8f1547b37f093b22fb88af278e3e54cab6f6d2db5e3f63c444579189e39a4613b2b6bc936f7ad5207bcf6e9ec0d5ad7bcf73b54b23da70acc42b78c170f4de2aa322944ded71770c4bdbe68bd97a3c2b5f2dafc4bd18fde57a3b31644a80bdb3784adef187378ddcf964d253c65d05cde4535f8b0778e26a1cdfd99e68a1e37747aacfb91b9)
(br 161
(pk 9 26 0x7f93b0673bca5e5f89beb83cff5148b00f6ec485357b34bdce3b3a79db5eed0283126b73c6345a62c6ed96c8ec5bb4820daf227c82cd08a05179cb5d87662e7556d797ef425e15c2f3daf636a20ec0fe7769bf78edb787a1eb0cbe9654522a882911419761701f3935fed788e3b0523380645bd2fcf197c6ff9cf19442b79ba9787678c78dfe1797cda6213b97b16347f4e05ed6b8be05792778b6f2b0a2170ec981ec3738765f8a3454db75eb73863e419e31e37397ec3d53ccd1457b11403c5e8a6cbc7b4d7f80ca7079fe7d06819e34d8763efc655bca68ce03bd2f80f73af5bc97b169d82eab539e332c934ebe33fd35af2fcad19d8b94bf2cdf88a7a7fbcf2e7bcb0d7a76bca8a230f91d2fb0c47aa63ecef8c1275975bf2b17b8b6f11c18b5ec3b4d06d0dec40e3edd239753556bf2c91)
(br 174
(pk 6 16 0x7a4657915dad78191ee17dcb77ac322b356aee56daa0d83e5baec8f0cb9df777dc2f59ab56de5f)
(br 175
(pk 8 21 0x38a8abb06ed2aa1d11e2fc25da5537d6d5e43aae5f1281ad15e565b81495b78f64532b4bcd73fd454ea336a095c95fee3c8fc27cff3cf475c972218b7550b7deeb86d8bf63ce7b94e9720fee5b578ff769dd2f26a5f8b0b7ddb2fc09b908ab3833ac759beadae2ecf43db622b75be96e9d3fd1f5c2b357b107d8a1d95c2b02754d515f6215adfae473dae4452207cfb9d8e1d54291154eda91e3908a39ae97823d5714f0e8c7fe5c05dae10cdf23b453c84cce4bc2284fbdb97e35ceb2af17696e946f2d0a716fc8844c42571543729056d47bf7388bf2257048a57c690d124982a6c877edaf37b16b917e5662e5e478498b2dc31f28c06228e238c40cf6c79545605ee4e71b)
(pk 8 30 0x18f1c6891556f629b31f345f8a4f3ba3b4b6257af20a57b1bc59d1614f117edd4ef2e112bd34763b48ab83222158576a5ede5b04bae4788bd80a46ac47c2a686556a2a6c4b8db5e62fd6479d79d08de8fa7f98bc7b1c620b968c5f5c45d8b5eab356ceed08ee9fe6a886559ad45bb3b4aedf0c597f276bda332e7b47118a2a37b3c8bc5706ab27656e72fd3934de23721345e82da116472351717230a47ec747af6e8924c142f4d8195f8dba4de0971f279e126de7d64decca2b1c46e46a96a74dee20939f4f80f178f5dada75a8ac7709ddeb6b904bb97a691e0fb1b2326e9f06abcf3aaed033b88a3e94c46bb3911f23338eb1551d5914d53caab7457f7))))))
(br 160
(br 151
(pk 8 29 0xf1278baf47fbbfac3b0d76c5369326bb54948f4d1ea3ea21ac1f11e2adb3d1686bb60770b26dd29dbd2663946dabc6b8da8ebd38cde4a7f967f4498f57a03852bcde4af64d2d5d8f5a6552be3e0ded7269e95e65b1e8bf48fa7c2f788d5d83c0db6c35d8397896abd61b883eefb6b54de4a060ddde9288541b1897ba4dfa398c62c7f23f414b8dd068d97647b4d812381f98379c3d83c6de942cc6d3ea2960d25feeed)
(br 161
(br 180
(pk 8 27 0x11a0a5945c68c4a70abd36b0c1f3d3f7897d3fc96a486bdb5bd6ab6f2d8152cbb76d43dcb87ba7d04ff7135f545a1201be5725da38a0d62e0a474ec336b74054b595e944b3041fa8a9b1a971455a120392f4f9bd265ac35446376050342a08fd2191f6b0cef5cd63a14f36cbe8fd04c6f58b3e7893479ab219c56906240a1f2ad19e7d49811a2ce1aec5931bdbb687307cdbe4b594fcd1b4d32ea8a5f4aaf591f5633905e7de855f2e2d55dae52e2e7ae4aec7bae49aa4b53434e32c97d61bd6f3dbc88bd2b96a091cf2358b98cf26b38ad781043d55b30c6a4267c9e355b890ed51552cff5acde8ea8b8a628c48e765d99fe55dd34f973dd8b897d37889c6bd79e94f97a21fc9e6a534df861beaeedfa0cbbe7)
(pk 8 32 0xf2117b84634fc8744836f5c5867a5f40af1844f1ac8f1a5c553c63170c8832f9441572d57103ce45fdd3fc11fc92c696fe929b54ba716d0797d3770d763128b9e363769fa45e784406f1bce298a7a055f51014ff6eadaed8aed78d64471cb0d76c383ea2a881e0a8c46224bf5844633ce2aac1974f214bf7b045fa71ba6a871eeb1418d5d964b4be25bc6d382ed51e71443d1be5bc196d96665b88da45ba32a1fc906e5ce16837f88f1eed9a0b40c3261fb6c64bee863cba38077ff161d3ac78ffab514c99ac8d91e35e7b151f768f4b2208d63d604ba5f5ba7bb2e85e4cb2ab465f517b))
(br 183
(pk 5 15 0x30cc31a6f6335d19fedd2caec9506ad0b315b544eba5bb40f4d)
(br 166
(pk 8 32 0x1fe6b072397c6b25e8ac0e4c6b0c728ce304b3ea2475725903e1a945b0fb6bb337c5747b6a858cf8658f83e3c2938ce6f5ae4c784b147a05024a70a23e359f44b1c2925772883f23ff72116ff15dbc07f580e2181b449767cde067f9ac8ed862929bd14ce3075712dc87c0d232d399be5a92a0bd6b5d14b66f4391f04f6600e0f83d459f25c146b4fad65b064a6f236598f37899c0a3e5e2160943aef91c8eaa63d67db564d8604d397dd24b967f78934c6764af36919680a57fe8ae46cf9b5d24a7fd720f95f6d356bf212f7eb0e14b15d20f83f9715c8376ee85cbfd369903e64f75dd6b1e9ff768195e6f7146c67e5e4ba891e467fbb361d3ab3ad6961bf2f07dbb562dbdcaf23f3)
(pk 8 23 0x3ed50ffeb9d7fd8da21b857b2f11ebefb9fb3ae8e8cfd91dbb3c92f02e45aa5f77c3496bde20af1807d7e93f63c6378d225af3cf86f2d37eee07ff79f2ead88e5e6bb239fe57417189a063c6af440ea29f98c0c0397abb1db6f597d9f1ae72598f19b69cda1f3c6cb8d68f99622e82c38f40e4d6b8d014ada578c6b3fecbb0ea7039b47b3a1126db038d708cbde31ac0cbedf1b5e68d9e6414d9c7c5d24a8f83e65dfe46c0f1eb0ec9fdc4df94b98ea89b5877acc646cbefbb7dc87e5be3b961e89b5f72d2bdeb6a8be96cf92e46bddd12d2ff20ba75f72e5e31fd13c87cebf49c623f36e9d757bd6c788f3e0db62ec4b1b045830725dee12f1a0d23a5c6b8c6dec578c1f32c8dbeef33dc6f22116db92597c77392bc97a320cdc3)))))
(br 172
(br 161
(br 153
(pk 8 24 0x2a6aab58b62e89b4be96e060dc985317e78c9eab193b1f3cbc679d7bb4f37231d51f2152b76e1f28aaba2ed79feb48f288302c8603ec6340ab736aee5e259e58b0aba1545b821adc582055da6069dd5852e815454ec8f935c9fed7bcf7adc628cbdaf79e47aec97ad3f0c40fa5e14e302a532dd93cf8ae061a6d15f164706d6cff2434b91e25ea5af2d9fb3e635f9e70c5b16e36c585028ff740c5b567fa4323daf5ac96f654d44ff893c97d239e52623a64f3d88facf8fde791e90daf55a25ebbd)
(br 66
(pk 6 14 0x2f536564ea24282ab8faf5bc92d4ad2e1666dd7768bf4bd2e6255bc832f4761e97d0ec2b4b91ef27eabd897cd7cd)
(br 174
(pk 8 24 0x2a92cde9d329ab8965dbd25cc5cf95614bd032d00e9f88f0407a6a9882620b96850076082e6d2b28b78de6b8ad8db8b1434daddf22c8576c40de7facc61f2ac0d7e0507ed81f01b7cbf4edc8f3c533cd25e513565fb9ee17ac0a4a4da31b788b3cc7d3a38a38ecab02a39b49795b5e0bb8445a74df6c5da0eed815049795dc9af3af7334978c622d2fc536fe81556117057f45ca900b5edffacb5e5523eadc1168ec2b5f0d1e7f9a22d5d20ab97b219e669af312e5452a9fe0b852e5bada1f5197af20b3a053fd0535babf89)
(pk 9 30 0x28a17dd320fad458f818fc1b9316e3d3a5b2fadd5f8b5f1a437097eb90367d523f37a68edf5c1486e15124cbe4bb1e7fa74172b035487603573d97eb94d891cd367f83e3f6d5c2ab2d1581fc59ede52f4d0a2fc3421aaff426d1215e49651521a76e105cbf2b1f5eb0ed542b47aa40a0c07d55af23c967e9acf92f12f552b6ea76a2572e7aa69a4bff43b3daacb2f3d69fbf19ebbda2e2acbeaa12fc52caad54284379e07ace9d25eb447533cbd60b969592f7e936bf47c1f055b829a7b5ce4c1a2b8eb8262e5e893d9fe730af8de78c43387a979d6b6f8ce63698b853abd5c93bf276a770cf3671f95836d17550344ad82ec09c66b836bb5faddb8dcf3173b4bd566e7f1365a7c83fa15afc62ed87ddaaa3c8d7ac76c12b048abba4bd73cf61d8fab4368d6f23f358cd796c44cdfeb3ea91fbcb28115bd64db16f259035178f98bb3aa9fe0d47c626d4bcd7a29cc978bfbd3e97a44851fa09fef21d8187df2fb1))))
(br 153
(pk 7 24 0xb65f12b68021f770a19a9ebbbb33e4f2da385c78e28dc9fdb004328f37ca2f131e6d57832b916f0d9c5a0cf28cc7b16794ba74f3d737cd95719f7676c25b6974863bc48fcec95eed16f10323dd3775e7928b6bfca206ddb5bd814e2b9a271cf9c29723c8da678dab56bb3ae8e4b)
(br 166
(pk 6 12 0x97235b23a8db4ea09d8bd9329bf1f12e62ceeb3c7dfa02d79fbba36848774bb1fd63692ed9)
(br 182
(pk 6 18 0x1052f4d03cbe5fa3b0eb6697528e3c7ca45ee9f97bf5876eba59fab03eca62b64c322c4af35d8998227cae5e8acc5a99763b32a75bae94d2ffb13771605c824761c7ed7bee553c629fed)
(br 171
(pk 8 29 0x412fd8f05c7a0ff1368366324caf59cb779d125f1f38fb17adbf136bf23deb4138ad39974175b79b7e9700a685b774b92f511c65796e65340fb1aa64113ebd79ec4da67e2c775112e5b8fbb1dd1d9f194bf559c611eaaab4b8e30f98f23a8b97ce39a05f3e3acabc49af36aad36a195132b8ce937d66af6fdc719b7218eac4ca1d25cbe3f3ce7f7e3c92fbf515120bad9e5747e679bfcfea19c5e674e3344d3f738652f51725331a259f2dcde5fb933e5ceffd63ccd6d25eeb25e4db9b3945aaa299e77636892ad6e5f1fa6809e24db2c8ed7b4d73e4d34b02feb5b3ae0906f4ab5fbb5e3)
(pk 9 33 0x822e93614965b564a17a0da9128ef1527e6cba4da58fa311f8deb46fa99af3bdb4dcf8c5fbb292f1725a5fe7fef8f0e2973f1f1fe77c6c548196e773797de34189156826d239dd12f189b4af186b2607bb136ba58719b3978b43e4789476c5c6e7a0bc65563a59364b010993c6bf6aa5e0ff12d9b189b44592fb962ee92f91ff41da5e5ab71dd2f6526ed8d5865124bdbcf2f156d2e0c92c3bef181e6fab4ba949e58ab2f4ce62f38178fb1b1e389f598a06bc79f2e72662b299fa2e517978e1cfaa8fa5a0d94a0a358e97ba4de64eda5c78cc44d78e27c8341d86b1d7673368175f59f31aa62dc0ee46ddd1a7faedd2dd5021cf2bc97aa71129f225b64cef3516719a0dbc625d734534fb2821dec7898de314f9d882b751d08eb978cf3e269f6a8ce23b68ffcea6995d23dfb9f7c79c70e05d3af2d8bd102ef59d6314eb9f16ed))))))
(br 180
(br 116
(pk 6 21 0x6e95664da4a3f3de8b0c4a9764c2a72e9269581e2deebf48f711a9d876178ddb696a897b019e3ffc25b678d3b0ec2f19)
(br 151
(pk 7 30 0x5b1442a3e19dfabd6f0a8549d9ed1d8e5916d132e5c0f24d36ab26cccf2ab4d8eb47b3f79368156e5903e9cd7de8cf6f32f1f1a0d4a5f8d7ad2b269fe65558b60a3cbb6314fe4bf54974f63f7e99ec74d578b7159543464b7d253821c6ad2a0c3f4f670958d35f2e3d8ad3ba43398c947e971e4e34e5f81e06c757bcf2ddfa19018fdec55d8a092e4731)
(br 166
(pk 9 28 0xcb0c417ca89c646721ca388f3b5b13788cac9dc48384637dadb27fb025fe03e38127da1615a8a8711864d631b3e6d639cbdd3167fd5896a4599e4a632fcb706b8c22c1b0c563c8c41c4a78d92e2dc0f25e2c43cd16eda1ac974c997317f3e8a39453b62c09f0ecb75a3223a96259ad87c4038d2dd12509a711821b5e04eeadffcc580e0b3fa96c67fc630963d4a41a991581529747ff0a3e85834966b5a25d58a2fd42d1f25762ab5a0caf29dbc3bd390e8f23c09c46d379c20942c28e40f23c31e14240aaf035592d9f256333e5612f0a5cf20915d116e6ffc9fe064b378ace1cf92f6d691b0c5213b25c691e6051b84ffa16233cf9dd140a0c9d814f463259172eb8496a993fe859934635e5c4b82ee89647ab2433cd176bde7b7edeb412540cff0d140f37c9635bad78e50b3c95e0e6f230c54e54f212b4afeb0a92d40aa2a35a4ca16719e625c45a120c73b5a94ca0d7f86e8ff63237ef963d2196e64dbee2358dc084aee8f04ec2db28bb8246b21c8c8f44b5e34fb1fef35610ec5814af96bc4aff1fe6b086f5aad2d6b028ae0a8cff2586418e1f236848c44ab25f40c96a9d9b42b897e05a25b9c50b4b18c15c623f5946ad5ef7)
(br 161
(pk 8 21 0x1faf7538aa14686cd8bba4791a5cbeb9c629a5d9c8720c0671dbc6b223f9ec78ac1ea3798b531f5a825b5c5c46cb18b836b85b37163c83650cb9ffb718deed781a9c6e1e9e76fcb7398c872fa0db4f846b6ecf1959e54e9b3136edff0b717ab2d9560dfe1be0dce4d3c7760f8f788f2e20fe328a5501d5a3cad40623ab78c5dcfb2eb67581c5b3399471f290c0d125d7b9fbbb02aad071602d6aaa2abfc5d47a5d102934dbe5e7b9cf34e63f5e05bd0d3ebeb5e6564d3b6fd58ab53b1690cacc9ad8f5fa13e6d0a05bd07d869ef622d744d615afa53bc654aadeb2eddb9c0d5453855e995930d16d176b8b4aaff2f4fa596f)
(pk 8 35 0xfaecc598bbb264af74586aa89de7da7dcebb64f8852c999e9a5d739df3ec7a1649be37e593257bd68e87ae3d89c4bdbba70524b92677265eb5dbb153b8c8fb2e3d78cacaede59238ae725f98c7d189ee6d104c4498af78ce165ce60721c8eb1d795a65858bb55ad552ed1e236bcfcfcb558d0b4df5611c774e358523d21c8e928366d23d9f0f5af23a0d9b5547e3fdee1a8902abd341e90ecfd5957af4491d3c6978a2a896b4f183c6eb515aaf30860d873c45aedc3137a1cab5632c479eca19d90f195ebc358f40c8e9e5a50de795e6b9d9605ce5bef88b5f66d88c072a9d621f16ec6ecae15a173391de4f70af88fb8f04d1154de3c6569a068f852632351e900e8b5e7f96e7ba6cafdd)))))
(br 212
(pk 8 25 0x291a6abdcffb2605ff5c4a3da4d3138bc60efd654944bf4867753a0a814ff78c343265dd4e92eed189ee0db1646be2686b2edd1925c941f4da88bce951578afab18b3fd5678ce22bd590ec5951e4027fbcc3b251a0f3f42867744383e4a6d1e9e3470eba5c57ba674ead2fb18d539281a2fa23c78a19dd135ce768f9373e30caa307ca217b68327a0d0d9455662150685da7d1f07c94daa28e0bd7e6bfeee94e9ee9625288966e7c0a547d0a98855b4c518a30533a2bc55ee6e9e98ce412e369c9d85dceed2d236f)
(br 192
(br 151
(pk 8 28 0x569d96f5eccaa555d73792d0534ff2d4e81dbfde63d3cebf8829c59bae202da3a41f9d766d4d5074700e7fbcdb72e0a4d79d335b4df7231eda07beee723b2e03afc34ca9d031fb1fb4fb9cede4addc98da579886bd9707cb2bd1a9aa29feda3fe74d7988dabf42dd215e4cf3bae15cbd9d22b068ad2ce1f271a28b4053685906ec1ae9470acc43de3f6802de79b94b9f76e8e30eda60baecaa6f0fd2d2f4e5f)
(pk 9 27 0x1d3359f6fc7aa72d768d2bcaccf9e3368ee9463555396eedc31e3cb89ddcfac85a33cb0d529b2e99e5bb15da6d65d2e1b54aaa6bd6ae4e9ed0acda3eaf44a5452ab3fd88369ce94b90b46cb96f8f32fce12f725792d8e067ae6954b4ff5f1e33692eae825f9863b4c634ed4a5ca5c6282048c66d9daed54f35ce5cacc35b82b6fe732e8c1a6b3dcbfc584b2b4701ac8be239bcda5f85c762f92e9bba1eebe78de49d4672016db1819e4aeb4dd2d4604d147741ed0b5c67ba6cbf42d2ee2027c6f97491bcc6b1f4e30484b07b54528a8701043ba5054576b1ab97c5625dc679092de7dc76a63a0bca259f713131d457942ddb3a04a74aeda0c6b62b77514cf1f8ae8d9f59c6b3b61609c9812da15c1393f2313cbdf1e0f345ad4f641c4091b7d63c7b3c2cfe2c1ee85a308b1af323a5fab897889d63f8e7ccf8afda9dda8ed576d33eed36b8c777680ecbc58af09d7834ee066f1c91994c5746a75a2b7f8971be3dcff15a432b8fb474876399e82d7b16c7b28107c8f1ac12b396e8a6f4d8d4db97b))
(pk 9 32 0x37ee68eaa9d86f3c992d7e919b4cba5b9c3b2ff14c54b846bfeb30e4bc589711d153f90c5ab91932c6c9767c7f6c0524b99e091a61db59ff2065f6bdc215f2685b2e8c7182716b47f988c5fef68e3afab3b57e67c0ee5ec069a51237c5c2f59692c8de316d1803e0a8b5ec32fed9db357a340dc4f191d56052f44b9fa0782c36bf163f3caba68d2a57e313698b7b9bff59af78cdf69f1452cbf2cd36c3ab0f41ea8d7c1c98f707d86fd4d033fe6d188f7b6c59c68931a435e9cb1a3e8c423b6cae12650534be81e1c5beb3f7b4bf55bd81c83cbef94d2c82852a2ff2d9ecf192f72e70c4bd41c59e37ad727f8ec6addb89958b11bfd7ca8e9b6d7bb5ce5f2abeea73c67fb55455e11b5b2ad2f9c14aa5b84a17e914efbafd1ce7067b3166a81731ff48eaa3f4b1f6413176f2eab5c8557e5bfb81712a5d1147ef344b957f70f89a0a569c9a0cf60ab0ef60381e5b4bb4cb37ef16517fbd625eac89d79faaa55fdd68d39c355e0b66d12dd0b28a5bf40caf5f11b25a25fa4b83e2a622f)))))))
(br 114
(br 172
(br 174
(br 161
(pk 8 30 0xe2fdadae4d39795aaa8183b734e9a682b6ed548763fd5cde2fcd0d26d2f4b9868f91c46ae5f25c34dac513dcd3a4592f37b5c04add2f2cb4c7d3fcfe6fe21d9f1c52c8d70dbcf16f1f543651cd6da6b41dbff14b3318acb99a2fd50db50ad45b0c5b04a38713c73c06570e795565275cbc97945c7c69f97dd856477649a97a7518fda7b3e71b6a9798d769b53e2d54b8a5c06be1a7b70edb497b78e347d356ca2daaa26d4bcdeb21f15cff2a805e5246ad588e3b43aa99c65f1b70c8f8301de8579f5cbb4140b86818aefb2656fc0b4a456478b99b238052ea247565f822496c2afd299867f379cc1b524bbd6ed077e5a65f28bc87684f3723fd72d3219a033697c34af042b399e65eb6240a2799418cafe01411ff4cc6ee45f4c8b4567e2f90a082c3a4ef969)
(br 171
(pk 8 20 0x99dfbf8b42af47adcb77f3e265b4dfd143a5f25e7e2d1de5e972acab9b4e99fb690ddba860952f569d329bd7690c1537fb2ac1cf75a11b52f2100aad5e36afee247ad601237adfb32cb7dad0d9f9a1e59532f372926e86758b2909e2d4325ddf2fbf69d890b7ef9eb26d1edf56b23bca252e55acc931fe85dae71f97e08c3b64d4c93627724d2d59f2ac292eef96cfd5343a57afc47275fda47f2685c02f2cf9963ffada621b649a88cb5b8df5655a2608ffdf109f9045fbc82f56df9a52e715fb9)
(pk 9 31 0x1fe4da79664a6fd9d60116fb18954b41a09631ffc84336140c425f98ed81a254219cafe2659d744424beda6db4a2397379f28adceee59b3480504cf8d66c4da25e69419b31bf9c624e3a613c4f21579b66c4daff7397c5f0d19066a6094d6dce9e694167d21c19497cb70caa66d66c7db83524b6498a62897e0ca48329774166c434b79a7627976527ad37be31b785f4642fd09b544ae90dc29a17d08c8339f1378d93271864b2fd0250b3e5fe29f53e31b4f3893dfc18195b978bf5f4de265b4b79f109be1d394de9267c85ceb71fd8e0c76219718d13cde4500dffbe2b92fcf9a58da097c7f2d4e249a0b3f370ee4e22baa5ce2bb99ededbf96f3e6d1ff340fc4840b790c7c4746793be316accac761d2f103c4b40db9f26d2ad768758ef2b730e166cf232798937954eb2f9a52eed)))
(br 139
(br 153
(pk 7 19 0xefd263909dcab2f61cd2610a9a944e29726e5ef3cff3090bd9867ffa6550a187c773d973378b086d85c7537ab1fc752e69749cd8e31bfa5ea2c1d11fc773e423d8ac48c76e4c74a8a198e9f9813175365f23081f389d3db8bff2126cd8e7f63d7689258fad)
(pk 9 28 0x8eb922e04a3a5cbf964b9c32e56e3523ec36f9448af588e067f36d3b2dbf9d647b4d7604c1349868fa113bf2f5ad169f9518c13d2793d93bc50addb78556f165da76c38ca7e79f86c531825547f17ade45309254a58e5f79e4a825a3f095c3739f38a142c8f9c07b6d3db5253619323525c8e65aa7d533ddc80bdc929260123e2dc4c5f50851e92ef97c1473bfad1ee6c65d412d52ddeb4bc77df96cd8852aa62130d2f7611b7f860b21bb58b1bf09479864bbd7c21431e56ef593b5a90c8f54d8d99e3bdacc3cf9d6f45b7682ed1cd08e6650b1f16ffa39f39e5ce7e25c3f5a6d211913201eca127092fbf064d5db125f34cee67c287fda758c377c58d4317acf5c4a6cfefdb3e2677e973b59f1327e89054a25e70fd7c267f68442c5b08f28eb622a3d515d8eb7311763cf6b6d98ae232dc804e31f57689194c2847f772f7d667f9c3befd68f61243a67f0c8464f590af8d263e5e0a5af3713de4dbcac51386e4c65b192a555eb1ff9e5e5f3d6e7c33d7d497a34e83))
(br 153
(pk 8 25 0x319ff98cb71fa5388a1bcc5bfe97c63e91a98e9b5ed3b2395e4663dcb4fb4de79548cda941f0b74b9648cc7576c5d2e197e4716f4406145b9c60aaf0956feb08eee0f0ffd297e2fd2f86e90d76850c7f066a9fe9e5523f18f8b93fde5b54e795ec3829553b4b2f213c830853fdeb8fb3f8e816f4a27e1fd5b166931909509701bf9fe67aec0796e9e3f69c7c0f8ce3bb4c7ea32f2a8ff563fb69085701d48a997d5853491e894dbd65da11fb0ca97ac721d7b2fe2c2a47ea619dd2e23f1ee1df25b25e544be1bbe5f47033952396e6d48647a246a8f92f07dd20d763f252fa325e128377e3eaf6504be5fd83a6d1fb3e42e28779c3f6f6ef98ceb28b32693276142afe63f542b3a0b9548f0e2fef675aa48512ff62e078ffd38fad)
(br 160
(pk 8 30 0x2ee8efd865d98713c677944b1d7aaea9fc513c28e2a0bfb3e5b56f2c759126433552e6fc1e238f98a4f03d1c942a20953ff7e04d111f1d37dc806d5c5e912fb6875aa820107dedd2192556079e569b48fa33788c92b3629e554e1cf897e2b18abd554c1b42d458da69f1c7d1e03e8fae70d9f411fa1d2f90ed12d350cf63a0bd7d57219ceea29a3f2fa1d063bfef387fd937f37f12c79948f15dfeef8dade38f0de78fe1f7ad76471ff72794bc7faaac9931b3ea27962a63083e3ec32e7a74995164d812a67cc6b26a92f3fcc6d5eccf2cdacfa8b0f8a37e55ce771efe8d)
(br 116
(pk 0 0 0x0)
(br 223
(br 161
(pk 7 25 0x25c7ef22b4dcbcda1d85621b6072f3f97d15b3eea1b303cda1d8ce5f54f0c3ea4a76d52a6342be1de803acbfa3ab2aa5bd5425d54340d7a516c3bf4ae82174d0b736f5399367ec0964de0d062ab1862174edaa24f959bc0c34c38627cbe3e2aad)
(pk 9 26 0x1fc1ab464ac7ec73aafd8e8f69d2f9bda6fda10adff5d877b642650ad68674b8c619c5682c74b66f77316ff90fac7b2ff3e7e8ac33b68f31d91a5f19c3a1646a23d9d6c78bf08f7bc7bbec765018437f6982e15db068ac57864158e07c2d34eadffe31e5a56df0fdb43563da6678935a77c740b0b0ca0d8ebbe031f31ceeb624a32d3799641015d857450b67f9cea18fb31ef887e9e09751961c2be75da891e28d51a17e01ebf0fb02324963c0fa78fe1aff128ce46a22526c07851afd98f491fdfe0defa8c7c7fd9323baa5b2de7197d66f1bd44da711ead783a6974bfff2512fc32127392e0a5fd5f51c3c544e32fc5f8555987fb3d6f38b34865b2c11ff9c5a8c5b5fa12b47dce3fd7e71e92f96e6d37ce3444bfac844f2d8df9b4e8438f865fd8a07dcf7623fce19f4f9e56d8a575de3cfcb9d81f463f8481fabea79685e1c31607f896d3627848cb28b79c7a560dc74ae47faaa050a18fd041435ad3e04d5aed520cf8e87195b797aab54bce2ca2ae072f))
(pk 8 28 0x7086ad928fcaa38716b4ade78b67e57afc4282c70ad68fcec98b0a15a8b7b056ec945690bcf2deca462892b2fda6c333cae3fbba0aa40c0d7fc726a25945baf84a569731c7f44be315db594f51c24b9fcacb34931cfc7b16f15bcf8f65fa11907e970ad690b4c4bb78af465b8c7d262d7c829e1592e06c721234979feb0f6017e9d57efe3de1bcf27aed471d384b49737804c61d97b2cd6c9e5b8c815183688241985bbe5f5de1c4bea8d5214f2351e7154b504a8265ed9f1f97c925b0923aec6d15c49945f4b9089fd46449e7511523c5)))))))
(br 160
(br 157
(br 174
(pk 7 22 0x12f4f13d2a6744bbef59cf1f79ecf92eb69e0b9fefd37dd439edcd44966fe3b8355b3e67dcbb9086e6742ba5464bd299ce4649bb58dbbe772adae0967c9779fbf1b4d753932f592ea2fd2327bccc75332c978b9ea54d8c14ab6c8ceefd32dbff2539ce738cea2fe0673e1bcf289b4ae934e94f766376950ffc3b547af35146c6e7a8a74a894f49e4c8186b7701d598de68f)
(br 177
(pk 7 17 0xb63de4cc2ab3fdb561c36f45b0ee7cbb0caa3e22dfa0ae5e68f5d20c20f8fbf4b2ab61decb6da62afa330ceee71eb6ac3b026f8d662c7caae31860fe065e4bc55d23ecc5ab61dce6307f54075b628491f23fdf4bd877381e3d1adc8542b84fc7c1455fc0cee2692bfbbec5e715c150964b9cf9729730e6b83eec4a9e295373e5dd2979be594601efe2b7a0ace84f5)
(pk 9 28 0x26956191b4ea4ba4ee4a30dfcb53a2ba533c3546e90ab08daecd660d6c39700cad1558561d5d855088daa8b4259fea30dfc94c6a37235daac32cb17cc178f3c2935e8b14992c9512dcbd7ce59255139755a6a73541c14c5dfa16f3167a4cb23f20563fd55214b550b3cb264ea4be9f4a1855d97991b682f213bdd85414eef242b9ab0871d1fcaaeceeab1445ee928e2855c87f71a533ce7a7570146dbba20af95c99e19dcebb3b88b21caa7f9098147aafa956050bc338dbca4bd49974b4c0e8f074d502f13dce5572bbb7458610916557acff37d727363d8113cb22bce09fc39287867ae6700bd9db2d60572a924ceefff53cd1f5a8cf062a8ade9ce19ff4064aa779b15b525caba92aba5265e05e61e29d93b83e079aebdea61a50675cac81d4ef63f40f7992a35f)))
(br 127
(pk 9 28 0x49c79347e2abbfd79b148d68e5a6ba49e2f072cc8d8d5c278c7f21c9e3556ad0ce60ba25ae1041d769b21d242ff580ecf02a49fe9ae93aa70bb84301c97a9e6c826a4383e4f3982ec5ee418abb076b9d9492393c1f7980fce35093051a9cb97b8921762ed50bc0476772a38e63d72ecc1b07c8c9e9bab01d12df8adb036cb85eab6ace84e83e6c8d3393dc22a10dce78cb3ea7e863ad6db1d44b41fdc9a91e1aa306aa418ad2a67805df02b53d5354fce892a7a42af779945e342c514a54dddcbf972658e52f2523d242a77c259a46349942dfc679f89d468e3db188e9e63f48bc413fbcd4e4a67ad6a1d5bfcc79964f3add5c23101c0dc3abaa8fed705c1aad4174dbab7f6c05ed8fe625f749d6017f9d2514cc48b7ff1ff1d18c02cbba4ca475d9fe473a23e34b49ef3d12474e835d16ab521ff8a4a472b8ce1691f577f4497c8f8ef3033bfcaec74aa4a4f7483688ff8e892fd387f4abb2f955aa4f4bdee5b01c079544b7ee94d21caa0be3ce45d98cd77f2d3dc7a392f8691d4ee979b1c95e317655874e8f6f7ab2d9e303bb85)
(br 117
(pk 8 30 0x7fcbc3526688f4029b5d82fe97f769474cda8c17f9e90cea931ff04a35328bb944cf1e8050553b977c591a7e5f441b7e83e4673f3293ad4c97e9bbe75e90081336c362b6a94f6ebb7515473a9ddda3d06c1f7fc4a47e60ab0c979dd49924c7a15ed23bbee9492f84b727209f772f629dc85e78fec7b1779e6da2e9539297de42894b2774127a5ee93fe0d9530f924fec5d975383f95467fc8f3990e495c83e47eaef97dec7f32ef2397497c8e1492da892947aed31785eb79e49bc60bc355137eb4147b09f24bcf6fef58fe54c29e8beee1ffcbbebb2fbd662f53b90aea8ff411be47e4859f152f967a8ee7f7523c3144a92f17e982f251af38fe5cdda8968a82a5e7b1f824ef9e9df771ca487f2aeaf188c14fe2d3c76c84f6c3f68d)
(br 177
(pk 9 27 0x7ee5d8125e6ba48362fa33f4fb01cf5b51a8e4ff4e9844be6706d9f213fd59fa1ab0f3956941e839843e3d6574127585dbbf1c97cb23b9679c3fefd2f50e31563bfdeb21d8f37e0e615597c2cce848727f90e7ac1e5e23a9de78b27f7fbb47a3ecd721c0907c75ec0761aec8c2f30d1f07ba47daa6e711b0b549792f8fb54a98f11f97952574a755614b913254e4c98ff1e897cb174d84f91cb9e0f8d6bb2e5bf5da5e3ecf8e4549b1b26d33c27c7771894354bdcaec178f9bfcf8d75385effd18c254cf9c83c2b91ccf8fb3e2a427715deb55b3e47bd4d888cd57fb3e2bce73a3aedea1d9237fe5923cff64c2f11953579fa8f5fa75ab038243679573b20db3e2aa7250affeb92c91f466bf57e8ebffa363ce5da195d735308c1bffdd166d011d9599bf4787b9c6fe77215123927d36550e85e54ee4ad4fdfe3fd127254c8d9f4beac1851d4c7a71bf4d761929ff3c87ccf213b91d36395ca5e0e2e5febe052155b0c2197f95c84bddb124dff4bf48c5505e3)
(pk 7 27 0x145d56c520742c724c9dd769b6398da6538536cbceb049783ca28e75493c9e80b445e7503d2bccbe11fcbb4ff0bdeb3f84f92f369fcab2e0797d4ef639ca82aecbef7047bf91e897c54933b924f667ea6ac90de3)))))
(br 180
(br 139
(pk 9 22 0x3c8a85e487d45115c7857d4b78f872b21ca79d41e594b7f560ac7d2e1c8ecf5bab85565b8ac8f3fc6a3f63bd82ba2f1863f8950e6adce711cdc9560f1eb7b27adc2d7adef1b16efe7178cc5e9128956ea3d4a94d99ec72d4ce35dfccb28a3a54a37f832adce315ae549545d99967b49117b92c9b5ce476190eda9be5cf1752ab2e178acebe47b4b9280de362c6473f50bc3ff5039250b0bde5bec58b65a85ad60c89f7eb7cac6bbd9560c24fbf9d39f0f635db7ac6a7a2de6cb278c7fe755f91fdd4f1965864cb9c6aab03bb9127ebb83b90d4df052a97390ec0b54b70ec8f1adcb68f1a766bb8ba9ec14aa845a0a421adc81dd8975d9d935caa3592635c97ea3c6b21d8566d62cec7f491ae594ee670d4359dbd819512e2d9592e9ddd96e6d2c8b3d49dbd8192b9c0f74a36f)
(br 153
(pk 8 28 0x7265d39e091c87fb6c7273ce45bc2693859e7faac184a12c582aac1b3b7e8079da3024d4061174afd265e49da3e1c3845c6b3b22cecbf52d4d701e5cb716e8c676eb512738e86702965edc991ac5701c6833093d5639475ec396f9c70247018ff8b41d106c338fcda5baac061203a7964bd39239508e957923e37541be124f07722d8141daa471a97273f0c4ce6368c79398932b1d563f210241decaa6fb02d55780fa4460978c47cebb)
(br 174
(pk 8 27 0x1accb97606df74b5d4f725501a7a4bcf0ad5956b41442af13dd9f1176556e24a3a699fec72a8292855695ecb0feb97ef122c5dae4b7f6ef595e4aabb65ac42aff20ad14619124f4579a7d19767a0912fe864ac977504ba7b895bcae4326d2dcae27919aceab237c57a2e7ef11df9d760a37ed65b9e55ec30c8bb7f55aa876942b389eba432a95595cda5f4b70ec93e6b2ccb51aa9e4b88cae9c5c95a494fe7831b66b95e889eea0cf20a6969b9d9f2b9096ba8e7cba9d445a87119171c79d3cb591fd5fcf3d4e594981956f)
(br 104
(pk 9 27 0x1bc3d4ec9ebd6f03f2e7646f3cbfe1a09595d1f0d42b0378ba329c1e19c992434a6365b2ae2eade1171f15f6b0aa1c6f29d5e7b44b5aadd5451f4b8c9ad6de25d696d5cbb0796db4870496e5928f594305ebf39c2b44b7039d69d8e9bd860c2b0347045a88381baaac6b195bcb25b3266f46c74179ad564b8120f2c9070c87cb83d07764c3754a3411e2e1af13fe881e472dd863b02b5f5bcaf0331928d60797e594ed1f0af63bd5e412ab033785b8f37aade4a8546d101d2e0a95e18458af38a427919297d378525619ff4c9817ad67caf7921411f95b14290ecb2323b2465785e378cfd215384ad8e1d81aac35facf864e42b7e5a6d7606712a39072342ade5f95ec327ba452a2921d2154e6379ef592ef26d4daec562a2f0559715838d6ea652c8d63a27836dd155867018ae19f961593e8b1d79eb5a433281efd74864870ce1df38e7ea94738f6d8561a855ef50caaca9154c9d20f28dd8761555836f2166336af427c1271aec94b7265fa90db503dc4343272378a88f47d864f44b2e0d4527b1)
(br 97
(pk 9 25 0x53b4fddb8d15b123950c94f9cb70bd6518f9242b2bf6206d5a91c658e856d547fc88ce4388a5bf7626f052218294744ae4b91deb0c85fd4051a178fcba902a88494ee73b06b1dc72894e3418ac468f88fcec50f84236312985159c96c4d881c9e3509df8c7c79f90740c8a47222cd723ea4e7a3bd82ec529da0a24e598ff5bc83b5492e13577e56c74893961c0a7c9fc84977ad930c9c5bfab7c2b19669f2b032677503476888d3cdfce37e6f2342c859f2dd16aec42fc38ac7356512883a09c635932b292fa6d2c934e4fd4925cf6c398a0c8251dffb701b163903b19bff3ca38e8ffce318ffce3b04cbf814c43ba21a05bb28d9c9b4715d3951fc623f9c6760d0370a9e5aba9bf03bb80e8e23952a584194393b23b2dec1b7637f3aad8a73a3e15fce9e9d91aac7e73f09325f5e47a03cde320d80e197b276ab492eca8e6079b2b11c8f8bc0d8f276ee4b98753f52792556c573e3a7e59fc3521b1c5b8c9dd56c5738ec0adb9d85e572a1929b1d56039f81976a7c0b546dea1555b55d48b37e63a9d5cf49ad5233024deff0e9e2baecc59501cac63a7478459962b30aac22c5e07924d736b1dd79c659299ce45f11fd8f03a1c5dc7c872347a397)
(pk 6 17 0xacde34851f8258eab2c8f22f3ff38def6a9156f60c9a8e15ea61a5c030a611edbc0756fd264972bde6bb19c590bc7b6f19056bb1949))))))
(br 176
(br 137
(pk 7 21 0x13a09df849c9a945665f83e2d6b89e458abda1c91ed5fd857761b57f972337ec2b663905e5aa72ae05744a233b297daac769c891a1af338953daa31235b116bb37b2ec3e706f7fc48ae7b9d76ad85ebb193a4ab2d2b4e9a4c2f2572fcc7bd86a1225e3)
(br 127
(pk 7 26 0xc572bb7491c8707d970bddabf14ebf05dfcdea28267b9417b54ff17f863eaa9727e592d2f87f919ae1ee3f6cbf5dae5fc872f8d0e76f8f91926c52d0570bd65f78ce73c61b5609fca5a7fc49e355919c846bf07cb25135f9c5a2f168d30e765f0341ee2f3c8e592796eed07cbf3286761bd9dade07d04be90e552caed44d724af4b66d2d5e50fee482f195)
(br 157
(pk 8 25 0xb602f4ea957b4541f23e293b11dbd22abd7383f1f3fdc6151afce126fcaa6af68f5b4237b2a97c124243b3e6d190b63e596a954d2e737c1fef6691a3277230abce693de1a88f72e03d3c4fe512956ec739538c8d9253b0d4729502ddefdd8b2e5bed73bbf1f3545576ff813f93278f5186abb23aed652d91966cb91b3485ee91e9fe1f1ceee5a4bb3e42692df4bc8c876674f2ff2165d35da1209efd8d9994d433c4acf230ce5a6dfb62d53e47a7b63bca43aad972b9a4ee437261a10505cb7e52a6dfb3487a6fcd1a5e625e796fbe27d59c4ac7f4b8b74d3fd1e109676ee44f23e89b6875fb12dc96eacb2efbb97215a3a3212bfe7c194989518d2c32a3f814ee8915b3f6cca67f6bc665c8fb9c8d13ca61a365b10f884f4d72b91f1a7761)
(pk 8 33 0x65dda681dfa76d994b6edc591e7959831da776c7edffe63adf9f4c98079504efcb7711491f03dfeb97b05ca776f4955aa2b2daf9647b76b54e46839bba22a4e524dfafc1fc95193c56ed38d6ba79c338554bbb70c5b0d74be4ddf4147c1fcb527ed9fe0fb6fb55c848767ced4b894c523ff89c4ae6d9b04bd897b92d85cc9ea8f6c35cb3e82695f1a4f248c8d3fbf5b0afb433965d8a9d87168052956d1d3e49127b4379c775f87f2333de4c50434eeca76e185b6c64572d7691c9209713fd86617b068543429fed3ebe2ecc2473b4ad167c92724eee668543d2be50b5dde3))))
(br 192
(br 151
(pk 8 22 0x477383e5511d7c47ed00852384ac0e162af499319e3f414f232fc41ed9a0aaf794d70aed525762d24bd799d0da67aaa0bca682ecba9c68c5cd47127360c4fc34daf627b1636bdbbe43bd615ce8258e94f52b467828fd76d323238308e9ef33da765dad07c2185273848af43bb130e9ce7e210e8ec3bb153b8a657c1c9a4395d3b72269596d6b1d63aa5df1fe2ae38956a6dc4872365fb02b605cb5b456efaec6855e9068a79d05fc253da6d4e2b23aec687e575d9b5693d04bf4b9d2c333c943795f941e5)
(br 116
(pk 8 27 0x3b2b9653d8649e93651200c2e9ec52514b2e033bf8af19d284496d0fa561cb9d9d876572c926d34e9cb0b894f1f2829236f3df477c758a27695b57637d247fef9875236adc9d3a7979c77fa41b78775381e449ca78ac4f9aa95f0de5678c739f1e5e377d2e2484f49067703c6ab69d5f8091333b77cacbecf9b4bf4d7b1297c0f2c8f6291e674d63eb2e46d3b1581c249e32f93a97738ae9c12ef99ecfb79b425d7c1df91f9e30b8c60b831e31597c3b1e9ee68d)
(br 171
(pk 8 25 0x2b50876f054dbfa757a0e774167f266af925c073dad18f553b92e78cb4ca9d37d762d18f091edb896f165b3692ecfb8f293b25709e3df42d1a7b3f07b9a6942c588e975f3bef2e172928245af69d2fb3ecb3556df19dab67b9a5b6f62d1815e5a65b2379772d2f8be6f34a77971bf16e2217b578539fabd76e71c55ebe35410fcbf34fe2fb0cdae9738f735367f4a050916b79e4bf710562d1f23b850536aa78cc58247fca74b9cf1955e4fe46e51daf6e501155ca5da373855e9604c6c523a73c64cb78aa725dad23db08f6ce34ba79ca0feb436d8128499133e5bc9bc23f1e5bc7e8c3f9d269bfbe7957846eebeff)
(pk 8 33 0xf222675fed8fce590e5f211a4ea532e92ef80fa55dff852013f82b7e65a995e49749bc1b048702ad2106e398f3fcec1acb2daf88c9e492daf92ecfa0ba71641da967da7681ab50485ebc9bc96ec706bc90e5f27b3e4b90af6dbbe7d18d1f2dce96fd6ffc4300eaf0b01a8ced2d05bd9a7667908d71b1f93069f6d9247e5f27bbe85f08c5c43180ac7631fc1bcfb4d91ac94064b92d393a7ef2343fef3b6de03e90fe4b98d5e7637f177c714baf8deb6293ca4a164f18b5c37e32c2838949291b1aef97dd27f278480ab49733d8f211f852e927bcbbee2313c84925b43f81bc8fddf279097d691ba402ff1eb24a68fe4f2fa0a4a46e09b5c44f0921c579291a1097b78fda3b51adc63f6e2c7f7fbbebf01d9fe5))))
(br 137
(pk 8 22 0x19ce7a225538c7ce5f82b1f14e7c5b0ce73c7d26364cef182f44aaed46cf2e7426510e18b41c076facb83ce135049e6d959d255d1a9f05a78dcee93f03549aec7495b37bcc6ac5c7c4678e245f37e4673d12b32ed7559cef2842928d39470e6fdce1f3ce3a15f4cec070ad8b4ec9257a21d9c8425ac5bcaacac92a2f3cd738b84e58715d18d70fbd98b7965cb733c7eab53b0d8e79424cbf576f58f68dce78daaf7)
(br 157
(pk 8 24 0xa5294b29a0924de6b623d6cbe9aec64c9a454a520cc34603874a75511af91b79e5e80c5f9daf4a92bcd56ec4eee9728d772dc8ee204d71fcc6cd9a9495443b720cfdab0768c8dbc7ce152d790d6feb65563cb7264937981e9db142f6d18c294e5f353d9762d0a2e79561b8ae4bb4ed8ccd99874a49d88d8495676f95619dca0711b78d1e23663e708d8c3e3f8c6875e324cc3a71efe8f66fc2af972011579bb11891aedfae71cd69a91f3c7b518bb6420f8a8d5faaa2dbfa760786d78d1b62cf59a90ebdb2e49092b)
(pk 9 26 0x5a8c46f6896197c729b02fed0fd242f2f9fe65b7d5b9a71892127851f5b9a5f72ddc5308668e716e5d1926671a2d1f46c49093541e4b83f4a314eb941f11afbd9ccac29e76560bdcc04c7dedb415f3d59ee11ef32b1c6898e6876f3c92f187f78c78d7c93410ec2f23bf49979e5b91b3d8fa73a4dc85dbc65f07d6de78d4b5dacbb174ec8d930562ced7b9ae9558bb78cb5caab39315eed702f1e3591e3a23f3997e69a424cd1db6a26a8bfcd9fa1f24c24a3391e3f3c0b4e0bdb43f5dafc9a6a0784591cec077b3dca98e82c31cb84fec9b171a97ee919e5af74a07dfd1f3954fbb429c394573e7932cbbf58663d1ce20abf7b31e3b1fe0abe3ff38cb83d8b9ffa62fd3b1efa4bec36aadc5bfac47de3712fcf70ec02c9b172deec73b1a25b570ba58f39cf6720a3c6bf628c5da5a5553a483b74929fc4583e62db3a5eeac42c075764cbe4923bd81ee707d18b4f3f2ea73d8bc6b9abce514623515f80ff3c5f9196eab07dec46f3d7671bf57ad569955cea97b97624cede791b148fca0ec1d83b7fe291c4c98cb247491aee6076d7e539fb308f36d3f3ca26b8502db2378c8a63c692769e3469d9ecb4157ca83))))))))
(br 108
(br 174
(br 136
(br 117
(br 105
(pk 8 31 0xdf6f88b86c5d2e733292d88df9b7f45312baefdb9cca36d9f651b636b3a670eedf386e54a48e93ee670ffe5a2db9b9dc27d3a41b3e7f216bfbe349f74ad6ffdd7414db3cdd055feda09bc291ff9c925a623bc48f372931fcda987b5db33c63d423cc5c267a0bca6cc77a9186513993327f693a8feccb9a299df71f0d3781d04836ce1665265b192d0b9c251e763baf1944533bf64f03976950eab52d7d4bb47ace6905ceb4a41173cc9d5bdaf24ab8e63fdbd33b112fc624cac620abe12e6545d2e70d49f5b51733cae24d7c56313f)
(br 159
(pk 8 31 0x9e59314a88f7de2544b654c5e6796858aca28e67b5e7728ba51dcb25f43bec4595d09f07704291a86e61b0a96786ec921be556e4984b6c6894df09ebe9bea524733dc213e772524fc12edd86333b5e1a9907fb64742c8fa2516f926d63f9be37c44577f2505ed913af06c13321b24b186f9e6173ac5715fd11d6332e8e25da9f773b6d7ea8453dd59489947248fe3504a82aff4a4a2e2930a927c25d0aebc180ec1dd36cb6fe634ced79f71a796858ac92320317d251df5)
(pk 9 24 0x1f72527cb5ac49a3dcde622edf57639b29bacb61702eb7df61123c299047585ece1902eb67ddcc3222edf3ae0b854fee944bae7cb6816863937cdaa3dcd3c8b50536faa9f0c9d60b9beb3838eb23da46face8c46c8cd2df4eb39ebcb615cd856e2e17495c997f3ef44a37639a8aef50c732ddbca9f191fd475e385ce672da6cc49a311e3640e19d3c49d113d19f4eada3ee4d8522cbe6f365448ca8dd5a5926fee2b055124c8f232b936ddd50c9258c05154d9276d4449a323c5724f84a235ae78b9f33a1d0c98f29d39339bcd2576bc13e7f74a1653c7cde6fd8c564d88e9634a15aedb5cc6f4615aec895f13c196e3e9b3320b9534855d794c5f153f032933f82b2e7d0ad4e65dcc933698c52386edb458e727c33b5e827743a0c58d0ea8bad91e0e5d23e7fd1b4de065f38689dc5177b916950dadf5118ca8fae304dfa35d8a9b74bb5936db7523eea946d19264d5462a25a20c76bb923152d34832480d76ea653e8c65b77e77f2ec54f75aa22855b471ac845910aa3e6d2bbceec8c2b46d8e6d275e25f0a0a91752b876fb81c453b91a38d)))
(br 157
(pk 6 23 0x7572852895126dcb10f4b1b573a5fdd737d671de24576788ffda53a74c36633d94da47f318308f5b42563fd48d2bb721d8c5bf2d)
(br 105
(pk 7 23 0x3f413cee44523b0c556fccc4934e851eee66996d5e249de269e38aefde196dfb47b1b15d7c059b3f31ce28e3b30c3b41a973912a6ce62814b95b7354a8bb841b329116ee6240b8e7ed6d1e490edd57e3abbf4904beb40c9f974fe463144a09556b73ba97da5af)
(br 127
(pk 7 27 0x1ed87f1dd3d28c48ea913fa455b388dafc28494b4444aa6e71cd374aa66733c3f81dd23e855d22473e90ca6751f215689f863af3a4e9475db4d1912b657c929fc4086419b91f5beb1d27dbf057ca4da8618c49e59e0a10d6c4e35d91e3953a548de6a72f924948eb4b39cf5e651af2aeb1691f4da45c9dc6a3e5d236115a46d7c1)
(pk 9 26 0xdd51114da2a6c6ee3f82ef3b9374ab1b01576ae93e47b7e7f821dc8a0da8b7ef38f8fe8d9fb35b4cb9ab1f431bba88fa7bb7edf5a60bb1e24577967efae2c817891ada6ebaadce7bba58677799fea4fd462354d4576c3153f072fb88aa2f3b97efc88d7c3b17e3acfe3cb6575d8d9ccbe2ba252853cdb4cce18ae7e515d33cddc71aa1b73e4a20d893fc115d18bf0d70b1d04aeb33ccfa7e8eca90db52148c56a23aeac0a94665dc0aae54efd048254ba2ed58acddc3b61ceef1c0ad2678d2e2c770b0d52f32b9f87e821fa0bbe3675cd282f3237e423f5c5477361fd45de67223b82bf6e92f8ad387e2a2add52b14d22a34150a6f8640faa155f07f94daf2380bd7f334aad122a348d4623868af91534a72c292493c553a69708948b18d21ee3528fa0bbf8be49b5536ea4738d0edc7da74eb31b12839fa25dc0380eeb23cbe4f558eb22af8e3ad8e691cb230434951dad)))))
(br 116
(br 127
(pk 8 26 0x62b986bfb0e5923a6b8ffaa659bcbea230c69bcb77397473a29a6932c8822c78d83dc886a8beec6cbb6a874cb99c628e31ac6d57ddfa85997ba1cdfdca494c996d58765c61b1ee976a606ee8348ab308a51dda71edc8ad92f6f8a66298661917f34f7c4dbf8c8fa1154422db65d8623fbe0fc8bfa47c8fbdc88b60fba5f329a6cfe22325939dbc39fb7051f8f7fd4e7912510ae76eea9e5874e2044add73bf974f6fdf3eefd1105e6770c53029ef965253c23916196e1abf034e76f8faacbf1f964bfd4978fe9ac618f553cb32fdd4455497c24a39f9fa47752dcdaeabf7ca0d4bc2935bc827f2fdbf2f86924148f69b495)
(br 117
(pk 8 25 0x1be4a77d44c6ed856a22a7779b9c84d2de3f5d8de95c43fb7974cf6fd05a63f77fa4efb574f16e54faca4a394dfaf8ddf61964491a0d196fee945ce24d3d9637cde37e99dc4f4ae237f7456d98549ebe23d6c7dea3b8fe42d2b79f736be36fdfac323887a9acef8fcbeeb4a4d36fd05c21acb2e86f8ffefc4c549228ca0f9b434ffb0d8a692496e512b77cefb797c94e7776e910fe3e917b6345a17c699d4a5bf008df5b54ce5b29be36fdccba570256d8ee64f8f4d27c158650c133622b5b87f57ef8fcef95d7c0c9dfe1b6572eb4d264bc32dddcfad170b3ceef84f6fb784afe5637a4c6f2a3ec915384775f7a224d7c6fb6ea17)
(pk 9 27 0x64bb30c0a176ed2cd90ec2cb7ca4d9fa12ca5a82147259b6d0d74236789a5f723b4451a9f349d75b7312f12b98e29f3b279649d5288c3d5514a5b5f8262431e1f39057c77ef8d54ae523a1d70925e7bbe3f739b63e4a7c586825d55ad864129cd866ecf6e9b5fb1ba9f1442624e2f713684fc7195ff47e9525f49961a3cd9b4d2198744cb8976e17f3753e571c632255189d5176bb78f97dce4926fbe9e3196cd223ff68284da890feca52d46d21418f933addce5f77cacdd0653c566ba8894d4c881dd48f9f74796422c4ad8644251705da76cbe7572c8f264ea5f498afdf4f16f4fbccdf15d9627f48d79790b9430c94e9977f0c39a7bee1961958e7979138644429b3a85696f3a85d221248dd8245d6fbab9e5efb9965b822bd38851e051a79756925e7e1f85776c335714a2d565c9efd61ee846a6a72c96e49755f95)))
(br 161
(br 106
(pk 8 28 0x6621db9d6cb3267ccbc90aa7ca53af01a32db965f7280d1ea7159f936aea93f823e4e17f29490ab87f22bf1fc19e4e4236b6ea594468b32f784ae636f07ea742317298dd73f9bd7425919b54e4a6319ccbcba70a1750d5a03e9e2288aa7c8c85fb792ba9cc65d0d2d159bc2e3f8bd9b2b9169f045d60132aa7d6c45cae992f4e44b54b94176fcba5a46d43bb0d7512c18c60834220deb9fc9e2bb6659be10c72c7429752db78938ca47375c185)
(br 101
(pk 9 25 0x6e91d44e1385af32a5b9dd65e75464bd527f4eaf4b305d5406119b37b9c030e9f779efd7ed2cdf2d35c729e6bcfe5a446fb28448e94c844fa71a5bc4b8912ce72f751d8857a6650ea5db0e59a4b9ec318a7417065a35ea47f090452ed92fdf9fbf739dbd8c258fa0c233646896fdaf2f79d99008c47ef56a41f52edba96c10fe24de9cd3a6f062234f3ce76f213cfccb54b494c92390d4d824d2eaae0ec44452b926b682eb825d4feba3561d34fb188b94aca4c6d73c49bd210d133fa28899226f6318ea622babf8fb83bf6229fdd75b28b986bff05c97b50fd746f29fee755d0371236e8ca4564529cc81804feb5baeec5bf5b54c8462204764ce4cef96354f96fcb32dcc9699d677e86d6a391bf5e53f50ed688fa670766499ed6228048c446549fb632ac9363b75355760cd)
(pk 8 26 0xca13e5e1ddb03eb696398975aea91e25ccee2691ce6c0ab4dfa8c102f506f4b0ed086f3865978485ddee2bab847d3dcb21aa234f398c14185f855d0298a07f746fa14491e31fde8b0c0fadd4e6d26727ac9abce449941247c04ae4b73a480c5b9cc1266525df7d9883e71224b17e02b66eed4b5ce3b17e8ccbb9ca763036f01adb9c68340c6d714b52f412337965fb97739748a2315c8b9da42b32e3beb3442066f05cc7625d5cac30ec47a6e0d4abaa41de99fc4b31ad2e80d7e239c97bce0ff5688965a5d7298cfeb227b68acbd5b86522bd51492f57c9b4a62ed39bc512f544de969e5f2496e25f3896df0a51244ad420334ad6a72d2dc2815125a3153c186c6b9bcba5721052ff508b0cb25f3796a312468de459d)))
(br 106
(pk 8 26 0xecbf424659664e7ca3e97c6fc17ec8f6644f5d174fc0272d4844796eb570ac8f467912876dd43af4b3aeee00a6ceb97e1d9f98ddf1d6ae5173df1d5e2fb94e37ec0182d3e77228c5579fa8d4e4b31b54e12095a13f95d69525a158563fab84f9c63ea596a175ddf2dcef6c4f31485d23995e5edd2da7abc112397e499fd09cb6fd066c2bc9d2bd3c8aca4e668b0d168c2dd12305d3a5b18cde2807ae5b65aa6143f21158bf77ed8efdba90eef44f256e97c45ea28bae46c7e1d8d6cb97c92319171435d2d6db50a5974c98735dd56c6b79b2ea9a533f61dad3b262bcb01f22a2da31e1899113186c71ee918d2894e4afe0deb9c3d22580844243b2bb780d3f6d5e6229960db298ee15fba24647755388ffa718ff86dd1cca2972f411fef5d25f83)
(pk 9 31 0x5aee4aa22d0a636ca4b222fe744d05d3aa9f12d2ab549d0a0e6478b291e0d9192fec935bc8fdb6d54ecbba46f176e72f26f3aa62ddf97e8237a5827e89340ade293851812b694b74e73f49356dd25fa5efd23c8c96259157a7873db17369225af413bab56fa22d2f328888b9c4979d33a49c5125d54c9349f3bb2ee12bc929d2d34aca4960a3270a09dc775a57f7c4be5108df3414eca6cf2c6f98e2bdea7a52fc34b7029ea84537bae0bed40a27b7cbc74b7c35c54e37d3c6b36bf76b97a1dc3bbd6f75c35298de0ae93bed5c571d8de12e2da1be5eb7994153c64652bad656ae68f0de9eb23bedbda46f17ade5b9a5af4a5fa3086f797a9edce74f31429a7742b24cc6499ae5514bdba236453ad7849ee592d1096eeae52c9eea29de728abc96708449ecc9969d24daf09273cb7253a2ea59e21450424925a56e76e88a557292c8d532ce2aa58e145afe12b4ead9c20e6d3940401f30af0d8a6bc2485d2a92c9f86822de8305a1334760fd19fd12b60974869bc0ddc7f26df2da42246428e1fe6abf9)))))
(br 180
(br 139
(br 127
(pk 8 26 0x3dce733d375625a4c323926c5599cdd1ace37af6c57b39bd6ab147d7459967f74fe58bd39ad4264a8f6cb2488ba54ed241091cc2a0e7e29dec2bc50444946717b8ef50c88f9c259cd5f907b31def95b32cb75aae774b14d21d89bf3caa9d767be180e7f6e95556dfaced79eec76999e82eabb651baf64625d5b84feba3856e360e60e2a2781e727ff26537b9d4ee93dd76eb525596c323ec1d76d56fd8dbaa6ddc073b94419ceea20e5bb1d664639b26ce67b110cbf64f80f33f91feac77d301f1b1fb3704a2b30e6fe9b713daeda67bb1cfa1dcf6474f1ac933dd9e3cd13f2a4ccaa7c9bd567f116995b9)
(pk 9 30 0xd7c91ebd3690aed814daec6747d86e17930973aa31d172e8dfce4d83f338e6d25cf15e96f1644723782a6710cdb5eda80fc24df91fcd4f2925dd12e9580b45dec6118d06e40af6d508f38e40fe785d23973ce4442a965cc6c36bcba57bb39c1c73dc95cf7594b5e637b7716182f48e4d23205064f645686fee48b8414ca5d0cb9d8a08a17904864ba22b9dc36c72070833684acd215b0856b528b647aa5d3738e169582a16a915460e9b9d52cbfa9cb684c9bfe2a0901eaa37b49d60a05c5b5e0ab7baec2a3d473f90505564b75392865af5ef5248ad8e82a22f35e2daa70cae3bdc98ea12d9879cba150a215ade0565511cd58546e85b932b4ceb6bc7b3b3b918b1d7aa752971709a86a2f03e0e79ea0542ab23cfc2279ec5ab159afa2e10c875ed952adcc6a7ff21587e8254deca15558a960ec109fbbc58475630f5d45ec7bc720e361f9ed3638f1cde195d83944da075495d8e3852f9e74b))
(br 153
(pk 8 31 0x55106de635a3ef205a918ff54e05472ec8a5df103c94ee1328fbcb1dca4cb10d492c8956a2caa761dfadd4f7381ca27205333448ee2a9449b4840e078e4ee4ad70aad65c3dbd3d1250a9c96e07a315606542ab495c49b0883235b2e6a5877eaf54edd32a7bf9bab904b1dce5abd3b81e4a3962e2c06c5e90c97231532450a8323e44238b2c92864692860d54ac696a19ce37491c0f5d8fee47fe72cd8b233092d7a470ca21a0309618e4b7279b41a54d2bd0b96f8336a521169f9c48bc8fe278bbba446311b9538fe091f8a9a4e301c077f1a86bfb1ca887e34b656e444188f851c985680c16ce08b752987c8540b56cb813ff618671c9771662c077232790397aeb308fb0ca580c7eab62d1bd98eaf)
(br 160
(br 151
(pk 7 19 0x374a9bda7c27fa818fc991bc1dc4c6154722c56baadd1ac7e07d5e88bba2af248af0327f480e5dc7c940977f961aad965955623f3b701d1f7fce6c3511a067e142c6b0fb5569ba423c7c68bba20607b281fab463d8159492eabd0c26a07f275b951b39c5565d73976af5b39c192ace6f279815da3806f6ab07cda4ae74663067e9fd)
(pk 9 26 0xbb232a639f96bb7133c1b546b9c9a92e937af40c949bef9c19e6a6d4454b33508b2bcbd6f7391f69f9aa22a478541dacff81f2a91701556b5ea06af4aefa069248caba422ddc5b9af667a50c0f2aaa7ae3a435465bd5bea6d52c2738546fe8f60dfd757300e8b9cbaa93d925d2a2e4ac74b2ec374c063acd2a733bb886a2a0775ef5fa1fc198d864f3697d2c9ba9544068c07c19f65711f537bd80ff5613a8fff5c9a1ade9501f88f7fa6fd6a39cab1ceeeaca2a81a3ee730855d7b39cd2fc8fe3fb29321a9b2cbcf47cb6bba23f23910c2f3ebad9c473c7e571f60dd509f38ca376c38e42ee8e28e4cada5b79636f3a166a9fcc54b73b0c729e23d36b66a9cceb5385795e814fc22b472618d7396b061752f74a9287d430e291d975153869edd402d5d25185bcd19aa0649213786b9de6e9fdab01e31b0e2a35965ecba390ce423f1f601bd81fe7aec63c304a720cfe429e036f3f2fa4da1561f3924c5a203e5544c0a6484de1a7fc4fc5639fbcee959c0db58306f1221978fa50d8e7335f5b9))
(br 116
(pk 0 0 0x0)
(br 104
(pk 8 26 0x1d8a14d9d8bb97a290542d049299de5c4cbf52c9c22deaf3c6a4c964af2efb15ac450b0da25157238922212a96381814de8ec2337959269c11a27edd00d2d6723a9ceb7501ef5a6df8d4e5a09945add476462b3486a9cca431257048ff525d1fd8453bf98bbde11ceeafcb6f06d16e8897a65b62484f93b115a9d6527e159a7e8b8bf412596e81a3e491c976447e14a8e703b0cbaf26323bf51f0657857bf9bd04bac32dcac15077a5d8a8d16ee82b5786b081a6f47442b0cfd22f)
(pk 9 23 0x1126f5d8afe15587655bab16844f2a591a60b360e7f32b9c5d0fdce5415468e09715d8de2f1bc2f2bdd4f63da59d585af442b3d92d52cc9fc0f03c3144193c8e0ad11ad86079ed19d7167519309455ebb258ce512bc0f746f512ba6818670ac5e04bdb9d244f07ef6090be887e5663ddb8443563cbd8ad6ceb1bfc2abfd288adaa6f5d95e4b1f6e612e8d9ca27b7702f091900e09512323bd87e563f957fee155cce0c98557d40a6169acea94d9a425aecd793b9cd8e09c587f1ae88193cee22dfa1925b148e49e708d3d37db1da7c4b7ef131937da52dc34497569f1f86b265619093f9298c552461ac120d8e5b974322b1f9c6f67529f5552de3b98cf6722e8298ce72b16dffa8658e393dfe59d4e6b6631ace30d548ab741a9227bd8f78e4d09c5896e12e82552d34d9d667872309ecacc4de06770acfd8f562911868e12b0d3dbaaacc2de4c9967396e692c9b496fcb0782b4dbb1782f0662cfe3b0a85716e7dd2245436606dd056381ce423fe585e2a3f6fd4e2b7530adf93158b6987f0beedc58a698379e57ee96cacf3d3c65c7cab13c56e6c230a3c69f8fa33dbad1cbad11))))))
(br 210
(br 153
(pk 8 30 0x1d76d150aaeaa61e4265793f6eeef910391a9c3f994cb3ad4e46eba522a257a2a63b9f8d5ac1ae31b5d654ca8874fd18d6ef825ec8797a570c9b3687e7f0afb8ad1045a52d235161aecb24fc50886f38420a6ad17dc0e2a11470f0ae1af4478a211947064117d51fde47ebb0563cd8fa1a0ffafe6b3908b77b4b5220ce290f255adf7072d9507fb696a44ca097de8987ce77da6e4879c823aa1ec89f836e7686c508914120732af48fa45ac21103644911145da2f63973968fc542523863fde8551845a4356fcfe7b06cb40e890cbee7191aec54720895516902ae5768977c72d527b9ea4e7c3878d54aef82b9d53e1ac7319fc7d16eba0db0d7a6923e9060fde489a40d8aa7738e4352caf)
(br 165
(pk 8 25 0x5d861cd469145603d47a8c565458bb263ea166930aca5d25bbd62cd76aa3317f328a781a7b9a46321768f36e461a311b0aa8346314b1d3ab91d88cf6f315b164f35c32942bca15384c52322a674ebbe5b92845c79b1261569e51370f553a87e1d9a4297296e5924a8ae445e6fc88c2a15df23929ab4469d4921d9a48f03c7d7388d6e597993c072379b5c0aab9711ca245730e245f23da7aec3bbd0f647e44f8792868c83064454b08a628ec92ef828ade64aaf)
(br 171
(br 172
(pk 7 21 0xc3c57afe85b847e4b5b231531d6938c131a1e0df6b39b4bc887dae09aae72d2788b8fe69e58471f5185d79486f1f9539b8432e721e8da6a2cb10f2a43db5d7f779861f24dde9dc14693f3ad6de61d67eb6774d9fcb9efd21878995b38d7694f27f83ca7b0fcee3e86a897485044ca5449ede6e29b723c97ada6a19530750a6cfe7724f94f35d0d0ab1e2c83df)
(pk 9 36 0x5c8fc0642e3786569549aafef9cfb9efbb0c5a7e0a75e4107a483e1269e8e355fc696e0fe92a761ba5761a2954dce2656bb12a8bb040f7906df70569f6bdb43fe51bd0849e14677fcc06569f9bde6f67282ee72332bee05dca0e7591d76d318956d85ba7908da0f7985bcefedcf69f0fdecaa46bb4a2a2126a75a6071abcc9e4d4ac3213f4489a1a96d88ef6efc3c236fb58659763a05895ebfad65f40f6bdc4eb1f8a9949366572c58324a5dd3b79f70f8948b02f360cb2dfa47ada0b940cb792bd8af17897ccb91a12250d18b98498793424e61b442157b327596e9b34b5e67b16c34118b95e477bd2d288ba0f3cb7b089e543eefec26962daf33cb4e35caed057a2f1bd1e05212578c8fc6d150aad1a3f61769f0d37950d14d9732d6b23c8dae4459d669f619a35e2e9aea869cc85df26dac9a4599646c8f3ba0b0c2a7eb98782f151fad69a13ecb9932ec67b2924cee6ac3c35d207a312ae58b7ecd5719d67dca91b173368b4f91edf5))
(br 183
(br 194
(pk 4 12 0x13d0f30af48e47965536ab1cb58a45)
(br 122
(pk 5 15 0x15461d836859c6bb0651ce642e161b2e0d29e5524c58d11)
(pk 9 31 0x3a42f02efe5906827362c84eebd65cc2554d4f69f54cb9878c45cf7e9c6472284787ae553e3427fdd358b34984e3729726927b7aec1b54cb249c50198746d5211a9ccda6bb178643d68c9909f7bd1a754b4ba6aa34910f46d535c69358c1b4e4d08a8cd753a39fa229a9fa4583e541bf0c69cbd36c4b7a5ba1e1da750e99e3e82e31151fbb9f2c5b7855190969a4ff94e473b909fccf5ea0b08b56d74311151e5b758de122d3f02e730bb3ef55864631151167735175ff28bacc5e1d08a344951c590e984fa421cf1b21f6c170bc9275b5ec5929723b358a71d848fe77e99a12bfa1e690bc5a8d54236f192f45405e4933c9586d2bdfbaa5e7869dcbd22aa9741aeadc97aa26b0aaf4242d772fec75e93424d25d1f9dfa43f5199c17a338824641f5145c6318ee754348e83ec7214ce9d355bf6b08aca5ac2e7fce5b39674f1089755d4fface75c397285f49674ff23780572d259d69866d4e819a5caa996b4f93c8c846de9d304761c3cfdc2aa0d4aa1911737d4a48d6734eaa6723819ffbd1e66b09d8bac555cf1184aa9d0d154bab71644191d21dd3aa6c5cdaefb1c348537ab0cf2458aaf)))
(br 160
(br 57
(pk 7 22 0x22dbdc613eeb9248eb4c931acb21acaad3e93a5b48e2f573d50f220717ab91afaa13a87c36bb25924b09d28c93e4655443686c46fab880dff64c9247bf48e592530e8c5cf02b691c954a57ab92483985ec3fbb)
(pk 9 32 0x4938c8e4d00b6de6a6793f037087e8ef69d7dc947b38df7490701e76497a92cefaed844a2a07d512ed40bff4f6cedd8a3507dd50f23622f8832693ffe19b58732c8e8d445bf6e42ab9221248e4aec88b3691edab0eb95d88e9159df732ec3b14940a750f5db0dfa8c497fddf75a9a74e6a933d8696af6e5bbd31a8a9cb20f818044d5103ccf5ed4cee06f60587413e9275ef93492c3bb01f921e8ed33f6e4d62a6dbace90343c8455c5547f77d84bb0bde58efd23a0622a24a5938c4a17f102a35792d9406c5e03c540d6cc29af3d44cf7d970e25cfeaaab59d6d330ace0170bbe49224125878da8e38fee276f8611bea22f1412c3db45022bc6ad375c6b24804b5b9ec726471a1ede13eee156330e31910f89217d1274925cf61dd861c33691c8e955fa87a31b4feb201beeb3964d631c88ae9dc84bd759ccba3071186b35605129b5486ade2351707cec833fe75ff4c5c71bd64b5a3c0765d8ee954babaeda9948ec564ed90f5b7589294c2f7bf))
(pk 8 31 0xc2c5b1cb77a065ef0aa670f91f8ff0f79e0ff5319d4a910a95d8b79e096d77d8a35832d5492c9d45e0174bd576a991cc60a851561ec7488456422c2751535cb2475d9b45e05c452422318c9649492b7ee1fd72ef9299ddc4641c3a85fa5865bae40e49213196a1e775db145243cb5d274debcf6398cb24746f30a9bc6d4b4e0bc8c939701c0716c644a5af2375325086358529d055d7d47581f1d810284816ce11d18a9f855a48740fcd69d594dfb088bd8fb913d96d1))))))
(br 198
(br 159
(pk 8 25 0x4f231d4b71591e6918fcb246dd7f6d5bf01e1eea1942c1243d1fee2d81fdc94f8fbab3ae18fbcd1f81abc612ce2c46690c91d7a2b05178445696624a17432fb8191f528ba95b7ef32c9d4894f724b250fbdd017aba676fdbbf777c964a8e288ce19070329e4694f8ea44964ac5159650f5ce185c12c658b628acaeb94d43de6424e915b2bcc393e0519d4e176ef49561d88829b49494fa88d384e41fd84bac70c9115ed2050977caebd0e4fc5adfcadc26ea5814a277c584304bee4753b2ec5709640caf1fdb08a50eff7212dc0e3965c470c8198c9e42e1dd0ad2b0cba14876a787aa88eeadd61c958a6d26455fa2b7b)
(br 165
(pk 8 20 0x6e93fa864c60d0c855ec7b633695e2bcb98abe65d19d49e6ab5c8de7447b159197c7ba296145af8af5dba48de74468b03ddf28a598c06a22a6bbd85a0a54c6c57985519ec32358d0c4b535aaf8caf1d8c5afde8a4a24694c52521e8cc29a3d8d5e8b91ac64db69e79727b62be3231a6320852a06c3f5461dc98cc2d579dd80a0783253d9867475c8e1d319b58e573097414b6aceaaf2283deeb1cd75da585632229dd0f755cf51150b2f932e97392894f7444ad7798642b7a1525a36380ebd772e832e4963535dd5cd8be5)
(br 177
(br 183
(pk 6 26 0x21d3eec60645539c7ba551f9bcd2155a613b9642298518764a43dc445a20d7ace944d62562f497c636291374552c87f995e19)
(pk 9 36 0x4518cda3d9840f2a3db191422f84b6ecbee61c2e1d8f7d25f2e689b53b20bb2663e2794b0a98587717905c97a1ee838173cae41e671ed33e2c08b6c6e7eefe92d972c8386c07c55586e87e4526c5215a711cfaa25f7b1d176d6b0b83b4c6b878452f96bee578250805e1e0fe62b01e005ecae095cba58c3b212c9282ffbaecbe321150f3c87b6336a8bbe38eed8a59229815b0b993045b9c3b645a960eab267c591b159d25f190ad44ecaa7ddf5db14eb9afcd29f30e05c36576421774aad8b3b9fed996e203bd82f15749ed6cfaeffc0a9141cf6b39f77471dd3fedab16ab628ad0f5386c49f4c8ca671fc7deccfb8d55e0ca5b281442b40cfea2229d27b07155ad4e0930ce841b6065f34c3de496a2590adbc3b3088aaa748ac5f748cb0e79d580e5518f60a465ae0ad608766930ee92ae5d222857888d7d8a2b0779ea80bb8f62cd8976ea243eac54455c9ec88da99cd7628648cb9e1dbb1064897cb2eb82942d5308d6a77dfa956067754c948e61318d62aaf85e2a8eddf06c0d9097cee359aeefa74b70c8a5e62aa32c9ecdd3797a0f326f67648cc29a0d4a8bcddc777c5b632aa511abcb245c3))
(br 171
(pk 8 25 0x739b4b75dbf46d22be9ce2930ba57230b56ece6c50881e8e73f5269aa96b7fb844da7dfab8c1b3b8ebf76d68bcc6d0a42f2ce23faea11d5516d422c2267fd46f35a2bcde064b714cd3baec1b64de6d569f43c47be5ca51d44b42613bb788cd214c5c143c5a7e38dfa612e789632be57854c61b64c228e43d6eef8de7f43c9e474125e5c07b6a0925d13efd21325f42cda3f6a96fd891a1ebb06da869554cbb8bd814e11f8d2c32af262d84fe44be8c32219bd08e4c99c5586e946511f97d4b12d6e1125926d3ef375150d8bee17b26c6d4cdcf280bd2d9737a33997ddf3a4fb12bd9d550c7b0d81bf3a7)
(pk 8 20 0xdd25e517888b372e29cb867de74226255e5c05fa4527288e2c7f5a5531572453769c2bc960bf8aaf74ee060788bce88115a57a9d3715e60d93464c522a8a1216d5713681868b02e22914e863d506efdc884ee8e5528d3935686a4d47465ca6b480d34452379bbefd0cdd873e16f62e1e4e8bc3b3ba68fd3c2906daa22a9c4fdd21239f7225579de83f85345c41b62d6f75fabd0ce6332e2281ec9bf57ab9e7191ca85cf5a6a85334e64d4f7dcaf2691c33b9508af36965d27e7294d658846436bfa16a4728a7db0179b724d10f0b8aeef451fbaed8e7f2e79c622c45a71fd53e22aec8e03cfa46c1934578ee6ac28c37ea9d6094e954b40f01e0c8caf5)))))
(br 192
(br 105
(pk 8 21 0x1d87b92877527f01e75990fe479506e437f2a24ee75b4daf0a462552b01aca70bdc22567bb675b4c579d2e5bc6f62c936647d4e82efe3de3a147f1fedf90aeaa34d5275b5ee51951f8b3db798b7bbca76f4c5815bb6de567412fd128c63aded202f8b3f8c42b82b40a37bfba81722d36bcee3ac0ed7ad4acf5f34925129b751a2daf2b85662755fb7d111fc3c226bdbcbe7fe91f75b6e95c2ecc88f916bdcd26b167bb9dba691f876f2af168c4da0765dba1d97ec77388955f73dc557f4b)
(br 189
(pk 8 24 0x21e2483f8792d53ed79340a0f1789e87f7c17ce9a4ac9abb638fd52bf2dee89b0f391bc36e41c178ec87bdc0af94e3e4bf5c839537b825edd444576dee67b9c72dc97e7ecb852e34e8cb89452e33dc0f328b674de343f690fc76bd17ee9738bc7bb33e476244f75f47b463906f7c82af0ad2c38c69c5ec1299c3b3292cb937f7c2bfb8c4b92337ae638add4145543c88aaaf2f5bc87b48bb750bb5e87cd26dc934e422b40af62d7bc495ba4af15e12b91571d971881b7bb942b5f4e94615b787617d7bbd92c0a7b9ec5657afc5a7b97e6537ba4564b6915f9ccf17d0df2397a9bc7bbd8aef42b757dd37344d8c57734f7df7f)
(br 182
(pk 7 20 0x3a4294f1162489f0d395bcfd14fb2e5b7f2b6e85d835587817f330dd2ae5dba4d20782f01036396e596e95dce13f4e53b97a8279595e2f753b82f5709f2dcb2396eafc10ca7577b3ccf600f767f13d97e121e349adffa7b69958bf8a29cc6f305c6aed5c72eab432f93729590f3947177fae91fded86895e95e4b11fc82ef7)
(br 196
(pk 8 23 0x61897d22f24cd20a0672b5dcd3b8a74afbaa7ee4b91d93569d20cee917831720d361e43d729a721c9692e6c4b796ebd8170ac5edd251c9dd3a1d82f553dafc1f6b6c7365e4f6b3f4b9cae392fd36bd23bdc7dfa4be0be69296edd3b828e4d27babc72dcf3fe8c4aa6503b07d534223663a83494d892141d88ba4de94114af700fa45e2488bd968bf579e449cd025ecc307935287d0c66abdce3f7beb46febcacb64a79e703638d696749ee0b86cd769b2d2bc2fdd7f1d45e6f30d25aacb8762495e0f17fafea9d6655207b1d04ee8796e6f255ef7c9aae5ca696e720bd2c2b5a2d7b0ad7217baba58ba9d7c2d97e6963aedc21daa5d3d895dd555670ac2ec59ed725f22748e439b9dd00ded0f03cca62dc8a9cbe94725777daf2d2bc96f789)
(pk 8 31 0x3d8de0d7b0f76cd3f64965fbfed78c46f914e80cd487e9815357a4b00b9de5ca172d8aef6f2e2ca3dff4e73dc24c75b552757673a52dc5e05277ef96c69df579536aaeddf5b80f37f39ecac4b5048dff2896fd677e925ff2ceb5ed05343b619342e3474dcafcb67253b48137a2746a58f7472ab94af0b5edbc0d04e2fdc069a578bcc56e929279c578d7a4cd1246b9cb72a6f64b2b07)))))
(br 90
(br 165
(pk 7 18 0xc5df149349ab51214353f3ace856f4e546232b0aa1e450ad1b01d5e37c5a56ac03fcb16ef95c94f72e82dcee9686bb303ae4f77286b2292bbe2b319b4e54657db1e46ef94d1fa4b84473a2b2a359ee5f114952cb9f3)
(br 183
(pk 8 27 0x4f28835455360492514b2e57d2ee9d28c7e8bea7d970bfbb8643fccc5a6a1e44e9bd08dd8a562de60dae4929a8798d970a4ac878432288f14550ec8e6306cf70a556c58688a549a6afeab6646267856b54a55237de844fd04ba3f8309efe45ddf6bcae1bd74a9fb11c6c34bd150d74a31686bb684548355024855fd4117f2d7b325701dcaa49a622bae509d50f824d036bd3a7e1fbce364d21253cac91af5521da4f9ee1a557f2081cfe42061dad00f355e08b15b269e148362288a5d17)
(pk 9 28 0x461a4d0ffef4484c62a5ccd2ed24b49654f1dd3a2c8a43f2e6eafa74574f1f6c51353d183455ee0e43d87f31eefb919175208181ccf2dde54e519a3f62ae5df0ffa95e2fd2cde799158e9d7a422be42339f708ebcfb8391b26b99d57246ab62d0f41212d2a1929f2dc9214467d9055435df5e82f114b1243603a0bcdd3ca27f627991e5cd7d39593a2fc47beab2136bc85e7dcac2b5796ba2cde2fe68a9347b917dc4a5679b795e3dcfc8b9343bf13357eab2137a1faf0aae4de44cd570fef25696ba05e291177cbe2b72a16597993c5f429465d0a8ae9c14b95974e86c22da4a62f519bfe5368fdba57a09640c3b53f511214cd879d4da6cbee4f538bb0f6e98d280cbe796592503d8aea4c9143f0ad25df66badba53a579bc2b46152341035f21e45799b41c5596492542a22efcd99e55a11ab167f2ea2417a59d69c1a292bc560a6e5050f5f90f628a89ebef7c3)))
(br 78
(pk 9 26 0x279b4542f1897d4e2b28a1e71b0d3422a788b149a17969bdb4af2390f115086a6f2cc2185247348d61a114d077225a8af9b45b94ac692bce3029e7dc75c8adae214a9ce2579bd72420911a251e652378fcb7949a37a79af9c35124a63030e9ff7173296d415bad3e1a73914b4af52fc4f5113c1ae53a5dbdc95ca5db698e962b319d55e72738e457e62785eb5ba5fdc417b19865494c991f6453ae625f1695823ce73bff28ebce339e79cfca229b4356b5cd11c606c377c7dba43395e152292d8a0d97dee12bdd45970a4eb8d1f4b5d2eb127e9448bef87018220c96f7158695e14afc0375f7496e577d9be6315854695e72618acec836cbb17e7bf069b92e5ee549ef0f2531ce87b49890fc71ef121ff9d690f229162c730b087d6a3dee5c5fa1eefdb5efd791141f485e0bc54f71a1ef72151a5f9ca72228345e1f622cd351ae7b97e7dc6e8616d6aafdd3792c569d07)
(br 54
(br 222
(pk 7 21 0xbea73ca52fd3a488d1dbf0969b2d4f31f2827f3a362f49ced935e292ec36dab4f9cae9dd0c4ef9591db4e70a83b15b561ba45634e7137ca56441187afc3f157495e4b7b8a998d2496476d5a7d12dd3dc8a74937cb724df3)
(br 234
(pk 6 21 0x75e92a458a636d41b06a364535cefba964eada5bb14522742fea87e9f1577422d7e3aa3c74b7f4fd3ae42e9bdbe3691e521e06f7288ab64eb845f56e9ac8780eebf3275a42248954b)
(pk 9 25 0x1745bfb3add5ba224edc8df5562c75a3ca22e956b8aa4511c48af5ca1e222ebad7e5c8abdcd79d6011149e3eb29a6d72479ee3ae24bfdf8df797288a478ac75ddae58b2bce5e60bfa4f2de7954de5787af5e41b2fcd96e9ee79c09aed3eb97988a0e6e85446cca572c583ca7d79d3ca0ecc2b41a2d1a365721ee56f08d6a1e345a266854de4517381225ee5f91118af2fb262a6fa72d1137794f708dca1e29f019bc567b91b039d48bac87f7c75893580e22f99a8eb1bf36570c6697e7b93aaf4273a695e1cce88d698becc7291d3e5f9ee23878d6f36900795a488d6521db278121368e423f2542bda9d2d92fcf71ad8ad3e0d8548a580bc9222cbef3ba460e27951248c688a23222372bafd461d55724df5cace5358561dcc7e47eef97f3615c3dba6bc5e8235e56cf2271cae63bdce53dc0372189241c3594f0f5c8d06a1e45c3274553572e2c46056f1be9aaf29c192c6b92f744cf9396b915ef70a911bc4414961781c0d0fe51ac455d11cb736918615b3601aaf911cd26e2c94af35e5643c5552ef95c56c58d7949d1597d2c4fb91297d724b797b9d57645399cf)))
(br 222
(br 42
(pk 8 23 0x8a179ff0cd2543ff27b8d55974286d3e4f1f630e1fd2c588f143a775df4179e8b1f69ac591c9eda0db930c45f3118ce125557e2590b43c92cb83d6d8ea6956b5a7c2954fbee0dbcc34ac2e8bb720a2eb4985eec50c20f2b0ab0d5ce15aec46d252280c69121e9a1a0721e8d8b34b741a692a230d98bcef92cac3beea8b8548a517224d8795ec74913c6a1a07158aa9de6114dddb9e7)
(br 18
(pk 9 27 0xe3e9153092cbe6962bcce52b5c822464a14b6a56d3e2485e2b79f10d2361e43deeb962c1aebd584457be8fe2b1562cc6426fe5c306dc74970dba045dd071a1af9e1c5570ae4af1592d7e1ff942bcb88deefb987ba124ac44f76d2d269188f770e3481852b66f4d1871a2197c1a564b2532a6e892351143de6daab0ce453167bae44589df846ef88d2cb779b5e563f88ff72fc888c36e91d22b0f5581a9daf77cb72bcc24b4491cbec57b8bf059957bb16ef91dd09e5615f2f91f72b74b945e5adbb727991574ad4d2f20d9536f62cbb16a2e4ac706a1e292ee9c5bf289fbe90f268cefbaf8df773dc1246b7cbe4505e7fe921fe6279108dc88f11b7d7f1848b756c6b2beac7f2a525ba4a1a55911bf0f21e455ca106ba48c87913ef8a0ddd06cc5e77cac493ee34de462b2bd7e7)
(pk 8 25 0x368d1518bcc7d90f4f1140d879bdc26379925562a9121e45189ee63ada0895bc9240dba22a1e9f867dc43c1c69eec5c39d2bf10f16952f70c9961c8c6aacbe1433193dd261958bc7bdcb1636929123ae5e58af70bcaf0ec965f3787e56148e97b85e148c49647152feeb2e729d6922fc1cdd3dc5546343ddb48c745838d5a43c1a87b69177e089ef561a2cd2e16be1e3dc1bc88c5eef846e42b44ad97c2953b74f72a2bc555ce53dd4e0da58548aba258562a920d892c246f26ea8bbcc9f256389e5f690673f0d5dd8ae9799df55b1c89ee71150a9a2ddf3786c3c2791b9e7)))
(br 234
(pk 8 22 0xe8bdd5c894a75d46b4f9ee5c92d350f3797d74ea7b8681d846b9248f5bc581b86c51023ed0f752e9141be63a2dee25e1b14228d3ab08db4489f72bd34b494fbcc96d228cd2bcfb8fc75cdea43c198cf3b908b0b17c5e177a95639f7512bda42ac54be73c985a7caf750291a4a7bb5c96b67eee4d2f3390fc35e1e7f4ebb3ea7de1e0cfec35e9bde5ce92252b92f71635fcce73ac7bdcbab7d61c88b48f11610fd5e315eee712b7ba9698c542a0daf1d7228d18461e73a8523e888f79e1c51eb9cd585f8e586e74103a1ed7aade67775846a043ec408d67ebd5cf7d88f62c75f66d20a985cfd77ede4b306c8f3481df73dd2c2251157f7d4f75c8fd91c38c24a49d5d5b038c3ba390bd0f6ffd9)
(pk 8 30 0x8c2fc32f9688ae243cdf34590ff363a03f7c614901e46f3248d169a8d89245c03c3dd58b212d957587fa9f158cca41f5608bdd355c4f1155a580c460a68b238a97cda30910a4564d98794b42257b480fdf02268b7b8ad47cc5b7b95e552d30a9cd9159beea45c2aafd8b5d96985245b34ef91b795654330b15b53ada7d8b06c22f74b1be4515e2a9a4b575d0a9f9683c4484e36642afe821d88adf4ee6f9842aae756f62c15d3e11462ae2b9a2fdc98f565df121ea24246cc6eb2a7cc9ab98e0c61690183cd72ad5e14fee84555f99d48b88d9f2c9d3afa945ead8e1495e9215230ac8a59766f08bbb1b1f95e75f7f9c053459e783cae7b88d2c4535c5cd4fcd2255e43fbef339)))))))))))
(br 174
(br 72
(br 136
(br 116
(pk 8 29 0x1ddfade9a5f54c93c74b75a9d76d0ef373e214910e647f3336d3a7321d3388b7c39bbc480f522bb3c5d72c43fec37d993fcd4e8896d755211679257e03974e602df952731bfa9266c422bcd6fcfcb61a1951732d6b24a3e37c8b9423521fd9dd51257827ecba72c9edf8fc450421dbd5fb4227321f1c3a7321a49b9dfb7284a5fd0babb552d0d6ce598ebf6fc9b9f0b8719b128d4b57dccac732d5244de7efec22e6cb8f6ac2fbab79dc6fe517e8804216fab10f39346a0b1da44878ea527747cad6d8cb058da67275a44fea3f0deca3e97d447e3d071997744f5c8f9fd9e4eada69cc172a0c6eef5a74fe0eeba6b84c75d1f5218fccf348c83)
(br 172
(pk 8 25 0xfd565f85f5583484ff4ed98bab667f5999f678c4c74a62fd947789269a78755b489acccd9f9bc94c695faa65ae739e9b54627f2cf1b13627ad03ab7efec936076c76fe6cb74df64bf448d20e74159afb20c9667e4a68972963db0bad33f3999ec77096ceac0437a68ae7cae06b61707d9a699fbd6423137dcebb6a82e1f6ad8e55a6f1821567cd3267ab0866796bd6cfb1dc4fc3267dddfb378d310c9669fc5d4db617da6241775867cd7dd3a46e21967d96116ab2bd48e15f2e8c5aafd6fa633fa086489329b1b86d966a92d88669942e70b3e770d4a644e399f26bf8a909a57e9ded)
(br 60
(pk 6 14 0x1566f37e0cbf06c12dad3995cd2493f48d805c5f65f7b6ed59d192439e859a4174b61f55fb)
(pk 9 38 0x19c6d522b72a4318b7ec382e7fed1fea96b6a6d1517e247ff5a6c2b9f1da55d1d56d5f64caa905cb27f70bd65f67d2cab25b799e05763529709fcba4bed1f8aea97c7b24b463fb79ab9f4d99e0e0ebb64b36b6a3f4cecff682e3ea6c02abc7398feb603bab41d563a8a24be116a4ca6face6d665da56a219252c075a7342156966f8b5769680e850e4131b1166a25d77ac2b9f0ae9b67cdf44ea91ddcbe0b956de6ae39529a7f26c125b94a259f2db790e9b073999fa180e5fd33546537769a0994cfb6c701ced0ccd422d9b2db785bd333e6b850e0b871b7d583b21da6df994c7d3ec8ec8243360b81dda41c734c0447e16fc8336d82b6f3e63d9d2cd3730765b4a1490e42e933c92bf4f13647dddfa4945305d8e9eab060ae85672fd9f6a190e25272f548d36df8199e7763b4e74151acba197089eee6fb676fac9abf2167d365b0b96d0e7303ea2d690a77712f68ba9b6911d584acfd58974c1731a0916b44f9669f6a68b48daad9fe72addc877fe1592b7817ea25a6b48d2d39b1bf9405d2d25080cd3ed41549259f55afd3ff67eccf0370aa59f6392d56cb))))
(br 161
(pk 8 24 0x25e378ece734cbe8ecfddb2fc341243ba88b3ee5076be84ea972a6083b12e0b4e68cab61ea59f87e4b6900e9b25bfaa41d9f90e7337a5e6906699a4493f05c568297bb53568551d88a0a68b69e3f414bd341c823f249e844436e6c82870d0afda9ade3f8afda0ccc89a3ba724a0897da18836fcd36abada7d60d265739be0e09087f42de415b97c692122ed05c2bea25c6dc9751cd72dc567fdca1657576359ae7fe5e5f26d259f16e091d53319ccb754974895a2c44455b089588ee521cd284b7fb8292fe32926c27dfc5b0ed4e5997e5b83b97a58ad1865236b3885c4f25c45bc2134cd8fd4e0bbf6b77267fa87e7f1748ad132a23499c11279cdbf54da675f161c96e57ad6cfcde7f5c83ab)
(br 122
(pk 6 24 0x12970bfaed253eacbb55b7aa50eb9dda5f0ed083d4f3f2ad0e41598fda7b5cb60e65ad6558773a264e367c8a2d649a10eda45d1f831ff1c3257)
(br 116
(br 157
(pk 7 24 0x691cf29bf6fd4d54b4096e6cf960ecf8fa9e01d3dc4b354bd7d71a494bb4cb5ac69223ff53690e03ab25c36a7b94b74bdce739ffaa88d2442537f04aa4df2faac5743db07b21803a9ee66d798131f76a6d3553eb6253117f2b0f4cacca74ae5b77729ced20d7d6d610fd4befdf6aad2a109ffb113960617)
(pk 9 27 0x1c13f9647f4277d0e65904048fe180da4ae34f6a499e4df28072ba49a4cb62e38d2e6124185c49ab018d4e96e21030681d5804ab6d7380d6ea99ca569acf934ee694b51f98aae26575123fe36eda2444f0046367d983d72ea65da1fe64cccb505c2bab10d4b1c88d76c4bead2e77c779ab59df2265966732dc349b44975f0254ef3cf70180d253c9bc318a0fa4da5139088c806a244687f061a23df01864b2221aab67dfb33d124bb94e75307d5d5f17d2f1cbbf6cd50120845dcab064392e59538d65f515b89a85df54ccf2d9df19772dbb4920782ab7292e5659a4c0263e921926c569e55b2cf74e80c6bb47a4b893ca0c86adc195d83789a55becb734b7053e5b8ffc4da8fab7da6b9d536338fac5b2b1e9b4c64f15c64973f99669715d3890b3e890c9a71cab5dbbe5747c32e754d5bed12921b4fca93fa6bf6e74271012e88126d9e17077dfce367d466d8a97f128b0ad3d1f5b32de61924936d234e364d5fe52ed09ec734cd9241914a4da6f5))
(pk 8 26 0x16612e9544da456c774d10a6caa470fbb64a6da912b15684b32a9dda1996fd90e89e1045668921d6da6777eccb217ad69568ce26d2338a646ba96e6f639d48c34ca0762b05c925b90a8b84fa16d432205ff632d1d58850e384bf2ea25363f224665a9c374cdf93642563f2eb1eda6e7ccf96a083832b856c586cc93cfe6c8ba42bea15c9f23ab119881d123976c0efab7856755ab6579d5bccffadd20721552dd672bce8aa42511169cd2d21cb24bb9434ae12aa81c872cdbc45639afda4d5db54948d2f76bab94ea7753b796824ae4243b1c6405d3a5bb1d6d1f7af1512193798c0ed34d0614484fe6c2191996c70d00babf64b96e6f69)))))
(br 84
(br 136
(br 116
(pk 9 28 0x646f777eb3e5d69a5a9097e3a44a7f1b6cb7fa5bed1bfeeccb3e6fb7e0a5dd50aaa67e678452fe382984582b383d379db06d837ccdf6196ff4dd5fb324397d2497c9e0a6b3c3a6ef38211fb1d5ce66fb4ce599e1f6093d99b6ecc14dbf59dcf21bf63ba8a3e8eb0de6d572961cbe5f58eb336c176997482844170974bf6edbd43279ba324a67829acefddd83666f03666fd554c8e49f92dc12fa43ae9dd2d7ff8de7d33c920b8ba4539ce74abb667842292925ba82d333c2a7dbe85fc90e1d3ef4a4ae9b1bebf6fc631a3f8cbff77153b61d9eab1b0754a7c9de89c2192c95dffbaed333cba7e0cafcd3a4df28b7599417e8f47db67eca82e5b7f194fc8594e115cff5b53ef14ce90bbcdfb59d3a57354cbdbeb9f73df2073dd9db3aea924a0eac7ccce999e05c3d7321da6fdaceeb9be9e24c5f7cb326abb93cf2993cb195247e678c704de3e97d218c83)
(br 204
(br 194
(pk 6 23 0x16ceee1653210525307d8e3f0bf6cb468b6ee0fb78f9614dbe836ce410b8eb05feef276e7c87714dbb303)
(br 122
(pk 8 30 0x1f1bd94eba5dae17dc625d570b3c7759d20fd4857ac3b6bce937e3b156532ff3e0ec4f9f65fa1f5beffdb507d6d3aca69b3f02917075aeaa818ffb30fc9569c22d3f9ab58aa2aba4aedf3e5ad96e69f676a471177fe9df23dc6f9346cc932d549533693eed63fe97e9d3f7b330e7affcb76b117422ab1c7b284c75f974b48dd983e22e9a14c3a4fd0eb5b1c85ccda939ee6011160a67cb37f7d127f3ec72ba698e85ff82992815eea222e2b80534bbda6bc39ed90287d3a170555738d8e14bf7acdec3664b4943b3a48e73f0ad654abb1cbf39a10b42f343931d0a6ba4fc1f884766f25738e442b34debcd7e39cb030544b29fc612508c542471d8283b4a653dfb3e45acd2cc2157e92fc03db67)
(pk 8 26 0x5741b60c8dfded1fa8829bee2a42f20946feb29a75e4843b5a5b0cb79bedf5360946a8a26d82996a6e7c8f8a8333e4db79fa0da7d1f4db3834dea263448df9f20a14d4382f8dcfa685ce626834e9424a772fcb33f98d36a9374bf07fa34fcd6f217f73f60b7f5e37daf67d0b3d9072dd7281aca48b0ac9e5deeb9dd2be3766a526fe337813faf61aa7cde4750b549d9f6ce78a8573ffa75c29a3efba31282bf486ccbf18aa7d55042a2292a0aec2a0c8cbe345fba50ffab58beed256fbb52ec0d99249fc872e9dd365bd716c1976e4751f27aec7d1149259c367fa82fb974b48402171cb9a730a51053e8d121e588aa237b4dd1969f2496fee0336dddbc79fd706378d8b7d092aafd47d53671f2e6c471c9fdc243347cb76a1cb62ac7cfb5e733d)))
(br 196
(pk 9 30 0x2f81ace574debc0632310f51aec961b110f35440f5eb392bae6bdccfc1f75f526bdfc53ebcd79fb848c33194807e7b326d9e0fa7e9b75d5439d2cb5765747ccf233fca61552ccf32baf6cbb2d03893a4944a53f48966d550edc578917f7e21d7534282ba51fa5e38a70ae77dd76c32d329a535f342ef304bb69b4e0bbcd13da26c19cf3609ce5f79a2496ecd94c94d76b6de1f933cd5b75c14a9fed6536fa82f3771e4c6a5237d366782faf9af36fc895b7767dc2ed6387f074ced2f8193791b140fa3aeca9b67f1d81f0a6891598cfdba5e5c48e8f9c50752a58fda5b99fb9b2dbb9d214fdf98e90a54a496d2a6cfead5d721cee735737d0327e7d84fbc83e47384bfce312ecbe873f9c28ca5cccd99bef99dad36312c9cf19b60ec63122f851c2b7ced321df7250bcd13466085f4bc7424115fb419d79dbfa5d8eccf2da11dc2955524963b3ebf)
(pk 8 25 0x41d7490e70efa9665a09dcbf39a6c1c63427d364285b8e9996fd6398e054249a74b5338faa90eda6e93cb4b17695d22a8fb8bcce50d8ad44fc420a170f4633dd9f15ca7da7d1f7983679606cb31fd133c7ded036fd07c19cfbb48ebcced796a2e2bf87054790a3494f747d2f99ef33cb2686f2e0d2ed2b94bb1d8ac541b44bed3ecba3ee2f3e70b70cba5e6a967da7f0e0cf6b9dbcf22ad78d7ee98719766319a0b90e0c3f258965f17d44bf0ec1a94fecca3e4b08b1f47fbaae5db7d44f2c7967f06cc97c571db4fa3ef66d96c4f87dc2c25b6b45fe22096bf58aa705c7db32e715c1b3e1dee97de7b4f950ef530373b7e1d548c45))))
(br 161
(br 76
(pk 6 23 0xf2d7b4d9f6fcc659d55b54b12d5c5d5a9e0fcdfe7a1db9ea24120edae2f8513c36b58d20a6f05cb735daf6983768ecd5ee40634bf)
(br 116
(pk 7 23 0x3f91d5c925b9e9c64dc305d67396fd9be3cb7cbc3fcddd39f4dbf24cbe13e8b74be22c125e2b3f2df689e9787948692f5b7dcb046fd49bc570a413f06e9893da0c1abb278ac157e6ea897d765d210d4d69)
(pk 9 22 0xd795465ebd3eceb634908ec53a5f68877504b427ebc92d506cffb64a73d27b78c692f3d531c97c2edee28923d699f6a92fd4f761af499a6fb3e3f2a91d6a025da07975b88c0d049733e3b3157f4f896979bcb527d6cac4b8d085bc8a1afdd2fa59962485636734824538554b41b36f549364f9da65849bfc4f71ae214b6bd366f0972f0676db67c979ae141b10914b469329bc455525e6bed434e1cd7248ac14df530faad4455bd525e9a122a9a414697312d084297c2768488a07696d7156d89a0e0a7bf835d7b349b069e4d4bd242aa79e9f7031d935092fcf8d7cd53aa4b25aedf9e0eff437a78fc15189ad7fdc8f74a9b55ce9a3f229359737429ce43c49737b3e3410ed70d5ea5e7e42550f4fb3b1e702db37893aa35e7e31a13f8f421cfc847ad7ea935cc3eaa9347e55b673ab8fe143f4992f31b1d831f76b9194a6a5c263c34f4b07ea22b31b32d12929e0ee9c8c034ce636bd05a7d34b725fefba1a01a7b7b48143dfb84f9)))
(br 182
(pk 4 9 0x9e9e96fed7ad6e5238d7a7ba4fcbe19)
(br 177
(pk 6 20 0x638199ac363a6cf73ba75c464f245060a897dd8c73b7a126e7c4cb157cfbb76d9b49712add1)
(pk 9 27 0x25897ce4743a85049d5a894d8b7be5b926413f5accb1bc64ef968fc97eb13c96af3b4325509004193bddb7ef2820923996b5db1af3f44a5c6bd2d127776a0a6d764bedf297c2ba173b3ed516d08efd2b3b9c5736a8a6fc8ae934f1fceffb0849f772f126171f7b59fb7f6f87f570c90ecc8ae15fab38fae2cf9be90cbb5369986b6193fb3c734bd36efb4873b7bf926829b6fc8e3f77cbecfb55ba6339d6c04bff924ce7d334894dbdf1f8bb0449ee9a6be9e3bdd9765fc51bd2f3691d8a32515b8774f618526fecc9487664934bc7a67d3a08fa0b96b3f34864a527737cc61924df197c7a85244762bcf2dd76597ead6b6bf9a5390f688245389aa325f55339b4cd3ffa0a59379ba9788a8a6a9bbe5ba4b197cb74453e2b77ee6d45fa394c7d0657e17dc434d3a4fdcefb77d2f6f3cdb5d5194df75c8776fe8eef2d5336667bf505c2efdb145da6a9619fccf1fd3a088efd3e8df3a7b82e3277ceebf4f061a69b268ca78fccf794bc5dfd772252f26fbe93510ee6fbca799e3f415105d21b9414bfb63b8fda3e9e1925d0b7e6949f7296efe34cead6ed2bb9)))))
(br 78
(br 136
(br 172
(pk 9 29 0x36933cbf2fb54b934945b3e84d0dffcd355686d75a16e27659f4d8765a99f1c420b521ee9dd0ddc12e866d2d42c9edd62b9da4859fc3884d52a5d3f0978e6f79738fc218d334695aa933c05cec31554a6c0c68caaeda2cfded4ba1d99ee12e57e4a65b3429d67c775f10b3eb42180f1ccfb0e012b97ec74b0949fe98b9d0da76c7ed74eb54bd62fca9728406ee25e520ecfcd532843639fc855cdfb793699da434a8a8b65b3e2d6140dfb1f82e8590b3efff0e215b5605175a4bf175a649cd1a5b4692ed133c9b2d2ebb854c3cdd58e1d33ffab33de44b574d8fdaab93f6d2844b15d08fdd997e6cb741b5cb54eefdb65b636a94d6ea16e3d72aca2d0b12f0eb59a1b6455b4b2c21ccfa042dcdac35db9c3b2167fee094e1d85b1c99d681855a4cf82eed599f340d587c99c477107eacfc99c0ba58d205c70ec7e43f710f167ea04c326761d591463b4aec69639fc85d91159f1a6af54ab2d18936149bcf8d20faeb6b3)
(br 122
(pk 7 22 0xd5af91e4a908ba7d16aba3e05d0c79212beace9d76cdaadaccf259a1c6fcc1dfda7e9ad699c6aa13fa166d54b7533ad6fdb4c43008fe2ba159d6b4cf8e2d21d8ecb7ed0bbec21ba505abb3540a67396df97eca6c700a6c875accb3fd5887ff164949e6d6d5874d63996dd69)
(br 94
(pk 5 19 0x573e517188fdaf792db6a752919545a7b7e10e6869753a34322c41d32e9ff7b908bb52e7ff)
(pk 9 31 0x3792a253cbe9b3ba890aad9f2d2a183f2a073ffbaa7eb55bdbe7ddaa34d58f8e70d0add81cd59d44b381a24eedecb357a8f4d5da8deb30a5254ffe258e59b2da413b79a5baec03abfa3155a6c9a362df269fa3ed02e523591d1961b34b75b51ec2f5e0a1ce873575e699aab1fb1cbe0366fffa37caa899ec7062dd35338189fca5bbdf613dbc0ece32cd54a22ed4599e9d232da7adc89ad505fd9e6bf422f3efb935262fda58e9e3efabdf659c030b128fd666a8d1340d971f28997b51bfd4d53dd7b2e0a8d9567ffaf3f556cb3f468170a65da5b5fd818f441ad613e85ea8361d972dff732c174ceeb88b3a0950e3f83ecd43ada8ba9d07aadd114144f7700e6eaca38ff710f6726bff59deb1158ee9686cb01afee48d8dffd89eb7b33547e15e123aec0c6a8acbef3c6cccf665df625195b2a2e6f6647bf18d52bbf3320bcd8df771dc047f279dd5025d664cfbb3551e68686ca21d022110d5d9f1b4947e4393da05bacb91c1b34267bc9d993dbe6bc2e06c72e459a051aa21cd1fefcdd27b327f1cbcf9fba04cf2750afee4c74767436fd37d70aed7b2e7f63b7f725a0fb0edd076eb82a159db))))
(br 161
(br 122
(pk 8 25 0x4f1949eab2d6f212de1c85e597009bcabfd8b6dbf46f43a994f2f41b4c475296925f76598ecbb5125ed56f1bd6e693d01932be3781b5c3411e75c5971d83b65bf4874ce796900fdd6b199f299ceb00aa4ba7f3c95d6b4dc442573f8285c439f10afcd0cf5fec253fdae987657d91d99f7ff077338c6eb349e6d65eb2c027eceb42cba5f95d6b59d58b7e6691044caecedaecbd465213eb5d597c59e725e7e790b89bab069d229e4172ed3c0c1420594fdb492f43ad611abdd)
(pk 9 31 0x8e1fde689521421979b5537205573d6b4892fe71b468456d72b234c892fd7aa6cf82e1ac32fc8773adc5abd72aa6fd738466bd6f2d25d8c62eed8528aeb4ee4b60b533973ebd15cfcb24d6954bd66bd6b9f75d44d0a979142297045d4ad7c36bf73c9fdaa5b9104f1449a4873cdb7e8ec2dcae6d09f109582ea9619a4fe5a1d81d97ed5053fe215f954cbebd26f3e46ac4f26c157a054ee9a2471d39a441af7be552cb16b23d99f7439a4ab35e11f2d2592f9af9a25355ad21c0a175b8b43f05797eead37f44df29b5e97cae4bc2bd6a92d6f9a76c3966d44bf5b93d529a5f1fdc8b90abd73ad937c91418850f8df932c991169b3ea97eee4561276fd666cc09a524d750ba434492f068746229e693d0ea43448189ec6e518ebc2bdc96faeb33cefc1ae68ec2227ebccfdb2cef44dcf965ebe110ce9bf2bbaad02e0301e9db750a279654ecfaa6fb8aeda2b319e79d218696bad592f5e9742312a24255d389e8daa62de68697c07ce27f52d696f))
(br 122
(pk 8 26 0x4761cc69d3b269226a19e88a062bbf8692621b5d58bf0ef2e216f25d45d24a561db29bcf4495c21d379ebaa92f41cbc22acc694ebc93c69cb9aeffdc20dbf6d32b88a15cbe6c5981e387f145d11e83622bff65eac04fdee8ae22ace3d1089e563d035e89f9f0d42ff61268edd3d2812ae6d127ec5635b436effe1a7b3b596bfb956b32ac04ecf1c45a3faa4e9fc56639263e97dba2296818fd12ba87168767fab24d99114de5f4ce598f508af7aa91fb4c0262a1cba3b3238e278344fac699a3a7f61726db)
(br 116
(br 127
(pk 6 15 0x95bbf7a2d79d91ea3e62a748b1be2173b99e5755b4daf38fe91f6bbbe9e1ae4fa2cb1fed98a22e973965a6e57fc6364535bac3b2e4c9e7456e278ffce1a636f)
(pk 9 27 0x16d2fdd7296d5e6b716e9932d525b4f3b27e9e7f697f12d87ef8adcdea9265ac2acee74271057fda611cd38aa2c79ead4c27aa403a4ba88fca86dabbe5b86827892fc59b2da8b3f6df92ed4332da6516a9c862ee6d2f04aa71232ecfff868134a17ac935b77e6ccb174fcac2b3be052cffed0cbea88944595a5edd02eabc515ed91f1a659b0ada45d05daf0101262859b3f986ff8fd44ba6500ab532d53c712f77e6f4d7e445baf8449e69cbd977174914e53d41117edbd6e58fe15c786d437accf277859905cee9b5ad0aa6a971699d9d581721ff55c22116bd3ff608a7b0da4348513c966d44894b8b37526d3d08ae459ffb9d4eecfba5eb658a24ae721979fbe93bb7c770973ffb3482b9e431a586a25f65cb324cbb97ba98dce56de0d9842d7f10d24cb7a213cad7c790be19e59eea79228562fcdf7ee2945f748e5f45f4a5b4237e5ec375114e235dc3b245865f1152f75591450bc9f83e97cad86fd757935da46bc9efec324c7a4c9c4bea99b69d450e8cac637e4377c6fb5e5665c6542d0c4ffffee6bf4ccf1fbaf6596dd4d7b7da6ee1951d79221ac4f632eb4b7cd))
(pk 8 26 0x2d33fd42df3eb33b84326c057ad435d9455dfb239116fd4d26f33e6a196a1d349bcbabd22fda9dd2575677d9a4170484337c02654bdc2439bd5379089fc7d7497de4ac29e42b0fe4244283b4bcd799c71fed875637faabc33d9f21004fcb5e488fe9e2bdbdafd326c1d615df9b34b2ec3751dfcfb79dfbdab2ad5ecb12e088ef3eea579bfd61fc8ba9be1ad7c48d26f87dfaebc7ec55add742c1257f26b847b319f5ab2e67d9615fac10e6735e020a3c91d39a144293fae6908cce5bbf5af38d7a0cea7735f7672e7d3ac7031f8568e09052bdb)))))
(br 116
(pk 9 28 0xba15fb7297df759c326f2b8ae6acdbff664b743c5694ccd1315c26315acefd852f910138d90e22aceea5f55ad88b78d7ab828aaa4565faeb9d080aeb8aa88adcec32e91636f5b977e4da4c4287b14564f368ab3272d9f6fcbfed1bf219b7f0efe7e6ce5974ae971bf4c1167de76cba0dff5dff91f3499569726dbcdf21cfe37feda6b384adfd5cfe457043d5bc925f7299fd7c49b4973f6fed355b74f7e93b53625fc9fd9e024f3b62b8acd5e356499c70cd54933cba7ffa61f7c9cb2215ebdd5dab3ba4fc7f0fa7f19c6c9af1b30873e8cfc22cdda4f8d543453670ab94492014dbc9f9ff90e6ffc96514c6fd9486bb32f8fcae123f8ae859e37f7c4990db1e5fd74f2193fbb3d39a224ca684b761b94fdd52c9b4be45e59f24c49efdd27f59f1ca272cb370b1594c3534fe44fc6639022bb1e6ca2931fd35bc894cfd9bd6396fd8879a57f2279666fa94a437e86434fe146fa8e98bf17fd2f595eacd7bc97ef34d55db16c8ed35b39a54575590ef5aa49a7d449576d86e97feb3b7eccb4c325f8af5cf22a4f77d1f752eb1b748642abf3e3d79f87671f7f6783)
(br 136
(br 106
(pk 7 20 0x2bb7ca93c9eb548d0cf9f126ae47033337601b60fb430a5f61876e206686b6940ffd93ecffe67f0e61c0d443b54d176388b9bd3391014a95fb0dcadd74876827991720a503b6796f7fe99daf00d6a7ecd95ad3)
(br 118
(pk 6 19 0xaee907695bf2fda65a2aa9b4373933c14b27ba804112a194e9bf8954bd6a775ed895bc23342122cf)
(pk 9 32 0xbe5b6f4ce755b2fb1d710d9b615d1176ce572673ae436fcfe0ceb69bed672e83112df236498dfeb36449fcaf7667f85bf449fc36606df3d93ada1bf624ea0533a3fdf659c3577ce54093c07aba04cc85fb3b7fff9a18d483b74ace5fa16e2abaf2a488fd832246257b6f23ff48533c22d781e39d2cfadf66154d8208b4f0c44f1f67092ea896ecc33115a126f7e2da1f3af0af433960102053f5ffb39dfc4f6aa1cbf0c6086f425f5d8fa6d1539643804eb6fcaef2893fad2a4e58b3576ff1c836b20886d9686b1d44955310af88284ae8945ab6a2529b32b1f3221f27f6fcbf686440c6aacc025b216d48ace63833fbc8ad757f4c3fec1a4754dfac7a9357a422be439d2719a1a5236d5009fbb3b2e43a7853554ebb2e9e4697e9b2dc116bfda12d914d7ffe7ec89abb5208c884d7eabff7eda180487115acba315f084af6dff97402439fcb5c10b352c0a2bafdd2f5974cf02a161876439fc07977fe0d6f4cfd709a194f76622b744457ff7dc8700a0873da04ffdd7b58d7837ddd990e4b00ad7a189e8edf6a21c720e5f4cd32a4a75f05748aec6a9b9c42da5a73953f855c39f6a19cb02fecb5e9a5b7eea6797ec712839d)))
(br 161
(br 145
(pk 8 27 0xe2bd11642552ebc9fd21968473ecb9a04e2daea8849fe487699b55a79cb849fac7ee5dd08c13d6aa39d0bfa58b5056e27aacaef2d0cb2512ae7d974d96edee24b2faa62ead6e912abcf7ad7646e53fa43376f4e39f2dc5bdb378d6cbacc5b6fea79890230e97cb2da2c6b11d7e6d75576cb9f9f7eae739775fa46557ed6cde5bbd67f0627baf68a721d993af5e5cf009e7d6539fce1f5ad69627e5c27a5db10f6cd)
(pk 9 33 0x5722dcf2656b4be707c46243a6c65daa9c125f2e897047e420a65a6ab0eb5b32eb8fe847e5ae088a5b5a8daebdd741212e7869688a43cce5afff008976cb5fee696f3e4108c1ad643a3b79a5a42fdaa5c3a62681b4d9f2d4bcb84737a87e70af4845fb596622a587f367fea970e99326bcd33f0608cd2b8fda6b4439767dd56dc64dfd0fe747ee6b5eb6890310e1b8435ff96802fe59f68f334281ff98299daf7538d4ebd486fda2485c26f3fb3e4b5526ca9f4ce4d87cbea9b54b4971f4b9ec36e7bf6bd49f10eaedaaf3c8ea996911aa25e8382037f4ea9daf37b3f560176ad3248d6110daec8daa2b2dd7a7ea7bf6a7ab35d9f2897d2b965af35c0cf6fbae12ded88e54306d76c5539196e2b24ce80fb406fe89209fd2c06037f9a0dcb9524b55b2ea9a252eeabf))
(pk 9 35 0x25c8aaba402572d0762a9087ce37eb9f89b49275c29be79a5326c7675e43618e19bcfb75521f826457364ba167e55486ccab567d53599b4c6c32e7a510a675780282df96e38b3167baa9278cb876196e01b644471596ee96ea315fd44cbab79872fce92b11f5bdab3abbea25a0126cac550a5f95ee9414ebf838b0e54a8b67c8a74bfc52d25cbee91d73e0128b1db0cd56f2498baf355d93a55e052dd4493976ed5811e3562175dfaf306c029925d3af591b2edd0c9f8d0fe44bf232dc563fcdb7432f5926cf876bd6bf4c57890d0fedafed3c8abd5db1204e9f869326374bf7157bc586491ff5eb631adcbd6fab2f7d6c6d128fbb418fd84bcbbeea3f1e5be3cb7fa8fc8ea2465f42d76f58895f5e23cbadcd0599fa6f9128ff84e312fdf135453afe4ade013bf765f5b4b)))))))
(br 180
(br 96
(br 104
(pk 9 29 0x14de43b7a9538561902656f2c8b73bdd2de531bff5041bf63b727d6c6ecbb4933e3b4496c73e7896823525d7a1d8f765d8f699973e8ca8b6b45e7285f8116caa25811cab8963915f396c5dc1d86bca7d9178de2a2b415392e1c976890b943b06856deee2d8fdb02919c69475a6cafa19c51e5b4733f7bd413e2b0179f605f3fa924df9597477896f0ae530ccc6523965324850ecfe89190aef5ba1bcadd4a26fcf925ba4652e588ff517bcf1a02e532767b3f65e6cc8f0d6a4cfe990813e567d4497be79943ed9d2c5af3f9f846aa766abdc3eec42b8615b3e612baa6242a94cdf8650529caba6eb296c8fce442084f81e885ee942dc4e30a1db7444f725abc0bc282f2d1a4bc702b49fa2f4aede77252fcc32b51b64db3ed53495c14def3c1b222b81b221bf3e6503caebb34e1bf4cfa3ccf1fddc67046df38bd6f5d1cb1c4d9bf3eb465329bb8896b1dce7babc6582513ac1cad99c93e7d739bf7ac725d2bdc2562d8fac99c814df6fd5487a286df9973e0d4ce39bd1fc972bcb59f2baa4720f0e71c2be94bab0c2ab7709)
(br 139
(pk 8 30 0x2ad864322540bba85b8b9cee65b5e4ac7045dd57c21163845dcb36bc2f75308de21bcf3533f1216b78530ee14e1ab79f37ffbf40a111bf84072a078dfe5fb6dc58e51159b0ac133ebb891cd367b96ea2f2dfb5ec773aac67c43771cad33ebb11f3d1d02b3ee7c1d0ac052b73817ab1f842f2141190f3ff9ec94293b1961b9d1c476909e1132a8b59cf65d742c32d334e6c61ea6926f5e5bc71840e894ffefd1adc8842f3f8abf576e7449a55cd723c690a9ec326b87d8fadebb3493b0a60adb03b3efdb84433cabbcf0ad79059f31b14f7368e545d24167c7a7f3482b84ca7eedba6b952bd59c2abc719f2be74b10b7b31eec3adb3d5da764f4d90eab32cab4b35c926904595bb8bbfa70f3b785774cf9ece49d85e4921c6b73b02dd63babcc672e09)
(br 116
(pk 5 14 0x26c8845cfff486fdb9c128b56e9aefd23c6a9cf)
(br 153
(pk 8 24 0xa206a1e8b55d154b5e01c2a5c33994b20d0cf76215d08af5a586053904b9ca864ffd29e53690cb7028cbf451229902b1dff9c262cef2987db29a4e35634d705bc33b086b6876e6796eacd2943937e67ffef28b523c6a4c9ae196197484d2409819cf1c6e230235452c0fcb82cced7a078d11255721635aad6c551825ec708324ec2e531f657183a14817b32ed2d504b9d76af1523bdb2bcca3be396e03d2c4b697b12f55771251f3)
(pk 9 25 0xf3c55d11aadced76591bf54b7151095873421af95b9a3de18f6338aee149176a44be385556ca510933fce4d1926abca25785e2bc77d46b80fb65114452566ba593bcf96c64e128ffef6709379f25ebdbf1c856190338f176ddd8fb232915c7c9d9cb7ee72bbb1770ac4b475a48b512ddc10f67379b4c0ee75b9d80ea77394e7a9b2a18abf912c84b71a429247ece4bb8f8692e079253b2b29e6c538de14a91c92e7f3aa62ad8a9ea43542f93cf09a45e2760ecf95e14b84d225efc72bb6ab9f1c14821ffe88f527c627b4d873e7b29a5b7e6fe0872dfbb91cae15b4873613499647baef33ac7282bb562555a9c24d798e1484def2ab59c09f0a2b653770d7ce7fec7df9e424d3d40f5c2eb2301e9e0f5bdbf612b10e98151cae1d937766bbba09a556c71c2c29679a3792770b2b3ba0b3e6324bc8970b116f3cd763f38960aae35f4cdf91a38c721c28be88961bba2d892e883babcb8b0ad892ce21915a14102e3b3e6975cea872769e63b2ccfd48c277ab31c7361858e66b096e323eebd8140b3b54ba9cc3b449d6f3c0b9f3f2dbc17dd9fc5d15a4faec31055b1fd76886a12a66cd2541909cbad11)))))
(br 84
(br 151
(pk 8 36 0xac7ef595cfe1ac73696e5fabd52052a475531f3b249ae6781ff91a57b1e2ad3ad1547e09190af0a0fad6e13990ec7312ec3557a515faf15fce11d5376475172d5ad12460f93cbe96ec6c9331964626b852ae7252e99ec753b5e0c151146de803dd915eda3f0ac52cb0c548681b847e590ac523af48f3ec4746e707ef2731f4cf3183ec433a8b4fa4d7f280c55a416f8713c8a4ee896aec5531728651f0ab59ccba5b2b394455de999e35f5ee76f168d20dec79692bd84498fe4c915d27b5b12bb54f3af037096d86682a4a3f99effc6915aa9daec1b040d799b4b219d45a6e75d914fa6939d3b61a4325362ecb975369aa71a5eca7064a1aa2bb6f0c91e2bb9)
(br 161
(pk 9 38 0x9a2595d80983a63f2e6a12aaa5ce498ab3b045f255278c5e7b8b9f3e028d3f0172e972dc552b3d8152483eb2fa1db947f35c12348e8964beb946ae20a6dd25cb70ec0af6df5ce99c1b5279f5bcf249cc9da9cc63eace730ed765dd334d0a6c36a33f34d26b4e72aa1c469baf1e55484ae9a3524d362b4cee24f3d924be9643b21dca3f6bc63c24dbd38449a9729ae7b604e65b249aec0835edca730a79fce15927d60d9a6516d68676bc929b517390b84fc05490ed4534e63f72dd8637b328c2f8e8a25cebb7ba587b924fc34aa3cf4b736904537c7d6981425866d1596e9daec9269411b7231843ad35d45c7d189961488769a234c15e8f27fca2d72b75ce35232fde7adf623c8569f088f2a8ec3f23cf2348a0685a90fca2d2f7029ee697b1f1f92dc927f35f5e72fac18d1d8bf28f96febb394fc35a6692dcbf053dee4352d05189a668313c9d8969f6d339d9f11579c22a48aa871d6b4624860b8f7adbeb029a735ac49ff24c9fd8db03a60d056133e9baf1fd4f52248557f0b765b54856a7f2d790e655dbd6f3f94e5065db9c65aab48df1591e69510db916fc9a57222bf2d27cec8677b6f)
(br 166
(pk 9 32 0x23f9549265d5173ce3b949d87e39a7657c2cee3df94a8b96e57f2c73020ed2fd63bb794f375e056b54fe5cb973f5caa70a0d42b32cf9cb38c85c2b623175ed9af5b5ad5277708c4f77f15e1282288e4bf0d396c7a2d5d724d36773dd04b4927e7f4d1170565c1856054ecb31a46657ad6b54b84af3ddca439af07d2cdec22284a37c8283e5724c9e9b3cf2964725fa9c1a29396899e512fe0835b3019fc8206770d4b340a27831b6690b1c937297e2b79e7e0301ad706ffb26e24d3f22e39544daa725cba6796e423ff3e73cc56f137933ff3b288e4566d2c96e031a369fa7667909f4229ffffce1318d51e3759369f2783e13e9431fdb7b8727b8cdc85b9192d3864f7086b62b5869fcde5784a8e6f762b6219249e44f470d1f91f4e72bf9ee3df7482218315dcce57187b8cb7435346b7223a7737bfff586f194d1a8fa2969)
(pk 9 33 0x6f876c72cb5d3b253e09738974edbb8631bb20876fe9d53a5080f2e1be454f0500f166c3a41b148be798ee5bb3696e15cc5e56983214a69894ff4668e5a21153d972dd1cf2604196cd7096e80f1ea9dba89cb861f96ffec7ff89b4c39a6f1a06b181e20832ea8bba4d2429a9de2b9d240a4c91d7663729f46f190ae0d6c6f93f97f43ccd329f3f49f0edeb745a76794f2496e2d8dd36f80fff5b313e8b98a0a6365fb103428a42286e389faa729f4078c986d2720c99e438d4dea52a2428f2fc02bbb7925125d1f462612590ea24996ed3289bd33a160a6e2495c90ed30cace85af349eb6989de9bbb5e4923ae4d38f4110cd1bcaa3123f919f33e84c2de695c8c50534b7e70484f55049255e3badaec1485a34112d8f7155264b634b70495e9a94d32aa0a16c1d71258e76c414daf16c71f5a91de492b42fd9721c8eb58d5be2d9a72dd89c62db6210c5784863c2b64b896e104f286beb5c9f9584b6cda5bb88297e9433b2478649e39728124fa2f7))))
(br 139
(pk 8 34 0x3d61095964da632396e6562972544a47a926f0e4ec8552c5f581376795d19fb9612e42af4195ba8fb19ba16e4b905617acc76f4b31ab7e5a5db6376e71cb624d955c91e35693cae4fcbd2163f39a67f4b2235c5605bb5ed5817a42acf9cb2cd77386ab77b724d6cd4ee949f63d6dc263f11f58a896361dbd626ee5fc7f2bb1dcee95b44de97aa20f13f4c47d489ecf07336b404595bf4f5391dd25973b158772ee5d1a4fc2a960c2f7530c75f249b172c9e4aee5d222df9692d766908b553b1a59556147b1fcaddc3c95964ff724bf58ab5d5c956ca2ef51751e77185a42a47decd684b967f9c9b063b98606eb565b8d45d0adf99fe933fce15a58145e1812a49959edd42f7969bd6f)
(br 153
(pk 8 33 0xaa1713bb1d7b1f34aac8fa582b4d6b711f8d484a9dc6290d1215a24a157f2dc0f7ad8e15f2ba45cee9051e372a92ca9dce9e5b82aacfde9265766b92cd2bd062105034cef2a77ad686bd1c565c21265edcaaf4683691795d2d3090e696bd6cb75db1703d9774928693f743c95d28fcb76992610cca2a8934aed9f2a71d3b2e41b9c892d8aa75ee180c35c1d1392ecdaaf062ec6e33b224d91f0aaf2d9f846e4f2e26592eb63ed2d4ca49b3e3f629b4b7539af866e9a8b75c8c54ea97133d863563af47e12513f974d23f1fc28a831563f5d0534ad13caf05397b)
(br 160
(pk 9 30 0x4b5993c8f32d673967e8925c9bbd379d932bf42d3fd1255ebf5d21a659851f1c8534cd34b5ea3e13e859d97e824cbf2698449bb5a5af55290c62d3ef2dd7e83eb5fecb49b618d12ce6accb08848bbce79eb5831fc4bab612a217937ccf32cb37e98668d3f26a06773975a7ca8e57a2235033cc1205425d4df903ccfb62a042f5ead6ecda78a4ba24cb1aad8ff1c3741969848fab185bd347ef6029123d349f8f1fa4f7b5ebca241b6c7e9a6592e35772f4c21be3eefd44228849d2848b9c792334f254cf0a9f4c3c73d8e410d4fd4227efd024618fa6b0e3954845dcdeeafd1a7386fa2f6d0e793fbb31fb1cf20f051571063b9fdcea2e796f317095ad126383116f944554a47ec6ccf3f6e7421a37cd30e3c5d0ae09698fa225da275caad9c3127f3afce6f1bc292eebe545ccf35289080dbc0655d24d8d1cbab9dfbabb9)
(pk 8 25 0x3792eeda47b51ab548fdaf12ed8258e3fa8b4c965b831ed57e79379cab5795669ea2bea15dd81ef3c346b2dcda632cb9d3b1c90b1dba0d2fe54144f2b09ed26ad790ec735eabea7579b66bde55665e3c2a13445df58552e0318c69eb4a0a2b7b06132cd76e93e895eac12638bc7f2a699a7c83bc7817d5fe9e42f63d0e23ed7ea30945962bc0d1e097b084b34b6388b3b9ec2f7523dfa5d7ed8f0504a3edf3d61ef91ddfd8fb79715abf8d7d10bccb7523d9f1fd5b29857eb15efdc788667639768e37bd8960cd7f90da75a22b9))))))
(br 160
(pk 0 0 0x0)
(br 96
(br 192
(br 116
(pk 8 31 0x25c72dedf18facfaecd92f996ffc8d88ba8433282182e560965c1be4dd422ff393d3bd34f32fa4d90a5975d96eea76a363b8d21c92112569e4c9cac66589fd4347a12698247f42170efcaf244352e9fc2954dd48f3bbaef6050cfe12cfb9f5e38527caccf3baf9ca72f96d08ad9da771a3e9df7af12afaed97a9397be0d0a21696f0524a1a1bdca1daa4f64bbb8fa0d427a4705c338df76ef884357c65dd1d29fce6fad2729fcb777dcfaf63b3eeb4e29dca7f2e81c15a67734a0bbe573623fda225d416bcd2a2e895390afc63983aee692df930f891210380d2dcbb53b610d0b1ad6774bdb9d8a092fbdc24fbec286093286c417877e48f77d6c46699f4d39)
(br 136
(br 155
(pk 6 19 0xad558c57ce397497c5bc4e9a7e113a35ae708d4b3686479af83a0bb5f9f0a4eecb926bbe133daf4134b88c5cac1d8933f8e6d3dc8e57)
(br 71
(pk 8 25 0x117692180b9a932e97191e9b1adfa1644ba2b2fc727bcf8de5742cf72fccb1a91dd2d73b4cfa75a04d73b82eb415a610cca4f4233e7b9d460a5da0e1ec86ca993265738f694c1748606aac7ccfa7884ee5603e640af72fc72e32f9da8ce71c83b1b766640e8f6ccf8173d9b66ff25b08908d248b4879c423b2d90bfbe323ce721a91c60e461788d1c4a42c7d4219d76be197b5a6cc91dca5f231e81f1c2122cb8f5536291bdc427383924eb236b8fe42f6253df92fc0a73b8d975b239aebb102d301dee7296169ee718ca174b1d6f66f4d97ef23974b946baf0b4fe2190c8e5fb1b74ebd6c726584365c14b3f93ba25da210701cc442447747cd)
(pk 8 34 0x5a7995a246a6f3ac27c72231a32888f70683519fd99572e8ac0a21bb82e2b9ecb68fe962fd6c45fb29ee06ad9a845f1125a76ed36bd8be1d6e57c6c6d99633dc2193ddce49b039558d90a74ee254bf2233f9da0e652105dca0b06db88b623390a10ce907c873288e07394b11a0dd93b7b062857c328d773b51e25c481576890bcf65f35155dabf2d8cd8fedf52768443b17f15ca6f254277717960ef384b42d25397f9f1bccfa6afebc5af6d52797ea95d97d9963c290e8863102aa8fa9d19496a9222d65846164317fb37adced78be461a1d90e49b3272b683525ce845f413150a39da8f33c03ad350e7c8edb6ee10a5b48bbed0ce3172bcf3197e692b85ef312029cb5e691548bca266c221b9fc7)))
(br 151
(pk 8 27 0x4db32ea7b48699d4e93ee13f95c5b016bc07e1ed05c385697cafaf4b024c5ca235554801e095ba6d9ecd701c04555fb84170a2b824960e9ec39e577577cbee16bc1483eea7f4603c2c0776f66a524d99c5ad701d2c12b301cc6dfe7482ef9d2125f3d8bbb68d4ea97095dca15495dbaa7b21c6a74dfd70038ca7dc76d5c6aec8e5f42c9e15afc72692c2182ea72bbbee12fc4d2b5f54b1dca9d8902ec706aab5f7a2388e57e497)
(br 171
(pk 9 28 0x11dd8bb4f79af8460f0b6bc962166fb4e9e9253a50a7c4f53adbc9a5ec37ad05c96824b929ec14aa42e31dc0a97ca13dcabe1a8e4dda810cbf77d4729dd8f665f19d6f2eb9ff1f6dbcda6859a425a3bcd532fabd3bafad8a69167c47c459b5a64ab3b9480f8124a76e74f3db6a5bea6505fb42ab3ede2d0acbbcc42170de8435e776578179a4b13fb4ed762973d60bca53b94049d93d7c25d3de66591a38194ef5dc936f16854d05d9723fdae31579427bbe7771a5c4a9da599957bccbfb511fc8be11b6f25a769ef22f851bd5e9b0b01c625f7690bd9672a685bbe5f124f48fb57565dca9a4efc9ed6605c5d5a052be963bdeb9dda011efc8c407bb2392e3bf2ebc2df6bb99e312eb9c5a13f9f2ed0af45f8599f75bccc60d3b7a8e363085c6654bbbed31bf9cbef31df95afec4770110a3bca691e102e225df7392e1ae7c8f32c9935f863d6f768be9675dda3d598deaf12aa975d4cbda2aa58c57a755df28cfe53d0247395d6653e72f4813f66ddf0b3550b95ed79cbe4888d9d623346f11f31d6f62f93716a1ab1e75ceddf2bc1f8788771ed3e6bca4f82e5539536f5362f8d3b55e599dbaf09)
(pk 9 28 0x5713b2a675b5dbaf32fd39bac609f148b77d1a3127896162760e659669d00b431f613e7fc8d827ed80f676fa03c2de7da375693b2b90eb1a3e396b93d0b18f08159fe53a46313e3ffc50b17d3dba35d0b79b151bdc578c6f725344a0933535e9c39f2147d8a54c9747e9c293747fdae82b3908051fed798d236491ae724ed3dc600aed62a6ba55c6b79db38ebf0e4972b68e2eb1b6a62764ef75eec60d8745bf9bcf37b1488ae9bdf1c6220ded4167dc29a424f2318a6cb724afc05cd6493fe49a09a47188670afddf63a6cbb2be9c4ec2f6c05e6b9cde22774746bc2fc47b2f924debb117599f23ef622ed5a7697d1c37f176b68b56caf232b91ce4a733e228eace826921ccb76e8107b9d24b5f2e33fcfca15ed8055d8d37af4dbd896eef9240aae6923fda44ed2de7f9c05e137ad2f814e4575791d57a82bad638d1a46ae225dc4d727d4d9f7b93bb39d22aabf51579c8fe431aed36597c6ef9bd1f639ddd71ed7ebd1ae5279daf7238857dce396d5aaf25509)))))
(br 172
(br 117
(pk 0 0 0x0)
(br 177
(pk 6 18 0x2aa3872d2543c96892c97c774b9842b9f210e7adbae2591f23add55986c2ca5bcf9bcd22af3856ea2acf9eef48fad72979f62b9)
(pk 9 37 0x150ce1ef7e5a8790887a58a9fd741715551f49325daa6aaebcb4dbaf328bcd33e1c554279f9e43f896dbaf62ec552b879b37ebe6ff1c4a5d43c8eb429ba250ce875d2efa73cae9dbd919548eee2e867691c73f863bbca76c261ef5ee619dde46119c6addb916c5b0aab0550a5ae88f8bbc8f6ca5ccdaecabd32ed55e63b37bdd0577ee9c39d988e9edd79bae778785519bbc5ee8e82fa54b2f2051ed175c9b7f02a5d219dddf2f814ffd23fa50a9aa24cf17568ff8e2e92a112dbbc4abcfaf4c2f75cb6487c7d8a05ea258becaab052d2b194dade0963527bf586c5e277ec504d2bd158f70acf7e141348b7d9b5765d31b8cae0110a3ae79c39cfe3ee7d524992ebd33cbbc2653cb6909a44eb48f544951c43125b9b11e0b1ccf969948583a690544bb85a5d2b5e99e89549deec6fc339577cbee17491d86771b6f59f73bdcc3329fc972ea248ebb549eec202b6bcd04d2c702b8ddf7b26c17549a415b0a77e521a258eb3b75a63179b7bb8dc8425b2ad33fb9dee692592e6144af4ee5a7b62ba9bd5f9461bddbf2e98d1f2d3495c7d18ba2c8e82e30ee919b5766cb9dd456af)))
(br 116
(pk 5 14 0x750bcbe613b9fc6b1d45c7d15aecd727a0db)
(br 196
(pk 8 27 0x1ab9746178b9e5f4b7a24b6198d8a35d73d1f11601729049c797e708b7eb0db52e787657049c68f9afd8801a74ae226fb6f53f52385687f48af257b1d4f4b9edaa3eef9ece37174802b7048a4757485285b8b9cd72bb7bdb93209239c3fbca3a852de5925d8a17a1e1d92a9cb72b804997e9c5ec8ee96d39774e5f3c4616af9590f4a57aac6b95ded8a718f64bc443cb294da8289e501d972dc07a515a389daab3ecbaf415ba545b8ac8ee3d4e44b19556b3b1c42af28b2eeef6218798bce1ea38eeaa1f97444b5f8788b61a311e7cf37a092f48ca88f75ee21410ecc20792ebd34b3e7755a1e7b2a9eebf)
(br 153
(pk 6 29 0x1a4643dec6a0e472763397576390aab67c43d09570efd2dc8c69cc12635591c728979ebb2fce32769619dce546e9ed33ba42815ae391eaadce94dde225b4842b7147bbd30b0caf)
(br 212
(pk 5 17 0xa4af5ae71afa85ea701a72b5ec393d1ec1c07d5253552c7b5f9d5aa8de6e5)
(pk 9 24 0x3792d54eb0bc946b0390f19544be0e38557cf17f0c554a579451aadd2050dea0d4b956f22fdd119d6358c4e6ab0bc94961ad6ce8bbdd303979d8243ffd48c963e0525814bf1597c6ae3ab4b63d3b411674b6e85552dbbc3c5ffd896dd310bc87b4863bb0f1ac8da6dfb15b1455970d4ec3625de86b69f348e4876ef5028e55e1183cd39cb6721164ac091d4e0da885e8c878a8295b0ae046976ba470692cd397252bca28ca20d2ada34828bc970bd8ea9f65c697cd27755ba975dfa7dd0a8e72bd9807b70f9d93b39d7dd5564ece546744a9d81c4a7256b446fcf5403d3852012bcbf159bc9465c1caf7625f8c436f6388e5ff926df82baeeaac6b61d3b21c33b14569d18714929bcc3a35e90f9a01e26c3ce48f772e289b57ae9dd21fbf4c847ce1b21ebf15a74dd7546c47e66acecdda7b61708c1409f2b6f77c8ea779e4b97e1a2e85672bfd5862ec6376cfe15a191c3b04bbebd709d8b788c97ab1bf3fd495541cc69d6c7a9c56b494def653a5bf42f61028474b510af9e0daeceebd7ed8baa3d12c5e7b1aa965661276e7210576c8d886055990e15b2dfb0af8829824ae69eaf3e5)))))))
(br 116
(pk 9 30 0x6c486a9a5bf08d6f1b30d91b6c3795a7b749a93e5df2b821867a91fc34193a8e15afce524f2bb9c5bd79ff2bea0d65308bceb3c1a15cd6d0e52b6fcda6c8e91ae74d14f97697f670d42f72bcc030acd5e5e70cedf839b7a4924d59967ea0d0331c4b3f27c2741ada9c69b2149d0760e0a724d15dd87f9adf8e5a60a67cd8b3acd7c4dd4818dd033eb0d8b92a6da6a92b8cadd1be4ba0d0a2ef697e447f378346a59a9488ba9d53275bc3bf2b3b4ce58342bbe5f33cbf2b91ebb4b89772aa4da473961a02db27aced33f8446f933cbee23962bdc06e53692e2797e7b913f01ac3e92e994dee3f9f494c179757ea7150fa89e8e54bcb5e3e9c8302b69e4bb9f01af80e6c7f8e0d6c81e4ac5cbafcb2cfcef35f318366fec72382b739fcc6d975053636f3fb92ea91e633911fddf6221db1c972ff4828a919d5cfbb69ceb73a333364f85776026682cd9357e067e973f684794c511e9e5f7ba1)
(br 136
(br 127
(pk 5 17 0x2a7a4feae93ed32e93cbf26cdd9a744576e76302c49699ec741)
(br 117
(pk 7 25 0x2b27f0aec923a676e76e8c69c19f88bbc3af2d6fceb5d8c4e2357c8e33f6c9e13e85b758eb8fdcaecb85672ed0fa0d9819f9c930d7ac875f425d1a95c725a93eb60e21d30e5ebdb4cf0339b29bd792fc9af5f86fa117eeb1895cd7c491dd74ce438d48f2cc725f33de5a07a815af8e4ba759fc874b2fd36ea147092d093d9f33cfeb39d6d33b51e44ed23c1)
(pk 9 37 0x17e2b6fc724391ed0c6a5f749740ce848e3b0523d1217d49b59921d3672cf71c928adbf77c6a1ae383925396aa35665765715bbf8601d7ceb1c8ac87ed10ad31c857e96678970421fa59f1551235222af0a6d05d7c84265751c9d62b03857acba25f9376ec2f6197d8e1d8173e67cae2b2f86749f3511d2667f3267968860bcc7ba4f99e89637db6c1299b25bbe2b757f0beb63b10abb50cfe0a72dbf2fc8f1a9d667b1c2b5a9b9d00e110ee74b5050e99522a44ca16c374af895ee96858e238fac7392fd3682ead7055b605077bbb5df3ce3924fe1d8e14222438e46bce67845d28597f3ebb0e70dd4352b10ad0ae08ca6aacfa25c2ef9fc3b7fe99c8f42d7e03e9a7824a242f1ca6ea46cafad9d28e67cad8e7b8355cbf414b7506ad5debccf9c4551550a4f8d53f493ccf2f91e9b36884acb576576f)))
(br 153
(pk 0 0 0x0)
(br 151
(pk 9 28 0x1da2397a2af398fda4772a78efcd6d0cfd20a5e4ab12ebaf25974dabd378d91aefb4c6267837caa4120149f4d96b1caafe7536b4c927f21d1f6e93cb4287e46e513d7e7f3696ce89bce0977d7a89729b53a55050bf14eab1847af1fd3caa0ae5c38b61a466bf9cb4da9b33d066875a5f7d8d907aed3043ea094e96c1214074d23a0e4980e6aecd4a53b0481e9d4f4ce599a878dbf2ccf23cf25fabc3536254ead5b3f1c26af577d765d65df776cd5e8299e0509891bcd7abd54ac470ac4f9a012d41768283baeea09faf25838ac07ed2085651768db5710ce9938b1e6fadbae570480527ccf2f60957d6749550417b32dacc4d5eb0d8e0cebb3f0565349f4f8589e0555a5235e8dbf7699ec79d1da04dea7a9d94d8bb2edaa74b3050d7599d12be0fc9576c30edbf009fcae8296c744aa58f276d96746794f0ff2e9b2a9b4de97)
(pk 8 36 0x3c9af1e48924deeb8d995c8e46bb2127cd1f82a6c0ad799f59aa8449e121193eb397ccf9c8ab6cde4921e6a6cd926c4805992bc625fa4faec03e3c2885740f7ad6777d6da60555086d9bce5a5c4d6f1176b2e4baecaf05df87f9b7a054d9f8ed42a749f0097414aabe2a90a59a6cf728fe4d92d6f5e0792ee52fb4c7eb467d2e6a32649ace07a4f9fc02554d8129f8f0da33bbe5f59d27c02443f4b812d917f2e07e0cf348e3cd900fdc9b7a4de98d43f5ae525c101676e7214d024892e0489e225579a6f14d9f9974926f508a38129acf92ed81203e4ac59c7ee500bd6560895e957a9b3781aa4856c3f47f25f0ed8e579d))))))))))))
(br 160
(br 174
(br 136
(br 172
(br 108
(pk 8 23 0x1a6eefe3105caa254bfc9e6de5f3cdb129e72f5a73a36711a0db3889a29688f1b570192ae86f3dc0d46e46296a46d536aafcf25406a29281647bcca2c2cb99b71231fddc6fc48ebb3c10eb4e95e248f2d234bdc5e6d32a9a76d5ae38c7b93797c57b6e7412d426dc1f44b45eb83e22e26f556e89455ceb9c8e32f2a364688c162ba1639f8fec7558fc204dfb62f91e36471295cb5c663704ab5b2a05cb6a45fb54b2fb91386eb209534a7f1cd7ead7896c1b20952fff47f224fe9418eb30ee62754f8fd8d80e964be6d11655978177ec8975aafcc4a264936483f6cb4355205ecee25b5526e74b3c4a3e37e08fb336b6e697a10a0162fc1b650b31bf32da301f131b01f147cafaa264592a0593d7c874b4fc8fa490ef382b36ba24a3cd)
(br 114
(pk 8 27 0x54e86ab31f4df74788f10fcd0b6fd3ab92a8042bc7da1beeec9125505cb4944581acc31ddab5792f965fb2f02e44b7d05d1e22caa013af369d18dbf5411e014636faa1a55637905d5606df609be8d522d678708f2f25e702e591f818e5120b3405f436fa8a62a087a60176996b932b0e554e87cc3252fdfa6f01d08f469e69f97b7c550082e9a6dd24599772f1566f47804aa21b0e36e5f65a776a00966b97333eeb819bdd62d6ab4eb4ccb764df42caefd36ef3134b5c1d527996b9d0cb48da04aa1b)
(br 104
(pk 5 18 0x39e159f6d4210b957fbe2fb83e15fadfa0994d959bb4ee3f233565e7641b)
(br 102
(pk 8 29 0xd54d55a6c467e5b6d0d39a2743152168126cce6590750b07fb6513f64a27cc541fa8b20ea312d58196c933484ed65869cdf747815829ba1ffe6ab1b73924ff9c644b57b4bf3f8a9e684d5ab0dac67be9f15c54e33282e5f8044087cc7fb81f06b334f932bb0fe160f8048e91b03a3363e7b512932e1189761f3afbf63a6912e300b24394c1c6d5254b6cb6c94484996f9a65af5454ca7301d6d4025b00a30cb572da3a7f4d47e169603ecb6a86367e0b25338cee5980e83ed53997fa1a6bb21962a8fb64059fd2c075b526fdf0e003a1a6ea9b48c85da00b2c364109bd0cfcdf61c63446fa145a996ffc1730e966fc0f95012ad7e00cd15dfb338b33bf2b1ca976c48b37f0074c46d1f108f4623f8b4cfe4a6c944994bf0fdfae6c72fb9c972f)
(pk 9 32 0x12b32ab189c667dddbe8813acbffd99f72c3fc73f6e6b910c4936d91fbb9060fdfbab01dc96631797ad12c72d37efc9b26ee4b4deae2fe743f2fd12575c808625d2bb7e759fc632ad0d8e71aa4978fc9e4763bee85b9f4c0296151a6850b23c0dbe9d6777312a3c31873ff123b1b2fcffc3f344213a89bc939f26f9491cebafc62892ba68040fcc07e5e214a5f9c6e48f23798fe02cf852a59f37885cc9a7eb96383fda084b74d3552ed1020a599f9dd1207046c853e8222d3ae72318804cf44bb5725f07c0ceb65156573f6ee8236cd8bb922650856695642fde747966d3e23de7f71a68f43a7b88f5d4daada7c55a3fee23f24f32390e39e6ed36483a4d88fb236c94b5ec40ccfaf8979d50d9b118ef9a6b15ca4e373b25fa6356a3f41239b29b211525bcea9f76507ed934b62baa1b0e65ac6de428215a94bfcf8f3cf881156376d1231c28a985b5483a7964f47df75b3f78724a16fc2ab6c73fc130eedd0ccff3a58dade3cd04b489b647152173ea8afda1b15dcf3a2b8312c8668e65f396dfb4312d58866dcec73b55d04e79a37c3675e995becf37586a69be858816d4e6e37217)))))
(br 116
(br 92
(pk 8 28 0x3fdbf2ed1cbb7f7c6d0c574d09fcc4a0e6d73b78ec8810df9a574f486d0d564d7379fdc0775894ae1711d5d82e0fb432a197c83a1cf7660723ac83e03f2939b33accac74a2177281bbb1ecd947459a718ca8b2da61af86b4776494bb2c8d9fd3dc941f4f1d7f77623ffa403a9ff79c54d76eb365d2fd7690829aadce9d65dd73d28b1a05431a3aeeb3d25765fef323aecd9f4a1f51cc340e1ccf50b75dd97e8d90f9be05acc02db2ad4c6c0e90c558adf538d90fb9dd28f8d94e9e87b072fcae598d6da9283e8fb324587a6cf5d56559cccf2bb1db50b8a2cf6ad597417dc94b3758e77fa27a8637486c328dfd664871bee6ab05c0744a47a65831ba616abb762e75586c7bbe88b2a4aa248a7b506f5c738595d1f754f29c176fa7f7ddb501dd67ff983)
(pk 8 31 0x1b419640b4163b9c06cf62a0c6de9249647bcbca73f037ce0390dbe7386fb7aee9c7edfcd0abe2067ba6926ed8e27f3b6a8f8f43528071f81b7d04ca59a8a0a606dd66782edab1fb310fe60efc66aadd4b332a8a0b87e42f9d441b760d9249942d4ffa90ca862a6d510602e0da64a40d9b363fdca48b1e5ce5e73927fa7a8e69b1231ba52f7ada672985b3eeb6525dd4fb7c734533e589de3503b50190e030b995561fe9b6a14c0fba4736d5041b9c4f2523d01cbc716ff510fbe9022ca79c31b7d359f33deb72dbc061b41bb2da82ed34bd8eeaeb1dcdee7116ad40259a09368a75b2c6f572ada659a095cfff3fb92f019c55fee9a6ca8a21d96f3efb))
(br 108
(br 117
(pk 8 24 0x5f7546e3591a8a66c854e5e62cb788e88b25f858e3150603eae0abf29cb202d7504cfbb03e7e752f9b4725f97d03e9903411ffc64bc0751592fc5937d5f79a88e4bf37f140b3129cfe6d378e5bf1513e3644cf9b94b6a7186a5eea9427fea8b6a2fdb703faaeafb8b2540c4a8d2fe235544187e94fd9782ef32fd241fac95da682735b156361fd1211ca394576ea0f8a81f03916756c9be837dca2479fe1c1a27a3798dade39ddb9488fe223adbbf5f73f65e23ea8d5f327bf497b6edf50b234a23b8f53a97ea3873eef31b7ea4b4e7a7087a548746745308e3ec3bb1a99abb458ca8ebb1cdd8a9d9e033f3851f3121df3252ef388402e0dbcb336d5f54427f265cdc44caf8180db4a74611db4711ce3e71267e5de9)
(pk 9 23 0x6f1d5be5ef323aec736fc19e4d16236988bc10ab04dff9619bc68f34791dd5ec679bfa4775f9532a4e6de758ff56a25f415713a6df1b1183b540b1b5ccdadb31bfd9aa466de908c1eec9e16cbd86472a79bd96c8c637497dca4791b841cdf96babb15175713aec38795ed865468ae0691a50d989d68daf64988f6dd88ef991b7f8c5553360aefc4e49aec736ab961a36ef69da22d3ce8a05a6cc4755df5cfdb7e0d838e5fdc7ecbc9e8c73e900fc4693636a531bcd6dec25fd91f979d5ec92fba39fb3dadbf47bdf95067e36e038964a6d6caf8e0feae679ec4591926e57c64763b868a4d9bf62fcef36658af12e2b3a0a111262db07ca913874da8bd8df551ef0c6ffdca95f84f633dc9282a26d23a530d18d11fa5e697974626181b0718e891fe111674a78b5fc4f2fcfefb9867f9797d46ec01dc7c25abb1a7edd212839f8c51c46d2f463d950603a74d55d8a986daafb93dc41cb654fb96eedbe01eed18e783a5acfd4a44f5f0f7aaacca67523b6fe345fd179ab87b41252bba47e359285817e297bcd085))
(br 76
(pk 7 24 0x2a5bee97df948f44a5b57506ceb1cd2cf2ba738099ec759c7d90a3625a2ba9b2df4f64eb54fa3e1a5ada8f440bae4b55042941af9d7735df6e296017ddd4cf3ad8e173eebf1d3e41723ceedf5d5f65d737cebb7aa46d3)
(br 102
(br 52
(pk 5 19 0x2d9a31a325fbe9e6624bdbe23f24dcb804735992fda954d912789452d5323685836ed)
(pk 9 29 0x7e4a51418a2a3e728bd2129fbce9cbbc73989ca2af9becd3a57e2fb7cbc1d0eaa646d0b3641b75558692ddada98e85f997c83adabc88b2a836c521d470179ab3441b120d887d56112ef350885f6e490be93b484eec607dd26318955b27490edf15d4483bf28cd3f0b3358a1fd489d56da954a83d9aed15ea3ce8aa2b38afda0fd54df9e67e1680c137d36c61ecf9d14fd9cf2dbf90bdf48f939d2397ac1a53cc363a58aa2ccaed21b84fe8f81955296552d9019518c1b5d95382b397684554a5f7031b24b4538d1037be8f463271a41799557e0041f21fb5d2a816196cdcb6faf588747dfc87512595db9dbe43a566838df2ab68b6fa5f8c60dd32fd503f4492a9c85b45cbc46aa0e6f4d43a46cd906d0b07d53750d5592ddadab6807d123173925ca5bf63d14df41c8f7669b39b8a0945063075d6ec2df6ecd27d05ca5f71adbe9c51e8c9223c87f33f10afe5e038a254d5cfdb52ea554fa4337a2496ab1041c9684066f2a5dbae89378de54ee7f28d165e03ea55aff540fd298c97abda6faf33a2d19b2e2712a93b73648d129685aa60fbb5b4128f44e596ca9c8e053ed1b344594c97faaab3692db5751ab3))
(br 180
(pk 8 29 0xab598cdad3e8fa085adf05463d9bfbebcb1e8a37f8945dabff1becab388f8fcbe90cdee12fc1db523ee79a5704d9fdda9d197e422ccd1bcba273190779d8e234495d8e233f4db6b454793697a628be6d37587ba2acc1a6e1055b36d4cac731ea527cfe845d3117eeb4b33ceea2a3c67d18fcbada9d64b5a259d6fb290dd76d66c075a61484fb50de7bee3ed8ea43749fb5f2373ad6848ec74d8de8719f47ad75c1ff316a8a465d0657ab08e8a3f0344a6994459d6f3d41ee15be2aca9075a77410559d6b32a248536c74675821f577db4db525aa82184107056fccf2eab5d0d1acec72cc8f1028eddbead6f36d5fb28a874d25ba9d6cb00bfafd3f929f09fbb2d539b4beb9409fbb62a52fba5f744819a7e5352c1ea5aedbc42ab2cd365a89c775e27745332c0e7654573)
(br 114
(pk 8 28 0x3cc21e1052fe69bd1e0d91a6c4da9fd30d37d659074ec9cc6c819248e9bc7db7c4ade061a0ce03d0d1a785249f539511a6dd976eb0bf35c23183009d61b0368d9251f1ce6fd53550a0bcb4fcc6af9a16d3fb8d506f3d8eb84bf648bfa99b1bf6b1ecb9883a19bd0b79bc8df39ad658b48a60c4712396fd346c9695cdea9a6ea9b4bf01d64925f741d1a705bf2b97e6c9e64734f3759b4928efeab459765a2a44eed5a37d6a8f1541bee79bace67a16a3c394ab9bdf74f54f9298bf036b24a34366eea6d3e26fe953688fc565dbe62a36ad163dc39ec1dd5b5)
(br 52
(pk 6 30 0x167036f97d36773b6edc592e73d975c1b9f37fe9cc1d9721c4a5b579a686c5ff91edf40206d2dd53dfb)
(br 196
(pk 9 32 0x4cf36cf9fdd744b1d766e12f9bcca0a69a124337926cf97e7fd32d42f59cb665bf196082e0b6ccfb3cccb4d071c2dcfe1dd44b41f261c54fed2d541a47ea936e763975dc478a52d0f4cba23e09ddd7fd82b55be83eeae1799a11f34ee2dc77ad9f21dd71f974759a3f4125b7d3b8171fdb33ff63bb2957b42baa90ef267a0bcd8e46f58431fa6831342e0a771f90e23fb483adf4a7476711e0fc6e868a68fb85beba81ffe128d20904e9d32b9f74a34d34254bd93f3f50e5b897983669357e5b01fe8dfeccf3ea7c1a5746034a8237e24a75a8f8500ff4362b3a16ecc8f79a685c1a7396c7b304b46909cfd24a8ce535021f7e68f9369cb6bfed022d39e2a3592e7fd1ea688ff33b2fbea8d33f2fd1f06a53295dd767de69b361cbd2823512f32a7d28bf9a4391fbe8a9cfb55d221e71757cae06de0e253d76dd2d5396dfb1cbf20cd82eeb906cec399f2fc171561bd6f2de3f617065702eb5ffd59c4d94d1021a047fa7fb38d86df80ddb1ff93ca1c02340a1ab6398db64a81765b5086364276e7cb02e16363aa2da1e9129995759ce5b433658e439cf351e961f90bd3fb85d1f82eea7705ab6f8debf3ee0e5b558373)
(pk 8 24 0x67eacae9b33de44b2b9ca5be9b3f85c42c733de5993b9f96a090e9a5ac8111f1f177ae0ca06db7847db9aee10ca29b048718cfc2be3a0a590f6887ff11b4db382afceda085c0bfecd2fcd04b4ae6ca3c35c5d56655832430719b36ff46814196c7b44b63f75d56205df66f3fab8d98f8fd0742ed25aa85b1a4c9647af3d9f37aaaaca8173f41dd7ee37ded42c8f2ccd921102ea6fb8beeab73d5))))))))))
(br 116
(br 157
(br 112
(pk 8 23 0x1ce73bf82e77250e5bfdd9f1af8fe0c420bd4c972d90850fa03a12f99fd279a5fca049d66f82e9bef81bd3d4ffc4c07049eceed0c6b752fc26b31be772504e493292ecbb0e41d512786b9d860e4a857603afddf09b187d67c449303ab176fef6f2ab25f8db7d8ffeb75c4fea0b813d2055f12cbc0a1a9b2fd44932f8aaedeb3b9fc192e3cbff380ed8144c06fde5313c260daed86ab0d36adba92ee7ef8e17fefea22aa99b4ebf1b9c87793be9303119a7ef94633f92a88579cbf2f9d2af05c977ad35df3adcb73)
(br 92
(pk 8 24 0x7165fe5f6a2928c7e61ecbc214a2fb10ea1b32cf850a4d435910fc66a1f08972984f44af167d606dd2344ac60d062ccbc7fb32097adfd7e3ae7a5d12acaaddf6d73945c73eafeeb9322631d13b5b32222193e438168a74135f60b926368310e73a177dca89251a7903219b3c8fe992fd360649d15da793fdd744e98ff3292d59d5e69787ff2f38cab23ffa56529d76986eaeb17d325f6a2eeae253ce8aea2a679e49cf38928a07257b3cb28fe0c0df3f1a4377c141abec0a1715cb324c7d75ce66f9b2f33d945c73c6ccb54a6d9972f97f8577f99ea2afcaf7ac5faad75cb0b297f73d3bbe651df96bd42cbf933d23d98df54a53aecd)
(br 172
(pk 5 14 0x1feab2bb0c174865971150ae485f6dac661f2b9d35df)
(br 212
(pk 8 24 0x15c1721c7d328eee62fa8494c43453fb3e3d65f193368512133960e3969ae724c4e17224273a6a1bf69ae70359d0e011368907d31a6ee9abec253456f8c654d4e273694ef63ba6d465e055f653acce94adf3a55de7e477678855e17da78363995eeddf13cefd4a2b2818c634636d1779ce79a4965895f77495ecb9cf2fab01d08266dda0177da601c26245d90c5da990e5389817279ffa97c4bd22bba52f3682ebec6d0d4b9219d8bbba4fecf10bbf347b4beacbb4bda613157982e92053baaf3e24f39d24931bbe5997db9d9f55d17b3)
(pk 8 25 0x1fc9deb1fefe5d6e7bb5292f7614868f6073fd761b1de4326d5c0d84eafe90b2df9a1eb27514cf2baeddfbe5db2e9209eb2a721bb978ab27514972b965a65f69781ba6ab4bddc92a980fdf17daaf3e219a3bb3fb3085cc43d17cc7a3bf3807f2e92fd769780efeab1be9a87514f217145ddfb37995ccf1e83073074f32c0275a8ada976e973e982e27d5934a8ffd3c7a4a62a2673f91fd35ce064a6f277517a81457757773bfc4a259b8739c95d5df594925be2ef0c57f3791ac9bd4b33fcaf515b515978ba6186b4c94c996fa8acfbd62a573cb2c499a03678f5cbfb94539c034f5739fa8afdf13de49272d2976ea7a01966a2b2e775709226a627427c76a4bcafdd677ecf65dafc2b34f3474d9efb)))))
(br 114
(pk 8 25 0x1b50245ff9b5c07fa264811aed930c6c4e762cbc036f8d60105da6f254f636416039dfff2cc416f90e077580d8323a08b0d259ac7df71b20552e53ac49a103ba41abf2f928735f831b29db90b59a5f6cf237e695d04972fc480cf6d3f3f6e036dbef974bd3bdf6ff063d4a6fb7790186b1b25ddc07d73ad3aff35d048700b2c55b5cee37c1c9c14f9048f92e7297385bfc7a3fdd6b639ab96e5e136c6897ff96d4494bc0b13bc93c023ffff17f53316b7da097c9bebf99ff849e734d728b2fb2243a37d3d56826d79a5e064a5f82e75a75d725d87eac9)
(br 143
(pk 6 17 0xbb7fafdce13fcefd21974b71254d4c97a4d8a36c3a2cfac7705425f0ffeb90aca6090497bf829325f54ca8ff2ed0feca967ccf3bbd64297)
(br 178
(pk 9 33 0x34feeef9ec198672f073da100f0b59a25e94175f8876a3eec315cbaedba3d1a474cbf5c244ef33b8e4baa9b847cb3f05c828701d9e10bd90f8e03a1d54d8ba6893f6ca2bd05baf37490e67b4cef2f34c4dceab0fdbace51f44eed176af425d8d06c24d912fe60b83a75561333017f31ea5e651f7ee06c15ac874e805d70cd94bad35584c8edf95d34ab5ce20d8c3073dbb34e3eea78fb746b7123a6c986a76289c4a5367b0d80d827f749df4a5fb1deb10eb1bb98e638f612e977c14c6b50ccda6251317ef8d747d06b68ef8d9ae706dd854eec719bd6e79781273cd420efb894b5dbe3ef2f25ddf12afcf62a4beedc46b36457bee1b26b29376a6d4691dffc1305877c82664ee930f7d486d76fcbf2ca9de671b2925cae77cab85b7e3ec972b98776171ac278fa684a14a1d2643391d6347cb26cab50d61a9dd77b15ee7252a1a9f743f09fbedcf54dce7a13ed4ddfb80b764ad36e97e4c8f4b2a71f6fbb2e9adf5e72f0ccc6e52380e82bb06d3559502ff4ab227dc8e8df42cabe26d12e362a4baa645ce5dc48150b91d0a7cd96f8304436eb09806d2e45fa4580dbb24be5cc3dd12aee5e37fbec11577e89dd7f3375edb57f934e7fb9a6453acb)
(br 206
(br 112
(pk 8 27 0x3f22101fe92b0c83d2efab5539e5046bcc24e9416f81f74cd3c8349d8af34bc0913a6beccd86c55a9369f4304e0a06ecc8700b7d369a49baeef9663e9fd4e75c0c25edda56a4a7d50ebbe5f1fa74f35301f0e163d8d7665f54c192ee580e9c276640e1bfb31fd63ac7d44b32c721c9b31fb27f28479e9fb87f9d0d99ef45c06ea0f9654494deb2e835cb77cbecc80efeaf7683ae37c95e85a8b92e035d72deb5390a4c72bf70ebabb87f4244e3dd9fb2cc3404e13f7e47e5d753adf7799d4f2e581bd6944a85df108f72121ceb97dd9e75663ea1cd9d2423f5d97ceeef8ddbcd10976c64b9ee4ce0cfdae97c8b984c75e933c2617)
(br 137
(pk 9 28 0x3a40c82ee733dc933a49efe8906d9711e5e4d13a11fceea234269e599d2e674d39fb2f1338644a117e694fd40b1fc4f09bbac80e08c561e5c0e7f80fdc037d2064c86aec0b3dfeea227f7cc624c05da4744e27c7df0c0b2fa7b06c7737c0d04f63dcbd3c068e9fa0d91db290364e1b437f7beeb361cc4fa89074266d06c12cb25e18c9f2d534fea2a7762df28f99284f88b06c0965baf903982ddf79a5e07b504813d25f60761fdc594744592f77c9dd650c2734c1d121351278fb74a1d2fb1410b7dfe09d59290f97fa459a7b504ba9eddb871b54c9a60b4161cf44282f59748775baaaca27726a17309c4c63eb8db3a7ed94812ca36825ee5fecd9917d9b59627bcc4f8947b09b2c7aebe4ecc0a049ffb3637987be2f627b09f75598958613f66170ee0a0e896812ccca7b97cba43aac174d790110e85752f807a4e9c3b5c47427dd766556136982e6d793289497d9edcbe71f987c1a1eafb252ec04beef842ff4717d80533d588594c3cd880de2aa198aefbff2a1b6a0b0364e3faecbe4f519791)
(br 127
(pk 9 29 0x18d2f6e929bf40b06dd7ee4bd36039cdd74101d3f9dc7d834be735f649a749b3cf4bbe87755584dbe1eee944b7d94633a46a77bed3cef906edd8a3a6593621cf60a9d77da88949e5041275fecebd5b6a3dd764a6f597f2f01e245f85d8dd5e601d8b0ebbeea572f9b4fe7b9269799eabe912696abb2f9ee41d3dbaa69be31cda5e410705c4c1523f630d2fbd60e759266d6f9d2171de8a73de618adfc77b99e21eadf2c633cf49be3de6d440e97bafddae5102c34cac33cce910d74f90a4be7b95c22eee827f1f707d0c0775ba824408bfad473598c67b97caecaed37e1733d560fd8c1ba24d748982905cbe059ee0749e1c4a1a2227c1b40bdaa5ff723ac393c4f6b8e622becf41e6e64398c9ecb7edda6555a5e7f05c0ed70f9d7089f47e9f5fd1237ddcbacca08fd72d04be1b8e39bac74fe86fa6fddcc1c1a7f62babee458df3f9965f1e83ec5ef9052f7b1be26ff)
(pk 7 19 0x17d8d2bbcc7a7b91c5f86d117de6c4c70589e5f622c9c87550c5177f2bf7cbb212ebd6572a1853efd3dd29e4848e392555bbe827e5dcbc0b8499477d7437d7da274c776787afed7735913fee05b3e6d61dd9df1e8087a873be171d3f717dac899f7ea1ea11dc243d1161cba6782e593f1f7595f0ee45df1f90e0767d4e6d1fe84261f088d61147539ffccd))))
(br 115
(br 234
(pk 9 27 0x18a1ea0904ff3fb14bf2505ea6264fc3d90c4ccd9dc05dfc1356352d4bec4c9c6fba3e3d26fccf717fe79b48254726b87bdb472d8484fc58910ba99fe4761a50e6132f0bf733ef2f41332217d9fe441b0a52f1561cee7b5f1263d05cd7e904bd23d0cd65d921ca2d9720e8f6d761dfb79a5e3ba3a0bb4ff515cee7b3faa6d32fcb31502d04265ded0cc0e07f0d8d84cca3d15c268e2bafb7504cbec1be4a86f83fec4709bfc9b0fd1e5e09f98628d0f9c93786fbbcb1a3e396e87f4e05836eaffd12149fd87762c507d743f2eafc3197f6c4445bee0598a95e66f8cd870b986a71ae35ba1330c0d8dc53cdec7d06f53ee1afe21dc5892240e94474bd7fd20f694c9e1f5b31f40b127c22abe18c68dbd21174a5f7b8329c5cf1a978fe7484ac97d81636f5448e6751a94cb1113c94e407332641a96af701c0c09798667d2ba787de5c85bd92816ea8e1651ca7e929ece823325130cc9e2c8d74af8fe757705dda22823f3f62234f742af)
(pk 9 30 0x7b7ec84bf7362aec6bb5a7c992ef0c8e3d79e17dd4dae85854f6123d97dffe2ba13747a85acc61abb287f1a94090ba0a5f6de6fb897212cbff2fb6fc54fe559e6bee08c5a9619c66d4a79cbcab0907fc579a5eb629b239ee05ab8aaac7fd4bc8fc79dfe36515f92fcf897bdd3a49a117db1b836c7652f5b00a0998e7da44821319af81f76c7e37a4bb2eceefd6fda7c99238f4be19ac801ed82e913d2a16f34bedbee0e5b3b13d5b11fa090867d211d3d9b05c4ba7ddafb92fd4265266292e18e479a2e95d88bf4ee5f8166d3fc7f9ced9f9863f5147016fd3166c1754cff23952f9f198cae01d5c4c3309afc7d137567e25777b83132619816b8e8e0587b9b59919bf609bb636199fa432fb790a4d779aa7d4ee94af3c267a7140d956946894ff821f46c8d35dec4a251a3323bcfea30de46694e427e29324a69b02c7a633740b7b91c187e4d8aa7d0e89eb27b868167995cf435e5f2d4334dbd9db0689441b8abeaf))
(pk 9 24 0x7eb18366c833ee4089e6b3ee997533663fa10a87f9a978a93e167b63bad39347a4ba24f7319ede60b0b34e8fa0aa6ea77d2f79ba833d9ce848b3eeb300ed8f57e2d8a8f6b31027b82eef99e9a0c93e0e66cce95f95cf8d092fe791edb9aaccf4174bcb140b53845f7c19e44cfde72f826b31de8908f20dfdd5b45a53cca24a02d1d8a62a3a6d774c59787bc7cca014f3aed9e61b15df2cc347d8a4bc8b23a4f6f9e6799fc9374dba9f1ee5951036c8b2be1ee97be1e69e059fa6d636297f2efb8e72fefb0bf53f4f5186ec9d3d58a591c9f7a21f3a9769e1377ceb7eab5034123ac1d7ec1b3e59b27aaf0955e102038ff53f2da2c27ac909278e9d56627abceada5f85688d94d2feb50bf41dbed1f150a513fa06d7cea9417b615e5f72bbbaa75961ded997ea6f932c525d44bfdf62ca6ca18d1e61cc2c1b3689714f3639537736c6719d7a521e76ea609becb506385c53529c320a5ab7c54a54b50621979868263a125d7e264ebcb52ba25524244e398efe365297c05f7d5e6296495d72bd452f75912a99763d8740ce36291ca91)))))))
(br 106
(br 108
(br 112
(pk 9 28 0x1fc7ff2e2f63dcbff6fb2eb8b2b5ed9969f23476ef36ed112cfe14c7fe93a57ceaefa50e7873eb5a8961a5797c97e32f794a93dd144a2e9525275129bdea187b5d99e42e1a297f8a008c4cf79c71ec0a85bcbf886eca28eebd171fc7d1bf4575d9924c10992f25ef61363a0babac73798038e2fc6c46f8537ebf61ce646380ee29b20dbbe824bdbeeb223acc5223f08b3cde07fa82e13b38f237d75ed2f33c174dbcc3dae873e417e2462ef28c68e7c78a1fc2c3fbb0c4cfc717e26714d82efb2554526dd682189cd5e0c0d2554d9e7351736e0b92c264daebc8efbdad10bf8af1f97495360cfd9fcba130a378054536464a40a0bbe333ece1efc9d63da5387a4cf5d84c020b8e2ed8e47427b9657e1f6259d72f2fdc434f66ca4837d2dd60a18098e7f57bf667803aebb3975e4156c316dc4203291f46de6c68b3f829756eee08f3827b03232fd7a7d90a434527)
(br 105
(pk 8 25 0x104932dbdd536c93fd88cc5cef267823e6ffba406e8aeb08de8afea273d8e115b61a7359cdf4d95e7b73ba5bc571513e5b08835efedcc3579ec4ee74705429ee5f49959cbf24ceee709dbcf6e942dc262adbabfebd6c8ae1bf8aaf379ed243d1c214eb37c8e44931a6148cbeabdd22708af8af99729ecfc028f50456a6d8169b3de4834c5579ec8f1517e4e49899362ba6ceb753f89cbf56a2a4f698afc748f098575cf6fdaf788571cdfc16333fb549993fabada53acc5257b4bcc5e939d8abe3768b15262395325bcc73fbf6f25d4e88fcbdd656b6cfdaf939c476edc5d6fa4fad938abae0a58f6138c53a960bb4ce6fd897c2b6e5099fcee67ad)
(br 91
(pk 8 30 0x2ba5827bf13aec1f2311384df25db1bd664928a0237c2e139664982e737083e85f48dfeb96d9e1cd2d7646ea0113e391e23dbf063bafc57d30b7ce49e5ecf25fabca92b9ed45d93fb1cd0e818e7525789cd97fe5f919ec0247f104d742bc0a76b1f55c7d9ab2f4652ea6f138e6273118edbf319473665bfd21becabf1be1738592df5f1bec8c5c493008af6f9cd1e2b81f57898de57df8b5ab952a5bf2fe6c2fc35ddecb60c5fb7eba140373150a5365797ea9649756db70c4655b57032cdbf05c7d75da65d79827ecdf5b118b3277034de4622143086a73b89fc9bfa9666d8366cdf952d62a965b3e94e5f8042188b1d364b4981806df748ab8b1d991f552154b00b4ccf72c0637edc1bd)
(pk 8 28 0x1046dfae5e846bec447d514b7ae36ef675dc5f76fdd2e654e67c85b051e137d7f2ba20ad1cf1752c83a604e9606bd2aeb11d4553bbee17992ba4bf6fc17378eff5ef404c51523b61ec0ef4dbb25d48f2e8eb5acf2bd8e231104bc41aec4e7122578f6343df12a15ea4bc68b461388c1f4f5c5ba2bf25e967e7911e0baa9cde1aa296ab85707c348ea7548520639cbdd4f73614729bc9e4a3d3db1df2478de341275ab33e5d47db60d5f8174f96b4b057382df195adb7d93ad4eeba5ee9756536297c5434e60c9b126aeaf0afb393862abd265f9744f527937ebec47676989c8f3ad6967679e44bdf97f7a265ea6d1f398e27e6360e9ff6497d929f06c920b8a7b06f9d613ebe2bf65d5b00b323d2fc6dded8e0b442fe6e8a2f44fa44f37e27d45782cc55777))))
(br 172
(br 157
(pk 6 24 0x2b8a4f92671bcca9b3cbed64ee06a2cf8696d08310aa2b3e067761ddafcf332a48172454595106cbe6d6186f9e5731bbee7)
(br 161
(pk 8 23 0xf5a7ff60cf8a65270d02cb3c5861083f2fb58c6bd3fb0d2c4d8fe8152f31b8c1aff9298db99414029d25819c51e3909dd63d4918c9913e5b6a9b7792f85c2c8c77b2ff3c6d62d4c4652f3d6b97a3b240a0536e5f6c303253e22d10c66057195390c7186b0f14337f175e421de803e23969bcaa4aec745c55198c7cf314ba8e05514dbaf5fb11e927155037d9698c5e59449053287345086fdb4c0dd669db648c6475e9fde4aab675a5c1)
(br 181
(pk 8 30 0xcf828ccdb9abeb18c21e376651c6ca714f371884265e5496909fd9f59894d53e8fa4c49c70dbe7ece36e493295eeb808678d77d21a3efd99b4d24aa0580e8924a013f1b73459f183279b48d457ac3802b3b4c6214bee0875ea4ebf1166efb7cbec63046ffd9699cd67265f960ae19b0b319fd504a5e271a93b25f6c3acec7187c65fe53ab60e295e684da463ac34937f19967f68231e7dce00a48e675e39057da599f28b2537e9dceb1891d8e0abd3997da6d472406c8c124726c494ff4e6d3512eab7d99421892659d6e790937677ed9221175fd047e46cfa59455eb3e770088689742101de27e64ad998b6e2c8364aec4f36c83ea27bb4faec8d87330cf1283f9f2aa8a339b08606fd90a788fb6bf)
(br 186
(pk 8 27 0x2d95fcc6dc4afe67c13eeef345863cd1578cffed08fd79cd93a85537ec297cf2df97d95d68427e795f7047f7ecbf7a267a20f881afe39a1416395d1dbace653f699de4bed66b59b49e5530e029d77cfd805672a96414be9dcf8c68d6d2c3dd765dbfa52ef9c5ff9ec525bf82e5f647a8a3f00926f3d860b5339e5aad95e1ead3883369c468b4e4be1534a3e399d7d8ff8885f18562ada8a2fb5160869b68843447e0a25893bd7f17eaf12db2fb5147f512fb5de287ec95a1faf5b4721a5f1b76fc3f9b189096ade7d32618f5ce920d2f93fbf6cc5f85fe48e4bee709f77c036c733f793cdc492172b8490d42af02c102f7a37e8a515b72d3cc59b147d63b4c8d08e5df67d2c5fafba9)
(pk 9 27 0x1e66b83e737fda65f6579683744fe5d2f9bfbd02e532bc66ec40fc13570c46dbf67fcc7f9781f199f6596ca4a2cf8cd645b924ce0d3f5732508159f5fbbfc45434869795d18bea2fb26d3899804856d2c03c4bf2f9dc140d2d4dac39d757329095e00998c66bcbca23321328047f5fa58a2abbbe25e1fb13ccbe36ee2bf8210b3fe4734b17dab9ab6b2a804af33e8f12c5da2b62427e71413337e012b92d92152884e2bed33a8a96ac3829fb3336b3f3a15d057677050d328ff881509c4cc966dc313df7236d3e6b836fcb07eddb3042ae1b6cc00db3478674bd4ca45fd9492c77efb3e6d49067c56db535c47cbc43e6fdace67f24ae5d75c1f1b57d8bef4c5f6e639908cd2dd6259279cb62fd452d02ad9185f3e6502e663ff86594cbc97b9a8b83fcfc866fd2c334bd24dfb696cc94ac761b3ed518a5ef24b0157fc4b48e5f420d3f72fec42cd097d92d4536ab8bf3cccde417649b72bcae6d25bf863491fa16464f368b215e553e5f6c92f95c9704820ce67df25e5dc1e7a9)))))
(br 180
(br 44
(pk 8 26 0x1767da3c292fd0b425a13fcb36af4fd97da09fd7a572a23d1a59459936b9cb2f6e137991acc2abd2fc0e9ce79a3c2742de11a5f92d638cbd6f2fb9d44c67107dd7f3c7e4e25ab9e663dd93d6b07c7a6576457f6ee616dd918fcde0ce23193919e583ef309dbf0c23c0db9e67aa7d1f2d253e73e20fbae09279bc269423c189776b58c6e7799383e2f52d28427f4b07c7eb71409f6a13933c47a4f18ff52c7927c33b223d1bae07dbd5e62bcdc5ff17dbf447579bc94be0f9d97b1bfa8734b2d03fb814976ca9212b96ab539bca08f46fd3033d8268a258fb75cda06c52eca8f4b59f618c5129b58a1369a8dda9d2cf96eb8e78a8a573dbee0949)
(br 60
(pk 8 31 0x21548944c9cda13e7cc59be1c72fc854e90cff7613a524dedcffb4f91ccc3e3c7132a8bacca0bae7e4724c0aee0c2724c274b5a628a921c9cdaa2cca6d2cfeeb8c74b7331554beaf0180d2c4ef32bcb5bf7ef91ccbd254b6f0cce17eb3e13053c52c07463e712d7c8ec37b73ff53e332142437998b2159fea19fdc4bb67517f8a3174b66f264b4ff8284ee60fbcfed367f1ff7e39835ace27f2159e08968ca896bc4ff83efd3af904ad97d9f7b314962aae01954179ba9c4571490ccc9b270cf1c4b478ee6fcf8f237dbae5fa0a432491efe1392d52423d1eefe499ddcc2a27b60e52d5c57095adb712cb5833b896aeb679cf8964eea75bae556fa4904b29e46fadab953e15eb3ac8654f9390e1519b99faf745)
(br 114
(pk 5 18 0x752542d454e052ae72a9cedabd01d6f2d0362bcde4f609)
(br 112
(pk 7 27 0xffe50a4349f73411fbae5a498df9f21ca814912848de8d6725a8b87fbb7491c8712f148dd454a7090613d4954eb1997c6ba665cc5d24bf8ba67d48628c5df58628724c0293be324c95748d5aa580d653ca486aa2ec167c6790e6f259cdd6215a02525b74780caa82313dc9321ccf3fdeadfed8e9b)
(pk 9 28 0xfdb9c5b73fecbec264ede571f9ff6282a827f49904bf09fbb798e39f0ca84dbb298fa1eafd1e36fa18babec264e3f9768f26ccbe8c212edfd672c90edf8872fd757a652bfee8b8e52ce91b7c55b2384c123e8965f6652b8fa57c83b8293b78b2c6571c8258a92629bc25a12b99e5f66d1509d8eed6b3bbae3907c45dcc468f8293de24e477495d084c42fe5dcce73b79548c14de97d82fb6ffed0e394b3b9d94f0e6b69667974fdbf83e490a97da3ce2de7ed94bd0a05130636ff70fda14b399c5fc0ceb253e5f6186c7aa7b83e7580e995a67fcbec938a13230497c8e946f36e3f2c88fb636f7a3d5394e4a0be4ae37b9befd417dcb51e97edd62a9c17cf1f60f924fe36e5f6b90ba9d64a0909bdb1c7fcde553bbcdd4650a133adf65d73cf4de5aa0907d7b361a6139fcaa5bab3e4924ce567cae0f9dcfe13a51092b788eb3bd9e7a825b710a31cea47f758ba5f67347adfec17d90fed2c73caac74dad31435c978a6f07c927b02f542d0df718a96db8ff36eb9184d8e5f6e2af)))))
(br 92
(pk 8 28 0x4eb23324dce5a5d05c7bbd3b8afd2de02e1504a854de82dda234dfd2c2725ea90496e9378d742c27c55edaa25afc2b452ba107f656f259ec87c80f8bffdba5aa016fdbc6f4b3d945f22b9f1086d148e09033a55e4614cf7acb504171f9779f1ff03a4115c176567ca8ca7b41331453dc29454f3dbff7ac042a823fb7f54ad52c11f142804ae2a6fd302a8a2b7a0cc2adf45211ebd69b3b81954af25f9f6e34d7e2605c57ae17c5f6aa4d05522bbf83122e871ff944767fff0ab78e52cbd1f8375dd5453bb6e379aa23daadbb4fa576a22b951b774c76e0492da7f646bb3e170551e210abd05ea44b75b74a2ad1b7006f49e5a8257eb905bf13c9)
(br 178
(pk 8 30 0x2a5283654b78677654accfde186becbd610b56dcc7daa506cc6470da72d7bf12bac6ddae79f5c7d8eb82dd0336dcf36f1049c13a5b6e36e663bf5c4b598660c8da886a5fdf112c0b63b0c215f818cd058e75becf104bcdd710cfd36e4a6b9664c83e3edd71f57ac72748e6dc1f4207d23fab84c36f044e5923b3e0abd2ea6cde55f701745d532894a2a3bd8354559d86bb5ead642fd8a2d2caf8a035b72bd046f8523a066a95121a75eb4ceef8193b7b17f6a2af46617)
(br 114
(pk 5 13 0x27332b9dc0a0c8f1e96937a6d59d79a09b7)
(br 196
(pk 8 29 0x4e1494f6de06e6b391868bb5267bae82092b8f4b4872ab4c7f579e47fedc5f234ad52d18bd6859901bda6710b2b7e709cdfd04ae2a41551c8df43a58043112cfd261fd5e69f13785c0aee05c23cbf3dbae85bf3e153f9959f75dff8dffd686cb84e6649824ee477a0fe84ae8296cfaf5d77fe5b92030afd7f27b59d5a9cdd9a433cfc6345b7d21de639a58cf479d7578540c2857257d93613afc75d1e0c5fabc06b4479999b12fcecb98f4cf80ccff63c8509bd8f67b747970c50af6fdbc805a63db7b9c4e030bba5ae3d84c4e2acf90896f52c7ddcc0225a3f5473486054b3de49a182b555c061ea59fb271bfa56c4144bc9619d55cf3ca8a7b3bdafb9d)
(br 90
(pk 7 22 0x14fe6dcaf01d329b533a6c373dff55bde53a55329b4b34d91e5fa0af5f774f13ff5c0a6f1bef4ae82652d4da11bdd74639b304bfe15d32f4b4dbe486f069bdd2316df55676fccad356aa2e16b7bcace05bcd260a9b7dc8c573e33)
(br 122
(pk 8 35 0x1bec551198184c5e992471f509beb384e7a555ac427d9f2de487fd8fe39e18dcc35cb6866656b598e64a1bf9987e933c90b6e3fb6ead47d9f2ff6d4338f995421966cc8f4f5db32d2154bec9d63eb1d36b3e7c36eb38c47ef243fecb4cfd12cdf737efcdf97e0c27799265fafb1be5f6c5176d884e0d993fb2402c7315b71eb7efbf498a27aa3a4849d763d2fb6fc728e83fba5a050b7e5d4d97da5686499664740cda130bef172472c723570f53a392a3189c577f1be8f1e887a9748cceb8237dec5d65)
(pk 9 35 0x19f3a5b723a88ab140b074b5cf707deb7315061ddb701ae9092699d21bb35d80fafc944ac6590d2fbd657369ecebf56ffd8f407f706dd290955339ed07c9ff1233792b14123133caa1312a112fb73f77a49b1c3162b6faa2a31d1ef633d1d59d04bf330cc570d891e0dff02573548c42675954f703d5e272d8e5d23a3d23cae7b415a1382bfb3cb3e47904aea8f42a178a67315ff09afb3c99e577383e5f6fb84c7a75d1b3e3d952103a1991eca1dd7a73d523a6d155d95c267f7dc8ccac70116e9814d50fc15ce749d5f6474026536eaf10887ae5f8ab3e0102b548dbcca3d99cd80fdc7cbf4124d75bf09bae017af8b3ec72fb6814795cdb814aa6c0b7df54ca03a7fc73c3bb5d6715264e93d00e93b948ffbdb4cbf02c02ec837f48cf7b2bb5c0238bae99c1b9b4de436e148e4875171b7775db0e093ace67b8fd2182825636dcf6dd36831ef101d329ff69fecd52fb69995faf26dcb2c39fc26afda829f04aba6f3f852aa0bae1367deb152bb1de4b57a30ff6c507dd2ea135f7c4022fb57816fb88619f38bf994bd736e9d6a9fd8432b82a6d28d5479b76fcfebd4d8ab781f7b41c9))))))))))
(br 101
(br 161
(br 117
(pk 7 21 0x1fd2d4636e73d69f1cd15eb73cb228bacad64b373cb24587a369ca7c532c59dd79e29ef5867fc3e05b5429684fbcf3787f4f6aac859a7da98a921e92544721af3d6e1d1fa642f41acb0f97d9fe3fcd816d5c50d7cef3cbd6f0626cc6def43d4b2497bce265c5cc73335d1657a8fbcf7ea99498b2f3882c8c0a965ee19b4de3d2241113fe5ae221c188b01bdb9c80fa8169c96e747)
(br 166
(pk 7 17 0x4e0d060d3d0ff077a03e7c38bfc1f9e6e86a5b7c6fe9b73dd0b07c143d43adafb09c070983092c81f1acc96485ba0e3f7eb6a4b4ea480ca2c854e7f97d90f2f29dedfab242707c7a59249fe97ba92d9f2fb6f1bc9254cb3b65f6979fe6dc7f45)
(pk 9 27 0x180c7aea03b28377e5a4b9fcba5b037332c45a615eb16bfc2d7fb6e2fb3796f9e3f88d14b6729ea116cd865423ec8dc58a06f597d82e394b02e165fe632dde8342b4ffb712c8769a496d967fd9275cb4719f827896b99cb67a00be245aa9b3fc0cc1d3db9aee707cb44a68ee30b912144f4384c21c969f6c2783ee799dff11f564afb0f411fef88f5676a84c1836d8380c0305a59ae3fc6804871ffd4129b69b28149666124891d145f60fda63de24b8e587c4872cafb1b52c4f4a7c96a0741b630c6bec1625fe5b95ba0313f380586ad0a27db133a7bfe02dd769a6749118146b280ccc27914ce47451ff27f608444f6f3959911d68294e4b6f169e9ff89c60897ce2d03a9cdee7515676eb3243aa4fe53e7e6717daf4156c854528b796cfebd67d1299caa9e4b461a6075f6b68cb7aa4921cfc27a332f33fdc2213f1090ec6a40fc504b2497dc1222dbab3a1699c2646e7330df451b75151f038492d94c954a9fa84f6310e7e317893d7d88e4f3d2f43e2fb329ae43b987fafb25d9c635eee8eb055c39de850db88f36e6a2ea1333072f)))
(br 166
(br 108
(pk 8 22 0x38c34a25f7c5c7a6f4fe35976d40b1e833cf13e539ba4bc53b8cc4e265e9fe6804474b28e38b7c5a8e0cf89c5b7258c68f53514479a7e5ab8408086c51b6713be29f94587031a43bd2ebbf5971e994cfcfddde21f8084f81641477fc1ed3a8a25de817e60341f113246fccee79a8a7e3ff48c64e473b2942709fc528f4973883ea2392cbc7f09c02a2b1bcf37c26317292ba4f30625ea97b78c56d4aee91a09b7a0a8a23fe8fb19a5e921458ff5c9)
(pk 9 32 0x131a6581b65dbcb78e03afd9ff21dc40d06268301825fdfb417af880cfb0e60ed899eb84c73b383495bd45069bf2e717733094cc1a0c7a439fba8333f81f7e5833b2439bc1c10c05beba84f409d7253c8d966197b6b3199f2cae0c023ed3641bd5acb56c43a0a26499fc847b34ff9c5959224b790e1f40c1b36a7215b37af4c59ac93dc7a1232c0fcc0da6e7c25093cdbe8a09c9424def34da690abc79b154e666f213b83e43adb2402bd67dbbd707388270cf88d070cdbc335d036a9febd6396577ac12ee0c41cd80a127f426fcef7a74583f343fe8ef3cb80265d963622a6df4502725cc031c92614a9c06ff9ee3d12bba6892af1df1d6b07c1c33011be873f167d403e660a2082b18f53424334390af4eecf8ee7e0e8edc018a7c1df2d6751407be9e6deb584f92eba05ae0e9070d2524dd5be6289a891cf65d7b609514871bcf5e64cb8afb132134b0df004e2df1a8584cae9a62f9e62a3bcc62d4d280dd95141c23f1639b5e6427f19bf60599659abdffb24de5f6daba8b34b6dc28b3ff8a597ea9c47069a3d0990e60c85e7e2f196a2bd2ca7438967d9c7aa8a034964992df2f))
(br 181
(pk 9 43 0x3dd53eeb8a03a114b69994b2b6a2bf5ce11f3649bceb862cb0fcf11c18d3f17f2c9bf59dd440edcb40dba7629e43bcf07d652a9f26754da3ec0b54c297ea9c93c4d513e590971724239240b3f9b54e95c6249b9fc70d0e893ce25ea79e4ade23952967a031cc4be13dd2802de496496ea65f63dda60b4ce37b2e010302c5b93ce257110c227da1d3248fd7cff60d8e244f7038046f6ba30984b33ebef88052d5ce13152961ff9ccc895f60389b7833e27e37a3639f9637b8ed896ca3f82e48e61211fec67d40250b7cce17b8e897d61324dbc4bc58ea2bb9123f9d5ddbc4b4625d4312d4b6e6a92a4846333fc14fd6d127f099bc134b061f929946325fd008246ba4ad9265923750cc4a15bc2cb7d15ce5bc972fa4ea039b4caeb90e551e9bc94dfb25cbc9242011f53605a9d8e4709abc59fa4c37ecca5a452e3f2cf71164a7d6528a603ae52daf620597db2e5cf618526d26553efd248f54e7184fb9c68bd2d2597da891caf6f89626255e9c51c7e8c3f0112c148ebd5ac92013b95e97b2c0b81669afb227488f380d944f32889c55e1211a280611c1dddeb2ef104acee74ce4b09a8a6669db11f564c1)
(br 84
(pk 0 0 0x0)
(br 186
(pk 9 28 0x2d2fb0a06ffcaa4bace820b89ec7edc2fb4779bfe5b9a09acc63659184f90b712359329ab877389e653e1a25473cdee4ba69444f9653217d996d934cb3a7a26c59610ee6b318baa4ce1c7fe20993c196e0a58132cf548ff1757dc8c0ccb6dc4ae73bb73c0c26f5bee829211c291bab6a4df326b2d12a713f0e9b4136f450e721b5a52366418d2965ee15caf2c9ee43520d96b4b9e8b27209ad7447289b8cd56670d2dc425aa7cd261f8955eee15ea2997e8fdcefbba918ee6d4a2bd1568b5995138db15b9ed3eea517132ccd16fdb87a2b92a6fb7e77111f53dcaf36bf8a9a6fb706d94fa895373a52398ad5e24b8d2da68f4af59c9725c112cdcf4a57b152423fb73db8993789c52c1bfc3dd5244afb23212d5149724db7c9039e13f7b741619530125379ec395c61f895f1ca2b24d15ce57d82655fcdb4393de5a8a9f98e714368b272bede7e486e785d6cbece6a29c7433889f28f9e5f4a38be6c34d4eea8ae0c18aff514bed5d928cb4c3c6cff973cbe81a6f39e6629cb3ee31327192efb8d2491)
(pk 9 26 0xf5ae65bf697b3e7725cca551996b11ba5dd8a6dd34e3257f9092ecfa25fc9336a6cd709eb2a28ae950484da3f1c6576182e82461471cd25c68ee13333a42459068525d1c97834eecfa5ee505eda3a232b84f8becdd3e33e14e7db80ab2af15e09852b8d1699c185f74e1a2797d2e79b76a8354c7add79b7e8217df49b713dfe419cf3a59e74e7c3f5d09bccaf1b73d4a1ea38e906579b494fb9ecbcf3ce789ff676dc5a26c3212b82ea280a7aa2dac661ee9f08b5502b7caf0f574c3ee7a525c1f026dcf3bbf8ff9f729097d8f47f67cee42f3bd1dc276b0f4265d5e997379c930ffce0c7ecaef6fcf2d425e94d2919b43d4f0d3cf6baa60b92607c44eaaa8a42331cf3baadabccdb84b79123fac82eeba7484e58eedfa75134521d9925c4be7c890a28aaf45c46bd67e6ce78745943a0a9b53b15695349a08b27247c9))))))
(br 161
(br 91
(br 117
(pk 8 20 0xd722e1f06c0b619b4035b27cbdfa7b619b4cc492d8d70a0c4ffb84c96b740b06ffc51321db7633b8aca715645dfb707d198a19bb40b699278912f402d3214153816d968d2ed2ca2979b40dbc495da9cf4d3eb5b79b709f2ee36a70577fb7b3eec6948de6632e1f3fd6892872ef740b29d646fed32e7f90a586304a297b4f8a4358160f9c2d634f5760ba6d4569f03768cdd8a088c2f5)
(pk 9 36 0x23c42a2bf54eea4980592c365342555add71b76f3a43804bb06dc5c2ea01735b124c62de1ee9b955c0e9b1bccd65271945df9644e3de2407c873ae8ae584c5b2bad6186597919bc34855329f0dd5fe1bcb6f6ff21d86337184e42eb10cd87fbd808e595dbf2d8915c232fc9194058dec6ea072328a0d5ceb0d5515c3de3ab4f70354d0e86d1154f72d033d9d6439e8ae554b11e25db29d875310aa8161a9b44e98ff11816ae26144257f582e112aea2826d88c69ecde2739690cfdfac098506eae74d884cef415d2d0b89c6df9caff2d199ec5a0db72d8d706657571109eb2402d36192c666dc441709f68a75708cbc96970f60702d3ad332804eb21c292c9705cdb955dae7215d1eb654490e0b816d5199261325a6c027f90974971a19948d84cccdb908ff4d9ec0ba2bae07dce4feda900e8b7a3b49752b27ac0753ca515cf442ba5af4aa427b76db08b2ee21305d6dda1225e9837a86dfb42cd4a5e4c10ab2f71389992419f3b78975273efc1475978ce8a73a9cf46dc4c44344ba982f9f))
(br 76
(pk 8 26 0x8423d54422675aced339976ff0a5f603bd01a4c895a0509945cf97d85a0e24cffac96a2eb58155cba09de896844205215b6dec42bd2edfe442751427d6b00beebb2e91b4c963dbfcaa220b9f80b18db24775d50198c8e478993205f4f8c4972fb278f413071333625aebf6d31143b70af58168a1e88a10aa440c024992cfc6607244bee526dbd5c0b1206337fe1806b411c52302c8e490a2d5979e11a292cde09f381f37db04d745fa729c7b45c0f998450cd)
(pk 8 32 0xd9896451f5ec16e79268758c8c3552c326d0e86974934b97c331d77a075b1fa8a650625fe320c8602c9e5f4725f3296424830d4be52ecbdc5d3e09e08fd9f215eb4fbd83f2492ff65d514e5b3e31f9e03bd6fc672089e96d3e590c4891bcf5ba98279124d521a4b6372bcf6e784d9f5eb4fad809535e9244e4784d454bf4c1f82e092f994d0ccbd303e0c02b5921a4c13d81d6d990996d0a8aae1881c630671ad918692fb403632f57d8c69602c6aa6cf919e8b20d3d7dc90eec8c0f4e5397c0d6d9976cd0198d525a03a98c54e0faec972c9940b699049cd906c8d35dad3eebce4bc664b924b271aa6a29cb3197d809a706d99486c32f97d95cba5927bda684de70724966ea272cb6bdadf88b945706de2aaf4e64982e486db84d4576b0dbf28b046f7bc9)))
(br 172
(pk 0 0 0x0)
(br 94
(pk 0 0 0x0)
(br 91
(br 176
(br 143
(pk 7 23 0x30d2a58fb9c94c26de2bac9744e5528ada2ca7aecb7da72c7fefc7f97e9715d698642e910a24b2a9f762e92a93c4e94e3628510a4ce9c728b0423c749e9b3689c8754b1cf60bade7c54dbdce575db161d)
(pk 9 28 0x666dcb34bce92bff6149c6272e95426e8b61a52d07c5909f11916e2345786830fbe128b89fc41f2fbf70ae368abb2686afdfe176ffa7e509cbf6b8e3058aa2d4c165fe3170c1f4aecb4c38137fe53e034d22cb4b2cf82e09b5cfbf15d8d1384e05dfeb6af768ff373f8aecb2662502694cf88e6ac8cc69d2af12b5c129794ff73f60c1311a9d640c3e1b7a78aefdb8ae4a5dcd54e8a1428a341a66c513bffbe36e9730cb2e96e9b49eb6875f7211c634237736dd86b9a49f064bf38125e89945574d3ac77e25b3ace60bf2915c12856526af4815d2665157ae990c0b7606929f4c7cbd2aae87adcf5152fcf9c56fb49a4d1de3e43aa4dffc576d2a783a1990de96dcb28a7eef5d613f0fa4f6ebd066af697b9f1f78f89c8e93cd739649ffd8e33d357b413331c79f1a2ba5f9cbd67c6672f94cf835ce6d618267b34339b357b477a2896a6368325fbe233fcdb88ed8965ef37697d6a835e3e7f9dc9eec1a274f30fa45d25cf833ba5fb333a5c63fd2ebf6f))
(pk 8 26 0x2798a4e83565fa14967edd4e3d42cdaf302dba54c1f274d81b7bdb3cc76a4b0dae7b8692cdb9a7dfe04cea50cc849e13855b12b7abc714a57e1c3889621335b6ee2bfc7fa53eed5159fa98591a0d89c2a6c3309a48d7f34e89625836dbf4e37f97536f32fd3c3357e3815ebf6b9ee95861325896db3e0596b79ee5fa8a4758e4989495ec325d040b6d53a13259389eda26f102c92f325bfce24b4fdf1cc9e9b9789e4a4b628295e1a7ff496c9e333a668661f08665258ae0efd99e6dc259eec326535edf14de31068b5c76c7dbfc36f6c6fbfe08968a36e4ab5824ca7f9d635d1e4114b1c219beda88e89a24fda5a49047d8149caf36b0cff97830d75b6fc9))
(pk 8 21 0x5925a2804df2e807771363a08fc3f4b1df24072127f68979f32e9b03b6e278b3130df4507c3834969702407de607c9cc6096b8c60fa7813453aacb792cdb998964227f119abc066f64964af25d0b0498c0e4b9781a12138c6947231f4af47d84fdf0987e8d9654e35e8a28ad7fd4d1aede0e0d3d28b8a628d09b5dba517be06dd925a6dfa6f02cedf3086396d54e0c1a06131cba5e63eddf7e92cb2a7474018386824ba0d7725dfaef8fa07d0a6dae4b4eb6bfb49)))))))))
(br 120
(br 166
(br 180
(br 134
(pk 7 22 0x28be4f29aa295ccfb90d825a737668933c957aad4c6d12ee23a289c546b6c1adc8368a7e2bf1c41f226795cf11dd1e3cf0d1b81e9a7adcf2e8fc3f5cd5e1be41a4ea2807abee409f9822bddc5799518530eb9ef)
(br 176
(pk 6 33 0x5edf624973b964f960fb02cfa9c8c39e117d710c4ead4e6943073f1e1ecd1494945b921c265bffd33aadd9bf63698fa2a3c204d40607b2cf2dbb4083f2d7f8cb21fc95eef255ca50cec8dd4f6771)
(br 169
(pk 6 18 0x2ac1f1b9b73986816a765c07a9cd66d68a5151c64e178f06e272bd16d8577423eef102b88fc87099cb411a8380b6ee4ff)
(br 239
(br 101
(pk 8 29 0x9747303de27b180ff795e1a4f072aa381374433032862058f09b140645e2e03b6c116838bb4f90ecb029e853eedb2fa578f40b18db58b93019b96dba859388e09abc54c98d3fd14d8f1b9ac79ec6590d21c4f671fac642c4c29139b58aa2cf80ea29a9c1e18dbe078695f6b3f41a35deb783593f021489c0f102df4cb4a19bd8a3755a29b1eb3ad7b518f1526899fb22c6f0b15fb55ea9cff0ddbc35b70346d4767dd88f4971381ea701f34ff9bc6ffbc46509c9729caee8266e6f778db9ff672178f4b3bcb66f4511d6742d1f1fe6b1527735b6e0afccb6e9a823e9c20e6fb58ff63c16b63fdbf63996cf9bf664ef05c29a67a677ec62075ad4a4af10cc797a83a058516c1d4e6336ea865aeac5a6f75dde6dd6b61dc2aba2a3)
(pk 8 28 0x3cf31c7fda048732c1cbbfe9941cc7a28515e993f4afe25c9a99e1738a0789c6e144cb65a139a1f84ca8f3c28bc638277b3e13ab28adb82605770bcfdab03ccf36e36d39fbc4972a6f5bc1ffb932b79c38a476e9b777aadfe3fce3723fc0cddb93b91641653141ec79bd566dcecbbd451a0991efd96b1e6dd6d2c6f31c7fc4c6cc8dd940b7ec347c8a7675158aef771de68c60f31d5c6b5accf1bdb73275613c7945d0cab4b2160a219967fa3))
(pk 9 32 0xf2a812646e272bce62f7c92e4f39b7a6cff09b1e5e9aad6e26b18de6da3e4fc5c4e14edff2a81c98ffb7972b60a649f09e4288fca41dd32ffe28cfad2a820d3fefcb2fa6f2bf890e1162631adbbcb20571a74d33c6fb891fc84f1e32e1c2e5ff410d3fc14d5a83e20e53651f4bfb6b39cdc4275214f6fcb886c43384fd65b38938f586594e78fb37d0f96d04ff3e8df7b2a277afc6fb26c3b88d65021359e2985b77264deeba3ac6ccf5490e13413fd673fe2a8f026c3932e25792950d993b99e766e58abd32bbc8e9a83876593f2e2fdb1eb58d5188720f5d2f02ab1ccdf0ca27bfe778297e2655e3cb2f2917edf6c1d8721c2b561784c6502cd78120833ddee5eb63a0839a837e8102d860fb170222c36210c26cd899593b59f2dd98c788baac21e05eb5ad1e07956194de0eab64c0b01d1fa8fa69958d99ec755e3ed623f0e379a91f13c081e8ccb04d6ccb5583e91e823521f02b7fb4b08fa331efd4a9431398c1f07e30b001dff8b82897b9fd629fa2f0e323fe964ae72c459263562883e4a8c57fee44f6cefcf84b6dde05a9d8a17e4c1afdf586a26314d789042a319384e973feb3f91aa584b273b819fe13abc09d9dd1bb0b796dd45)))))
(br 186
(pk 9 25 0x875ac6e9d5156c5bc99de9e238a95ecfc2d3ac7b146e35a8aa213ccfa8ac092a9c9e5dc9db47cb5e1d56fda3f211ae49ec7f9f32d61796c67edd14943b58c4df09a695e4ada868fb7b7f279dd686fdb6e47854d403a1bb8bab577a9c6f6c8dfb559b763c4bf986f4507f265ce9f510df0e3d46c1ff23a36ad5fa4fc084f39f96388d89f78219b84f3749f72a9708ddcfcc8f11cef3761cbe2a1add6dc4d35ada31871332bf6daa88dcdb9ffab01cebfccf8b60c94e643b6a77150d7799683451b24868d3cb626ab0bdfb5c8ef4f0d61ae4c734f3b83ec741606e5c2238bd57ba3f6469fa0443a096a6b1e13231ba748fc3822e4f6812ea0b1dfbb93962a5723dc25a9aab4e8dc8dfe14eff2a213e4715766836b2379987353fe4f23d0b329562a877ad8f0ae56d842f77c9e6dbcccfd5ab523cdb8f20b6d6b61f84b68c794f36ec7098ddb907587c79172d65af262181cff2f5bec88b85eab30f0b2bcc7db56adf4ff9be6e1fe6b9d4b)
(br 153
(pk 8 32 0xc6e93fe3e71826d877b6091ac7e5169d27a8b9361d67f2ed16bfd8f55a333e027cad6046b42c8eb6a149c6ef9cdd2c3aacb6fffd01cff2de3c7fee830c9ad462dfde20295139fa46c1b16e43fd2bfe1511d5bf6431be717f84d8e2af5af59f0556d148776ae4b907122323efd0aaf2e43fc279347e602756ff3a48f957e95e9ef5a3c2d86c7cf31367ccfb97acd47999313790afd7ad3a41d15e9ec3aacb49977c558a1d9071a8d0f865d1a89c70eff3fefd514e342c8e9baaf558a81b1e0fb6e2327ad69d3fe2fe890bb3a5807c2f4af54544932ecc4adb8b34b4e84eff15cb3e3d6c128cfd5f06b4b250364c12dd3fe10caf3fd3a0709e1c6dc8d8f4ebcc0e7ff102d137)
(br 159
(pk 7 22 0x2c9eb26f3cc6daa380f89ff028378ee8f3d1fbe11cc6cbeebbe3d4eb1f8b81792916e38a6dc23db265c25724dc5342f3cf07e60290bdf870f49cdd079e663a22e51c47fd33dde6dd5e4127a8b6c65c72dce9459ff2e91f4a82c3a6973810a57b8aacdb9ffd45cf52c98c0e1355b780575c1d6b1ad4555a699e6fc784d046a47dc46b9d36e70db04a331e134b)
(br 122
(pk 7 32 0x4cc9a336bb1712c88d2a8b6a279e4ddeb37cdba674d96621ed6b391ec7aacb6ddfdfe9e6a2c46859ff09e1c9b3509f81139e8dfa0f2644ee1054dbf622ecf8d5eb64f02c76815ad959408ffe26dc7fe1c26ecca2d8f1ff6704eac7a598fb1a9d)
(br 177
(br 198
(pk 7 29 0xf48a79311b3f51d0d7886bd22edcafeb02b9398816fa136e79ddda9fba64c8bb1e31e45e298ade3ceef797367314d623607435a3e03edbb4e69d63d9db9074dfd46511b7ef5dbe9cc94b22737babb4874e8f4c9f110c2b6b00753e8a5b23ac081dd9055d5c2e25cfacd435654ea8ac7bcb94e1d56327c5b7)
(br 216
(pk 8 27 0x150a45e2c81c9ffac99b4ec98163117dd3763e1332659539d920e88b46cc0dad8700eee238313b8a32db6fe421dbe6deac473d04fe3cdd1d77f9fb933188baafecb28136ec3c5338b7a74f22a9b7e85e0a23b59ac0f702e528f9cc0f21d3c31a7b7c2601f6c0ebb323cd977a50dc424633268e6dc4f2b8120ecf9bed96c52271538c940fa28db88edbea6e882b59dd8e4bf94eaad44da3d47dffb5)
(pk 9 28 0x1e18c6507bbcafb66d252380ffbf21af846c8bc03c97cfacb380e0f6d5fe2501ecbb955a7a50c0748d8ae2a63462b9eb1c85aa390e6dfcb85eb0bd5603c7aff0d6a2f290a44cd3a73d86b938c4e4a475b5c98464a1a381db97c1257ae41d566dc21f11291ce297156ff2a6045267cdab6a746c04a3cd9e58bf78c5c0fc0e1c09764c5c650a46caf13bb46aab465390eb93589e27f1c9ee96cec8df7e93a3b8adb411b37215561e84583cc0e2eab09840f5f226d3b8b80f73c4e2c08f445d56358814788e074b80a6b3020ea2d9c37c1c7af6e9d01d6d435eaab253b2c0bfc4d4762aca78e9b63cb3589d6b1a8f4297eb8e4d2866dc8d98c32c40a3a00d1d414d4d98ee78b0e5afd8b4cf105be5a0e13209695cd46ff7bfce261a36fd33ccbc99faecbb47f92988b25317c0db08e6d6049767c553609fd3b2c3b28605c6e41c2b6c6beb0d4b7d25bb9ea3feace217b0edbee93a2d194078392e67932a7c99b71e80ffb4eb1545f2035bc79e78b0cb20955a38f8459d2120731945b0e7642a5153d8746048af50259e71b880e5bf37279514e33641235b6a59606299d2870244c8f824e9070991b1398d93474db8f31f235e9c62a47495feab6f)))
(pk 8 23 0x1c8d4426ab1add5e6dd2331996b921ff5e6f8c2f62a698bd175128b71715318e7532fa27abc26a28e7ea885e5f5d2593e98be3f9057a78aaad1cbe4784c2bd4426e9369298375b63561c1e12a3a288c3ba3f37a12aa6b5934185ec52c897a5c5d5fb51f2db9ba28a5f257af4be1f30c62fe58aaf2fba8be5798f76ad1ab15181f28b6e8a09992df964d046b34c79cdd9af535671332f9f31e54359d3a45e07eac28db8b647e41fcb87946c265f61d8107c9e071183cba523c94c6a9d1b7179a1dc81f2539aff)))))))
(br 151
(br 186
(pk 8 23 0x151fe2a8226698af507e5ec7b0cc7a5a74d3b61536b6497a64135f8bf155a66a5b82f2a2e36f6b3c83c4e9730cd92fd2f1e83e477dd3cbd099a7045a149e63cdbaa6971b74b3704c4cf94a09bc96a67065b05ed1a0f2f5b9898174d047ec789ed3264a9a6db9ce0dda99c6bcd999a72b157a03d34ba3154eecb20d372579b9dd40fb698ce436b0cd33704e5e34bf2393da7c4e99de68593263578eafb89e3663cfbb4c0be786a8a6a821a9531e6ef21fe7dd21cd4c937cf0d3cf1d5682699fe6a12c8b8538775a7d45498f36ea8ab65d6384c9e8941354a793fdbf36e5d63a097e42e5e4b6b17e1a4e27f6d1)
(br 122
(pk 4 5 0x12ffb1b89903ce5a623db)
(br 194
(pk 6 24 0x93b9639cb31a6b842973a64db6e69d58dbfac06748fe5ea23d13f9bb31b172fdb9e7b7591eb140c4ec33c82d3929e5b59333d8eab04fa5dad303d5e3687335479c97)
(br 159
(pk 2 1 0x3f05)
(br 179
(pk 5 14 0x20ad8d36eead32781edd538070a6a2be8b9c353f69f)
(br 198
(pk 9 23 0x1260c1bd14a591528bd4af018122aa23f3fc7973dd0a7ad3a2ac7a671fa435a24faeab2692edb86edd9b0a8d40f73b153aa28d63d26557861aae46e098213caf0607a50dfb49a250780f3535d05da9dd31a412525c54da19cc60a03a3d03dd24e751abd46867097f29a5798d56a25de9257ec679a89d456f06e35d5124c92e631501ffa271ed386b950a81dc9bda7d5602615bc0fa80fa4e2ea655c848c995373a4b6163546ba4d3e25b072df53ab98ec84a78ff5e8cb2e4fdf9b67f8506e397b062576344e37b5c33b9c0f42dd2c755b4f8dcbb07fa31e15e5d5cee9419a47c1a26941af1253b2c0ba98e312553b1e26ab5d8dd5e7294ce07b4f929ff55819bcaf47c2bd46e85ba5b713c0f35c374cb02bb55b4f92fdc0ac618e9a851fba5bf412e9e669369c62632ed8a9420eb6e0759dd739fec7f8966921b798f7d269bf32099b7415cad6893b1f2124da2d5340be4c6a73dbefa1aab578de62b854e3f318c62d49c353b257829a7feec735d568215e5a6acc928c53572ab41793d1e5bc9f076886df95992e8c43398d052f2f)
(pk 6 22 0x26787cff21bd1752fa07a8abb3a4fd7a0d6dcc72f628169ddf0140f64d772f77d4ec5c301e354a265bc6ffcf39eb1fbcee9e74f8dbc1)))))))
(br 161
(br 182
(br 180
(pk 8 24 0x2ad6c0ad3b6574ce8959c39e5156e3cff221b568fd26b58c5e5f586d77857acff06558b2da54f281c1174aa0bfb3f609ff59b45a7e0a826b1fb4cd39ca12059a2e8fcae822206c93fc16f401e29c94564a3bf648c4da5f5525ef79810f717048dc0c27d865f55661d48aada594706bbd47cf1a6554704910972c8196d27c2b50e5a868c59677f5069fb2da296aea0b4e53f3f912c4b32f3e11f8dbf06de81a684c32f96094ecf8881b287e0ec9239fe310535)
(pk 9 34 0x1d52375ac1f3fcbb53698160a4b9bdbf6eaec6caac0b67c470ae290dca0f15577eb2fa593d6be24dca238db560f448e55dc205c783532ed17c9d92ef01603e086751592e554c88bdf5b948ee13fcdb9a9ee4e8db8d69de26fd371b08fc52d5ce39d31fe931a67fca07dfaf2556e7a167b9fb8747d6c29e4158f75111f6eba175211ce5d434141a0a47e2c3b94db88c100faa83098474ddeb66f36f7a2aaa56ccdba3ef3cda113fe0b9d67150f0eb5a1756054d0d6351f15cfc1aaaab3dd32275349713b949ebd636a977e998f59935fe5b6ddfb4161c36a683de789d8a69f977899bd220b23e11778e40d9f2efac69ad3f2d8563c071336e6df69a0a6ff0256da61336e83526a1f955d9994b336e823ef69e9218fe9cca7ca9f0aec47a591bb73c0bedc078fcba312cf28147e13ed4319d76e100f1bcec91c9525170ef38a0d70e1b8337b26f43769f6d0de9c4c914f17253ee51a9b5ce4baa65901d3b2f6e07b2e8f97d1c099fecbaade53c6e1bde03efd1a593f79c394720bad59bb9706a6406da4db59fba7cbe415b35769cf4e79ef6b8310502d59fef203e0a682cd32af7aa68f8248e446983c8ef7c3))
(br 198
(br 117
(pk 7 18 0x1fe1cd4c353606a77c67eb172cf94d81644346a145d5f76814ba317adda5963dc5765f3fc4c06edefb16c86795ca6c0b636ed82274c47e54c0dd779ee7028df205a7276431b372ed6580a232f48679e76f0c5fb16f95b41033fdb7)
(pk 9 29 0x89a5249aa4e6b661dc8530d2e5f51139116d57a8fff3c3f11ef0da44dc5b0b8f3d6ef130340b79ee753cead02ae80ab56cc6a7738163725fcb3e793fc61ab8576831861533a8aa6a92f96d586d037e9c65963deb486372fb95764bab9caa76fde4ff3f5ebbd9f6dc18c88d3cb68f4b231938d4f3d4bea218f39ebbb36e05b241a2702d671a8f40de26ec6dce5f5db949fe07515ce980b636072fb8ad85079c5224f3f49c2607738d0976c115d049b5577b24ff236ab7e904aedbfec797282ae58167c1e399e5b706d3e4cb254e5f13a8bbf7439cc6ae3713d4c36619df1a9d21b3ebd056f1fe1d635039cf1e3735cc6c084d7239bfc553f7e4267fbae3f2718b84ef09b61ab24def263f596fbecfd8fd92a9699fedb8de6dcba7f8634cf97ac7a796bba851f2271be7b4f8c4be932dbcde8deb9b59e4f2de96a5f5dad6cb1b75b8236eea31fe6d9ae19c6a41f5b94f3720c22d6b01bfeac36e73e231b03a6a2904256b3ac836cc990c37e2f28cb6b956146a72867b90c5f6fe5566bae4bebfe04dd9e5a1b571e2780c67ef3cf5f232f))
(pk 9 31 0x218d79e0ac7966e7aa22cf973455b1ead604b978d4d636dd18af54e65bf5d7caecd65b0d6962611e97f11add4d964adaa9453f554d4f2dd7f85585f789a444df29791d4e4bb94da4a4ca49a6c4bc630a6d22e72fa6fe897fe8f7cf1ca45e7aa4be49bcad84c97c32acf336d64d4bcff9123b26fd61f108db31ff64d3391c2781636a9538c31eaaf9e14b75ce4f5b4b5d976224e7e9d9b1eb6b92791351521332d35ba35c41a9a8daecbe6b155e497ddc2c05221ad906ab932cc927367f586132dbfd931328d934884e6337efd31963d3653646c0f278979fa8db02bb1b9b4d927b7c8f31b6522117fad6b91aad81779dd02cd729820c7d613912e5230457473d7c2cfa9d7a3888cbd4fe469f16abcf38ada5bf685ba84cf4a723cd25e113f67c076d371e4bd927fba9b3de62e227fb55926adb9040c15fb4ded)))
(br 118
(pk 0 0 0x0)
(br 116
(br 157
(pk 2 2 0x797511)
(br 198
(br 172
(pk 8 22 0x6fdca26db46d05251a649f435a28da1abb6315fde2730257410589eeb1f3de247fc19d76ffcc27e74bc27b1f21a7651f60eacee2a523b9d2af54c7e5bf2059d9d30fc9b898209e3779816279bd336bbde66723ef2b690c2e415d13616ac895bc7175e4196d8ec91faacbb8f12bcce32f74ba89faf445cf2e81345d2c785df27fb9ea6efcd2a4eb98ebbe637397cc746e9bb9ee3e82e54e39a7e567cf96cf25f7136ba4fff363d6b02ae9cb055a99eeface97)
(br 92
(pk 8 20 0x6a1ae64fd1244ab8e5b77c8e593f0d11a0385664ccf94d87f8d80eaeee5d1dc6acf18c35728d131dfbf1ae7c44bff72d4e65a75d38e1ae6ae979823b897bb82e3ea8ac973a7bcb1b091fe79a52eb84b337f44a2fe40e133c848966c77efcd0161044c433ae0e2040aeb4da8a7931a8a09b46a3d03c97e2e986e07628489e0b3ae824e3592f349835748e585774dc78ff31425862702a9ddc773517e6935d76644c1ada7082bdc73c787203c69b44fa61dcd4e697b1e0b15f1d5e0d4ff2bb98c60be5931fe77799b3a59e7982c71df1ea283)
(pk 8 30 0xfcaf2b8ae665257dac4a5459925c5f57d359ca334e106abcfdeb13696090e77c253acf89a63b66e202f958a079ee57bb8ff099466c4e0aba6e85c09ea4de4a8a77b3cd44bdcda7e43528b89c0f05c21bff7ad344de5560c2098a366cd59f1f82eef3bfcaada66981bccbee97505c263955b89feaf13b27ae4d04bdf0b64d14c163951097bd3ca70d22c8967ff49303c4a7d241204eb06bd257f999f36b9d3545d2475972788bc51388d8059a97d5ae988b27994218813add713f13b213fefd4ea05ab559ccf052ebcb1d3a0c054df9a6936723ac6a8a4f4eb5cd37dc0b7e8d5d50e26e6bbd8e279eee7d309658ee34ddc9721c132e8fa4f4eb3e4b995fb1f853555b1d938f)))
(br 186
(pk 8 29 0xd4a3f775732c86a6b023d1ba6c18be37e46a5d0d4163d10aee626272f9ff64cc37337d1b38d930d7dcf39788dafc4e510d471bf4a41b7682144d37468f52f1bb982a6f8ba9ac6ca78dbfa712299cfd714b9379f3cd15de77e4877e7c4e39797ddcef59ba97314bf25c6b8829c6db217eb24bbcb1e8370d2f068f335396241b2f6fc9487ef31dcf87eda5d1dd9e06cbcbfc7326ac1a97f906f133e0a5f92e3fc6ff41a8e67d7c77571bb6d8dc133344a71ddfb9f77dde47089be77a2365b668be17e9945331b6a4f1b81e348e979e688e4f2c7a27130bf1317d4669373e414b8f4c9febcc1b286c6c4e6b37e4484c59571c8e2266aa2e140f2e9265f9999a5f138fca249974b2637757e9817e9bb51ae7c26736c95ea20622e35b75d56b42c81)
(pk 9 28 0x5177cbcf70d097bb86a7b1c77a251f2b59b553ed3ec91e9fa4472a7d4f1713f2e36a1a37113bdb4ffa9d3c0e140f0e6354d69f05d3f89ba37c512f4f73f526cda44af35e5e2732c129ac754c4ec3e257afc579aec313d3945058e43bb204a8b1e65e0c74e1a364bc229ea25f81d8f6c5789f45280a6a3963bc88ad9661a8299e4f731fe0dee1c8c3c5cf760592d72789d1f75cbb9c04e45b53b2c765d86c503d931f1c98dbabf23662ebed908fabdcdd7413cf17f4457cbedba88b35cd60bfc73fe49e984de56c07ce5f1c844242ea287b8897f1f0351465b5ece01ddc5fa5e440c23c4979c91f9ae712ecf23f9213c78c5a26d25313d4e1b51cbe44095789f6d8f739df66b1cd8b839782ea29459b3f7012bf2fbd6a717e5ea2ba89c09c905d5613790279fbc1b49c1c27032211186446ee763a98da7d7292877ef113ca5e375dc4913040c7783ee80f271eddb5f72c8dc4ef267b248e2bc1dde43b453192f49a7ce9e13bbde7b74dae943a46c0f53aa6e751556f39f0bfd313f9d4ec3714b99f0324c451290d2f54ce76d53cdfdf3))))
(br 106
(br 119
(pk 7 25 0x13a2fc5fce9d6fb83e59bbc8ace7ac437edd2698e5de1abb6e9947d098c40f05cbdaa22f34e9669b2a77e7e9c3fb37c26fbad6d34ee3c3eaa7a4bf4b0c597869b41f665196b549d9b06febc9c64a4bf9dbc62f4bcd27dd43972cda03d2613bdcf35a12ff6f32f192ee469b112596ad88dc45d456982cc7afdb7)
(br 222
(pk 5 11 0xf72e9dc8e317783e5a2377a506afb9ce32f)
(pk 9 25 0x7905ad65511ceb436392d367584eab8579779692d8e23e080bd0c824e1cd6cbc4be9d311e086e7d4478e78e602c8acc0582e4bad44f38cbc941768659becba4eb6f93a0ffec598b34ead89bcdf57748149d974bc25e0be2bf3cc6e796cbb6a4f4bdf7ea237fbc7845c23675ad0457d3515b7389fb12917387c991b31f539d4ff708d3f6dd7b8ff5f8dba61ece8f36dc0f91699558f2593cdf23e5e37f241f7154954eb63ff637086d0c5fa36514b27a748f79625e446d257795fe6257adbec108b5ddf1b9e6d923cdf6eb19e62648e192f7907c4736c13cd2ba49c0691279c61f757161fdc390dbd021a8aaab593cef85b1e4bcc0e9ad64f77da29b7ea29c70c3e2b8ffa7f3350cc6599b5ceb59d979a506a4f9b28a6d0d45594aa6b588a747a754af38f92f69a6d53619669d3fd7e6997e4e25eef112f8aa37144adfbb9458f2ef7a5f8e5327517f1f4bfa42707f75184697dad45f76d58f2b9aeead53ac7ee8bbcb582e8cd969baf9a749d4f5172fd71e62191e4f096ae6fbfcaa6f35c1f5acb596cdbaff7ad52e26bba47af3753cc7df5c9e8d8f08f7fa097e7648db6ac781f3727b54e66bd9c7798eabc2bd6b3a096926f3a602c7fa32713)))
(br 181
(pk 7 23 0x36488cbdcb53993fb1acfdf101d1168865b36e4b82bdc97abc220f1c65e966f8962638910908a38124a228c511175f307dceda0882427d6c2607bacbc682586b96c99fa3725f792a9e5e079191c260b06e38854b53fcca8d36718d258c52f75798ca0b1811ac9a5a9c631119104b15d496df2f7a592478202929b2e2a751230f9fb1a719fb6d099be096f)
(br 153
(pk 0 0 0x0)
(br 186
(br 119
(pk 6 15 0x4b4bc6fe3ca9b6777573efc72fdb24dfa8835c5299b32a7d4f59c9471d4e43b6e055a333466821a6965e7de0513)
(br 133
(pk 7 21 0x25baa3239b725a6c684c871888f1c72f4c2d6fd175ac60518c4966dd6bef389131e6dd0ea8b926c563b540f11fa9ba59a3e60991a593541edcf664626d97e1946a636f4e231761d38dfa11d6f9ea96e932c3573f4ae6ffcf63f3822b5baaa64b07c1)
(br 77
(pk 7 20 0x15e1426368150b18cbd4e0dd5f349a26c7a2f58170d7b2f516ebaa75931128f0814ddedd7a4f09aa634c74d61af419a631f128f08684d3529bf5d12f028c4dce372dba23bd54c0f11fec375d099c81f46b74b56c933baf74e0899c9)
(pk 9 32 0x18e6df4d041f539ff38b98f34bc8c93416fd8e9b5ac8b2cca551ff0b8aa39e63d662afec7fc1f9d119669d07e1623a2885abb89603c8d6999f8cc75263bf98dfa4d3a0f999ca64a775796b11a4dcf34fb8f44749d4e8934198a46f326457392e947e3033692644075279a8a38526d61b0e0f8198c6e9af6e8cdf116d5ba71b9d93de2d324ddfb4d619b5edc0c725772ca20654f327f9953a62250df6ef16490e37a27dc6b47ea08d2d16a198c9300fa2af5481846997c7341f4e88cddfa4def03fba1bf39df93a72a4e595c72a981e49de983a60ea328b1d4d6f88935cb3641f36bc21cb3661cfeb242872230334e6d17521e0e3626c312ebbdedc140f515e622a28ce370a3ec9c6ce6dab753c4991b4c9657932e7255171456b32d35ac95cea92d9cbbcd93d92d6db8ff6f96d1d6a235ad27c723154b9deb3fd99778334e672d6d3825af1e261520a27c56c7ac721d6b0b56dfedb8dc453a4f396fd3bb1e465b24c7e7760ea9492816e8df4dfb15d54d3825b363cc6a265932d36e93cd6a28d))))
(pk 9 31 0x3c4635bbcbc6e7191cf31361c79cbece2bd1d3fe4bd54136cb744f0946b2cb31e848c946c723af4e6ef0d274279c8f94e1bf9bee4a5597e9f07a7746723b893479f069bc6fd1bba5c2bc682472a2476d14fd72309f0d086550697bfc6edc83a593688f93251e94591d35d8ec39ec9be33c68ee124382ec7966799bb753a4bf2fc47381e09475a81246dd3b994ebaaa8a0b90ecb897a6a31a3ce5e6d74e3cf325d12cf8ddba1323db0947e27caf7791c7db246e5167fd876e824a2e5d374f88d440f4d391878fa9dc4f68b9d732c97af5b763bcc21b1ea28dbacc65ce828157ac704c6bccaf0328a8c6ba5fd763ed94eb639855e9bd530d371cc8d8f1bf25342623dd41fb8db86e3465cbc243e0d23e6f332dbf481f8204cd03e6233e1fe203d1f469b03626f4948e446dc73d137cd723824ff9a515789e724a73b0c88973e516f14e1f37d86cfba4de224a94c6e787c8ea762e4a3581e6f73b68139325e23c49712ea767cae0607b89b4948e6fb2634e31fd5))))))))))
(br 114
(br 186
(br 102
(br 124
(pk 8 23 0x3f5936fa0a6c7db2d90275d02b38d94ceca9782f3561fc835cc837632f8f5be73ff73a0a437296aece6c7b2cbb1aa6bc894344e2235a9aa4b7ce46c9e997abe43a69f91aa2446931ffa99e795a15658eebe55dd9d5cebb4b98f83922d623e5928fea8dfad7e4b66ca07b6abb5597d21926e11edcd04453485664d210bd8f2addd1e25a8fe1e5912b525a773ad393224f85371ed349)
(br 92
(pk 7 22 0x26c2f08bd6aedfea92e2397b3e65e1624c4434e59ccdd13e56c4d326f92a7991f08774ac6dfdde464bbcd341a2f53f921c159792f466ce9bb7170810bd1effc4b90b26b6a4babbf92f223ff7956ee4a3fe7d6634d53e51202271d91198bd4ddf07c6e07931678f2f89da191e97bd8ea376aab944bef6da94f2f3b557debb13e492f6492fea9aef51110bda6bf)
(br 101
(pk 7 19 0x4bbcc72551ffbdca5b547d56f5b4d0b0ec8ae029ae159bff6a9e59ca552f220d4022ab3686c9238e788c68366c9ec3fcd1fc0139d58fdd457e76a9d66acc57d32a9365e6e1660167d56d56d5d4885ea764a5)
(pk 9 27 0xf3598ef6d21de7358f5995479c3e5ecf92e6e63cff926fcc7acdceea47b246af3ca854fe7587aa68c1ed24871e3505337c970aa33641b41d08cf6f3c62e177b1cc7cd3b935db4592b367c047546858c97dcee7f4bdd71ebb136ee1e7fc43dfd8fef31e9737c388c4490a8a6969fe1e4b9b9ec68497fda8f607a5e21c977d8e4b91feb15cf6ef410dc690bcd9263c1f006168d9f2feac2ad0f5f033fb9c879c8d91a3ed664b95692eaf5e4c249b98d81c3dda1af364ea9d48c5e6a9eb46945a4ac701d64cf2c1f11fe6d02da92e3703fff8fd12d51e4ca1635470f3999454921566ffac7254a1b4f8fb64d8d8f5aaf34bc1fc7acc01230048ea449f5b84c795054052624bf9e72f4d003e6bf0ab990f03a55ed7431288f79a363d64c93139f2cf3d511b28dd8eda9cfb42cd1e8ff52a913cc8c11239f92994cf5e9dce615a920a125d76cb0050e63c97c70ae5c97e4ddf0a8bcfeab7564b566c2a16bab1bb0e3f63ec3c3ccbd0c47f43ed416adf55025ade697b0e3d796daa164492c921c1b36593d3))))
(br 127
(br 118
(pk 6 17 0x2a96bf994b31bb0e37f6d262a3f411cb9ccf088099632c2ab31ec2b546a1799eb655c7803eb)
(pk 9 32 0x2a279246888677797c8e0b8c53a97ad95d34b4a892feea4d44b7e57639dc2a9c4e124a8bf1e23cfea75bab0d4df878b6665a75e639df85e5f7f8b92a205be93cdf6048f110bd0f054ead9faff21f8e5506d56eaca15d24c7bfb1b1a9ee4f43cffc743fd0f2397c72ea6b64c44b949e725e3bbef72ea49a21ccd43280f838f2a32bf84a7ee1af983ff7e6a4086bff98fefb1fe178b4abadb3cc7faa702ab26de78f75249113ce67960dbaa16a2a73ec01216a4407d9c17ad77d8ffb690cee32aae361fd56115ae61cf1f7733ecf960289c2f1fb9e185596efb64ca8149c742d412a7fa1eab0bce4155581eeac746f8f2dbfeb53bc7f95799f7a2490bf9c3e511dc8f8d58fdfbb2471d9cedcc79b28d84e9791b859bf372482acb31f6cbe353fff48a6c7e3a0f50f62f1f61f98fd9798f3bdb4eb298af3397b0ab1caa1432095dfc6e1678f2a4b6defd8e8c32a72050b837c788b2ee133c045701e97cce3962e00bfad96d5956636fe7732d522a6fe2af6ff0afac2658ea2657f88a9cae51699c9e7f102cb8aea72d65dbe6782237b3aa9772f55c3c9ab38ff2a0060d58f5e615c7f38348ebb151fdec0fcbcc63917a3))
(br 117
(br 105
(pk 7 19 0x297caae40fdc83eff21d8f315edfc7fa640acb7acc1d9b394a49074c23f51957cd318f38942e14321cf665c3c2ad323cf315227b24baf68935b3769325f7ac2b6ce724f4ccb1fee4b6f63621bec7f53d9325f155c8df65a09c228605ce759f6cdf607fc7acd1f410ab91668743dce82d417088d8b4c43a4fd916cc28c54a58f1161dced526417132a38e97d253d8e7d0d2fd3f269be33f)
(pk 9 28 0x24e1964b48e636be64cbe5437a237c8cefb64911a9b1e050ff91c6eeed32fa623473cbd97c77878ff7651b93c80ff57f17976178a2fe7a953c9ce6765118d3b660aa2beed0bcff048fea88fbf91f17f7c5a3124deb33cfc28919660f97f1bb68948663704ee357c851530583870a9feec03e091f7fbd96fb489878bb7f179243c9ab9bbed6c8f91b23cd64a6362ab3a331b6796b824ebbbb7a9e5360ba756c8724cff21eb455da67af4fc3be365af58f772b6bb31bea5b11bb7abf8ae592493246c79eca27eda1fed39d3f8cbfb2f5b1e545ba27b1785b445a556c92bb4719c7f1fe348e5f3b9efbfbf16ad8ab557619cc7f577cbf9f0f28eef8d42c4492ef2fa4a06a1b628dc3d4687aa63473ea4a59539c685925de230a4368bf98718ef97099e5ac24f99c5b47da5f0fe6b5ebf50b76bd64f24805a6c7bb8fbd132c446a96a59b1e4a5f34c449306e4ed1b8968aede6ef2f846d44d62df6fbf523892a273b9da2c315e8f6e3492fe3fc9f04cb53bbc82be53af564b29a2ed2a164b7ce7f9c11955dbbc470f99c2bda43d29fe227744912be2fa647f81f6c5b9f39))
(br 167
(br 82
(pk 8 22 0x1be2a68c547e23ebedc7fa5cea3388d2f8f98f3d02bca393bc254c7fa6bb7ac4bb0e39153c9f97ee5440271a94f967cfe13e5f23e8e792a61eeddf30fa85586338f78d9bf1ede622d34bfc99ec6d4ec7dc912b960576512aea738b89552e52f8fca9770ae3662e9767de627e71fe614865f30e9723deb6d4f32f1dc474bdc96d2f3b9534bbd8b431dc3f2795ab97acc75df0efe3ae1c77b925ef62a55fb275c6f24c748619ddf2f8fd76118fa75cec39b2b90dfe77f2e4ffd325f9f3dc3c4f43c8e0133c7e553bb25d587ed)
(pk 9 28 0x59ab0531ec2358c28cb3b248c9c37ead92e664e1de45447d446f623cbf3f0bf8ff7c49849a9ab25c15123fdd88fa8672f4a9ab33c14cb77c7f864bd7654abc9df834ee5bf25fdb89c8dc27f7f8c75ec2a7b5d97d27ccb63ba9577ec5c289705a73d6774d9842f6ab753a91afc7737151ee5e273fa5ae4956ea2a4bae584420a3bbd8420abf30e3aa23e8f6976fcc32a2673e3b90e2ef592914ec3ce253fc1bbfbd91dce426102e7c61c6c0b448f9fe4423e046ef58a90b1b3d8fcc0d19798da5e7b4b8c2cb966732780e9fea24ba3f4e126c297aaf24c0bb89fcdb1dcf3bf1faf59f6395299c542bd667d7e723bf68f60f92697867c5d76f5a777e3be4985520a11c3954dfaac142eed21cdfe9924df39c9cab392672376f51d4e4fe8fe3cdf9be11d3738be7f35b1e2fbd89dda5568739792b1b11ad56a1de274c5af62d3f17e7bcf8f744373df68e7cf0f))
(br 172
(pk 9 24 0xfb269db1f92e6590b1b3986f8707e556a24d361f1cc08fc50c23cab298f2da98764dd7c5f9297d5302ad7b761c54938e87fbccbe6596e9f7c72926fcbcb132a8103c938f4b5568b0f2fce2993d871cd502c7e04f3c74c084bcae04e46eb43777d8a69bca6fcd8743c9f122de0594f35d9a87c0e787c1c9fabf00aecbfe6a2c6ddfd34b561c54b9c53ec63ea7a953b704aaa65a3f2ae88d4c77ca24a38e65db325099c35f01e4ac3271970f2ec4187adb4d9361deb63d9642ca9c85f5131a4325c4eb4670af50bd17ef7b62ff3e3715ab3ce39367e2fea631b0c9ccf9a9e52e15891febe2fc2b6fa82a724b90a435a3689e1f5230e0bffe0559b1c87aa90f4c96bd0215d3027e1f2ffb26fd867e95328670de1e5f9eb5f09dff1b463c86e87568b48f07aec338ffea5f46718049216aad1bbe491390b3ffa23879fb7207f94f398f0950b102daadad79b1e6a43d5cb64e43fabe321e9333ee76fcee0a42c3e984b0f6d4aa345926c799e42f8c4ed34138c55fc2a92053d2fc2fdff0cca01ed)
(br 177
(br 118
(pk 5 16 0xbcbe147e6781e55c31575738dc8feab0e65248050f)
(br 92
(pk 8 27 0x172a2e7289ce47d87e48ff50797cf24e03cc654f2f78d98f06cf4f2ea1430ffe47bbe0a599f605a63f949b57a2707c7cbf8db73cb93d2fcddd58a6cb5576efa6d12bd7ac54ae3f6048caa5f55b1cb2dcfc3b6619fdf83c65771f623ea2a375c981f2233672ed507cb31ee4b9cb30b546e5fffe6a83e0169f38c2978dc8ddf2fd864e193adf65f7b1fc07d5e9bfc09f07b7e42c333fce2aef912b44f2d41b387a6ff86e47f026c9ef3b7a9315d4ee462a3773964ff62e4d8a89c8d307a898bb185247f1425f028747e5a5f4730c0fbfc4ea25fe3a79358c30dbd8f6c9a5e5f11c6f568c03d2ea20f89ca8a9bf9cde50e8d4c22731f8effc6b6a83e5f0a1ff37394c813efe6198e7ef2970ade936223270fd322eea429537b1c9b4e7a22f)
(pk 8 24 0x3023db9dfe6167cd576cb87ba68c613756a736a87f9ec8e3edaa6a408f67370996205aa3759954870e36cfdc1a7e7026afbcbc7391aceab2a9ef7fbe9ce125ffca088e6cf6979260b8f25e699553a73dfb54177fe46cc3c11f6c7b9dbe37c9791c59bb308eeae63adf05d18d97339f1e8f39cf26a39d1fa6439beb99cefe87897e9d6a11bfd8e850c6e97b3e732bb7c43dfec75b230e3c2af643c46da63fd5a1ed0dfe30cce59f6a3fcddf64e659dec309a9cd9623d811430d5546111f8ee3c417f9edb31f30ee7249f7fa44932410780fa23d67d533d9c64a4739)))
(pk 8 23 0x326e70f651dbe82f6cea544a6d6f9ee3fc9c9ed33fa5e07932d3c6d3a6591fb64f1392fab7685e4bd1f02e04a9bf47a225bb1a077ec9a1e277e82e826e1bf35878a8f73a0bb1e54f9af88ff528e1ce7c997d0f30ef62aa7a6705c87cefd91e6c3bfca29e2a155f276434ce63d6637ffc63e8b7e7563da64764f9cdfbd9d6a4e7bb0aaf9924ec211f121a95264598f73e7963d4a59654facb6649d592f44aa64a99dce478791299c2e44bb8b35bed25e2f39)))))))
(br 198
(br 165
(br 151
(pk 8 23 0x42d2fd3f93309febd05464f39838d5a9a49c6b9288490b13d1db317c0972d3e638562e6baac7d81fe62d0663aa46dc255606b60793db412d4c1c0dec9a3f4115db7009cd56558312f6dcff15eec0d05444f86146c63d8ae8c68bb6d71905e6e7ae2486254d1b97afd45d8524b0c0c0f739471461a34f167a80c14c44bf9d73cbd718496bbd8627bf3c5ad3e2387973ce33d81fca632a7962e064abb64d27c92ab03d357a825aed33)
(br 136
(pk 8 25 0x6de56de0d48c58e0a36f45812a73e32e432a4dbc48dbb1cee0ac0ab8db98154fcbcbea9a64073d1b4357e7b02a50a88cdfb432c1e16243a969a7443b5c5f4c9bef2909ec52fd49b8be9437ed11aa41cc73152c2c41a911f6e043554e7c377b5a116fd0053c6a32d29ae99c0e7b42f0e1127457466dcc3225fd4bb547a8db9fed5039293d870ff46cb2f98f4967d44bf6c88770e2d2324fb4c3a259f1695486735d9a9ddc203d325f82945dbd668c67b618895c7db3e896aba82f48891b7960bae03e5e27bbad98da62a3c7017c50a0d36bd89299510dbb2e6953ce4bd7e75fa489265d2f5b15283)
(pk 9 25 0x4bf2464f7f48889b2d4d2212048d1cf84c96133e10ce76dd73aeae66d0cdbd566797f953533434f025a76c227aecc898998f5debd3adca119b517eb9d4b6899f54985b708825a676403e3ed33b235fa79664a79edeecc9463dc399f36ec354d87b585b8aee4bc665a6116e1c9f339363307560cde598623e92d3cd49a1fac09ad58f6a9259fea55b02ad5fe74e9846eb57d73ae740e6593226fa953b6094cebb7ac25a972838455cbe5b3b8897cfca9ab2d833ae27aa60e08b65fb259324b7eeea9368fd04b354c0f1c07bab173e32c999b72629452827d7af337549d6ab018638f332a7e44a5c81f14e31a2792c2c2a645b5de6376336814973ef61bb2493da196653fc2924f3ce34bd8aa2e78202c15cbbd8c820bb4fe3019fed377ada6cb77e054c8936cc0b9f0446704be9b777a880fe5729267c9674e9fe9b517b70ce7e791f969e729a75eb1f6623bfc81e1b79592c582116326435ac952829b4ebbc0c365de060ba6da7527f9a8502db3c302de945cb504c3d4e698f31f07b411a26d7524bf5cef3c8ca29954d04db8ebbd1943505ce0f029666937b4e3570dc2d06632652f64b5c925936bd95)))
(br 153
(pk 9 30 0x2ac4bead87038d0a83748c5070ce3ed877febbb932606b4c515e70c51aa3e41a571d2af2e0da9bcc3295221c64a3d73e280fa59b11f6cb81de622db8372203c73f94a091a82f480f5fae4e99796967067903c124635760d2a4e019577c075f96e709e0fe9309ff0d7dbbee08fff72bb09d286f8b976e736e472f62b2e07c3288124a90deb6aa6cbf2d2754d2f155caef242246330313f17055f0686e150ea16ef8a9565b05331971cb58e96716e3db7061af530d8546efd55e4c51066136b1df32a601dae35936189d2ff23f8be6792f6619ce368d599684335cbf28b186e905c45b9cbf6046ab32ee5ec39c62cc0488b6743716a364c21a77ff65c35d530ee474a5ebb6b968392f72b1c857c1ab938cbf74b0c6e9e3b9d723369111afa3eb965dabe6050d212a54d563d17cfcbf4bd810df9c47d20ad5a204e6eefbcf35c07f336b262adbbd9193fe9b433a8b0eb380e852b37fe71a744a47a1bbda3e619b71183b5c073501d93f301ee446ca1ba7b544a36e7f27997a5aa2779912a46a3155a8969df9c7b2a11a79ce558ac33dcbc2297bcc9e0775c6cb6ebf070f)
(br 159
(br 102
(pk 7 24 0x97aedbc954536d33ac3deb0e786924024bc4ea907748b33af0f2261f43216bb6121ecb004ae0717823d4242a7ff049130bd6572dcbeac7f2b9ed0b0392f31e4524ca0884cd80f22c7b6b92fc9325846364dd8667b0bc043dab97a126170db1874c0716600f99187db301cb6c963bbe8786bab0ef62cc8f68c788164b7e357ad3667adf50367d7a3f55)
(br 201
(pk 9 24 0xdcd9720e3fcf37bb61fe0e6a46333a616249041c9bb90962ab92a67025081ceeef25c073302616893adb179892f6147b7eab97685e2777bd63f79dd80e328344984077b3b6d8f7de55dd96fcc07b911011c623ab24bcf4c03eac657b2525caeb9c913756576292e0655bbbdb8731fc25941759da614c64aed63de642c0ef37b01aec66678bdbc0663c88477d453799ee1e2b936b64572597acee25c4524c5778d1ec1c0b0f0bc832187e7b0d63ad8051293ec6dc2ca7d1f61c62ef7ac0e7706604ae1a074a5b3fc1bdfd5325d6ddbd489d58407c2c9ec903a3df819a799e6b95c618943c0f4310e8116cd9772353432ac249763924ae015cb26447f0bcd0fa9eed8973f27419bfe1c2f4496dec9d42c99963bb0a1e147b379242f43c1c75c88cc6d75d5679a3249d7f58fceb25fa9d5ec6fc7885840e638bd7287acf1d09c34de5bea19b09d53cea8d92bee49043132369fdc9d52e4f21fd21f89f19893c277bcdc66070e3ad584806feb64a09279b405da441ae4b4ced0163c9e85976f2cb6128fff)
(br 210
(pk 8 29 0x357b749858e5c8265e4bfa9d70e3bef6e9764eb3a0d46c094900fd677659d445b0f8f2a80f0f1efff18f87fdc7bab12fab35d14cc28c7597a740e00b5c9bff3310a1e61c8fa88d32235906c89874ce0132d3a077dcec9458a2daecb9d7ff4533653cc735ccf3d69b045e5b4bcb697d5a758732cc9b919ed3352daa9720e827980cd61e2579a5e43dd6e4885fbf0d4c5dfadaed35a6179f8f76d5ded8eb3a670375c8c61331a955c32f0df2f4cf8f00997659a1a8b1ee75a044fffcea447b76824ab46fbb1e3d9a997871fc47584452f4931514cc27bc9936c73250dc8857277030715d52b92174a246a9aef8fd8e4964e98340cde075db4ccf01cc4aaab2a54ea9b1d64ffcd49364c3c490cf1cde878bf1d)
(pk 8 23 0x7b1a9bdd2c0bbc448c07d497badd976e13305e121846c6ae8a1d27953c574bbd2f1389e062960406abef8ae06933a495358151112af7eefac96c0ed89df037196c2f13bff2accd9703a254534241fe294f03dd222c27d44ee749119b3fd45943c2979b2e07053d6ec2ecc55620e284fab893c2e92abb4b73a4a4d87981892ef1eca2dd5ffe2ba1ebb85956eaf684067e3382bf4b79b5764aef37ef60713e489a0745cda67b3e13ffeef0a432db754203c0dbf4103888efa667b5c6d039f9bf039a80f6cc070b92f757feef1ac7b93149e612a56c6e7e2aefa8ceed3aa8b2f5d4a3bf248fc358e2f0ffd56dd91bf46b630b5c66c993cda1b9708dfe0e01e8ba5de59558fcdb4e36c3c3a594450f10f519c7e1ac9273a85fe60ceef24bd8ea33926e4fb))))
(br 177
(br 183
(pk 8 31 0x1e674fe7f936a6a2f8daa0f539563c573ec09ab36e1565857d5b64a6ab08f6e6f35dff9fe9e8f91318de04f530e28ff157186b15bb7083fcc20f31b15fa8cbe359ff6a8360203c9c138d5fecfb1ea263b92af26151c6c32e79549718eac0655bc06ab0176929049c75dc8575545766e0d53cff30cab94c6c52f8dc824ebb5c838c79a8dd05443de906c75dfe8ca26acd138d57294736b8be0e1ba88d65501d1ab266b8368f91f6588ba48c7adbc3c5cf25c0ea22709c893d4a455862d9cf089a8fffb73185e4d1487fa1d5598c7a61463fe1eb90790f35845b7d30a9edd1824d75cb544ee1319293d93cb99306c053076b88972c2878c20790f6ba349)
(br 102
(pk 8 28 0x151b42a8a4a92fc9ba58704a3009bc09270470f3fe2ae1accc395150c9cc9dd8470f2f8265e2304adbf58f13a5ede2cfff176f3643dd719b0faa00839b9931a9f61e9af9700f0f64c5e35d569797daa718241e024557665979e4dddec777d4effc470f76b2fd46ba5fa603c22d8ed103cbc074d90dd192f1cf0dfc95c0225729b5e74306df191b63bff0048c0eb377e1ecb8bb7c984f6c12cb1aeb66fa025721f937b3263671e65639ed56205aa09492d990ef93d85e3589dffb9449bb61355d5d747d935d83663d25a661dd747e1e9791)
(br 201
(br 48
(pk 6 17 0x2ad0f225f0883c9e2780564229203d190f27a501e4e13b084f72231784fdf1ff05292c61a9acc98c2c9db7b)
(pk 9 27 0x1563aec6e8d6cebd4ae4df5cc35ad4e9d365cf603979a67b5b0a65590265c66549555848ff179d623318bdabc51ac277375da67b18d8a9d2a379b86f219d61eb902f837663af98a0ad4307db32098c9730e84cf3b96cfc80dfcb678eef65cc27b5c85f8f09caac782528ff104a836392e41425b33ccc82153a4125c85549d5dbbf29a18b36866fda1bf7c43d19ec07872c95407938aa9eb9251b817bc7b611ff1aef6c6231f65f48671a1ebb5c929d66a0ae04beb93dcbc554101c3cb66a42610abd9df947ff7c1cb64bc8d5455eb805561cf309ed722a839d62465bfc970bc55bfd0f086b9766b61702e2357253de5c5e8fcc6a5272d8e8243ea554977aceef237c4accea3fd2f2abb5c85e7b2ccd40643bc9527f9b05c9bab0bc078d9e72e90da6c71bd2eb73a03dedda6a9bbe4a36edf1b1adde2a4c99e90d7677410bd1334ea25aa32a54cdd8a03cf46283ff2c0ddff26e5e553227bd92f1bd18bcc09ac37b93f2eec7b7b977d64ef5f05e2a82b91fa5ed99d4f617f6efc270778f8f5fc678a13e3f12a798a9715d8a2f31413d225f8a8c1ab64a8f6223724a5ef3d2d455532fb8c59628ffa78a9188c189cbfde3bbbd532105bb77f1d))
(br 210
(pk 9 29 0x5c8596a136c4e54083c198575aee5e5ce8159ccb01ec29d64cf3d7008979bb7a1e19adffeed12fc0e98d74bd0f7fe8c92302e6759256715e5e43d19374c46ea14dfe2edcff9b4b9e4ae930bbea985ecd88f53a0d8d7493a49e613ec4bd1c3c3d6c8b9ee9199c63ff2f0cd3cdc1c7565233be4955b0b0ec993f2e0376c9e9d30996330816b81b0713caf8f037723f7b00f1ec3a5eea2e7e0495df3abfe44ea071d4240907993c79be5e3ecfbffed33a8d77b0d80eb7970d5fe4bd8aea9431f607b2f810abd72e71e0759d872e41b353fe06c6eff31e979afa64bdd46b813af69d514c94f2c241ec53079163db1e10dda3ece60165c39e074e9970f1c66bbee4ad93a9ae87b266cbeec0a361b2d730a5e923fdd49e078a854c3b2b68fb7ac92594bc88308beacf582457e94ef53192f878fb7fecba3df8ea061adfd450ebbede5570873ea610a379d428bdda55e995637f5f20a6e41175984075d26be4c1bb261791bd354ddf03753ac298224e2a03af6e65fa9ef1e37ba5eddd42430e4eec093148b63c444e7a5db1e3d258787582b9b4c6eed04ba58f0d8f606c258f490ecf523a4a6b81d971bb64c5151ba5e8f1d)
(pk 8 27 0xad74e7b7d3181e1edae9222c4e8a65b37f8d4cb8f5b23ec9e414613af8bec2ef8547a353feec4f1a976eb6bb2e79c6c79284b545f978f5cbc2b8fc0854dc00b51fc8d7750235f52edc7d87fb4c7a979163d93364aa10cea2a8dda4e8aa2424874f0546c5e59815d9b26b84fc0a31f63755cce55b082a978253d96cb8357593dec32cff64decffb02337dc9e3ecd9193068da6e12fb55df11dd822d973298c14d815da363c242a6e0f87018e5f8b929ff31587a2d932cc4e90d040f07754d1fd5319e0c7b0483987f58d9ef02717350dd967dd24073ec46e47b1d17be9b2d51a88cfb3a2e6d72015adc2ef9ccde062d7b07751b8cb230f)))))
(br 183
(br 136
(pk 8 24 0x7908e7c44e6fcb2fcbde4467a7724846750e9b4ebe64381d6b0d05d22cc8c7a7765c6311166ff2f1928cde0e49150aafb6e09564be18a1d3f6de897641b9067371531d97a74bb5a491fccf75c88471c5383bb8873bd1060fa36e8e0a11d7ee6dcead706dfa858042a4e7f0a35d802be1acbe6e4bc97973536197339ea776f574807db801351baed288d245cce78c46e444a6af52ff986efb8f54e4654cff44ebe653f4863fa490048c3a0672afd35cbe887a5042ade3f79e4e831fc8b7e1a9652b2ff1cd)
(br 151
(pk 8 29 0x26854b22afe90c35b6e67af4c2877aaad86ded312f7f492897ddcf0d497337684697bcc2930924614bd3a4f2e789f36f519a16c3079e61ef524848927f831bc540f0361bcc0419f2661b187f9a9d278cd56bd4163bc8fc6f11cd198d602ea14f48e9f249009389a923d7998cc2b6271abcf74f084f1570aa47e4b9b7aa435589de7a8bccc6c7b93cd283d4935ccb31a5e2764c492a6f69bf49586f3bb)
(br 161
(pk 7 26 0x2d11d4d72903ea461ae1f1b2b833cbdbda621c92a565930c57c0d78d965e78cdf97ca487586f6f87079e5966195dd603e5a85f6c8677b7649c6ebda37938ae0676cd4917cff791ab534913a5f04138d5fd927fb29818fc7fcd70b7e823725eec82079bc6a336312f6f4103cb227268ceed23a23f9d62be4bc926f4bd64bbcde0cee3a7)
(br 118
(pk 1 0 0x43)
(br 116
(pk 6 21 0x2297834d53bfde63fd7d45973afd4ebacdf1997011fca335caf36398fc986949a4b55954c0fbc9bc203ca9f8d049cd313c860d7bc0f0e79c91f7a749)
(br 106
(pk 8 19 0x168d536fd5249461cabd4aea76f08b18dfd235d2f3fcf437f4964bf931bc045a23a63fcde3fe5e3d4f1d6a779a5ee9618cc6e6f0789224f590c6f24830ff35c6df0fd4eb2f93c94c7921fcb5bda611f210c85dd9529237f786649e11d2deef11010cc18de9d0901aee9c332dc913bd23124a5e07d9939d26f754601227f9d39253a50334e6fb3a473ccff797ccfd13a4dfd99a69ead4429792a5aa3eef2f81e6d2351091991f75db)
(pk 8 26 0x33773d65b372bbb7e18de61e69852f5a2d96a27ea8576f4276256b6cd27caa74f5dfe3795c8285c3523795d93f19edc52326d998767dbc75dda0a6ac9774e09c25c275709a919d724aec701e6f4a8237929980f027aad3a8c7d2dfe365a8d5c4484291cb593ffef7620967dfd04826636f8fedc7f63734fe5a3d798de8c377fbbc6611090d4dbe489ce5304c2e1ea65d4c97888a9e3663f48fcb2e1eae52532e8803d9264f7f57f1d3ede8b29f30eca4c6e596a03c43920125378de9fc84f64992da1874f36bf8fe844eefba46edfd402148ff143f111084e4c0495c8cc7b6ef30ccc7f9a921d4fd4cb3ac0d243ec9e23a6778ff3ce481a68c2c979aeceb37ab8f3474e16fb71827a9d70ec993f2e5f)))))))
(br 102
(pk 8 25 0x55a713b957a553fb1cff8fc474a2de0c3583c7ee3f54dc07464e3a1fd544fdec38ccc7b08ab7aa7ea13e9924b589dca3ab7b85547e4a22c7f223fd45e2d1678fab31e5ed5857bce8bf217a673d80f35c2ca70ffd7eefd64d52c703d7af233465d993de13af84fd253ea84f8af21795dcbe62cd8e75271f82fb5873c87ea8197c5499c1cbb20459913d90b358b59eed9b2c5ae1e7f03de5aa7be50becb55350bb727649197caa13f50909c064af3d938a629154fb0c27bb124a977de7b63)
(br 75
(pk 9 21 0x2e4eb6532e7c8bf0f7ad5223179452197fa4f39f3d93cc60cefeafb98a6e75bccc946038785e6f13c991b97d628fd52f59299c6f3ca88832a88bbcc2a9f2e79d65f4c6c9aa4e35bc09814a2aac9d4de064c9d45e71aa4b24a23771f054f66a87b1e39f51b86ad755968deeb18f07be8cb2095090126ab943c6ff70aa1e44eac798cff279842a0e5555b4d186a062a595d8fcbe3f96bc8fed98cb90deb251167e6e1cb3a6c2fbdfd44b5462ac0e289bef0482a0989d22f0241e7574ac8b9e2b7677a5056ed7c75078a97d042f319d2820c95769b1fc9f1d25f15b67346f4b9df0d258ac96189254f3e1e510785e1afa4b23b8ab78dfcca4554a77a5cea43d55a609461bd56ec2aef5d91b19812fbbceb74aecbb704bd6f35c976d7226388e7ca90bcebab1650f28832d24bcd926303d7618eb7b8d47147b4a37f48fe2317b1e82c39a1467)
(br 57
(pk 9 30 0xc0ad9ac94448c42aac73fd7217921cd55854186b758de4e0d51e4c92091ec1254bf996a70bda6140387aa7d7a6993935fdd217824d5f228849e74f8531e9203b9155e573de6131e06f60e0ef8a292faf58e8b1497d38ca82be7dd8fca23f0a4f78e62bcfe90cc4c852149cf5de96702d3e4675b26c91ebee227b3168925c27197d1deab2d427bb32c990bc6b04956179c6144f591bef4ea3fe919c35793fec9a1e495c9c67524f488d8a592a79e44790535ef05ec275165fc2f036f1d6c7bd96ccc6cc42f6e7cd3d63f05f34b37a94ca2c0a58f86070e4ca5aaa47f214dbb1f824938a138240ceebb5948fc5519fbc7bc7033f7af9de94c71fd57a4ea6f152c89c8a6f65f25bd31e4f7180d762f2ed8ad327929ed0f5c9de6b1bba41262f09e692558aa1e142fe5c3)
(pk 9 23 0x14c0f79960577849df7642493ac612dbd9fe65bc85e6604ab9dead17f72ed64016aef1537965f75dba916227504aac0f43d19d2879edd5edc0f378a9815b393e4607aed37d4c78483309699ceac2a2f01ee343c28ee19e392418140a664990c3b3d5d99250f0bcf62a7afbcee9b7f192150f5f3abbcde559bae50f0bcf601f79524976b923cb86067d42924ca7fbcb2dcf1fe0cbf345928a103cbe879ed2a9c0ccaaf964944e5dbba5d43323ab5123e5b21c7bf445565743da6fe19b1e2f5c8aad318f7d1035a82763ccd449901d2b84f8dd0b257b1bc4392c098c7f8313aac8c2aabde02ba6ac73ea9af585eef1ff25721204a48ce19857bd52f25cbbc4ec981ea90bc24ef5ca435d954cf410495c0f7ac182fe931faa51879e784ffdad5e6460792856a7dde276189e66095eaf8b96bbcd2435d7d6c4a666f7b07)))))))))
(br 180
(br 166
(br 169
(pk 7 21 0x2b5295d897d0cf0da7c99138168a9c33078c933470ccdbbdc337f8b22a4703d870f5c8d71ae56b55e8340c2462e469ea713fd627763de00f4e46d71ebef35d7d378dae53038670780f271660b866e327d697)
(br 176
(pk 9 37 0x11608b1c6f2458d5ee29e8525f4554475b17be3e0683f2e62e75b5c4ec90d719d6454dbad1647ccc32e2cd01e1211e439536c8b3b8ccb219d353d4e145ae87bb1a2e5a2781f1f13a507a33efa779b86f6fed9868244e4b8662824b27206a7a40856dbcf53b0dbe8dc660c01d0f65a93c945427db50be3ec961c87618ff8b5bfc8fdb205502c3356faa71bce78c9093af94845b146e331ca9f4f8b2796bbbc375f4daa718722d3c121c99c530d71ebfe8789d6db70b35b3d315bd92e524a3765c9e39a3cb38f2f5de3704823f1e373fde59514c2f33314e59db98f0609f8f8b5c7c977458672fa2a12e7b6c4ec91bd64d71b8b2664398bde479161feb64391e596fa45b0e094f31e7fdb73599201aba8b0c0fc38525f410d3cc7a555ad9469c720a4da5461c8b593a2c5427ddebd7297d6192a9dddb8de9770bd7523ae2bedc666d54f9ae2b97e27dd169cf69f47c97708bc3584a3)
(pk 9 25 0x4605471f8432b9cb0d2adbc4737b170d1786efe51e102f78c6546dca2e8e1e01e1b8f37ed57237a8b98f0f21fddb8297eb96b8471f96aaccf46ff05292238e5ca403448dd866d1398de78cbef1cc2c7f53f6615179050b71851185e3485bbc4e43922d8b53b728966698c351a9c1a0f38ca229238dce6c7b6a6bb94850227f2239922d2cdd70b7d91f1b6fc91ee13275653cd46649b89dde0745c9a06bf0353346a7119ae46bf0d0a1b7e178bfa231a3c7cdfed4469ecb8659b3f9ac06338dc4e0d5103390783d6395be51e4c331508cabf98f820d420d153931eee1199f9068c4ae3d3bb7e07564b5239aa70ab8c29e414039a9998ab43572792adaace2e715cceb00f8fa50dfa03a71b278f1ff3700e89513f97e0f0619d5e1c2d1ef45c8de797e47335cbd62a396ff24427730e17bd362031ae66ef6fc726d06e0e9586ab4909)))
(br 182
(br 136
(pk 9 29 0x9a628aba84f9cb0ce7c6c8e4ca9c391a1f894368ba9c1889d3745baa9c3cb6d1a06db86e470327f4977eb510e40d7c7509f1baedb4bede05e73810a8aea9f2c8fd8a6295558f74cb6ba489342bd5be95c5afae67befc275a94486b36756dda198f1ab2c739c8a8398fab06a075596a67e731e9872358e23850ccb36e6d7491f230d1c9af599e0de617f7eeb9326f373024f4a0a7381d39cec62a4df1ca9ab39fab24ea5fe9ef1fc43794491e3fcd43533e9bae8b52ccb597f1e1a969f8bfbe8219feaa1ae38ab5629f247fd4f869dd8fd4ab9b0fd35b71b71cf1c3a7a188f0ddcf8f1aa6d966d166041b324f4d45dd72a9a97ce7a90d070fe6ad3188fc34daa736e5f1b74763ab9eb2b9eb2a07061fe0732cfc85126f3ba6dd945cbeeaab0a0fd32ab63996062cd4845f9c5dbde4316428bfd2471d)
(br 151
(pk 7 23 0x30c18bfea1f81d356cb7d26dca77afc8b32d49901ee906253c31a47f0219c07a5c6dd8c94079febb16bf9964d652381b0f9c25eef4cff18f50ce0a9b1d56e36bb55ad649932060725d868589963bd2335eb78b24b952add5a63505035d8cc9e2a72559bd04990b3763d0ae11684b1cf6e34973c9fd1)
(pk 9 28 0x15465335bf6ec9bcda7cc3c5d445ba98f9bf5a5b339317ef2ed52de61c18cb4e19425de39799666f69f03116dca2ec391ebb70b4cff3bb940f9c63dd75eaacdb81e062d36f92ef224cc93eaa167a6db95fd3655d38df13ec960e8813533dbeace3f415ac2bacf1eab12e14c75b332daa8b35b605e642c712e42aec6c4332459dac7fd720ef90dec37dde6078e4ca8fdb34ddd80cee0ac309f59c931077c8ab6fc78fef3d16f5a6ea4325666fb6fca6c6653dad52bb3cb797e63c2b08359663ba6cd457ecdbebb2cebba702d58febf15d55d754bfc7f1bf926dd36a777954c6c2ace0d793e4a70564dd8157b5264facb78fe1137c872f935beee165de6ef035982810a5f9e5b755b434d84f50380ab4dba6d56bd4131f4e1ae4ad63f2125cfb8d6c5729b4c3a797d2caac0b4e53e4c9b1a4ba0bf8e72c9b72d6fa911cb255e298bb0d8a5f5e7a792e44c3aac9753a68fcaea959dfe39dfd526291778457cdabdd313428caff02d49bc4763aae055dac8144f957debd25c7e2ba884a64351ff9c72cb8129328a9fa98ba64a975ab15d1f23e4bd648febd53b797c7bf2835a7d303f595)))
(br 178
(pk 8 23 0x176e7199940a9b96b859ac1565dd81c79666d3c780ee415c37389d8a39c08deeb165e63747dce2742e2985489775633bb37a6889281efb84fce5dbac7a1514b2e35a9c42eed4fde77f981b8fe917254c6d5251ea9c0f1acdc36e4e07a9dd2ef79b2e17c3c604bf2fa0bd8f1ee903c954ef30ae5cc7bbc6ef374939970bccc1fe98136e65932e94b53f61e36ef2d8a2a558533284c88e05be14f84e2baa553adae1cf8f3305e0e427f5135d9731e49f4de5ca84315256e4c7f784cdcba54f345563d7290c88315b7c78aca19d679635e6da18b3331ba3e5a7dc43ab09)
(pk 9 22 0xb964888670381e75bb31def37f5662ec92a5dae454c6ab0bc0c4435efe72888b25df811646ffa89e55fcef61d586ab7e4c9e3cdfadafcab221ee0ea2d5a1981070a63d92cb18f2a5df56dc03ea6dd8f2af266e43c77b2eecc20301aff4b861ebb4fef3bf245f5713e689fbf0fcbe9640f13b020772738dd92a7748ce6a8bee72d18a3e63605770fa9f23fe8db998ef27a239ff5a6b9511785c83eecbed573b24ff7961bbce46fc5750dbbc8736f648438fbcf0bd7247dfe77fdfa83383698c7f569c3c1bf4ffbf553932271985e764f735f0cc35f1dc4f6f30c1e6b82ff3c2967cb21bfdc276330d2e0ce0c6f0bc7e07444f05e48792fb81b99997cf7e7324e4d6278dbefd866a9397c7268776c52205eb66fdfc0e159220ca553e6d51223353b2e99d6523703d1f0385eebe40abe79e709f3))))
(br 210
(br 166
(br 159
(pk 8 28 0xe120f6b803e2849c6f34f12f7dc2c77791c214e9dce34f0bc2b24c5faaac6f1bd8a474f7084f47c93141e64faca860686c1c09a262a3a03317ead70363d7527b63cdaf0f0849b040daec76d5d5fa6dd56c7a4829fff0d31bb2a2396fd8e4700db20b5d876811aea2c0735b904942fe82ca9d1ab7ebd030532d12b384b1c8264c0edab9dc4964b6e10838d58e35edf09926bf526cfcb78f15c3367b1c67db36ec78087e8e36e3f41086eac705178428f64d5a33148e2af249236eeeea8cd71246a6884288fdf61)
(br 155
(pk 4 8 0x3d7206dfe331e9695c1259)
(br 153
(pk 7 22 0xf2da1b02415534a8740d7f98573e425c23f0d92838371d2d01e4c1b0f01b7ff9e1fe0e9d0b64e28b635c8f072d63ac98d2a01e8a1df30b60e063f0d928126606e1ec92728929c84e4b8663c0dba52b6e0185039335c14083ba2d871fe3fc1ad16fad8e3300e19dbf2124b80784b0e46d0f63e160e41bcb1cb70eb6e539dc14dbe4a3)
(br 177
(br 182
(pk 7 21 0x7b1849fc8748dfac8f55964ae4d99d94498a079656c0e7472c71328eeacbb5c471ca4c95ea60f65d87236fcb7080747c511dae7ad53a7639ffd5ba98b95c98b591da991e074e91b61c57238e40e7e54cffd763916a54dd7474ec8cd87ab01fd40736d5c66a35375c0c178d4fd123151f87ec90f14080f2aff02814d7473fba8aa5c6301c1e776292ef3d86a774ba9244e5961)
(pk 9 29 0x15d6d70735b07331509e0ffa1981d56b6deef2a191c4e3b3e97ac4e6f762ec9bf63236cb81b3180ebdb91b7625cf2518c663963adac9ff379d95cb5c05b68f0932e5b65d8bb40bb135d3c8f2a1b0e408ffc0e5925c8f317a98fd7262e0d3c0a62ee95b17acfe14b144ee138eded48db2e5b6337e3c008503841650723c24ffa50c8d9bc075973d3172caa61ae0c1e1e172596bb85e57a7f2e5299e2765c1c075b563aac77b5dd9539b5fa3d54d8f491272643a16bad8e195dcdfaf4cf05709695d8ea2e893966575db2db2c205f2c46ece1a95036db261c1cb63b26aab73056ac0d3a7f08b2051e1b13cb6eb331d692ff16ee4ae477d923b171c81bdf9c64599e8955972fe213fabaa04765b29d08bb38eb7cb08beb96dcdfe12a3e3c4f08b63d93b60789c6a8f1c6079511ccc4f092db5c7fe5fa8f2abc7bab09d5b7))
(pk 7 23 0xf724be838528780f1761a896d928ea30166f4bf4c3999e7b502a1e71bcf61bab0ed731586944a9219b2671825e7a8ba45a926c85213e2ac36d50b12b5d8c4925b9314f3f3c1e16a64c654c126635e1edabb5d2b903c7ab20354c0743dd25962e479258ec95590f068cfffab6a336dc7554d87469a31e9f03d8463f49867af2fd6480dae594f)))))
(br 182
(br 153
(pk 6 19 0xc363b8556440d931b987da07538f58a43c6ba4c304aec94055f913266a6d30e1e1a4e0d4ae471e21f8a350554f818cd6de67230eaf970895)
(br 159
(pk 7 25 0x1151685a3d4e1107aec140c6df0e4ef6e13aedccb31e0e55e9f2b815ae63e5c1aab24bbf149b08631f7617a857166ac2b1ee12381ed86869a1486857fe4970987ae2e0dba485ee9ab088561cbb703a6bbcd765d8b95cbbc5d3216c519b12221eb76110663d8aae6b81dbc74e9f1bdaec5dffb2eea121c8d764fa99607c9)
(br 165
(pk 7 19 0x11d257617b0ea2793d753afb708f77ce1ab18c98bd6423e62adfe494a1a80e7a4756dd48e6b8dcd3e55878a415b33bbae4855faf22657d2c8fb319dc7a4af375c5c82178dfb4c71451e36e4e087e94c34c895762f139e0f34c9e2817a52bce9da2d35ffc11c30d54bfdd49a618387fda17804f424e19bc3cf32cb0c8ec5c6e22b6c9e9)
(pk 9 27 0x1ae0f5de1f569f23ab6fd0ae4dda8783cabe1f522f3872ec8af552e51f984925928b23a0765cf4c630e6bf523a070343dda61f0f1422cb125e69cfd373f51c2a157511c31baafbcc388964cb549bda6017784524d755a165ac1cc275f263048dd29871fe95a60142c1213e5932c0efd23ac3238c2d71785db08bc27ab01cd4b52ecd65dc3d123f638ae4e9e9fb0f4d7f976293eeec4992caa696a3d06c066b32c619d039578f8630e6175dfec6ddaa70a7a87ac3e118586073fed80a613fd3a0db0c6a2f472a64c89c17a48835787539cf8644e5cc3b64b73a30f52a090560b9c87bbb1c4a5670ab0a749d097095cc74730fd5976b8e720957f8522703bff2d63d9a24e19b8d184ff2a74eed2381fcc052d730f3814c3d290f3d7563cec8ae44e71ebcead6c6e2ac513d13a96b03dd5de6f05f86c5f9c85830975742dfe379112f0b2479e71f985ffb1f6c1b4e0bc246e27e9))))
(br 178
(pk 8 30 0x778cb87cd6188f3994075a6c99ae63f6a63de58366c825339aa6e10cd0ead8a3649d970c7f3acedaa3c7a4a5536fd4c54d0bc7d9e5a1e271b888ce75d215112edd4e58406e736a126f13b2f724ebf69c6a83646f9c9b3acba1e3d1bd1d3b24eed4eb7ebb4995381ba5de37358df538df35bfc46d76ab365670531eb55b51b75db55727648d9b2330bc0f8f64cf245d731e55b6e226e172d909c571e6ee703ddea72edc7dba40742ffd0dfd34eb5429f6d5976b86366e3fc886fabfa6d5aecb8cd8a17e04c78dfb4c79b731e6f0f18f354afe8dc6b4eb6a7fae4df758df00c1cb5565c85e2ae7cbb5dd26591d1e85754c3371989c076dc24680e7798b351206c76fb6a65bff28b7dcaa3315675566136e0d5177a3cab222e427aa1e049ac65a1fdabf)
(pk 8 28 0x1fff9e7ead0c159231dc9b402659648e7b9faa7239b499326393bd3d860bd23f6accc09ea7b7649650ebbe6dfa46edaaa54ecb9d905ef23c99359ce272d0523a88bc390e6e46e7f830e76d560732da675b1e6bbf5449eb962a9c2f3a93c4e633af7b142fc337eb24ade7505fd2e16491dde37ed1bd7274d58e9b6c08d467ff996754a6313e88e4d73a41c822f2acae090a0577e2e7536e8e35f257e35c6bfea1d0531b1eef81b148e46cf2d7212a9d720e4e6c8d6dab55930d6ff1bbac3c31ff4f2d8f62e3ec996046ded70f21fd4c76e5e4ff6a9111eb66109c4b0f3fc8ffa6c8247236f8a35846ec6dfb5efe65cbcb2e943319b5448f63da04eb566581df96078046817f395))))
(br 153
(pk 7 30 0xca2dbb6afd1ac549e272acdba3619283648feff54c0f00c05e5924e5929e1d04bbe5b5f0c99162715b67fcdb8d7b6ae5c06bd8abcb3e0eab13b0235acefd5a6186b08a3e6c3fb8579c6e79f48d40128dcb38c0f5380f50d532ad7d8177daac57df2e232a03b6e475d83d825cb071ae71aba4cd722239)
(br 228
(pk 7 31 0xc5c22c6866d328b7b146f01abaed5661317c3604687eabf262e550b28b0cda8592f38c227ef1ed472469fe76ba37befc788c1d0f399b4ff8a846f66b62b4f9bebb13b02e769bb53c1ed1bffa98b98cea3794827b646b7523c54684f538f4da597b7505d19be6dd812a184867b507a2f2ffef9705931e8db573b02372efbb144ebb38d922abee91bae472fd0691)
(br 204
(pk 8 27 0xae3ccb8e719f5159d06c9e738f4459098c07c3278dc692878a3efce6b8364a5962910943d73910d4906c6ec5116d3e071a93db4178a8e5e5ad849042af2c9c73951164c72356293f021b8d5b5039b59327b64230f31e39e75592b0d4e5d8d1177c8ee9a766c55377c948e273784319b02613731e87ed4d74969f06e5d6d933fce60d93ff4178920bc927294178561986de79fb839b60d9701e1e73af8739849724d664943d4edbf53a9101c92377967ff98943ede6cfa24b54e016a73fec3c61c3c4e331c9b72cc68470243dcfd4f2cd969f125fa6eda8738a3cc5e123ccbf0f037663304b172e05edf6c0a9fda1ce542f51539b6759306861e71c83c8e8178d4c866ee3d0693bf49b0f0e41872d7493afda0a9acd24dc66dbad9fe6b)
(br 159
(pk 8 26 0x30c1bc4fabc3467311e3dda358d13e1e411fd8dd8f784fb26a71ff5918d2e181e745b68140cff01e4db5470b2471646e1a1e079b4fb00e22d1accc92713c4fc323bccf4067f019084bbec721d8f55a48156c8edf98cc7c9248fc0f139bc8556da986ff9d0db939a33d563fa4b08a7491875606091e5b5de79929ed3e8c49271e81e029c30764c0735e9c97cc67aad9f35d077e23f7c677b12417a3fb8777b43c0633aed8eab1fd12da88c7d349604745b5dbf723d924d7515dbee1a96a09f64a30ae7bc3a7193c3ed0494e2f5cf5)
(pk 9 31 0x1d1618cfe45bb5edb54ec543d8e275581950c9eea0bc521b707bb184a80ebe8c94ff864c1cc69a9cf2a18aa325756c8c5237dc94c5c9a77a2d8e9a6155a48e8b5db09ac06cae040da9ec55db020e3d7dc071ea3e8b55a6ba950c242ca31852e71b949287f590a7cff92b021b1ec7fc8e9ec6c503c6ca73d8a0792b94a9d76c09e9d7ee38c9c3d86d8a3ed2d40f538d6fb8f4c2462a9206c3fc3692eb93c30c785fdb453a611b726477797c34ff0ff2b994d71dfc8c3925430481f53b4f4178d1fe8e43b0f1858c874353c61ef150d7cf6ec943c1b93278f71518c9612a0300e1a8e1eb6178beae6105e8e0bc24c6fbfe8c22a4f55a1e6303d939cf3a8249c2a7e89daefbbbd4495e6ab750a8a747d435fa23a23646cb5c9c0f1e91d840779bf45e235587a2f13bfc0bc1c2446fcb0ce598f47da761e920bc54c7f53adb0c9bfb082ffd05fe6309e8ff4e06ed463cf98ae34be9e24c3c9a17849af9c0d8ff4904ed46bb6ad32885fe66d49ed93cb127f41ada04f5b9)))))))))
(br 108
(br 186
(br 102
(br 136
(pk 7 23 0x3ff72c72d4f09dce69b36994fe46b5b94bea38d9b4f72cedf2eab82e821fcf6df97c636ce24d35acdf398fd52ad41731aaea0418a3678ea7eefaad041739b54feb4eba04c6cc6e2439e3fc7cba0b964ca18afa6c4ee54133d563fbb98c8b818b7ee747c2b6aac70ff6ccb2c713b94b5527755ace5505fc93693e6fb327736925ce71a08dccaf25d2d76cb5bf82e630613)
(br 151
(pk 9 28 0x1e4472a0dfd31aa2ea3d1fcd5675ae3e6d65362e3f23fe4e592635328048f6ccea179a738ffd5c4b58a9fa308d6c6a88ac481bdf006dc10c44bbf72a24e42a4e16f966536312fc3d820d7f12aa925df2a454fc2a8e5493a58572d89c7055e1c6c96c706934abf98c19e4377a8abfbbe678feb4df9a2662a9dced354bbe5f932271c807cbfb6606ffc177f15d545fa65ca010ae98d44e23edb52ef8d068e5298d9f8006d98d5389c4f8a9cf0b07c6e8c3963bd118ae547e47754bc0cdfa0ded589622608d4b85445307c972368ff50af38d42cd91cd5e313efc2264e4967501ff73e30d4ddcf54ce7c531b0e3742d2f23a3138ebe4ba4a57b4c990d139ce88359e33d5304bd3f6577f69929b24b3991e158267d5904177fe5572a6d5231708d47227bb610b2c6c6e4ba2992544591a874fe03a6b153fedabbedd257b)
(br 101
(pk 9 25 0x12e6aad5a1995d48fbd8358f76b152aab5753f461de9782e7e312bdd71b1ab27cc6f92f1ca2a92d6ee0164a52a4970e4ab1d5c2a5a7725c6a39e1a92f1aa5d5373bcc024a6671b12eeec72b9bacb83a00d6e36f8c39e355acb3342b5b5d4a8b948352e3d95c14d2f776e85adb9f1c1f01fd4022d3503139dc4c9792eadbedad5c4bfd9edcc937fe312d7d4f37ed667b231ed645c9aca5b3a92d6171cf346b24cc6c77fe2770aa6d9d4d4c7551766c5984cdf06c93bbf98e97968d55259fac4854eb2863109b26d984fba0dda925e613bd85507de3ce3eebce73c2cc77b87b0ddd2a15e512c0dfb4da77f1531aef47dddb92c44e5acea52893d9ab2f2d70b1cb0609fc6e5a9135fc1a94ae3f44805677c78d9ca40c1f77ba9d48926897725e2d9dadba2a0bbfd59127709bcd8d9fd6d568ef4b5b325d6a1b7d39693e7ef85673d9138ffdc35a9a96cd2656ab4f36712679fb3102935a9229aa42986ad0c930531fd120a75254a5c4a4ad7f42e05c0bf5653d8ef0d081dd15d99b66fe8edc7fa94beac89099fc4e2527b3aa5d56fd9b61)
(pk 9 33 0x2cb766b8a3fd43527cb705a96995521bb457a6dea5fbbeb5a4f868e79aef98cbf51df994cf5715e0b9422eaa4b8348dca4c92ea25a5998ddc5911a6acc344cb6677bb1b926ab11704e3fd5ca0b8e72fdfff53125c9acf2d6aa24e091e7ec14caacac230bdc11dafa98c972e968c445dbe412ba58719a9354a4f96999f8dca4b3dcaa578303e0d8c213fe6f63b97e23573dc44aa6d5121d7b4131956964be485768734df329ecaa3164aa45faa6fd24c4494dc26fb250b798ddf72faa723bd31932ef3768aecea973be967b96c4877bd2ad05846a552706ebd7b778d40cbaffcdf3dcaf2d3b8895545578e37ccfd37f1f8b504b23530a4f8b23fad5724cbe8c29731a6c7fa913826ba54f28042cdaa5f5ca49b4d4a44e632eaadfd526213a38b57c59bd374bd0ceb2f3c993191c6a1a5cf5daced324d525f4be2772f080f82e271aa0aa43527c937f09867318048eb3af4187bb66a769b7d05cb667b42e94aa40672dd3f2a95))))
(br 166
(br 124
(pk 5 17 0x1e526b674f96822ea3c42679f2c8f419b009cd7a6fcbeee2e92ff4205feaccb44ab54d)
(br 184
(pk 7 21 0x4f3bf266516fbdb27ebcd286e60fb5b64d5309c7f020e76c0e3f2f6d436e18fb79bf6ef39826eca361b20ab42a0f7edf036ecab505310213618541f9a37df2d56ffcca5d6d70e0d2380fbcef23bb297b6af3de69606b8de61fd1f71f791f471fd75df2f8fd344723fdef36d52f1fd3ee4efc930ca9a83cf1724a507cb2c3364da1785226c51539)
(br 254
(pk 8 24 0x11b3592c0209805e68ca9230d5e63797b173fa1ec94607fb67df0b5c08eced4d67fc97db2d8e7aacef1acfbdf97235452f6d439e473feb619c5402279fc551aaf7fedc59d1fe96c0df2ca985e2a8797c7daad74f307cbe7fcb9187c08ddfa01232faa4d67fcf3abdf88c270f13cbe87ae9b5b612fccecb0e7fd6c029ada9f6990d48dfab697b0e1ada98614bbeb6978d9da8dc8efd009edd2f2fa3359867feac35aee3a09ebbe694f33648da8806c5c7eb65f43cd68ce526eb9153909edaf9d6a2ce2077e3edd9ab53d95584f1a491ea50cba978df0c027fc94f2359c917)
(br 210
(pk 7 30 0x1d913eb58b6ac7dad8430bd1bbe54d2bcfc9964c6a2490d394be596de59947676a6c92812e436365674f11e047b8767cfbc0f7e59e78b8689cca94364a1ee663617b249ecbbbdbe09ffd194f8fcaec754a0a36492815c9c67377db5c38272f)
(br 78
(pk 6 25 0x2ff7e189d2f37d870d1d93db84d1bef0a77e14313bbe4779e3d1f6f365d2f0ce067ef37676e6b11bdaaac068f3cd286b393286bfd)
(br 46
(pk 5 12 0x9e6a391ba5b2639278674b00829539aef97c4d0ff3)
(br 22
(pk 6 19 0xfd2a070e1aa8b9a9c696c6d6cb439a93b906f5fb11cffc88c67067370e76a0970b52ea31fb6a031c8d77c5e43c3f468f02626f9076777b6aef97d6dfa22e10c40808265d00b6a37b9)
(br 44
(pk 7 29 0x16b099ec96bdab0e17ad999409a315d75a1bbe30fbd0f2b86827d1b7dc242d724468e2edc8ef5cc2d48e468d8c39744cdc1faef99e7ed45dfd3596b94308ebd112978e39f2178c594c4cc75731d74b40734394a04765ff0ce476fd99a8bfc2ef9730f025d2c4c9e6af33ec7e2ac6da1bf76730d6bab3c8fd6b01)
(br 34
(pk 6 15 0x1e6b5818046325b652f4a19e68d8f2f0e2586c00a59fd7264ed6944b1acdc77134bc7ac6c8f3f9ffc304f0e2a87ae435ce9e4b5b7d1bef)
(br 14
(pk 8 26 0x3cc5f017938c8e0cb3f792eb9213f88c8179bff35aadfb0d44c94b5a695c681a91f94ebbc6e7f102ef8fcd65f55a598779ad30cdfb63284c4b1e7e191b350d741806baecbdb9ac35fd1ff9674b35bccb5902992508d9ac6833ad176da53e1a93a3532bb306572ce17a5bf4cf05eb4b3899fc9440aadfb5b1430f26be601852e5757a779f826f3e6827df665b6a1a9026b0675a2eb0c35ff97d2f4b195e6daaacbb6cf34a1ac2a25d2ddf8667986c3ae96bfd0339ac02879dd56b91fa65fb5b2d63494b3ad4a7f1d018bdb5899034b7981b8e9763659ea406ca6b77cbe009f8a8f31ba36a95b06ee4f3abdf846c2f5138d8a8912dac6e0c3cece6a9d102011ba58375ace3259d3f2d6be798fed89f56b91539)
(br 165
(pk 6 14 0x3fb3e3ee78d4e88103d2d3494ff96b5f5c897562337d72652555873cdaeced88fcd86078f5ca4bf2483e719ad56b91b8315)
(br 201
(pk 7 17 0x799df46c9b1724a5ec52f8c5b38d72907c19ac46eac4f1188e4789f1cfe59c04be6b151b8272f64a5840db0d4a9791f8aefc4b650096743c6e9a3f466388fb5d5835bcb4bed9e4963f052d68534b5b2e6446c8dbf1f9fddc09bf60ff95b558fcfe32a1151432d637c8cd6ab25e3bdefd25)
(pk 9 22 0x7fe6846c755d9c1790237d6b1a65efcfd652d6052e57c7eef9acd4779acbb6c4633312be59d69ee3f231f626011bf3a61d1e37ff544cbdfaac5f65067b62362f85e3ed186adbf71b150623d77ccfed02978ddfa014e9bec3bc9945d01a3211021aef3fbbe3f2f9ad6d2cb58670b99d0bde4fe7b8683174ffdf35833d58fd6c6c46d57237681f316746cc396b1797c7e8c46ed8fb7986a344600e1ff4232656c0c7e1bbf2ebcd2cd60b47e5dc39acbef33ccba7dbbeb78dcdf659cab1fbf42f61cb574b3912bab90d4fc5f9a59d94efef9ac464b2532db2ce0ac6dcaef80cf726b3feab0bf7e2ebbc4f994b5bf82f4725150628603028ce6482e1c79efed6b911b28632e97d5381e47873c02f3c33bbe6b3fbccbe23ab4b0fedffe5ac64d74075edcd659c47d597cff88177c67157675ca1e355ac6b067f6e9912ff43cc67c99ff61c943ef94897db83e2a0c925ac681a968fb25efde4d6f31faafbcdfdbc7437d9265aac951b0d6f24a679fd8eab1f68c1519c2f3ce1de7ae8ecbfe035ad940994b9acc72e898871b00d9c54fe2ce6b7997d5640a5833ae47f6c2d64b6f9aff529f)))))))))))))
(br 182
(br 54
(pk 9 33 0x2592fef11420ac73bad6390d4116e98b496ae26cfc2e549755e21a7350c1763b4d36f37796b1da20756619a8b40442ca67944145d06775e898c38d8b6680c7e9d1af525c5f038917ac2cb1b7d8d551ac030a8d5126305d06a52ce725dde6796b325d56a6d2bd135308f98c7429898046fc95c296aa0377018278dcd0af50ca5d06e55e9092efdb7e573ba4c4b12d5cee6677f8e4ed5986ab54bcc9dfd8942e352a9e6973f097c77537dfb558fe5e63a1a9d25c4b86a889fbdd4ee4989709ad16d4ca2af4d448974bcd40d2bdfbad53acb008ea264d85f1b61f2251fa298f46b11f470d02ddb1c655764bc9a8dc9a9b3bb24aee15488a0aed8ee7d31bed3423acd47aacdf95d94d8e270f018720b349d878d167907856249a1aab41bd2f7a80f610d4b2078f439c57c6894b3a95c3e63068f4dc9a39d334c6a87cbc824e1e985765faca52f61a38f8fdbb4fa243f4a5fa5e372e89d8e0a87d11e52cf2c25d6181ed3754bd2e03d5e2f)
(br 46
(pk 8 25 0x559cb2af4c4e01385744297dac27c9b9cd39a2ace93556542b7a4d5ac2a7fe45fa5cbd3ab9d52c9f3139d52fc37792e69950d7f26a880fa886027576b326b310a3c024b996c6c4e96ae213c4dc5c26a9d154b187a639178aa0fa5e6e096b94fe2f5264ab4b15c9637a72ac02d3e279658efab3ba69eca3c4b978599692e078688f535034e72ce2cd23d7abb4bc97618ddffaac5e2e9d50b7e1ae36af156b4af1aafb0b954eccb096bf6013ba5e25a3d526f8d4158eea3f5e8720cbf1545e17ed9f789de70af0b8cd3bf4f0e65)
(pk 9 28 0x51187b0c9ec38dd7a1a2742d8e828f85e43ff4c6e16a6fd7554c9cd2746a3f0342d4ba44cd1fc04ae4ee361ad0213f25ac432ed1f5e9558e89c025d0ce43fbcea3931c691d76e2c92f9df0fc330cfcd60d15489fb34a814ea23c29ac7e43d540b1f01ae8557f655e84e5e5b32bd4f563dc3f2c8bd7e15ce47e5d2d3f79d444bc2053d13aa58e5f034bf05d3ab5b0e4b14eac55b856b09dc159d33c77b67f26c9c7fa9b0ebb2fb9d347fa9448d58e6132caa5a442feacab614def2d2b85e77f286936ee7f32b7f8da08578f9fc9444c74fd92e1b625a2bb26a10d577126369aba9785dc6d7c57a963aac270f0ca15deffcba392fa74ee1b9fb7e9aafd32ec8e22c909893e15481e636386fa45cf6cc206a6ac7265f9845defd1e84e9aba95dbe553f2fd0421974c25af30bd2e4b)))
(br 94
(pk 9 34 0x570db6990ce6d5161d27dbb56c6c7d3b8d5dbb9abff513dd27c5444c74446aae498672f9942a72ccdc802dadf1b8599b6fd8adc8fecac6cc99b08f7c0b4a465aba91c26bce31b0aba26ee5538e5b7784e1e1fc2a8f12ad6cba8f1dd9e3cc950fc6cc6d741c911b3df86117e8dde6e26d43e5e5b4b9457e5bab3f16dc497b98204cb67e5dab43d08e6604b7be84cef0d777137ee49792e5fa9de6573de6c62679726fbcdc608ef0f4e8498ee36e71c84baefc485497d5ad1948f1a9fd845ba93b85676f4571337a513f43cfe67985045e1b8c343ed8a8fe575d92f399e34ba4779b8a5e07c4f87af8be5b7f6fa6d714bc17b9eed8e97e6791de6425d18fe9246c8be6b07fbc1bbcd5ccb1feec89be85e87af4fc897c62f9bf7713151bea2e892ebf8fee4114a178fcb4ba492fa0797fbf343fab8e47b839efd29366ee5f8fa06b1b1f573bc6708b68e53493132be2fc4a89945f81624be3e86736ace651392639c7b91899e12b1cda3944dcae9698ea10129e246e48977511c91ce2be6fe68c48f8209b080f51179fb3f0bebf8c4cf138e55261052d213be36af)
(br 78
(br 214
(pk 9 27 0x1f78f8f536f32d33c8f3d931bb64b8d728dcb5e6a239d95125a4334c30661ea91f7731b3f3bcae28647ddf2f08dc7d8ea5e4bfefd7c9f719c2623e6a7b2424ba5e796efb4edcbe19f370c34be3f278260d341725c59be331ad6f33b2efaedfcd4eb2f0080fbcc7aeae3bf1bb6a9792fdf60d6d601279964b82ec772c796dafecf6e57b7eae37d94619d928ed4430866af9bf6e93c45d4e0fb1ca7e7f304319dd46e97db39cc3b9e16fb9b5df1b95c96b2f2390997f6e49792f0d03b9712716c979adc91efd1faf5344e4b5f9de7dca7b5cd3e33d2d6be7dd94b95f9964789b34b2e49e7447751b8271f1de6a574d2683df80f02e24dbb26a12fc9ab5bf4feca6ff54ef14317e4bcd534ae424bd69d4677eb8ad851fc3c25f93cc490f9435da74e4c231d1a5aefaecc65fb9c961b7be4f5d8dd4e0a0db64a63ecb63391f517dfa8268e27e19471d28a652f9a23e8dbdb8672536189d2f7ebee0de24c93cc77a3f09bbf276e260ca22865b2593ce4c32fcc2c752e2f)
(br 136
(pk 6 15 0x28133571357021f4dd577d996e2b5efcdf3cb357ee13c69be4781f221432113a3ed9109fad995faef)
(pk 9 31 0x3f823e78a477532cdf1329113bff8c8f1a8f3ad71d13896189a8bcad629bf41aa90d7ab09e62652e5e1125bfe12fc985d5e647a3e391335496978e5fbba1293092e74bb0c3bf131179fb89dba744b17f6625e617f4ebcb1d9428b2f930c2c615f16cc6d5ff74d46591737ccafbb0f727796888ef0d4bf0c447642642a23725f3c745788ab97e3dbe1cd374dd9a5a4d067de5e22545fe22e4c6bb639104ed9c8f20c22e75d8673cf164e3a27e86765f7d50b4d50b5cf38aaed86c50088b894ab51bb544ce599e1b17999672b1c97512d30ff19999be472b32c7350d6d986c47a63fe99e1becae22ef37ed6b00bf85ceef3a88a9cb7085e27eadb216c39796d7cbb32cd5178ce5b391aaeca94aece59fc0131bb961d6c6abfdb325c55e589f8108bf17091df9aa5ca88a90b64d5132b96835d508d9dbe8737735c6743b21abe3c3ee97c338e52f1113cece05949a25cb433f5610f84b1e9291f6531d6123efda7488dd4bdff13b27108beeaf25f664f067618315244e4c74c28f38897bf37ebf30a6d6b59c8f1337445e639ef23e063f11b3959c33b1cee42b46170b25fa2a27e7ab)))
(pk 0 0 0x0))))))
(br 198
(br 159
(br 136
(pk 6 15 0x128de628277e975112d8d2ebf98c07c308d496eac73dfbbe69e38ebe1a6937846255064d3d8188a165579851527706bb13)
(br 151
(pk 8 20 0x3d9e79c8fe03898d1fc4992cd6dc708d5902b88ce7486e1893369289f384c4a30b3dbdd99e2d8db9ec9f523463049aba3fb0ee446e19a0b6c6df541885bb1b772ceb3a3f86215bc0daef0c4d0aba679766df1c9d9b0fedbc126aeee419cdba6ead5cea971ed446dc049e03e16d3710058e63c2d197670b4d18433193d2f3dad838dbab946e413f0a5cfca7129fe881ea9a08074a34c61f7a4b9c71b71f83289885db9df8349386af)
(pk 9 24 0xc73036c339b77130a69bca9710637adb9b891855294124f831bd2625e6c35ffcc25292bad6776dc77eb8eeaf2da112642579988c6d37af5df0ce5ad29818b3ffc573dd1198efbe99e0bb6e424f9a1095f0f27a9e6e20236e4d49965df2bc023d99aeb4c330cd0952db9747757a89527777c620acc9f8430ba679205570ae144c46bd09ba4c6858ea1401bdf3315d6a275336edb0ccb614333f42d3c6536e23858dbcd87eee02dda176ce15d30c6626c927174af384fce66dc020c9b3f8e333099746dd8484eb9205577bab12e2b8a982af01e6986147e03f7c9aca6a427515fd2274bc2793e7519c5789a892e61ac8150817571082e22c263e93ddec0b15ff89fd52f51368d0e4ff36d8c63fabc9e6fc45ab986b2303a634067e27d11d6f34b90911fc6aa2039fba4a335d497215db9)))
(br 177
(br 102
(pk 9 29 0xd6276b152b96494c8c977fe5bd5ca072f74369912aa0992f9af62ab75aaefbb8aa7b2738af51f231299efb1264c6e52504ea673ea8dddf511ec9d847b7773af1bb088038a7880ea2988b05320e9c72635a5ef646b5ace552d661c93549ff05c4c8c7e4b968ccee3ffc447a927cf60bb2e632503b8829b08c3a18022aca26b79dc0273708b37ac72d739298c0e75e2a22a0bab9c4eec5c5544dfc87a616188db558a7323411fc7e6577f433965e1fbd80e0f8a3369ff61c0d8e824b8c2663f3969b30e45ad86b8a6655db8b545422dc774b7a8574df55db266e2f0c25562eef97daad303a6b1402e128951f8c229186ec3f1bba8bc178afe91f029f977326617be2bb717a157feefb437c64beab1c67d46e7ff676981c02e51f9ba0746755db9577d056f4c9b766ace35112edc20eea9ff5eacec725cee3345aad88b95e37ea038b7c9f98c19bf939beb282f1fadf295affe3af955326fd46d90fc7be528bb8a9c5848da61fad9b955eacdf92fe55b24fab9294f366fd8cf3441ff3a5e5f32e992fbb2cf563879494c6a2375d994175b5583448aeb599457d37f1b7be5b1c71fe087b3f28b644087e8cca732d529449fddc270f)
(br 166
(pk 9 23 0x1ae5e32a3a016a41d27916a8145303813c8b2bd71fea04f6eeb0bf021dd441dbf1035a8fe397325e0dfe854d5aa0dcbac2bd739ba9d227cc75c62047b860abac14b4ee5706c3ff1f4bd14cdaea849e7f51ab01c0401cc75ae050e9660113997731ac35bb23913b60374f130208e91781dd2de4ca2cb6ff8fc9e3fe275dd61fe4cde65306c45db28b1e9c53c62bbc26c9e065f1f11d31703d0f37a5e7fd67ca64f8a6379acca6ef5f03607651b9e9e279afa87580ee5930d97c9edd1023ffd5d9389dc1bfd1fbc413bb38104d7dd52f3029f863028d912cab6764b4e4d4410c5130622c7e979b9fbb8143c0d9025ca0bac778183aa6ec40246d0f1aff4be6aabc3870806ad3aeb181759509f278fef23f59d2f396b65f3ce053ae1073744cdd20e1c57a8eb2d9e04d6660997cc77a96b7e390388b61)
(br 70
(br 165
(pk 6 19 0x355ce86b96eba7e34a828954cdf9bf659a5de198626ea318cb3586546819a8cab0392f02f04a9def44f30d1e5ca95ef2956c2276f4bdab33)
(br 183
(pk 7 18 0x173d23b998fdd47db93b973c2bd231f9a80f750661f79d2de31a5208d62215874aa272099ba9b9d23721238789569d414cdfbbebd0d6feca133f414a3cb86b03e1cd1bf356046ec200ae59749)
(pk 9 26 0x32a46ee58a33365df13d2f1787fc5dc4cb378fcdc4a1b93de8e315cb8f482925e97d188e1e9d21edd5cf48b64add22cec85e65a759743c8d90f222e7f10eef38138832e791b43cd4ab115be9374e51331d758ffa9c4e3d44e7581d8abb2d81955585e5b0475253574b6408b66e54ebd253d2f5d28c6fc6fd4026caecdd4bc6e6596fdb929dc35efdcb2e77f89d51b01df2d3a87bb30afd32275465ac448fff081513f06f6b1d28d2f07117110734eaab05fba3598c4e671f1d98cead346a17802ca03e29d557e584d30ee3fe513bbe6783bca682fbd5584c33c5e8c77c9c8b9bbd432f295173370fef4d035ad97138817296f02ab712301de8884ceeea897f229a6ce8fef2c2359c455d512bb7284ddf43d541f985e72986a2755a6d52fe699501c3ce237606e423dfffcbd3bc6a3590f2954c2273dbabc4bf8a52f7bf8e87e17b4caf370bc0c0f152f92e4f6052f24817225b3d37ff7225fa939fca1abff7705f7a039d43c6b16e1eaa277ab09a62357bfc3)))
(br 94
(pk 8 23 0x84295eacaf0aba7ff0a9ab89686a5ae933f1c4f9a558d7be2bbb97c5a4dbef569a4b9f826772bc474a5346a72448d97f0fcaa4fa5ebb37eee3fcd05e72bb71b9e3da98fc7fe20e15ef4ee678fc1acdc5e49e71fc95040f0ab7b889cee5a328897f17cd1fe5c15c0aedce4dd588f2e5f9d1994b7e890aad413788e9cfbf226ed5ab858edb17e9484e1e26a09a9fc72a2979d91b8eb5d8ffbbefe6d636440aab2a1af792e2f898579b9dcc63d03c9222412ae925fdff73bd813b89c6e4911e7021bf84a7ff4498750263aeb7298c43c44363d1398caa89bf606b520b54492ea2ffdb247e5e0ff1d393020da6c8e9cce6ccda154bdd2631b86cd5a99b37fee51cefa0e4bc977fe3ea6b1c4c09f4b0dedc7a2701d1a836d0fbeddc9c44417a361)
(br 78
(pk 9 28 0x6ab9099d93791b00aed8ae2370a9e4e6cc97e1dd9f13b246c77ad4749befa7584c17fdcbe268ff2f62b026ad0c6f720e0f46b72e9b662a5fd44f3acc2444a630e6ae5b94bcc3dac4faaec1b2e4dc8e89789c532e576e75e25cbb261199c7430767a902ca7ddd63ac8c7c2ab932ad6e207173f737308ccbf3a1844dbf7118466eb7eb56ac97bf4456dc423aa078780e5b19c7f2e5c9524f3b8aa5e33139b8952fe207ba92f279098c662709f5d836759acefb0b2e5b2579e03a07b2e03ca9c65b30d97376728dfab889d2f77f74fbb76ac575ac0f279fc544bb0912d98d534842a4b908ced96dfccf6515362e9a066f65c0f7562db355888ccefe4b9034d3baec664baf89e07878c2330388cee18c3dd35559dd3aa933d8e42a25985f725dbb2e3f92fd4079d6db15461d374a845bcd5fbb84278f7aa898d76b66b0aba9b80f272f9aa1303c3f9cb6152219d58660b8d7e44fc09e69496c678d86643eda741c30915a55a744c2b9739)
(pk 7 25 0x8b31f0c0f747ee762e6e7d9d8a61f53cc11ea7aecbb59c270f06bd6d60a65e328e9b7ba3f739fc0487ce9ba1ee2a1e2775e201edd4bcd45b3a270879af66bdb3aa904e92aad88ee053cfde21708e83a3eda18114b9e6987bb97007a0e8d58159cdaddeaa96108eb0d8a0ebe15e332b89ad82a097adf8aa0ba42e9dab))))))
(br 165
(br 123
(pk 7 19 0x3bc0e14ee891546ab4eb73ce6e9065cf06a54027195dc5535f40aefc9319dfca0788d292f7b07e3da4eacdb999e6e977a641eb1d563373868b5b329aa35ac462a0c0f3980cc72f3d849a3377517899235f)
(br 166
(pk 5 11 0x4a0dd5b751605e68f87ec6288354cbe664975c5c0b349795)
(pk 9 21 0x9d9c44b772cbb88a844b92a4f65dc4473ba603179849d34e1f3475bccc2b6eceac46af38a1edb8462f4bcccab25e57bc879c3a692056362a09f29249e47d4878447ef32bee48c542f04ccc1349309bf9a4bcc4e27723ebd70ccee44911e4cfa9a19c2457633799f8e6dfa1d412b84c330b560ae632f0cf95e798cebc12a3a925066f2e0cc0c540e13731bce82f756110f42c6ee21379b9bc928966fb9a3861e019fd584c9a0a546a1fa1e33368af94e84a25731a2d93d71cbecdcac70539454cceba6ce8ecab91599d55e030dca85e5770a75d241610cd8d0f6390f0bc2b2e79579f754cb0f36e821fdc9a756774498b8ef8c6dc180fe46dc4c2a6617894b9df974b50431bb03728ee67d73155e0ce63b6eb9ea155b57a2074e8180e5cdbf2054ee3bcc8789b2e4bdd4cc4bcad580c5e68655f995d6972af28a5e897495ce59dcab79c709b94cadbb99d5bf61033f3cad3319e71c8c070f3a4280c5ea99c7cc17b09f42a730e7e48d6779b2e66570ceac57851567459ccc4cf2071255b0a084756ee39c3ca22b7208befcc25785e13198c4735a5b198fc2f2d2bdd4133130f9ebacf17)))
(br 183
(br 123
(pk 7 19 0x93e63afe49f4f0303928fe8c7e630ff2f412a0b247aab8fdb9a11fc8c44c24a8266f3ba07bbe372379a092586d3e75a5aba7ae33426d6fd8a93e8262fdc443f630cd3c261ba324f833bcad582bde75fba5e4979e4a829d1251b14cb1174baf34f3fa59303378aa36ea5e373afdc2a92eb87e6b318de4e4a2f045de4e2abe098a909dd342fd3)
(pk 9 26 0x3bcb2a992b0de6bb2d30c541865ef2769f378cc3fe995466448c4d3e8bce98793524df42f3ad8106ceebb5b6193c4e4a3379e5c9abe031f97cae6f798626679733cd19deacf36dccbbbea9cd64b1d04df9bfbb79fb73cf9e1fca8316467f70a7a929e4fc79e6dcdfd5e6cbc3c8789cfea2633ac884e5741d0cea113f18e895f29822db8dbcd0bceb05f0b4926f49bebcc267727ba57c7f2cba4274a572f8a926743accc33e5278a9d7df895f77363855fcee5709d5ea837f53185e2cd174ea8b38a87459c3699197d8406572e79c63d2cba4590a7db953e3dbb62bf4944e516f28af86ae98795659ef0fcbf72779bcaeb92a3f92f79b151bf57615e6527506ef64cef6f167e31d68bbd1f4913c6ef31f8c58a6b749293abe0bfbf369c1ceac95ca3ac8b1cfe55a3649984c825433775c95c22e358fee679ad567113cd192cd11937324b9f8eb9188a0a949299e0bcd09c3c4d87e9a1))
(br 201
(pk 8 26 0x1df8e5caadcabb150bed99cb5219c597f33cc70a729dcde57efcbb2efbecc4f3b38662b27c7a188666a267555b08ff34fbdc92e3d64928558b6ccbb703cc6e659279811522302461e39984be8a63d01d7b6e8f7c42a2f248bfd263bbfae2e79b150b4643d54c53d814f24e9ab90addf784e0ceaaa62c3c0f1fc14eb2cb240f1f2eadbc2bca3d88a50a8bc933638f5067fb0c584263f2b866f63df2b76adf70cc14aa24eb34b7723ff496c62be055526d361e7dd24636e7a681efb91b1455d26f7b7728f7ca111a3e77e2bee49117169f0180fbca928dbb249c0e11b7f81754f1298194355bd9d22a2f31d199b75fbd)
(br 51
(pk 8 21 0x3149e0c9cc52a0ee5a6227580fcc2a15efbb0e74473c3bf78918662f09c0dfa466f8791f493bc3ff8a3706f638573de779bf229a33232a7e5c89e7e37e901407720ebe11181a20798c924f31d2716830fe1e179817b317bd8fba4bf560cb8e748572af4e31f8aaee3ea7ea2f867c754ad456be42f613f7562cde8c6333f0abd4a88cc2ca2ca9c9455c57734275f1542ac70f3a97dedb7)
(br 231
(br 102
(pk 7 18 0x6a938ddf2ab2a9a1b84cc64ac513aad5e2bdd594ab72b1eec272accd351f25d64595534d69767713ef26f19995564bb7e5a17a0af7ab097abe316ac94be2709caa29b8956e60725cfc2ccdc0f24bc9dd1f2a9bf9b18dcd92138786f7f7b)
(pk 9 25 0x15fd5d9bc0f1bb4fb8b0efb83ba48c071792415c0bbdec17bcb7d33113cd813198b767b69f2a85e463774db315c7541f5f707376daf80735237dd6737888dde70f11d580a54ef4f13ba4bb17976ec61e198d6ce103565cf99d28c9a5c839c5cda66e2f83ce25580ee05ec37605e6e937b8a891816ac2f05eaf4d2adfc93e22eb91cf13d2e2c97c1e77bdefc6729d8ae913aecdf83c6e733d8cd87ea5d8fda679059f3d7b92ed1d9b0fd09bc75a2c22131b7fd2490a93c89562337f57a60671925d428b9c99d74747a85adb896f1727994ebf504eac47587b334cfeb6f2b99a21772dd453157dceb69f27a1e1b89aac45c5ccea2a39d588de8c0ad9848eb8916f675cf6bb778eb65232791dbf5338f8074466f343c9e6af484742fab3030f28d6af305e0f27a321e44d5a9f10f3754faf86606878fc9ca206bb2f96b2a3e90968beaf139bc6e6abf6b66675f53ca5c098330928fdc2ab3adecab31b1cb3217559caf03b95d))
(pk 9 27 0xea752ac3f87ba947a529f3af79d4a89db7340e99d4fa4f1c5fc333082bbeac6def49e7ee1ed308bbdc7f4c5d18ce36e0cf7a9b594aaf1d1aabaf284bb3af1fb91bdca5ec331b73f3961e9a25b91771c330abd5f01cbb778cc6ae287bee225da321ebe72f509eafa2c0a623ee330723c70556f95a63f4d5c9a6157454fa3c398e95c5427065fbd1d75d0d77e0727857ee332f5d28c09ded9cd355adace4bb963efabd45f6a92fc2216b56df9aa2f73355bf03e1e606e4670a9311997a8d8e4ba3fd50b3558a5ef9e46515165ef497f89abca1f8c2668f91d5b6e2fbd4b2eb8cc29628ad12640cf3d2058789ce9a9f37977a671490cdaabb0513a5cebde5f0284ec274d4fd582adb93275559993d0f7301b02a2ea495bb9a70ccef15f3c292e94580ea299d4c2de4294336ef67d90b7480cfabb2ad7c5dba97c6efbad934c2dbbc9e616e6033ab7aec2a4459a6ccc557857bcbefbe04204f6458db8531d160fbe84fa259757137de915ed3759f7170cc2f0fa151861ea5d9997d562f830ccdbefac75cace6074cea8cc0852edd4c287ae454ae204beab0f577fafbb9972eba72d6dd2eace46eb9540e606e50f21ebed334eacecc667b75a165))))))))
(br 180
(br 166
(br 127
(pk 8 24 0x43c1cb654f9f68ec5cfe1acdce301d01f89ff23ee6b96d41bbabdc5257e9755213ee9d162184d7279037cf45ae50f514701d18077fcdcf22f46bf2678d0526eb92db38348ebf1baeea2b92eb0c7d9d167a2e81c8c4c14ae46733e9c1ac311702946b96e9ba14cdf07225680e8f0434b1be47b65cd9ff632ec3635143c8f1b8cc96199ac07461ac5e7f81375723743ce23735bdc61a35f1dc27561efc56ca813d3684c7da29b744d86f6fbf545860f81067331f61325a780fd980e98ac091cfdb6b174606eebcf7663e9b6ce6076a139b97ca912467f2ce2632db36e331bf50fc2636b17a87e6e1ad24f71f613956e88ec67197d561adc806c7cd7746b1523a9a37559cc63fd61997036b)
(pk 9 32 0x6ebd050224fb74b377b7ccc6bbc8ec308bc9a888e7d84f8e4ba7ec92b8ba6e2e89f916f265447dde7e3d1bbcf09b0cca89b580e8f06a662f3bc2866eb1fa7f0f0abf6e4a33479c32e9ac3171c344efdbf4fe3912fde6ab62a19c8f3ad2cdd1e89c75d2cb509642493998b5dc9ea26ebf84c5ae621108cf74338dd86274b562644eb392cbf75c267f2792b784592dfa772fdc4ebb28aee6c223ec5278dd940994790719bfa3a2a17aacc2540aac546efd81ece1ac4d18458fe15de4738c477a4dc09648f9f67b2232dd0222eeb84cf3671b8febd6dc470f08b0bce146427e47dcc3533713acb7720cd72eb711086d213f9e81e34b2a72506f663ad1e3accc5475f78e48b0cdcc4f2ccd36eff82d68dfdde6f2d384cf17139de2b920cf17358975905ee58dbd594586b64cdc73653ad87a833dd086acdcdb8ba573bb0a24e34433ea13951a836d61160e1bc3cb5b2e8c355b258cd449e6dcd64a189e6a975f))
(br 182
(br 136
(pk 8 22 0x3f37c55fb23a1a2faea756a0783555f27f4d2105d9bce5759cde37d35d756a20e85653517065f2107f1f53e041cdf4aa82c747d672cd8b90b287e5737a6b8909ac5537c0f3fa680eae2fe532cde635bb93439736a4eec99b8f9deb54e5d83c9b573fb7d59d12c737994a9f5fd337e7e80dd63e6a6f93595a6df468573fab2ceef177b33f898c71a9fca9d31a3ec065f44b241e220fbeb9fd121afab1c0d66132ec5594dd66c2addab896adb72693594d561a652fe99fd12c715418291f1337)
(br 169
(pk 3 4 0x2ecabf42b52f3)
(br 151
(pk 7 22 0x63a9d1f4d9b5fa07aa42cdd8d33c9b04c64baf43d1c831fc0c0f3301f91bf9c5786f496b59c595553b9cb4973c9519aec558a7d44d87ab25f86f523c0ed37eb09c424c6bd5a7c27e34dbdd2392edb71b782c75eb9cb4613303ab)
(pk 9 36 0xd329c0d54ace772656b53a8dde2ba6ac0e352a8d6f32f475de584fd8d6f5523305ad461ab04323e3e35f50afd43597715d8a86a135fd126a67955973cb1892ec38cc3fab81f7a3f75c5557d50b0ae9b6e2ad50c6659aed6b34c53af4d5b76179821c2c6169afcfb03a76e3ae2cd6b1cb0cf2d9733c77ebb08ffa04218af67ead300afef2c2545431b7ea7e47dcf0b038530b31f3797dc519aed44c5227f5ac948e86b898df71ba9eac2ce7d8e5cec9c57dd9323ac6cffe659cd429f2cff64abcb8d65503e0469954499e771ab881caa9a3ff56507fd514c14d970e5e9d6a859d4a9ab53853e37c508f6bf315702052d7564b19b28ae6b1d5bed375dce32cd258861fd941ed82bed6bdea12e5fb6ec5c5f4afa72644457f4b0b0e4746e1d9abb6f972d665c7cb39ac9a75b3fec55f53f0fc6bb6d028594e0f41566fe3f5523e2a4711511fa163962bb355f1155765f967eae2ca15c33cc4bf5c09e41f4f85d3b359dc2c265cd7d673c01f57a6a9f25c961a5506f53cc5315357e65d86838ca6b4f08bbcdb81caa3f73fe802aabf8d66dc65f3d50b1b9e6965ee981c7f8e038e12791d548ef942cf2ca71359c39702dac7f078fe9637315c54f563f9b755f983))))
(br 218
(pk 6 20 0xeb116984caeb97ede40ff642f43cb91553867bbe2cbb9cabef34c8bca1e63bbfcc8e5ffd4e78a9d3650a91f672e5cdd4757dc9e47974720a687f992cdf0bdc4ca6b)
(pk 9 32 0x16b03b4c43c7e25a8bf63f1106f9156df558a3f70f7cb1b743c4e612b8cc8f05347c4c36f502271f657087560bd8a2aeb1559472cdb9fd34c3a632aad0fc734c269b73c409d8e3f6dd39e112bcfbe2330afdd7236eca6aa5dfa8a6ef796b59fd5a73d868f8430a7d45c97276e65ab55d82984df725a0f5cc25ad541aeb4535c9726fe980dff199a6ca6e0b592c0dc3faa257540b6f5669b7c265505356ac56e81ceb45361a1f6710f6dcd65caac0fe71d7b31392df72f9d4f266e24cb5556bb2f88beee625ae91f0a61cfad6a5ce984e0e75b3871ea9cc07bb2ffe9de279eeea276f7a060a6a73592f9c75dd466f3c42bc5edb323cd7d4bed35db544e22e66afd91cd340d4e6d2bdffa6cb67d4623919829db1cd2c33b3e1935a6060723cea06fd736fab633259bddeb3b55ceff8e279fd40f03ba2c45aae6d32adff3ad9cf2c990893e28446d44baab53ac260708ba8d66f173bbcb96f0fc812b8ddf73f4d611b382c3c5db1e1e793cb1f9d26b2caa58e2fcccb7a887f53cb889cfdbba7ce206bb698e72e43ff4665a6631f614b7e577e9fd586b113d5dcef378881fcbf58475e1fca5143c4e135f09d2cd5756297dca7bbcf7dc6b2bde95687bca9f9db7f3))))
(br 102
(br 204
(pk 8 24 0x7e66773a4bf5bea4b2bd58e3e66cb0cc6dc717c8bf077e9e64e62e8234391338a5cab1885e19c4e135e9bc7dbf439e5239538bc9ac75eac299e61a17b746bfbbaba592d97dd0b2166e75c6cae0725d44aa351d557e6374d038d7846d3597dba2217868af39e6e74d6e8dd125e9288a9cf2c6e30f139dbd1f25fa8efa278853ee754c26c71a73e5c892afe2b9240f1b98c55c43f038d398d45fe70796bff3364e65537c45fdc9a6b47c270f)
(br 177
(pk 8 38 0x6f95d34b23d31b29f09f0091ce58ccff81c92f674bbea939b9c2f61686016a63a3a79755db9d4a99323af2cca30d585586c946edcffbb13dc7ac9925baf7977eaec3a5ef758a5385e06f1455df5db4c0d89d5319b86ac268e9dbb77fc4a055461c39bbd78a2988112e18d57934d9b0e2a7e56c1cab8a62a3278a59390678f12e75d98efe74e99ba77558cd6b73aed94bd62fd44747b64dd2d0caee7317a96b9be4b593997bb2d6fed3359e455c48e89d543f9d7885e553a89e4c8e2ac3aecf312c28c31950a8f4ab6146b39ff2a9cc45a5865c387b569a132e79c6fd252eddc5b234cbb2a17804f7c4a9987a829881da8ab4b199e5ceefb0957d2c7449569534e6daba9b8e254881c9f9fd04f60732a258eea5546131124c3c1851d58d68781caa357e88b6aebf7)
(pk 8 27 0x2f5ed76576642562ef6572595eef0346eae503c292c85e616d5df7be46e258cc7efd85e41bb54cbd5ac660eacab3d9858bb98abe12262e1a8bcb4366f7179c4e1e8737a0d6f5ece6fb95019365725d5985345ae6c57c956ee22e77dc4fa184e2bf51568794c2cde8a9932324888dd872dead0dfcc923fd057bdea590fcaa689ce635d389255b7d6d6b5388b1024b1a6e2273dace2af55598fba139eddef46625dad19ccaf650955323a875df79e610319bd807a312bf819e65d939f92c2344675613f38eeccb4d458e573f9e6c3d99ba2aef51b28ae7b30957ddee29cf64d8d7cbbd34fd5672df732a24fe490e7379c26ca70f)))
(br 183
(pk 8 36 0x26af4ef289f4854e5d87b0e684d524b3b8cd7aab2a9355c87997eff33bd2ba5196c9c354db90d613f4b9956d32e792ae5d2fdfb8b466064a9a359cd9759c6a277dc75f9b64e951d3e26a9d561a8cb9e71ba44e0d9b33a12a37e91d79b4f8de2a4a758662f25bcce627ab612adde62f0f53bf43586fb835cd3fec9379b2615ee9976e43ee5d22737037f4b935ee817869eaca495fa55f4986e93b8f453eefc39a6bd227e80c4e6b4f13518fc8ebb116fb9d9278dc4504956cb40cb9e718f41ade8fece2d2aeb9e4c5ca909dcd90d6131abf889931a3761193470f3acffb7430a31baf7ccb3d58b3a375d56179246e227fceb6e99ae44fd5ab1f)
(br 202
(pk 6 28 0x698dca862ba67a61c3c6956440ca9aec44dadf06d3987d5a7c03d4ec37798c8e371bd243eca495185414f6a2b9f655bcb2aff426feb7ceb099bee49ed58fbccd319cbf56a73)
(br 206
(br 195
(pk 7 39 0x468786dd8973d935cb6aab3addf5d98d3425a3a923449614532a9288d1c465406f0f440623c537027475ef73c076faac5c9e85c7c1f6519d64af64f1b91e3eba62f98f6338c38fb149e19c8cc38de93cdff23fd403d19932792ef623e918eec4f7fc47871ef458471f6991f3ae8c69e694238fb4e698a171df2371f5d39bf455d433e5cbe79a897cfb3aeeabf)
(br 204
(pk 7 25 0x179649377c6e773fbc89c79065a79332fdd2efb171af3490fb15dd39f5cf702f9d04379d592679bf82fdd06f93997cf74b79e578d42e845bdc3512c7271f6f3666c9f2cdf6fc72551efe488f7204bb2fd3c2fd452c5739368d40ec3c5164bf77d652ec44e4bba46e39f924f508ff313b149e8979ebb1a95d041b751b8b2bf36a720b0f)
(br 153
(pk 7 25 0x293cc5d73ba475d87b46374a22553ac3fd32ed44941b9139f3309127bbd0e544e6224a61578af420354c474ffa1647ab1ec9d44af3ad763711330c2f65421f33a49d2c7b07475e572732bb6a472e79c6fd2577d76ab09f74af25a298dc44aad3308d)
(pk 9 35 0x1244d4a6d4b56191d1998b83463af8144a088b264146ec755b4d7233516254b1f687412ce8303d5675895d7dd698fbbd1efcc9e4ea6926a6032ad1f9e1ed3c4bba2a878dda6e66e8dc96f3019f93d728781e719ccfa4dabc9bea23647514c8c17b1668d5b534f0e0d87fba0074752715ba17c109553824e5c91d31b74ee69a36874d3da8d587c5c41062a7a19fe6aa4eb2a69c3c9e032a69e1ff9278520a1a8bd1257211bf8e23998399e3bd486a022048f1689e0c66e50bfae03133f6e17582f31c1e8611d44cd34d9050095d9403028a5d7077f15ccafb3568e8149660b178744d2346dd787bd823e2ec5034744ecb84483e2852a24a270db6a87a1d7306646ceddbbbbf2c4995dd75c958ac3a8a1e14b6a47bfe62ed343c5407d75537ec52bba58b91b06d0fef80ba33d8a957f64e635610ef933d9cc07a7866eb13a1e37ea342abaedafe98592efae433b140d49236da4762ecba16a20d973d652c311f5102732782f4a5cf9dd9e6462edd3c844938ca8aa4e61c3c0db091))))
(br 159
(pk 0 0 0x0)
(br 210
(br 204
(pk 0 0 0x0)
(br 153
(pk 8 21 0x1c81f919b4625420fd1d11984f7a1965aae54c2a729cd357f4845e590f358376f93a71519831e8d636968cc551d28b62efd01ee9087e7c6bd155ac2a7e0caec90fccc066b466104c0da57e9876a3f41b74553decb95b5593c6ed31c91d7627913ccc725c970d926fa9d7627fd32a7466f223b0f15730e9f3271c8a9be4f4b02a08bdd1b5d90ddb74b6a1f84fa32dd5895936d58123136654193aab1beae71de8b9df9ac6e8502abb1ccf3b9c635b288dba6662ad91b19bfef643f4c573711308d)
(br 177
(br 166
(br 176
(pk 8 25 0x786d933cf31dfd92ebd7626b099eb29f03c571ab26376e06eb92ec3b28538a12edab93b84c0f471099650c662a66b3912d7177485287b841b4612f8706d6f0c353a4660f3a7ae3bf9eb6376e5be525c8fba0d4281c38a9b213eef54d53e0d98ba37092e8791db55c8f5d9084fe4591d8661dcaa6f3d8adaa51383d36bc9099e7f2d4d4d893daacea9f0a466ff87acb4e11657329fc0c45ce6478276c7a5eb9553e6c92ea9bbf754e2e6d9fc6694548e9e2a78b98b91a9c9fba3d6d4c5ed627c086b6e786b0789c337361)
(pk 9 28 0x4c8c60dde9a7779efd279814b82933dd0538603c9cdd358c5f75644f027ba0fa49437d1d1be2b81492d91b198d671e28dd15fd87e9754c8f194cc0a2810bd3a7651c23a93b53f414c409d67a13c7f03c77646615c6d072c91d8138ca2e03b60f6fb17b6062a42a901c13295ccf2d758a9db056f0529203b02a9bf87e738787fc7033b9f2ce6cc6a3f478fec76048e668e8df0a6097874a353474949e4083537f6d8e42fd4e9f2c66eb0ab98feca73296ced406c73acfeb901ea046d62a366f1023ae1f872e446c8bb398e9b46673ab0dcf2dfe5929bdb9b2c3b1912660f7492e4f0ccc38a471cdbca258e15178e34727e2e3f2d1d6052774362d2481b336100ca9ddd715307a397a03c13efe03b5301c185e46c35b59933f1df84c7fcb00524de1e88e7e491170f00cf47e4ba9ca953152051d4e8ddf27f4ea1ea975c4c79030bfec9fc93eb5b1d46a69d0996b1fe502b38afa0459c382fdd3580a458184c7eb3d590e99eebb0a3))
(pk 8 32 0x6f56c08eb9e87ac6d44b36d52e1d32498d8e550526d9c3fc309c3d8121e4e1fa0d580791dabdd748ae3dea55baa1f3a7904fb7d56fd698aa8b2e632c9049cc3bb629c2f22a359fc0e47429f65cf70e0a5d48e0beec54eafe1cf293affa21dabdf9d7412b91c724bb598e8c627c34eb7c07f481d844130b1743d7a4b198c2c362e425a7743faeffc7356c71f8db3449c0956c36f03749ba30af3649535be6f09dc86e6c912ade58fd6ced49e73))
(pk 8 25 0x17ac319a695c2f4534a2a3e92d7657bbc446b42c6e87ba8f631c66f64df531f94535408f601ee88845856b3b8f6999b28b74d59d457ec87b4a64b1bb1dc2ab179868f37ae0a75dec6e891add58e825762e1301d566d562061e3db280b5670aae1e650bf4ce91f849b039361f14c5f0cc3492acdc9ab2632accc9d4b648548dea30f7e649751ade5803d298cb25709f64babd8dcc9ef4eb4c2f1543d764b11733a58ba89b49251622373cb75b9))))
(pk 0 0 0x0))))))))))
(br 102
(br 180
(br 136
(br 94
(pk 5 17 0x7e0f97e2ecbe6a8cfc62c96d165f88f8a241cc382c4b56da8dcaa4b)
(br 172
(pk 6 17 0x79b5c8c0b1170e79f71578acc8f1665ff3239e623dac6b93639f8b34b3983ff3ab3cf6a2ccaaff95767)
(br 159
(pk 5 15 0x4a6d356ede60fa1238c5eb0dea599a1331acea963954f3ab)
(br 104
(pk 7 18 0x11acf1eebab8ae9dbbc81f35388380757d0c166555d4524356d06a8fbdddb849071667dd187c7eacfbc59ae96b8f8b36d01d3b703660e9b5ad8de862ce8bd7bf3d67099631664da26d1cce6a772e944550e4937dd243d980d0f9506a306fac4793eea6fad6039a81f31e1a8c8ed0f1b0e307eb843acd99a26d72c90c85eb368d40fe360b3f)
(pk 9 28 0x8f9942571a974ccb7cff81ca3e4e8b8263d0e23b3c59ad18bf45efd126640e62230380ff5f35d8816a1aeeddfc7fd2857d615d183391816f58566c8447eac7369ad7607dc2b626fb0748eb7d1baef1eeedd190e59ca88d1e22e73715984747339d446eedc62b32571eb80c8e89e6ff84907d8dc483a3edcca4e7f331d3b7086efd65db98f3637fc355f073f11d2698c1c3f75cddd44d0703f3137cc73c9a6b05d2ab3fb935b51f01c22e074d25e8b59d9b10a041f08bda937cd240f82c1fa1f584f54d51ae1a7b07d8ccb18bbdd46fa30c4d4076786a7b6fd1f35429ace2048ccf212de11440f33bae1b98f7d755b10ddb5aa43e62cf6a77dae802cdafbbf4e5eae65e646ad5339946a6d167f0732da1889b5db30d569e7b59a3bd8ca7e76a97c5a0db45b6aa25d32909fddc27d99d73b3f3ab0b39d7f3e8b514490957d99cd66776e6d2324d04ff35eb4b)))))
(br 151
(br 117
(pk 7 25 0x37861137f1bc063db89feafe3303a0db33cf38b2338fe03f4e43b7a4f86702ca8dfbf288676cd1cea616a99505d2e703b7cd53cb08df06794a65e273b5774e975f2fe465f9cb2ea4321cb66fe17c6f36e81dce3541664f2ccfff7a19a8816b667e0dbaa3379bff060701fcefdb7e4a923fad5d8cf4495cdf2d7924c0f5bd3)
(pk 9 29 0x9a395018d2301c2c4ef335565fb2a84e2bce0c586adcbe41a0615ea6f9d3ce3566433a9038ba2655bd3a4af3a89cab524cb0e245afcbae933c80c6b3c6166416019640fabdf70195eb6b5b9f172a9cfd16e9776ec9926dff9093c98412631c8c26219caa90dca7f74fac06833c95739e7eb5481e0de90997e44de92d5eccd5aad649a48bb7601e258f09b4f8f46ab5adc11ce0f61924995d89ce5c752e570120ebb664fdaa9ed680df25d2499ef595e5523c8c265f9ec27b38f6a2595db9cbf0738d6a04f89a999695d6b24d6f1c19f4c6318d8aa73d92f13aa389cf58d5112955ad63430481266cc1c07599e23ec548495eacccd1056aed613dd80654160d7b4912f386a2724bcc6582d5655bd62749e98d307db0a893154195c6ab584e13fe5a4893cc8b35d28e39c4acdadb9f1e0e419d5195e1a1a848354a1b44b3b7c066e0588c0c076b2a2503c352446198d5106abc1a9447d5cb1198c55efc9ce1ad514fe7a9cb2395cf6973f))
(br 101
(br 176
(pk 9 32 0xb6734cb67c54330d035b084266b0315712bc13edd5344af59d560d335498bac8af772177b9c1a4ec92b8ad3867a187c639a9ece5813edd35de067e33ec9f6fbf2d21c096f80d3459157b754fb1777d389c84deab3126a388e331fe6f76e1ad9f15bd03f3baddeb1c847fccc3e472baa88e23b2c478e639acb5bd88f6dbf31dfcdcfd52b9bd2e0d33ee123bd712d37cbd3f2bc7f062357016a3347f3125aa39c21a2703cffb25e673330ee6b7bfd8555adf1b2da19f1fecde5a5704a6b7feb0e29db91849fb2305b3ed5139ed28af02c29fd65157bb8a8949cdff19529db8eeb4234a8f974933db55445434fbbdb87c1aaf15e28102c0ff7bf99f421fc3e72deb24c34de5a3fa59a64965cec6d53bf1ed44551c3fac96aa4de9b559089c8e623e3053de07c6b9cdf653a7138feaaa937908c5bf4b96b5bbd61)
(br 134
(pk 7 25 0x39c3f06fb86f173a9ca947cc2b971b8c723d263ece576fd6cf3612387f5619a11fc0ef4c54a79885e666cbbee495784e25a71cbf58b89469366f5926ccb1ce6e56fcc73f4d836f59723beeee07e693466131a87e553bcce1ae932a3)
(br 127
(pk 8 26 0x178f32d52a731885953f56a99ccae9017bac701674b75860595c3f563543edd61a2984d34cacbb5c07cca99dd2c76a18cc3332dcb22fc4e102cae9be62ac3fce070dc92629f624f7b9d44de07ba4266502c13352737d63c0b32d6cdf5e9c467fb7491caeaa256384c83a4d8b957ae72395c0b7739c3ec3ff71346626daa299bef61fbaea2132a9ed2c2aece9a330176b03f4f0b23a1ac5dd2631b8a954cb711ac0e8c7b2680e663d21d1dfb01ee5710cf14e5f7268cd18bd7bef317a211ed614b9466a23eca20b7121cfcbd6f7487e443f5506607c727e7fccb8b98c9bbd1f6e2543299998c35ec40b884caee90fb1f95491bb67376d615d57481677712bd587e359cd6cca439fcaedd09b1cfdd54b3bc3337151f93cb5)
(pk 9 31 0x2ce2fe6c9924e3369aeab1aedcf1a79fd22bf2a9c0f73ea80588954b0c6bd0585794eec703d0742a0f81ecfb24ee336eb9c2622db553a6c42334a70d03ca7e96f2bc4cbcd1c94c5c30f103c716b929b0e4caa7c9cca0587c29f01d1288c2ce24a658fb61d4edd2380e9326bba74f99dbed455eab3ebd7293207f987f3432d58692a6b780b4b3540b8f927142a4242f1426c923f784909ce78fe76d47e4701634af799ac2551648c40f72a9f548fa4b1c724714e34de49c50aa6c4ae21d6d5e6aa5a696b02c4ed364cfc0ff484fe6ef370c6477b71c8fd8bc50b39fcc1f354abcf0af798ae9238cdb51e5f992489e6e76b8ff342cf8acefd955a67f4d4bc3054fd82d0b3148ea9ce666ab7a298fb357f5d217bc47e8a6c7b9f54dcf3769f79e3172ba5868587ce79a471fd5e13f7cb511f0583ff70a735549bc96546fbd2fae56392ba40f11467b))))
(br 106
(br 124
(pk 7 23 0x1681696c577bf58f3681677bb79ba4efc524c62fe4cf0475eecde6613db03e13a4f38926f796368168cb642824984805a13baf8a999f4cd5194cc7254f60489b77e2ffd6dd23bd4f511ecf16dbce6eb967d324f9e9ee058ff3621773a95bd16c49c9b773556892bf12b78b74ce1498e9276f8ca54f617e2bc7a81f23e734cdebf9f)
(br 166
(pk 5 22 0x374be423367c4ffb7d954a2d439e77379fc45d4e9b23ad0c076c076b7571)
(pk 9 30 0x42d1a583e25b958f1891d4e149520e98c7d2904a3f169d7dced53cb049a7c4091cf07c5a55ca844b2522580911763cfc8e45eb3f75a8192439ea9ffc0c52612fb91897e62582ce6412f90e9cce152590a1c7c6ae4a47b0c0b699cc4943b1f6b2ceca5add73f52dcae222e099b057c542de34d94c843494ba733f5adeb0e7aa5366f0363c9c69a1679fce5093024c5a219fe3139d327d766f4923fd999a605b1e463552824b59c9156a02cf2c1f23538c61293118872597e5791ec79697493233f06243d3273cdbae2271177fe99ce6d321e6cfe126cca6c248e6f9aedd2310263f94ccca3fb780ce7bfeccc8d6b4d81621d367e8633f1c598ba699ffed8a274ce709bee670d49c33693e3341639fc68609ffd9e17cbaf3ccfd33106255bef462e49a205818afd76191994de7f770fdc58e5a7967f33c6265048cfa859dd90ed37ec8c05d38e7277dc1f5f0effbe23bf48df5f94fd45f73bfe29d53e1a47de593ba8ddf702c96e3aa10eb322e69aec05a4ee80b249fcb37dd36df88919bcae7cfd2ed4e2ba66f17ade4eea33edfd22bd48fd82dff90efb8a9e645d2c9b03fa7ba6984db)))
(br 122
(pk 6 18 0x217ebd52ae96281efb8dd761383710d68d34425f3556a681ec211552097ee977924b57a064397735fb1392b1dfc7fd3152ffcef3)
(pk 9 31 0x11c3bfaccd9f0c92fe9cba14fa3ea93699f3324d0462c225df86177471bdc592844aa77ffa9924272c9313838deea0cb5e3b742fc715511e4a0bcff6fb9ece588b8eec93268869266790b9dde6d6125c4986965de07e7c59e967ff6377c68fbeeccb7e72ce6e12579ad64b95cf6de54ba54f6c5fb3f8e7ec1f50388bf88e7109fcf86b55fa57aec4eef33d0484440c161dcc903edeb2378d2110f665f99f4995fa81c46f44b51bb8b1f1ee13feef6e8fb253f3d60d3f256e87df7a494484936eb1444c60954a088482cfbf8674e90f24be1698b3267dfce6a95ac973db794e058692e573f98c8585bf024216fcff28271161964df6521a8f92e1388c13d816371e932b5a49ca0c090c78f0c66c39f8d24f65f26e8893ef73ba893a70c519f8128e75bd2a0b599fd53165ab0fd5bcc20704aed12fe1d6d609c6d95ba3cfa8fcbedd0499788de07b9e5a1e7d49903b7824c4c7b2c25aaf7ab897dbdba3f7b31e2657cfed56ebcc7e095dbad382f9cb2b965ca492b6a76f62932dd1f81bda50a82c8f342433f41bb2d56a4296a6132b9c5902db51a86cd0ff84e2bec92edbc8ebdd3))))))
(br 186
(br 124
(br 119
(pk 8 27 0x29c9b07c8c8f9129f1b29fbc84bf25a928d17febea15e523929ca751f24b7291cbcf0969fbc35fb20e8ddaa22dff38e7f24e711172b4dc2e71381f7673a3cf6e425f41f3b9eef5888dcffa6b2607b4c4e5abb0dc38548cc918a43a2395390bbd76993d6e55f0efc3b2e1a4a2583ceebef2cc9fcb34d925edc5c2a71024caedde1bfb165ebc788b9ee4b1897dca0b8724ae53f662478937ac7f8744e7ecc53398f256896ca3bcd9fb6482fa60aa5a3b73d932881333a6fb259a6d6b4ce842767854f713817e1258e5de1a64fd902eca05f4fc992232570d394e626642e3bdb3327435b1b6132e21be4bef3dca775d96918cb4eef37ab2d9764b3ff859fb99f2e356a9546cacc8faaf88abe23441d132af0e54dec275fdd)
(br 117
(pk 7 25 0x8d27d5de2243e455d48d1f5af9cbf12ca8962f03deb0d23c93056d9db7f4860bdccf21ccabcf3e9bf7d4cb07c721a3709b1e477b764c6ad3399324781eb4c7788b7a7760a88ba81f6e09d5c4440f2650524ee5b307dec2d7b5f)
(br 151
(pk 5 13 0x9b35ea434dba97a35528218ab95ebb2385574cf)
(br 109
(pk 8 28 0x12423f8fea57739eefe275b089ceab0531badd108de86b83a2b8df26368eab62827fab1b7f28b19244ea91874bce3ffc61fdcf5721a9ceabf238e5e7e487fa2c95b897acc7b9c4bd44cab42793cf3a9d2e0979fa8ddc47668b7e470d61c72658e77f64cc3d3859f3a51c98c6ee25e8d23f93caa9c24e7147a339c7fc93252e1a5798c99213aad647a489fbcc7b248dec1177bfb9c344e472b955eb0992e3932eeca75e92e9324355b85eb5f)
(pk 8 30 0x1e527f85762a1afef8c8ec1d33d6c0bf2a4363ce63fe645efeda67363df1a6ccf5b2fa47486cc81e9323caf2f4f252947e4ace7b20bb1e472e96d4ad897deb2b992315ac8e5a2a5733e097bd9933bb31392a9dc29b39acc197ab196a64a47ffd52151be1cab5734c932fb1b7c60bb323629615249db4bf2790dca530b2b8f4e155dac45934b1cf4c8fce384feb6314b47808ba3d2cae1a18ccf5625d48bfa6470df269b33cbdf3c4cca6ce17318acc4b739c25f5bb441a8e2724cbe373c95d504528524964cf70d1891cbf761ebb6fdb95044b3f8dd6df18a89644c4c1d07a6cb7a7562dbf69699cb30d12caf93bd9e32e5dbfd5b50c34b311703cf64cb24d6b33d376c414d29825a4eadeb3fe7f03c47aba6cab2a491b9cdec79e75d8996b79893430fbaa112966aa35)))))
(br 172
(br 136
(pk 8 31 0x37f4daba671aedaaecc856c5c269cdb65b64f2479db1cf3cfab89ff1b87ed58588f408a86ec9aa021fffe35022f0b0cd8917478d4028dd9aa58fe6b307ea8b37de44a4074ec83fa6fbe86eae23742d16b33877ed6fa6377ce66fa29b958ef2377142da7122ef4cb3c38c7479dccaffda6f27680aaece636c3aa4ffa1646b39660c1ab4c6e013fb0f6cc17133ca266ac9bbe99963aef63a6da649793f90bbbff1096cd876873754015ba93f5bf6b022e8ff368138d92013b2377fe7fcdf7161c07676580bd9c01ed237ddc443e611dad459fcca55a68fd933fe85b54caed32dc550ce654b4c59eadb4b0bf32ddabb59cecb0ee2b355)
(br 52
(pk 6 13 0x3c8aab315f27e515b159a154d064dbd0022a7fff98dbb9e6970554484bf55ea31a3c31ed)
(br 228
(pk 7 22 0x7f56e24b1a67e4aff6ccb449d1d312ecf565afd6fb3fb208087f8f2d65443aa72922e117ea0a9aaa96b354abf621c963a246a5fbaa673f8554367599fb75559e68bb807ca804fd7a0cb670b77d6c48d76270ced52fba88bb1e35e209f264b26d5d89cbf9228bd64bab5f87ad296b1e352fc533fe85966023b96e363715cf80269fec8f5ac33bbebb7d9159a15ed)
(pk 9 32 0x16c5ad56d9d53432fc0752c35ef1b9677fdb51668c6367ea95d91ec9138ff7a8925c4b17ec94ca11aa0f98bea96366796af5bf1a1debfb1cdff91aa0e987f25d5bbee72f804e3155da5a92efb25587254fd07f6216944e5f99592c769af46a7f550af50038dba97b52ab63d4485dc31bc954fc95444e5faac1835f25ae713295eb5d86777ccc98becb40833a3dd668bf636264bfc93656c402bb1b8c6fc97f7e2fd8daedcb1de5abd6351531b9aeb9f3c8aa3cf9b8492b62bb2fc557f2fbbf9ffd95d04599552c7f99cd5013c834d336245c75d5bd3ca0e87957552a11ffd8d58ec36368925c4a56c4f2d05d5d99bfaa466811cf3b99550241d211523fff33e54dff4cd3418fa29ad897d8abb729709ec9cd3414dd99668d9e5b1e27751e5ba90bf5ff88bf99aa026a951568f0e79e9e73380350203a103b51be87c42a9a07cc6a630d3fe8599496d30e789cb37fed))))
(br 123
(pk 8 26 0x95e67a636d4630dbccbf717391d0b64ea9a6cba333e751328edaace4ab33f1fd023f91833a953f62a4e036fbbcd5639fa19ce2a13416e9075924b1391aadd91bf414ad35f097aad0c725f799b8c97fe6e5f23d963c9dd525f03b6799ad023515687de10bc9b2f6b686d021786b756728b7b3a8e3fb1adfa140a673642646e52d0cf60f97e3592034b3fe79fbb4d0b2fbbdbb873ff49)
(br 60
(br 184
(pk 3 3 0x65b0e4971)
(br 228
(pk 7 23 0x5ae692d0f3c8305fda6b751f9c6aba9a50cffa6cc5d76fba88f6be7fe163fe1f0d64d3daf8beaf3fe5cf38dd41e118057d44ff86ab98b81e973f4ffbeecfe48fbc2caf1386aa646ea42c3ec9e199f99cddc43755)
(br 109
(pk 7 26 0x136118098de4dabda268df6fe5f90db686572d60cc6289b9f9e7fa7661e15ed7926af1355241fc3cd64dc796d54d0d347eed71da953e47ffd935d50f4ceabd0210f3f53a6bb4dd576703f79c3c9709b1e6ecb)
(br 106
(pk 6 17 0x19f34fc2c6fb3b23d33ef66ea964c42cddaa4a5fa0aa4eca119fc985e765183742ff87e2b92d0967cfc5a9e6cfcce5adfdc5fb38e81)
(pk 9 26 0xf2c797e68642d16b6b9a131ad8ec967c5167c5487a32d69257bc9e7bcfcfe7b224267f1b30f07dc4ffa2d487f9919e6f6249567c7395ea65be66b24dc82f34d1ce1ec764b8b2c2d15ed91e7e1befd54eced78f3f0a4bad0243969539a42d9472fb33fe1af5443e69089c0cb785ca1fa5d8e3de7ccf8fd37c954dcbf4b1a8558597dd7f62672324d0f79b6a4bb3e57bbcfc3ff24a5f95484f60f38799739b84d8f03152577d5a96cddfb586fb567e68d51a2b832bdde552fc94f736c90729aa99b936254e43f244e4ac72a9ecd5cf80a4fcdd8e7b4ce1325449545e9635b389b0f413967f099990fc841f5d86c3d92117824b9b8ffa04b5ed5fb4ce2a65355559fed10885da6fd56d87fd4f6d531e972d61b9fbb5346b16a99c63d0a6899e7f611ba92f9b1113362d5fc8b52aa6ba88b5f2c97edaaeafe5a3576b8e7c6fc8e5f7d92bd8e554db24af6cdf5adaa4245ab7e2767cf6963a9e67b8b53976c6b636ed9a82e245c466376c4df285d5da35659aa4613769d94ce87e810dc131f9e509df8954325c37cf89c7dba8d5da238786fd989772c7b0bcbf415d92b844e46c0d346aed43c7de6c53391e766cf93)))))
(br 228
(pk 8 28 0x838bdacaafd9d650c797f9603a0d751a8fb5d97fdb8375f3d928683cb679f06baa2a7f1e97d0f03e275c9035936b2beac71cfa6aa040f3b299d0b2bdf77e9b2878197c26467b77bb864e817781b8c2c8da192b2effdc27fed1abd4be069a7fc966c84c8dde7bc98376315f4ef6ec777cfe1b91a1e85bb4974484ece55716485273373f7258e43a2980eb6a6cb8a167184d124b9fc7bc9b0c7a5fa59fb7767cd642d1e3ff7b1ecefcd2361d9cc7a13252e25299caa7fc8b9caa2efaec0f2fbbcefa6dd)
(br 24
(pk 8 32 0x254a1a0b50e39fd51c6ad2c074d98f99f416a1fdd5e5a167b01d3663ea862541d3b50b7938d599f77516cb8962a65aafb30a81f3aa7376aa58e7f4c8da7767c96ede6ad2d9dbb4d977960face2a3580e9b257768d4f685c5a895e67f00b74aa47bff1cf1e66af1698d6dd01d364f697a1bf417a5c4b57a673544b2a7743c0247873da6fd264beefb3f35de4dfb81919a1bb2151dc0f1ab747a34e2944a2a76a58f5459daddcb896accf92e5fbcccfd117f433366ed4c837f4379a99c0caf3b27b7791a1e7e13249fd97cecbee5781bb42f1cbbd0f3da673648f2613)
(br 20
(pk 8 40 0x24dad295cd0e681ec9073ab150be3e9635bb5c75505a91e2a8e7b4dfa22e764f623c796453449fd5cf5902e12d9cdb5f99da263d93d7e82996bad5d9c3c9bbe9aa83a2ad1eec8ae09c3ea044798b1e2a5adbe2d734948962ecd373999623d94d5d0c44c3d8ebcd9b1b05332ce6ecd5ab84cad0c0505a955fb0dfff05ec743ceefd77b3e06c726f67f154fffb0fc1cd845d34f6ffcd5fda0b52a8f78e37f43f2751b8aaaccb2baa477ed33c4bc72d7def3921c2840d17cd13e4cecb1c9aee3fc4937b49767c4d767ca88ab43d3b6036249ea89c4925e8625c97fe0687bcb1acf323dff92f93332bf7ea9d52ed3648cec9ec26d3b388f35)
(br 236
(pk 8 29 0x2656e89b2bb06939351c4bab236896486c7214fb94aed24b5d496c5e16ced6f2ca9dfe224f505fda37d53da0b564c3d64c348eeaa81713da8b3b56d1e364f665ba91ee2377fc10bdb54d965dd6d6dd06c7266aa8b23dc4d60f2e17aa152cb91b79647bbdf785bf5933fe3588176bab7475b6ab0e79ff6eb64fda8b1b1712d6f2c976804d928b09a6723df764cf61cfffda18df63adac85a5ace2704dedde82d4cb3f4dc358e5446e3506e7ef659c04d5edffc4bc92da3dc7cc0035617bffcd8997937eda1bb5bae24951d30ae5b4bd53b4ab263555)
(br 48
(pk 8 30 0xb6b6fd8a83d33a434170cd8058ee2ad4f24e5aed3f0dead924943cfe411936362f4ce7e1cf2e9fcb50f79105e46e3fc99686fb23dec64fecf6cc9950f32c54826e99c8f42965ac4a58e6362acb2fd3391ed5062d6fd9ff281329497fbd509b1b009d9791170e78ecbd96b88dc7bed15cf812f56d6ef757de3ee20165c8f20e873cf646764254b3b23edbaed07cd93d8f2fcd05a9180ea1ee27e1bed33e860bfdd23686ef1170e78a9d9cf996c7258dc765bad0ccb7b2d54a1e5b06258f6bf33cd5f25aa97143dcb16b4b0fedc12d613b39abdb5022dd59ed5265bb46e7f3fee271dd0d54cdac8f009fbb3bcf5d91bbcecb8f99da45c7bd0c7b068287bb87eab67dda1beda1a1fa635)
(br 92
(pk 9 32 0x3f1a70f3d8573f6987e63644e9a3c861e13cd8899e132b1e23eac3ffde4c79e4da7e4049af9dcba8a637d97e4a827673622ea0ec3d8f10f462f7509993f2a22b344dc991e0c1e46fb3641b1b120ea16bb1bbaa6c9b790097f1770e4cbf34f25da2b9f11eaa7e88f2fd5d50cba8ca2d6c59243e1643873cf963580368f2e8590eb5e9902137660b8c42fd1e45cc9c788f01328dc23ed6858a89c14c4a544f67379b7d76514c47bfe10772665a812aa5883bba0c6e69de89c2fe6336bee1a37878361fc1b87e864b81beed684273f1ffd6c78ee5adfeac3fa5953ccb673496e12a42e66cd8e273bf906ff91beddabb7dfa8a27ee11563c96aa0362ab0bde5bcdc2391ad2da1fec5f95c430f0f52c55fd945de6c550097c4eab15cf8944ba2eb927901ed9ddd5068bfd994f6443f4cf68f0dcf6555be9d939c16a3c83de6cb)
(pk 8 35 0x3cd56ea07b8b2456ab595cfd56820fb3e5fbf4f64539a12f546fb12bfe6a9ac266c84bd5f33d68f1e605f5696efbaea84cd932a1f67157c7746c5f77791818ffda82d445da67644b6b24cbf79a097c551b365fafb95eef1cfaaab01d7e9b2962adc755a66cb75074e21e5a52bddfe45504796bf37507736233e253f28afcd962bee990cff1d57dc1e57bbd50c4706cd977e9f1ffa9e6e2ea0111769cd2d733904949c7a69a3031e5b881e376e41d766c93999402fba6769bb9e5d9769c4a2da655030ab452ced0120ea6723559d91784de28d8379705e8f43cf7a183f8bccff95481aac9699c79e7ce4993b2858fe8f25cbe3626cb1e82d42646ef43cf793)))))))))))
(br 198
(br 153
(pk 9 26 0xbe235b370d2fcaf034dd843f062303dc58735c55de9b97cbd77cc6b6c2c99665efecbf26769f1ab389f98701166aa444797025ce0e2feecaf032d8dc693879ab37099e488046a5f998a38b9089c0f43a3d66e0de7bf679b671ab3cdd39301ef59f01e03c4dc46894669b6107fc58e1300af59fef956be13a9d365f8d4c60dbccfeb6bdc97b0036fb403bd91b75e46e3de180ccd923dde8d33f033567ca846893f8ab89ae0db4c88ae2a359b1eba4220d65d19699ec7797fe1cf35dc4fe13c989b0d7388fa4fc1c034fd1b4dbccc78747daad92e7465f26c4689fc4e13770d459f4b2e7f2f84c55761b4e71733b4ed166455cee7f4212bb9cc798385468969ce6517fda041a8e9d963cfc3fffde796635bd82ce6fbe913aa6e2c3153dbcdeb699b84a1afd211f6205c5767e1f910ab8c7feac7a132af26c3c38357f0f)
(br 159
(pk 9 30 0x96ae1e20d71be303deb24c490964952d530bff5ac35c5d721d8f420d13326d92e06571181e47f14e96d4b56ebbea75dcd068378bcdbaa724e7c2aeab74ca1575445ccab6ddd0fb421cf866ea1dd0e7ceb4e28bd3fd9c259e18620dba10e29dc439f0d6ea8a08feea12c2110103303f1489f8c2ea75c904a8b76d87fe1266b6d363b8b25043318de96648659852ef9c3eb3686b4321f3e7ac045b0133ffb70b4cfca525eb4c66e5245df21c0dd40f68611c96ab770e4e77c85455eac0e26c9b1a0eef10b7ad2807cc8e8cced063fd68b326350ca5366107107550c6bf78fe45839fbe90b764075999403076e899e60dbff6fb8f49126acc3b79c21b6ca9b892e48c7f79bd8764f57b268fc667ac933cc625db8fbed2bd52fb82ec79fa6c2692bb0e5d20ccf3858f330fe68129afe0e24f500f35bc2b9ec1cff7a709eed994b60499a0b0e99d8e9bab3857ac21f839ed61f26bd32aad34afa62f0fe4a45c4921fed844024285acc6af983f69c57624f9ad831ddd90575ad667722c78363913a166be4c1a03cd7b124b7aa6f133beaa29ddf0cec771d5099962cddfa8d76ae1d570f)
(br 165
(pk 9 27 0x2a518cc9954f9b59761aeddaefe27b1efa5868936a695eef2a5195c121373b77c86ee2556e9182468f69a13768dcee46cf8638f7c690cf3563cb3eb36a86bb71cbd19c55dea8b0f5018d71a0e37e7ee104b258f32a25eb0986e220932c0e90dcabd3301cd30bb5cc2d6c7c5ab018683ad890f173e9aed06cef4ec8080d56dd2caa65f30b3e07fe86619bd8b3bd65d8f5b67cc20d11631ab8ab3ad661264125577aedba46945ead6356e9f83b966c611b577aac77298c944a0efd0d76a4997d302bc162ea9540e632699b24238b8d7b7531b8670c70c83ca4dbd0675e98d925924b75ed9f76950d4ba6aa88d533ba8a95cf6373f07e957a0f002667b0cc7df91ee4c571b7f64d99a8d5994319fdb0d60824a561aec1cd5c79ec6eea3c85ef4cab73407b08991283f4c3f03186ac1351358d492f3daa821fb1a4c19eaf68bcc5cbbd5193e259ad6b6ed116a954c27cbe85b176183a311956a8494bd27e1667e46d0d05ff913a42f76f50d9d508d4c31eac9a1646d31ae686d155049519f8abd5346b658d76ab983fc55b2f8d6cb9d97536966f62d7aa26d186b1cca259ab31291e862211a518aab4dca6e3afab570f)
(br 183
(br 136
(pk 8 24 0x7464749ad52d015d84c59df9769271b55aea9f6189d1f453699ff1acaa59ba46b246a9544ea731b5ca87e592161b259747ce35de4c9a5ac7030d39623013bb24e3155f354b3ea1246bcd4e79cd756fd96c38764339dcfcdf433beec7bcf5d9bed9fc55344d858a86fe9aa0c7669c475184dff832e3d08691955d76fcffb7d09bcd966e3face9ac932509106845e67ec3ba9a9a616735da76ea9bba8f46a0773)
(pk 9 26 0x74b54e972b0bcd047a11592f9df97145a4861ab09487ab4239e490ed397c34ab06791884c870397ef402199d26fab03aeccac3fec63a53cd59f8c3b0e98c25fcb94e96a925e80f226a63b4e0bb49c2cf786ee987410d3270c7a8c04ac8c3c3b9201d389f0dd9429768fd8619b3e90d76b63f30a6a1192c75fc0ef474b55df9a595eaa445c42cb6864db6cf973deb087a71e6165ddade23e220f230d66e823453a34d32888fd86dfa092d6f5d721c55cedca741fd977ba6af6a4f530e7f7eada9ea603afcb3fe19dedd7b35aa82493afec7d80cd909bbcfebb231398ddac353e5c6ab7b8c493d698c3491eb5c4967de4dea7ab2f724dd352a24ba894ea2ef9cd31f0433ab6eea8496bb0e4af3513f3a80eb0e337efa406b6ea2719b2c6b8ae0749ed2acd5eaff994eae90d0398c4e823f3718dd4d535987874cbedc493b2a26fd315c9be4fe3755b84c68592ea2d35da0b090e9e4fc37262f))
(br 84
(pk 8 21 0x23124e393874f5c12531cc73f686af1ae7dad9c455760dea82f2bc17f93708d347a3ec5eb641373be3c70918dc5e77c320b19546b9a8fd827ed28dc9dfde5b9e553b95c26b6242cf904aba4c9cd47c179f6ed5b61f74cfa6da6493bb08e1016388d862b5c1a3a7fd2406e59b0378f38b79935f1bed953617b1f73f1aa35e2d712669ec7b0d9aad91abc414c8b1dd1f719377d09d8635bb1fd8ad35398d867b2a1f8fbb5d1aa9bebfe3f754f68e8b35d955c2053ed3fe0b9c622daadf6d8276be1cbb2f8d45f46270f)
(br 166
(pk 6 23 0x3ffb589b896c6aceaa9b98b6a483a57b94c6b65f611aeff98f4959c2bd5e1d0f7080455be8ae5f5b768fc023d3ff93)
(pk 9 25 0x6f1fde461f574aab4f89fb117be855eaca04faa5424c38dfb1c97caab4d9623e22fab4cca09516388270e49025b4c64b339ab93099184bf94dbbea7413be6a95e2fd00b4c4e4ac99b8decf92e462a064990ea91fbb5ba9b41b6ebd722796dd47c8d338dcbe7ea52578849c2122b69408849fa9dd2c39283395fc4b443710ecdba487093312bb96cd5e913e7eac7511df4df48b61ccb7130e7495d668905c6aaa687a600a48aa26470f0fb7567c84ee7f094f9bb0dedc0f64c92b622ef92cd046675b416b562ce1e04c7c4a42133f89dd2aa26848d6e53b9fc6a5574ba9999f478f0b5cdd50dcfd33b0d1f25c261cf025ca668786e5710fab829ac784d86b3025182a19bacf263561d70b437fe3f2363c4e8235b1c136c43d67da1be99c5a67543cd6875ba3503f0e2f1d47d89cd97e92b880ac15dbcf45fef74dfaa8788b9968fb0da63ef6f26c3e5c8267bc9bfea2155bbf9f024ef7ad32f44a1383a69dd8a72dbb94fc44e79bd32909e4dfab2663eacb75377d7655a4b4dfc41b62bdc38261984aec5e55ab82cc6a4add19a88bfc96b4dc4af5d8dee6ef97d6c46f0924cd61)))))))
(br 178
(br 159
(pk 7 25 0x710966b3efe7718727a965da498c3d212f1073ee0274a64ab4b15eea7d85e43fb25361836637491b25d9f259657a3ed52616f31ff419d440e75337ad7a772584c18edea595e9b58ea977c0f031f85e0725c9c5ad2bb4af391edc5e34cf9d5c44bf3ab132e295da4403a084d4ef325f6a88daa217cd2a90baaae1e0afea477ebdb933fb31bd60d9654e1a87bee6b)
(pk 9 27 0x3ed977dda1b0d9254c2ad41b76bcd93639db0f1ad7a4a0dc5edd43b3e41ab548d61373b1e21dc4dca993bd05ee23edce290c26e94e3df2af1c2099bbe7e5cd212ecfc2ac203a277e2df4260e04bfb17bc93a6aa6a22a570989b3612addde59dfed1ca3d2abd77d8e4a7ec5e139ba69dc246112b755217d585668955c179872655e3d6a1b40d7a22e4f8f428124fb5c2925fa41352f1071fc2812ec1d8f4d47dcffa7e9291ac07a99fa7a3b34776a3186c277297970f1a254487964fe5d27ea261e473f5b494d92f33f616444a8f9458f4ffa5aaec96ade4117bcd923edf71bea57a2287f50fd032b04fdf49ba2f5101cf46bf39051c1b6a682f8c6e597aca91ca9c3c238f258679a21ee27295750ce7782cfa691eecbd75f301ced3b76f0f3fe207b19321abd70b9d52067960925a68c783333f7561fbb688884d9f4a2398dcacba6cee4abd612bce443c36449385edabbe389850f7eb9c12fb96635291cebe6859b4711ad666e71e9a7))
(br 184
(pk 2 1 0xeaab)
(br 161
(pk 1 0 0x4d)
(br 214
(pk 3 3 0x2cb086f5)
(br 124
(pk 7 26 0x791bc7521e71293812da57f9110cea4933273604e2e4cf998f4b3abcb07296e50a4bec32bcde273b9ffa443f64398a7e679696ac393215fca6c0f24c5e217d39fab1ff9d44ed9264967965784f8be62586c4bda957a7da188c7c4a9b4e64afcea34f3fd71)
(pk 9 29 0xead0c2f05e4b2fba5e4c754c4a0495c8d598b529ac6c993c8bd76578290bd2c595f3ca3b9dda13393a9095612bb1f66b92e825f270fb51037e852c33fec55d92dfc0049364e3cfe7fcaf76f4838de6d4d5da3e471f6a30f2acde12d5e7c02135d8c4cf54819dc7a4ade4e89639faa3364b82f74b0fa8de1795e4c9658647c5c476338838c7ed77ce3562883cd21dea131ec3c6f74b0c7e4708a5852878dac63f90e14ace2884e911f424427cf8cd4ea9ab10f69322cd6b55c3c293ae181f24c53f62f395ff99d4682f0a217aa7cd9e72eddb521fd40e095982f39faa1d2bcc78b82fe24bbd63793f9b149a34dc74896ae719c217f38cedfadb179289b8e96c89826e72719fe90112e6c2d9cd3184d7e2122e3172c3c4d8792ba910952c87cd471937f0994a689537299cb17efe891fc3c7f22f5b4f8b3cb9cfb45af9d5622f2373b71724ce339c044b9b2384c0af45ddb8b2444e5d3691754096649bd63f63689ed3cb87c533a5ce2593fe9ce892396edd8ef20e62af9d4cfd5bb4e41784f98ff8d2adb)))))))))
(br 180
(br 84
(br 166
(br 169
(pk 7 22 0x3bc8d9203c29baf48e13e4b6fb778ab8499031a8baee03cffb3c2772dba66c731e3ec4c1af782b265741098a8b2af034d12bbdbc77a9dffb66495e6e84fbc994d0f86e066f0789767d44991388b07c0f1b72028cf35b93d6de654388426470f)
(br 136
(pk 5 19 0x1aa3a7fc952b889d1f03d4e3ecca7cb07c5d47cd4cb6b9b41bf58f2321d9f)
(br 134
(pk 9 34 0x794aa2eb58941441448e55aa5ae2eb3a8f909e4be4d4790b525a3fbca4d28651054743f855920afa22717513cf3dd29b4f26ea72ca647fcfb33314f7271e81499c5235492813b27b867539e528467bf937665219a048e312bd74c54f3cad5b33c23d3622f340945fcbfa24cd338f5971ee7d83cc7f581507260577de88c06a30a3ec85971166bf97ac4c1fd0a9c0c34953623d9ec74144bc85437884f8f068de73d97333a2dde458fe7da480780f6e7a0bfa43189268979ee1778ff8f13998f426f5af72403d0b4d8896be4fe5f4daa71283dff14e4ce2f8123f6c07cd278f44f5397e3df6e607cf314373323e35f20bc44c9ae0799e61f8b949e3d5b1ab3937fa00f6bba2c6ec366528672124cfd3933c0b8eb63d4701e6b9289c37f4093c191fc523e45816de4cf2628d21139b4b2a72e952df78991f9262703d81034d0cca870433e23b234824586602d4cf7953a73c7a920564cfb3c981629fdc457579a9d67376642ef63926671096586efc9b9)
(br 124
(pk 0 0 0x0)
(br 127
(pk 9 27 0x495ea9c2bf148e3715333b82a3ecf3d1cccba370371b59d0b2e91dba3712689665c44cb30d3337dfa5775c27e376747d9323c5dca310dc54fa19a4f95d679bc088c0f9ab89977a06693c5cfd0a7fcae3d07d7a371f76ca9b58fb3811bbf605ec4ae9a5d08ec5ccf74b3b2c77b6bd5ac7db9f91248c0b1f3bb32b418be04cc471a7f1f56b1f6e55ef92d2bc13c8df4a03c921f3f3891d27c54f30b32c3382be5c66cf73026ea720bb9bc374933c46267917e3c37ca70df25f9ef8109ad84e4926c4cb233def4bd729fdbc9a2194f6c4ae2d2a3fe6e249f8260ff58df3747347d1cf3c9e546e791b92c5323ede04f476ff1fd11c146fe29262a71187365168e2a279c8369cde1a87c2a6f1c83f523df264fae67bff813141e3149e09eea3986c52530a58cf707c64dae1ac784ca8f3c2f6664d8fef315bcd0233372298dcd71be45bf47ddb3ca6c3941470e5dc4ce3904dcdf7bc0e7efa9306f5cf2de70b3dff96a0c0bfe5d6be29b47ae2ef1ba73cf965fa9c4b537fd24fbd956aecc7d99e0fbae1349b9)
(pk 8 29 0x21472e8629385264ccae67994eb87beee286625c79b53b1b0d4e433a913819bdc9721c56ff1d27cc79b3f50edfe21dd3666c5fcf2b86399b7c8737f2251cbf20579b96657a5fbf5bf2bbf84eb4439531718814fceb13f791e5c8e434ae719e41adc9fb4f8f51c6e5c953cf78ffe5c8fb6519a6e88f9f83e7f57926ad59959dc46e9b930144de3c2d67f27d97f1575d18576fa6c9325d05c4f36723c4c6e871e3c7d4e3718eee7d98e930dcbf70bbdfdc4cdfa2a2bc4d2419a8f91397ee17d97ea434135d14c8f21d6cff9cceb2d3fb757209deb3f9218a8f91ccd4e1a9aef231e8e4933f3ad6723a6810fb26b6c93284f1e6f))))))
(br 136
(pk 8 29 0x229b9a085699de7e423bd39e0f9f93734ae07ba4be0a3cad3e81966428c0fbfe0983e8273214d2d1ffdc1be7e73d33fe941b4197da1b7d4696afd3fe07daef2422ed19f9773468e55384f4cee73139664207ce07d350e0d5e429bfaa0d4d2f90b79be81fa7bb1a473ed05195d2197e0d4ff54ee75d9675dec98e26650fe6ceb07e8ccb8f39c1f8f85f033edd9b7c83a1fa7edfd0c548377a3ead48ed511b797f8123e63c3ff717e245a8431ef96030bf075a1a337ca9ef47cff9966b9529408d0d69a183b388f8377fdce320eb542aa82678aa87ec7837dd6763b9de647a69fb814914e09b7d33c7ebb3e59dd041bcc3e79635d7d67249be716f63bbd8fb9)
(br 151
(br 134
(pk 8 25 0x18e7f2edca8b9941f57bccfbb7c1bd26591e5da523144c61ae2fe5e603496a180ff67113c11951e5d0689e0fa403d25fccc1e83cb8238df254062ce397586551fad65724ce4e901e347223c7486bb23cab6c5cb88aba4aef5bcc7d18d5fe48c935db087f335a1304ce2667f06a3357a46513cced8372e196ed241afb955c609b8b087a85925e60d2703cfee3723a4fba31a2744b2e74e18a98d8b8c40784d265cb0d74c7954fc493fad1c576c5c6a168fbcc553c197282555ac0f189d38f3f95c1a82634d89d2455a263d443d73f227e5c4f5a19b08358f65d4e479ae266a8fb35c6ebbb6af0a0353dc44cba3f25664937ad04c37a790b46aa42af5867f2e92bd63fd3)
(pk 8 22 0xfef323f9188e419730482eb5e81f0a6f9680cf35a891ca8b92679f9415af1e2ce6619837924a0af4b4dfc70549e636eaecb43f6c1f524bb39515ef39e6c279069b4ad4b376156773829bd6824903f8f131121f9b8ad7cf09d6b65a4731f6c4490a6667fc0fd9cd0f1cc7b7cc7c1014f8a1f5438e3c45bb30a7d3398f656fa131b8335dcee11faa57aaa7e829b9f0434993cb2ed6b1f4c0df26f5ead6c701e0da7d8d6198f3d2d062a278f4e429c6081caa833f069ff4c0ac2151ff38de1ae171738fe8a3))
(br 161
(pk 9 30 0xd0cfdc7aa5a6611e41aa55534fe1377b9ce7b959c1a03511f8e5a6cfb9c3fb959fc8d5e284e299da7c20cf02ca5cfac6569ae5fc657101db4d5e97492e17acfe13fca6e9befd70de667f1f6cf8fcd7248e7f37219e4af77d1fc262674d69cac0b4d7b0479331faa8265cbd666eb1fba730214bf50b61dcedf56cc09f66fa9e1fdb369f037f63f5dd387e84cc1b8d8e5950dd67142dbf411fa2d55405306e71fa6ad6cb157ee216677213c787ce207c2b189eec452d361a3e719256b1ac931f8ae7368992a8cdca51e738b6b5c655f4c5392c832d55720cba03b5b24d7bb3956c67eb153720df239350cc9ee25cf92d858925509b4c6ac9975cefd0cea764ad816f5449c5bb72e524335508607f25a6fe4d06e2ec9f3ce28e3ee498d592590abe69934cc9901fc79fae40c6a132af7848262a82736018a58ac6c6bf48ea70a63de608b399967132eb2e1279613c91f9c09cd3fde866839208e342e99e467eb176ff9f029557c4d09239bcbae72fa13ca8a9d970534c5539c796edcbab59fa3)
(br 182
(pk 0 0 0x0)
(br 116
(br 134
(pk 8 28 0x2bed92bbeda6c0b896e6c7c14eb1f6e701a8f293166c57e4cff9e5b243fe34c357a48a3a0592c9b9c0f5174a6651288d2a1b7c0dd026a249368ddbf435217d29e2bc35e5cea24a27a103a06fecce470dc8ec0aec95ced33689b06799dd7e2f5b260fb4cba428fa79a048b11dae5da4fdcf3caf0fb9ac9a50dfa3335c4e1093ddb0249f32d6239e71418f5a63f7e81e354d3931d8af327e5cc33a49d4ef35f126125cb79e3b1efb85fe3cd89ffa3971210f4db3ec834d373f25a635ef1de33a94d3f90b24becf)
(pk 8 24 0xd719b1e7d857af819fd449ef2c5733db98792324cf1e395cdff350cc617fbede99dec9519b17c8b1283cc7976e7c4715f3ec31ccc2abc7f9a19a8b9d78a5b619e66662f172814d419d2578698d8a9b63d3c858fb116dd0537984fc87cecc0cca759084d5aaa58f490df14372661335d914f94b4fbccbeb747185985e6dda25105c7866be19e640ac789f315374ce54f17c9f921f239e5e0464e3eeccd76f835715b1ca9d45eec83a1bcb5165cc1aa2e5d303872787cbb47728fb3cfa7f4f33988724bba765ca7c503ec55147de797484fb2683c39b021363c3ec3066f62fce27897026323aecb29f317de58beff8069bba43ef2ef279b70cc09f661b7b98c30b871263ee734ff4e96f9c72ff7))
(pk 7 25 0x37c793d93387ae09c0b74cc14c8594789abcc3e024cd2449f07d20510c6f39ccff4c7e7c19f08c58e0a873a724c54dba5be19b27bc6f1abcccff7e986f350369f65cf74d9977a1987b8d51096106b54765cd36e71ef7a491af6765d04859f63c4c2783da6c7b24944f1acbdb)))))))
(br 166
(br 136
(pk 4 9 0x3adfa3f2a1b1cb58992bbcb48f)
(br 112
(pk 9 39 0x213ad99628dc9323a9d092eebad9a433965b611866b746aa92cccb6510fac542f267b905ffface0564ad21c7f7af1c59132f884cb5655de8b4fc05c763d673784c1842328d37e2bf567144eeca8eeff204bc5dc286590bcf327c370a2703cefc9164fb3cf53f849de3398ef59fdd4e5baceb56257b8c7093accb133cb4faac991ac0f037ac7d85edd54af46ad0c2642d97670842aad7cffdbc7fe857a9ac226c4c84eb028497c7eab21c6ff24d90e49ef8ee187f138298e0d994a5fa88a9c7a98f770274bc527dd4bf790bdeb2ca88af9e23a4c47358df63c266168665babd7670124e7b90ed3f9209ddc0d7c03093bcd024c95f89cf77ac1f55b4f97c3ba6c419366b1efba0f17d8f49f7ed125e9dc4d8a53d596ad8c5e41437067f6f1846bf57ebcf3eca218b78255eba0bc62ef70d03e0d9932dfbf263ad9f98f90c623ce38525aabc9b7598fd4775aab1e7afac5acc9de693584060aba2c9f663af9577ac939)
(pk 9 37 0x2ccc7f20d4858e0ae2ab858c713302c0830e78a9c87172f92e7b964af3c83ee593bad706ad77155c5a9ba427fef47135779f91d1c44cd6605d6ffc2add10da1972c20d6e24a10de533950c72267fd56ffc8ef50d73795e575eb7c7e8b533d8e393adc4b5bf68659a1cb977b24debd23a3584ceb04d72c2b5a6bff7cb01f6147c8eb74158e3f3fee22fa1dffb4308607d98abddfd87713b77afcbff638fdfb2d350926cc2ca75166095ac84bed76581884af47d964be796c0a3e356bbd6c93fe42d0ccb4d0862fb08fc8747854872537bbc0f1b90b1c607bc8e6d1f8de0665713aca969845d478e40f75eac773ed925f32ff409712ce61051bd591e396366544e3c7f102179860c3ffe197dd40e93415744c6163dbb9204b1d086dd325edd340f33c4484f93790ca5848653d40e8bb8f726480244dd40eb94972fa50cb5c644e3b1b0a9a41d6fa67efc0a4d9d50dc8866936c9090bc092ef905f7a618302ad6389b73bf7fcb93b98414b97fcf3d7649c9e58eef47c7db1e5ffd109840ccf6fdbe9cb3acbec7b2c07b25eb63d947fc21b1c409fdb)))
(br 198
(br 112
(br 143
(pk 6 15 0x18a6f174a92833ac852117b8970c7528954259bb3c825767713174556986352fde4f72dc72e42a14ee277eb54b57c7f2cba92fce5da8b96b1e90c6207888a9c8ebbd)
(br 157
(pk 6 20 0x7f71517b75392996a903f215b6bb5b1196267664e0bdd6214d9eb5d5a08bbcf53ac95dc5eb965f8457a22e7ffdd5934ee05e1611d6217f65)
(pk 9 28 0x5d25145d5ca1a9a35174fee78968abbdeddeb0c4e4c745e130304fc4bf3acb46213ab06a738e132121a85d07acc7d7ff72d3e4f02616c090e7122ec7845f43167e6604881784db2e7f63b81b2ce2604249c5d61951a7f88abcf74e251e14dbdbb1d721338ae5ce13d03563963505fd2ef799ab56c0812c579b770c3761953a508bb35d717f204b1c0963a15b1ac2f18be289c409726285eb3111f788c4e254c09acd77784e6edf49b8f00ca9eed43686373b89c0f22efdb9dd7c96d849bab38bad941a39bd1ca79fdd581275833f497e7bb746a438bb45c7db93f56c45e2e7cdba214bc95ef3d76758689c791b863966e3ff6c7fc5e5caf90bef4a611510bdded3e5f6ab0843720bc4e7f117c363cb557e6ccab0bb8b729e2eaec4fd45cf79287d2592fcdda26e8d6a97dd71731d185759618f724f2fba9ef863eaf49b5aabca62ef0dd50b7986777ba471afc17d1f6e1109c242651f8cb43384794eb2a055e409b95d55f135cbf59dd5a04cbd0c795d3f77255cd93c5d5a132fcc25c9a947a9560f050f84c7178277a7963e69c8fe04f926cc6213a163dc279357ec7f9a139740ca935762f1fd8475d5b285)))
(pk 9 35 0xc9ea0a3791feafed3ec57497dde633e59661ffadb0d4430d5747214ad53c179667cb77d8af132cc0816762e725cd72d5b359c4e5d5eb73d4fd403bc46f770e55e138327f93caf7d615c2985ce7742263be86654a1bf445fb1f96c18cabbc0f74974cb714f097385a17e867e387c96cce13af5dc1ff9b597cc3a604c6b32b03f74a19d6d542de6e206fdbbec7efd11c781430cd93744d32af5a4316ae8affd93c5983243c7223b3077a63fee3b89d59e49ab45dfeddc5f6f0ffeeea3709b540d8e605fb0a59996c7c3c3f790176ce2d77543caf033fb1e598d50e0fe6b4e635494f36797b86335df8674864a797721d8f0fa4a5f3be98c63fef33c13ffce35626fb3423cfdf1c5d1abff0a1a86b87bff057cb137de420963c3fd30343e8b93495de3f2fbaaedc25997eeb90e352d983cf75172bc097533d4e43b1e6c84ea6ff1d5a9086721c6a14c73e81575ce3fb1d45c549b0a0ed814f20b8e438d58f1f90b9d0f03d56e3ca02a8ddbc827d3093fe6053cbb2a4b9de30db422783c4fc7936e55d8a99ea2e6a12bb8fc8669d7558331c857dce69c3c88fff1c85bf0996fc896432d99a8fa5dc9b9))
(br 186
(pk 9 32 0x1ef12afcdbeb1cfd1f92ec6c5485de5fb90fdd33f0addb1cd45c88fef662fabcf2b32ceabc79c4198e5bba716f872871fb5dae48bcde5817feb2c7e9fa3cfdea84c4de261eebbde51f6ab1ff71e74d577a3b84c55de17b558443a6d56fcb4caa23979888e4bf5d24dbf2d3f6e9fbb3986c2719b21c6e2d3690eb310ab8871cbd13ab4531a92e9a71214499472498d5bac7568b79b359c2659a6b57c82ef1619ff62a163a6a24cb1a8dcd34393c270f2ac5426fb8f444181cf179eb3bbc8ef344957765f32fec6e06d51a96b1d0f3084cb321ccb0a7137f6730a29a6e3d2c517d4fb86e85b02f321b926fe8e48fb7e72c0c14fe2cfc9958f4b3cf216d35f65887dafa9d4be390bccae24b5783f4bfd82f61358dff90aeb915c084cef85826badd0cbe4e51f2e7ccd65cdd89dbea86b6107b8df50fc5ec7db)
(br 136
(pk 0 0 0x0)
(br 66
(pk 0 0 0x0)
(br 194
(pk 9 33 0x17d47ab7ec5c6ede6d23866af18e99a893fdb810ead1ec7029f9f76b8df1f265fa619126ce4253539f6fd4d833c82e292cc65588b0c977e97ceade4ceaf15b04fe99de1c87327dd5e788fba4b996c92fd4e5f406be078725789f17dbcb967a8993d8b4d3788dcb24bbb0e70237f386382933e121f881eb61369ae576c929d7cc9c09aa6af11b87dd103d76d3604673a79c6331f8ef7977d49c032bc3fc5cc66afef15d80a066672592ef0da6c0873ce2f3a879d02e23fb09c7f6daf513b1c9e66779fb4cd3c08197c69fea3780adeba9ac71f8ba0f89479c33764a381778eafbf1738ce35f3628f9ce9ac7d30cff45f26f3dbb90662703cbf23c6a3fea57a69840cbed3659c52cd6604bf36a3e7490b1e63f13dcfb11fc8521d23762eb772667227ea96a6972629cd10ecf1ed8cdc57a679096a6b55265f01e57887ee6796984fbbb80f65ba48f0cdd9ea15e9a14c783132e426a217ba939349e5aea85f383951b965c26425a27d32e45f139691c93a97cc23f51198ef92bd2163c4e5a13ef09)
(pk 8 20 0xe72a22775997ec793435eaeedc4544f2ee2ba1b902a7ff1bedebb923ccf1cc7b3cb40ee6772f5aeb9ccf6117414430a966e163c2beb01f397e2605113bb2c2a5a9b649965f88efcb979d3135ff69e38813ff63f13f8113bbfe67e4cf212bdc96936df9aba89484cd310cf2cb4f174f3869b47c22845174f93b94e204dabfec6c6a3369a2d42dc97221c9e70cc1e7903c14dccb2e71f6c5d0278fbf37f3607ba929ddb82f97398e7e19fac13679680ef5a62f))))))))
(br 118
(pk 7 20 0x430f2bddeef99ed51088f18ea177fcc0a7ab0f63c022a44fd8bff62acfb756b699d9086357ebab7e67b1c8d9f9e7068c3ce3117987e2f3fa5b3e67b1da6577521dbf373ff1adc8b5a5b549e260df6270f4125dd455ba3f7ec22e9e4491396117b94d33cb421bd76c30ca92bced65b1333cb485c592ea7f278431169a3)
(br 182
(pk 9 25 0x1e6c7aa957a625f0a3c0e53fcf2ed3e2a831aab537e478d76b2aece33622a8f5430ae810356eac0c6b25836d613ffc4b686ec87640f13b40e4c27d32cebe0e629e861a1341d3d642cfaac4ea2ef34e6b1e2b8716d561797e7653c4339d569afe1578b81ecf81ada7a689e4a96cb9a79363d6525f950c26b5ce806cf97d1ac6a726573acc05194c3c2c593977e1926152709614d6b3681086bd67c01e5db581ace6b4cd355ce9fc39179a1efdff9bba8c3c2c15ffb859c2aa3703ab324d45b03ab6496a255c0a4bc11e6a7ccabbd0855dfb1a81a08fcd3e14b3f6598ab57c4c75597e065a42824b7f069c2d926d79adfed29bfffc59c12be360ff4de6517345eb880f3fbcf598e5df869a5426dbedf8a8056ca9f3648f3b75a98f5abdab086c6d3a55dad351e343d3fb205550d5dc593d48983a03c9765e0954cf217acc790bf85f2a4e05c931e13014d85417f3e9803d8f2dc3b1b30eabce2672e21a905f264c7fcbf530e23f3644339469c9b39778a89d865d0bcafab61)
(br 94
(pk 8 30 0x2a4aaf217a6804e61cf87f24255414f1bf7223fee2ad1e4d1095f560d70f7f12e2f152afcaf7f60d21e79d5912bd4ef2178d603a0db75562287a6ad6c93cb1af0e5523699ca8603a516df3cdd9766fbe86779dfa1dc86f9ca50f2e08f9e4c22012a42f47b08429ef267ce4ba5f24bd62b5612ac9a5fe9a19a191372e4c3ff88f12e16878be6effd725fb1c61359d1722a912fca8646d3af3c08b9f3766c967d054e178a8053add27a16c3a298d7ff06d972ad844087cf216e1cafab14489f8c22ad09fd448939e66819b33ff237c56397dfabb3912c2af3102451e4d17956572fd86829b0f0347e392f89d5e4bbcc6b722bc5f61cbf1)
(br 86
(pk 9 23 0x61792ab1c299fab0b30aaf213f6553f11ea2c5f9a0d1125a67750095743089b8b306799d1946159fdc412fd9f59b7c186ede49e142aaaab12d2e7f2fc0aabf30305b56557ad6d84f3b3a258e425f92f3e258abcc5e55893a192c55b64f7ec599240257bbeece7e03dfb3cb0cdfd3f44df2ab614eba84f2e2ac8ba745591722794155b0845c195446dbfaa37cab61b919f2acffccdf0d7dc1573ff85504847e2aea96c99c89f2eacfbdc93d0b133f993cb9b3ffe79c38340f9612334b9130f817bca093bce9613a3d36ef2a95eefb1c410bd9979bbcbe9a49968522497f26784f8ec9b60bd34541809d2c9307da7cabcd4608b30657bbcbf4d4e9f945dea98e576ef97c8f33cbf63ad6793f2ae7c39cbea9cb9ea2969a54b57657bbde67f1397e84fbdc88f37c07dbea6b)
(pk 8 28 0x792d73a2a26e76656d72890a7f035ac97c32dad33cb91be3bf64d3f0fe6b4202dc8dfcc9ab90f89c37ee5e64bb257a0a5f5b7fe61f88fc8f5accf2d352161359d6b13b24fda59d94a1ac3f9d0dedba83e678bc21b95f84b1815dbee9b051bcd9d2fcd67dee53c79e2f3054d1175b59c89c4c38f3df726b11fd04b9d3cee4296ab5396011103efe17d7287880789969fd7223347f479c7240ffe9ffa5cb77a67bd6e71ab08c3ea8d45fad6960d88b8c3c052223dfb7f5c9d97e886ce5a2ab5b75f727984dfab73)))))))))))
(br 136
(br 114
(br 172
(br 180
(pk 6 13 0x317ca0d98beb857091d198b4a0ce2be872cec8b91dceddb53bdae35c9c0db88d58f23a1f2c9fe6dc8ea26d06d3e59265be97d253ade3)
(br 115
(pk 8 23 0x5b1213fb7e47e6c61e3deea90c936ff169533687dd312211fe10d536e79b9986f8b169a8cb34351bfe839638ae32df8dc8eb53bda0c9397e2def3843256212173b798dca94edfb3375de316cccdca7762c049db163505877b4816df5e675bfbf663a12bfbc63c6621902dc2ef448ddfab431a22d0abdf1e1516bdf162d0cb1d44624e3dc0b4662c0400e399944058095ce67f9e363bb83)
(br 97
(pk 8 22 0xe503e94b7629b48cc619cefda31cece439571b466f2e1231a9c30e8da2a7eef90bdc2a21e12712b948fbdc8c9d6d156289f1d1b59f42c4e42731cf1d0588254ffbf27656233ddbf15f786d75f1e6f211598733236fceb389d6ff37069d47fc219cbe81e6f032ca166d77c67cdce437331649c37ef38416571937e1a2a6d471d76dddf620406eb7ac2a7591b6d5bea1605a76e62d8ab7d831fbcc320599e6f2bb4a1d1a5c4be932df41b38675e6f2ed3adfc063fb6e38c391b1f6ff33d0ea76891592816f328bfd914cd2c742cf89dbaccde3)
(pk 8 22 0x5bbc65fa88e5df138ac9b3f67ce5f203c59089bc7152ddd26f03c4e36ec7472fdde13bbcac72fbe1cde37f0fc279deb80b77dc246cfb1dd1627779081ea2a99367e621b84ebfeabe9347e3bafaed15867df0e71ce5ea769e35f8afd2031a26fbe0be520fe67862660faeef8fdda423890ce8cddaee516584e8c72c1645c396ee43a0c6ae5486f247c0b1c8dfbef7394827eeb8ef8b39a74078ef5bc8cf4162de4aeeb9a908eee5ed67c173d1b3fd04190a8bb3e9b3bbcbf8c5830ffbd9f211abb668fe1b367d0485e4cd18696e36f691c569cf3c631bf58a0db988ff0a8b77ba46e31b486e1f1ef8b385660582bc798be53c6333b0bf017de9d8360fc7de7865d8b0c6e8206277296e391f8bf33ef88f3fc6aeb865ca271b967aa5))))
(br 180
(br 169
(pk 8 31 0x9a8cf73b9a4e5bf62d6f5acff16b9bf2c438ec313bbc070600fc56967d67598e89784563bb1e6e1695e48cf4711fbc3125063adfe01d09f431c73326a1d722a7d6ab8ee25306c303865f9667b1f1610b6e7f88eb4b2dfbbd8b33c5b8f52030195e2d4d472b6e351589d4e9ac721cfcc5994c62b512696398b2b72924eb1390e144621cedc16189c3de06c731c298f331c28e9ad11356817bd524380dbc19e9c7e5438d922b65cf18aad79ea716f7a898b9b9f)
(br 176
(pk 8 24 0xda21ce2da2a8f63d6884c454a2458dba31cc620f31ef2373e88f943d78c63ddf6339f59836718f8b3b581be3c6473c1977dc82adb9190ed207a8f5aa72b9dde484d28975ce678ff6116efb1bd667375933a3eff2e5ae0c9c5b5e454d2b591e6ba3e7f91d0c518f1fefb30c437bc64a14fa3eeb686f58ef38bfd3b06c1f78c6fc35147da18b26ffd8e4efb6dc35cccf8c6a043c6eb61a760f873c1b540a73c8e91e22e8b5686fdb8c531d614c6dc9514ccaeba6c39ed0c3267a8b8fbbe9188e19d8639c7998150fb251f27252b91c8b52cc1f35c3494ffa71fe59aa5fbef3bee46bf29d63d35)
(pk 9 30 0xcf1994f3454b8a323c717b99a3e117718668eb9394a81b63a7d0cc9c39f2fecd66d0ffbc7f3cf2a3123ab577bf61523efa891398e4703ce47f44b688fb9efcad79496c41c6d0dd1d9d6866399551235b31f462773f916a6a0715d8f18b7f8b0a5c8726ee2679fec580ed7491181b0eef053adfa1b7e22dc78f5866623dfb4308663f16b90f40708b6dce136e373b73dc6d06239a6f18fbcb33149cc59b98a6df0e0f9173ecace3705a45f3b76dc1f7eb1d6fa0df89fc3389c6601dc395bec286ffa0f8bee1ae40e11a3cdbe4f1f16a273cc70a33166b4e1f59ffc7b167b2033d933c7eb5b480f5a9d603b9bf43734fa36dc4f970994cbb315873da7c627f6dddedfad610cf2cde6e6530a1ce7cd2b97ec8f039b4551fda9de9cf7ea1c229ae791d4e25df81ec5f2e3708b9c8eb22d7205b5c5777856a24a6bb6a4c9d643d3b94667629c1596a71359dd45d8f9eef24830c9deeb2521de3)))
(br 188
(br 174
(pk 8 27 0x350fbc85e494fe9a9b31d9606778b47233c504de54d9e0c8240bc95c0ca695fb1ea1992a899e2057c2a7d899c2d4c71d8adfe378c4cf512141793fb895c3b258a63ac759fc2fb7ad1cd284375c7ff58e736103e45654d9e826632881192a70b22c19bad8e13290614dbe8661da24b75b32f95cc7a22bf33a83332dd759b1c06422a6d31b1dd667e2058bef65b50e78adbe9bedacca0a6db832c650b1c42dba086dd67d5368708765a2d5a1873c21a7443b6f3b1bdd74d31937bdc2069d19f662f8b333013f54484fc2f8fdde87686ffcb33bbc81a0832ffb9)
(pk 8 26 0x36e1c6c58ce637ee5c2193669d3fc8c37afe188e68fc5a2c37968b190ffe31dc923f21fbe00aff7adfa66478e18c12b80419c590e794aebb95da28f2bb4c6d0db70cf3f8f3ac3b2dc9967cb24731bcf791fb160ccd4ec2f8c95d29d8833990eb4a254e4fd1ff789d20f7cc306a99d50e57190ffbcdeda1526d47971b721f3c12b6ec359c488e6cd70070e0a25243c78040572c1998850e00bcce894b37990d9c069d01a3c58cf62d8bf78a2b33f8a9b53a2182f87e8a1d77dfa6d1b706c37fc27235a7fbdc194e9ae3921ce6010641dc8a2d92fa2fa0864ca5f45f54b6ef23f316c79d4600f980dfc9b9f21248cb08688c9fd05fa2050e3bf7cf34d56a46b421e6bf6e42165bfce60b))
(br 176
(pk 8 24 0x317bcb4ca571fe0f8c926c792592e541188c77883536e4ca19d86ef23b686f13bfd92492c8674d53bbca80d2aff5c9c87f8d1d98c9be7586845c8cb1cb455fb6816879f128189e88346a65548f48f99369f9d6b9bc7d94591fe57791d33caec7a30522fc2a720f91ff2ff33d8f330646a4ee4c3bbfb1c19f28239b92e4aecfbacc7472a7189986b8f7ec87598870cf693394e66c506dde4a190e7bcdd75c83ee907a8f1983ee91ac15d76d5b47ff7db3eecc0cf668723af19b7)
(br 174
(pk 7 22 0x137045f438c8cf6f20bfbbde4078e73108cf128aaf9fce1c77923998c5d62aeb9fce6f2c92bb2e7367fa01b67bacd2ebbbec47737cb0cc546c45fda85abe6f19e4715060c937c266f2cb1f2d44fc1981a36497796445ba4c620406d94783f759cee5fe036efb191ebcce6439973b009b7)
(br 192
(pk 8 31 0x14ae23c9510721319c6cfb7d0a436664857c6273fb9468cdde3bf271cc50618ed26556a35c9058ef058cdb5038580ceb67c4ef359bbe1f8b48c71cec408cdbebbc538dc96b8341bbe4ce7936e0f8701acc36e0f0b02f8463648863b46b69beaa492a210cb32bbbeed5f873c438ab5249d6ef5b8e3309f4d3881c6267a9d45debe4d8cdc66f1c2341866bf0cfbe0ae5976296a874bf03d136c5e44e35de3eddf6d06392efbc8fc27ce336a8994ae72ff1da7f9c7c25601893de6d7f0380e7e273798e6d13a0afcc7ef80c16cf97c3f1bd7d088fa239b9)
(pk 9 33 0x17c8c6818070195d6c56a6c1c68e694f9e59f232176e1b2c42e6cdfb13b47c1ddfecd9301c6c48ff7d8b51f3ec071f9a9be8e3060b19484cb1183a8b15a83b85f196ba2cc313e03839a21196ad41c5cfc777cc95f37dd0247dcd9875c7df2ca7d3ef30d8a7647c16fde1c4ed920e662491cbe11c16cbbe346c38aa76338353b2768db731c9d330cf838d47d69f2d6716cd1a8817666dc92ed64c0b7987dae033ddb407d2969599764dde64db70cec3a3eefb8fe9e62188f83f3182aa04928fb5c14c6bcedff9b27d9732f8d028697c04759a81f2b71276dac78384ea2c65ceb1efbe9ccdae2c783fece28ffe9e621ed469638cdfa67a0909b75f8ef154d2f81e196899492b6a214144bc97e0e038168c65ec41ae8f86572db388e566181bdc2ff2e9a5a3559cda6382c56ef8ce06834a95ce6c91391c1f8d13b5d690a25456b0b4fc8d286a6b11b490d67d87e425bb2416c729c3f039fd8e89251a429a3482c93532d89531a663dfbe2b8f8d73be5f0ae1bad934e7b0e0ffebfc420d60dfb1f23a0f8cf1ff3b34c72711720bc908af943532d3b6fddf9b017a1bffb9)))))))
(br 108
(br 113
(br 174
(br 105
(pk 6 14 0x2a5f8c57349333daf102eaa96386893b6053398bad79e7856f81481155496737c680e3b33028cfcc399169)
(pk 9 28 0x39be6792a6b32039a9071a36d3b75d46e67f5c3b2bcd8db36d81f250d7717675af0df06d2f073f4dd674d9a5c201fae9b102e134be5ad26c54dbe0e0fe0e8b536e20fa6bc99e5d5ad9911ba7736606f9f41c666701b5c91c39636f87dcbdb5798d8bbec032dbc48e3186c1d2f756bcca376dc5b37c1c5b0dd4c69da92a5e5f23699dd46ee6776e7ef5d2f01f89cdca5fb478470775236f31b70dc7c751298c8fadb4a40b2da69d62725370828c53a0166e4a6693ad1b7102a9d74ae3b8d38a3d8e2bebc70bcea6192ea6db71ce5f44763440b1b9691c1b7e91152f7664b7de5a2d5b32b7cb7fb791687b6de537fa7ecd2d9f53a1b2e27afd65d6d1e1887c0a1cad22028d24b32ae0dd7974a9fa2534a2b01fbc323ae6c408ebf31d66dc4a58e47926b5b32b69d776ea2e14c7588602b1cdd537137c7d51b62167bcef37472cee21537582988174b8f45936ba4d9894a8bf09671589d44944312f4a1f00fa86314bcba252e2df388adf1cd065447608bef3cd2fecef0d7fb4bd1e9c328f5971bf7950b48fa3a3ab66f9b77938a51d78e3463feb32ef1b8a91c734a3ebcc7d9133))
(br 180
(pk 8 26 0xf70280ec69b18a0e5418eb3747cd20283f11d7445aec492371adb47fd14c6b4a198c87d9106b5f467091d1a80e8f349de06df1bedb86644f3dde1c912a37c8e9d621965be166dcac7238acef36c9f1c6f3c8e140a6a8b83f4e1b4b41d280f953e9e7bbcf414bb8db89dc26f8df652e8a8fb331cee894fd91d07a20cf74cf23c696dd3407e12b8a927c4e4406f703f446f6b0356df74eb516bc073fb07feccd9b70728b2c5311dd724f8cdb7358db94e15fd0747811ccfd462537d8732b1fbcdb8dd35ca439f28b47d1accfc0918a8dcdb80fd98ba148e0c5acd68b866eb0c8eb225f41d2d60b152ee03ebcda2f91bdc7aa22a9b5c8155de468949b2d6759be6b33728674e460f9de5547a8313ddc46e66222feea1)
(br 186
(pk 5 21 0xd7908c8e43494d24783efd8d4b61bc6c35ecc0de81113986eff886e533937749d71843)
(br 188
(pk 6 22 0x1a19ff1aca2560f9b7190dbd76de9cff926df95d524cb3622d1685ab5fe6391b707cffb2efd4a6b594fba1cb9832847ba315)
(br 161
(pk 6 22 0x39c5b73323feb40e0a3421bf2dc5de0d0d8b46506fb16d2e5935f4efc50f7ab0f74dd4d377bcdbd9cdd0f8eb472c9ba931f26d74dd391d8b9775d4be97ed672c53)
(pk 9 24 0x354794708d6ead18a7415dc842a3724494cdd47236a9a1de23ade76cb9c565cdd4672b751c24bae746b7468ac44a2c0dac834cd812484f994f91c66492323c45b8427f17ef1ee54cb4692924c39b4d9dd64c8e9e3e3191cda1b75c8d3dc36460dcbb89ae7a12ffe01d68d1f4920360fc58601c687d72e51d6499d1e60e335b17b9e6dd42e30356adae53b14c198d65c5a6d4cdca8e6bb89ac18cd91e8d79b02a777d72c51eedd6d07cd2431f24bfe7175d5323aefbbcc60f8299ff4e78d6cb91fe8462dcb9b5731f31a89c9be4d821b7cd9713283e1a9d6b9397c8ac7b92a8bb32fd06d39e205bb6cd203b75c5beda0d4dd3936dd79b1c7d1bf4e22dde2b330693a2b711a81aa4a7cc97c623eccd726537bf087bbbf1d36d79747d8ac0fdb32ace3137e880e8cb66a1b95be1da6b1c6269424d8f7c574ae45a7d39191dc33ef365d8866291164227728358297d664958124c7d8e5db911f1ac9888343fc46246a3d42a66dc8f1f63e3ddb4ba6f87be5351197099e3de6d3a312a68c1c9b0ce369a399cba94488f7a5218a157))))))
(br 115
(br 127
(pk 8 28 0x17e4e9bf7581c4c620c574f1b8b19d7371b5664ea3224fa5397f4472f170f71304c1c7d1a1f462a97d9102c7328dc26fe3fad8926a21a3eb1c5d899b2380e5407e10c426e6692e545c076f918a99475e5323be3708c5127fb63e3134e8267f31708a9a71665d9cba72c920d9e30520e1c911b826320f8e613979b49b32ccb6b3a9f29855a41a073486a26ca67307d2feb8e7121be3912317f0ae2c7f3e967189be59b1637708d669448fa8c6d05ad1991cb154e592f91a8a6cbf314e8dab4286715d26c8978d4ef3c27de6190733207a5218d9c7f5296fc9349f34b8512664dc37e329c6e5a7d1be0b0636dde3ad68163ea3cd144f76fd6c4ca376671d3624f83aead9b84b4654624f9cc1d3ab6a72fc4cfdacf523bed9d78b77)
(br 169
(pk 7 17 0x3f66b384260e5762d74b43ece5c53407978cb971effa2b461996a6bac7b8f746fcc5ae62e95d72393493a26c587ca207caca24634e76ca2370cb1d673495c1b35e3167359e3398688b9ff4bd33b02dd349e6260b1e35395)
(br 176
(pk 7 21 0x224cc6d1b4caeb16f6632733f83936a5effcba57759263e0e5d7a0419cbcd2260d0f8135b19c7cbf1bf994e548497bbe8821a304e34724414bbe298c38ec568cd35de770a4458bc7c68c4ba465f9be37dd16db2a89349e68e5779e6fb888b167241abf2ddca5e2ca53cd0937a4f30f9de6e5b3212fd4e692b9753465e3)
(pk 9 29 0x2d08f740ef725e5bde5f8dc2def233dde6b6664e87c220b1d6722e80e538365bb15e6d92edb711c91e5ba92485a34ef47c46d8e464bf3743e0d14f8eb4baf32fcccb92b84dc4471ada06898ccefa96d514cff852359be6b8b763067883e2b24fe81b718f5920f91ed8661bde3ebcf11c897418db2da90f5b5c48f1b7f5e6198c97ef1823e1b6d4d77e8d15c641f11b66d5491fc0b8ace72f984d08c63919b326d09f0a5de75cd16e22c4e46d990a592595388bc66b86d8a0fb4f8673fefd368e42677e04a85654845cd35de62951f53ab978c2a1f09839bc76d520f8ac49b8cdde9a6d256d5e369f62cd2130c4331f24b02e26b91e7fc7bf99e61f7fe9d1f46a19adb1b89a262e3f44dc51f1a2b4d11453798dd188fb641b6d5e67581ba2a937ca2d73bd1b7e9d73711db4ef47854bad05fb79bae6fdb6533f88b96f32478fa5d4e84ccc78c34d72a4618c5466eb6048f4d1cd684c036f1bbcffb038723adf11c266fb02c906cb24962e8a6f31f4728c1928bac26eb9cc8e2ad707cb8b4f18eec0b7e351fc78c8abbcdd9a248f8998b44736dcacc8267d16d9c228c1753))))
(br 117
(br 127
(pk 8 25 0x1bbde8fe65ee15caa6a2e03b7dd477cbcd6221ac3e2d1919eee1dc699f6b317f18e43bcaa9c8ea26edadd65ef8c5a3213e6201fcb165d6536fcd267a2462eb3a102228a68937ece38568c5d62377f986293e2abf1b5b911c3623d38ffba894bc6cfe80dfebe31f44b4e472e88ebfe217e9ce2bf311b5b5ea389106c5fe64be5a54fd3fb85126933c62f33bcfaea5ddfbc6275fc22f1924625f2d2305819358e631adc7d53a8acef19758bb16175be73059d7f31e3ea02ce4a7dd37)
(pk 9 27 0x37e390a4560fb73de1162c83e22ee475a9fcc55e3289198822f1b75de8e78cba4779e0fdc90bb141189de6677ad11b2c95172f1b7a8889194e78f891f3c6945bb907c643fbc7d20d3792abf5145d66d1d61ccc382dbf6f840f5cdaf33acea4aa263a72e8966de31bcd636fc76c05a31c9b80b0d66e758f475f621641613eec4bb0b503a5e2a75158f5677791f1c92bac0e3f8c48d970c83e059ad2992f51615fd21016591583e7346c23d4ddf0ea7419512640b110afea949533594e2b6f2e9c24c91d44ba05a578c4bd38e81f4903e6d152153ad8891ad602c7237a991d15bf5972d817ba0725e2b8fa77021bbbc7d4e885e37e5b0cb4de6fc68709ae5e54c6b756b461ad12c3a5e7fdba61de3059e79681654dd2f19c4687227c4a8edf9bc7c66e8d32664315a6939b5edf99e02d741913e49604dec5c8dba350386958cf2edc93a97878d6f7955f))
(br 116
(pk 9 34 0x7b9e31f4cb1c91c0f212cb50c4e13c13c8ecefe533cdec7b6758cb5708aea745f43486a424fbcde2b2fd8e91e43991d6ebc49ca1f19949f0ed127595ed96c89ae370d081ebb88343e6791e9d54b98b6341ade277296cf1a2508355c7f679ca8f07cba1b9108e386a1b0547a834f195c6e0fa744ee5238e44494cba67b1d44bf72c8f834eb1b84c376f4e83e94b6e6778f7aa891f9b1332d4b6ea059d4d60fa36666a449876be96e1d1d7ae75a89e3220d72ddc4756de63737816071af02491dc77156f5f3bd4e27618ad94cb32fc0b1f58e5707c446a6def82777a56fceb6387f2d6366374a070dc4e74078209a7596498fa175fd247309d48b3b698cdf2cfca9d7fe131cf5c4ebf81c058997e639cbff1f536dfb1d1e35dcc84a3532c0eba46dee3fbae09d48bb27cf7678946fae8f1ce91da249f26eda2478f1d676fc93f040b2db9a74ba25e0e4924d3a2631d4827991accf771745d59e8af8c6d07cb32499a48f44ad84ceb6fcbe46ca83)
(br 99
(pk 8 30 0x2673f8fadf8653a47994ffad89d6a2b3bbad81dc5c24736872e25cccf2cfe49b130f713233fe5bd380ef345c7b9e469a98b988979bb247bdb3248f73132674f2b73691dc3a8677bc8ec49f54bdce4c0a5e1f018e4fa7e8944cca075d3ff1f7cc129133852f7764a88763eafc7f1d76d69983318ad5b512e81cfe7772c12756c14d672d7179a10dd523eba88e345b53538935f9a87c21ba117eba1b75a3b1cfc80c3b5f0eb893991c40d9cd2c978c99d129d513feb6278c1657)
(br 89
(pk 0 0 0x0)
(br 186
(pk 5 20 0x5adfcf3c32d2dc348e9df210c8d999978996b4641d1fdff04d9e13e3e9e34151)
(br 194
(pk 7 23 0x664175c06cf78c3c6eebf0ee6712c580dfc3c60d742de13ecca68456224a64afcfeb384c6a66ef6fdca2fcfa19c7ca2c56822ff1762ea63b91c1f1bf7c22dd7b85fc13b8dd1fc081bd70c4d2c5c0e0c7d9ecb5e3564b1613604f7f201d686544ba131a9cb233dd8b5f)
(br 112
(pk 9 24 0x41666da752f1b71ccd9e5991cb1ae3affcf2db924cafe3f91c1c7f5d169596dd65b678f1bc6df6324d4cf70f1f5372347c5b7f411cbe3c906f116cbc3c7e66c734d81d3a4697a397456b94d9e33c4ddcb64ef93dcb4ea265d33c49665dea4a282621b8697e374374b6c635335c6f91248b6f18c8ff5275138dc5518e7c45db38df97a101b067a92aa53a4082714d0550246cd7189ff04cd6e2070f897c14e856b497f7bf403b7496a6e29787cc5fc9ef810cf1bace5a351979e7318b0c5a72477084c472b36f7c1e371a55380fc49df8dd5446e665cb0d54bbc623b8c918bb671bca91c26ef8d57c1bf93b8f1a38f1b6e1abf8cfc5c47b6189c97e10246758d1dc7d8203ad9fd9924c4b048eb39d6df1be314e9d667898ee7f778e431c5cbf386a624dd332f1a09d6549b33d9949f3ac93538970742186754cc6ec4df151f462f72daf87d1a8a2f1b7c94ca5f9ba266666d673b96c41d74270cbbdd56cbee11b84ce64724a0826bfef83)
(pk 7 22 0xdd3f9b26a7336e9d23c78dbe1a886b4321f750c5f9e4a9886aeb1683ebfbc675f5c9b0c937ba99c653f2fe0868d4a4bf498727786de5e0fb9472b48f75d4dd190d4e97e26a2f8cdf827ba654de2c2a22e78c1375be337ea2cbf8918e89b3239b59af2d821e3b621909b16b59d6cf))))))))))
(br 102
(br 180
(br 113
(pk 9 27 0x3893b0360ec0c1e6c1a8406f1b5e4ec6b21cbeb98873ec97a2c4962e23f76e197095c540b2ca8af877ba2d1d4e192eb8a77ddba3056d678cdcdd53937baca6df5b1138d4bae118d5c3df750897431bf6b0ae298af4580e8e918d63702f020873d3022a9a06276fd70d731b4dc738ff4593665f02d44430dfa8c7921daccd33b1ceeeb994c1c42ae3dca9af0dd0f280e7b8dc0b6bcba2fa1461539887eb1c57c8eda85f78cdc5d2a3ecda6b918f1868163770974caeb8d47daceb5c530360cc1c84553b71b6a376bc8cdae532d465f5ecc21fbb7062a56f8951c6a0ed795cdd2a47447ecdc3d1619af91b36237167eedcd6ea745bc675c3d65359ce59ee0e53bb97dd48f26cc4302d68e53191d249457d3b2b981cedc1c6b198ae621991d696b78c7fdae18869ae54b59bba8f192cc6870f8a81c09284306c340c6a7702d44ff96b8894f763999191)
(br 139
(pk 5 22 0x7ff2da822299cff99678cb325232fa8831e39d90e6edac6ee154ace0721)
(pk 9 33 0xcd6723d8b3c6d79899b1d23424784ce58166562ce61e31883994e672d12c5817995f3d6c584cd63bcd9376b6fc6a43813138cd7cbf116fd27d6b44d499917dff1b57fc6b1171ba677701d1d548896635c78d7bb9e3ea3bc6e22e5ae52ec46b54925af1a998c5fc1099e6444779d91b02c784c59dad742f83b3c6a1b75c514dd46f3b3c646a81117248d61d96f88bdad8f2ce2635258b322dff91d58168684ee3c73b62c871976b110e7b5ed2039e320e8dda1b024396ab8b5cee096b09cee1d9643487253dc19f7a3ad897d8f0983a09a4775a571b87b996666b38bc641eb8e10c37c33deeae27239e4ae9b18bd66ee2c4d14cef7fcf1849f7b684689de312b95692a4627f12839e5527fef6bd367b97cb638e3c704c7ae8f74db3c78ccb63d6741370f7b389998231a8672532c8e6fb4a6709b5e479746e219e313b1d056703ad06248ae4edcd8b86a4f8165997e82c0bd6c79fdbe2f989995a326ef5f415ac27c796f18f1a397e468a60e398557ddfba79e0cfcf3d7fea26fa4f816dd11dba7d8f195097cf149e79b863f19d88ae5319f04eeb58be2a5afb1038522fe4fbcef399e36e8173b063bd6928c4bf2161c371578c5f69d47acd)))
(br 174
(br 172
(pk 8 20 0xb4d13b8fbdc6587b60f90f68c6d1e7fe60d9996f87e1a6665216d21fb98e6197534a43c4798fd1e2a10b6a6fa3c1b1ba6c7e05cec67b2d68f343a1cf13b6a47aa66fbf4e696a85966a2cb60ae864a25333f32f0e021b86909ccfe5ae268667d71c5fc692aa2a9412d8bb87bb9998d334333987c1b1ccdc4aca1f9ddbedb0642d994ce6fbff10bcaccca7987d8e5a060d9d97128b4b)
(pk 9 30 0x7e4d2a7da77194fc0d8cda731fc9da503b7c3fb6221f7d05f0d8380827cc6d3b85908f4059fd1069bdde543653e551f0f4ee3fea76e4806f87ff399690e0115ed85795921ff101c7e6233c7bb98c5524b2fd363dd0a247f0c81b74e69b53ced6c8753be5da8da83e3863046faef6486c325779b9512ee21d44553b2fb4837d843a164e64ee1c3350a08183836d97e99d36696f86fb9ace654ede6664d8f46f99a3fd75e03a68727e6937cd0d943d71ea038df61f808df3582ddb83b24f35f449fc9a842bd4df2166b47f0e61d9f6c0c8380fbe9966775c01491cdd44347403697692de627632ea3342f2b32d853e94b5a1baef58c509fdbe8936aa58eea99c6436268653917de2ce45ffe6bd52b5a7639e1ff12d94e7e0c17ed8cb2eef0300a2457f47f1eb78737137864cf63ffe66258a65b1ff996d35ffa5833da2d9b6698d9f9af4225ffe6be298182c3f257787f3b1bfd5ca5ae26f19bff9b0957c024a6f2ef156bccf7e969bc9a33a0aa40c79dac3266037b8b685ff8040d2c46cbebcf2e9082c7325ea5ae6c43cac7659ff8c6c167e3310c4ce6672d0e9bc33b3b7e829b02cae0636d0b1d2c7306b337))
(br 192
(br 84
(pk 8 21 0x1c27e9a0856c7ccfc6ded5112dda3b95c2d349aed5fe1cdf4626610c330d4176bc9af9de48ee26217877641af323bc40d5a72461537785b0e0d9b4be2fbb5051d3fef315bbe3a4bfe641d4ecdd13c2c57467e2311f69c846e13f0625afc2b5396c6cd1ee4b75d36f25fbcc4e1a5fc9c988496efa0ad98d08e48d8eef8bf4e7e70830f5a13b969fde5eeae25e4929bf472f298e1413bbcf118cffb7c6fdb0b4fd5c5fc90a5de358b0cd7e62d0b9a37c969d9c72e85b7d38d8b4d88b8e7942617eee23a3ed1f54b949ff64c14c836c962ff994e68b1a67a6835ca4b2309b1d18b299fcbf425bc58a2c3677dad7)
(pk 8 29 0x259b40d1f23c6a3dfae131967e10bc7e64c7cd3313bd69a5aef88c6e64e178f6fc63af1a8f9733a25d735f8b0cd3443099994b23c198166e019ba5acc33c7b3896443dcdd1d0c47f6c3dcc6ed90e2b0164262467eef89c3fc741752d18ee1211c634d7df4c93ec39e46da1821a3cdae2cb84ccccc95cee45c3ba3a5f65d935b1b95d6615ed8cc82cdc33f8d6ccdaffc05ebceeea1a2de337cc11a77afb39dc8f62d6c1a2b1ca6dc58beb87e430b2cd127f0988bf28086c98add51d779dee5639172f84cd77ffe6d21b9be8fb312c6ed8dd6709aa04131fa6764db535cb58e871af9a77da2115e697dcac73b5dddf0315cfc46dadf43f65aceffc7695edacc3fd7a671988c6f9970b4cec777c0c4445cfe333be6bff26e2c85acc10f6aed65349da6a62c6bc47713dd))
(br 176
(pk 3 3 0x89ae6237)
(br 198
(pk 9 30 0xc62702cbf63a098eb5347202f745b1b9081deeebb6ae131a1ce58d4fcfe1f887b4acc3c10046eb4bab6b3b168fbdd16a3ff69698cff8d46b09a0b5c7695cd144dce4ed5fa5128bf34c99f8863241dc2a932a6709baedd1c9889a5b4b1c9b9b5df63acc157b872daa27f2fc260c513f0d7384f5b19cb3fb7d2edb1eeb3ed03139da0df2bff2d4a76a1773486646fbbab3604c799effcfe822bb5a54d799ae313768610cda5f99856334d2cd4e19d366954bbe3b4ac66ee6d748d6f2065bb784e7a554c3f5a10c6ba3a9d92407dd0d88750b2539e135f326ff8d659b88d18bb67fdc40d8f34a8bae3f1994588eb0fa196b7fe3763a67449fc62012d62cc6d338fd1242d02d27ff3401ed3433377fcc4dc5bb2799e7da46c55d71a4192c84f39a6ef7c06efdacdd9daccb5bb496429a9dbbf672279b6ac99bd39e6d4ec0d1f19873da1a16650863581b6f74b33d)
(pk 8 20 0x68146ef7690b3f2d21ce6efa673bfcc35b69af424df3c469ac390e733fe6d319aef3de6c7893710ee86b7f098c6f325731b0663696ef638f76e90bb89712130970b1ff7485a31503ba265acffb45f4121dc276bf8d6273dd447fa04233710cdf917ed2cc9a6edf4cb399958d9de7b918860635935dea941448d662f2438b23ed86ee53ddde22e0f66db77ccb552732137c02ee20d1b38973b7903332b392cd5ac33245fccdf18b95a0447c2dba63886372d3f220af6b6e9169))))))
(br 155
(pk 6 26 0x7aed8b205adcf84d6c64bea9d3b2651f62ba586f5b78de0e34e38dfaf32f166f8d4220c8f259b408a5e2e0ae47e33)
(br 96
(br 180
(pk 8 25 0x11edd0a9df9f09b5efd35d97214dc09fa34de18107ef2dc55be8eb9b14c1b1b8648c5a67c89199ed7a2492428e88cd63ac7fe6a5749fc0836373fa89aeecc8426147d02d5ae38811ad2ca9826e8471da191d06dbe8648c266f691dc21b7477bbbaccb3dc5b52478a8d49b442667f1c2ad201d088c28d6df4df5d615694b5f0548c6e5a3512c4ce6c7bbccfbb8deeb5f790df5684cd0dbebbd2c6a9dafc533ffdd16c1b394e7626bb492b0246a2eb84c2a41fbc1b5b31ccc4fdb48d720407c779e2701d8eb4073e8501cd2be3492f5e63dbe81610ccf449a4e6ccffbbec448f72bb8d29a1abf78123dc4d711e0a96086eec7bae6b08c099ac8b88b63d3b6e853fe03ad7d9c05b39ba083)
(br 186
(pk 8 26 0x82d02f2770caee0983774ee39ad04f1b31bf214dd820d42a0bb488ddc98863284c0aed09a591e046fc04ded8caed7990e47a13486525db3b4d247f39a8ff9e1cba4165230860c9123db30e8d81314337686c0bff06e22324b1ae39a4c3b988e723745d017d92bb02c7b66921ce6470ce8fb2e391bb5ea041c9b84465bb6712d05365affce6ed086692379fec0cb5c45da3ed521cb9bcce96705a16a6374d2118db233ece4cee3b84c2b7da58c91e6d791e9cecf3a32847673b9baccfb24bf3273ff61be04d26b043675f008ddbac09ec93595de6fa219dce6f2826954ebc576e9a4218c9ee92c88697f4eacef277718fe6e470dfee9676fcdc72149226820c768c818885d134490bff76843733bf02599bb342051e8a65b83613e7fcd243bf6d792c8e365133b3b)
(br 192
(br 127
(pk 7 23 0x772ff1be11347cda1a5ba94e872e124cc5349d2a5c2ebf7f913a344ee301f88ee447d1b569fc127e7bc44eb6a18fa5b8e2ce26e1369fd1fb6206d6d7e149a3adff5e716bda4771d6c1d16d6a03ce836cc924daa52c784c44133718bc851f5af02874ed2e55726c1)
(pk 9 29 0x2deea3132de480e219941f277671109f38f26c39ff1da6ce4c112fd2f1d8710b2cfd327ba5f84311102476e166904dd6708ad53b23a9869281073490b6586c10ceb3582fdeeecc56a7b61364acfe60e33dfcea7a19e663c2c8eb75d72df6664b28d6648391efa343c73ffc44b09685852312f2477efb60dcfb88d477852123dd7130348de64b1f42b3fe43aedc13790b9a3ae764eece3adb200e15048ea61324bbcde9a5bad5c4eedf48fed34b5c758f64fb36d3b114d855484dd77692c75cd27684d33a374ffceceb3b843328d5e504d2c933f53af0d6f3159b81583c2c26474d20addebf53f9b0e11e4c472422d92a7c46b3ccdd1b13784cfad15ed82b775137779f1a5816a44b0dc70ef9fc9152ee4c8ee35ee0d0b3bdc7d711597428d49979ec78e41c8f4e8dd123bf666f1304c139538e317e9243b4860e4e79ba9dba1b95a59ddca0dcf91e798dc8f230ae16f3dc5ba775a06e484d0b713d932c8763c8fed0adbc2b9a06ec9b39754ee24784dbab6966b42695f))
(pk 8 30 0x195ddbcf71a84d52f2827312ece5f86f8e01dda9da58ddae28b5c21a94aa50ea3e4b1ab263e9fc625a2af2370dbaefd3cc4c283096061b6d1c96de65f0a4da6b818ee6e399a32618c8b1ee0d45d23ea3e141d86034a43924e52494d23b8a29afbf53a2586abe5b069d02b9a3e205ae61e7610cf3b38d0952cf3caa3e1be7cda6f3cc68d4ee3d35879916c923a16fd09db0e78775ff62176de649fc0a762b4b710ad3455d7369bee9a4e53689cca069d1e6daf73cf0e619b9ffa3e339c4e4ed2d5b1ce04ddb38ee5603158bfcfa6bb46af27359cd2395d3b39d91))))
(br 174
(br 122
(pk 8 40 0xe2669a9b2120eb7de58e75b6a43a1d54c42de622ca2d4e6c83cec8dad64bf7d25eb30f2cdf3675eca822055abb4029d5b0ed7b21bed1e439075e445a088168164db20b28c8339f01d0851fb53b77493f6b3b487fd80eeb08bb6485ebc41de27690b5edf436ad432d0829af3f03416f85bba543dcfd0407b60a05e863431ff101d32a766c8160fa0bce670d43d7b7d531ea6ceb5ad0b4ed8eb6ed7988156a6605bebc65ba4ec3682c90d8ad675995bfff8848590b5e22cd90cdbe9b1e81bcc1c8702d6603966026fa3f4ce4788121e770e21697b7d6532fd3606fd07d1dbb43070082fbdcc6e905252ca9c427aca65fa6c1dfa058d60f8bfe665bf6259d6860cf5e0f0e82b591b76d9cd22237)
(br 78
(br 110
(pk 8 22 0x4ef0d0537a16eb92974872b99f7235e669d6f8ba7e46c068301a530cd6f12e8c39660b2fb3b33c4ef0e59a116f12194ce7b9480e9b4cf69f02f0fa191f0088b66c48eb7407c5ee4ed4591f0d859adc918d86d0e97e63212a1867870f911bf9727671f3ca2cbf7792974847dcbc07e5ebe42c2a6291c5419b78859f1dd538d60f92d436ef2fb2ed7ed406dafc381b97804ae10d3ada9e87d9ef23ee47e6fa5e317483e424399e5d17ede0da896299e5f70fd29da3e94aedaf5)
(br 112
(br 206
(pk 7 25 0x63a51f9bbf6fd0d1bc3675a691b0dd6844c44b36ec9fcfdc2c7aea350cdc5f474a76f43a1dacc16528c4841f1fb39694341be94a62743a253c547c55450b094ea64244fd539299fd72d79bdd2c6753dc39727fe7ea2c2f9be5c028d0d83944f718bacbc0d8dc65cdf0e978f4374bdbc9782a5328b03634eb110688f036eb1f51372a718e383)
(pk 9 30 0xc028597cba6f4ed6c36cb91c5d79215b03371dd875f86e42c6cd28a942deb2ffbcba6f2a694cbcec4e86cf4cbae4bf052941b3a9a1d4ef75b21cbb90acd1a28b65d0becfe3538ad121586d86cb98c6234081aeb2998c8e31b60a0c577c9eb7f077155d79c394586f973dc7f71d4cda478ef523c834ea9c0a6e516cb91e7e1b92ad3746fde2ed68b2d8fa1adbabe0daa508fd374e91e51603aef06e767fe3406cd74bebcf5f12db549bc1b779fcf22fe6bd6777eadace0d3a7480b870de8679eef259d91ed96f8016eaced937ae4b38a7d45d2f448e49497cecf70706ebe8bab21a3d1bf865fa9c42da77cecec8ba979be1b1c71f0f51e0ff500f1c1462fd2d0dfc86aa04842194feae9297d79e7f4bd6cff9459641b540a3e0f86b1e76343fd4bd1f07c358e7e9a4536063539f7ada046f8dddc14073f26d3b47c340e2383ffcb60748f06b2547f1fa9d47c7af36a6cde6802227bc7ab66e077ed69af2d23bd69b4ec6eea0b3ffe5f796313f9687672d6fbcb91a252e52cb8fa016bf1c3631d1f2c9ee6303bf41b14f88b1d529bf41b5f9780e9d972d79b91e4dcbdd40dbc23e1bc75b2cc6e3648ffd22eb))
(pk 9 41 0xddbaa2f5b7ee4ae9d008df071bd7c075a6780f1c6ce5c17c1f5ecba11d92d276071ac1f47d9743b87009fc0d458eee0a11f72ebb3e42a27b816efb7664a3747c1f65d3a7e2f81cda421a8f83ecb8368e973b5768816fa3d7507586dd2d3efd79475ca9d2e8533dd721cbe97c409be358160f80e9bb0b21037345f6f2a1a763b3d4946f723bced210161adf0d81e8133cb58e2a055a974de678fee7432e775a7c1dcbf7254d086ccf2d63c2c944b9db80b214d8fc0ccf2d63ca1896760376ba9bc3e21fd1ea3e0dfb5a058da69fcba33e9a5731a3ee9073d91291bfa186e0ddccf7587ab947e1c1b2ee5d7956b726f83e22cde1a5a42eaebacc0d22cbf7ea779731c4b340b210a9cd4a77cec4588534546b1cef31c69fe1c1ab30872e4d7710acdbc7f2695066fa59b431286e6def1667a9dd40b7484776f0d1d71f767722cfaebc3b2d9145c37720f80e16fd1503af33de4f2dd9bae5a3f214d3701fb5d48fdadb031ebdbe9dfecbc03fd63b3e771f8633b86feb3e422d3f6f82bb5d788373f6ee22c076f4d15c39088fdf51b03e5991)))
(br 188
(pk 0 0 0x0)
(br 176
(pk 5 15 0x18f1fb97f6d4458a8d6191fbae42e297ba46669)
(br 66
(pk 7 32 0xc8f69c35366bdd661c5418286c8497c76ec712f35ebe1bfd23c1d16aefb4ce10c3359bf603a8581ddca472deedf3fee3156399e0e35a3e0583ec91e95edad60e1210d9268f83a68c5993f8f56b4d99ec71fe1c29881112078738f7d11e5f9d07bdb37c950b7e8f53635a3e0fbf62053a6602064fd36870333514c85129bda88bb49d69)
(br 180
(pk 5 20 0xdfe796a09641847d0fae4a24f794eeb1be8f35e87070378e03a3af6a2fbd959dbe88a7669)
(br 54
(pk 7 26 0xbe84194d639bd0cefcb7d21c0daf95d04e12cd3bd7ad629ccea442b40da6f1f0e065d60cc3e9f47c1f167e6112b34d828c9248747cb49decf6a61cd979a3c1921c667a06c33da0e7b27903686b5966fd3ac025feb91b11)
(br 48
(pk 6 31 0x29061b21379ff69f250693509cb65333d7c5f65a3e0fbcdd982fbb3a7fae478381bdd5ac19598678e2fbd91ffcb88f9d8e20a62053659a76cbbcceb33fd87cb1971daa75da69008891b)
(br 60
(pk 7 31 0x3a57d31aa76dde5a87402f3d3a476faf4ce9b6fb8723a6f1ac8702d8eda9ec8f453dc87583d4c0b4179214d9691b21daff303354cc6c5102ef193d979db1ac1f1ff9d8169b63b6a9d0090ed78f6163d92200fa0f6c657dbf686b5a253af5dca6cba5a43f5c1bf970c83e0e472d3d963888300daf75de6327b2cba74024391b11e23148ee9711537c2dd71ade65d5ad972f8f4eb69)
(br 100
(pk 6 22 0x32e6a8a0a74f73b84a6be3f2d649ee3f6f8d9a77c2012bb2e8f8a96e1fee90b2544f73e854de4d42f64a7f31fa3265e8112aff0e719b19f19ecc9a333d)
(br 110
(pk 5 21 0xdc4fc666d031f69d8164ebaf1f225d63a3597da056b79bf661dd64380cf597)
(br 116
(br 172
(pk 4 11 0xe5205db6393296ac908b9d7ea76e2ed)
(pk 9 34 0x1f43606c3783a102a9c34fef25f5dc22fb33fed3e0430a5921bfd3f4ba33766d3e5f743249a1f101cbe5f492e2eb0b61b4ec6c102c6b6f8817980a35d2a7b682f23e96d086ccf2ea681bcc96cbff32fa3bb7950c074f233516497667fc2eb7f883f5a86ec3a5d4d9e5a68357ca8603a85bb379a3e0583f6c39e6f010cc0dfa9db759971379e837ae4a0348b6648f1dff5bf7ad365d4d1f505a7d1f07c7a67bc90a16359bc94ec86c6ded46532fc14dbed439d00d0de3b40b431f5d6e206e0a74028599e5d212537f68eca1c7498aef34343963bf5edb7e4395ccf109fa08d99d934bf4a1dc36349dc4838a79be62ff10341ca9f5cda43a77de4d0341ed88b4e90e8971da887269533f2fa766d53a75de6f67c871f5c41dd64869aba1f4ca6478dc71bca7077e86a090b0db8f6606d35de4386fa1643879db1dc66c639dd36410574bb1549b68b9eecc9fc4990dba3f072e816f2039f440a74cf0606fd4c9abe37f50c5177775db0e786c4a2f1db88ef10430bb6e2ec8df0a62a6df8275d1e0e37e769d332d85f495a7c776cdb01bb6eb9fa764397dc45f8faba5b3117c70cd9e0fa19de01c697e7641f69f7e8faf588176665a76d9740b33d3b21c850bed19))
(pk 7 31 0x33e63f1556a5afd06d1f8d70b1c00d6b8a0dbbc0cb646a8b834ab7c9a2b4e42c1b9da3e3dfb40d85307c7a663bbd9070140c941c7d33df64857e37ed45170d9d7a188881003e3aba259f199298f75f00f681a165f90f9817870677d4ddb3b7b321dc5d7)))))))))))))
(br 180
(br 84
(br 127
(pk 8 31 0xf2d70d06c63770c92646dcf664a97b95c13c70697fde7f29f1e650a3e99eebb5e5cbfe13bae7e9a82156bd45363e974ec58e4e3b1f37246e5205e2157b9dccf23a09986bdee47bf4334b1cc4c4e5f98ddc9bb4f812391a5172e2574d4c8997b94f448cb22abe0692c534d3fe1f7ba310995d729212e2e478641b2f92496a71f5448c5f47514d8f0d4d974ae2e528648c6b04fec7e50df37e678a55aa244d94ce5bd67f63c1b3feb62cc8566b1c8e399d17d99fa0ad)
(pk 9 30 0x7fc731ff475a0e1c5398f5971f462cc998abcf35f8fec28102ee8e7de25cd38fad677e83e4d3cf4b1fff59bed1747cb763992270535cc6f7315be95523e93b30f27bcb70fc625a42a259471eebf0bfef1d87e2d79ef2a09ff4f70a61fc11df3b9a663c8ffff1f5fa6f9df16a6bb94fff3e5a9a826a04b3e9fad6678ebc779e51765fb20f97e730daa2313f9a8242870b4ba5f89de7bf4a7474966619cd412179b347e04a7629ae4ade1907f8135eca8cc91de14ccae4721c960f81b15193ef474efca7c2a6313e9a22ca866b81e607748cae6ea3864fc29f753b3317e964386434af8e129e05bebfe7d9ba1a81f5a4b0a261aedf4d45abff6d49433c08f77fcdf72098cfa3a32716ea8b8fa572a18d0c5bc940db02cfa9d3bef01fa72b9dc3688b28dca06c6546f714ec32c81efd07daf7133150d0c97485ff0cddf7216568b456ef34875f))
(pk 9 27 0x1ddaf63aff8fd8f4d89dfb05332b88e854e5127f5a618675f26f7e4cec743822efc73f95cde6fdc8d2cf37e26114d11dcfaebac6a062cc3271fbc6e5a3921ccf2ebbecdf3784dd609c948ff7ace23ad1c999673572f50284aef2dea396199865ebe68d4873ab4b5c19c35ea2182a6dea1a12ae99a3e75ffcf7b90c91b84ccdafef1f5ca6f974b4de9aecbf7d6f75d709e591c7d548c4de5721daf01b7b9e5bcf23b9462efb39218d33c6a0a9a13bbf3e19829a5356826219377e29dcaba54449b85231729ee72be1323de4ee631f65a10eced431abf6d7836c0b7e5771302264dec382bcbf552cc8fae2badf843b9174fc2b9fed6d21ccd2d6c32d2a37c6619e39a5346e397eb6845c7c19ac1a4b56bb5e3ed5219a38d2540333086eb9f8470ac59d80ddce27f019ee9d998d48e459f07e44b7422dd7ccb839c09aef761a9dca6d4a157103119a0ac7c263353b6a5fef33b730206df6fdaf39444d48e9aef6d6e4c08696bf020a7ff08665a5aa692c7c2b86b90cd7dfa6b8112fae99818161a9b4d6f80d8fde035cefc7ff1f2ef661bdd))
(pk 0 0 0x0))))))))
(br 120
(br 117
(pk 9 34 0x2df68ddde7fe7673a3508601368fa274b70d7777bae577ac932ea0bbb325fa79de32767da6db6159889ecb39815b2c6e4bda1aea9b75c4c3a4646efd0ded4dbae0e5b4103ad0ca627377cbf161abb4f5db636479bedfa6cb4ae5d33f84472a0afaede15a1c14ef01c05db3e583614723d1f4626562c6a6fad643ba99ec9933cee3c234e829b5d9bb12b8fa31b6255a44731509bc637c32979cd44e5be308665918ac54cae11a90e227e3156bfc821ff448f7acba734ec447fa520ac8357d2195c51b6ee6f78c079d0ddec856f5f794716112a62f1e3533ee419512bc1914babf4724e8547c195b6d098371c926fd7502d72b6dd2ddd2328700b19159bf04540775cdf6752f4ed5a8f8e743b41b64e80ace051320bfd194e9465e9dbc4f1a2b54a10c62233d2389343b26255bdd0432a65cddad4e4471c8ec13ea37cddfd59cff9cc87752dcdc4ade0d59c97e53189ff02c0a726f30e3b1901b6f7e4aa71896c160a6892f3764dd4870c4e58ba2e2522b44984f058273b1910e0a35d706443864dc547674a50760b4e0d0ec15cc159d8ddd4936f16c29bc3b02d1238c4f41be0ffb6b16928ac156b18b32058de54b602b928b22f1f9)
(br 137
(br 81
(pk 4 8 0x37e310bcde3f6bc3ef6bbe13)
(br 98
(pk 5 16 0xb4fa1a97817e4e647a6c19c7850ecbf1a974cf6bd8b)
(br 115
(pk 8 25 0xeb6c3b8e3d36c31cb177629d2bba5ba2b1b8690e289fa4e4a9d37e362de2eaa9317dd28a9decc276593a341a5b6d23e465e5e2f01c4e1b8e05207a28fa0137d721f4471eec4323521c353c0c816c36fcca9d2cc567321dd43533e3fb431e3dd23d13b074e631039cb2c8fd36dd1ba89da355496bb16e96462fddb75c8715f7873f2a902d8d9c4dc65b1b2795c94c34b9a96ebf63137c7e2d4391e9d6301f85362268a1481d9918a73ca2cdf5c8695c94c7e43a6e8b1ddae978c9d32a3)
(pk 9 34 0x4a51ccb5e54ad3789ca29e3b69b1e3ccd11ce3ea5299c5ba28ff5c3df17971ef524862b14b7e77d5ca2eef8ad36325174dfe8b73523c356f8df39ebc195fb54a78d4de22f8b2391edf9cfbc4e514a32f28a32b5dca2872891c3487159d7cc9be257ba744e0e1aa8867b46fcb6fd8671659ba9466c475a5b7323cdfba488f79d28adf6bb89c0ec6f1e0ec9eba035eeee3532daf7626f77889e31f4b4b2c7b3c1913bf4e67b8ac8e01310caee4703a6c766ef3a6f168080f45c7d7789fda19905a73c37a2ace07c58fb09f7489dbaec432a2e8fa5e563aeb4c45aba479be350ad363e974b4cfd788a328a771aa6cb711732cef1d968275df17125a8d8a439640727c70433d939888df36b39966792ae5f18ac8763b680eb62f3c9e5af2fc353678e885e375c9fb43aa4bac700f1c97ea22b3c6df076a22709d2ae45617bb46478e748f1a839faeb8166500a305e5a6d679a1ae5af773f))))
(br 157
(pk 8 30 0xae678276d16e53f4932f196c4b5206dca1d8f0353e744ec62505cc952fff274865df2ddbf62e737ec6eef117e9be7f99eeec5bb43cc4bc7af0f1bbc8635095e313bbd218d5dad7bd617b16678989ee5463aeedb60a00b3a6f970cf963cf190e5bb901d9e796d26f5e72bf69d253c662dde8ccb37c0e5d0a2d45057ac32c79b9cd8b47c78df1f49990761fc99e6d28ba1dda3bebe2449974cf21cf184fbb14daf40f219e44c6fa75da6a0c8f1c4912b13aff4789e4a1ee5c0f2cb8b1ec58d58cf193ba77624a27769262258ddc49f28efaf0eec645218d06db13ce361b7c88929299b9742377c5d69525156ae48f1abb52189eef42c6b61ccac085243b263565d1f62a9c26793d0a46c5ca83b8cb15de9ecb91e5d3696454265c851e3f23711ea3fd72bf)
(br 167
(pk 8 34 0xb675c8c05af3f69b1b3486dfb32a298f35892b2db1f174f2dbdc4e4a591ee1dd13d6be318bf8f0aee0add74da78064f8c6edb1ea40efaeff1f46263c16f40e31ef5cd9f90e3fc0ecf02b6862910a978d5fb265baed21c218e619b607a346e3e91e144e4caa46a43a741c40b1b6bccb3fc8d6814ffb26f5a25f18048732b7572bd16db2a03b1aa78bebdc45c3dcc89cb2a2397364aee75e8a02ddf5f1f477f590e5b13c07b4b4cb3681c57160513)
(br 97
(pk 9 23 0xdd81799b2c51382dfa289b4cb7323ca20580b2a3913f1f451f4bac7b602d6c044ee3dca78cfc6a151e5dd8e35a3af28ab7da4be08f2da4f77cb2a222c9414bac5c94dd58e791b9cbfc2beb002ee4be6ceb996b62201f23bf0b5e3f2dbb37f8475bf25b96e0b1cee351cb7c153a1c80adf4ce9b2d9bfc03e5fb23deb62c161df17da8c75cdf038fc0b769b41519440bc7a3e754f1937b9b49cbeef80b4a62c449405db21ddf8275de30bc64fd054147cf71fe0b23c6aed130cf4980ffb23dc23b28c4f23139e31fce8c789b600f69362f37e542acb227d60089b306c404eced89f164398b9b6d60832c72dd1201627c7bb9105eff316df8ebdb824398b8968a09d7b6112aff11e9ccf63c1b3a28c614a94929bf18e092b02469d6bd8f66cc4703d649b3f3dd4e678389fc80f20aa42f3c6499efbf2da0a3bd6796591e3513a9ccf486e576b1e2601fca30c9bec091cb66038bd8f6c47a2ea90f5c5ca552c6a729cd4a759126f1a789cb603e3dff8a9cc6a47bf6792520bc7bc24603899e44309d972f06cdc5dc5bc7bf632caf688f70a77a801f3ba76b953a1b775e3225b08cebfc28d)
(br 98
(pk 4 10 0xb7c5d10bd4ea90539b0e97f97acf7)
(pk 9 30 0xf151ea8815260393b1e9d2f85e1db1690c6a3e8df0edba4a3d1384e548d871ab1697c113f5e67b1c78d2f3dddcecc015c9be17bb3829d3ba8ac7b1daf23e576953eb36a7b89c8e86de563ee54539429dc78d04158f4483da3dd1a74bd050367ff91876a2149329b15857ca5f32e14f8ff552ee6fdcbaf3942f5b36d464a2eff02c0162fb41d95d7304f2ed3e815d21978d3cbd3941e0a7f89ca80a66cc32b67ca3b9590519caa2d172e4b7f2797f8a8fb2f8907663c696e31cf1ceb95d8a5e1e372b7dff4489056d35e7f9f40a54a93cbfd7aec4ae9782b9457ae4eb3c25b912c4b0dca2a795f459a3637c2854b2f2e5754bfb161c0ad17011f4f58162e3782028fbd71513b5e37ddc51774e9b5cd7a67b1d45329451e31b55fae0fb449d6d891b70c44a78ec27053dba7b0ec5dd2343c61b75caf91ddaf13bb10cbf4ca2a3e99f8f1d2eedfa7a8ac31c91e6fb1e979fe2ba25d344eb95b966477d7b1c89652e8ef3a6798fbde5b61366e3f33cba0113a0a43664948f0a9f41697a30ee36c1e561c8d9933c9ebd328fd8e3be3cd47fa08298878c7708b2b77f94779d62837a53d524786f991a9646be0951f8c44feb18f7700a0f691)))))))
(br 114
(br 192
(br 116
(pk 8 28 0x11b112fbae6d0f52c9f7f2b91d32dc207a8876a924d08cb8215bbeaf0954e8544ff5b27109f8f1ade38ff8b2df90927aee20f5c18849d96e394a65babf2c1b37eda46c4e37221ec7e8bb2610b1cb2c5a1c0e3c704762da0c41426b18fdf1f20d13ae07269bd0eecdfc2f10af80e2b32c728e84eeb80489f422cc583456f597c926ba681e241dbf8fc87bdd2779f406cb0367ff7b3de4c9cb6281d1f1166bdb00789d7ea3163e9ecb2c7e7cb43887825ba79e4d4c589dd2377d936b7effcbe7581cf18e4564a01e08d3ae4f22158eecf6f209dc0eff13c449974a4f8d43ba20d6399eef421fc286dec75eb45aa4f805c237b3dbf638e58b43872a2c76fcb34ce073ff903d94f77893c8389508951e59856be86afe396eb0d5965f0bc49a1ed847833fe5)
(br 151
(pk 7 25 0x23c0d6c5d259486bd75d18fd8e3363cae43928822d9e851fb95688163905ca4aa2a703dfe59748d0ae06340627855a1cf1f98db563f69da562d9fe8caf37b2ea7279880c06ffc99fc1992a4f9fcde06c775ed1f9febf08d695ee5059da0682e55980cd7791f41b5107eb5e58b18e9d932fa312c12099866c7917397a9d40c6de53101d5f2f)
(br 101
(br 139
(pk 6 25 0x17db6311f96e0d8d6f3d0552c3b1d2d1e8075bb18447a270a47ec993dd2da491e3a2c5c13db9785b2f35089b4e4118915a52da102d8b)
(pk 9 33 0x1d778c5601cdc671e36b81bea18767f4ec1e5e1a4a0ec169c312701e4face665702c456ccde897d2cb2e14815bd3b0e798707a3e1d8ad4e28bd17f250c478e8b93dd2da0e12bc727d671ffefb02c59919a1bc1ea4ee1d77f0702c729db6fb3fdeb0d2503c78c563592816390d7ae8baa4ee23361fd5acd6901c78e886a5aa76a989d8a078161989c3b03d3656248273d0a078ddd53b1ae5e1e30ad24b5c983378d933786aa635e1ca2f524f1163929dd5e1293dd7208eccf2bb1cc3965fdffbc617d227f93c72621115d664f63c28ff2bddc3125a974b2618aa69c04093653b333a2e013d9138f40b4e1d9dc99006a5e323748fe7b2beb1e3966b28a7db04337ad862449e6a15f07161fed8147f278d9ad9a8a675b16ced8287fa4f3f8670ed266363ea9c347b12a900a7a270efae4caa544c6e27bec07c9f1b2ffe3e64b3c1d360d44a570bd61bc9b337ac3911e1d4499539e8389dc22262278c6e67249ec9e91bae8fa4fa6c339dcfe4a5ba26912911df84a0536e175d8c8dff8948353c0e52f0a297afb125115165318a9cd4c7d9cf582c75c339939725071bbb163d670e4c4b75113a9c0bc5ad))
(br 81
(pk 9 25 0x10d9e312119a25972bcde93ebd63c481a6dc26791bae2cc7266771e9b8873f3ac1b8ad08c47d33cb71e63c892f691d7330118c4399918fc8f3ac8e8f4d28f805ae11316cb4f08f463256bfa6c333963eb9512cf3b4b71c773c6396897b23131b7f76b1726ad194d58f4f18e66c974aa4aecb168b44f8e5997cd4390dd272d49a0450c561d23b78c9485734499888f7f13d7e57424d3be2c0763e97c4e3d653fa6850d27c6237ab89494e8f42a9768d4314d9fc8f087128710e89bdb61bc4eb41b8ce8504108d98d1bd0e0d5a8fb262713d18c66e4df7d213a0aa65e7a2172c9f084b4f56e41548cacf1e95af69bc8caf2bb2649f424f4916892de1b9232de87f33e6ad98fab6a2e3572b1b4127af4ac93ee5004f4931a9f88733c57c1691640ce464c121c0dca64ad1aad9978b07)
(br 91
(br 108
(pk 8 26 0x163584e029b2a6723c02ecccdcae591b0df6199ecad01993492365b8b169115c499a5b5a1b32522a5b2a73be67265c5ca77e280eb477aca48896e11e90c4da4a5d4ad7169e18c6cd4b25e34bd1f13c0c0f0728b9b89c5bde2b74b16ecd28673444bf4ce2527747805f6536e149f6186293007479b495d49334934da15486531572b5e24d8928befc474fa389881a258ead9a6c7decdd2149a77325361f62476c7477eccb487ae03b1d0ed36dfbb349f1395d12e52d69)
(br 60
(pk 6 18 0x2b8d4b6a2edf95ddc358ec4b0497a4bae4381cde779273406d2b6627598ee3d27c439295b33b80b2fc50c23da77c8607231b25f92494cdca8269421b8164a3503bbd6c8d8190f8b)
(pk 9 35 0xd9a16364989b8f5ac9945cecd8d8524d9223d1d75b29b1d1173d95a1ea363c78e129c78d442cac98f644a5a053ed878d082b1c73c5719f34e5b7e892d12975c9edf50e1a90ec7e501b1f3380477cbda49ae5c5837c3896683b4d422bd4932678b7958bba48af49a57820776d865b8288804cf49f4172a24acc5992b4c6e6802b2c316e3a72ddf18cac4e0563a35b2972b1774af5dc6785777649b40dbfb6824963c6a43b1c31db04a5aee924a3a5961c6e8b50e791b21c02859b533b7d3291a3ec78d42b1663d0b2600873d1f24a7b17ed2ca4b414994d9cb54934caee1101324b2bd0513968c78a72e8b8cbbf28be2c13bbc8dec9293b6b5058b6ad56aa45aee3d9351e33ebae43a6731ccc0e4bd9e62cac33824d3b8089e5a0b01da4430e1b684cf648ad8bb264975233b428920c424e9788b84337bd8b10915e9a4ed0ef1c21a257e3d92b8495fb29b26216f1b90eef87aa26d24cca2d597c6efbc626488c6562fd4416eb3403cd2fc920c196da15294ce90c0cb527f1e8954992138572c5a6a015e80e15c1ddb443662b49f77c4ea944888d608df5088b4934ae5b8b31)))
(br 174
(pk 0 0 0x0)
(br 96
(pk 8 26 0x3bd6dca2753a69dabf3b46759c0b5e966692de38353291b7e49897701c9b5a69a5293e3402313acae19de79969b34b857a2777dacec73b8173383bf4a7959ca5bd718d34ee7275c7733cbd31529637529a57016b4723ea0b95fe2b8b528ac7715d387262c999e3978ebd4107ada4b54f75e53957c3d27978cb3fc62ed250e7a4333c05c12095b1c07bd073ddc2b439b8e9c71120106f2db1c92536df8addc9798bae6368916f78c5fe59893071267d3bd5e571d7ef9a6fc7fbb9ba08ee9a311e97e2b13e09138e271291bf680e3743d1)
(pk 8 33 0x4a0b2f5a392ddffaa6516527999699e4a9d81bbee925e1b99ba49c0b4e46ce27affc5a9e06f05940cd5172dfb447534cfefb16ab9bc62a79096e0d8d06f2f513928ba6b85862b6fd53ef071a89487d00acb331ead755eb26656fc56ffc62a9bb4979ca3c822790f6a6c6aa95f89e02058b46e2722016371586cdc2314861dcd63a768165924b2e2b48614abc579791e11355e8949bd4eef5989a5abd371cb7e82311f50e64945662d4237410090e4fc73b5dc03d6a13b2d45d94d6c5693664381622e24d947214563ebe32fc3b77c43988b521926cf02d489333c45d6cceb13bbdf195e1daa5218fa31378319e6a1d6166d7a3ff498d55aa6ddc22ead439e6521d1edf8b4eb1a9290fa315985a15bf5175b12bc4f211a2d45ddd3643994623ee3db))))))))
(br 180
(br 239
(br 174
(pk 7 22 0x562dd3262b9f106ce30a7c7a61dd64422daa71fe115bacb2e9d8c672a8867229d8c60e710693ecbba9161ec7c139084f8524ca9d863d635b5597dd41b6b8666d2ddee05ef1b973922bc27778cb371eb5cd2e529218c18c69916e3b4ec9b591397d0d9817bec6e5f77b27cf)
(br 216
(pk 7 24 0x3247ac9b8807ca9e7b96e374ec7a61ce7a3e6d13dde3764e3b6d33b7d01acc0747956ef1bb26858e78dac5d865b8dfae053bcf4bf6498caf2d2cf7e8c790d2bcab0654afa3410bc936b1fe07b2492d715e01cfa2b62e4fef793f2d6b1d23e8c53f7a4f81e57e1cef00c675f2640f3cabc2f139891f4d98c684e4da6f7833abc2fc316bb9dec701fa861af7333bc66371e89c1bfd)
(pk 9 31 0x1c91f64a767726cdd58e358e4cd861cf5acca4908e8bf4725f3fde48f8d2dddef70f729d978856b583ad91f2edd4f9330d3c466b1ef9db8ca2dc74876eab060399a0bdb91ff3c363196434e465ea3dd6cb5e7c2c5398cd0f746af3881eab3fc2cad512f85e2d1daace5559c8add465e2d188cf583adb0c994d32a9d1e21651fb899e5bca9dbcaf47d53b1d3941d92591a0332999e40633ab0678ead0397db57b80e517babfcd98c62de55593c558bbd6c32bcff2fcbe231ac93b22bdf85aa275aa7f254e4cb6aea71b15567538f1700e8f5fe62e57de1501e8dde4ffd72924a3a6b96c14b7753f866f723eca62cf3cdb0b02cff24f780bdf8615fc434a2d9342ce42dddef72d676ef3dd49eec9874e1e8ef85a3f94065b86a6b3b71ecad15b7ee577956142f16f91fc59d585eb3998b7ae7eccad28c1ac1e37f1f1ce2a9dae45c11b8bb14ef17619170ce1c98fe25b853e0db94aac45d1d63a59223fcaf0acff4cb3b74edde26524c31a2205bf4d727015929aa9f0a4bec39653b7fc02fbd24ef4c8cb35b7e1983c333915867c4effd3f51d30db4b706c35bbfcf2258ec6c98665f0303bbcb40a7ea7ae6d2ceff3bdfc15d880bab2d95a337)))
(br 169
(pk 7 19 0x2ac622a5a5a15dee51380a666e3526455d8e3ca93bb7e2a3bad2d8339a6a24060eff0dee42a3378c2bdb2d037bbd61696c1bfc6a3fce40e9b8b3169a1aa2e5663c0e0a825ac5b7e72c57c31c9e35ce48b485529ab93f78f2dd04af1502caec5867459349)
(br 253
(br 174
(pk 7 23 0x747d727723c3be259033fd5675ad8a873eb0ddfc30f8a37e2479969dad6e565c075d4b294b91d75613eec41b3cb116b6c3a76f59b406c2ac9115e199ae44b907213dc4d81ccd29d8964a84efeb707a2a23c439f580e87db918ff2d6cb334110c6db192a3e7f539587a7b76336a7637ef1ff242b2d155e8fc8f033fae4ec9093d4e77638cbab0cfbcae6949)
(br 83
(pk 8 20 0x3a6aa5560671502cf72c924d7478cba3cf723a4f5b8f831137e6ac9790ddae3396592574d88833851fa3ef2820353bcb171bb27cf23e6aca1fc280d8e93410893bd6593dcb42f79333946e7277a9cd2836cedd5a3e4711da205aceff2ae6ce53929cac2bbf05e6a15facefc911d29f2fe40aec4dc8fbbc722b4dc5a30363762dedc8e5b391580e991123034d93cb647c9d6857bf01fbc077b85eaf0d46605034863283cfdd580eb899347ace35460e42abcf36b17e62dee3779e390bd45fe03b16b5a43ef1ff243d2387)
(br 165
(pk 6 18 0xb43b050bcf72cb1ccd340744a528e15ac70611a38aed98676b02a3a01e4cad55b161d8ad340d5e3b81d1316f2c723c6ab6337627d2ac0f944634e531950a91)
(pk 9 31 0x347fef5a4d8f7944a6ef58d4bf3bd9337e4dc5a81493dedaa3a6b96cc54c5f79672e1ffde5903d16abd2382a6d441839e3d75cbe93b75acc3e5c93ca72a5093df218c9ef30e15caf596e6e779583817ad30fdeaf2766b928dddee53bd249ce23d22368beb843eb18ad8bde0ecd6539513cd4ef5a079bf47052fc064e59045f7924ff9ae1f46ba4bca776b2d7292e787d24c8607838140ef5b140f65cbf3a93bbd5e09d6a537ea703deb65c4e2a4a4282f20a2be508b3fe9d96488ce2572818fe358af56e5486bd01938d4672dc07f23fc68955e5af716d185cf264b2c9833dd698eec96c8db51a81bbf3dc5662add1d2498e2d414bb77b7368348ba0a673fd9db9ee492fa4c81647b28491b6b168f5c2eb97d0524bdb9b59db838b7c9f28b708ba38527d0b7fd9cb6cf7cb8632d10e5c681597cf0182b22f947f5a4e139ee03b5b262524ffd16a76cbb5c632d2c8f59727919ee4763aaf0a232d591ce79240e06f2e72efcfe32cd49ebb712494939eaf4a06ad7acfe5f85ea219c5aaf0362e46153e4ee9d919fd2a88d43398e34bf1dd5e3bc8655b1cff06475ee0f43393b19c4ac8e66150d9b1f))))
(pk 9 30 0x18e67bdc7d189686acb6482b434782f07276e252b593c66598d3fb05e2b453649e5a160a4f62e2d4475fb7905ab5388ff67974632fde25247b26ecd5631a319739e7968a76c1968e2d7f44644e20508f22e33e22936822eb616079ca1ca3632c83445dee61d3993277794eef2b3262322e22ef61dfa3355ce790b1176fab97eceb63c679261c14872f72cb251d2790bc98558cc7e362cbf993dec5939e0f16a31b215b22e19c0e8e4582cd1d22c4462fd5b0cfbdff05db9167b9651d0d6fd4ec39324a42cefcb9991dfa23b5056cb64bc665c3378c458b1e96593648d5ae11f1f05822d1e579293c464789493de4b20ab5347ff784f6b16998b7240cdfec9448ae5cfe3934997c5bac11d3dab78c5ac66f2ff62e47459abcd22524f6fdcc65066cb9213ac9fbc362edf8e5cab9c788b54e7b2a3eb92d1c8f5cadf9af51c71e129eeef6197d3c9c8ddb8f4d7337fc6bfac6b2dc8ead6c9947948128399cefb3166a229f02830cdd93cf3c66b95ffa4e7b69c518166e49))))
(br 172
(br 174
(br 193
(pk 8 21 0x17a2dc2d8e9a4c96d686fd029e4a7589fc5fc43b6d3b7eaf53ae206caf6661cfed22cc3d2cdff36216dfd357a371fa099eb92534aa18e78ab4799fd70a80bc3ffe394b2ab575c775b791ebf6e67ec7aeb2ad6e74b73b13626e5586ccc7b7c3b4fb848da8beca3b1435e7b0c8d9299f668f108b0d816199b802f2cf2cb3f5d65169fb938bae5471d3e39e236da34b7bfc4f629dea265f99d60d91c991ba8b)
(br 240
(pk 3 3 0x27239566e01)
(br 203
(pk 9 28 0x459c2c949ecaecc59d6a2deac1bb637988b78255f127568fcabfd86c46f636c7ffc59bac59bb215c625afe6f15036da22c94ab9d817cc5bc51ee13f6015bb919462f1153cb1ebcc344a9e050280aacffedc016fc393ab45bc16a008d896fb3195d9f22cc8feb912eb93cf2b321690f2ea04057f0ab7b849df25b79c6c4329ec50ae4efa538ed61623fae2a1e8668102d3c7596ee2eba94aa7ff730f5db3cb69f3b57d5431fb6a4f39804d282563b12d93c45b2a2d5e7870a1a0b541710d8b1d12eb9d912ad87d0aebacc59f0bf62ce74c72d3fade861cf11e03a5b8591cda9d8f46e6b9fa29f79bf65b9d9ab216479586fec479c3d59b48f2ae768271372dc560dffe664e8be9ae02714da7839e0c85abced8beaa1894672867b70d90b52a40429fae2b47980b78dc7eb5c7a4f779b4c3f99fa5b9b9edc7b6cbd6f1ae541bec44f712b0dc95d6176e9cf6189c7bc56c543371f66d06c566f7981756ff)
(pk 7 22 0x1d9c39660d80437331b999ec8ac0a84150688ac956e5bab7ec0a0219aafae0dccdd63beb703a55fe584c9b56e39e2396feddfe150f0c22fcc353b6f07e4a7e6c316eda3f82d1e449fd8d9a4024ab63fd6d0bb336a8f12bcbb90e6ab1d9651e9ba50c0758a0d8e6c3a3dc572693cc0616036713d17ef2dc2ff7e580e87ade1ee866d16c55ea097efe51c3a788f19b0feb15))))
(pk 7 19 0x224ca6376d8f77c658fe17bcc715809a504f2264acc477e1d2937ec34a32b7f5677c0f795a15944ddd23fd6bbc17940569919cdc62ecbdeceddd25a843f85412132b94b70096f68b47363c566ef5bb402b925391fe2d1685e52c97d2a2d9ae5bc981b2bff252d27))
(br 176
(pk 8 23 0x7653a78c46f94871388f8cc84559279271c96469fd646631330a7cb62b849433e921df255e489de309c94d8b9b586bf08e3e273788bc991fefb16b0d4e1bd996b3fdcbfc8e8667f8ed1a4ede32dc914e4a5ba773a3e96bb7172749d1a8cc5ce47a596b88dcaed53d113aef53e2ee93f9b5925fbf633356fdd21ae48f4f1b40bae3fb99459263e1cf34aacd71e30bcfeab2fdbf7feff21cfde2c62de47eab3c71f33c873fc433e5ae48d3c369cde37fe3c64aef2bbfdbf63d8b5c9459ff5137)
(br 72
(pk 0 0 0x0)
(br 196
(br 174
(pk 9 28 0x3249de26f65024d98810681ca2c04c596a00e36371fee5da7927443b78de76fdae4d2ab009de6f7f8b2c9778ec941dabddaffd9619eff2d0515559a4fe0c18a13b8ace601368817b73c854d4e946e40a54bfe25a1bd631bc912a76b66ed89cb9921d90951870a636fcae72cef5a367250e8817f1fc4a2b7ecbe5aff2106e493b8743b76838c91d9ee632fa5951050d5f87f8555bd6b90615dfc4aef0a00fac99748da553b7ed724dce80be57273ffc22dd22c951ba76e1fc2839d99feacbf6f0b58cda472509f1bad88c4b27bb85d21892b78dfeb5cb1d5f6c23a77b32bd8e438811366ed32cafd0cd2b92e5fe6f03490af49876821aecdff9efe53642076ca9b0a64a60e00b9b1c9d439dc5397edeffd3a5ac705b665c93fb03bc737bfc4c951fa57da5b9d8de0c634a1bce614a2d66a7414c6506fd264a2d7329bb34ae10940481002ca4a400f291025a14f90f12f30e6de2b714860a75a872cda43a25ce6721d3963b12c17f1fe792667465b66f20bf9052a7631e7418fe87ab33)
(br 210
(br 112
(pk 8 19 0xbf32c65c17eceeab793179d6387f3b9cbb603b3c3d7ee0aaf4301ddea736aa53b5163a6232eb6cac77d90a18c53660c7c86aec9640c765dc1a925165f95277036793a2f2de3a085fe3fb7ff035942f0d7e58e8c50ebfc790bc2ad153e7c6e5b146913d2076531de432ac1bd6312d3f8febf61bbdee25369286d3b7ed219e7cca73dcaf791948179e29e7846b0c0bde2d179dec7f598fed13a3dd2aad4e5a3598b850289f31df3648d619bd6e4d0577a9d7e252fdfc6387)
(pk 9 27 0x132cb852c32dcb9e5539c6317a72cba58e893f9d232f7a5068a9fd93648d98157e779896e4ea38ca567793affb26c5e3ce581b12422a067fe51fb42b474bfde4547f5acbb277e3fc1ed807ffc40acfda35c0654b26d4d8369c84ed72c49066835dae51498b8842f7987215b5f93a5947069aede3beda8bbb4acef35d5e55e498b317b62c91b2edcd7070682e495eb4d0dfb3fc5a0eed496583d18b64a2d972dc8e0182f286ce5148b249512dc8e22c1b1e9fc628d803e3f0fcca95a03e3a72952abb66f43a5796ace9db5cb6c73fb160111735cfd65102ecc923d02c21f6be591209d8921b6eee56515fda5b46c679dca38e0cb64299dd77cb3c839fc2ff27bc0736ad15f86f72a414fe5f81c48fa44e3a94b1b3485eeb8a8af071eb24fe6798fda53a3bb21480e07040bddb3b8b1daaf51662fbc0777bf4d733ca2cbf6f316622382b26c5dde4996e6f35d16afd83688a2f77ac5a2dd97e5b249b328b38caf3fad1ee796d3c814b34e4a2ac9317c70cff8cb78ef701c777ba0de9db860a593bf02f78d3f93a7bbf6f581d04ffd23b5dee959c68fa314ecf72dc14ff70e00fda055ac71a5f9fdd279fec8e6f16988acfdef28b5c7bdce8135))
(br 82
(pk 0 0 0x0)
(br 216
(pk 8 30 0xb246c993ab7b60b119986e465623ed0de92ecb94da2df293ad7119b95214da578af636338af312fc2bef168bc2b0058b1a6ba744947da745f9e5adcf70a1d1f553318762a22c1b3e5a6cecaf46b94ca72a34e9fe3177b2637c38d9318f58b97dd981b494edfa3735c574e0e329cc02ab6814ec8d3ac1d5294ceeb873cfe7f8dcbf3691c02d195873b60e0ce92fd0dc3492d7df81a4ae162c6e5b9695e19c7f5f839b40b7b87286c66fd866c97667ff98673a350b2bced199b8af3b422d8dd89647a331a4a9da31186a48b706c0615ae7e9bcc41d814573b38cd724f786cd6a19ac8192a763ba364c6237249c74e762da127bcef6b9de8c0f76a0b26893bd29daaf0adb49d5b90466357e3269cbe0da7657bc96ef7c3)
(pk 8 24 0x9b14bf447ca46c1d82b253b38fbc31e17bfa4465f44a16a874e30a4be9b4dc46f2af03b65771f4158e9a556c780485a05ffabc9483da76924187a8935e9c4e83e53bdda0bfb3f67eedad18bb65162b2492bf4579f5daef2365b3457addc9fb328ca9d6bbcf274a9de07ff8b5288d8dd38e7ca32e670dff4ef42ff19cc724cee3f5e82b1b11c1791dc890a2a0d7faf462f36c46ef0dc2ba48e49578c983ab3b5a19feef18cd3681da76c7535364921c97bc63e576a113a9a3777a37fc30af0318bff35c8d9fda1e2c35808c59ffde27614ff86797bbb6d96d0e1ac4363a5bb92d7cb)))))
(br 42
(pk 8 21 0x219cf2f8076f2513876b67741333dc497e8cb0acd94d8bd64a77f2669dabc7a5580e93de3f89688300e667f55927d662cddc653d5ca75bc7edbc92495e2bfc83a5abb5e7a9d9203b7bf49dab4ede6d71e590218dbc7f2bd32a2794a3d60e0d73c4337e893c5972df9bbd72daf18c78b00e923260d8672b7964a04b2f3cbebf47aa74ed185f05022fa13b99a0959648ec59fec75bf79e3d35dff)
(br 174
(pk 8 31 0x7910e3b23a0a5f70a11e99e9d5e9dd8e4e997e465ad1be69deec4ac422b5789d85d11fd12c75135c73ed9e4b6de2b2f8fd05de0e16e216fb60715bcddf2fbb53b2edc7fab4a3256c1c873af57df61bd963d0df64edcda9d257f8f2ab649e5bdc24ecacab0dbb53a37b6b2c3d7f46cc93970d4ef3cbe0a149ae0d964b4da5b95675c97cb78f4f2affd01dda439ffc44251074916e5165830bef92c9bc85af9e15cd929899ef0a48733d8e4a03cedda253ddfc2b77099ffc0f218e5830c65ba8677031bfb1487eb129e4da2cfc7d88de563f8502abc5792f5d21cd1d259b795e37f1032ddeb1d82510c1cfe7f9d62ceae099882ab0330f6dae0d8ac92e26d19643fe8f40e7fb9)
(pk 8 24 0x5b4669f55a1c4ce8662d573a1ffbcc364968ad93114d9675181df7a12d99689fabe8ad36ab2d7297acb77ee2d5e3bf0c6fc368c46cd7ff82c9ac5a526dbc460aed7172921c1c61aa544daa2fdf4e195197d56f372921c97a2c0a7961cd3962519cbe2f8ec428701ddeffdda9db63290ef59fc7d5399f5663deb1f608fff0ddccc03b6a5be5d36577e81968ca33ab48665acef73bc0596f8633510331e43efc940e23e8b249bf1d0870c03a1633829fcde140bb44b35df538caee67974162c362659d92b00bb7bf016f7517fce916e2deb2bddf30c17bc5be4b65b92265ff30dee77839fab7199bc95e7e1c4644d139032e2d198b43ab5559fcb4e62d618761cf79e89139fef29ac996e5157ab5b6558305bae0774584e6639762d7)))))))))
(br 108
(br 174
(br 116
(br 127
(pk 7 18 0x6efdb99a4df114f052e84bc45df6e548549f3ddfc89b385d7f4d5b80da7ad63d75c5d47b88380ebe2766eac2edd1e4f493b136ace47ab54a1a6702cba59b74643f44a69753a77664beab75905341be5565f96dee7f5397c7f4434a789e9275aadbf7297c147eea7b95)
(pk 9 30 0xaeb3ae7d559be731cfc9a865777132ab05b1d0bb97db673132dadf9a472c747f93e72e1804cf18fcaa4e5570dfc71cd5944fa0534952e8fe4f10f6393362e8d92aa25723c2668bbac8933dc72cc90a3e852a72fd8ddb51150eec75172db59d993fbf669423bb3cbfde31ccf79151e9758a4674a27485071d73bcd8fa076537299e1d7b65f12959ce614a9e55595d08b7cbe447febbe79212e9dcae47bf85bf5c157ede728450907c924cf21d771eef277325097e72dbf2b97c1907448eee76dd4776f1a6390a89f85b4149f63aec48f00944c6aef241891f974b244de21a91ddee0708ce8c6fe9b13696cc6e961cda3b8ca9cde592f9fb5f5e6c333c7fde1dc6c7cb64e044348e3977d97ef3631088a640b3b26f3753ed9b44ea2074ed4c4df7a4f95cdfdf1649fd5287e498df517b6a715212db3cba5728b9906d602d247f4781c44865ffbca33a51f3c27bf9b4a7377577dbc7f63a3f01caf534e8afdf665d52844ebc1b3994c8eef81c7a2aef70a75bf5395cdeeb126be24c6884890df4f54cbe474253d1375d659b63d1296ec31c8f4be911be3475aba74cf2ebbcd))
(br 106
(pk 9 30 0x2e894c97f418ae9c94393111d9ea2272f8629315937044a31328e48bbe4de3999ca6538093622eb094cb37923521d70569995c4ef24a66e15acc749a897daf3a47654d2937c27478ab95bf3298fc82366e56fd687e0ca2ae3406fe0191253ac1714ced7b1cfe5715e8afc2e98bf5d2a9653252fbbe7f25333cb4eb0d6f06a882c5486622b4fcbfef05618b28766f59d990a5d495d27b8cf3f0c4927a660f492664e7f0c47edf0928f3ddd2b659b1d93def2d795d084eebbb82535fa8a6c0b1b93dba6598acee1410c5d64a1a21570cf1c97f79dc3ba1368cdf18f372a1368f4fe39a96fc5f310f4431d79906997443ff7974a862759393675936de498e55c0ed856742206dbec5d9b0d8926770c49d94de6058aa880435de7e144daa4f7264de27709d73dd262fcc4f33a012d7ba4ee39fceb336fc3d577799e4201850ec0b33c351e5b772d130184cbf32bf6ef6fc932f895d5bc15058e4db3ceb0ffa13799e4ac7396b3a94a672d927d74ed4b5ecc8ebefce5b5e82fe18e6d99779fdaf6f8ef3fb3213b61a499bcdf1cbaaced7b1de53adfa6ddc9b3fbd)
(br 101
(br 112
(pk 8 20 0x73317db9b4b73f967638dd8c5a944bd27b89c1b912b1ff4d8c9b9e4ade1dd444e321ba523ba49d07607d73e807532ddcca9afa06d24a2b463159d2fede2b4f468ea18760398ba58ea93324afe548ff6e9948df188532da6cc7f5b2521bf35244a4e039bf67076b3ebc4af7420ec5b876c3a766527c54932d3dd534e9cc393e83b59c567f6f053fd44ce159c02cb53b9ee103e399e0a6114d9945ed8e693019f4b64a4b6df2a44c639a6f29c766e796e8e23ad1a1f4d90c4f4eeb3b5e59b325f58aa22ccd86229248b4df26c46e5d15b5ecca5753fc1)
(pk 9 28 0x1d20701d286b833dc3215251a4995dc3c2191c8c47d154ead80cf41d8e87307d783706b659b85be0c85645fc2dc1c480ce94a4f7a0ed1fa25480c88045639f5cfc3f82f3215a0b32a2895f47f035b770fad7868e4292506625458e6780efe5d18b327702d244a132df13ba8d3f9964ce0b4bd6d05697a6b86865520c9f8735b06b4ee34bf8a95e9c250de74b69e4e9506d1fbd757fecc805af13ddcb5bc0e6d20dd759cdecb17db62637a12d96d04b58c3b24c637f18863205bceb8cb6f841ae624abd063ed45c865e0ee740ec26f8cae49f45ad74a5d44f0196ed72d6de2524cbc634982041f9e031a1023b21deadf00ea733ddf66909cdae9d718c1c0b250f404df1fc94a891d2f5961d83b4202c934f01cbaa2a76eace059a41ba8b5d7008fa263208eb7631bad97d3793623925511cc026f6eace05f0944ac27c175cb23266509748cd))
(pk 9 32 0xc92535a05e2936bf3941dbbe33244d4e09fafd5af16592be4dde9eee94bd4463ef2d13a4fb853aee311f4cf15829924772cd384c36ad188ef94cc74b66cefa91f4261419feae8fd72c7637d6d8a7b2d789484c640daf2f1294a63e9d90e79ec8434ce0a6dbed6b32bae190081c2659b73df1876d205373ddc69a7756df627feb792f24d6c331d9ee4c83b1315629bd44cf5f8b6187df6dddd26918aa53a137c63e850ecc55d059458aa72fd5c199ba6485b7fb0cdbd36191bc766795cd2845fa24840b4d9ecbaf040636ab25b89c0cbf05664de3b929b61939672c13484c22df152bde9441ea64ee5a824a2fd6e324bed68f8329e25f8d866d16e732ffbeea2a1528afcb736babbe2d4a3e8312bf44ad75e90ee85f4d2414c8fa844ab71247656628921b79968dcdaeadd155932994e631b8363d265fa3999d172faeedca2f7a3e92607d225151597f3a653ea25f5861da6c541da6fdbb73c9302d4cc397976e6eb960c9dcb38a0c9b83b2561e362b0a94edf35c8f4910f4f786d06529c26e133976c8f032da7d87dfe97e4934bab78e65b1b333cae3151252d0acdeef99ea2ee3996cd8b2022fe7459058892aef37a897e5a7a1e6c6875cc7a848cd7f))))
(br 180
(br 127
(br 116
(pk 6 21 0x7ea77edde891174d3baa48f33c077b8e67eb7cdc1bf933f1d3cb48889adf415bdf845f165b11ffcb756138f7ab56ac5ae81bf2a9d1f117056fcffd70e793dffb74448f19)
(pk 9 44 0xef5ac76cc936662f8d6cd4a4a27303a4c721a5b862f8c7207891bb7f348ebd729289cbda949f2f5ee0345cd7f2cfbcf713952a60ace77b16a72c9366b66a52c74e30d2dc7f2a82fcb7289dfb33c8fbdd27c66b3f5c18bf8fa4733c34b2a92553b958ea4f9efc218f51caff363febceeddd99ee390396ea2e261ee678e1ee62371102dcaebb16ba32af8fc9b37435d1e5b97c9f4e7baeb5ec76fc0b4cebd15235117e2649a0b17563ae7e7301ed86545c44b709b1d12b45295aa777b32394dbff5171f5e789c7e189fc4e72d758e18d4852d8f7897e91ea763a9a5a191399445ca6f97544660a678fddc737c649baecc832dfbf8fe2677b2ad60a7783b1c45047ed239b0c510a47d9388eb58e0e138fd745a721901da403dcd945a45524d8cc9315138fc9b31f594d672cd7a6902ce8b7311312dd58625b8b3b118cfcd2113d0c8e473a20fc1d18dc22d255613db2f71675ddf942d69559be33ea13af5525d77d9cca2e66c5ad89f911cd70c4cc7a538cbcf7626d150dce4335f96c56e1ca9da4471a3fa507e637a3c8e57a6e5f8ce2f))
(br 117
(pk 8 29 0xa70327d37289f963b47cb2ea29e8816b6635a3e5d1ea32d3123fe79b4a28e084acae894dba9b69d1e5e9c9cc94eb2f944657f06ffa566d1fd28ba8e2e82d1f618b4e43ef2939e2d99eeddfc323b24c0e0ec6cca38e9f97c26d1fc3ff66eebea6c5f42a4f98b4a0a5a4a2e26678c3387171b976e497f052533c2693e9be5266c568fcc35f052c3dff78beb718db16a72d05ef79e31b26490a05fa0a5d79fddb932f2592dd04be54c58664f31a8bb32b5bb136a4f8fdc3de2651bcf7fe5d1c926824abf0845b7f1d8fd3667b17de5903c991dd293dffa0dc8b4c583d860a1d9956b033deee346ebf968670c91)
(br 112
(pk 8 31 0x12894bf829ccb432968fa5f0ceca22c76ace6a90d98aa13dcc45ae58e43dc1c3122e1752f9264aba0ef1c129737701c435799062d434336b38392edbeb8ccad1c862f73f10adbac1debc2b665367b83bc763a19cfe55ad039dc32d7b3c773dcb4bb125b1b96a2608e6ef2d130c272d671c98dee6fa5a876825ba22b0f753a5270cf7ba6d4f8a1f7cf0c0bbbdc68f73ec540ed05c23e838e75e666ac4a448e0652a6d33bae653c7537d8fb11558e5696c7bd1413bb5e3dea536ab1146411947674edf1c8c80e7d1ea6cb34ceab1139989afea1cece4a3dff4b43b766548d5b13f23c9d16b4169f7c85026e3272d56b5912fe168fa321407099680f676bdfb2dd8e18b7c5f5997e1a8c138f9cc94a25f2dcb4bf7ed6b25822f)
(pk 9 34 0x2131defb918eae7bc8432fe4682d7972cf2b8e4bdf213039740a47cab08bdc81cfeefc09779592590e684630ec27f3725d2b965be7286fdcf7d39de777b8b70bcfd6be5cab5cffe139f72abe53981d127b8163ed970d8c6ef5ced4c305371dc157cc5ca7ef1146778e57f2b96f8e9e4ffbf3ff6fc88dc7f3af8b1906839ca7217de8ebbfaf50445bf2e994fb6c3ffc60da6dc36c4a47d3998edea11c8651272dbf59ccf664eb2e84daf63b161d95d05e42f312e5def2d23b86477df81e591f414d23147c72072b975042f7961087bce67e5291fa242644d39260bcfa30e5326dcb1502c7a0a47ad815e5cc4ec70ec45de47c3b6e8f445c4e13f7a6cef136bcf65d716c2bae327bbf83b42823f937deee6fdd6081eb8889cc2a70cec75b3f84d0486acef1fb48eb39e2cab110bc0ec5aead))))
(br 210
(br 176
(pk 7 19 0x2a7c20b4e6b9be33f1700f3f5a571b4e4ba0a4fb3f98b3104f14bbf1719065240c832920cb54484fe4a6fe5f6eef778dc5cd711b7d0e867d23bc68c8c54484ae5c9bf94ba7f24e2a08ca4e1c864deefc9)
(br 184
(pk 9 29 0x792e9b4b5875cbcf18e9b46d4980c762a72a11ff7945d1c422ccdfec5c8ffbc194214936217bbe3923a506c778fcbaecc1bbe3923b2e617fe82b6b4161fb174654c3b2c996491ef7993c08caa7060dbcf05484629b2d7e5f7bcf06dbe0b04c65df3bdb4394774bae7591865065fcda5bde47414ce65ba472eb91e2dd165bcd3c9983237eee5c9871024f1d9b66a1d052874da15af1fccfbc7ef217a0b9433c32dcac0598cba399981b0d4e6d3096cf4b24e0fb6c020a03d09862669019f8e5c766c06321fb7c77df9ccae54bbc0cd25512613ff9a62dd75a33c7d168e67d5bb762ebdf23b9847e1482a68cce403e510cd9dd0536e4035a0a2f1a1d7f3f196d95fb77dbf708c4ae5d729de277f2d1f40b0ee35bf709fc7fef731fce60c398369151df6d085a33013bdcdfb033f0fc62efb94935c9fdde61c1b1daf213bd58c6b6ecc931ac32ebb5ee12b9758e893b8ba84d2eb3a5de7f3ac0b216fd6dc21a261cb6b033f6eec77c6cc8adb2bace1ff1d1c8644e26691fdccb6ebbd1dcfec2f7)
(br 196
(pk 9 30 0xc8185219dcac379b2ea997d0652416821781ec51162cb68360a5bdc4ef317dcf749bc9b12b8196432efa5151c2563d2ca38d92c865e7e7833a691dae72adc6bbcf167bd6865538d6c943a2b03cb73bfdbbcf0c9d2c5f94b6b50416e8b23aec4ef03368a40e178ce889b5bef1f43b4d0650bc8c58cb3cdf866a435c64813cd293f4329d3595c5955b7ec93252aa6890fcabc9e464c7c5ad0ae35ade3adfe5c9d37c0dee7e18ef679ae89116c5c0ae1b6fd0c95d949d549bc15fa49b175cad969de321d839530587419038a3bf2dd86572109886d81c55e78b98ffa2dc74ca01ed9e8ee13e9e516fae0afd984df1f5af3b9a42f448cd3419f304680a7a45023686494d637f846cfe8ee2b4a419874a2b73e36b98ef2a52653681c65d48c7773318b8f45caed798e19498da335a2d19fd7e5098a832c23406f3d74251a062b7af7)
(pk 9 30 0x584e3def11d7b8e4271a29e6f94132695af37e9a691f6657c6ef8add2eb82b944ec275c42620af377dde49414d8625659f84727599859a2273dc66bd0572a31aec991d1c9b4eb0e6e4f70605034d92495996bcfe05b266118bbe893be395a037b8b4169c566f9443492e11eeb5df79a6c56393accc37c169b0384cda5a0d7b8cfbcb63b831f9b4c26fa3ecce162b264a0719984dabd41795c9fddf32892a2a731748ac5ecc999691e13036fe3d2ca0ad9281a27f3b53ce5c636f0378b1c46f286b49185b534c74613958f7ef85635f787b93f984bca2f1272664c16248351b157273532f4851201233483418fa314d0664e3909cc6c5c680f97c8660dba4dec518a07c2345e4d394e5658db9084920a34263f37de7f78140ceea93162be51afde396508c34ccca2770af477ef037b94e5a3dfbc5a4e490bdfc6fcdfdc85e72831a5a7f18c1e8b3ca9cfefd412162c157a6f4d0e5a3a6b8e4ca3dfc8d18bad6d1841632e7393329a53018163327168bc56b7))))
(br 192
(br 151
(pk 6 17 0x5384d366e49331f88d69e40b5e88de41994e42b2d5b87e06bf017cac59298572796f02a24295381a0ae43b169fbc8d)
(br 116
(pk 8 21 0x105c2df8ef891ca847d3de6cbe3bb7bac22ef0d23df64af447bb961ff37c8ffb2b3bd91caef0aa93ddff9be1ed127838ebcc96ddefe3ba0977281ef31932e92ddc5e605077ca34ef6d16c89b8451e5482afc1af20c6d390e5bf039b47ef2a97b893eb3a0b69380de4ee39110517f0728131677f667669f47ae2242bb6c599fde8215bac34733477bfe7bb48693b96e6cbe3d59db57999fde37417291ea913b16060b)
(br 101
(pk 8 22 0xb0ce88da51410178b3162e15db373b9640dd5d24a1bc940b2495b15449c9ab718ce44aa98d1c8a46ea2ebadb298fb1f58b32f8b863d9997fd0ce02e9c4e6f2dcfeb47636cbe89c9434b49e4405a89bea77eb1613369dc840e25bd019fcdaebad159bf94253f004ca1386f66d784c1aff998fe7d332d79fd0b162d05833e92d89165466c1a275b803b2998b7ebbb362c2605a31def41ad2f7)
(pk 9 34 0x8b996415fb14e5ab523cdafb261313325775bae4a15bb89d6cbad7aa5bf6385ff79bef4eb97f3631fbcee0c1dbae612eb7ec76bc4e7d194e683b0315a6fbcdac513b1d7ad24d5b80b03e5065c733ef48402a2132b974d2b3bdc6902d6832bdc4e425a3e87666bd4d8281801659a030cb35caef2b79853f6d04449a0ecfd9a0e771faf724c3b0118b99adcb644b6de26cad74b512d795dbe0388af402c584d12766458ee7b8765bb966c653dc2631611ac0cb25bd700477a6e6db4113b9552576bc0cb426f645a2695b2b49c5d206ff842ca3150d392babbec1dd16396e5749f0f472cc2ca4e779f46fbd914e3b13e50262b484c25272dc58b3d9099a47d2bf6675c6cdbbd1f666cd95218bbc765d064d28d3e2e199f1837b8ba07057e18bbcb47d6fcc598a92cbbbe2b264214f055292b91b63b4e79e2e77db3050f7494dd09ad7496e23342bb965f84f1cdfa6cd8f8cc47d064d7788deb5e65ddec230c118ab58b18a77fc60335122529b30b5ebd21416905bf8fc772e9845b34e46f1c60d8aed8e40c8d44263e96802d2d7a08bdef2fe68d))))
(br 172
(pk 7 19 0x28efc7f9a11bcc9c8fe14c25bab0e75e4def1879a7d80b6d09ffbc990ecbe81e5ba75931c9b495048f0c654682fef2dd30db53ab96bcbd4ca89a47e6127014cca9a6eab23c8431b6ba559de4c964b70cea2277f5a327357a825a5d1c8ba14a9e4b431e05524f1e953177f16e2bff0fed2ba18974cf6521e5)
(br 72
(pk 0 0 0x0)
(br 177
(pk 6 17 0xd35533653c47de71bf70e3dc363dd7e0776f2fbf04d863ea1d0e78f4297664246a29d6b81b15465765c7aa984d8b35f0e6343a6521e52dc2a7227)
(br 165
(pk 5 16 0x11acbccbe91b1c7ca456078b58cb739b75edc0695726d15)
(pk 9 28 0x2fa313a8831bfdef3c842d9a6f93675924ed588dffe422defcbe615ca7626a6098bac34d478e87fcb45e2d9ab9779def8dfc868b8cb2f6775e5115319d97512fa5a8d13338fe46a998c0ce8d745d6d512decc2355cee2c0798cdaecc84efa2e64d18b61adcd4699cbb7398fcc2ca5b0ceb70542f74b162f8dcb75d1eb6fb7c68db9e73094bf369c2651829cc7d79e4906737653645fe516c105a8c26f8d766c46cb05d9a8ccb6c5aa7890dcc7867b8766fe6fbe32fb6a3f959a5fb8494fb1c9a1d8a8ced7aa43bdb4eb9456ac3fdb6fee4dfb49d9b08fc3f5a6e78f556a73285ef2a7bfa261d388d65df30d2953fd3696fa4ef367b32da76e44d1731d7e31ed8df662eb7132913b8bae83f1ef6f7e5bfc65b15471be92394e2ce66fbf42f11c4adae4ecca8556ebe37cb603042ea8965d3ca5fa61fb72496ef27f32e3a328fd3abd676e5d055c856acbd130fbf3fff18e97c21bff134ceb38fe5f30d19b48e23d4cf6ebf6f8cba2153fa25d997425202f37fc13c59bf2fdcc1fefda46fb0d24415d5ba360d3c9a2a2717a9a9430a55ab15fa2de051b35fbc7fe50e7efc3bcb77ea713db7e9f2c4c84b901cd5d30fb32e4fff0d33bbcb7cfdd)))))))))
(br 174
(br 78
(br 116
(br 112
(pk 8 32 0xe3990d988456e91fea6ea94797f59174d16eb895cb0ae4326c4f395d7ba6c55361bab854e4295d76649bb693ef58bb35d2319595eee65835cb3874a22024d8ba5bb0d53754a3d7625790ee95b03f9e28bb5ec7773f1dc7ff24e1596e077624dd11399643a4c63f16ebd6438d0bbfb39643526bc43a1ef1fd4eefbe33c9eea716e6ec3376a6e979a535e97a7830ad7cfd0bbe6ce22013beea5d728b98edf5172c7c6272dc2966521e3b86743d5fbf612aebcb484545c4a858e376df6e97ebf9ba3727a1c2701c188bf65f1a6390cd9c27f5490fde2eb1c86d851a04ee9b0d8b3277d4ee3ff9cb3765306ff1ac84f9afe1dcddf965f06476e7a0dfff0d86e06141ad205226bc85da9d3baccd022a0d93d1f4d1ebaed78b3543ea177ae86253beba8f6f)
(pk 9 34 0x3fff2efb8521aa443ca37fe9ee59396066a1c4b7e115d3f6d02fe2cddc59a5e7fe0fbec39644de7efff32fb333c42939b0a2e6cd72cc682b7fe4f3fcd9cb3adbf33fbc895f3fa789c0c6ff91b91d3c912ba243748b69f3cb03a94348622ffeb566c4a86df8f4cf665d71ae22dba8fbffefb3ae21b43016b33ff76449b2dda9d243379b5edd45929b2dcfe72c72d2f3f86cfcb32679df5f6c7e1dcff6d365788ba74df2db2c9bc1d12fb6c96647f4485c533e388fdb278fd3583aa5299dd77663d3788936a2c0410bfba95ccb24dda271fc2e810a1b7e215d3cebc7e99d8e67bae8977da1c319b6d84244f4ee058ffcea3eb5996e23f00ba8aa3c5d35e5b91f3665bc90e5f05009bc6f5162b10e4845d7796e9fc97a8b5925eb300ea7ba5ff86f9bc15af8775691a8687766c73ae4387b6dff33c01697107))
(br 81
(pk 8 25 0x1af332748ecfea73b937bcccf2b4bec515cd9089c7af20590ea72f9ff753dddee96939468be15cddebc819ee97b95df2fd9915a684dd2a7e2ed2f90e74db75f6e26b197e5167bba54e05a3ecb8f41b0d0100d8e66f2bd0dc76ea4863ff7d7a2b0ec88b49dca2d773caf4639ae52fd7d39508635a341a872fadce50533552158ecb25f79e1a065a198336bc8744e1f430981a67ff9beb697b95df366bbb5974f0efda1ffb188529a6cbe9b9ffbbde5367fe5643a753c63d0c7a66768d04ef431addd2d20c6565b97e66fdaf4d3971fc7a8f167a9d63e61836cba3e6b90e5f0993dde54225a4ede3bb1daf213f0ffdaeb97c779bc9)
(br 118
(pk 6 24 0x31cccd733d34b48f26808436e7828b3dd65c1b751b8d33a438566f12614b3b621c91089e664383857af7f7fe5f)
(br 143
(pk 5 9 0x3f850d37c1b4d90e221516e4adea242d237)
(br 101
(pk 9 34 0xfcfe2a0cbea4f8fceecc8299e5d6390b5895116e0b02a8b3ae6b8d089e8d75ad20101898d21aaf2104e6885a79fd6b211395ea71e9bc1c03b4a16ebbff46c27854d9be57994ff8fdd9889dcdc9d32daf2b277a437a6b2daffd0e9076fbf5d71b95e87073350e819bf0763a6cbae10ec56272bc84b33b836236c252b1fc9c7fa27ea8b79e7709c94baea4f110a056e8b793efcb5b375cee99cfe13278331b06c548fedc42f6f5228959887f4ab4425aa954d8e51606a2313d04e0d44574e512501d759d0374a4f01dfd2106daf28b15bcc7a9d75e9145cd8b40e9d2cbcdd20d953edc44b36bd36ea346353964b75b15749a4dcf4a1bb73c368f87fcc6d7852859b9e94ed70dc1527c565b9669b42036c6444e05251aeade0de9cb7756eb152f7e888e587622624a5798a3459b5e9b42255394586e39694e4a061acb88cd1af373bec192968683f133389fc933b9be4f7b70d4e98f6cb4a2daf02d7af7)
(pk 9 32 0x270a02abb7e5a337c61dfb7379ff1297115baeeab591ef8df64ba5bd0cea21912939afe68112966508432f6e8adc4b7605a9dc3594c0c68bfd8331292bdb0132c1b32d49f3adc25f5d7033b804a9a51b9366896391033b6fe5a312bb1e6c18be30523aca6e169f1e89c0c932fc3b6a183665ace394499b1c020e6793618dbc13f16864a68102d6e44fde28b3498b33fe77278f56b16fee5e340e1cb32a1836cb80814cba5eb4df45a833e2f32faeab3728b37b27c73b362bcac978047aecdd75ac1c6f9668d80dde5791b7bbf80fd22d658f651ed211750cdd75e9267ed084dfc02199b8accb03cce1ff4d7728b036398efd036195ee90a74959bcbf0d06f334a6c70ba7b9be94c0b0381bbcdf36579962b2d6079a4786b495d7ae586f4d1d20a7b8f788b36bb2e0dba999214da8876e177894b1d6b2cc627795cbcd0dbc6e2b5423eb1ed86df685df672c68b24d12011f4636e68d33a66109d6c7665d23d709bc6e660156afd1cbb67b20e349d6e91e83699d9972b149e074e95dc2fd8c4de9ab60cdbeef42ef67d7045c8b3dfd94421d9bc9e274ceeae22b6a1be349f03a24425ad2c77099e87136066f7fd79993495daf3f))))))
(br 72
(br 76
(pk 6 23 0x1bd74b47e05b2456491359e6d63925922b6908816ba69ab1e97df1b853429dceb97f44ebab819cd8ad9246676363a71e25da5115b67f18e150e2e89b2e07)
(br 116
(pk 9 38 0xcced37fb552894d8f44edfa6b85eb42dbe9a4213acbfda274d764c7664e5b9552df31ddadfb1526210cd7d750e3b32f56a325984ead4ddb8ecaedc90fae2ce8775d5c215744bf6dfbf87652fc706198deef4ed0e5961d5a974cb63a6bff678af1597ccf24cb29d8363d01d24bbeac056ba1657b89d6df92907d7acf8d6467b797c43d737dda662c916768c8ffcbd93d49a1759965343bae49a6bd61ecd887a97edc232d5d09fccf01d1f0d76699dda89c71bb72edc0d5a894ed43d76808eba5335d923b1c73f8432ea436d5dad436fc655a80e88128808ff9292495ccb47477d58d72149379a48eb6a20552574d1a4cf0764dac3334a8a6b6a7651f1295ac84072f0cdd60595ddcecc21d0b7ccf4d0f2d0e7703a3fd710b190d81aad6b00bb46eded8de176d9962b36897acb6eb00adf250ead8dd7664cb42559e9d7e22dbac196c6814de427d3aeab012b956cf10bd67595c438ed2559749b00f11dc85d671ffd8d81bae679988472c73f00345e688496ae52140cfe2b02deb33c7fca5b3bf691)
(pk 8 29 0xab65a570862efaccf2132d6b133b818a133fd9a56c5545c25b4221758b6855e2dc4d8e145bb2c3e82189bf62e988699ea918dbc22859d68fb0e1be21a19113975a5527f086b6b41a56e666f5bf596c9b332b17461c296975c27f9b0b5a789bd6b1599eee08bf675a9ccc55eb02c9321510d7795e5a7e12addee2ce4ba42cccf7ad8ee23e9641b332f996a7035acee5a19cd8fb49ab07a30742cbc5965b2ee9139a639fc0b5655ed455e1cae0db24a8b4fccb7ed9702898087588bf8435ac6665994547e42697ecbbda36b1cbf2143867cbcf640dbf64b1c025775ceb99e5a4d6390862cf1267d0d1bd68ac0267eb12f4d332fc8d9ecbaef30a224cb3334a1c332a76ed44226b69b0716405fd9ef5)))
(br 192
(br 116
(pk 8 24 0x2ea67793aef20c6e54d39664ce36275dbc5b33d1cf1f475dbeabc362c7413ad0e797fe3ecd1bef5c43be593cba1cf00966ffd675491d4ec0ceb9b1d70816a84f4b37feed3ded87ac7ad4efbd020d8649ee8742e566552d3e1a72c9b4486a77e46ec76fc9bef1f9e5d76647e1a012fbe39a4d93b212fd997c61b3608bf6c4cd6a475bea27f6f97c6fd9d9910cec3fb7c6f93a1c7a068edcb39bfb4ed499ee24892eb5397e5d396cc9ee3aece3adbc7dffcb3892df012ccb61bb7cf73fe81086b537acf3483d73ae4eece1affd5a96606498fa4751dbf9036d03363790ec74d843678df476ed02a20867d02bac6facdda7ba6c021b16933)
(br 81
(pk 8 25 0x32810f55e6f3b574ebffe7b992b49a26b65fa1a3d1b354a194ab53d9329eeb3969219f843af1b8fd349fdaf961ee9a5737f68636bfb49e10ece6cbaef206cb24cc485671959e24cf43b2dc372b2d3bede410354b322b3796b185a82eb1ec4bc8c66b808d91fc434f0d7278d997ce59090e1ad206ccc54e0115a432a477d71a58717effcb6cee91bc2c066309d0bdccc4129fc884769a373f998fdbe7489dca065910b27f435df2ec9f13d36f40299d69a36666217b95dbf1e9cb664b4f657b6ce50b33b1093cb3daf2a972a5e06cb1eb1c4edfb5e21695b13)
(pk 9 27 0x84d2eba9d3643a7b5e219a6f37c4f34851b9dab52f19e3126a4c9e4396b328b56866bc430ddbe6f26926439cb54a4fa6dc23e8854a5d637d1d0fbccfc626da428b3396d780999da12fecc14cda504339b278dfd7aa4b4cf35e0299dbe9ecbae2fd39ee177c39e017e9699eed419a0bad266f78580a672d27dda4a661bedbf2bb94f7033d92d75d991085b6137df48e4da1a4a9789ceb95a4f88729dbe664dc932de88349609d70efae3e9b512e2f306cb7a25d49f138df494d8f435093653876e906cb75cf3366b6637e948042710c7fcfa72c063e89c691dbbb34744b05944272dee66df4cc8c6d737e35ca824bc9e14a7e9216eb945b798a0d98d2f0628b53b14936ff5ed226c654a54fb1b158737c9ee93324f8862766323ad3ea9b153606eb8673b33d350e9c3b18caccdbf1b34ceefb6fbfa068876f89ccca14ec936bccc1dabc0d346bdbfff86736df8c5cb672696e764c84ca41a6c65a76e1b16fcd297bbedd994e9a3ea6d3c439395aad9eb5e261f40b6da04b32bc362ecc4e7f034d90e1d9f2dd737c7ef67c8de4f099bec530efee11bb1c0524fc830e787bf92b86b7faf26c113e4335e7e41b6efbd)))
(br 180
(pk 7 20 0x13bd036b476e0d9520cf3af6b91d2e53cb45b92447f249cca0d13dccf2e9687684b9515f8bff6e5f579e69c5a5143de77899492b276b3b857336791be696bde415fc63273c832d108adedcf79d97d4e94cc27694cc5bf92fbd65a4749e252795a9c2fa1ef2e4154e0d92bdb62a54e0c84f2af1565cd2b58f469490e7b5eef13)
(br 196
(pk 9 23 0x7fd0b1ff249bfc893eb00b244a82e20ec5ea48337a76d232cd21a1437a716e48ba9d75cf4e5a931b3f3ddae1584a06159272b7b8974aff221e671e8762640465f7d86c439ffa59c63c92534bbec567f05ed05b347d6644dfb2e9cb2fd36eb99456f5db08239e35cc79da1c34bf53b3b73f5340d45b7c061b1a67443d9c69011e92621dfff5ddae3723c9e5bcbe0170bbd52897ad5aace5ae242136b8cbedd78e12eb1ddf7f6bce58aa088524f58d1fe6dff96d8e1472fae6598df7dc7dd980fff1cb6326d6a3ae0c935b213ae14feba126cb6cc75c6adbff823295e5601b29fc29945ca2eca023aede1a3bf251700ad8b85de3f150de8595fb33c9b24e75ffa76d7a26ce62965e7a88691c94ebb7b5ebf3bc5f80c37d6ecd25e792f6904ebbcd171f5ffdc9f640aad50429333b7fdedccb74965f967e5b787d378316a0a530de0c68b48524c73f9bd7e2fd04567fd78343742591d85fbf80b7c7f23e51700a253a6fb5e9d8d0efc92989293feb2098dfad7e24a11295856495d3ae5929db434945d5f056f1fc490d8f5da49a6dc4ffe3b71ffecee5a41af733)
(pk 9 27 0x1953653996650a5a238fab92e55e5ffd14eb74d8b50db17285363d7ad6b0eddf2fa1c43da3b1a25621c35dff79baef5999965f33fbc1e95f72cb96876198295cb5365975dfdda06a736bd653b2d244da4ebcb9c906fdc85206d7055b4e8f2921d9d6892ca7606cc97d052532f9340d9e5aed3e32ddde24bf8fe14a52eb77cf40a4d9d6b6e17ae69661d97c526f999e75ede6f249eec9632d22d6695e68175bae5993b0a7cb129f7da8b8995975b32ceb90b65c997e8acdeeb97dc47f65427ebacb4f72533376a9c85cea519670862deef03076cf5b29d296a08e44772c4b3a21248adeb779bdbeed3ac3a5bd0a0819cb4a67adf18860876b672dfc47538ac94ca744fe4a672d0429996b5171ca0a8929d7368d842fb5bcb2c72bc7ad78a96f414da895aad2bdaff20541064da4a744c4e9bfcb3290d6b4db7e823d713addeecdafbd))))))
(br 180
(br 96
(br 117
(pk 8 20 0xca2d8ecb7bcb749f3c9ea6c26fb2827e8fe8277a89591d365b893f24aca2deb9cc266e0cdc912ecc57b298c153a3e7349f09ae5de06456623d7fe24c4d1f3996ef2845bd71a8393b3f96e492880b2b23c163c1be67c9044c8f3bcd4b4fa415d00fde656e873ccb0ac0e0f1fcfa6b80f976192601cc4d711706ffcbad20ca4999ef581c484d93239fcb54536f3fbddc658aa6c29038ca693130ae4267739)
(pk 9 31 0x4d80db09ee72f3cbe0799ec7745852a70d467f238334426ee1fb14832ce7a30cbff6ebdc0b32ed711d39cc0e0da47f4964809af5dd45ee07e46fddc1b157e9aed79fee42bee48ebd09bcf04d19966e0c968feaf4230af5865d328f7064e2b4106e3234a3d6d527cb2311ec282ab3e87ba3eab3fead40b4ceb384cab32a3d8f39bf46eb6820cc406d576c766b923dd4920d8cbf66bace059cdfa371ded9071e3fde9745dab1a5122a077feb6374165832e50972c22be50ca2e4666ce66670c9b90cf96fd22d51e44a3076fe3a2c64c2af772d89877bd6932c0e1dc9e923bdebf64609838effab6316bccb06249a4ca3e95effeac24d522b63b0290c0bb6466591e6516c65eb3f91e7332b9556eed7b32313492508d2b7bc3dc8ddd36396384ccf7903994baa2e3e8c4b4af4135))
(br 106
(pk 0 0 0x0)
(br 84
(br 116
(pk 8 22 0x1dfff8dcfd779f2cd7eb82fc791fe50fe19e58290c1418cd125d6386eeb0ffbc27693ff57fd93aee5639a44e72c7c943ff75a133d4e0bde410dc1b3e83ecc639d7de7d945ca90c7f333ff065f3b3499d9bac3d371081b5c067ef71d67b985932e8199967a0bc90796ce1fccc0cb7664560a213e86e27f267b94426813771613affa1ebd91ee07a78d7b5b987d353174352f74d8a855e41c7d4e4700ff26e1ae6e037bf6603b383ff3ca349846a0a3fef1cb664f26a61034dad6e61990a0bf2ddf6e5607f413bbc673bff2d467642dde734f09c85de64cde673bc4e413dddea71f65176b7ea7699c9e34337ebecace3f052e9a51e24f9ee661f55e2be6cf23306a71b8f7b393ce61b6f8eb6363f1de56693ecd)
(br 112
(br 151
(pk 6 19 0x5a6e3f169cb3eb97365af59883ec67b3398b7578af6159c6be41b958fcbf678157cf23446d24a5396e383195b891cfe35054d8ace3ecaf2fc358e4b051f)
(br 101
(pk 8 28 0x71a22cb247a9cf24945a76e212508c8334e7e83184c49c8e3915145e8a301cd8515f596089fa23954b88cb2594d1251f3d8e18e64a3813a2d1c7fd24655782862158fb45be158e5368941c79fa4e0fa154e0cec4af7301ced672537184941468b3cdb29868e5c484ca4fa3f8fb7311c76538692938624713b1757bd6b43fcdb1d1cb3bb70d9e6528feaf1d742c6cfe737ff52539392630336344aa75af7)
(pk 9 30 0xef3d5114e77a4d10ec4e4a1b354a120f7d8930603255b8ef4d42140b921d6864f9df3633ca5272cbf5b32dd8e926a70d9b449bea2e189877fc75f78fa9db8a9d09deaf108863e2157bf8cf396b59267f0551737c94af415d1df1fd784e15b891d8a62264502765f9653f9e8f8e5df64a1bfa3bd095e77cd2ebf6e61f5369a32a15b337c735d93e108760bde5d2260d9f1e10813e94eb18bbccf308d9b5e72caf13bfa431fbdcb6272ee3893193677e95e77bf5cc9493eeedc697cc7884c56cd92fea90a3fcd33d8e24cfc0b0413853fb29996ecd8e3f3de9c0c868fee5b5f8f7ede6cc827fcba4f86394c9a7267b1e6c53d6a7dad0dc2b492cbcf2362926093249ba10ad53de339debf0afdb872c626fb3da72a5be1f5056e779df8f67019edd26f731eb7d677e4a25edc6a72d04cafd708579e5f1f659264d761876538ce3934aa48cba64bdc7f9a3f3bfd65b8195)))
(pk 8 31 0x59d4521b1c567eca6892786e033f1923c15939a83f5a8c469d85ec26811f608e6355997e2d3d96bdc23537e6c09f9b663c626106ce527f4e0671e84f20b414e4bffa3ec372b61b843226493af1f3fe796f8fe680c6e18cdbd0281a495bf226bd211f84e0c1b8f6bca8b43d6393b962d00f616bcdc4feb0320c9437943d06e15812335c6a4cb1b3ad5267b1c4d7a7fc5492c95bef2690b283253e65ee086d8c44eef49f4124b24f7617f085fdeb1af249393d8a0c8e0346758fe07de03479de06319b049f20f94318c4184c8d6cc56ec49ecc945af4f721659e47f28867cb2b5e1fbd6612f91ff6426735b315a243484bb4e6484fe4148f212e953c862fe93e3d32c848f24c2635252fcd1ae2f69)))
(br 165
(pk 7 22 0x16ddf29a6c4f38e57896e47e5ae109bdde41857a898fc989e7a4d922b0195e140c419b8bc1983f58f266571aada258af58d5e80a375a350a47e6914a4cfcae66837f3c293dcaf1597d0d3e8143534a854dbca2ddc4ee4a078291)
(br 93
(pk 7 31 0xc44330994a198554b7c613116e059b46e7d089583edba67924e1a4b36975c6ad796527d995484d1272c0e6d92c71fb84cbf91338603b694079f61fad7b8b6680c5e2d3dc0d7c2dd2b74df7b762e079ba7d876a90bc625f8c65670ad2fabc4dad278d4628fbc89fa8942126c52bdd34624702af8a84e7d75648ae9c2d69e5)
(pk 9 35 0x1ee213c90aa63ec7337bb32ea5f4a63facc7f3c563dcdc7d188313849d36f2fe49964bea9350f1d5e37c8b0e4874e649d63135c6e638ec4e25dd1082c61c579e3d36a9d525fef16deec78c4180f9469570ef8fe3b0ea9636a71575cbe65b9516a575adfb3533c5785a95e79be2b1f46e3d138c4af15331177bd62c9ee0f1d0fef7327bef404efef31f1f54e10cee598dd94aee5016771153b95deffd525734b084cb57a14fd1eec7333f15e3b82f7b896e2a591fbc95c5aefc754f348fb945e3dcb7791e828ac7d13b9486e46bfbcdaa9665e4df3bc89a533b1b1abae31019535cc77f3bcf2622542179e5df8e3ddfc25ef6f895ffadc6532dd73cb964e216488868adde7f143330fb10cd8c584779a876dbefdbae2a21311a9842f185fcf2d2570a793d6c37a1b84a561df7cd15e05ef133bc61331a4c7a96cca77855f18b99f725cbbb88d4623d3dcbebd1fb1b75c47b49fdde377535f94ef2787631057de6ed795e3f797b703128c4cc7a1ef106f2807cab709d644d8377bdce5238ee19e426b93cdb029a8ef7a1bbbf942e41c7c6e19caf77bdcb96bd6f1c0b9277b1cc69ac92d23bf))))))
(br 96
(br 192
(br 117
(pk 8 30 0x1fd9420e1d9305bf46a7589bae6d79144c60b3f8cb5b4151652331e8d8ed822605998a1dde28670e3df18fa47673add7087655796cca75baeeeea61ccada06d53e8e8f4dc65194e9ed7d9794d82d3c312ce6e4aed24836132dbba3fff831b6ba04dd7251f5e6da08d10599b6bf16c16b459856627269045e4c62f7d9f1f6bfe658293e9b778bed2eb9fc42694386ef963fe29f06c4f8f958d28c6a41b623f0ca5ae1a8c5d6411ffa206ed4ecb72374964be64e3e3d49f1a9b4fa53926b635778994e2f959a468a731f25a769c838efc1105095d3601796648f636892ccfe59042ca43919fd8f3acad2662ad42dc264a6eebffe2ff7a76664feee4137852da215f93634ba3ad68e5840add71ef7a134a0816f254c69747235b9)
(br 118
(pk 8 27 0x3bc1a02df8c47d3695cba679fc0ef36637f7264dbf189fc727b83b7d3d65613166ee7748617996312e808e47d3fefd33c0ef8df66dabc77c71046adb26393b816b4093311f55e90f1eb395cfe4399ec7d79044235c23163bbcae204eeb62bf5e495cbab25bef661294796cb7722d82c73523eb96290e4ca166d3f97e5791e771aadb78ee99c2b420580492116dec380bad48f2d4e7b7d6bd18de5797e39108d01fbdbe9f2c0b0091ed7b1da41884fd647aa5c2cc8fa3a44f05af8913d191344357f0055c8909b3cf71b4e407650eccff83966ccbd78e4a7f6eb5e012fb483182b4de0cb6c78eeca5b6f1eb5e24833271c871268246b4726d37)
(br 103
(pk 4 13 0x3b8d567249b47a13e51a46578c4b40b)
(br 97
(pk 3 3 0x486427f1cb69)
(pk 9 40 0x3ff3cc89ecdff4e791efd5bb6578ff8d13d7c89b3926dd657d97b85786bdc521fdee42cb74f1ff2e3dc522bc36a705890c166ec28f9de5bffd18c256195849ccf1c9a5dc016758fb7ebec96e7fd925f24c72dd615b359cd2372377572e99900f92de390e65b5e6d038eba3eee3dc044e478dcbab39b4fef2659d63dc1c197ade01c07d7aa5eb2e831fed90e478dcc2efe53c9e53cfa0cb45ee06270e68be3c12180a9c567f2ddeb24d9963c16fd1387fe020b24c56fd63c50d846eeb91e8face571c974cf63818efca43a6ccb1f40e2602b4877a22e1359d1f728bd652cc1667bd649ef0c25f06d4e57252deda6723c3b59d8e678adeb185d6c79246b3269771fd5e5d6bc8732c7d03a13bdaf350f73483138dc3dd0db0aff4438f3b32bfae34b3c47c69ee9cf63c1a7b8f53b75032dcb247b1eff8ddf65fa496489cba3977289087d2b63b26ce28bdddf159fc1b8e5f8e46e6d1f40f3609c373b985af3f90e56848f4d9740c35bca2e3e9a84e2bdefe40622450cd7ffeee766eb91eccbcb498efe036d1d9db48684d7fd928bc9a96c94e487e535e63ddd27deb54a9495cfe99c6e271f5ca5d59ccf790f8ede3c9359d99424382ee4664f727832121c8f31)))))
(pk 9 30 0xb6212fde88ff7cd184940f2ddfb866197fb4ef0a4d76181eab4db1d5e51f276bdced2faf4c27b8d23ec3820afbcc5d5fbf26bb4028964924877963d05563e9a4e6fdb5e315d729e4d24665aad6876a35b9d47d52fd0bf4e7bb95dcba821a677c9dbaf1a77e490617c3ec14646c872d2dde78eec2c76bd8f769ff2105b8cf133aa92bb284cf72d41188ef36396bc0d8e1666f957806ef7a224af7e18d97bc77b0e493a9220abd8e06bd6484c8d36f2cb2f4af2770c0eacdc6fc18cb35d5e6953b944e9aefb908eba559dcba5653a36c31c9bf41c97926bbc77b6ed6b93596767af3496cd76492536ef4db9268af2b77b2673f740044d936c7fddeed00b25fb4d99447c26b3a67648adfb63c6f7a6191f795e5bed4f3b5f2c229a363d3ce61b5124bbbbec7730dc889b94dbbd529d329857add65b5e778195f56412a23f7af3c0f2dc34b363d997924b5e6583646d72c376a118568ef6569ffc8f))
(pk 0 0 0x0)))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4.result
