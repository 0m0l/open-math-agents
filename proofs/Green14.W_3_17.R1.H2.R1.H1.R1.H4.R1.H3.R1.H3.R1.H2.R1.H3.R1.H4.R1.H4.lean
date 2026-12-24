import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4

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

private def cellTable : Nat := 0x4003260016b0009e80074c0038cf9be47d1f13eaf81f67be000f9000ce3daf64002760008a7a9e93d6f41ee79e00187000a93caf24000ce0005d000303c2f01e277e0008c779dd800361dc76cf1bb4799d980056400198ebbad000778001a4001e4e9ba4751d180069c0003a0002d0001339ae61ce72e001e4729c980012c0004600214719c580084c00404e1b84711c138ee01c86fe0005e6f9bd8006d9bc6ece7b74741b93aadc40017e001986d9b58004dc00340d9b646d1b18006040037a001c26b9ad80076400368d5b55000c2800759a869cd4b4c6b1a535ed21b068cdbb44761a180025c00174cfb3d000538002619c66cceb3500073800324001c8cbb2c6619580059c002be0002b0000f322c8400070c7b1d000e531ac6400248c5b15000e4312c419261cc9b0c65185332c24002de000a260981800294002e2000865f97d2febe1805ee000c30005a800639785dcbcaec5e975306ba1a05ce001470006a2e2b840032a000705b96d80006c0002e000125a9692d6b440040cb3acd000108000440001cb1ac5001062c2b016457cb2abd000ef2baae4003c4adab5000c82b2ac16c55e00089000278007f40007600034549512a6a815453e001e70002829aa614e52e001bb000a5292a414a51caaa8c559452dea2400282000e05094180023c00382001b04f93d8004640028a001dd000178007e1384dc9ca6c4e9352769a13c4cc9fa6450131286984002b6001344b92d80038c001a495a544b12980014c0008c93a4d0003524a9240036491a4500076242904001b6000b64791d23e8e12846c97a350004f80045c0006e0003c459158007311444c8ba24461118005891043e0017d0008f8002510c42c86a14439098002bc002f6000590002d20a824000920020f0010b800009003fc809fd00108800100fc3ec7e9f5000fa80082c000307b9ec3e0f51f27a1023cc819e5000401e2781063bc839dc420ed8005e4000fa000f43a8e9800508e839c759cd0006e8002ac0018a001d5000ed1c2700e237c719bc390dd800300dc36c729b43b0d92326c17235e000cf000651aa6a40033e00090348d18003a0d033e0019b0007f8003ac0008865995000e2192640cc31c6698d000c518a620ce30c69985000df8006b8c02fe001a30003b17a5e0be2ee0015c2e8b980020c003505b96d00068800744003d059965000198008ac004405795d0010e800030ac2ac5695500112800888a829c5494d0010c800428a428e0001500002142500a227c5293d001148000909c26e000062689913a4c4004084b92c2c0958001d09424c589242d09116a484002ec4791c2e08d182464002e60009a228898001ec003484390d000a410a4208820e0006f0003f1024040010a0010c1f87d0fe3e4000f20004d0002a0f23c4002203b8ec1e8758005f8741cc3d8e420871800534002e8378dd000b08005a06c1ac368d41c0691163440031a000bd000360ca3206618e00093000500c23006217e00157000fd8007c05c16e00031000140b22c05a15e0003f000f90aa2a05614e001e1000f70a2284000c82789c1484d8006b04c12c2e8950009780048c000ac2388d000c408a2204810c248841784180060c0032c1f87d000b607a1e40018e000ac0e8390761c0400de00073000d506a1a40026019865000540621840029e000b80b82d05e164002ca001cf00031052144003701384d0005804a1202a08e000fb0004e042104004120000b0011303a0e40043600000068190360c01e05e00200058158007f81404e001ec0481180010c003ee001ea0380d01e0601002e00112028098002c80801c0f80c088050560203600c3380435801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x20000501000000000000000000000000000000, 0x8209259648a08000000000000000000000000000000) ∧
    ClosedState 279 (0x20000500000000000000000000000000000000, 0x9259648a09000000000000000000000000000000) :=
⟨(br 133
(br 105
(br 143
(pk 9 31 0x22245559adc96b97cca19799f26edb5b8661f99c8c529a28504c12a6b3033d2d5d29818a4596dadc96d182968ab15f304c8ec00bd6dbd4cebf7cb0dc03cfad297cb452798aa1faf373d6e09a2b93e124b59f0cc6e7cc040e763c8941ffffd3fdf5f149bd4f5f64f99cff017b3e8dc1567c7933be58056b2dd0f51b8d8a3c83f9a52e066eb5dbe77edaf325cfc2eb46c3c55224ab32914a6e880fda5a4b73ef965f8f27beb16e374430cc591562be6b3258ae2102e5f75968f2fa00e8c3e7b3155c6a5f9d622bb2f3ec45c62b826f9aaf7a55e7636b9ea6bcc775f5997e535b85026f6faef6f0bba3288d4484548666f27c96ab894197dc41abbc48855736d26c6ff7dbbc15d67568884eb4f8d0d5c1f8cc1fc51b9116bebd5de7f853ec5a637aae790276cb4f9e8cef6f057543722111f9ee973f07eb738868dcbf1e5f32596a7e0c37fb86e44f7e78dfcf9cfcbd4468fde990f03e72bcc6a3)
(br 139
(pk 8 32 0x45bfaae53dd5981c6ab3e979a442789bc94042d1f4ffecbe734b816893f064fc3f3b2893e8ea18dc0d726f2fca602e26bfcb558886a398d69a3bed2eaaa7e55c6b153b31115cbbc493f6bb540bf30be0c0ae7926526e8aa73e3a284e5f67119f89634371f166cef6155cc2079ed508be7fcf93f9727e13f2c97d7103d5085cf55adc0e89726f0f84dfc6708bd9dbf3f0d4c0ba15fcf6373fc240501b3a1368f7cf1677f72cc6e2049ec04e3f61eefed7b724e1d8110d1b87e3d9cf13dd1a794d7110937bbf9ce987fe88bd3f5fc3e7ebb49d371da89aafa8f7ccf922abe7)
(br 115
(br 163
(pk 8 23 0x27f22621f17449ed95d64d80d8b8887ba31b02228325310f974330968fe60755da1e039810266d6e6a826b910dfcf76e815d966d25f30f887ba4765fe98176ab0fbe336176ba205ef75f3111081809f36553931ee456eca073d0fc4293032bc310309284dd2e827e60d78936d577f74f9ef8af039e4ee9ecf9a8c2f9c7baba22df0375a12f66222212ed30f2d516f4cf5f32eb7fdc7cdebaf6c4d912bc7cf28309b0a4fac5eb32fa4c57be3dd1f8f63727c5915e0e3740cc4353f4bff)
(br 189
(pk 7 24 0x59aff94caa37a199bb44579dc2bd3038052f2fe5ba2f7348b3cc0ce594697558daf9d17421ffd14724d512f45deca25ab00a5eb590d3d9bafa19a9fb9f57e2057fff1ee4b0fe8beb98f7d428e8f58a2f4a300b6cdd2fd2f5fd4f7ccb3f)
(pk 9 27 0xf47a0083a044aa3103be6e9c4b4077f3e7d57cb36fe9ecdb3b4af2adb65a124b335eac5e4fa04ba03f88b7062704b74571027a4228ddc32837aef2ea8663213b8aed524e5d07102331020714199c5940d56df22142ca28418e3567760e5f8af3627d46213bdfc0cc8a48181c233f2bc5d651f03f5d3c49f176f77cd4345036d96846dca3fa0fbebbb654fcc6e26e885bef7dd0064415e0162215bfd6798aed0238bcb04ff350ddd8341c2bc0d96298797415f36586b19cfc40afc65056d88996aed464d9edd6ca25b881cd57d28d9e618bc1357dd3b7da3d18ed87cf6eecc7f4fab4ee216fb99564b15df35b92f120d7a37136213a5d362b8266fb8bd0cc97b7455918a1f3d994840fcddfc11068abf887e87a44af1f57457d32fe50c884e6b1a8f4bb145ddb2f9460328cf228dec51b7406579f4578aa134c067b2ff6635695443458aa6b5592cbae23d754717d09060fc4f213d8ae789ac5b826849eaad89110296538b0fe5eed1)))
(pk 8 21 0x6a696d80dd19be990f73efe07650fa5c0faecbc471f5bcd855653dafee63d866a309baba8cc57213a86211bbd51e4d884d525bd0487c12a3f999628887b371eeccf5b61395771a6110f9674caf0c5174c423c9168101dec13b65a15e332997f11f8bcdfa269749b6ca566e7f5033371f25d15deeec59195ed6cfc27e02b7097b165726840e8f31dfd44447e653d6f1bd2f9ff65125849f373cfb4728e3ce45e338a37a5193e2751fb0977dfc518396f722d5fc27f89745787bf714e751dcfca18dc9f73910f64ec6cb4b751ae5162ab785bd542566e72d28df125a89bfed3f1a8e0cbf))))
(br 99
(br 183
(pk 9 26 0x209deebee91e5f353389020a778bf5e66a37389af2deb3bcde351f24daf0a7a999484a816fbdd7cb32ec93cb895dff6f636c96c6be3dbf8a1de6811c65c225707e396cbc6bd79a5626a3baa976d5430bb71205bea7730f57e5fc4aaa7b291544a9625bc46d52e660cef6db5e065f25bea3fa87d77f6eabe68b5b5ea33ef414670fafe21a69718feddebf9d57af65b4683e6f093bd7e4b09d1e22f9bd69e6df592f298315ef324ebcdcc40b74a7c707faf2f34ce9c6ffb147175a4c1fc8153399e21f1a97e9705ab1ea7bf629eb4a47cfb1a22bf83f4e0047d7e61ff41a96eb1e8312cd51caf146388a3c72e7a7b2675701a58b27fe7457359f4170e78f6c47fd938551f09e1f4cc289455146e237030925fd893e37d8d1ccf6fe12a5be62bcf68efa2ba86f77a9e26a378aa0d1547c0c96fa357cc599)
(br 201
(br 151
(pk 8 25 0xedca7b1f4db98e61f53f3c350ebfadc9fc3a9b287ec0a57346bfebc9610e1f5fb3afb7ce9d59f603c6bfc799527391dad7addb6f9a3df6621f519b61cde6df59ba4346e8709286a373daf295035ba7f258afee3dc51b38ceead7955f529ddaab736754d1eb715ebffd0c7a3f7675beb91cc74deb77a84a4e7b1cdc46e634b6da3e66050afeb26a7840b79f4aa29c7f5655db8ae37bd8553def8dc240cfb3f81fc794ab28c57848abb65fcf6eed8d33710463ce262abb1aaaab39a5cb99d31a4f4f25bd5cf3d9ea15430fbdcf135)
(br 121
(pk 8 22 0xa7662a83fca5985177aeb71ae454de9bef155c78bd887e7fa8a1d31f2f94d436f90fcf5a7ab9f3f861e207e63f2ffcfd73c41fcc08e3ea257ae7cbf831dbbe5ab7102f72e00f9ff6f55b4b5b6dfeb07edb7ba5cd55387ddd6f052a479ea198aae6a9e26f3754ef6a58440c1fd5fd047e9ecd76f686607ff47c1ffcc0fe5de27cd020d12b708849024bea7cf9f3eb5c19b653c3aac97cf3d48f0ffcf7e9e35)
(br 166
(pk 9 25 0x778ab0338f7543108dd2cc4f61f969ddc60a23d03f35fcf6625fc198c269eb818bf134ce1026fee313b68f988eb9bcd53134b04b9dc66f3c092cf6a76e33d0c5cbd8ae12221a8b25807d4f10961f805d6ed5ff7c3701eb972f4f6a66b8fd6edf0b314d70aef3c79e4d816994d46626f7cc553d5bf60939f57b60d7dbda1ca9c2b9beb867c4b6dbe1554de273c275390be615d2cde22ab24d9c50956bfa2e349ca6228866f49fbd6e5ae7c79dea309756c69e7747888113aeb700a3cc4eb399afcfb17884be53a59df567cd9cef6f14c48195c49cbfa6f61ef9e7dd37cc29562b8e54cf9b9e0ce7c591bcc671f1ef7b10821098f59f7c5de9b7a8aed72233b13ec2956f4b75f17ee60fc234f07af35e220099c930a9b75de6f55353c012dcea01539cb5558d87b3bd52ef98abdeab6d80d8fd1bdf6a711399d4d53ecfbe79ce99433100fd3ef5cc3da30e5ec1346eb3ef89e2df3bbd5ae6aae556f998b9e5398b9e469e3e7a33abe954fb2e1bbd1f)
(br 176
(pk 8 29 0x13650cf6d725fdb462a97e350f93640bd39fee039331a6d269787c6adb154f7acd7e90d1e22b8817a857a6357b11259aadb3dde87c040abcf008355cf64087cdd04b7cbb6dbe45b5f5969dd6e93bd43a00cb8667c449ba74ba8280e99f74e3555c3e7dbdccc1f933205b6bfa9ebb9836aca6e785949fba40d8e9bb29097f6d603bf97fdb74a4c037ba794f3539b39331083f53c1fd2e5ae7a934ba9a9e1f8b907eeb76d82a9df7e66b94decb799aacf4dfaf35c963ed2e66035a3c827465fd49d6557cdf6f3)
(pk 9 32 0x75bba1d0dfb204d7bba1cf592c6e52352f84b89b5f986e39ff760536e92046bee3d788be3dfb2b8817cc3a139bcf9d81090d73e3dfed575817197029dd056742566b6a5edfeb6d8f67149db645e1dfb7accc8b3edec7b99be6ce7587ba5bd49db6bf86b5e972a2046a5f7a9f7cf1f8e26f0d6677981110fd810fc6fef614246e99d3099ebaffd31accfa0b7f1b9332edb676bd47bdf75b98bf9266ab9674db7ced775af73c25577dbd5d63717697439034f0f4e26f0599ba41fbfaaeb31abbc8c9da378f7aebea1bd5cf1bceedfef335ddd6fafe0dd2bdbd543fb047ba751a5fd79d3266a62dfb671da2dbcdaecf5f69aa61e7553fa6fbe9d6954c4a6a7dbb45dbbb4f17f29ccddef6a7a86e79aaab554966224054e7422585373cfbfebf74d7408271fadd6d2d3ef7cd7f69a4e673c68bfc79ae965712e218021fc977897e51be9cfa79f62da7bd84d9109338ae5f9477f7d05154b6f32feea5c881fb2d28cea1af89cfd49396bdaeebea4dbe6b0d389893f8539948ab4c3d5aa1bef5e73fe615d271552e62a6520a71539adea1faf39983)))))
(br 177
(pk 9 39 0x12eb02c4d68d16199179ba8a1240aad4ef8bdc3f3a9edf2cabdab9f34b913d712e77515b6eedd2f4977b349d57f55eb8e4ee899b1dd59a1d26daa3abbf6a862280f282f34cdafeab3b51d431b49b3b6e4bcce4d7e7c73dee44a37bd09798f8d5ea6bb04feeb1343f1ca5cdd28cdea7599dd1ee2f58f429c66619423cfd76dbaceb7bee80da497a19da08bb5eaae651f3efa8d65e22ebbe9aef601e7687d567dbfbd46a8e3409c8af34cf7c7c66622f34dfc34ed7d47559ed32662f36545385ced7b115392c5745aac5f7aebee94c680b33692667686afe6539fa73e5e654ce6d9cb331359de671bfa3bf8d58dea341ab43f1ec56debc1be2b187c157f2041fde88ec37ab8df1cca68c2d3956ca01e50a7f3d9e83fd31964e727ba868ed7aae2c8597b37b883e5e61307f6d0e6b5fd66abfa31a841809abc9c0cc6e2cadb35819fd032255b15183ec68726c7553a292947f2fe848550601b3f3c6e38a5ccc22061572a4e25b35af0531bd89757313188bbb59f73e6ecc5b558117693819dc6366abfd1ed27409b66f15445cf3d1ff599)
(br 195
(pk 9 30 0x3e3d619819c5273540257a605f2dcfa4dd0949694f1e2675b5d206b700f15ceb940271ee90ec68cef67af53e211cb7f1dc8bd7c1423f291f6d20413ae788bfbb4af50e98254632ac0d5afe2bc81009c5e83e51ba1396bf9c4ed7b03e57afed52afacbe07eed7c5d0a2cbeeb35d8746b293f5fb1db2f3ec5a8aa77b4550965a66a97d2f75de658109cf11aea56ad433b87e1ae7cea6f3da991ece53c7d2f117bd172014bdda3e7605e87e15f2647b38f58d2cbffb4ab6f55d161f2c0bd9159494d761d662ff50ce3e7ab02f5e7fec50a3c3a522aa1133c50ed2f1c92d6b26b9b88b1aae6f45aac671026e808fbda1379f3c5fc7bf607940abfbdbe53f8444bdc673d43b6dd28ea4c6bf1f79568351fac3ddfeae7d9cb8a115fe9e2adea3aae5ac43ec872815ed4eabd1f9f01bece262cdd785813ee2a99dcd202a765b0f7a949da74f58297e675b66632c7109c1fd595681470eac0cb9eb4f2ae4e2053fada2ec3bf67a8b3b90b4e7d8d0817bee5fc5563a6334445749cf5ca726bd7e55c0ccec1efb0d519d33309eca537a0a199aca65555cbf53996ac0b338a0465c727aab479af2af329e34551efec393708af328c6eab23b25fe57f1f99)
(pk 9 25 0x1adfc692d8db65af5358cb2980bda4b5597fe7a9ca6a7061a1d39f6d4bcb7ec71f997f021ccc8147971edaebf2fff47b75de67da5ced5384a3c5db6deaf9bbaeba7876d3dd635ccf337a5e614bcc6be8077f20556f6a9dde6b6dbd414f40b79d38a3ecf79e0fe693db5e6bc6bea863e519ebda57673f5e5fd17be9a43a7dd0d9c5e76d769f7f139e0253d73ee5e6bb9e7755be5bda81081d715e5d1c97e912ffb5b4f4965a8e76bbafbea11f561244572ac57372d19d88cff4677b16afdb68f7428ab9355f10dbfbbaaa917aadcf32df2c6e78bd47d2f4fca35c5ff9ef525a7f6537135dbdc3f12fcdd67cdda7cd7e97a29ed009ea4bfb47064bb9ef6afe1aebe841f6a845b6626f77cc0c3557f46a579ea28c6aed0307c571af1332955665be1e630b39d5fc3373ccd49c4f74a7f59a3c6aeec297f0bc5ff46369eb9eeec0c5da4e3449e281a9bda672056d5e60bd878b227bbb59868e97ffb3ee663d71069c87f2a3ca3477b5ddbe5669fc7ade19aae87554240af63c9c5f57f23d8c3a99b9e127a0c77471a474b9799)))))
(br 177
(br 75
(br 151
(pk 8 31 0x155432cc22f435271644fde655ebcc1b4e390f9546bdb2aaabaccf6989f55d47f48a155777c68c89f566f572df4fca3ca4b9466b212ae6e07f4e50a7e076facc18596541f4d9467bf40766eaae5574fe3899d3a1c554cc17fd0d5e6df1767d8ac60a5fb46098d7cf1f3ea8dd54fd721b8260e0563476f9a171303a7eb904c42a6e7d98d083d2a2e81d3f1b8bb1d94427903e7a99c9ccb16419a7c0eb91baaef643817e9ec330fc6e49d469fcfe120ea134cc0dcffa8aab95749db6556f0137d514b85110cc25336dae52f5e6392b8abfd032e8f29fd721228f2a282a9c7b999576f0d02a5e593eb10295d3f3eed82214259468fed5cc6de2b81cabcfcc5cfbcf5e154574b)
(br 139
(pk 8 22 0x5775a757117792d2f4715cefd7117de25729f89f15428d43f1567d0b9e5fb5e41eeb7c9cb07688aa7127eff7ccd80672e7cb84fb31271f979f4891627283fb66bc73f2ffa668e97ef8390d59c3e51b31a92b3a8c357b1b4b3c62fc294372260fe34390350e5fe80ed7038b01f7cc63a97628e4e15c29ae343dba99e863974c070bdbf3313353be213a868719f33ae531db9a45e2b9332a832228d5cee78b188a86998901bbdaea69d88457276ef6f094bcfac467a19f48a7e7d3504d5cfa2bb2aaf1e2146af7af0a3310ffd1460c1815f8a30adf22f1aae54d3f118e46652391848850eabb9d331132bd9b809b31c96a28dbc5d91ae5153f102446f1f2ae6ed76fa3b9dcfab)
(br 143
(pk 7 26 0xd71ebe5fd374a34aa74d93e21091e831e95c7a3e7cbab9bd147d5d29091ac7cde8b4443d0dd5670d52738a7e19a2bbdec7fa4ea1a5c87acd74b3d75a49c1425d0a9cbf75a7e7103df01cd32700f7fada67778d5dd43803f1fd1adde347b4cff0bc0d93ebc0d938ee0fbe43d39de14de051a81ddf3f3e8fc8c531184c0c3f1acae6e0362bd4b174f61987e8aa3cf)
(br 95
(pk 5 18 0x875d3d3d84884274743902df538d688ba35726fd34fc9637)
(pk 9 41 0xea4fb46c61f13e292cbe2bbbd6698135c0c0e4b15fa10881347d3b3a93e4b55443950e37168c5aea1b3631bbe479554a49f3470e065b4515de2066c8a0e4ba58c47de8cd59b3aae6f5c88e07f4e4ca43eb866a3026890a3d74547095caaeef3d7b0caf472098b44f6b928c3eab9bd1c879b6cf163c4e2519ef9c0a6a770a31ea2c790927c3a13aaa6e8e58c6e872d154330fc0fae8a0bd4e35a22133aae8e6f0fb9eac6dcd902ab11459dceebdff24e13f29953652351bb582f37acddf4c22bd559ed4ec61f10a1d4e8ef8788f65184f99d8bd2cdbc2ac76f8d7564be2e4e0ab95c4939a6ae058a154ba128b53b7ca493b15983827851e81c133782aad1727293ebda9b7c7e8944dc1d65e8e6f0fd5721e8b7f9e07e9aef198fbc6959f38d48c8b3f3e84aad9516773d03b7db6bf1ebe9dd1623558d39c236b8b49423a3f4f72753897f392b8bac93851a80711b0791b4bcf13b64efaca9d16b313c5b8dd671358d4684a9fde9688df5162ebd849bc6abf28b5c362849de9acee78a9c694635038799bc1fce74a7816b95d8356bbb45ef22846367e312eed837b7cf68c9df2d1467cf69b346ba768a1716d87e5fa7eefcbaf)))))
(br 93
(pk 9 31 0x870461d2751dcc9465f265ee5c0e6b779eb3cdd55b4ce3aad0f646991bf5be3da60e26d25754a4b61c8c93e9b12b784bfc573481ebd94175f4e2f6676c13dfc7a3afd17dc47553dfd94fa3baeb335a2678c467a1abf8329f6d4f5c15dea666b77b9f55cd706a737132e2e7c6a62a715cde9608ccecbaf0da7251a5c3edf3792e0cd20da6373dafe55d1909e39be35b2afe0643daee69ecd76ee9a4963709d36fa97238b0229749b6af8eb9d43ca8dbe13ae43aca4c816d5fe9ba60d0e50dbc108338b07cf1bd29ae9613b03835ffeb9dbe369bdb65708a992dce9b8a3788a6dcea1917cf26e28a19d894fc7744a0c574549c0e7d1a0bdb54d918da13a984b9ed77fb9dbe714c0ccc3ecda8d4d3f4cdce12cabd8f68b259a9f4fa0d4cde7b6fa7e224bab944cf66ea5dce1a4aca8a9fb7d4cde22a76b8f8f606390fae5302ab9bc5745b7d4c2726d43131c06d74cc3e8e1277e5389288ccedb370d611b349d2ee715e661f3dae5be37094fc96ea81e66f3)
(br 179
(pk 0 0 0x0)
(br 87
(br 139
(pk 8 33 0x77e543acc2abaa1e35fa3da5396369880c841afd4fc302b317643f7988ce3e72cc4c8c679d8ef6311a1c14e2878d44233cece58da4a62a335d14e58da46c9e6bfb4652b3109153bfd3200ebfc5738e2a32cd298b9f396391b533f5fe03c0d59afe72feb198a9db6ff4c8895c75ab8dc7b9b6fb9e12b908846a20c6ff746f95ce4a8a11ff0f9d57b1684873940e17767cf37dae9b77672c6d0df88116559a1e8bdfe785d3b513aa6d4db38469daae7b73c55f68cee773ebfa76aafd8b3781984664ca5f91788989bce5b9c0e177331546a72119d84701b453bdd4946d2cdefe9deeeb7dce0704d72aaa63b205303feab8dd36e7d0ce7968ef11315fd26e6eb8368d0eab8136f50d3b15f5e39f3d81d0c1fe7c7)
(pk 8 31 0xfa4ec14ae37654f61f8e685276d42b835caaeff38becc81542b29574eb3295b5ce6b779b5fe350bc997de7c997d558af8c04ff58c0caa279bd4eabae4f6d21e8dbf41f7d3a848aee7e6594bae7a9c2673efe0dae7cf665f41fc6a696206fd5a1b556c61b69dcfad643aff73ca3db194e2f5330d5336355ce2e903b6da5157f1540e88a3332add599096d8ddbee78cc7d4733bbd57093db6a9b51368fc0d6ce4ede8d2bb3d9577173e6d4dad65fe1fafe065fc352385451aca1ab89ec8fde38ccc71b178f2c7eb95389db66fd114e3536695ac95d87e465febf81a883ebc0df5346f53d31111a9e2e73c2e2703a317b6cc4c879a5cf8078ddd58b00b7f3b459c5e539e4f3dbb62153846acd61f03e35e6a86687ed1d7))
(pk 9 31 0xa19cf8f8855707e392c39b915ca39900f1c0dcf55b79acc5de0fe7890f110f34328ceab93da7607758b322873cb1c819bd7f7390f3db89439b3130879a4ef9ef436947cf91ce3f75ea70f57f3bf2ebdfeab9e59195c88c3ed26bc768d5388c0e6a55cfc3a974454e09c8e1c235a1b628f5f664fa1787eab8dc973300be6e8603f6f03928b26b4ec7951aae19afea7311a9a3539be1d1533f47be78ae11bba6e9bc6f7779e1cbd957e26199366d3153888f88118e654623ce14e46938e4f635108a6aff4dd73dd63db892c5708dbdfe8a2212e79982150ceaa3039bc19f543ccdaaf27c5573c2408d68abf5ce9db29c8dcc5f1204e784a2d399e6572588ae4183e3511aaeb93eccc707c96eb653d8163ef86a272667f79877627d78d451964d2a7232e77d146e77d47452e819ea1eb902b295d83f84edb513c4bf45778d494ba3715cdeab807a9cda111f8b)))))
(br 183
(br 81
(br 139
(pk 7 23 0x29f7bedd6a277c7916448b369175528a3dde1bd29997f439a9f4723e29bebaefe026be866371c6bc9f06ab87df7bd5729374962150cee76a38daaabac6a24031428d431a94848bb7daae36b7cee139c5ed7c8b1ef5e19a9d1c44571cfba7ef99ff324097fab)
(br 119
(pk 8 24 0x2295144e43f35cf13cd8983f8f6aa390a1bf81a2fd99e6c40e04ebea32ffde2294d166f51bf831155a76aa98d3c3d9d9c4da43ccc13a9e5fd7cd44a03229996827bf8c546477963b4d65e00f1ee9e4a22777cd4e8b39bf2ca7ada5f7cd4fa329eb4bfc76fa863690f2ff56d208a8bd3d8e46a0a25c67153fb94ce2f9a2ceec6ef6d5d66eb9e3ca9c250db38e33e5338fc824180c6d1f94ff48eff5a04c78aba3137d37cbf97c6c389defad3e83189c5a3836287bcbcd687a9e897f1f97f0bc8c056f2909758de954fdb)
(pk 8 32 0x6c51a8197402ef2d511566f3d0f73f38a04abd2c716854e458f18dfc7a7225ccfd97e3521e9e2e8f9be3fe78f71cab13809bd2b88e348c99693bb46bfa768709c8da3c2edfcd5d6b3ee78f2a2742a3174aa1552a9cef0fb7d3ca7d5893bbe9e060d5d8a7ae7c7a4628c257a2ad13fd7e07479c42ba8f5828f7b31e4d4a435d3c6a2ea3aafbc14f566b5a4009a95e2528d7c2d5d3d253781ca76c736fe8ae787e6f53c556dccfd01aba3901c7bac6b4f7bbecf65197dfe2304ef62c062540a7e539c40fea39f66451ad39feb146518e19aaea7ca87e2d013b8da8b978de12fe609bd1be9cc5b50cc43cf5ec3f3dcaeab8278b0f44f2f01575c4a615fee7b91bbcbe9b21e978f7cf010f7eef9bb94cdb33)))
(pk 9 28 0x29504e8ebf8aea7379ec5def1a94fd3ec58287b32ab9ec330545836f946998518e639efcc23457d0123a2ad08e7e4ca5cb43f15d14276fbfd334fef31e8f52a86f56fbeafebe11714a7f738ae8a306696f86df521d7c8e1a8a5fbf90ef5b64fef3d793281019bed7c51dad25201599c499851af37c8e4eb41a0a5a6a06bdab12a2f3c55c51a48e7e6bcd3b622c5295a7e83566db0bc09eb46baaa707f05e073ddac87a4d1db61f95e0aa0655c6bebc5f321f1c330b2770a938a6f07f0fdb67161e0bcd2ff7cace64ff348df13cc90f49dfc8ef520556f6bbb6d8af2d7d008dabfbffbc3e6f4aab307fded7916fe05db35e2be88555215eab28d7f07f5a4cafee237aac045587c12f43740a3f9eb327da33780fd4f717f60326c35a337ad6526f701f4a317c73a43311396d1fd2768117fe6b425ff6a31a2c6a9b1b9742436fe02f5035fa5a1f10aaea7114eefe9b1bb9e128a5dff2fe7dffab1a38b327d4c9569e5117eb4abc5116bc6be6e3949bc014a2a9162b9ec486b3379d3))
(br 93
(pk 9 30 0x115d8a4a1da7bbb348a35a736da36a9974be45d874eda7e1e4b7cca415de5fc776db3dfb32ff5c804813c0bdaeecb8e932c8153e5de27df54cc99cfc1261ef65aee9961d2ffb5053ebd168d4fdf125fd477bd5f42489ec0e667da71f6fea3d72652e53d7b71ec23f51ef313f5a076d82928bb1c1b327dbcc24a465a78d4348cdfc1adfd9c6fb727f33778cef5afaf3fcde07599eca399a7e40cbbdae912ef7ba5a9799d4ca6456b9ba226700f09006f31badcde28ecc8b0799917dd4b9192ebcc814bccfcf1cf6b99ef3bf8ba230bbaf7f4fe9c5fcbbae7b3788dc4459e5de6b6a7e673d2ebbae7bd468b78b4f3da6bde794db4fd952f5fdcf0ebe26e9d54e4bbdaf335e989fde634db655fd749995c8137aae6753dda3d9d2f4d6a715cdeabadd1607118699ded5f2f38e030e4b57457379155749c8caba8c6f49e6628548a78acd2662291b9e340e28d9d1e149986bf5dbe3ae7135c0adeb923c1af86d38826b97cc95957f7baf25c974b22a04570fa86057b12cde2b87cf63d91a87947a7b2059c8b4e3d4ae6f8eff99df)
(br 151
(pk 7 34 0xba65974d6999bb4ec424a66bd1baaa8759b9ea755c33031eb7848810cdece22ad10f4db14b3350af1aa3bdedc7b2bbfd7f5e6a787492743c3bcd32e89e5a39458792d3c1a63a79eaff1401e69a18b79fffca21791d7f50d9d74bfc29cd2bfe9be8b3f36a3dca06c3d4f53a4efab6bfd66eece235f5)
(br 181
(pk 8 26 0x1f587e309a21f0198fe8afaed7acdb663012d77a7f24f146a32bef18535d3020fffe45511a2cd3f848075c0cf6aba3b5eba749a3ca063927d8c8132b48d425fe075c804594feed35d7e6bef85d8e7fd5c0666bd87cd193e874fe7c0968093fa4e072d4592844f61e4af91e59feb4023cb76a9d745a0d8c7426a9f5108b785d3d8094622062b98e51ee3fd0691904a7fd7e78b4095dca4fe42376fba128c0e87110bb94473cdcf6b9958866d787eac7f9aae51d550cd1e27b2a62229da9c6ee78de0c26de9e017eb2d106af7af2e9bdc4204ce72b732afd14de2baaf06615667119e76d798aae226bf3c6ef8ae426f335e68cde129fedcd2df451a97e7697402e69e5bd)
(pk 9 28 0xdf146be8addebffa572db051b551d7db47ace7119d6d35d6fd9ae811294f8a023d8e6beac6dd3c2d47287a11aca89a46f4a51a3cf1938d5660a999efd35ea7be8d48ab7d4715155a3bea4e5ad743b22bfcb46a936c0dd7cfd3343b59afc450955deef3155253d0355a67f6bcfbc47ebc0212a794e3e62372e87de3515e6db2076bae05065b5681a2adcba62221a9813799635ffb6e9eab1769c94a415aeb3fa07f4f7cdaf8e4719cb17c755b9e409acb6fdd115402716da2bd0bb49cfb5a33d5aaa7af935a2a386f787df42e79aeded20f3c43af92fd9d45539daee8ddaf8db6df18f5ffeb347f5ca2df296635d2be4dff45512bec29028f167ae06127b0529473d04c17844aafb37e50dbbe71a24cfbcc7fe4cc8a998d7ead2ad3338a7f635b7dcd7f51eded04d7f9882b5cb53f9bc6356350ccb6c547e790e999da8b3f22afcaf))))))))
(br 137
(br 105
(br 139
(pk 9 25 0xaa94fd8b53edcf7b71da4c8bd5714ed6f9f77f9f93bb71a7aa7cdaa92a2113546ac50923272d5678b7dd5399dbae0cc1359bec0e35a60d6fe628edb0042bbd15f69473889dd4d9fb9e4fd96ef256f9cd45275bfb8a77f7b51cd57cd26db4b855f6e2033ba2a3c6aa52073f34a8afe147bb5904e546e5b87b9745295fcea29e7aae7ea24fd882e31affe0e3c57f0bbff155f25a8a52692859c59a381a5dd5099fa898eff261b98884deab35495275fd6ea2008905ca203154b67ebfaaa072255b9824e7e2d1dae2149afe0500bd97f377b91601223171a6126cf4c09fbf994dec45f4415338b26d4919d7f7303ab869930ab9f55e672fce7e5c15bf9aeab7304f3d5719c0e3f7e53edcf7787527599dcf15b9a4ed25510299ca46773c59932d1be9957dfc3a3bb3f03a894877ec797ae5fcd2fb5115ce5854df2b7ce2354bb9e3c2cf8cc4f1bb4a8093ef91f)
(br 95
(pk 6 19 0xca37f571aa8f6c081cf9c907f361b909f3ea875163dd30f6217973f1e8277b13f7bf99558b0ef13088f66e4b389908494c5037217b15c966f534247bf9b6dd533809163ff69347)
(br 81
(pk 6 19 0x55c4a1fb9d5362245e06015bbd2fc3e518d54c5d03758d54c8bcd2ef009c79c06e68e93)
(br 115
(br 163
(pk 9 29 0x7aa67b969d5013d7a8192afe6daffd080242522a75b881d8efe21114fe3c99a8f59875be5a789bf440b91fd61f2feba516901946d524e0e25fcc05bf9d6f659aea98d2e2259d6b7268974451a951d8a812cb29534fc421d759681407dc970a96f8c8792c975a637270547415690b3d6478d64aeca6fe31b7a12bf91004ba5b850649cf4c6efea10f2e397ba2d513d8bf85ca096a8b47dbef50288acdea8feef03a6045d943d67898dc56a2883cfbaf2c964f8884927a3b6fbdc939f34d805b6654b334243f8d8a99495dd7420e04b17788a9a4b561998c95c4710280f19c5de5087eb7ca10bcb0f35e2f0cdaa1ea14c40be547f285c4d6a2582968f21080b2ca2625112010f9ecc6437f03f249f315b88942f751108169b4cca65123d2150c440200a846aa988403ee2876c5bc4d55035dff00cc7e6a21f1100baa76866a6df04f274ef26d449fe30074663c9d5a6ec060e0acfe0565f28146ef789290f8035af7593a21755be47f658e83eabd25d510afe7a2ffd57787c54dd517b005dec6df64e829974c19aec5)
(pk 9 28 0x3112584dfcc6cea3c274cd0f35d1aa28bb2d253fd2609fc615c6c155a96b22781c0e4efe1e526f124e218077f03a504a9455345718912dc57057b01adca55dfc6e252f0f99ac6b1799608dfc2752f2366692996f6ae82be57b3aa5d80ef17c8d4130ae965aed7760b57728422250aac33c635b3127dd2dc215d0f88bbb453d95726359bf99697c9cab3acf2e60c5d5d1afef884e369d5430913df2067888adf2a5e6595736f475e522cd209996eeffd2739fb87428a8fe215b9a7fd56e3b51490569baa97e53fd962af2bac1f69bf99d4586609997ee5fecded1ecfcceb88424da326a97f06f727ef4278501c51c52cbfc9cbf9edb97f5bd997fab048f6c77f142a40cbfbd47f09d3c4bfa98380e14eb1e2ba8ff166db19c6cf8a6cc6ac997f51691ea5e50b5a3011fee89bff0cc8cadd148a086931524eacff6932fb7bc4df5b9cb804d78a5cc7fe5a1d7581e67d765a9e59c5660a3750bbf292ee6eec9759a4ce6eb77661767496943d07db7a9decb533b72748f2eacd0ecbf49be4e6db284a52f0052a984fff01c57a87c65e4e8bb1ebd527674b4e78c6a4b857b97f71df))
(pk 8 34 0x793eeaa37108e2013557f4d9cc45e87ac46e509c5de0110c787e45e713d65d095d8b2f6b6cf650a2e861d75943ab82a6d7a9b793a731149e51ed93a8b7cdea62731385ff1a4dea12ea8aaf43b14650a2a96acc33093177aae9fc446d0a8ddea8b0650c7bf9805ce18bd1509e241fc4a7b1bb9d42227cc12f637ab87de37a2abaccd1155c6d0a90827511e2b45511657aed812a38b0456f7a3c47fdbd42445deaba4d17165c64e9b98b9d557ba8671759d5360123c1527b36dbbc45f22a9ba1981aae121fa2d743dce9a37b77add4d1f793bb66d84d3e6425ffaa45ea1d33adce37452ea4dbf1cbf3ac023e35)))))
(br 182
(br 139
(pk 6 17 0x339164fa32eb0feb9cb734ed1ca75ddec3b8e37f7b55e4c13ee33d59e3160a1fa9d4fce28f6315caab9f4d108be73ab8263b1329942bed1e9f87d57146ba4a8afec726a75aae7)
(br 127
(pk 8 34 0x36c15db73355254318f2ebb3aab87ccd9753bac932ec0ce250ccbae43dcf675d263066300d87dea0702eab99bfe39efa3c739399cb46ab33a9265995cc62ae7bd430f66c9df328937d9c3e05c926a6f839becae77f12faedf9f817dcff479e2e959a4eeb19ce6f99eceb949f038d5bf440aa2be3d3ad8fd815d60709317facd3fe703f5b8f9e81d729f9a127c5a92538fd313ea6e54d925c4e7353a95e4fc4ffd9cc73bfb29426dafd271ac5)
(pk 9 36 0x57857b3b2ec9d2d4a128d99264ef69ddeb01d303b9e8e2bc21fb054bfcf8d3f0de89aaf25efe7da8c5057e34fd27df6a92401c98b32c4f038846ae4eb5d57f6255f59ba471315f25d2077da3bd544f2a7e1415c2cec2bdae5fb9e3e1217e49aaae39e6325d45be1ca5d737c2f7aab8f16b875ea696f97e5a97a63dab73e4ebbaff0f8d54d474fd7f1fe7def95e93a9d16ab817031cb284af132ffa9e89f63e7ff5993aca65eb74a845372a8c6d8abbabf4732a78af997d46a7da897c2b7f3a4c9d4bcf2457627340607e5caf5985784dfc136b24bf5b6a15f93a35d723a1e0915ea7eef50179e2c43e8e35e7857a8ef894cee55fd4d2f25fa40e1f55c6af5474fde945a11574d3e8ae79336d93a327595eeb8f77c931fd1455750508165dd23727c2b957f1a87dbe8baee6054ba7e03923538b9df6f6127ecaf28d0e210392cde013d0afc9d342ca8ae9fa29aaa68e733d93ece77)))
(br 189
(br 70
(pk 8 32 0x13ca245ef725ee4b42a39a5e4e8d402a775deaeb4753cd577be6db4fd7f739ec3e1575d7f3cb005aa5738a7636be6ff0cc42519d5552322bc2338db6caa4e0982814d415ef0dd4671378da5818ef629d977a1ef5e8bdc446d5e8f8021fe7042f7276999c2b805abc199b87e9d53885de21ded87eba4e0fed857d111a677e4edb91c0ce2eb1173de66bbbd7f4fcd5477cd4f5e6a769a27e6f5c9e9ecff43b53d6f4c6a65757bca78a80fdcef7b9bc6aeb38a5d3a36932f96f71ca9af34729d4b5ac94ebdf987b991f770a7d3ca7a7cef3ab)
(br 121
(pk 8 27 0xa6b275f10fa4ea2b74735664975d13c948c9bcf64be4e9ab3293d3188fc0e29b2754e713b664bf039aae7bd403be8a0092f95cf5124c9d6e07155d21f62b943a3a4e075b819ee9996ac92d507e2a7fd728d99ea6a17e8aff6756693819abaeb41c402e7b1a77f0eb32ce36dbec5d2f8b9e068f7aa5e07599aa671af589793ce5345dd1aaae781dce354729a24926d55c3f3387d664b379ee9d29f5ee56ee700a9cb8194d8e4baeaae4b55b136c7ce27765aa763dcf339aa6bf5a28d56693fb94dae8aff4be7eef)
(br 84
(pk 9 32 0xd72392ef41353aad2711f5efe2215e9e1f55d4453b1c188e27e4a779e6bb6a554ff4c6bbdb943aae48c80daaa7d71adfc38aef555714e8472b9fae4bb9a9819c5e94e80d3f82dffa45d1f1efaea7ab9208be4b3b94e2ab5392d5703bad1d4ff988cfcb0eaf9724074c134ede61769d5e7ce1e818dae7addb5ca93bfc0ee97cb7380f4f770f64be6685b55c9aae7bac0e777b96fcea7956bfde6ce3d1e8399793a1af4d571210d38f27ac1ef7d70955d1ca69b855061cf5f9e390882e4950e50cb269d5d29ff94e19a1c27e45365ddce26729e55e5c97d704a4baa22eed8ceee665b925c854e6bfc99c92ba24cb9b86e0f27450889c5b57c9cd4e66884ba371c99dcf3d2b993a9625f5c7ae77f0c3c2893c52735193a279c2a8f993b3fcc88e47d74ff4dfe1f6fbdc025a6b8329fcb2fe997a53aab351df9ccf3f)
(pk 9 31 0x42f755496a709033787d73324566352d29f0f24990981c8bdd57cc7a32b4f320a65aff444264ed315c0af6051115c72555ea9f6a6546a22668093fb2747c126ab6aa7efae3de9ada87da364edb9ae6529efee781c90734d2f03f501ef8bfc971259aeb404c6f24046dc93688bd3ee0d4cd0155e9f4e871991a9661499bfc7298052f38a9c0d574708be89cd01b3543e00efb9a6bfb94efa819ec929e4e94edc933f35d07212c64af9eb957bd884962b89eca844dd3b335573794ec7288338de6128ae1f82bbf2497f1d96b26d3fdaaeabe6e782a0d6628daf7981db539f5806c9d3dbd43e07354f54c556eff398abde1ef29578503b7cba227aeabbc3eaba7606f75c8e875ef3378db3f11c4815a7bd8dab723af3920aa4ae994fff54fc55388e46d5e73253af4e6ee01b9e21354ed6fdfdf5902faa9eea9ef1c92ee1df9f3f39badb567))))
(pk 9 28 0xa7648054439e5a69c5d65ff9d4e5346eca0d0e032249ab884e78e1f39cae4b02af509f2a2f2753f3274e6a757f15c6aeb2fa89fe1efb82472f6c9a253bf329a53af5ddfb31a9a6e0aafed515c057c0cbe50dc7adb4bbe3d07977cc1353ae54ebec1393a668d58cb46e216fade9a7e8e1fd702f7427373eeb4fd430088b7d575fd2ee70fa38fca6ca8f1ab6c5b93b4f14455688851d727135648f2a7a77954ec9d6d5cf5636d94bee7ccae6a6b9920707b269d7ba3a3dcf2e008f888a7432277f0a82aeee5ece81573e9925fc078844eff1c135503a4e495f0f9448eb9969e5fc19947e512aa7ec9d35dd250a7e7147a4e64ed33277fc1564fcc132f038b69d5fd4f1d2bfae59d05e3c826bdaeebab272993a3e2b81fdae81fa74a75ea39aaf9a9e0773bad3f64e8934eb7c9f6d4250e226a87e068e4b5345773ea7ae53fbf85fa753f03fdb385f6fc950dcd0fd4dce8b15d3f033545d3389db525a9ee7c6d5baad93aee35c49d753a8637735cb1e533addf3354424b22ead0e10bb9afbe1f95757738d43e8f798ee29ead3f852db4d13c5df99cef40b79956e22ffbbed4594738f1f9bd0f8d53fe4e89f2fc6a93b9a199d44497ca9fdfe4bd799))))
(br 139
(br 151
(pk 9 29 0x1d2144222b94da9d0e6eca78eda83cb2b982b8987eb72583090e646570488b29b9363732835fdfef887ec437e7943133a19cb232953cb093fa46d0943ee9967d7520f31a7d6e78ba5ff4d3e844158cb549d4d8e1f9d4fbfed50889f7b554cb0fdd253e8c378e3e3abe8d58e07240a6a2863e062cd422864e1f6d9126efe39aab14cd1ab59ee71035c92d4e22e94715d7c0a3ba1c14575b84ba444a60b1e4c6a3aaf9431f2874d6917d3f289270fa9e6724fb6e6374799628bf599ab58c4ae4d9c5cfbe3385378ce240ae6de37284cd29eae2ed72f9254549c3f7f88a398ceee3b73e228e3e05fb5354e263518d59d1c4e7aeeebe91d58e6a9abfbfdf39f8ef576f82bb987e076db2be4e24aa293afede2fc79466f8aeff1667733888f34d068965473885706f887ee66922fcd0c73e7aaa1bdcce56e133ab98884447945637c93e33b79cd393c54f73cf928c1b9afe8f47fa5fcbe6a1f66c7df706bf9a68672dcd6d4fb1c771f8ef72b73ab9ef89aaaa8d75c1cecfbbaae73ccede6ed556d5f6ac59ccc9382b3a7ef7af)
(br 161
(br 105
(br 108
(pk 6 20 0x6f2609bebe245e2d0cc04011bb386ea54016200747576950051caa0069a3d343768cac9ef67c373d866b3e3553efb3b04d55833222968d724faaefb55)
(br 143
(pk 9 29 0x143eff70433153236c6df176154f62bc522cec932c98ddfaf2aea4ef35349f2b75f04a4f5c6ba121e5a1d4de25557b4d2a42b93dd7ca1b7404fbd5e760904c9d31dd124a01376aadb96f1669004b5d70a55c4f6b9ede27bacf9acc4de693b813ee42abc133dd3e7b99cd277ab9ef6b22ae346af635d32580e2867bf7154de3c9673b20f15c692ec5e4fc8760201fae27ee5cc224ee9b9f0fcc4dd27d1645b2b6e21116f710d35baaa3c9a54d464f7d792c5fb908ebff9148a4b29317c92acc691689ba0680f79debe3aad1d4f26e16a769f053989ece86aaa5faae09a0cc856e7b31b3a0a6ec3f4fdf12513f14bf55c42247906a7eabcaa4b0e635dede03a4e8a5bfe3bc2af830e627fbc8b5d9d359bb735a337402a6398ce80da7c42789956b009dc406c1e79a98c2e8c9bb6bba926f650cf663661a429ec5db5e22ef68cdd5f096beb335a2a4e62777343f7b9ee440772aa9ed9dff29b3ad73ddbfd)
(br 103
(pk 7 23 0x3547f61eb335176cef75f2278733da99abc4733da1e3b4364c2136926ef55cee9a8393b2fbb92f533d8aeab9dffc751763969793d72de38eac467d78186b7237d58c527354f72b2d2a284b466aab9ab35b91)
(br 115
(pk 8 23 0x1de6b09cdda7dcd5bae5ef1c6a098665b9b86e42eabfd552aaca9aa2c90f1545725c1fd1fca16f8686e13d8c6a38384e59fa3ee355a405a2e2329660eff09fddcf82b5ef1015f73581d3e0904d318e04b5686371ab55024db72e6a8adc19104a8bbc8bc13cf92826aa1bd34f79f80f1c42518a6edaf1ab7412933dc0a0971df30bac0868aaaa5bd175023728b04c37a69759aa9bb47f72e4ef2a93e5bc71a8268bc434c06e3371de981adca655010ed0dea8d2062784bfc2bda350394e4d45af7b)
(pk 9 29 0x3289e05631a2167449e3bf9addebf3bfe48516abacce23550d9d6349dde2eda699bf6047935fee1e33b31e1e45e6fcbc54b7499c4dc440d0aa9f1bafef8ac5e78d31110a86021e2bf8bf69a61a9a448dcd789c7906808cfeef90abb4a60044867a757558d5c884dd3c444be4ec57aa02eea86aef3c69b5ef704afed7874de5a6b599c4f1279dff20d5f110fe0c51c551a8ddee2433a6381f93c4be312b92cca4222a125d14e65f654edf2c6b72fe21472d451763529d5d2f3c59d00f09d45be53b2f89fdd7b475157b1179459359dabf89eb94bacdde0922f8e65ea8f253f71953ae57b12e7b34afeff1ad35cdb93b370053b457bbe58d8ae77718d402f3b371a1507031e2470883312ee9d803c7e7bb7ebcdd3a9174c096a855bb0153b5fc49d6e413c4bfd9d7b435da3559cea8bfaf63ab1eea4b3f2e0e284c6ab893b409a8ed192c9e63678a22fbaacee45ea6273dc4f848660c0abe015ffbc5ce3053554d2f92ca6d5cb955dfc675589ddf5518fdcce8aa66a3e38d4ced7fb9a8e538a139d4f2c792e676066e6347318d69157a6126eb8ed1c0d3b0a9d48bdee7e09d4345a3a9a72ce666887ffd1)))))
(br 177
(br 127
(pk 7 19 0x14d4703009190fc421a99a8634f79b033518321f9a43d571644231b3bd8733b451a87949c280e9a3d80fd286f71250c340fee21f1635fa464a1dc9899f79a33f3e50fe20355c49571f9cb3c51f5e2e63a2807884354337)
(br 115
(pk 8 32 0x2387f6bc69b96d423cd05e5a97770fa8e6df705e2a4b6f8309d4d376626aaad648f4cd79a4f6771201a383691b3e62464275354cf7af554f2db51562c3bbdba80cfaf6052aad65cfbdd4359f4bcf2c6d0a808ea1562df5cfb5e6261545e3d80e117cb1577538f7f4fbd09f5e26ec01aa9f466da8efcd10eeeea00d37aa473daaa289a785d9e6e3b31373e128b1b422eb443bbdfc438bbda4f112f773d8a9b8240c452eee56605873cb59f4bc466886bf5d97301b04ebc2a27fe8d2a1bebd9bff19b13f0129a3451fd1aa9c72ff7342edfeee1dc0ef637750515e663ba39f46f4c447c1a22213baaa4dd35c76f6be94fafab)
(pk 9 34 0x6fb39191aa9dd0a8ed4c50e89a9d346ab591c86d034fd4e2c42ab98dbddd89a33a2d899179eca1a989e226f626989936eeaba2ce2e588eefcf919d7b6a19f5e273a9f23cbdf09ef938b1357f5554c67a1aafaf1bb6b726f8f2dbc7e7c829d34deee229faaa2baafaf3c08d0ee24846eda87c8b7b3a9371fdc1dde06860bb5cd0cee80d919a66f9b47713b6a8e0ae26b48673befbdce5bba027889b6f0f19b7c9644f9f2279196729d17af406d6b2343545e6bc846722338fc21137ee2c89ab8f6a7c7c1a6eda8f71515c4415b50fddd8f5603a991d17ef44165deb30fe6c0e27b6a50c1555fbc73ddeddd28bc53301e3130fd6627aae2c80c9f59aafaf6d42cc5b2680ee299801a1bdd45337b43c7b028eef602670d31d582a3023ba9f5e5580f093baf157d79bbab7c4d23dd5ea601a18f6e5956f137ee48bdaa8807439987e5590f548e15d1d1643c43af513d8f6e58d43e3dcccd201e695655a6d6622e7c18199827e9a352738a8c42dad0c034cf5e788fc28d334f8850f0751af6a8d0e98f6b38b203c51bd8f6ef5fd154cd43bb4bbd2759b9f5ac869519bc302f7113a8043f95d8da34dc94399956f114399b1aae97008079a4ea8e23cd0855687a99336506146f53008078ffd)))
(pk 9 27 0x29bde3735e72e8699aaa03fa19adcc6ef671473b29afac4d72250c7e5340d3f4cddd554cf72311f3e82ba9c557378df5d5700afe8b1c5279b318d1959b8a5fcd4375a108535c50cfc8b8e0c1a8aed06f744da9a6eee87e0366baf9af6b208c580f5d433b514e2a710aae5f7c7aa7bb5dec038486ebacc6a6743a76f764d164575355728c427b37ccc5fc575389ee7c55604728aea1102954ea62a699aab9c43ec67b1a81f37f8884d78f4c19ccb1e6c6a0fc5094ccea0e5a0a471b8a957dd267d50aeeaa66f6065f79601acf99e2d3b1c80d68957d720d9997f3510a1df115c27c446b431471e9a73e3506fb81b780ee250e9aafaf27e0a1a3d80f667d8e152396b7c4272cea6a94afe72ff4fca625561b9aa3fae4fc2ace6311c1d34dd256f99df4fa06a329b4c9fa3beb78a3536acf1007de8b1f5cef37ad1beafaf00f5dfefa03769eca345754d712eecb9f4ce6f1b87cf73300f2b8c9bb8b436b3826477b15cc46f9d96e6ed791dcb0ed677531323d34269d)))
(br 166
(br 81
(br 105
(pk 8 31 0x3e61fee98e98317a219e28e4442abb5e124f9edf373cf129cec0dee13943735da157e9a38efb37aae89ed4ed25644df253fa5593c42a3b638f2f71b52f28f42086fb5cb9601746ed63df24cc7dd5f916d1ba9febf9e236b7d56346f0fbcb0559d84b5eef09c352479037bbe9d4a644a6a17c9e5aadcc2abfdf2c676a8869ccdd23efe01e0992d666f3aaf82eb2d2e6ce8aa5fafe8fa6c6e7885f33a854be021aaf111f9e55755a3232138ddf9836998dda49fc972732fafe15779734d7cbaa13b9a751e40da47553b021173fec6324d287fc14d503bdc3f3abaae79e212ffdeedb45abb3bb15debf9cc04d18ef6ff9802a16952f81ce6c6bfd5cfc5fe3cbe63fb71)
(pk 9 31 0x32a1a588725f39f6f6575e75c99af7cd7fd1d6b32fefbc447c99179bc03243de5516b77bbacd678bba13b9efa3153ae7ae47324628b4dbe62125a9d4d3d889bfa114755ff1ac2aa93a97c15cf49be73f288e7dafdf1bbbd577d519af49390e5bb6365a851b19323dacd527c1a0e6f9b55518dc8d33fab078c5b100853b104d0947aaab937a51cd59572775935e6bc454d00a8c0077e3e2cd7f79173f0624a3d3aab02efaef0ef8cea7b116bc8ffa4ffbd1c55931b48f4fd6efaa2ef3ac595c377563f18f5ecebaa5a869274f2d29b14d7f3cf124f7cd7a924dac938e63a255dc53f4d8aa0145d324c02c40ec3caec594bd254c4f3a8c75f274d92acc1431fcd791395234fb5f21cf5846885483c0d22ab946e228cc43e536cd7e3491d4bac2a5fef8d7bad7f145fcfc24d1f534b4952728d14ddb07a9b5e710048ed9b66fb595413d48c3e9a07e9a3152011093c575f8a1a949a7c939f8b35fa2c03d4cab937887816f8380793e9fb962aa2a88573))
(br 108
(pk 5 11 0x93a92fe8d3f4bcbe4fbe8557594ec93a5bc72b)
(br 106
(pk 8 24 0xab8e7af1471acdbe49d2d15f1aaf68c5db6c0e7e5655f9e6e8571c4793a74a7f4a68875c75e263aa7f3b0a53e55e055de7e5649b1dfdb51ce6d4314d3f1c0978a8afe06a1add8d4d578b069abb6b4d37af29a6d44df30fd1cdd1b5ee78a9d0abe9ddc4d2e4f05401bf89e5f092afb345eb8a6cfd3651fd8505abf09514db9e04f4a8566d3ee2d6d734be8ea749315a95554d37d478ce671372da63510a9ba5bba959bd1ca34d937f4dfa7648ff9339)
(br 86
(br 80
(pk 5 9 0xc6efdea64b0c5ce2c3151c9c78e4bbc5915457d71473b149b8d29371)
(br 157
(pk 8 28 0x55a9affbe5f37be655b55fe6dcb8bb0ea3ff74231566692d48782af17cd4cdbdf2f8a72e22bf8bb2d4bfcf917fd3b01cd7153ff9ebfa2a765a8b22ed484423cf276d5537cd1c28d79332c792d5cf29bf347ef0dd47348a94c35f3ff73e5f3aafec6cb52a958a66cff1de4e9d32a053fc144209e3318abed6d55847bc2b8e5f75e8c77472ba6c1781ebcdf1761173c8bded1513f4ea6dd605d7be4d2310550a2844b20a955cc1ab1c0eeaa76f72e699bc4556212f95aff57)
(pk 9 24 0x621a13cd2d7b98dd1c8f2615648147fcb83b18ddf12777f2ff4526fb2b1cf95afe93ef0032eb9f98ea248e602d2eb39eee716362ef136e7af24b54923f35ebe73e68f5f5624e9bee18c901bb97f1b0145415bf89f08fb87e13df2b36e8f263713a81a3d129aadcdbe8a28856ff261dc0445e735fc340d24889f7529c7456546e715a837a6935ffbc5fd1781cbe3cb54b7f98f7228a5f9dc42733aa38ea213cbe40f5e564dd8ed8a5c2a25fff1b18ef814ae9314259029e4dba68739ba202f7f089a0082e7713ebf32a57fe0424ec457535bee6921a02f7f0764c0363a9b83feb45142e261ea697f8d4eb9f31a6fe9b47ab8c46316a622d1d8aac9bd7b9925aa1886c5885266bc937bbceaee35556a74595ca86213426ecea9d8ddaf37a388e363ee2d3e1ce2c26a3)))
(pk 8 19 0x14ea2c46dcce21dfe2f0a51aae4b11637b4a1db496adf26c2bb8ef15d6e60eaf822eee213e3c15d7daf8c9b0acff5e6b94c565cc6e9f9f57e51a9aaba3dac3e9e5466a9c58d6d2f8a35f862a16377c723dd5a554cb5926d4394b8ae21faf1dcd093bbeb9bd25573ab9857a655dc497854d57cb73d6e7cb7553734e3af1cce37f1aeeea7ff26379698cfd7f39808f213bedf56e37dc826a392c56463d7712b050a2cfd7f2b1baaea70515d4ce655)))))
(br 113
(pk 0 0 0x0)
(br 106
(br 119
(pk 9 30 0xa072b33ad05733539f66053c93e4cc48268625dabac9b060933e540610819d4acb77c9981866a68e56ee7c586bf10bf9ab8d33fc9548bfcec9ef90fa959c5612f92d296ba6607272894b7dd6a7828cb49dcc4ff70379c14e71cbfc98bb6d97f5305642e7accd4bf93fc4c37f3ed424bff5a3bdcb7194d02a896f7f357dba4be7ba8cb51c79034fdd6b594ceae2660c0a42e91d57c73a68dfb6f8adc2b128773c51c5851b9cec9fc7155730719c692b7c97d665d8175c09c7272af7136a721bcac0a422fbaa381c0ae6998b5e923e542bf8a7e1e3663467eb3504dd0dcfdcdea2f8bac133e5908d3f345a4c0efb49c644d7d765f1d6fe03b595bba5cf0d63a1eae2a1a91627fb8a4575727c4fd32aea62173d6efb6d5261f8ac480b4fa4a71ceb47374154ced6709f06e788427894740d8f22dabaab8c5ffcc5)
(br 105
(pk 9 28 0x4fc8bfe6f1a38a4567348f2098668f571338b0edb671067e7b30cc793a966659d51d7c9f39c04f1b5f1e4332d49f0529938b5732d0179f9a9a309655175c45168dcabedfe6f32a1351359adc5b5773c099a9c7184b4ce7c681accdd026e26e06eb69a88d5261aa5279b4aa76abacfa4e5f4fdf297b9e3e168d5cc3deaee635675d46fb71dc27e7498346b27093c666b7cb9beab8d2710175273351767fc9d7c39ba8386ae72fa5c5da289eaab745f82ed86f5f51e7962ffb069da668bb09d2edb05450cc8bdae22c6ba914187775e7cfcc6f75ba28da2103910c055573d57221cfc572d2aa0d579b86d0973d6f1c8e3e2a2d7c409b4a8b793ec6e6866751cedec4c6fa67d736f833925312f89a802a60cd8d2eaa94fdd7071d7354ec2a34a9b1355eaa94a5d15ba1c75cdceaa89274eae1b86f4ce24f0de6bcf06fcbec4ef9ea73f39e7d59f4edcf5a3e077f)
(pk 8 20 0x1f1aa8a7d3f49c07b6c42a1b9e8e9387dcc3a1fe353e73e7e93a8c59ae4f1ceae0ffd06c97d928ce35c99b3bba4a3c53761f50e4c7375b49ae7dba451ba98c3e52a684e5b98dca741c998c0493ab8e716711cc93ff9a8fa71d74ec3e3555c57032fb7dbb73dfc7313ce203b5d9d45bedf5cf2ce485250d2da4fccee6e755df6a1a4c9966be290ae5fa7435276fbec0ffc28bab9a4dbb15)))
(pk 9 28 0x4d89f711420d22939cebc778d03a9a9349dacd79088b73aa8e6189ebdbc254635fc4a6023998e2dbe0a66aaea69c52728d891efa93ce8a35392b935eb700bbce2ce8eefaceaddd4acd79aceb2212971888c95b89f04b897e7963749adcacef4bb54e26399f9af158fd360ab9e023ea7e99460ac8829cc9f75ba44fafdaf35ea35bae0aeca151d72b491de9c15ebafce7ef9d5d6fb7386f7d73519afa7451a9aaba4b7d9d7c772893e334153f22bfbbdf677fc9582f0efaefb3350cd7012b5bb9e9b15df3ff0a256bfbab5cceeb86afefb2b093cb4fa6c2be7aae2bfc46ba7c4e49afc0d5fdf65faae50be657be0849f2b7cd36970fdbed709dd6ff4b126eae7b3ae26dabe2b709df34d9dd72ce3bd389f95a1c577130096c719c7599d3a115b92d5555d16fbce338f596bb9d557c43a8b3b8d79b9fb9937cd16d5c7ccfdfe76bbcbf33b9d45f6bf84e561e78982bd78faf12cea8f9211e6df6bf9da4d8d439df4d63517cd26216bebd57497d4bd313339f78ae81b05dafdcf40dafe1549c944f47acfc5a4a4d83dbe0d2b10b3a4cf5cb459069e53b55dac93476fbadfeabc6ea75329dac37b9052ac5))))))
(br 143
(br 121
(br 105
(br 102
(pk 7 21 0x5568cca890ffdfbc155f38a76739a8245d9ebe223511aa76759b55c4b0fc2484f70936893ef97be9b60def22df05a2acbedd313e06b46b5226e9c47955d3b355cd08aae24f79b33884f709a8a9fd823ee4fa9aae21033dfec4bfbbec7e4b9f8f7a682b19b6454c24f7cf)
(br 92
(pk 8 28 0x250f31590504d6d87e370dc66031b7d646c34330da0cba044caa626211b81ca695904d1514c5279aae534be25a221036764bb603f3bbc52463df6e7e3708d147e244ec544766755af67c3ee036b973996232f92748d8846e2afbb9ea61a27c26add575a637768f2d4b526a20ce28c7ee5d1ba8a5e359eb277bfa309e8b0abde066b7dacfadaeed660a9d6b55a7da367dc62f58ec49e3a3b3bb44d1856ae0725d8d297c5aa247f4c67c92eda1daae6b2f87ee203aa9a127994a88ed4c6e2b219dc87e6db8a8acf968e29fa4fa31ee0a93ab768c3f3885bf78c9b6269f0dd7c4f8d2e6ccd709a067cf8b07e427b8be343310a9d5c1a6b598357d441bed0cc1bcf8b75acbc2d6cfee7649c5b8d35ed95745fb7597d67fe813f69f9f72707ff)
(pk 8 23 0xeb37e79c6ddf462966e8f2db7cc6e0d0cf9e0cdec9f0c7dc6eb91b53697be6626243e164df8f21043ee7b1b87f4aba9f4bf7fcb8abfb95645f43d3f4d93e5b9e897cdf4ce2fa7e423af3e97d19eee7f393671fb0aafbfa9bdb0ba33d2ae76f829c49f11912068cccab1b72df9e02bec376c846edcf9f81aa224b4ba757d10aab57027dda318b8b9d44468a6e3eaeb586e7b0662447df4cef023b79793ed2ac7dd6f86d9f9aceb4ffdc18635f1eedbbc752318d88dd526e7d191a0355c14073fdf1272d7df46e77da5e9a3dd01b0fd6e6321027ddbb0f9725ab6d44d6c46ecd647ac4c5162e272c4762ffd7503d7)))
(pk 8 32 0x68cc404ea0a0b202b74fb9e08ad7a85a53b6fb2533b8e5df2b349c61f2e8b32ef169ae89d447f4ed1b64f05df01a8b88e25a7511ae86d27c8fd192f4ebed57291a007e975de06e7d3835de973112027eda1e6de7437e9aaa19da6dfabbb479d4976b17569eb271af7dde779186de7a2a7e5503569a3977f81a9ce20a1afcb5119f0034eae49566a2aba321ecb8fdde04fecd5155bc7a26e9c58b3b68f10a1dd25f03acd49bd4eab88b016b06834bced06bfc06abb39bc6b7a3c827a7df29cd7cf118467fb5aebac1742d300bad4e0652a6ab9eab88fdc6f4b08789f4c19837b2de9a4986dc5cb849bdee5da60bcf77680c8c2da635d7951e804de0f919aced0373e9792d4d1489c7fced7))
(br 127
(br 99
(pk 8 25 0x93c99c43cccb2fd74be73164da8735f77ae99d6faf30f38baca3db3fd6a21dc5aca3f4938f44fca9c6b011d419b6fb0553be804d7145340de9bb284b5349078d58d5715909338937aea96599a3093abd42b9a65ada39ff8f57dce1c746d67c419af671ea5cc9f65f338bec46e3ef5ef52fa2dcdeb35fde73583c6dba45dae98f597ccea689e1f77a3dac96015a53b782c9897dd2036b459bc797a5a2bbe87d571aa4eb3527f9af5f037d9d6e2298a117f58268e4de2ecb50334ba56693bed17eaab87c6aef514bb9ce6997b)
(pk 9 32 0x116be0bdcfa86077489e461adf1b5d69706c52ea4eef1160d4c3ea6bac576b14de8be46c43ed2a2b6a1aff739f4f79d3b5432e8dab97aa7e23a726005e9f6dd45d69f97dcf896273a7edcd1f8634f9e17c930a237b320d751e914bbce73bda7e995c9ce467db8a9cbeeb7dd79f4b5cedb516fbad3f2fbed32e7fbb5c359cfa33abaddf664fadc7b14cb1f5756bdc5d06738937805977ab349d488a9f7b27e35fffdd6e43d570f8d415de34fa9aa1ab349c356b01db694ff9935d747aeb2d2eb13fd9c5db6c98f4355743022ba9a6879cde4f9fecb0917ded3f27eeaef22ccf3e2fadcdf996ba2df75eee1af09a6f5323f75cbbb7487edab9fa6aae7bfd0f9dcd77a2d5d068b2ce498b4359d3f3bbd9f4f67a67b30d207052359c9c1ad79ed28ee8bfe34a973c15976f8211a0d4f8b48d45f20d938d496521677c8bae25a53fecdac212d29251b92c245d92f8c149f620bb0d7c572aa9197c84e2b884de07af3d87cf42bb38da375125b9e35eefae2db4d23531de5c1f6b990ed770f7fc35d56700f1af9ed7009af4f9af995f73))
(br 119
(br 151
(pk 7 24 0x773d4dfbef968d6d4fd6605ff3e9f4ea7b8d877f849ece1df6ae6715c757b031678d153b3bd0d573d4fcdd0fc757728d7e27d9a450355c44bb2aab3938f96938d3d7fa32053cb9fa68b363a68261c5d7da19ea294e0e490e1af670e9344f5540cce7b1e434df6b2515c5971027193e27fc8a6c3b1b7b99be8a93fb157772fdb8de9f996e97763baf9a9146793db)
(br 161
(pk 7 31 0x10edf35d72df1cfebd3381a773dc3a5e6a99dbf4374a2c97b7cac8db1b9946a73d9e2e7cd57ab9db545ae4ee6749df5fe6b7b5d2979ef266f2d6fd34f73bd140dbea7057b68673ed5734c3f35d167b37bedb88721c9f9474da18d12d3bda5ae8487b5df4f15f)
(br 116
(pk 7 22 0x5f7bee670277a6722f98ea0ce2a7534fc07f21ee33cc39262baa2b0d527df0c6fac4a28292ed925b7f6b3ef35a4ef99bafb45b9cd75cbed17fe43c535e4875ff45110a10ed8d6dbdf02bee98a726eaed47cd4e1c186d5cfafe8df2c67c73ef1e5b60ac99fff610b74ce1381a2fd3a53f1f9d57d2b8d1ae526a6eababadb68b6fb9df68a9fbdad)
(pk 9 35 0x249e4921a2137bfc4a3d89c67c13110b02f6b698a4ee667a1ae5577ccdef7ddf68b03577abbf77ccde563ded4eb77ad088b472c567892f7bdfd0fc7b7114d5f7785538e6535ec71fb7aa7ea7a63bd3f73bd9c4673ca9c454dcd0a35a56ff0537844a4de8b108935c7e0c5f738bec7f5dca69de3bb9ffcba45daaf05a684faeff55d16f9bd108ea6a677b4730d15bd8f46b67ceecb20d46c793794dfb1ec420afa2cc90e6774693cde877dbbb749ed4d723d92fa6745bd568354d45f3815f666a904957f7c9ca69575a6ea9dae28f8ff837e38a8f49ca1311a82a9bdce2b349b4668d295917a47bf53b9aee6e731c5ef81edde0fec14e25655d7c7192756b84ea68b359dedcef1115cf173b9a87533384e8b7d8f9eb026de5099a3795c5fefb0f49ca4b5ec6f4a536761d64fe925ce144ae2a714b1db))))
(br 109
(pk 9 32 0x6b09ea75b52c6eeecbf7c96a4eb368d6e5f6d8d43e53ab948baa3f414a3175c4de35d3ff9b624655f5756ea753290325b1929f93e599af3f2324bdbbc1183545adde71a6ff675eae697c1186ad6ef1a5f25e1a11efdb846c59c677ab7c48ef4ad20be27697594a8d6ff1a3591ae96e7b2e39ad67a6879e0bed6ba8a38b39460a6f5353c9114be9f2e92b9e93bbdd6926d8d7be70d446098a6dacca5cfc64a6204cedde6e51220bb1a5f75b9a674ec1d79fd73e5d34ec9f3af3ccdeab9574646bfe067afd50694ffdae3555c9f4ec8aeaeb3797de22d1ba766d299f31bce26cdc8c6be34a16ed9f67db7c561eb336fac239f8d4d7be3af3c0435e297dde3cbe67b739b8f7249455093783048501fd06f8dc46d86e8cdb977db9ed71d7fcffa64bbac94ddf96df3d8488dce53157a687635cf4bc0e7b2fbae76298d3767e35be4794785414592f97ee263374e76d97dc4466e0cc241ae81aea626ea5877bec14466b6fc53cb2fb9df3065199cdea74d0d5f5f622f379faee98f7554ec55313743722fa021a8919a5f710485b72b)
(br 105
(pk 8 23 0xf7a68dd14715d1457eccdb15055eeb4bf31b992a4eba2304bae9a1b8082403de2e8f8db3465a020cfbd273baef1a35152cc574aa204f5885e98d449e3964602276ef6632d00803b67ba5b7cbaff5c8bad7149f879eb2dc8c02ef0f928531b6cdb4ae2ea346f961fbaa88ba9397c2bfee7d364f804524fa6e28b48c963adbfd03045fde976957fb7cd65ff90508c065afd9ac3e0a039397ddeb437b302acfa52aa5512fdefb1ab3f12751b04d1e9b9d7ed7762419fd1ee7b9de55d19deb51593dc164ad7c8198826aaa12ba50c6e23169ae29ed13e81c2101632517cfbfe5512fc8269fe247bbfb6092959b89f76e44012d0d6f9de12f981981bbb2aebc63d84c01922a08d6adfe86e443f0069aa203622d93a3c32f1b8944bea11ed274a0aa3)
(br 63
(pk 6 18 0x51192043932f8e2da92dd5e86beca34fffdeaa71eccadc992664c3f21eb74db6a685cd7bd0c5d1f0187c8c3c81989474d)
(pk 9 30 0x1fe7b165146a01ea293869181d324b10be8460cbe3da902884a4d235096200b590ebae687e3d95c7b71055eb51ca59104c6e7b2e988633643c8c3509a0a50df103993e5985d1936a2b88c9963722e5963ebb07004b999e91ad7c750313845d6a46d64c0ab51e47213be58dcd213c6835ac8a0200b2c0cf73f08a7e9775bfcbe7b09dcd5c8dc72061f8ae0999f37dc5e9de992e9ec96dd0894d063c866125f29554ba4b7c69c53913d804a47c0108e7e977764ab70fcb37b2e8461bde3dfa9b5e79c449cbed9bf321bd38235a198487ef528c19ea972dfa1add462cb2977818d6953feb2f8a1ae46e44f77573ca30de9dd615dece21b830471fd002f5d67b1abe8683b4548c3af57765aacd2eee869afbc9fa91ad88babeb5cddcb9172f76a3d0997cb9f700896a41ebadc82c5108ea2718fd1a35d710e30ef6389cd14d23a8092ddef77d9b8752fa545057bcbafb1221dadcfaaa9b1b84a9aa24b13c159d74b6df652dd0152f92dccb5ed516d9b7152f750f6ebbe5ac890fe863d1ec5cbbfacd6f46b50dc493fa77809ffbeeafb6ec8a127b376a197419446b05737d99674ef8497dfe064b9926c269c9951c9)))))))
(br 177
(br 96
(pk 1 0 0x51)
(br 81
(pk 4 7 0x3ea7aacde12e9453d)
(br 116
(pk 9 35 0xbe0e4723a9969281c2b2e5cacf96a6ec1353a29ef1db57c5ea6ea99dde2eb6bd185726147471cb48cf733e539371c7e24e469b391b823ef5547cfa7fedb1ba5943ea7755fc0aa714f1c3f37472371088aaaea49d87b58d7fe073a72cc9444945330e01d73bc6b3bebafee936f1a645dd3ca2a70953e783fce2b805a2447888c75fc02771bbd5cf7382b4f8b55c0a548aabaedf73cd3ee755fc424cbb8ad5715d4dce8b7a49c776db6b73cbf091c8bb052d4ef2e376d5430ae2dbe7ffa92f2677b767507f5c98ba57f0eebfb5a3bdd3fbacb51af272d69749278d162ee9e7ae71f63be5be6ed3fba45db19963a859955e4803b5bbb0d49dd25f0902b1b13ef78d716358f8c43f0fe775fc938294acc8ef236eebaae04eb95927778bb056fafe9fd8cf14c8af9e7ae7ab35c2b8b5caaebf81cd6ef73a9f3f)
(pk 8 30 0x4fbd931d0f791866653908d6a11b3442a708cef7b9532b132bbe9a8b9e650d1174badddb7ce25ab6cde5cbe456b1ad2824173bc7c8b8c05f73b885f27ceda29f718f6aa19616ac6e7d14d93b5ff8779302bd1b87c7e3d05922543b6cbee909057199264c6f5eaeec1fc0e6b4d8dc3eff28896ee463588f7c12e975a5ef9632369b04c51bbfcb517b65f4fdde2b0d7500e248d96a62710507b2e2ed4e751197c296bee5194282e0d4a7aef8e2db150fb1b482223975202b19f64e6536370dc7cd2016577a7e1b7fd71de9ee7))))
(br 121
(br 155
(pk 6 26 0x17f535b6a54d0a8911de961ca6b39de15014ecbf193af1623735d4de796fdd0391fce0fdd48f06f70ef93fee76daeb7cdb6f9ea226792a2b7535ef164cd5d1d3f)
(br 151
(pk 7 30 0x93fd37c298b1b630d478c5fe27bd110437743a53adb9557276bf49ce78a874bc8e37e81c2436ba9ddc79f74423b929f3cc622db473143eb84f94588288ce2751ac8b9ff4071cd56f81edc756f25a9b2673c1399a5fb6cba6ec22072725d28dd14ffabb5914c5567a6efba53b543435b1e737c924e7e5f)
(br 157
(pk 5 15 0x12610959bf1edb7cc57ae8a060147039bd1793aab8d7de1f9d44667)
(br 206
(pk 5 13 0x3274ba6393a24dd2e61dcf32763a9c2b64ea7cbe05230afbcdb77b58c4574d)
(br 183
(pk 5 21 0x92abd36d89ed6e84358da897cb4c58d273d40f26039888da7cba17eddebf8963c462b)
(br 161
(pk 6 30 0x194ad43389baf574a2a9848442a9d5601109e927872d534be3721fbc357fd773e0bc0cd50fddd)
(br 163
(pk 8 26 0x452fe42534d6bfa2ed9f468341cbe0f4b71829baa773d7f319282884243f92a6c980bb886848a8afedf5341350c026a87f2777a2eb90e0a2784a9aab818b246d2f29b957f2f969bdde8add8965a1d5fc66ef884bfa9eda4e43c509e509b993aa60b8a1a211354c41c0592dd9eb5710f027b1cbae1518f3f1853b19249b54dfdd1bd4d9d48ca98d0faeb69e2f77765a07936dafe442735fba32e4e855157f7a659d926330880fd094d92cce7dab45a9a9f)
(pk 9 29 0x189bea6481c5b89286fae682b6e65afe35b88e3be443cade9a7d212b04c6fc9a71421381d7f6b6db2914537c28dccb8c875d10848c46bc9d3432614b16ec6b4f9247e3118a5a68b75c891d55cd54eac72d31a7c34637f50cea8926c1cc7446b199124de827e62fff4845b9164ebddd68e13f20d7ee44cda695cb844c9d651afea29587e4d897ccddb9e3743a9fbc256b28be885d68ec9d77a7f2b73c17993bbea75f16e45f54d0fc421084cfaa4faa6866d6a743b9ee9753575c0c49889ac131490ebb7c0bfe8b3781aae630bdf2711d229d7159acf6c9f2957be4b1e538264d56925d0304d16ab996127d72206abb58963e5c49f5e1c6e24f5dbe6596ab40a926bae8ddd3143575f9e74a3c69e9cdf50acb50fde090f5f6cbbe958dcdd9aa8727c02752d4524ae92f5664e8d73d1c13de22cbbe5ad166f3ddba66567))))))))
(br 115
(br 182
(pk 6 21 0xc9dca925fb185427534140b1c3f27ff63ef1854e2f517c2a4c347205d28151edb66968c6e2da805f6fe757a8a1f5351)
(br 105
(pk 9 31 0x2fba88b45eff38bdc0e44b5ca490aa6f992639bb0fc8ec556098ee84e8c13b1375ee80d97cb5f26572c5a848cbc7d61298fd0fc247911a9d54231a1168ceefd53334dd2dff2fe757ba48e58953459ba098518facb5270504c34d7be03d5ae8f2cb57f9b795448bac21fa376aaf9af179f4d6bc5ec46d3ebcb1de8f3105637f8b57f6591151baf71226d89e57465c9823947910989194def6e08e9d598dc4088aa49881f463c8261faddf310bd17423625a8f633eb2c42ab499e8f26e84d02636c55e9da65a2a6fb93b2e026b101e68e7d768bc2a23b3c450e4ea89bfddd88414cb389104d5627e25dd49a3ddd96bbc2ac6d2a09826fe210559651ab7d9723b7666a7c1442b93a2729c4631c46fa01334ea9617244f413126588402fa779c48cae18826b97cf46ca04e98043f1f144dbeb013d1bf842d7f4d1f78bfed8f293bbd6983d2743f5d00a7e7164e8cc3d2eafe25f478b596a7d237131aeaf048cd36668ae01050fc525c4af4471112a678827dd5788ec4611ef3babf869d5728a3ca4cf5df8c3f94034d)
(pk 9 28 0x194bb1c2ba9e9912017f8778523108040f1d724b77afe157f83f145701e2f282557dd1966493129f07c68243f4f7cddc04ccc7055175805f7b514e02ab1c88945de4609bf42bf3c3bf28048e9a009df56e793f55047a21f73572fb7a805fe8b32dfe4e539de2ae989c51eef73e6ed4d6b4d92e04ef9bdc8a2bac03be11788272b9cf1a3286cbcfdcf87ef4ca45fae792d7f43aaa12daa9dde5a717586a88ef2d5da19331c022ba9a9b45ba82ec755b6a935fe4e658a8f376ef534198f9c54e4d9bebac44cafebaea3d72baccd2d4577b182bbaab749bb3abd2fe5a7a0208f275d6b45d3c45e4bc7117a382be6fb36316ece2a709c00aea38d3a92750d7fa2d27fa99d532fb77b9a242ee51c448eb32ef3792125be6ab10949df373cb4be47876916b2d467c2a49c8c4a15df2e111b9bf954f8ed4700bfd1e5f4fdb65aa4e5aef27c7e6335c512f3ef51649a62d1f3a91744634fc9d)))
(pk 8 31 0x1277782b1fd73c6eeb295c97dee13b2af9b7d3f3b8054e4b458728b1cd74829d5fb3a18e15fa4536b724d1b917240216516d65f97d3f0673c72427dab1ac3e01e4f6c8fde65b7c277cc1f8b3e9acb50ff628fdab1de4863a3f40e0f9dff69ed20d635f92e0a6feda6dcf151a3a7c7994e4ab9fae8ca67fadb6f8064406c43e3777d3cdeea3ed3f63358314e37a6f500a2c3f43a49dc0cb5472fd1e9fae8ce9f8a311235b28bb4c4f25a2db612566319533969e2df33cee58bbcbed2675a16db9c4a5912f3c692d1be0f12e28e22ec50f97c0783d95ac11cae6bd5ce5f165dd92db687294fbd034bc41c071b2704321e5a52ff13d360fb397ce262e70523)))))))),
(br 117
(br 162
(br 137
(br 151
(br 154
(br 167
(pk 8 21 0x17c36222aa9287c05fe4d19860b87d55ab81a3e4e5f1eaac570fe3617dda178a1697f9fea452576061e32673938e7666faf92966ff88639f2705e0e147be4a6a7cc5262946a962abfe3ddf499be96f9a9e76b0796aeec822278c79fe523f8c4b05e8f8a55c6a24e1b181a1d6635555e97c8a1787d740fd33b5ae51bbb59a4c5d9282f7f9484f146ab92c2f017ffae3d5a98dc43106ccf6a933b565d3e47f1994a5eb249c5564eb50fe11e69ae55caaad69838f58c5aa08492c0ed774c535c2cfb8bb59b7cff6fa915cf9291f2ae08fbfcd2c11f9e68edab8f97)
(br 164
(pk 5 17 0x38f3acc25d227b0fdfb37cd7ddd94725f5ae6935d496aff49a984fa782d27)
(br 160
(pk 7 23 0x1f6aa8df934383ec300e3ea41f5fcb858f75c3d1ffa5579e4b891083e44ba3d18e34b1482d46293a70f14fdc9c6237632e99e8792f9041e59fa0b6ba5c94020774afd67c7c0bc88411ff91e487d18452c622527108bf10a4ea308c904ae81f2fc2c42e783e6e4bbd18808f2254107e29275dc373)
(br 118
(pk 7 20 0x4f7d208dcb505eff3b826212f8021fa1f5c22fa0c1ffbb3aff637359e61fcb8ed0983a0ea79eebe01ab8131ec4976b93bfa679cd154871d72b9d553eac7bce6be18737a4a3d5260f8a62a787403cf)
(br 179
(br 62
(pk 6 19 0x7a522e61cbbbef69dc823deec248f2e9eb2abdbf538d88b2ff45263b1233ea102d7eaa9fff34ed2fab90e570baf51f24dfeb8e44eaf2732acd4655cbfc3)
(br 48
(pk 5 13 0x1569f1f4ec3315cba128a2ef76497129c9c8b8663fad7)
(br 216
(pk 6 16 0x1e95751b5dbf1e830098da921c0d3e5dc78d4a7666866413b8a6ae5d61a2a4fbe43f766f95cabfa28d56e6a998f7eeeceecae28e6c87d72efcb)
(pk 9 33 0x3cba65f97cee52a21fe594a43cd5c821204f4c1612939dc84c60debbb0cd861461221776c37a295059bbfc23570100e7a77317774d86ba33a63450ff7ced61bd08c7b5ccd2ebfc89a27c27dee343bbb21f5c0644bee78c5e37f0e75923cae4c0d59dd81ffce329385c3a8a3aca4ec31f2ae07f337d57285dd97e095d619be5fb132a8c07af24df73bdc613884590eb9a9da4e1988aad87a28f91f49d047bf337d0eee3d3ac95767d24ba6fd5cc766177946fc38961a4d048bf09ee27392f4fb288e3457a93817566fa9bb82575dd90e5718e192f31fcacf89e9da4ec31f2aff30ae29c6625fb0c8fab98f5d2728e4a4e81794bf4bc5dacca4838d9d29efd5708c3acf90e790884c7a0c7bf322ceca6ee11a790faee690e24ab8ccb92b82574a75655d0eab31b376b9dcba2bc90afc3cf304fd1977e27ca106669747b5718cdd463185bbb2323e6355c0edf9465d3c91e3a28fe6c30f3f52708614bfcdc20d5c7927f19bf1487d715cdff7653c5dfd1eae8c64e149ba1d87aaa5d4ec9444a6374149dae3ff2c631f55a99bec4cabf3401d715cab9462b974242bf77245ac9c438fa4b0f59946a7f3957f48b87ed))))
(pk 8 30 0x148bf8a2f9cc399bb297e937ccf11064bd349570b1ce4ea78a7e58a73c45254f031b9086e92ffab1cd742ff3d14bbcf8c5deec7a5722acf0c39a089b8a4f9b97c27f7d4b0f165f273e19f3271f7d17eca2149d71bee95fbeb1aae22ab49059e208714dffda76125d6374761d7fb07b0f14b88f1f9017f76ed25ed7b304173c6e735d4af9a4c66917d6d34c7b5c16ff7765d8a471df45348bb47c989373975ae0739c5a7c38aa818bf1f491168d5773be66907ee75f7dc6a3))))))
(br 182
(br 118
(pk 7 26 0x36585f4cf3d02e66b9af9984cfff25c9ed718e1e33c3f098c5ccc7662c88d9a8fa6a06d7126bbe95c03e36354a74a3dae0761398e68dad46261ecf74926813fac2b315ccd13d862ca765d8de0b61849aae261abe04570d44e86ad9ab93ee20347b640b9268ae1f98d9a5ab89acc13389cf28166ba6dce0314073eb1b998de1aaca33ddb)
(br 160
(pk 8 30 0x8172e6745513d73df54c9f1f611bed717e7201ef96128426e63c99a0fa4f8d2424cee7b1b5f84ebeccd3ec2a3f91b65513a9dd560ffd2c0bd097ccb0324df02fda8e183e6f13f08ee92a7346137da6c47b94ef4d573c09b9e396f1f0017485b9e6f49c7d848db28af62f9aac25247e39e92fac43f554840fa8b78de0efb6bb0e54299c8f8499aa30f42c027702ecfb9ef9aac793342524c3866e299ccf94bdcf5f9bff63ea203a535f0f7cc73c7c73f4a675657cdae3ca8f7e0b6a57a284df7ee687417bfc147abf1ebb9ae510b39a283f39ba8ff731d1ecb8f9bf85f31efbf616bb9f4c3aefdfec2c6ab37be6a31473ae7b9ad71e4596107fefe8a37da8c987)
(br 167
(pk 8 25 0x35c9a1d760f9cb9eb3e2cb5cb3f8d90e37636b3ee7efc0b212cfa8cb3e0c73eae0679354c69f0d4f6e362492573eeab1e0c17bdd4c1359e37cdb29228c2c06d516ad25cd5c3e123edd26ab64e616f98483f4d27467d95de9be4a2cb1b1ab7e27f9e3c8c6987e05bec7df315cd5ab23c179278cc2ec3d2f2fba48785725ff31b98c667c160fe874858f8c4184aae1ac97d31b2bd39270cab84a3e164fbe40a4f82f7361c0b6aa4e210da0a8792058924e31a7864795c05a7d865cc97343d5347b5d421fb1067bb67e61434d1e2b9eb27349dcdfb2e63636977cb15c3f7d6f)
(br 179
(pk 7 18 0x19d920b2ae67c6f061576202dfe8cee3bb5c7c014f9a3fa6fdaa258703d7399dc87df803c9e9274d37d3ef38f7376a9556759e677e6f4739390e6f7dab0c64bef34675e94c7ce26f1bfa586619261ab8a131bdfa9c03ccd7023895cc62a6b8521ecc8f631e45733dbf30caf23c754e0a43d999f02c1792a99274578f205086ae6f490dd1958bc2762d76fc5761e8d27df)
(pk 9 28 0x29ba4da367ec791ab7e4fbe6b6bfd26731bf9dae1fe78eae9921d4da8c86d4972c5f6a9bed73566c0bb9142abd594c1416d2284fb14246f099adfa4f7c63d20327acc0795cece9cf30baf897ec97d6627957ca1219ef567c3e0cd765d80dc4592ae55f7c3e6a492b816dfc53ff0cdcdf613197613a2c8e766518e9c69f1cccf0734a3c67b1fd8508bfc78557cf15ccf35daae51baa06e734be60f9760e73f9a1478f5cea05befe261286498ecf6474b2ce6070a03875b3d93514cbf739281d37bed70eba42aff49e747dba77c4f80b0c51cf2cf5da337e3185dae7161ef70a9a457cebe643d7e1c87309cc178745d9a4ce154bce7d9e33fca14bc8dace3c732798cd407b68c7b3ce73a1e618a228dd8dcfa474efc9c77ca01f65ce151c547693b7fbe8bf655cdfcd37f3a1cf37c6695ff692f34acca36740bfb735ae2b818c64fd)))))
(br 189
(br 84
(br 183
(pk 5 13 0xff9e4b61aaeff61d933a6a062b9c5270549)
(br 167
(pk 7 22 0xed285a48c5faeeed6d13d1ece9afa33eb227bc58794f92496777c5d49675ae8f396c3d9b2716a5d24d30a175af726f232d1ec8724a5d35174af14fca5cb7a48dce587ccaba3c7eb6c27851bdd09e39d3282a509ff9eec7c80f73c6398dec3f7fa4ab957394b1e21f31bd73bbf955db24b3daa3748cd8f97)
(pk 9 26 0x6d92ff961f87c432e4b80784858e78669f71b6c64bafcdbc30b21db61d10aaec21457ef9eec34ee98dea31871a59b6c3e6897db61031125b3a690f37487397a988a481b1bc7ae33d3b39b1b31b279766f8389600ffacb6ae9eaa7f129b784274cb28c0ecefc80e0ff1c9c6bf76e97b487c78a112b1be4152ec535d5fed98d2cf96ab9464be68799afed007b18798e97365c2a878ae4ba5aae6905c26df5450db40e93a3f28d4c605e611d3a8da3f5b4c7dd8eae34a07f8cd487f99f34c412796d30f7cdd273df291e9624e337f3764e955c0c6e12c3355942a4b49c3a25be8dddc029fd1e3c4d4d70bcf0976cd231b78bae05867d0862bb5f08db37a1ee403d570dfb62b82f7d658f910cbb30d8cc3ca4a2ec0d57a6518b532c1cc6eed963c03b49d5d53ba3f9e263a62ed2f2e7bb6bb9e43ed496687646f2597225b53429fd1e6a3987f273187f3b4f)))
(br 183
(pk 4 5 0x63d907378f52c4bfac3)
(br 70
(pk 8 22 0x7a7aea8e42f7efa19a4e8f0a3caa3d272243f3cdfb09474f1bdbf29c3867b2459d8dfb9ef9beb5d4d3fa4ef4288a136fc73bf59f454b9bf6dbd6bb9e870eafc8b2719c666325e28281c4e88c90ebfd92982dbb1f0924e39396e93b805f414c6e697067546fc7e3eca6e43adafa5725c142b9be188f6f28c8a3e3706fc4d4de87b2efa73dbc9e19f318fb96058cc57276ca19a9c6e2be8c97124ba21a4f866fb46c3ce5b5c332d5fea6127315c0d860e7d209f23ec3378ae73443c98de34b)
(br 91
(br 167
(pk 7 19 0xa8f250381736eaa5a93b730cdb261e8f037b4b53281e372736e29276364b6541e456da4ff24bb7e34c9fa5fe6747bf13970373dbcb37fa3dbf259bc3e8ae9351bcab9bccebcb04333dc972d202fca6f6fa4b3a8c8f1e7994e449f2b966537a9e5abfd1ff406faab8cc6ae925e324acc7a178194fe9169e34ec86ef9fc5ed16a05fa40e343d5367fcb3355d)
(pk 9 26 0x1da3b5b6c7f20bc0e81dda78cec2a7bfd64d767d6586c20700b38de7ce31c98de8d666f896198dd2c6d7e43be46f415984b0c265186f678cb98ece6016329574810d0409904df3b0f2dbf7fb6638f0b561aaee7ca37fb3c0d1efa96776df92c0d25867b76f5e5c61823b7bf09e59970f37b40e8f035b5f267754979409c2a6076ba7f28c0d95d5618cc01f271a8d08c6eed9e9fce2198d5140cd762ec69df65599964f723dd27769ddbee58e59dfaa31bc6cb3e496873c5bf176ca8ab3972e4dbb210f008e5b2e638a327bb5585fe8f7c46a1d3c4cb6779e18c1fdb61aae05d66d97d78b2dee5d28d05be06b34fe126714ae18cf573dfe8b59ddc86edbeec5a926cc8feec0e09c39bff10430cb25db438d5bcc237ed8dad76cbbb75587b51871918bfbb13c8fca086df49d86fad22fdf206886b30432502e518bb1aa3c0e939da69cebfcb97d65be00f09bb984016f3c5f586974f))
(pk 7 20 0x146c3d71ff4dd57b84d5c73010daee3b8329dbc6f29d5d2f30f5cbab590fe49ee09d72bc7ad721eae6f211ee49e9f45cf3dcdba7b99ee14b3d761030cfe8099db22109113bbeb9f439bc21ca9c46d65636a2066b8fd2c93f3)))))
(br 118
(pk 7 27 0x12635192e0c72a7a88976356f9636cab33d31fdb0b3c369a86bddacc4671b67497e90a8c68957ca6f98830d5c41b42ab3479c6aeead5b4835692c83d01e27147a45679dd56236a37321f5cabe1858f2098aee730831cae14bbe40ce2d2e7ca7b9a2fd1cd1e1f8053b38b7cbed9739bd8c6ec371315cf41316514ea9f)
(br 183
(pk 2 1 0x2ffd)
(br 203
(pk 9 23 0xca00ffadf7cb5d86410098cdcbf0f9f231eb97473553cb097bb3cdf4fb6d0df0de99c2d403c87d36cfcceaa9be9130d4df30c7622b3e1984be884ce01eed3f9dcde3ed772946abbab45be5f9869ed70dd7cdfd927ddd8ae531f24f86774fe6fd1814ed13c0ef932cbf3eb20731b659449eeeceecde1f81fef18c3be6a1bdf6078c5d854151ea36651367eb223de34f7cb0d29459465ec9dd86daf54c6026c987bee2050b0befb2bfc2ad978c9c889927a3d229ffc9d8567be78ba132ca2e9fac8f1f9037d24f861bfb459eff766bb559f59785e5c1b98f466f61bee13cb4ec6ae90500f1d067da35543501e1ae1e55bc688181797605f94aaa553df3ce86a68e4e0a68f0f28c33008487e210f50547186e0f5c6253e4e7ce375494de2782f23cdd302633531b8986cc39ceba6da16776a263256105029c5e591ed9adaaa9551263f929f3f8a7d553fbe7e94f0638984dbc2c317a19be84a9804b559bfd1e06a7eb9ae00856caf81641753e9187)
(pk 9 25 0x30f0985dd8de1bd5ecd8d8bf6253f967718bf1bf1330b1c5164fb2cf1be6c3153ec282f636f9b331f4bed3f8481c730acea3c6fe75ddc51f38c5459ba4a1c76d14c49f2bf2ea2ba42a450731d3d93467e37841f47b7e068a6e7d829661d94c63a63d177c1db33101d66c6d7e6f6519f861b955abb5d3b3d7d5e2f6fc3e4ee2b89b29bd87a321c41092ceae519bdaf24eeeaa777bf3bbe262ffed864dc5650be5ca6a7c9ce799d25d7fbf1c9cca31bfa5dd8bb1bf0974922462c7f2052c8142ee297ec2cf1269a2c9cc2dfa29b87b2e397559d6be5db0df15f27120f74b2a7f28d5747acd861981b658795737e349c9e2fcdeaa87991b310fada8f13ca320f4fe120749cd4198edaba5c83ccd1ed382f0edca82fc31763b78993e2ceaec31b54ee7be82f9d88c82d5449d74e45333e0c55cb26e49f1957518a1870e60a0655f7e4ede532338d927748f9d209a63c7e9dae78189e97479466f30c7d0e756ae68d86a11275d0faae6f7c94f08a9d0b0dfe14df0bc655d371bf1b131b09d1daff2cacc93ec82a29ad1)))))))
(br 155
(br 121
(pk 8 28 0x16ae47d1eabfb9dfb287e5aa24b2e73a5d6b1de965d754cef949cd57b4b43f20b7d176cefd908be9aab973f846d5acd442556af01d15c2355105eff03b73dceabc0db2217dc932b642a5f8850eab92b9d4601fd09008ddb6e7855cf87e752510b64d9a3ae0ab2aa70557e1982b0e678b419aa03e8c02f700dafe9282ad72fc3a972503b7ab65de3583a0b9d3faae3e6b9ad15ee9732b85dedb10aaee7c373f781c59776b36c9aaaabdcc585bf108042192df0185b9e3e89abb9f288fc51ab94682612d7d55c7c6b73a8e180c3f31d1ca6fcb5f2e7c3f208058cd53b58649d70832e3ee79ff476e1b30969aadf03b9ea2e7c0c657ea8b2b9f8b6c87e356f)
(br 163
(pk 8 27 0xa3fe6130aae061f61858df8c2f15b1f94cf13c24967fc9c54cbd09feed298e9941c5df529b1977bc2d37d2eff22c558c8b979e5a768716b184d3168197ff54628742d6a0bc15076e7174952b9d83c487eb7208aeab81b0c0693be1d1764e4b59b5cffca03fb4ed1affe65a1da5eb3257b988779e6307673ad229175e8994b43aeedbe9773b0e3c2fc2d44baa605e1b5c551f24ea36b)
(pk 9 27 0x3582b26a265b9ca2b46f0bf0ba64a36c2c4895ad278ab024506b314407c28a9785c9acc795d28d575b9bc4be74c74418c3e4e4e0183b2c0b034b00f1975684b64dc6637b693a3d29bf22d16bca21b4f9d417968742a0766b65755ce4a4bef36cc20e93bfcb5de0bc0ec0c96b33135b3c59e745a0dde571271e3856661703b2533a962a35436b7422631dbf42f699609f6e9399e072f16f782f35b9d0eff69399863e86f86f3af102cf163444d1e750773c86e8c501e4eb31e2d22dfd52e94255d6b39f0bc6b510600e16c70d92c02f0ba1256fde251d10058ad1c21d7424b73eda99def6928b5e502581c2c95e286d6d73e5edb674b527358772d47f2ea4f177d0f1aca315cc538a15e78b308d23c58d47093633cf1c3ed73ca3b50b492d73ec936060bc0ece6ff2d43a49a410f86d15681c5ae349d4768710e0da4542465ed90df3c5cbaa2b2673dac92ed2989e077f9264db28ae7addb676d130b29eb6e126903b0a82f499ad0edb978b49798d2dd51895da3494d82ad3a395b7f405577ad40b9a42d277f955412543620ed9af18bfce86115779ad96b4d9a235fd1fd7)))
(br 115
(br 171
(br 163
(pk 8 19 0x3e61616b4e18494211dfb9e07f8dcf06091a70dd4076e110dfe6e7a9c38cf2deec570d1ad5ee4a6587e2139e6e342f4e7c38f72a73d6e1f830b15d2ce7988b69f55728f49d142aba94c7e070278622168b07e0d6e3e4380c97cf18893e242ca8c62bd528d4c076df2b8c64806978637c1c4f15e7897c0edea93a28f875c65f13d6a90f9a5bd0307ee276e2b87d6b22272c43a8c3f4dcd196ea01a8d5d9be4b12538b2b)
(br 169
(pk 6 23 0x73c57c36527a17c369814b9e043a05f1b091b7c889a4ed0435981db0c3edf0722c4832c0e52f43b720bced0fb9e2a7cfbb)
(pk 9 25 0x870315c44223e05c9755160136588c987e922d06978aefac92d1631a8c3f25a5e752b47f0970e25cb0ad8cea8b25b0cc392dabeb21b88dc9ec06cb94995e159d493a62bd376046360e8c89b8b094992d72da856f457b9a752db71685a0c57b9a75922d0b01cda5e2b091186c658b99b0ac0ec9f212e5a49bef4364d910709772518a878946f5b547f39bfe880439b65942b301c1d9cc3a34ffb6a932d1095c342a22447ac197bf1b92c88af1628c634648960e65eeba28b21b15c321ca2a31e8a95e146125645942b91ca58261c2bc90570c57fb4512d2b03b49a61113e7253c302edd0da5e313c583c02e2efb0f478af2f43929a688acc6e60763422bd68fe13d5fe1d598058fc7ce852c7ab7edca43a9b2b9df66e6b0d2596613c62c659e81c9c4b32da12bb15fcf00eeb155fec68985d4271778b7185de83bd718c4f4f883108965616039441efc22ea18c160e8c36554c40d461594ba110bbd16571d6c717cf26fda16a19f86ce040ba3d84eb44a39201e895e15ce7c5d31272547acc6e61750a2d8d8ae0777b9f8602e75ae7180eaec15e34972c86dc080ec2edf8a80d6e5)))
(br 163
(br 121
(pk 7 21 0x3bdcf82aa494a36552452920c3f5b8178bf5a8cf81dbfc8d83851addbf03a1d4d33bfbb30ca45516b2689d52231fa610320986c45ad10761d2ee680475fa22198f948f9e25522f691b7765aca51061f904166da8905e804d53ef3c1f73f7c04fea8c03a32406db02e24a231dbc36b)
(br 166
(pk 8 23 0x4b837696751414b5631573c0e12faa6c41b4b56495d0b0c423a95cfa87844ac28718fd1fce7954c66f4575dacd867022a99a12692549c0b96a8fa27d035ae85ac1f91e72a4cefa822b4aa9291b7a81def54057450fff2d73cd652f8875ee8767b6e1a5e9491b091e8396ac335beba131db83b3e9ed5a8b61ba10bc15830ac0d42358afa1109d4508903b0ea47e8562af7847dc0b0bcef2b8d677f3d957b9d403862d15b181d98dac17bbde9f123f1a94b)
(pk 9 24 0xe935d9fe7b7d495be98eddee94b81d8e97ac7d0c5067eaa224b5a9ffde524c771e1d8a6f82f6207603b7cb73ff41cfae7f545f2fc2df14bb1a3dc89bbb19fdeda8af140ed24dc6bb25c1da46b02f5f1bbb430859ebe25a1fbdd250e010ec52b37c56354ceef93f95bbe2989854914a41d917e8a80d8622a58374b251583ff31a92dd8817dd9261cb4edf989206c30b15beb9e0116a925c2f03b5bd31aced47f21e9396bad9d0aba4a4553a4a719beb5a200b2ab0c154a97ec605f5487ad41781c51ff5321ee782f0f875d6940ec5a1d34be6ff3b4bf6359b0dac15ef017bfc0217170ec3bd6af58a6d96a87f705e2d5d5dd896ed097556fb48cf9888a6db17aa4eaf1d9be53cf1efd3dd143ef6802c5acdb755df4c0b075da7f7a152d57e0fad18da943b27c82c33dda40b9ac2a72ce2f47f2d154b5a2f102cd6df3e64b28c0c8a03b598917d05457de776db0a877a45e7a98f4a4d205cb539615156889)))
(br 179
(br 121
(pk 8 23 0x3d1ea8c92160cc9f2d735d2caef067f90827837810a3fa06374d886dc06cf3257762aeefe96e94cf0fd0d917a9cb4b70637208a321059da1784bf7dc78b18380e5f818be2bbe32a8c1132dad0d81defc31fa133ea32e914616529b208164f908dc86c7ea7a60dc8a1c0c04caa4929bb27c3f7b48d9897e527f8368c6e67a1ca69bdf77bbb12734162d2205a90fdde06d2a058094c1fcda08f80df328bdc3)
(pk 9 30 0xb459067d4b0099d15019b85785d26ff6cdf8a52dbf30faf42ce9daf7496fa530fcc9334d10dc54b41432c0ed2ed82708a5a8c4b6d4e25a0c6552c0e4e03bb3183e3df2be13fbc31a5fa76b3cc6e1fb7cb5660b3485ee97a051da525aaccbe6b232a2f93482f74bd0301fbcb44201c330986d62ba6618960c262c287a13543a43c1e32f5094debb75a3fff9bf3149b0d276cff748a927da1ed547ae9a2b75a9bffa630bcc60ec71d82f3c08040e6176754266b0c3f7b9aa7a37778552c155315ad1e492a2823d055692cae26d4297b8edd2f6be8440edf4c46b2b2414b7c42b45d13e22b1f874c592d10fcbe07724fa92a2eb635a21bfa6a85e0cf81dd0ae689456bda491502e187f4c1e516e5f859040ec17bdd4cb5b65570c331ae3f8dbb777c38b4540b017d1f))
(pk 9 27 0x94d45788445d2c22b7587e6cb4c30b24b960a399691b59b0e37cb26c579ac80fc36579af0781444152be4e252a8d6c21ffb43dc6df4f9a5b9e2b8ad16c3123bb03e34362ec33497d3d6fc1f1576c6e6d9115d8616ae7bebe47c5743889eb0f0a3f84c507d14f5f525ee21c7c9662922bbe8488829573a25b0c573900752f938159a2c3ec347f091e38d8aa94f020865a695f14a6ce6076cea4e5a4be2bad6669748541419d6391d63d0701d2a842a5a05b7e4a0b85272cd26f6de22d2f82b861b3ac4b279317c2814af12f0b5ba4dcf8e5ee212fba4b45780c72d18f2f72d3192e78a6c50db6dd568ca456f725887e8a31420c962b7a47a0896eb8c620f139c68a35e7566ff7a8b1595cfaa62b22edcfa427573c577bb471fc636637270a8aeb3142a5d28a4c0859b1225be92a9814ae2bcaa18b9e55c311fd0d9c82b9e5))))
(br 163
(br 103
(br 154
(pk 8 23 0xf52d43e12eec5d92e5cf11644b5312a933f6ca3ce0bf97c69f10accc6b44a7aedc9cdf87d8d9343a5f96a48863c4b0f35721d6e238c7ac7444ede8af11538876cf516abf1f3d4a625742ed682cfa9eaf1b98a2594bdcbf251144c397566a25bd6091294874cf7593e62965a210766fd46517fa3dd2ea996eb0e96a07628daedd0bd45a5925e500e8f03b01ded90f4a8b18c554aab87c2bc1fa96874a315ce2255d5f)
(pk 9 22 0x329ee63cea4e181a292e8403ced7aa1ddd92ce233cb7259550ea65a1982257b119f567ac921f7e087d178bfda4b730a5a987d0e0692941f27c964bd51690858975c9ee533ab41d816092abef4dcfa5ed59188315c95d50c729effe2bad32b6661076e6bd5744b3fc2dea076213b4bf388960ca38cb17b3813eecba084df851496b4bb95ee5aa2aae617109a132c0ec215a2b99dd0d30215aba51aafd5066063e05a9c39582b530b22926ed6a87538840ec94557fcde25578df720bc2b1f1c9467bb61e24a05c5a2076451d12e3ca23cca30ee84e2154af2fc4f89589bdcf1c96a2109258af6c258aa564b50f99e93a1c57a281d874bf38831ed591e0ae845733c0ee4857b3a672bb05b9137590f3c0857839d24bca25a22b61c651277156a90bec6a2a45707c4f73c878754456948a96ff0931aebbbe7))
(br 95
(br 154
(pk 6 18 0x569cef4aa6702d8c7d1e0f8e9ce6d1371d337e5707c04f5c1e0e9129e58a22b292e3eb157eb711ebb476813bd2d4795ec1e1d5f1296a93a98aaeb03d1)
(pk 9 36 0x61657b40dceeb0eb89bf8c33c4976e35b897d523603f691ed7624e83b2c7960ab8fd640b1a1c23a196bf4ffbf37d9c717d9896276463cb9d31c598f7e27a4e4b776c302c48def593493954c3fbcc3daaccb40bd2a3d7523cdf636eec2b8d3e38bc76414595137e71ca1573a1bed8740ebbc276545ce7a7118b0caf0ac540bc6df83faba1f0838fcf65bf3d62638b7e7b71b3b57ad44b1ef131e22b55cf54ed841355c44435516af45ab762d474279be7ab50eb0aaee2f0dc4858553d6bb0556fd3b1119f053d5a8ae129f389d5e15688f79e288b6db7e09962f37ed0a2db5777b2457aa239faa9b87e164a3e3aae34c6203d955d6e2877d5612e7cd97a873903e07c6e62abd548cad40c17858af73a1c04439f32a92c4f8a39511445738bde22a91b6fd4cbf05ca0e5e92f9ce751da84f00ad18818e9c4df9eb9d661fc630b9cdc375a555940d2dbf18b79876c155ebac02921d870ab44af19630b155c3e67987b8bc42637f30713c65efc12f137dd6b5189e255308e9172493b18a8df39b31968d98dfa84fe737d681552c1d270aacc3edfafeca9))
(br 154
(pk 6 13 0x3227eb4e2b6dcffebaf5d502dcf1639e2c786db1a555bda27b4da109edc91e0599da34f28ed5f3fdce8f512bcf9897cb45cea3)
(pk 9 32 0xedc6656882f536fba40cf7ce995cebfd2710d131300f3183b6cbd5cf8ae1fb9a7340ff182f03b3e7fef402ed0c5e890dcb5446d5c860403c0ed6e6ab3aca0bc57464011b40bb95ba9c3fdf2acf50b4389c373d05add4415e9a63d5b830f68945435794c162d05a8b3a076b70fdcffcc5974ba8165cfcb55ee6addb316d27423c42b854c0e28c45ace843be05c38a87e0ae55b9948af5cda2511251464c69548b40b179c1bd5ca60ce76f512eaaf2bc8b2cd485d695a2b9282f3c43f5b9b3ce12df15ea2be3aa5794929776c2dca2d6cb1928885878aaf1503b7ab7d4eae39613162c9de51ed816426cf39165710e0bff288f149c277ad255e6d06ecbdf7548b0aa1f640219dacb15196146d1965d99d97759551d02f7d442316b400b0d8c576c0edce02190bdce5b9a75008884b654ded1efebb197d50f44f89a73ef8a7b2758736cc3be12caeb0e94f65fe167f8179da2184569be67fd14bb9b16754f5b26a9b71b5d1b27cf0c3ac2556aeca8cb877a8aa2caba925e88bbce2bade28b17968f457e6a26cc5b7d5705832b))))
(br 167
(br 171
(pk 4 11 0xaf3656b95bb9e2bced03b97a1bc293)
(br 99
(pk 8 24 0x55e5c1fd6669057d644f2943784934a3a63c3f3d0d31e3df778baa2b928ace60bdcd73f281559959877d140b2c86f57917daf9b9e2d4150affc0ab4a5dbe49a27bfde2e7c24782bb5d5b5b616e707f154b82f7fe379d2aec3526586d73167cd577d45b59162ef4a29abe9bd55ceaae465f343989adcd10ba5d55cb18ca942bce85a3f81db7ced518f13986043c5e9cf299709461512ef8f4d4b952be611b64186d46b31b859ab98429862a4e55dacc2ba059ad0dc78dfc20bd27452e9a9d50a8d59d73d7c613d37e74be55d461fe52bc7681d8ac4b95e97ba455ce8ca57ff9662a39e37cb167cc842b5d32c5067de58583)
(pk 9 27 0x152282bfe46d6a2b9cc940ecf5d2093ac1ca393229ce5e2552293799c261b24e8eca603c8b251741da4c6d2f6e05d98f78be702cde123c92ca30bcce92f840e49f4acd27355cee7c03ce79795e067f9e8ed2bc571456530b6d4c2eeb3c4b43f956407576532e8f9e05ce7b92cbc2efb81dd1d94c97e9b700f16e0ed215da5e9493f7b90af2ec58ba6a15e01e2c85e02f8a6a91b1aae4d3ed02d46d631b1592b6a9792fe90b1d3fe7faaa172e12c5617cf89431f7ab9eeeaefc4a963c66dcf7a3de5dcca64b2a89b6257051d8bf3ab905b6ace39b2f059eb9e0c675a456c261119e94bc2c8ae621e94d61583856b457035d1892a99cca65737a9c9795889aa37838bbd502f35cf3dedca7725549f0cc0ec6226aa8c0b07165339ffe57863ce8b65dd5a66f73c571e5cd51da5eb7f696e21e530b15c2bfbb13497e6e757247c5929cc2a5767341cdbe799d75ada973585494e647c5cbc2fca33857258f03946b74361f738ba2a02f738c08540bf3a732d1745d394bb9da5e92f76818af1a8f56fcf5f)))
(pk 0 0 0x0))))))
(br 151
(pk 0 0 0x0)
(br 140
(br 127
(br 121
(br 110
(pk 8 22 0x5a07f1e032d0d65df7760233e531ac70f8a71c0765a3fa30018ed74f1c0d66ef07f080eaaff1080ee526a69f8b41d91fbb4594fa3b7183e3ed86e8f73eb725209d5db19f4753e79eda21be4f063c9e04008fc0bb70bc4bcf2e7bb10b9a8b68d573d4dc7347c1792c71697c3ee7accd7ce6955ca4dea0305dbcfce78dd5768d1e98d0a3955e7edcb9dd96e5f09f7d1db61a36bd1e9868989a987e76b9a19e0ecf18eb692eb5d51e89c1ffb92e5b5723)
(pk 9 27 0xb7fa53c7f8cb4c25b162d3d2fef904b70122d45bf5516a89e4f53d0fc16b35390525458cdc695e711d302701490ce1c03ba67a016fc7046f58cb4d0b2ad2a8e19ae78988eb75c989a1dcff5be370fc032e22f185578bda55c4c46b3651e48212b74382e7e0307e031e4cf3fe3eaa8e55529ce4ec2de955d180d551e5ce87b03847aa5467d380d4fea093d2c81fd56af06a08f121f9c0ee9863be1f8c568f2a26a07f8d3b5540c82a78da8b73d363c9aa63199bea79b826eb21d9f3f0dc971fa9b2a38f61ddd9298c48d7beae20a1d36f9836a0b0b6c5385b2a2cbe4830e350cc4153c710f2e0edcc71605a3b14781dcbbe6b6bbb03bddce0bd9d76db662f0c769b1ab7da553f2082d1e98bf61ab8b513e41c6f463751d57ec1e4a70b8bf20cd80e7619a5dda29d7e416532d15b4b40b753b4b7f7231f))
(br 161
(br 167
(pk 7 23 0x6b824e955f0d63b63655cf25a465cd01c58c52e1087db96e07aeabbd04ac479c6d14331a8b43a292be60dcfbdd6e1f8263753828855796ef482590b2c6d6ef705b464110a1dae1f3916ebe735b072aa82eae5b1871f5c09818e433608f9aef7280d2e45c3059865d82f2516ef4f20584c6e5b10a1c1ffa7bb047e031991e2c5acd6b32aaa5a0b07f3d6f)
(pk 9 28 0x114b22ae3545894530418595ad2aca89f2d1f2afee5b80da70f09834e1eb8785ee84f125608d57c5f370eeca159b4afbe40ecb517188b6e5a3ffd5a40b43c5f7689ef71a81db58733de99ef0f5773e36add167bc70da8b6f10e167bc77b4be3e6087d16c4cf41f53060939fdcde068b3d7967d43a5e1813d2df54730d25d8d28797d692b9c617eecc3c94e614eefa133c8d9d0cfc6903ef3bdcf2ff505d817ee06c31a817c7c23de5fde36baa5f769de2de385eab39be6217383b019558b13f0b34ac71f1ead9a5efae2a1a331a7c7d7eaa91b16495663d3e71f0c61a3dba1c48be73ab90e5f3718bfdce8a456b398323b79841d88d9298c2be52673ca03bef3ebdcf7b731d339af78e060bb68c434d320ba10b3cf57328fa9cbeef358d5ae6fc11a0e72824661fb745b468710acc02ab2d90f57738c5bf18abd32539f7653ef15706c4c5b85b0d686d0faf817cfc9b1bfbbaa87247c30051eae5b3714fbb2d1e46e27bb406035a0fc74598cdc24425bd70fc6136b4eae618e0cc7ca7f314c1db83f73985d28257cd67ff78a7579f94df5950fad85947033702f47d702eac1f6fc1319bd82faa637c76196b5c3fcd97))
(br 166
(br 96
(br 125
(pk 6 25 0xfa98cdf324e8056ed7554252482f85c924767d3c82bbc5b1c5a7590f21fe2653bd5bc3cd9f09e94e93703ce3c21f4fdde77ab84f55dc4d551bc5)
(pk 9 30 0x1345cf7a81d84a6e13a5a976f96b0f963b7acacd10c4a3cc932c8ce5f41e0093e6b5249d4c092e378aa21666f7c4ba2e1ad0e98b87a543707daeb472e9b09a472c9e026976597d0b4deae3966f93d88624f11d94f6e2cb89bcb1d44fa39a69e023e77ca7a5cbb50afc51279e4772899f2d29db9866e27c4fcd82c042865d89f17fd27e8f5716ff0237e28da47157a9a545673020fc509bb9f7d4d87c9b73f16a2e599c666f81ca584be2c8155a8ef964a87645ff9bc5ab53e51b3b8b20772e88698124e95d97e3cb342dc2730d0a97eda1cb39f2ea67a9b5a4a4ba84356d2366681de3637d7e3197008cf9c2e20ad0d0a1eb2e69598ce028865766b8d4d835eba40ed69429f81fbc1134e7f5d683f7b4795ba8a1e3c5a5952de9c35c7122d8a7ab5c4fb3805f12289ffc67532ebb7a9fae416d72ae2703b2096add889f9e4b5bcb76bbda0fcfd84a129fd6396b7972f91d5d9c2eabbb801a7bda0b5384e3690524b5cfadca6ea07620d5cdf18a7b7cf9a2ef25279df6e31668cf91b2958ec07f5762d71b98d810d8d8fd6e6f03b1bc9e359f39))
(pk 9 22 0x3d69e3620120b05b6b753b1b36af96b7209e59cbd718dd556cd77716a0760ab1d9274eec6e3be88ff3f18faa9ef96157d555bc6f2c8de09982ee92fa8fcf8f9a9dbceed2a7561531b93ed77d4704f2a30f7cefaaa3b58374fd7e9772260179bafc1709130a396336d8d283eaba5d045f93cf539d32aa6fc118710cc36b2d0f86e5955ccab7c5082c497a27a9866eb5f51c4139a324dd5cf5a6557040bce6de619bd556086b5c594a6d12b2a61a0a89ddf433edf8d858de1555c8a593d57c8b07645a7be8731c7ceaeb4166af4c55c734c69574718ad167081c92b152ae7c2ce546fc7198be8202f7d691d5753985dcf05be74c633f2391fce5cc5f1f8e6b707f4bcd2154fd573792e08f83e30a33cf23c5beae46ea7059bc790e588481755a206a2a9d67c7d82a23707d1d05a30084b58b4de41c6cab8a780d5415721f7cb19f68d6eca916c2158e256f51c3671bfb627835b73637b7c94546f125a1f995371be8817570f12fb9af56bb0b0f5b255337c7cff1a370266272348e59512312dab8de09cff1804f2a8a0bbe16b2dbc044d83fb6bf491ac04251c8edea2e617d896e1bd))
(br 102
(pk 7 22 0x13c3c843179f1b3e71b0c4aa4f2295f82f6d1c1273b69b7589e8e33d8e297e23feda949d19fc4de8288c9ead0bbb30e6ab8be1bbe94076b44a246366417b9a54f67263b287a41fc78393cf791fc3493dea26968d4f2d3500b2782f33a9ecf738d5cd458f33f0b75f0d236aab05292f3f45a8989683)
(pk 9 28 0x184a35730c3bbb7131058de31066d550d40ba91047c13f20901e3236b6b89948c60dc4f9c0ec6a7314d1776d60d1da668682dfe278bb0543b1ac9a4a77d266ff59cf0c9b2f882722c9dc43b6124d72a74d3addcf2d1088d9eac3bee71e5f434479774d11afbe026bad29cdc370d326f4c78c3376b8363d3048846ef94749c664dc1066194f555b30f6cc3ab30c09fa70b6b3bafd85cd7c8b23555b9e1980e6d825ad18f82d6abcf033bbc345cfc4fcf98fbe89fc604cb72ed181f8fb9ef9aadf76c942dcd1ba48f27d12018703f874fc0d12872fdc4c42a70b2a49dc73bb18355e4431f1b83e6a5b57003ce0f83f06b41f0ce8860cb71f3c5ac5b56677a77c5a0ecc745f26d813e7c3318aaae33d550f81e131cfdec500c5f15f719c0a06daca72ee26150627f8fe53b04d551e46aeecb6db12ee702fddb6d8dfe150519f44339be4c60c332085b0f1c910eaec159b1b2def)))))
(br 155
(br 121
(br 103
(pk 7 21 0x10edb6147314f83f22b322b2ad19f4e4ae7995123c8caa8c84ca6b07f675719587ef25d1d2474d510ae416a2a345988daea87e159b727c2b2ea238da8f125a31b773e373c23e89bf870fdcb5b89e44875f83)
(pk 9 30 0x54879d5860dd697009190d4fe3cc1e8f0cc37412c0d130f3edf86ea2df8e5aaa9fb420f9e61dc84f8dd7ec6d5188e7c7d11239e836e23eae43d84a5517ee342a23e6ff46513a8dab700bd52ec1e3f3464273f6c5a55c0ceaeb5a127df2cf300ade1c410cc0200e183ed56fda309ca843dcb3aa1d8f1cb062d1f6da1c0bb700b2a44d937e15031a88c78c4a543f36a1c151f1d7cff707edc1fca81dc71cb08822e59d5d69d830b1e5cd7b904ce27c7c8b73d87b60fe8cd50d47e031204c4eb910a1d1f4a944d575402abb7e2168c31a23e1fa1c1f75c701a2fbd734e28c411f654a7b72af1dd68fec6c73a08dc0ec424f848f2870139f2e6562cb26549f4791b2d5cbbd66120724eaaf6d442df83e67b6d0e22f92d1e5bf5b99d164fae4a55cfe12aacaadc3e6a0fd45de4f8685516a3479b3d416ec89ec6f945008499f1f841573f792f6e6d61c4dd5d9661213db1ce7957abd45acab965b724ff3c46e211cbe787eb91cb0612c607e3eea0fa9c17848845a0ddd82b1c5feca888db833e1fb47fe630eae76442f53c6483404c35b81cb9443e07479bd7))
(br 166
(br 91
(pk 8 21 0x1b6cecbb9e1aeb37bfc1f8bbe1d16ad761df807eb1f82ab415f50698fd75efa16d77df6fcff07a6634505c05c46e5d2984c6c20eef36c4f63973392e5b5ff8fa13ffda5a1079e45558a81c696eabfa2e7efab7e63778e98c039b65c3aef4a19c55d65bfd73e2de20432d40b9bdfe2100622a7631c426f675ed7f83be8d2b5bf37faef5d908c87497fd4d146d6fb0a2c34612d1db6d1)
(br 113
(pk 4 6 0x37cde5a624ad79b23f)
(pk 9 32 0x1ddac1dbf3106df73e414fc1fa6abb0c12df1c26fe9dd571e482755bb7d869f83a9f55cf7b826498c47c646c196a9b0feb8faa71d85cf6bd577554568deabe8c033787d3f8e5ab716eb8fcf509f881f19db718f3a3ffa598e9298ec5fcd1a19fada1398f46156fff803e696f5eaa299859d759bd44c41c74929b2df12d4bc3903b7aa7faf33bb573df4f15562ca27c58c26feb0c43feb6db83209dcc6b688a89bc12775b9465b379287c0927b1fa32c0ec72dac5b89bde398eaa47df1f7bd16b4ce9af1e4b460f20c234deee7d25be3f3eebc220abde3cfee4a6e7809ed5b96bfc29b971cf1117fb9e412524c7e11bfbd091db31fc5ac7362996a2cf1faf52fc8a597fdba7e4ff7f3a01db67a17b4ee78bfdeedf498e8612efeb1b7c9688776554e9b34c7d78059cef1bdd0e31656643bf92364a339769f8048b26d70a9ea0118d9d692b7d3f4d81de27348a977a8746b2626845901ad743f4029f92b7ffc68ca8919dfe1a9bfaaab1b1077e3392ebca79245ad16f5f6c1a9f8b203077b54467e79cf0101cd8cfee03b72aea37f88462c32d16b6d1c4277922dd59250ac9e4c3518b3ae3173f7e5173d1692d75b37)))
(br 171
(pk 9 36 0x630b2b97edf85fb2c44334db5d67bc7f55a3cb6fc8f81a20edfe118667d440ed2f28b1f6825c65f83a0847fdf37eda92f8e1ce816eb73d6816df1c6161c737a8aad36eab46372365aaecce1c88f539dcb3f84946b2231c1b9c8d80f44161c813487109c897556e7cd10c087edf9842c771cb783a395b6d31cb8b6ac12cea3f461768f55a292abb23cb75fe84fadd57379695de3739726e67ff018b95a01ad65b09882bf1d76bdce0e84e83aacc3e8928b5df23667b31aed2e85ce4a41e7b71b5fea28cbd862246d557316646f5c5f9a3b6a3d26df93e65b5dfe2fe2b9c3a0e7def17ed7e26675af2e117fdde0d699dacb903fa6153974c274a14bacdcf917a5e55e740e1f85be26f2dbee3befb9a2e699cc18ef365b5a463d7a1db09a59d636394bbddbe07d71dfe1dd36f73103bae3833abb7e6e5ac97247690b7f9e297aaf6a619862bc771d9179bc4e09476702b1c3e6f61db94e5b63cbf2361537f078c31f5603db9df9e23b0cbf0b2082b66e852f23f3d368fe758391f5edf966aecd7b2df173573d5077157431f5c23c3f1e449af8cc33755f3fda04d5c37e04495d578e2da7d6e7cd587c62df0e10bdbcf3f)
(pk 9 27 0x6eb90f88bfe402925a37f0d33db5522f0c07886038fc21ff208d6ff33ab5eaa273d713fbf29c6bd1b6312677fb9ca75773d67d6e37208f21f29e1cfcc6de45bac8b970b235f41ab47682e8f09f5b5a37ab0cdf97c3ce13cf507ff0bf1f7339c3ec28f71792efa3c57e5b720935069cc07f5253baddf103514747eb84f9057e12ab8665b8cd7e79cda319f1a6d2478843459dcc2ed7afce780bac01f535e5cf6cbc00aad7e0ea24b97e736fbe2014bc878b2ff03bb4c77228db5d71c976345bdad19dd363503fd6b03f16de04c3bac3f7c9ef1c445fd580e020d5bf467fdb8f12c96e5b15c6a2c87cc6dfce47c33d476f3859971bf197ec3db9f8591627ce1724ea2caee798e4a9c8f57555ae3712fc76e88681b21f7eb3e3c904de0943b7eab8194dcf55cdc27c76d89f094711d3e0fe44ade1d6da6a1647857db47c3ef))))
(br 119
(br 171
(br 157
(pk 7 19 0x4673cd198ea7cf09fd539ef026263c8f9dc919471f8163024385e7b9bf4639e517c18657195db1b59868180f1de3be6e7b9cd3cd1dae7a3baae6b2b967351dcf5597edc1fa382c03ff45349cf9a62736232b9035315c03c0ab1a98923ffc63957e26e7aaa557aa7a5603378b6e3291ac95da6d6623f8d87653730ac72df7e5bf3c3caf8570355cac065fe7c1)
(br 169
(pk 8 24 0xc71c01e438575730467879b654c1225b21caff4fa9f2afbe7da710894ab8e61fe632ab9c1da94e073bc3a2ba3215d28eef1066a3189c80edae38931ad23976c6924dc781db9ef9a539f69122663b72ddd5fe25872aeb347e121d83ce1c8cc9f0da59e0b7e074ed5728c824f8744dfd872df7c42791dee7b0f81b29236e755cef6ed6e772fc5da3c42b4c1439a5cfbd5f33c4ce7de78ae19fe95982eee737abb06097cc1e59edfb79575b550deef2933de269350795cc3ada8e23ada729b4a350737269650d2ddf23a3dfe1aab1e4b5e58d2ea8971fcc4fa396e173bd)
(pk 9 23 0x12c7a2acfb29a7090f367fbd236ab359d53b9a46dc61d1a854d6a2b6bac1da3d56b7024ef7b8ca4e6d18e545be356f23d1b1becc68f09eb123faadcf511edb4e59cd198eaa8ee59fc2d196d6b1ddcc8da8b9d5537807be5bfcc4ce7fdc6bb923e50b1cd395591b05f9be1cc2fde672d2367df50b68c5f84b5b7cc3447db17e0984c21673ea95655fdca162f58103b7561df2d95f3658481985d6e2b734cec19b3aa634d92a9dcfb768ced3ee0957f332cfbebb50b41b7eab15c1d82cceeb358ad6d7aa3c9f297d09871f546de732dac44fbee52982cdfab232caeb317aecb716b78d48cbac35123d63daca762ab8fe55b7e7899e3501da3dac6beb31cac73dc0ed556554dbec27d6747f379cc25cd159d673eadcd1581be956de32c1d9ce391e734e689f4c3476a159de25eb37be8de0ee382747f323936b5bf31e57282bfacaaa816e7822d3ffe91e57ced08d)))
(pk 9 30 0x350b6331ba4b57e4ff0474afc1c0bfe8053aafe1c44e7ad3394813cf6f21c18f79a03b737b997e8f27c59297c46f756d424277cdcdc13e6564ffd46f7c526b7299cdea6d3394d6aaf3d8e3d339b6e613025efd1bc27a9f1bd43309164a7ac6843bd60bfcdedb5540d85b51a076fab99215c251d6e4f969037b6f9479cf847923d37a91f04c20ccb03b5c8577c6135f49be883f8f5b663096132db61381824e41a1c89209dcea21497135f36faa20d131dcbe70e1071fcb0e47eb70a3076a262778e20b9dcb0342c83821cebef5f5d21fa8aaeb95b9cb6085f7aef7ac76f28d9a51685fc70622f75ba8c581635535c8adf5268ef53981d8eb467594b9a7301ef9682cbe28c0bff4988cc5b0be91617e3318bff648178249d31691b4fca11135664a52f975a9d6d5113716286388b8feb4077bf0182f53fd2082ca7eb01cfc9fd3c60aa8bd70794edf05e46df25a8ac94e69360f23cd97616afdbe593ae28c2bf636f917e166fe3db0a1a674204c2f9f9280f0987e96059f04685fabb01defcb57abfc5901dad059ffa243c45d155ef8cee6749cd72777c5565fbd42d260d03a5e5f9ce28ee5))
(br 115
(br 171
(br 167
(pk 9 27 0x25e1f7cc332de30fd4c946256f96f854a4e64be5c599293dbf10d262cffcf6a2271fc3a97076cf96619f9b47398e510d5d8380bfc4576fa1ff7021bfc68b3576b415dc857668e05cb7bf1cd15e15e9f636e2f1ff8d151e76dc9feb50af13cbb0af4a00e0ee61d85613185ced7a60a5cb50e83aed257c42c03ceb1a037feccc6facd64070b5617ff788c4c2e3b56adfa2918eb65637bc7f1588e38c1e8fb35a5cb1b9e13fd1e76b1b3e045785403c6b2b1d8b58a299725e4c0b9691b3fc52b3ca5d827b8bdd601e05c6b21d176099a32bd26342ec565a94abb3fc57d3e746b1e936362ec83ced1ac969a43cc5aaedd64a59a5f9a498afe20ae5f8992f7f8e926cec73e87dcf3a92adcfab77b5cb6194907bacaf0af15c2b89d1894d413827b48ceb4989f145556efa4f3c4138247feb1a12869691bd00be545736b)
(br 125
(pk 6 18 0x74d952f73c8ee6dfbe2e6bfcbe2311edd6d01b33a5f4648f7216d31f17ddc6fc5a5f3e527fc664727a9cee6fd8832dfd)
(br 174
(pk 8 23 0x615fed2cd26c34b8751e5abe58cb7de15e469780c6ebe7cc4763c91b55e212fc9f68c3e2ba6cb609fd2cc6e036393318a9671e67b282cbf847797eca1a9b1d67e82c3aaab58e7c196d862ba39197346a1fbd2e5de7791bd46366619e95e6186e578f0bb1f2aaa62b8df1827418e58e595e06340b0300f59b3c73de49a2ec56f993e2173c572325b0f826227501bd68fe8d463b346c2206fa5fb0cea2ff3cf5adda25e9c5)
(pk 9 25 0x1dc9b539f989b8794d96f54bc3462c3e3f9bf31ca2d8485763f40d45250a81ce6cbf278f3df10175f14e3a5e730c41331b45e9275a623e19b0f223f3054756af509457e1359421d038430235adbbd43a76badee3467af80e27e512e5784f39758753673e78aabc4ed05f07b773dd6c5ee3f1ac4f350ac8a6374dd62bc2b1c34bf7aa7e5f3ac791e68d86527316ac32797f8424d15f0988433dc7362348d9bf8a0358ec6b246f2914f5ddea23069dabe353706e278385514c6e5c9b732cc8cb37691e0863f2dcd43a69057a95a6f5ffdf77824820acfd1c7923f3c1c19eb1effef1ca06c3cca4567b8268fc25704c9049cf098f2f96223f796df37bbfc8d8ed9fd98abe3925ddee8f7faf83313ec7280df305e427cc3305c15c33538851dcf232a65b04c176e3d4fb4a816822bf7e034904cc5bf23bd15a8c7cca101d3ef4132de9879750ae72d950ae56240615bdca03213bc56a301f3cdc05a9ce65f7f94c8cae31faf9857922bd9555d185781995f1ceae7826650b6362b8f9f40583ff15817ee15f550ac84f5f11941be205deeeff981615895b3bdf4e7cf018f96e8e31fa3965783ff37c5ee298f5f2dd1cb7e782c573f1fe3))))
(br 179
(br 121
(pk 8 29 0xfa2e5ed7497e8a9a4891124e90f108da27929e262e84179d0dbfd065bfcb019b9274629c5643f27c4223f63bdc05e8d94ffcb7c7bf089e20bdf5de5a8fb6eec072dd4612f57cb4704c42a7be1e2563fc898b2acf8dd466955a4f845047953cd82791698cc58ee882f0abebda679282645dd9976cf6874b5527d05e35b2d35a04df57e6363f09349e0bd4c9f6347063e0f9697e46c277761993ea7630fc6e2101c2d1c25bf030116e3707cf0ac8f6f420971b0998863b7486652a011081efb8ef9e1f68c3f39e2d6de8bdd1c0350d3c3)
(br 161
(pk 8 19 0x1f5103884b62b01cd08051fdd2659dcbffe07f2936bf8b034af660eeed04c44ae0715a8885551dc426ab07fdf3123a4becaef1089e22c1ff1dd8fd1a31f5a88b8e2b518c10436fbbaaa8b1ba89be09a2c2ef6097ec61f5a83e6336636f9aa9b5117cadf118394be011f2fffc53c7f41077a71c2f067340b45d10ed4996e9bde391da54540200d6b47e628837b805f377855a54dc1f09e185de13c5fe2100f30bacd8d95ed154982bf37492fa2fa8adf35ad)
(pk 9 29 0x6ad5401e78e9e842bf102ddc61a2dbc36f8efee6d456e9f9882c304e9807f92fecf81f5ab1a9b0bda7774e8c381030fb7da3ff7c5ef367f826c377a3a7c77c7f6fc785d94c2639f3c352f27e0cc7d25acc7f0bcd2a2b955098b7bf373f81554c661df60bbc1b46618fa8a841573ca55113535167435f2c6b402e88551f0c7201142446ba6626a8ca71fc5b8047d4d266c92626e3ac82b6046d70e4c0b216fcb72aa3ef985482c65a211ba4d1fca32b054210be78b64c9b97497dcd2928c25860fcac5fe78ffa3f16ff4a8ff378fe5147fe3b16b137edc27b0c56928b0a8226626b4a81bb574aad8e2f9be2a97b6ae3b59137705f7029bdf0bc4d83b9f8c37e8bfe3690f7a9cde2faca3f804e879eeb7cd6ef698d94b7e66bbdeab53a10bc931ceea103328efd2669228fffc1785472fda77618056e5a6958f4ce92d7cc6d0dab54982f3b854f5db7f820c0b3b944f9e1f495bca65408b135c731ff97c36a67e4d117dcd7a91b35ae42f02f9b29daa1177136dae51f9cd3ba2accb42a5f05e63825ba3d2837bfd)))
(br 166
(pk 9 28 0x3a0ac5abd0860a8a5a51d84627b1c58e05e94253a5402edc8f0c1b13423751c2e295ab0f9f16ac31695b9f0fcf639a55874df473f7cabc28165b154c5ac427e0b6c7208ed6e316b040e0865f458af2c9552d731f07cb416c6c16367a0b856c3136e65245f16fb4673f8c5b822bc0bc90591f7cc44c54cbe2b1e4335b8da937d493df70172d01d375a0d8d86db518a36188df37b415951e4f5d80bb147f3a80fe8acaa91398e48416ac48c3a376d9cb4502ec33dcc5ad8da36091ce459108901e4ad8b6c728b0863d21457ddf878b1b60833c60cc8d84149f61ad096fc12796556c50c90fd67c820b0609210195b7e6ff6c0cd365633e1f98a9d4cddc4c7d23a326df589ae905906dcea35a9c17820353a9985c6e460cd6e224933eb63064f3c236316f36797bbd0160c0bbddd6a6dfb9e19f093cba4ea235bc584ebb5b16c55a86216930fd82e7be8af531f2cf8936281d5796ce61d16a8dbf2858494072d5d3d61bf2032dc2cf70cdf8177166eb727c18f228c845b83fa7537ef452b508d6c1f8f8b9078249c352a29636294a03df86673612d39ff)
(pk 8 20 0xf2612aa44b5b66b2912e308a360ee195e7f8acc487b9efa7ad1891665f1f4af47fc61ab7ff3fe6c1879789c4c2bf6c2a72c158dc98a5cc1549bfece8283b1e5a9a30eef9cd26618d016f16f9cd26d6037cf1333aeb5a7a2d0dc6531430fc6573155442768a419c99d73d267336fa704c6692cf098429841cf11e2e04c74e3c4173fc2c5ad661c530fc9fe0702e4f01ddd90586e9455aa4c25697323))))
(br 157
(pk 0 0 0x0)
(br 167
(br 99
(pk 9 25 0xe914cd904de5a032cadb14154e077a5856d6cc79d53501a8cff637b4c2edaa3fb9bcd033c0fd5768fec32d984571c6ee7a9f64fa0bf98ed45b691fe2638b30cb86bd24739378d365e9d2e65c9738d7cc69b0d611ec561ed8ff0ebea8cde459f5d5518312b0876e403c27210569431c518af07916279b8dfe93dbfec1e748ea2ada160328c931d3782904b2611f2262e98120b8b5b472a63aa56351d26377d7bb46413796f1b0b3cf09341beb38217d378c35e8b6844dff358dd839d3d39ec99d73d16e9a7ca0465f2ac1e151760932a0ce5d463773d4c978b5541aae18915b94a884518fdcfbe96f4e6d0e4da08594df13307946e27b2026ae8b9b1b5a54d6a68860906d973f1806f9b4a9898d6a312abd7255d8568a35f0a1b373d160b5c888dcb71b26cd7552afc4c36a904e304f6b418f00f1bd25cabec9eb89a6cbf4e0d6a3ab8898765f31b8a362215bb4aa9d95d18c3577497cb4a4d4af)
(br 166
(pk 8 24 0x1e2125b16c67c2c722bdbf172c4180e4c1a47062bc0667dbfd903e0633108e4ead5cabe8d6803d8205ed9ce8b9ce858c4add2f71f86d15a388c722cb7ed594597dd2de07ea715ec4463973e0b0af2a7fefdb2c416b6ba52e2ca38e5cd73e3fc1e54465b0cf8fbc4e903693fcf143dab215654e43c597880ce446de0e2facc5d8af7486ae4596dbfc1384140b378fb7e9412f733aae2119c7e15858e7f9a43d2e1d3fde589e2b06364f295467bbe5846b51e4620ce7b544fad26f65e94e0f9589743ffc23c1444dd502fdccea8cf4ce0e59c57819eacdb2b42bdee62d95394aa226ea9e83d3)
(pk 8 24 0x975b83a17b9f3c5ee09d5a0acaf1cbdc57122d0929675e85c9577c2eb45a67c0e330f2a4f4572506459483b14c393cdee55ca3d1a284f19f1641dd2519489c383b0af16350ae1451c78af109148987acf833181d984ac1e07b2c44ec72e9455c95c44c4d0e5ff70f12561e279197b8e54d88b28f1ad5c7facdf344324e8e58782a382c4f5b91bd1384c6632bdf5900f309194d46a70c4c178472930a874460ac6c3c73e0caf28c1c2742346c1f6ed3e1e95cb65a9460763c812132bc7bbf0af63b609e251e5aaae49cb83a072eca334ec99b661f31b15e6a15eb4d94fa2c1de9631e22d8f038d495720eecb1c521c9f7a7f9b20e671a9e92e9549b38225caf5f3462af665d9f38cf78a8b748f15a451f2cd467faf91b581f5f036f)))
(br 125
(pk 8 23 0xf977bd44488624b4eea7651bb1b53cb10973c5dd9f199a1067a542b2134b17b13059571cc3836d9f43d391c8f269879534f8c6e467728492a9cc4cc5bf0d2253bb831bf13d946b583484c4a6d661fb29dcb56cf96061fb9aab4717c8c8b72233bf39e6ade0d2f8f8be3486d5f77896af3bd5cb6222fe5406de31c6cb349d0b906334533cf173e775a472f9370e225b378be24e43e7b510d8d928f227e502c2618d980dbd95ee7755fbf1de5f06ca91824bed72f)
(br 174
(pk 8 26 0x4eb08183331376754176f9674cfbb4162b803605fbd67cbf9b0bf9b464074cce8af157c2226bb4cf02e60f5f2afd65b3810ed67566f54ba5fde2bc4e9ae3c6376b07a3617eed1760a983c757d2e1764646cd6d21a7194cbb15f95cd26c5f9b31109e49f37acfa4cbf4b86d532b2220c9b465a37c2e0d77b18581a0f9a0f31591926972bc18c92f8883ce6cc2aec18ac5755e5b3bc2c068d9ae3fda4d97c8d9ded6f938133aff5f8ed1a2bf9c2b9cf06ee378ae6a4d80bf5c5)
(br 188
(pk 9 25 0x77baa77a3857d59b26ee4263e507603b4f884ef9301defcb9ab47f5980edda576d21a4ae1355c4fb9e2b1f80e234d8584f95c0c2b8d55ccf0f98d380ed1595a54d0946311fa9d57d18a76153317ac77fada59916dd955659ca728ccf6fdcf018955caf06b7eeaaadea4bce2ac84e9bcf8140d9bb2368af90270f34bbc95a54089be5bf15e6f035f948bfa7870bf1a2bc4fefcc4cf2968e3c0fc25ea5bb96519e43a76936cb1c1d2bc9b5f83a4677baaab87d193284ad87926c7ef45187ee7a3849f36f2fce4623ab9ede4655d85796e27465b8c58de515ccf6fca5286fcaf3606230135f8ef464274970f0663970b92fb93bc75ee34fa87a26a973c48bf2be1c5b55ca16177b1b0cc066f2ff7f1ebe26c335c8928c2b8e426a717f9e7526de88da29bd4e673c86f07caab82387ea8130faae6f7cd94333ae8ccb66920b77)
(pk 8 20 0x77118af34928a75fb09a51917fbf0cc4a44232bf7a15f24251111af99ce4c255c3ae7a89af831141fe45fab3780e5f0bb1a2367407691a854b3f5146941b1412b51ed3961edfb468865f8625b128c94f25576d0bb03b73cf536392d87f284a24be8f1abdc46e6b9e09465569b456f8e0932c7683a4bd4d1e74d23937859cbe5fe72c23464de1fb7e4f818662fc7439e78722b921cbd55835393588ccbbf27c5755b9f1c124f9dcd22303b7e061611f0e24af033ca0b091e44611a7dcea7b7ef))))))))))
(br 127
(br 161
(br 152
(pk 5 15 0x4581b12dbe957ad5865150e123e51b92d0e52939accf)
(br 172
(pk 7 28 0x439daf533cdd361fb9aea8af3391d745d873aad16fb9fe725b83ada058d03f0baa81f85ad8e97b4541d8077aec1e55921e691760acaa5cb5552d99f048e750589468aeb74b01a03b7febbd3982d3b2d87e965d15c49552d5596d9503bdc041a61c17ba39856fd23b5c362c0bcd2c14bb9a2bc161a8b6f)
(pk 9 25 0x3094d0e5a67654bd6ec17347c76b0419cd7a128fcb8695bea0f9f7040e4b1ce1ffc01cbadcf4b47c25864b2d8854e2c84ef7076777ae7fb5cb4357c0b6f06878ad45a859440bc109f6e4a8b0631f7168df1c04608d512e87e0b5b9e98b2a2473ad13be87d8634f56d00975165b09c3f33a8b9e104e1673cc5af3804c1d2a09f2a7520a9fd4f59703f8462f52753a2d2e41d7155619741b9a62b6bd4eaf7238d23890198a36610347a230e9d383fae2e808a6b5ee5163b0be1c287761493832fc9397784072f01dcc08a11f983d2687981c2e9cf09e2a3b74243dfe0bc3f1768d927b69854854b50ecf1ba7e3fc7dab205c7a8fad40cf546d5537ada5aea846c6fb8cea71084819768adc031f0d2dbe849bd4704531f0d47d730586015b51cf43ef72d13c285ae10d49ba4c1499cc3e373c7d5aeb684f6b2d0567897c260b3deaca8dd4ed74fee943b9c141dc5)))
(br 121
(br 154
(pk 8 26 0x244a05e094b9512c399528426efc6aabd3db4c07cf335a5439f2a5f4b3701883df861bc7019641bbd9b0bef44ffd096fbdd55776a2098173369c5b983f1bd758dccf23f0cdf669952cc74ea2db43a6d888a0e7636f2aeb06dce8303b7b5f6a28e2cc9638aeedd2f92949d949583c0b9425fbe2076017b99ad1add25554794fbc262c8a58bd2e6a98bd458f7e99d7239e299f53c2cfd8da1ee39f9fefb7ac9dee07663ca4b92a767533804330961a2deefb5f55487ef515d)
(pk 8 23 0xfa5fd3e74127a9bd586938b27f82e3682f4651e978134c554e07e6dca29e56293f8729830dbcaae9b9f54dbe0d6110fdb038f2f4e7923d9f92d86517125edc1a084570a1d443f8f32a3c7d4cabd79cc3cf39fee6577cc20e1a7aa3df130fbf592e60f2328f0387f0d684934ea2163d3426798a28c63d72b71cf6296210192f2aa7092981f180d94a227e80db69fc3a7cef938f595851d6ea29dbe92c0ade939664c017fa1cc4b5cf342f75ba282cfba74da3c0e7592a2816b5df511edca9e5f75458de4a4faaae7ce7a7e6ec157221e8f7a0c070e3dd19cff3437b71ea3deee7dd4712c94e355bc6e4f9d497c4c4b37cec378b09e334a18f45a2817472519a6e67e186efa75164a73124eae51f0d169dd30dc0fdbd8cda9))
(br 116
(br 154
(pk 8 28 0x874a717b07ba434cd20f164b57cbed2e46dbe2ec6d4dfdb2c090bd55e066740f4c4bbc47e3d46ded1b47b1ceb0763d583f3aa795da226f6bed578263e6dbd5cc731a439cc97bf1807ea78b9cf597d83f9428b47176251f129dd550f8da0772f273192860fc694277a637321c1a3aaabe0f835ab2a44d9347f191b09c5da4a9c3b7c24425b07e2df586a704abf8de98faa654c76c1be361eabd871d555f90e8e19a76e7b0d1744537703bbb18ddd8bb4933fa9557694c8433fae7b0c8706038e19f9b3181ffd6fedb8edf1471cecf0eeed86f47a83a4d8c95d267bbb470319f4dae5ee6d510dc87eec1605aac8333b86c722278c19cdb0c7e29cf739f643f7715be735b4592fcfc8e471aa797cb52296a9725df399ee77039394fef06e33a22ce5)
(br 112
(pk 8 34 0xf7edea33e7881ceeef3cbff0909d57a9e36ae5274782c1a076128f53ca538b39f3f45c645ea877be6f4de4b08823332e18f5869b0549d1e0b59f4ec9fc5b08163f0cdcf455afa39308dddf552aa93bed950a82c6e41651ce4d1028027ac9413382c3f04d24a5c92196832fcd29fec375f99c0220b1322f6f9d61619f3e5a4bd4f597626917a5ecb8c20e3164bf675dd99c02775b5cfcd59f19cf263938b5df29fe72a53a4e134ca3f37faaf43dcaff9f8833b03f7a4224ffe9f82c6e5f85de53902c1629d5fa14de8505ee777be4b47949d15178629d3a7fcf611cf4db10fc489212f96fb53ff8141cc442373fe7e3949d84a6731bb2b143bd3faa3fe5d247e3c52ebf55db)
(pk 9 23 0x87e77486612310ffeae48275492e6881b0d1eca653930fa9874f21c2ce8c7c57639eb21c0c871f9f9f3108260b346b459776ea8bf44d51a35a05d102c66055f94448e4c32129f570a4e3bba7de05c72891e168e3c83e62b4df9391fbce794fb9783f3be3a4e0641439bb07f95557da5458c4c6767ec47abea2638e633997d47dcc3a7bed16aa9b9721fa5eeec0e5cd1438ddea8b07e94cf75bbd27756936c7a05fa869bba437fb0dc540b4a7fe1e6d9e48b557384b8db68f84729f816c3a7ad03ff3baae78cfbdd554903b39a5d0ecabff3fd0edaa1ba532bf74ca6e70aaaf3d67e3cc799453c2215a87510841ce98e927b8d0cbb7dcf3b8a7f69ec349db0efb653c2678d026a7343f60d183f1e14a633184d1e79620372d30545739cd45f6614b27238eadb61a66a8691f148f95551e4fb4a05fdef93)))
(br 166
(br 108
(pk 9 28 0x635b9566f98a4e7552a4147bbd6d4bdee20b39274f0dc18da63f50b13f1624d4599a1f8cdcd19c78a4c179892816df8f056ba2e89a102f19bfea1bf34be059fe8f15f7d87a9a6d6cab73e79eee262087e4ad182d4d9cf737735361b8302f8ec673a5ac1d86f56232b7558dd882bb38b50b04d73437d1b0d27531ca796e37452dc668bdf0ce6f952df0f346954d55398181bc5df7519d1ec0b9a0dd9f9e6ba9eaecc6a7aaa0bbb86bc30ea677d8319f9eb74f9bef753d2e696b97c3584151e9baa8268263b9de6e35db97c35aef77cc67751986e48986e95cd68c06838213cb706a3220faa9aad1d14b61615ddc8e0c535b7cc66e6a2c788c6ef9785d857db2681b02d6df30d06ad4be3bb1334dc73c8f31d85bd4333aa99dd56e6a2cb65f658c5cd68ce62f768c51671226331d56f4d551885b9a73fa3a926947592fc7ce8fc2e66a2ca2df255262515b298fca7f78f85d6ccdc1734c137392dc16e695d86f8ddcb4be3597351f46453694c28df5a8b3f6656cf8375ae19a34ae7ce62d47e00ff9627e3c5b5504d0be8898b2f0b91fe58ebea824713e6e41554186e777cfbc3770b8137cc1727239cbd)
(br 112
(pk 8 24 0x14c6ee6aaae787e532b9dc128da899c2e51faa70581f9d2fb55ef9574ce05e8aea78f40415fd7e9be55f3c2cc62bb39cf1bb7c3fe8588573de267d313d7339f6f8ef4e3398e0f09dab2fb8d550fce6f40b1f69c838e998c04ff938e97a5902c17ad4a71f9502c0bf61fb6aa29739aaf7d1bc939e2b96add7270bb5c6e927a1cdee57bc626735575969573eb955ea6f5497798f04b503b2d39b2a41198c47554e156e4b13de815cc7ae175137130cc6f86098b35dfe4127c1794f8f39)
(pk 9 27 0x2d477a13d422792c188ec9770bb5c934e02efbd29dcf0999533c50ccc2e235a4cb434d24ad737124f5890557a898cfed9cd938a63e18c327c134db1176e7926f567d1df6317153a4e721ad889188060ec0727479dcd25a33e0a1e5886e1335e4c2a4f82dee30937af98142dcd24cdc73863d6b093b9579acc718831f07851e79e9edfb53c72abc7a3467d95c3476331893b82e654fb3582c2a9700b9e2ed1d2ccadd6544c67d4f0504fbcca87e3132a24129f4549d551ead2cd26c2893cae08ce4f09fcf0651317bb9e1a670b13e93a6c4f4718d5ee7b6e9c0625cbbedb6f4621329e1a977fa896adb7da4d4cf42583c0b9cb9a6db9bbfe91c39a3cb58b9f735d52957aef0dc4beb19dc67c79ab07703b3706e78496af719f49d1eaab46db512d5b8263977c589f11e9ae58b07b2a9b02eac0ba4a2c7553a739e9386416b972a64731516dd5e23b24d2d4e6d75c62e1705a2a49af952af7d5313d2416db05ce7d5a2c48257252076777130cc82c309869532db1f1a2d866e6dcfc7545654ce0768b4961826df53a7ed701a3b5cdc82cd36ccd61819c9f493128fde57)))
(br 180
(pk 6 28 0x6705ef402754db9e8f4e33ea2612c330d2b09f7578033b43904573ec7c8e8a0c7a624f14fb613cd1f6d755ec5a4c6be3ac9dde8b)
(br 176
(br 101
(pk 8 26 0x35884d513e0cea0352df1ac6a3bbb6dbbcefd70dc2d1e03a71ad3fcab4612abcdd86b25f9c195d9951a0393a389fc2d76d80fec9e61bad03b19f7782f18262aa1d57f8d1f4e5aabc2544d6c0fd952799d41633d6a1a6bcfcdf6b3755e6ed75929524ccf9b679471081a3f0c438596aabd4e6556cb51c0dbc377d8d7dda4cc1f6d2d90e534f9ce7e8eef1f3c67373adab747291649e1af7f0c9fad1873fd189fc26f1f)
(pk 9 33 0x61f01bd44f61866376b142ef7a92968fa4e198580f7d84ef6acbfdea0793e73bd2c0f8595c5081f42017841b2c06a487db109de1f5b009d47ff79adbeabd569b73a760d0361a5ee6a6c335c854b4b63e8f12f0f583e0ec55b58d62796a157c83292d81ce782e8f6bd128b079564b4cffb36d2f4e058a6adfed725a9c426b2d805de0f819496c022153e18d64b10a9cb7cefb45cfcef6f96a3fa7f7cba545ae5769799ccf742db4785585ce658d6d74bc5725855ce4f99e73ed987bdeb260589c0b010e70b55968f866138ae0125a9c4216a0c5703b9d1ea7c324fbcd545cfc358fba81d815065adf3a9ad276d81da8a90b3f6cd0278587d560104c424b8405a5d9f3f7d9bb2764bdeabdbc02e76ca805d6684d503b7d9d59e3727c4b6b24e3c5b6ecf505c5ba6d755e241f37d9ee6358eeea27c37ab73dbef515900a4efa165b8d63e01558cc7d6b558552f0d6591724e781c76b90e1322cf24ffeda324e9c425595db60872b8427c7fbc2b87d6ccaa899ac48e7b5a486becb40ed86af01a580b0bc35f6df55b9e81b33aaf0fb7e3))
(pk 8 34 0xc2eeb05b07b3a60feed252f3fda4aed1c76ebadad635efe333a4f31f4237d7f1b3983e185d2f13dddb07b5a1dbeb0f5b71bad96153799e39d8887088ec2391ae4b1b3579dae732f81df7ba44b1ae3c68d6ea4b8076385553a86c980ecc7aedf554142978c076d080ed1b13c63be6699e20976d7557078c2fce6f167ec24a5f7905579aa7504cde06214b8bb3be398e18ce84f8c1340ed1aaa39619bce64781dfeb6bed7ccf0a98d88689ea47da5d1c1b078b22782c0bbbb30d9ac2e2779bed727)))))))
(br 155
(br 121
(pk 8 22 0x3eeaad916431c5830fd1f850e55688dc0e8725a7ccd312322cb59be37f0b641fdce349d4e62eed477e2102b85bcd9abc5f90f02e8f2bb64d65c6eb6cbda072d6fe2e7e4fc8bfa6b5d2e5bf093e62b725a896bad271e394eaff10a1cc7ebb637eb900f42768dcd54da7ee70384b3a41ef17406d6211bbbf0c6b8e164c2c1e2cbfdb55aa9d1d4495de35c7885579bc93b1bbdedd973e48c36bd7)
(br 116
(pk 9 27 0x15e39d66dbac1dfefb0765c34b4e7f4a79f9b7867dc9049c3265b79df434fbb97f99e2a0d4730edcfc5bea07d6a39dca1478681e4e49cbbac1affef07e7dd11ba383f7d473fe8a5dd726493095d3f61ed8d2fa8c8db78c59ffdf942c61076fa2dfefb24cdce6ef43926fba205b9e35298c45b3ae4fa4216ef43b9a73d9033e01bdb003784a102e60f3b82d1b6559dfe077dae594021386692215382c374fd889b8b3391b4bdfe210082d0718e7f418e50712f4d87efcb30bbc5570bedcec3dd7b7d50e78d9e2372722ddecaeca3c0b4fc150da6fb2abcf22f64158f24bb4eafd5a3ffe90f26dfee7d33986bee894ccb0586c75b3e8625feda381d91b4599ef9a6034aa23e8cc7c19f787e19ec62278bfc594bdf694cd8707acbbbf6ce6a207fe1f0fd0e13a2eaa73be94dccf5db5177c932b0e7ed96b)
(br 166
(br 91
(pk 8 24 0xb49361168f80b5d36eb4bb657263a647d11fec4752ba9c9613f42b87cfaa772c32df9e4b6d53dfb6cb64a214fd8482d71bf23237b90e92906da43dbe2b83fcf00911ae0273e7ff124df4c23eee299b36d03fd7c4022abf64f8f83e944f9b831de6eea928d1f5446d6de74b9fb615b43648879bf2d3ba7e36bed9e2c5f9cfc6db24bb81a4e3551912fd3ec0e3a6cc58155a073b988db4cdf232b53da25fa158ff516e7735b3a6949a5f7ca7ae639f926f69dc1c69a2039dded2521ef5eb77c7)
(pk 9 31 0x1f638f8cd779cb6d4ef6a5e15d89b63103b1f57c40ed1ef733a9f1bbcb529b5b7dcf87e3599c72820fc0e54486cb3b6a27996390d334ae42048978dfe2dedb7c1c931ab7713108cf95772e5956f90473bf0ceb72dc7f66337238082da8a0be98993e756fb65f61fbdd5533893be9b2a376fc3e44778ae5b1ccb7fbdded9f8127d09b77c56c5b7529ed94d68b744964737ff5f1555a31b8f8b602d77b86b125aa5e4b335eeb76b87dde2c33f863fcee8f6ca6d6d0084fcd0abe28b479206d93008ae3e62b7109c2ea759f25bed72756d4271282790797ec11c821e13d7664cd6971864e4e49bb8a7fffb1f726b4f5470a92968d142b524d16b37e8cdc345831f63e9f8043495ea24d9d165a92688fc71deb84fa9fa84fb7519daccb16a7dff0acb99adf8ceda8dd2586f891f3f45804270653beb3a4b2d5166b61d9057e84d6fb32cea5bdfcf))
(pk 7 22 0xb75b613bc3e6f7fa4cd65b73cd6a69b512de75bf0973d1933a671d0b39f8649ddf25f112fd4f527dbf633bc1df125a7e32b6e262c339bf8bb688525726e1aedaff8fe7f9866b45b09ff242d3fd716d038d3fe169373d3f3bc6e9287e6a2cd6df658a624cd39d3183e161996f8b9aa735b9ef530c5a4db5fe0cf69456cd605c3e7def019b94d9dbf4973))))
(br 115
(br 171
(br 121
(pk 7 24 0x43bed847bbe6ed4fbf31909d487e78aac3c9c82ca8dcc3f990e3f1760df7c3f711863ce2c9a6ecc39483cc38c6e5ad137c9fe38a2de1c45cf20986cf7df7608efc67ccf539c5eca9d4463703bef18ad0949)
(br 101
(pk 9 27 0x1dd8961c8efdda5006cb60aa4d1dcbbef6fafac09e2eb7dbbb0adda4f9dd265abfcb61bb9bd7188f3b81d8ae9542250386eef153ef7d9e3bdf3777bfd1297cd65be78aa85416f57cdf11587eb77d11c6c41f5378e1dddb9e2b2373763931db955214a5556df316c036a768f7e1477f57d6ef8ae456230ac46733dd2e6c5f73c96eb7da4dead765b464221bba9ac15ef0ae1639c931b10df2be302e41b721c6e62ef3c9263f026632b890ac47f309b157cf19ac82424d847bdf6cf24cd7cf05fb947f75a2936c5ff0e5aa4cd6e3b7a90ff4ef233fc7e7af3df3df8f302bde6277af9cdf2df173c3fc3046572d81749d1e67b0f1e4eae7c3f12c0361bf3c5633cc70df568e6077d7fbec3465f3d9d5ba7e01dadc1d89a6bb73cb929152d5f3bd89a8a5a46178c6fb755262339ae5da777d0392b462bb7fcd)
(pk 9 27 0xe583c7d36a2a738988850e77a7e78b7cb662a221439da577c5de3e68544d22bbddf6a710a3cc4b722c6eb32a4e6b7dbbcc442390756dea556992815ff20a29c4dc3f60dc89f9196eeaee3963316e751f0386622cea6dbec6f9c58951544c6e4f968ae41554dd8843f3423903989dd2c1d1948c59883a8bced250a3b45862fb74fcb4ed75b2ca2aedeaa65616fa24c117782697285ad8c572e64d2c79fa1f896dd4c1677625d5e0981332c748f4a96ca0761a5ae34535a7e9395503b7b40bbfcddae43fef0139b225bd31e4acb7e68a6aa95c58ffef5345517b99ec123298e653e088cbe2bbecaadb8c4afeb7c161f94c3f93a2983de0762120ad8d0857232f897722324a5f6b734a6b60b4fdbeb745bb8df23371205bcdff92996ef2b3b95d8dc2dea5f39a98e4ed734b7159dadf662f512bb342a6231f0fd82fbbf0be1fa9a8ad9ac62965a0fcbe22e6d5473870b6bfea3c4572d5be4aa65a4b9b049bbe241296fc871f45a4f3c1cf7add7222c2c0eb7555cf0fe99bb2e7286f44425cb1581734be7349c3)))
(br 163
(pk 9 31 0x21ee417bd21e4b7dcf8a7adf0a8af140ed24b5ee62d1a3f8dc75f98e433f89ea442ba1eb70b5d081c0ed0e370e82f8a6949f48d5450f9d56ff2c39e6e7a5a2d0bd240ee2bbcd29343925882a44041b8f8af1674d12e698f0b89417fafd01c5be7804c5f79a1b92bddbe870aff41622928b00890b512d44b7b9632d1ab8dff972e99312457d41f0702b103f1f514950803ee0b47fdae8525d2178595da3f8b5be00a5bd2e4240e8feeaadc6f4c05faa9d8622ff2d6d5605f2cd0a8a49ad7316517afd083f30023ee7821ba77c179f3f71be3fd087e01fe787ec30b77ba101f69ebb5055aaf96a673f45f50f0b5faf545b7e010fc6e3de7b05861f2d53e6e5104a54166a8a70dcf9bf4c3f3b5ed02f3d7427687ef730bae4c5f76cfa6ae547afa421e8af7605416f51b39eef1dfcf37455a6192969891b6543f743448ac6eb776ca07693b584a495e00ff5cf61e411e5270e8af8dde0a5a8b0f8dc2a6912a9515f)
(br 167
(pk 8 31 0xfbafb86639055392c428715cb6c308fe5badb68ee7be2927c7a478c7846db2573e92a6fac9a5d6f72b0b08c4814cf81589275a1fec297c68a939296a2d8ac28dcaac5ba5cf1acc638c610dfe5aba77c4624cd08c56e94524e0b9bb01721090fd4c0ab62491f719a6e6d8ac15ff8c2baa815885894310b21e576563711b9e8e3ca843fcacc5d68e43cb616fae7efc9386239d2788764e6f93c10c95d62b31633a63ce90afff3a5374dc972230a2d7aa043930b7d1fca053583b24e1f05637318a3c2a2ca381749dddbe494a50ec36fccd0f969cced055f1fe650a8a5f49cf9df02d477d6c2e939a3ca9dfa9d1c0b6db0a2949086b2b05450cc3442c2f9a9dd20ecdf91968dcb518987265a8cf9ad1c42c6a743f3c2524af)
(br 121
(pk 7 29 0xb7a66edf374256ef05be59da077cc4f127554af88cfe3208854fbf097efedf46372df3cc05c3e79e04295254549f3d4d36c62b17e1c37ff0dfd467d1fbe1556f95a9d953110effdcfa7d4bd26b57a98617986a4dd986d615bd1b817e5443b66194c1c1d89305e7badee67ae446b43f21c8243fd2d10c70949)
(pk 9 25 0x30a4caab5b0c15277ccb949e9ef2798617855bf53bd30dcc95162dc707e5633e53842b6570ae419b1e8ae4b0e656991fc8f1595ca1126fc56930b14ca9554bf4fa152369368d2729611b910caafa3d8416936748f2ec6b9386a28949e2fa7e17926822d6a119f22b3debbcc52c2b1e2facbdaf962be851deea661df2d051f182a735b464a8e35a5fd49458acfa0e7fbc09f536ff0867d7724c545083b2d47b4ee62142a541e3be674dc8f5077ba4e26973fe2951c0917a74a8a88bd2f526fe2934fc3663b0c79ef9be59cf7aecf7077fcbc5a84969bf6e561663189696adf03b49b5d89e78122a4db649ac1eab2d5919f16a6e334b62a3ead851a4170c5b0af780ec35089f39ab7bf7b94df99a6786f15ed0df0d16118e1dc1c7c68c2d551dd2e4e03b7ce1c9815b89ff48a1f49e99878249caab88c59e1512304554c2810d161f5b87776a6c0ef69ba1c50a2cf56e178eef2a961df059e60b285ef29837150991b29e507dc0955226267a1dbe0762129c57d25ad23)))))
(br 163
(br 103
(br 203
(pk 8 26 0xcc4b9636177a4e07d93659cf5d93aaf49e603e3b47f0199f49b912b38fcc7eeb7017a52949c5d99a46cb511017c606629663017d5820fe9812360725e5e90c767bb3656a885a5ac9988a85546296aedd356d0816677aa1e554eade094a7642ae44c87a5c16ac03d82e9659440bead747684bc9ac2b745ec829740b448796a3a14b2d517491bcbfe057d4272596adcf4ce9eb381de2035906f7c605dfe939bb7768b09cbbb25a43cf158ed9d35da89498c1c14ff155f)
(br 60
(pk 8 21 0x1b38fd4d9eec6ff760b3aa202e4e02e5db38c789daa7b66dbbb634bb9af4d5017b2ea25f59868ad463a68d9de25b3b8c7bee93a8b0487a5318af05e9fd276db05447fd35a85365482975c17fb6d567ad915e19bbb630915e283e7b96ea3fe621d3d52cc2b51664c8d9d2a455e0f07298d14677ae5735c7633ee73292c142ab7457a377dd8f76c31ab1174a2a9f0462deb606b0f9315e7fd117fd50295c0ccf6c92a2996ba63db8a67d35d22f543f10b7e5106514a37f161ca23eb737e06b51ea580bf197ee75f24ef5ca25ec955c132a96b)
(pk 8 26 0x5a926964995c954c93db3794c7e15d7c0b742d762aaf4965fb5893d925359e3822d6887508b7e2d055a15106314b25c2578ae8760adcd2b5655b9e6f673bc44e44a9d8851472242ec75db5d196acba788bbcd0519f1139a24c4deb6439eed088b2b59857d0f3a41fb4260f5f19e1d72b717f047caa91b3796a5b21d2c75db55e1f776392eb07d4d924e96c1061f82a4a4dde5b6555ec9ab97cd9d37e312dde5707fdd8e4634ceec579d8c689b3145f5d14d884aaf11292d4cf19f37aaa39dba72281bd5ee9d99a2bc8daaf148533cdb14cf62c3928843fbf15ccb03e164c4ef6c578887c95bccb4e15c8ade22054bdd9b60736dad7403aa9ea580bea9da1cd6397387cd097d578259)))
(br 95
(br 82
(pk 6 22 0x33e2cecd66694b18be4482a62db389794c10645abdbf2aa2db04a5ed1e42a12cf03370dc0c16c1626096c280e1c535bdb188c5b7d545bdc572081ae84b0657857d1)
(pk 9 35 0x148fb19479deaa6eecf16fb0b7ea28792c065710c539f0c67e68028d91644d2f86fa1e175605b7887e36258a76d8d97de8de2906ea816f442872095e0f8b2c24506df55937d273bb67b0dac7178165ed8aca359776c6db0b1c9ea9b7c14df46d6a2bff878b08191b15e7b1594722ba99bdbf83c0af5ac687b6c967a87378579b8f57f265163329ad1b0564dfe944a165ac93c345986d56d91b5d1ac3753821bc91fe5a2173fbe78a9a7e3c816572d5ce19e16c31e4578a8b3797d6db261878ad709bd0e1f97dd263a6ab1bdd2f40a5a5aba4be559df0dc489694c36fb5803a17152ecf0561e5adf5ab1b27d578969ff8153d1bd7ec64a57c98e463252d15cf10fc2d164f8295a878b5c64fa2cbe0ddda4c7c45926f0246ffc2aea96ae80c9fc107d8849d55749f7762b87cde33e124b6097d6c15258c68a879bbdcd633c44d8d948b56a2df7829563f10f03c13dcad93643e0fa2b3a99cfb3cf115cde05baa39f53ab75526ca65adb6c3f3c5e926ea0fa28e4572da9bfcde022d62c7bcd0ddd509d1fd4cf4d527ccb060dc54b68b7cd74ffe904ebe1055508bd498584a98cf9ee9f1e40bed313795e6fd852895ed6bc1e738af7f97526a745a1))
(pk 9 26 0x1167cdf37aec545705742932937a1c0db531a512b1735e94dd455e1749e2b92e5da6ffa819bcdf60babb2f8858c5945705778881a4ceaf57340224ca01734ed7cdaa5380af42d4cb2559ef38cf0319e5915cde213766dad9c4c28cfef8a651a7fe88459e6a6a261098b2bc6d4aba66a8cf35b72d2e712ed2d610f7262606b02eecf16fb0bd4ead3f31bed344a2e735edae8154c020ddb74d74635d622eb546aa9894594df1060f7e6f8aadac02952636dacaf2acf9b6c2743bd3aba49672cd51b5f2cc4d8201754578598cbb94a41bae42dee0301305aa554af3d6986e6a83b0d2ba49af555e212905126edb0496c45d007ab0e2a6d9747ab085c529e4c14a46b4a15fb21adabcd02db25dab29f78d90b3888494c6d6f994b136db2ff5bb9ae92eadf39ee2dd58afa395)))
(br 157
(pk 0 0 0x0)
(br 167
(br 103
(br 160
(pk 6 22 0xa4ac075ab564210ed5affa3a9d8bdc0bc2dd2ff40d89ec794490b523cbc405e51f83952571256ae66b32994683fba4e726338b6ba67c555842bd39cc1e28565782a8bce870af6f)
(br 154
(pk 7 28 0x5a91f948d94875148f5d252369710943ee33eca2e9db14a41c5deb2288c9e25fdd9a3641e5e2d5cc2d41c2f03f17fcf687dfe66c591e8bd20382fdf893912e92a3baca514af0ba2193a7992724edd8b58a62653ce23c899a4793b88c4db2cac4aa876f76e9973fc6bad272907f9ce6cb8cff5f)
(br 166
(pk 9 21 0x8f126e113dd22b9d23e0a82bc2a8fe44c2b6719fdc9e611a3c62269200fc6d2f6c9fe610bd26976c8cf8171888ad49d152e5ed92e8b25a868e483dd26fdb3d66689e1cb3a5c0be29c427d313b9d02457d54ce5d017858f8ae4b029181baa73319a7a493b7e2b8bab667e2c1a67548f78b6911af81487995ce8ae7b8f1aabaa3c96dab22b88473848e058ad8837aaaa8af05e67a605e8f0605baaa60bc46390ac36fbba5fe8ab50e418f8a54ce97b98f17f9848b224a563c42f53894e4dfeac8958c170f04b9914ae0d8e21c4d23cc3e4e933994a5c958f6405b105e5d33a578842531d803c578aeb6a2f1b2e56c4abee93985ab1108c73a9395b130af0353a380faa4b15cb66cb3a5e5548f9a4780f7e677fc0a249633ad8f1624bb9bdcf7118b79d1cae8ae67c1f1c8ae2b0afa3b16bee4a731432f089bb3cf07)
(pk 8 21 0x1e2730e9c5e4ac1e6331ad7645aa5e124e83c578b56686ce115f8ffc2bdc44f1758e2801eb5452d86a4ec3cdd81c94ed5081d76b54b807a4e4afaca9c9344f450a19dd9c26125c61531a84c2c4c615d34853889e038f1d9938b6ddb9cc34763c4592589ee75ae361863caf16bb2a749d93567cdfb1807ba40bb0f4bca1073767309d2505522d527292513cc593501b7f82868568aea817284e60ea73764693))))
(pk 8 29 0xbb1e156fb9f3a1bfe2b73d6e1acac49fe6e22dcd314d75726eccdce84d1a417bb05be769c4948829179418bc617cd725697be587e873adb4c48c99d216d4c2e2ab17ed1f35c95fc46e161550b2bdb22c06a13353645615d6d4b70895dc867e1c4b2132bb6613709e148f6ec5c95b54776960b359289634e20a27b1308ad0e6273ecade9835b726458298a6d48d5a70b5c2de5784f6c9aeac12e61094c422bc44df84a6c40da0f0c9c075792cabdad720dbaeca74e15f6e3875c22bcc6693b6e45b555cf3345784ea4c3b7083fa5e934d6ba7f82e6150857a502cd717a403938481723ae8dd2602ee219fdb39))
(br 169
(pk 8 27 0x4e4a0ce293b07968f2212b04d164b02eca80c3ece27de9bb046dc967737b043eb6674b72b0f885d52965032e568a1c13069c075b06d25232732ed2d8845ac1f9d90fbf16d9d31a5b04dd80360bc946f1e62da84d6773987e674dea71cb7e1f7543f25632db396f7845de034b53b7e57918bcf026b675742b49c8c2b23215a58bab6e7c872ebbb0e9289c65a4d1299cba2bfbc4b522304e6ed943a77176a76b319198b0f442d206eed162b9dc3ab42b110fb7e5b2e8a8de6506524b35e0fa8692e9962ead01c1959dd4e0e996960392d848d9deb48c438eb889617812757b95b7e1f3b84e23c10241d60dc919039ee962bcf432cd26b2771e697c660f4a23622555442caa9d820662ff236d6ed)
(br 154
(pk 7 19 0x1bb39e01e9725d1eed38bbcc48dc57fa4cb54ba3c5794bac77e7dfc3824f7d4eef467765d9ddb29747e38a28ed43f783488752c32a445ab3d2c3e2ee2c0b2d9b53bfe6aa1fc10f4e2067734b287fbf1121)
(br 166
(pk 8 22 0x3ac078f7f821a5d960bc65f3457837d4f51fb7f8cee74278125c98779771e9785dc9ad12cc4943ab697e2d8f12f0e74c6ff03b097f036030b6ce9765f876dcba2df509539dca168d956ff1b14e06a26393b9761510b7e47b1675499512c887c0e5d1e38c2b8b755fe7300be74a12d8ac3e5d30e312c55d516a7eda1761596e74c6c43e15837faacba77a84e6cb1192598927a1388fc5a42dfb49858d874bf60f6fca1478bb5a9de112846863c0bef0ad2d579d0bbc61fc1)
(br 178
(pk 8 29 0x4b0bb31a58d318af0af558751fd6d5a832cf1c6b68e56a02c6b11177a5a4c2eda41ae7d096d0c0807b0b9de4be708fe862c0f9a1965dad0af2d43786db54cc2e8feff2b55bac5a469331e8c2d475d9427729e682d9b2b3b9a4e2f4b85dc9658f1ef3992701fed1a4e201e33cc52dde5d6fc1c2b778b54b1f9df6d32d4c94bf559e20866f05e2ef184e7324c6a06c8dbbb24f1b2af093168c8dbbb0f304d4cba6f0fb7eb53bc930763f196a5fa5eb465ad8074b253387f364bccb7716bdc8cef0fb2a773996c0fcd34bb4c6c44d47f7f94a3dcd25a4c945a918175649dcdcf8260855ce6715e2163606388937056a007ad52c5d9bf2d64e5d7788b139477de221f2eb4813aead10796a49a0f9d)
(pk 8 22 0x11c10ac2cda8481d360bccb5b4598edc737a07c465bdbb02c4e7fbd1a41c5b5788e74877767a1ffcc12eecf4b67363670de348cba4382caf6170d734334ec72226f09d1605e74c4c0fcacaf13b112b4993f6e733765b10f9dc11e2465ddf8f549d540e6783676eed720395cac72c6138cf9ccee25145553e7cc68af2d8706919955133b9cd6c5d8e6452c0733a25c3a4db54582f27d72e7c4b5b12cae60d3183d2eaf0dda1c9fce8ae230d63b711121f968f5c6073181e98874fe74df89cdfb78dd8ad4c49d573c2f0b1da09870fdccbbed))))))))))))))
(br 140
(br 127
(br 174
(br 136
(pk 9 26 0x22978b06c101c704d208850e45ad82645ebc2143b04c482d2a2bcfa0daf9210f312d97e876f471b88483a33ea482e01c58cc7d53164ee0ab7073b22dd46f1196de92434776fc381a0d10dea5d6e7cd0e92de21c67ccc7dc5b39b462145daf04c6ea622aa8664ae97dab1dc978ce7364a08ac9296c97e8fa4fb1724ef90e270898917d8135f4ca474c783346de97ab887973d16ead6efa2ddea8b83ca544ab220fba3dbe1de93a40c3a972c9eeee01db91eadef4cb76555826ff7b81a523be874eeab8e60c94a4de038bc63e23e999d561f37826199eaaef711a8b3cc8fb710b47860d7d0341c5917ae4ee01ff8af3b97f2510d170441cb8a70eaba4ad98fdc6287b708c9f7a5be18c6ac7ccbbdcbf019ccb511651af50e9296cee3f841bd56c65b9b7a8134af34234226a91ed1b1e0fe65139f51673977f9b64bcb63586df09c5439cbd0f1efbeee4bc97cdd1eb)
(br 121
(pk 8 21 0xc37d0661d2b7f0dc90465c34dfe309b47c613190dfebf02e4bb9b85a14930e954432094bd48fbfed089ffa55bfd25349f9645a4984668bc90d0f6e3422ff4abe6f41f059f9bd1b4871bdb921c5984664bb1c6486627ab729eb71f351bf2ea2353d0b27a6959321bdddd2963eb0623f4df4faa5409af41f45e3779f20cd9218ef1a92c38d360c98d28740c89cc7ee6ff74df8b8e9a32f3da2a61e25c34f04a19c23755c365c48619eb26d8d57a62dc19df47662373d634501a0a4e9bf98f)
(pk 8 28 0x11fbec6cd4798d9d5739b6ccf77a4efa207e38a45f0887a3e8984da04295577aa3fbe8177b42790e5e4787f1cfe5dd13031eef64d7d49c0bfa5eaf6b6df22a4bc9432f4730a8d7b9f1a790372e1252869bc82ee8543ef7ac978680ded0c08ce370bdce68869224367df3d40d10c93c62a61ab23f59862e61973acc2ce1fc4d83ece3467df73e1d7bae51749e906ba4196da5e2caaa0d03c2153dfe496929775ff986166e54d5697bad366e18db9bf241fc345f8cd90cb24a5b8f83709cc6383cf98dc44c4de90e6dee51f35fb0875b693bbd1707f3eb0aae41379b55555ba5446847c2cb3945e987dc8c0de9516d84e777b83fa9b7ddd7b4158a8b987ad4f35)))
(br 154
(pk 9 29 0x970ceefa2bc1a3c0eda9cb6d8dccf4c06cf60b469b11aaf09fc6252365443335e80c8447887ef12a718e8d299e4f8948f07f3218497a0c8ba64408ff8684e4f99dc4c6d11804ee4ce234bf61d2c4aef30c0e9b7473b0c0d288d4d4f23fe5ee0f643738da9419650e9cb68d8245f24b9971ea5a08cd6188905d6f9374f6837fcc89b7a4aa2688666a5c4526aa30d9aa79a8524bfc88e077cd6d64df91112c3d864a0db63549da31ee525c4586b530cc34a823d21554c36ea2199a4a98756486b620895f2fa7731c6198464ea78df93d9f08a9c94f4793bcc8d4ee866cbefba13afa45ac983f91765bd43a9391df34a635f23b9e50579e4f5a551c440d4baad8988a391dcfe548b790c418e33e19baf0cc64a52c353ccadd7f83018f995e5b3d413119f3ba1c45f2fa7ca7c97a929e0894bf438664bf3be43af737f1be92b1e335272df18d5321d3dfac4620882bf618d503c1923d28e623f68472181341bfcb6fa34df05e7347110307f618745783297a917dd74f6791c45f4eadb32c863ca888c0ccb4f8b1f)
(br 160
(pk 9 27 0x25c1d8d2be52f6fae525b5328ca3a97d41940f11c1d03e64995265129ac51be669ccc487fca8bbc34a411bf9a9c1311e7c734389e1b955810e504a705c83c771b588c58da0799ea207c6c34a77aaf5559587c4cca53a5237a05ff999eeb29d8bd1e89c1b32f7458d47cde99e73759a13551636a66e5bc37a64ce52415b9c85e65979b19589b8f54b20b0d16352bc61bfec76c510d145a949a8a54261f78f488a72a06d8c3cc1d67a5064314abf02ef6907bac334c107994a56263770cd678958949cd10cf222b3cb28ede21e8741f971304c9512ff462727a09a886ab4589721bbf09d65229c26281e6552a5b94a8fc96e6d2288c1358d9e3790474f745b98e7654bedc6a297c989b1b0e89563a41328ebb39a51297e67b9c4fb0f08a417207a362d728a548b6f5596c83f23415e15e67b46a7b72275c755b0cf590ce6233bcb8f92e02694f503cf53c99359e412afe41b64d1d5677539b5254ce1b5ee51f0910921e1921c92dd3)
(br 164
(pk 8 23 0x4ae084af492c81fbe2bdd60cc712a0702e8b7d5b907897ce7a8f4f44ed55874e9c12548ef4759e9078d6084f363d73a5b785fb190c2859a8f370dc7492adee7c3121f49ec5010cf6392d8637121cb0f334af1ea8854a103c6b7a43778322bcbf279d24612ca155d2740f13f0f2d448994a99ec9a66933a312a538461ef8af68d574c8c294c32be39874c6fc12dd04e661231f1324bc34f)
(br 204
(pk 0 0 0x0)
(br 182
(pk 6 20 0x61ef5c6509889e948eb503f8303dd7940360e537207b99952d444a93df25e4e49f08df1f8aaaa1df28f)
(br 180
(pk 7 21 0x1dd45c0eef0e86a5e5c358b16fc3c6f922afc6d6c37f13064a8861dc63e5887f09ee993e524b988bc7250950341758c7e41fd32b6b9faa8f3286e124e486137d25496173a640cc7047ac22be1c47fcd140f45)
(br 87
(pk 7 18 0x6629c53dbefb18f83ec119bbe9524abc598263f47cdbad98cd5e529cc4483f86668cc90d889504dd1ebbfe58780d7e0fa7c0624427ce18198fc529f57188b57c837cd87885574cb0d5703e3a3c90d7206f6aac131f0e03e7)
(pk 9 25 0x1173d4999c3a9955444721137e5c6fc68a0c8f2184708591a22819eefe1925be09be6aaaaf040956f5b4458639dd827aab61b9819475c8952098b7422db93e6eefad8f9074192fc8d98ef8dff97ce5c36e0c75b40e86fca4e81e2bd4f2fa2eebf7066bd4cb977b40ba4c83dd21a81ec3bee84bea7b737c8772e46dd08ce3a36916e6c116628ce065b0eb0435d643f18f89399c0d82fade19826aa89513c190338e448edd75584b63db7c3c064f505542a7a5c12bbea78fafe30b3f29784a93c1fcf993837df53d2fd63d526576c3f1bad967bcc81d170cd49dbe9b16419375c4e3826c1c26f9d382342313d82e694077089e411b40e1a95dd2fc8b9cde8668a6e8329624a560ae58cb53046872ebf9a4bd6f0af90d5761a519f451e9184ae0b2bdac72706815921af444d207c7846e60d257e40d105292aca6e82f15fee0691d8295ead59033bb9c17b7d8ec516f5ba4d32d3d8401c945aaccd37586394a2544a23de8d05ef70463c79255bc4b843d8763375f516c32bc1e41bd729969f8d8a22559418ccaba4e13ef)))))))))
(br 119
(br 151
(pk 8 23 0x1255ec08f5cf9ccef57634939b0b7ea48f1aafc6fcd72a1aa951afe61c443504a84d5e3cce7a22df90bbe5049f146239463523e8e9f5d2beeb30fa7925b2cf4aa214ffa85f08d64742ef89046ea7fcb0418523d8f0647d5d5788c50abe97cc390e476c42e7ddfa2a4885822092aa251352fda30a01e16fcd61cc76088445146a5fb6dbe733123a0b741ab6442f1503d84353955ca54e6f927db70ecab63489e6fa95b54450a4e0a8a27a528f58971955334caa4d25aa8a1706a39a775ed8f48bbea7b9914730dc65458d82db0efc835c654612bacd58d1544e7570d435522788a9eeb7ca2b1c7b788fb68a5b3497ceea7bdc415384c9110d764ab6ddb4ffaa91dbc0c6f0bfabdf7a0df56a487fa7247894d688de8f82470a57)
(br 146
(br 193
(pk 6 19 0x17db9476df297bbe8a4a37a8dfd0a8edbe0abee71a0d1d14ff81c8b254ec6e4116fcc3abef90563233d58d05e5b038aa2a8b9f)
(pk 9 37 0xe620f1513c9f53b9f29055109316d4ce036a94f2d51374a5ea2799daccb06b79e84a8cb926f611ca9e2bce80ef913ccf338e4c44a9ac5b57090315bd4cb53f64abb7453b8de958c34de52f964d7a9e834950a90f06a0f58bc12b859e090a675a153835810bf06d67f9ac1cb6f38ef07145184c6f6feac8724833bd5cab895620d0cde75ed4732cd6a29256e7fe87a51b0a9e671c9dc1a4abec380fce5be75b506adfe6df554327780d4ffaab9e81df36fa2aaf29bf29dbd5532dbe63b61f5571db70e6f655f33d55515cedf3e83ad94f0d8b39c674cb0ebfe481d1df35bb7c63c6dbf296f895236679ac15ce98ec86a57b4d201b48955bbda0c9eb9c270a028b2ef138405251b167d7cc01b2bb55895077091dbcfbcf9f4acf4777e9e41a3cc8ee631ec98e4a52ae66a605fea7ef8d253d9e2c4ec68361c5568876fb656b2ae75b5f00abef4037a03159302a6df0e99c2a279b0cc0672d18f4498588f6af9c5f8e3d5a476f1bdbecac25a1d0a8ac6fee3192b16e7c67b9c576e5baaf3d27c192f98fd14c50dfcf24f6b9cf54c5fb9d29881d944f18e145ab8de495ab60d491b4f56e52c25b4719))
(br 136
(pk 9 28 0x68553b554dd24809af999a357dd6ab2b0953ad0a94b0b292b651fceeeb5585abec42cb2838825a6affab936abe90825a7753add10cd9ab21d884917c72b91e28abfcc6adb15c24179c04d5e38d656ca15f789e55fcba5b68ae7225135b96957d9239c826bfdb7b5249f252c26e9ac1d3ac82921d1ab443ad2b834b7bc5f8b1c92d973eb7453bed5ceb6248a8abaffcd4df2e6ba62e12f3a4b294be4cb675b52d7cc5f739bbaaf7749367cc73ce8eea8269228eac44691d6cc5b62aca4b584ee690dd6d7dd57495de83a921b445aef3ac57539d294d9ff20f055368e5609a684cd1a09db21e7341257ce671ce5731098241457d182153b74c6acd98a338dab679a153173c9a268ce9e707125cfa2b6bd2156c95657318b8310a35572d99c1368c87a2eab456d8a35b97e88e2b412395cc50efab70303824a44d4f398f282b1ae71d0748a88b6282bb9b417f9e848d257030dfa5f435b745438a4b688820ac28afbcf24fa73b4a391b45c6a5f6fb29cf8e9cf4514571912be51e4654c83cc43ad1b9c39d3e66835559567c95a32326e947368bbfc2415b6f7515b96c13458b)
(br 109
(pk 5 18 0x77a36a60d5f0e96d696dbdce877c5b6e0efca28bf8b82e57f86da26e99ee7)
(br 166
(pk 7 26 0x1170d558e8def63beb2690f5baaa37e3a55d68d91d4ac2be473dc64258efa0a5b2d6332514f92d55557a78a318a4a2bd377da7a6c1d92139cc879078add229e1b1d4649a8fe065575f29ed9f894f1283e13e93cef6c8531ba56e2788a4d82de61252d0764cc4ce7170aeaa0e9575aef7cfcc07a62531ad13df2ef7a490ee3245e283)
(pk 9 31 0xef0d71721f9c1ba3b3ab6baaf532f7d7c145b848bc516ff83517151a7bdcfa88e26964bd5b80f4f05a8b83313e95c957c7cc92a7a4dce46c57f5a36933ce732da333dbe973a1644feb7e8863733adf3a4133d566bf93bce706a72f8d0f7fd078f9ff0a1057e6a2d938a7c760829893cef17dcea26789e0d276f0f7bcbf147a9ac7234cb5b5be412da531753c67b7dde55d83cebe608526e28911c24729b1a57fbc4a8d8efbe3537de9f3fe6fd583937d62290587a07c75b435fe0eb7294973bd48f56da825bf1ec0f15ca5febe0902eb623bd3717c959c6917cf7e86f5f4153074ae5b55ad00dab24b1cb5cf17ef30f1a432eebac35feab0195a99041b41a381d4d17558f52507bc8f5a8becf68c8868e26ae04fd098caf7c9c1719bf03bfc8f9b04e08289fea806ff443fab45b5624b7e0c57755ce775576a77a3d879f52b7d14a57c390998797ea21af933dce4ad1948268aeb55557f3346c517c3b20821ac8cbea4c3cd96a2a57b56d2ae3897e59e58cfbaa33dce7263450d6111e96489454f2c13c71ac5c691cd17b8c9cf91fc4ea2f99dd15f4eab104c92ddb))))))
(br 151
(br 103
(br 114
(pk 6 20 0x966752ab33f6cab3524a1c321ac0f11824cf841f6139c4cd8275f049366b1414391ac4c7818934e4f9ac0cc4564cef704afc71b672299b7a04b190347926911d106d3c33)
(pk 9 25 0x1b616b9506f3e559164ed94693995c2ab845ad4f3464f84cf7c139f497397d4f4eca33aa07b6a96df866cf513e60931aaea51467e12fc51c9258cf35876ac9be3c35a9096da1d8917280942e674547559977f4c6a5b2390bb7851b625b22542609cd51e969737565f637b81352b5712e4897444ba79b784887141cd8114c3b6d255773e298aa742e55c7085c9675b0252a43d5aeb2db73e6de54875599c85d85958f06b7517461ab3453a5e521d4e52127acaa3cc1ab89573e4468e1c84c20ee56d9fe6a61e4b8f30fe2623539f2cd90c221ac38549358e4a84b1925b1aae6702a170d6e4be22a781aa113d2773ec8cf13a47ca45294865f40f051153d2712f2a9504eefc358f11b78d911872fa4b18494b12b0e13bb6a7be49394cd47a8c7cec869a4d6a791cc728fa524a3c6cafb296a47c95261f4f04d11cf8c8f94a46b655d22bd0f24726692719f908e08cf5388a3d03c590a0e82992a7bad03dd2e7f909533e09c3c62950b8246896cfb050eabe110b98b783ad947a8b06283))
(br 87
(pk 9 32 0xc141610af52c313d9556650fa4e4dd5ada2551a3ded3994bdd846d8e1aef6401b254788c9f399bff7618a067b910578713c14c59649ce2b81bcfbe15e2e730d7091f148ff686b8222066e39cae5b43bdc4452417a77039465fb28a70a430269dd568ef696d723fb66107f2868ae8a731283a795615d1d862cae4bf494860d1fdb47f24b7fed24db5b2618336f054f0502b4a3fe41eaad1f6c331f34b6521987850907d6c87926cc555c0d4f47e304f8fe0a8af693e520622c6f9a2291292d188ce6939cb7c917b6572ff118704d6d39d8a8b6d820990d1d4f0694ad8232c9e93e5196d047b9463863dab24b747cb1955f3b0455b113e6d8e6091618a4976c4147a7859a23e23fe5ed348d41db69b34f3db444a461129c11eefcaed628c1a54b9d9e0a0ce8da5407c19c6775f9a5451413a150441612781f8eb909d85246e5251b7ff20535949cc277b5154f558dd550940f6fca3493dca650f9ac19bf28c2703be585f3118f5041fab5c8483e0cf204d2194e0cee6e989468eb90ea9e9f1570e9253f2ada17)
(br 146
(pk 7 26 0x2ad1c82d951254e60e4c76e9cbf71309e621503c5ca9f6dea4331af818a5aca321df38f1acdc191ee1104af0dfb66b613d064252c25208b2cf0648d96a3913d16ae6f9bd6c519881e5)
(pk 9 34 0x889baaee928963c754ae519d5a37f94ab0d571084a226620606ad291d9a68c022c96a7a9b15d1c251edea40d4beb5128a1c4a978427903ccd7379c2bf5a8a084fca13fe40d6fc6095bdce41eeb614790fd53899b9d7443b4afed350aedd027503cd5052f637cc511715ccb1113d2be40c0a54dbfc95002a5f27cba46a8b84a93dce3a90c355fa4e295197303dbc3504125425bd29dd86aaa436349d891749dce5190f5b4822db1d58af7aeb3fd6d74a38af28fba2292a357594d104a9469396b46218242137defc8af28fda2fc53f2cd32b9443a596d8690cc70ed8172ffe5a1c1923693b18526a7acf087e49bea848af0d63905b2eb1be3da30d4dc52db5b2f8886b218a68b2b08dbf9b46ca777558413624389551996ae7213c256f00239254b65704aa56212a342b92d0f846f51b2a4fb68f7329ca33d06033fe93800a92b8961d45d2b29464e5111bb5973e90a4aeca93b1b12a81e29352783368f49cc4b1c96d91a5131af5857e70c46a870ae6e96f96549c4aa6eacab3daf7187aa594c60d8fff060952bbad272db199a5a99e90f6cc6a36b3a585ed657f8185))))
(br 155
(br 103
(br 164
(pk 5 16 0xae8f4e9651885577f99a57a50646981e1cd30af8a45ad0f89e6f)
(br 146
(pk 7 28 0x87aae723cb6745957875b8efd2a8f926b113bc4769f315a1e56aeb7389ea7038488b4bd6a88328f2844f0133758d6aaea70133cc8607ef4a374b28a06727e17a855fe07060cb1fc8a3fe6747742b90a8c2f98fd93e6282589cd03a506c5aae9861b02b433031f3081a5e8a2781dd0be729852cc6f9656f)
(pk 9 34 0x3aa17d84b5ef1997e5cfc88baf65d09aae71219d4c5cd5a408864819c3d5d4e77a1d1e9477e50723e29dfbf11e1503b1befa2516f07356a4a3ecf7acf95ceac583a2b8f8368c610ae0cf95c1cbe514af5487b28b21c26cab7ef120572c9c5fbd58deec207742d1b2a46c683516b6aad9d204cacee713c07152715d0e8f51094df818aeffb6b1bd5564fecb2a2c37bc5ba3a615cbe49f2946967c9691d9d1e2ba4e9792cd94a655f73b1a2dac07708543cc8db191920f73bad4e27be40e4b49d17659e1b2c2b468572797a9020718afc696b4bb9c4f456548d8b567c81cac62d10fc3a54199463ea706e841a24343f797c34ef6771837ad6b2a47f95391d0e2528b43eb973a6deeb774293a2a7cef359de6b0f81d291b1ad88b22d5f9857c5a063cc6c9884eadcd60fda09c6657468b1e0e4ddcac6abca30f314a98ad38bd934cb06d14524f7a9d2caf)))
(pk 8 31 0x5310b925560feb7695a678ef5b8f378ae1f498b5db1dfe4b93c45a174a344b277580655f55a57c47afdc9166aaddd65791f080c2d2bd270f9ac572046807d1129a893dec25f51233140ea42e2bad40f6549c925558abacd693b0a8be44f17f3a6591933eca5e6577a6d168a225b95c6a49b5a4e2171a011de0ccd77205ea10f55d21b7eca41ef7a9887d2e35205270d438a90f56ff0701c398a81e3bfdb55c8257d0ec5732d2f33b6457fb924d96b2170f9bc0e35e7))
(br 167
(br 99
(br 160
(pk 7 22 0x612bca3633589e8b45c614b62c353a53783b5bb0eadac111a3b0d46be5a2c2a7d6f3595c4442ec56a51b0c51a3674a0be615e2e15dcc51905ff0e2bc9524315cdec32963675e9850261f9)
(br 146
(pk 7 27 0xc41ae7e9e8196b30c555c065ad48240d7249a8e6b0ef796c960d4b0e695066bb7d64935f364d6faaa6213a6b2090f1b921bd2db193986b0c988182fca2aaeeb5a77b0907bad4e2cbe444b6ab82b464b13ca48f518af450662c77cbdce8a279cc596f)
(br 154
(pk 7 25 0x5561c348904b6ab91f8d9d43442c306b1b1211abce72f30e99f457c863652eb54625c60d12e193fd295ec33a8e8950f18e08b5042b5461e6ae417fb058cabc390eb63cbc325e24951cf0e6a755b2068b472b82cb195ec13a83f94252c9ac31495d9a3fccd90df322f108957a0e89539a2e15ea72d5879040eecf7a433e043022cb0c1a0f)
(pk 9 33 0x1f26325728c1215722b1b895e8f4374b4bd825b33472eaae708cd2bc7a37fc8ae4175ae5d28b92c6e43c3a636faf9910caccd2bc5191cae4ac38820d8623f869ff31fa57ada7322e9725e3f19236938a6578d11cace6e5835291e2a5cbdbd2319d59f92bb1f63dffb21bb55c1aaa8861a2131519fe5647cb904590d3de2143b6fbd15dc5c8db1930c9caf39b04573bdbe4d93672f9b3a6f0194bdf728b8696a1819b109040bbfc8c91ed55babb1cd0f0eb8796a6f2577b9630b8bcb226e3d1b2913256190f9398cbd3fc6dc123cd36d2e65c95035a4b549c3a2a0aeae41399268542758cb3497250fe0acaf4433d376416fb2692ada9387984e96a7d9b02e46d8cec8d9c2153137904275d2057bc1fcde34cd2368ba4e2b9cd83f255fae5e40ad049de57b7c1fca13092a7a2ca5cde0810c9bd2f5a279bfd24ac38ca2f14064437cd8c81c382a571eb799a8b12ac3e712f255828a2b0a81725284a315e0a49c699b47946a640a2e7ab40d979648f97521f6434d9178e4af335ed23615c291c2558c90f55e1cea375b98921cd8aeeb5a15cb5e88b8ca0b0c25e904af4e321227b788760cad2361a93bff3a3a528a8155b176c857a935))))
(br 92
(pk 8 30 0x1b22b6fc13027564b4da1b521b765ed9632523690f53badd2ef04d16db05354d64136e096231d18b4d652e718eca7c963145d276fdbcdf851837cc4f979078ef063a09a4e62036b01b7a9c1d0a076d8d0d71e35fce540eb7e0da33155e98de6cb1296d44a9e90f738773cc6955a8c85612ab7dc5a0a0927cd673ec4c1a4e2d35b46560504dd26b0737807cfde2dab84ae55b7878a48b5a072d42bd1b2adb378747cdb065276104ab1189c83cf64db42e7a966ca90f92706568b962de0a0af3d1182697fcfbc05e93a0739d89c5985d6696cbe43e938135aa321eae3bd46cf3476092744f458298589bd17359eaae60a9df910c93ad14efc0e2a5)
(pk 8 21 0xa3778d485c4bdc092baae97486f7217058a1f047f242e2bc2cf493e632dfb20a1f12a7a15d3f146b26321b7bdee5bed8ae7a4fe1e6c8de0bcf44a8af7cf7b49ee3a4f064cd53a2c4ab187d2704c50515cff6f9704ba43e7a6a1ab64a36b9b21c85d21b1aae51bdc3e254db3e5adde0a1f3bdbc571bc9508d3e7a408af9b1a1b3f261e755cc5823142e2412d61fa60303d21d7c9a4dd6ca5d29ad14518af8485d2c6325485cdd108578739f0894d4e95192f2f053a9e8138c85c5787c454a6b0fa2e35655730e21470aef5cfcd9de6b45dcf8360a93a5ab22bad)))
(br 172
(pk 9 26 0x1219f312c2be497dcd4ec14dda2a555948532f0eb26b088c83d15cef99b10befcce7a29631e593483c15270eb1b5b88d146a261d949f085cd28e2796b18beee942bf90ac288f4a33f03c224624e259c60cdefdbcf9eac8a503c4b94bf3593e2178f31b798d21ad0f3f255c2db3f249e61e448477ea720f27e1c479223822d08c389e42ea70d7f247ad217743c76044ca77716b7e4d37e2f88ac76c21d7b43ccee249f378297ef91df0457f388f7cefd6e925f926c506438231ca7cab724e0a1c19ed11c3ca7c60764bfd85219134c1375c0881e0d850780f2ae708a7c197fb0f55cb62213a90c2b2579195a114f942939adce41ecaaf987f428a43a58b6ac66146093e77e5a1a25485cdd4b0ec10f2b6d2a4fb2a9c264380d68b6498e29364fadd4eabd6d124380b0e24262d21c492a6f144ca712abf196c70264a584fc3a4a6cdd59f3966fab16f5646570c10de755948f17b2684f0e406c180c85e2916dc125721cb7189f8e3e4173c957945a7f86b194715ea787374ffca7ae0a28725723d0baae4d3)
(br 192
(pk 8 30 0x11c965ff6a4325a9b087494c310d2e28c97487242758c92c3572bc63f6a2f8c8c20d9c8bd58c5e84a832575a34b3a67eb0385f7f84e832b556eb15ceb4a5aa07a9c0edfa5e3412bd72713c83c2ba1d218898de145d4fe45a2544f0ae712eb6299d0d4bc83c3a4a6290c3edf82b9d14a113c1f52a701838b44e92cbf42e030e84a818477e6ed57c3ce050360d4b29452fc1915c13abe93a2e245a8e2362df90c98a4e2d4fb040e1a2527834ae41e43f3b7eb68b5ed1ab9d82be06adab2176b035d606675a938d58c97dbf456f)
(br 182
(pk 8 23 0x6b4444f0fbac1349d4c83d03dbf24f941f2d6fcbf7426ea992badac1691366d957c5f6221cbe44dca86b226f389336f90ea5e5a92b2a41e1250b9d6d13c960a570974ec13510be107c45ce4c46a09ad63051107c0b8f283a4a8cf0d57f190972b7e2ba1c24cf639712f9cca85c5fb1925eb45b17656b1690be086285f0b494e1d2fa2f142d055289729ad7dd645c9e73e4b25ce2f95d2710be139cbe6a2fe2813b0f8273d377)
(pk 9 28 0x3daca0c9ad8cb9c6aab0287219ad6fc131aaf9bc03220afc249c5d4768feeead5b40a85c0b857c661ca8d2ee0703c6636916912e40742e149b5f9942612dc891a52cc9a0b9941941e31ca881b5a4acf328cf5a3e0e517b2a578aebe45d8ca14bc2a2870997f20f9bc9e15bfcb66522eb5dd694c098c0c57848b59ebe4b089a94e7ddc4ade25ca8de4f0952bc92dac65fa70de5a85e299de71a9dd651a907a2ee77cb58e9879bc3f273291cd6cae6a2ef6a07a3f8ab22791089bd649ff33cd8ab2278a926dcca15ad15d7c6342fce11fc9515ad652170543d59ce6a6321735d38562bdfe23306ac28c44063a675a5fa0788e6c5592a6f9398529422d0aa361ad28930a0f6545a1d23794559bc74b60ca4eff1b56ef68548dbd429849e75d38d4bf83c3532bce6b7cb190bb096a58d)))))))))
(br 136
(br 127
(br 154
(br 114
(pk 8 24 0x7347b9c2483e8bd4bc94fa338bd2629c320f4ec277c4ae759ad4ff5588e5c718728a5c83cb50862f8323ccb6fc91df4351ad74bf584f0a75d2f43db7da2647753bfc328f03df4bd0e1f7d679edfb0dc9340f36f952ffe8262c539bde4a6fb26fb00c0779b7536bb4aa6cee8e3aa0a4c7c8e06dfd79f43eb60dd57ff9cd44cf47b3cdce72d1e4866c39d5f6fa1f1ba4a8ae944a31df6a612217d49d5e307c531c8297512d48e2413240fa53399a41eeb0951c319ef9b3e499792ffa7cc3ed98c20e347f913df69731c92e91e958796a31717dcb6e2cb07b6ccf1bb1905aea62113f36518e4bb5c8cb3c3cee5e746870849b07f4fab62fc0dbe4bf5b149018ea3e8e92dbabcc3c35f2fb6560f636daead)
(br 108
(br 115
(pk 7 24 0xa1b74b86fb4137cb6f92bdd1fc41b725e99153b134b7ff18c66eaa8a3f93e8b062dc66dd8f711912895467dd5396119b2e704130cd4e51f99ceaa0ccb90cc8c39f3eb0be687fd4ce5a65b545ce6ee5551753515133bba9451f0c3d7fedfec8b6d8184d)
(br 96
(pk 7 27 0xff0e96a5c0cb98e63cd6d29e88b51b08a9dd53b93d8d2e8eb6a8ba48bc6db704d3996ae71ccb2f93d619cb0758695368b20f1563c5be3ca759beb41acf30dcd6d326a3617eb5eae76ac8f5cd1697b7d6d0ec796f47da3136543ccbf652faef0d32471a3bad3ec75d83ce8982682a9b7ab2731add01b4d88867b13755be377dd3946aa5109a8eca7345a9)
(br 163
(pk 6 13 0x5e4875a2f23a47be67b8d836e609b8a595db5d67c12ad6b6c134ea7a6db54eb87656c09fe5bf47399a538e9894538d2797)
(br 179
(pk 7 21 0x524a6f948f51c886da62da3643ad37caf0cd1625fabc88dff8c4a6b2398da39a916b4e0ccd64359634a195ab6ddd0ebda41e9fdce27bfc8db29ba3590cdf583c9b5b6e31913dacd292dbe6ce8eddf519389ff05b7ab2398f4da1d774dd15e13d8f7d7939cbc93d28dd53ff498e72f8f)
(br 187
(br 43
(pk 8 19 0xa75133e7fd44a5ab2514a5b94ed944d89a8d86d2cb078e6b689bfd4532dab0cc4d7ad593a94e6d604963c8f2365b8dacd2dffceacdb3c62694b3cb545d45949b5a4a29e7b22639a4e4a39d3a2e5a6eb9df021cc6d4137f2a7a7bfd5813fd4ab8ec11d13a6e71810f445ccc7cedb653fc7460f73231ce2e2da251077fd32734b10cdb7b86d5ac15125655be134f93d5e5172952d4236eaab2a7f478b6b43a7716a3a551ab)
(br 35
(pk 6 17 0x475e579a747a65fe7b89a39bbaf17932dd293c2e5b21d44f2a33df24aa548f7bb6c3ab7a61545d7a99514bdfe4a8feaa98ef20996cef561ed384d)
(pk 9 25 0x297abaded23b9b192f7bb7ce6cf2df6ca26ed3dd8dbf367b56995a21547b173996badce67713396c1474da0877b7626b07a6d1ce6f952a5151337df7fce6e71813a4c7ed75b6d45be47fb77f86d5bad18fd3dddca540ab459a334752c43144d6f1c732096df49b8b34244737abc84ff793d477c5e831e52a5bbb944d076fb5fedf07fa274c29bc8bcc7db9e83f94c6848e39f25bb604cd648f6deac9f39b14e9f55579759cddcc14775a51068d58ab459b42363a66225a2c1655be134c6cf119e9ebb7596ca5443b564a75288bf1fdd673636694c95794dbfd74eb872addc8ef711513a9ea1f2a75efbe9824adb2df7cffcaa1d44238b21de8471df4ed0dae789a7d5e51c6d7f97db61d513fd683a94c7ce53f5c432988a2d0e443faff6f84dbebb14cc779472506436aed5bfca729b3e1b64cabeb1d7d436d143805edcf51c6d2f35673c4d14f7929e39ccab9b2992a8d5e5bbbb34b61b51dba09a78bc2211ab45a998ef2317a53bfd743422ad5a2cf5604a54954713447ab9b0cf09a921d6c2955dbbb9fff4089b5cd4ded6fadc5d67ddda5b7fa88b7227a8e82cd04569e9886dc1516f84dcf3)))
(pk 8 25 0x307bfd644c52df11f3dbb91322e29df7fcbc6fa2f9b513117df4bd9aeb0becdf7110edc827aedea7ab352f49dd61d4a6fbb44bfa4d575b91347f7d73bdac33d55b996e11c5ceb6bb3b5ffdd00b9baf51fe82cdb7477d738da5bf424bdccf7768ef3619bbec33a9ebad5744ded981df2d7c71a57b526e7513559da63f705e23758df61bad2bfd48a417a9523f564dfee92f6337f6c9417b9d1d845fbe97a89bad94b52d2510517668df37e89fbb99da03c5f45cdff705edb1ead0fe37c962e97bfdd673071ba0cc951d561e62d4f915396ea550e7a6fa961be8f993f6ee775aadf5ed47bc8e98ee77b5867aab73a27faae98e78ef69dc8c9d4f556eb9904d))))))
(br 174
(pk 8 28 0xbcbd6f84ef960deeff4bb6d821ede6382609cdc4db19883735ee47978b1f41db80ceec672e48c60c6608c882e3be8c759122c1b747b0e3d31458b7413d4b91188cdf492dd06c3ad8c7a303474943eb8c4e7c8937f5ef5613697eb2326ec87864b6376dcec64d0c99e3d62b71b8f71be84479e0f1ccf5e7da5563b51d9564d0b078dd5f9da626235b5d624cffee3690f079d145c0ccb8dd6ec5bc6343f611caba01ba63b4ab07bed1e92370dc09a09cd9e9fd79c3)
(pk 8 31 0x7c8555d17e230ebc8176f979251b63a486e4adfa761e14e346c5344559fb6b9dc185566972bce8ca243cbf7b48d86db323a97d8cd3760f3b92fae9fd95892487060363bc895886d8e7ceb80fefaa0dd29796266db811b32ffe452302e26633704c9f5134437ab46a704d7dbfccd678a5f2d733579b68cd356dbd0ffc6953b1ab2a68d756e3b53e67866db098b1dcc1a7ab0180e2eaa0921f18a68a5eb68268374619aaa5392f1c277b56ec6b6a5ed2b792f38243fdb6fe8b3155956ed75390528ca0c8af2354fedb6e85294114a93be5f6b6b2b5c8d8cf811fb3aa5cdc342473f2f1df2d7c633eccbc96d2ac390eea8644f321c8fd0965c8ee22a97e67adafb09d8862f52566abd441932b1dae373e91b706291558d9a7dab60c792e12b665c3))))
(br 152
(pk 9 33 0xdf586198d4442f49d7901bb90e29f907f477398daa0cb3cc07af2d9f2c4532f3bc93180c29d4b68ba1f5cd7f702a14be0701eba2eeb638f18d17072e24e4f448ba1d454767ca2cb38f06779548bcbcc72e5b9aba14117d1fbe8f927c0a2189e1399d2f55bfc8fb303be613c322cb051cabe77a9a3438aa350e97e13b9e4ef911e5e7afa07d647ef0f7a4288b83c3019798b91f86052ca6c46dc0656ec50eff7ab9c597c94cb987ae940660c90dd8debeb5c9f33c4f910ccdf1255f466e88bde61cc15d154c1250430f368d27865bfb0b205f9db11749ded2f917d662258e0c8bb75f23370cbadb779be9394cb92e465bca6b92f6db5edf2f956a4c544e391e5d17513e5dff4fbf64722f45beef3b8d6f247316bd178735e6db5d797543b4c8db52be0ce3c91ed03bba972de3f1b7cdf5d7de53e9f325956cae6be7f)
(br 160
(br 114
(pk 8 26 0x21257c99e9333bbd4edeabcb76236b5d4c6fa9374246e55b113fcd8e4705c62ba29d3f862fc929d578ac93cc254d6e8b91fd7cb9535be1a2d36626710badd40c98975ae779922eb7376d19296c39ee6fdba4d177d9ba416b98b0c7cf7534dbfd1fc3e395ca2e317709ceafb6848e02e4799f96145a5c9765b5d1fded4391d9cea461b9ba5a210943b1348bc5f4793af25e4bf29bcc2eb25fa312fb4910846973785417a5eb9297ba498c73ae8917875bfd)
(br 119
(pk 3 3 0x62fb4909)
(br 108
(pk 8 21 0x2fcf92d77b091b3ce1729dcdbe3e52ef72d0b2e6ef22a409a519e410c811dba765a796b8da4a29e2673796292d77874de3c929cc6e53fd45b5da1057dbc5c09855913984c794f8327ce9cb77cdfe5a111b56ee7977bb5c8ca7fb4c0993e5bc5c19164961c04df2cf3dab4797b8ce134ebfaea0527df26ff74f70276f8da219eeb475678138b84ffbb9bb97efb21f57996678f444d6aa2c978e0179f8111351cbaca3cb9e174648e11abd4a883d3faac937be47f75b9361b52ef9b6a9b73d3becdd6fbfd44c824d91a653bdceadf117b43a33fdcc9b5475304d7d8df5c4102b9b5fac9fdbed75b907c39a35bbbb1)
(pk 9 32 0xb5de11b9f15efaeb27d868e12efc2925f82a9d9e239a8aafb55e0a9387936a76231055204c35448e71c8c6a9dcaa92614bc55625b964c79433edc44134f8cf977d8154e548e33c8ad0a42b76de0265bfccc482cf3e4e6970a20965ae11add69dc935bc91bd3e3988c89bb4fe2d524206788948779fc2b72fcddaaf31067a38b246a28b94e13766233fef2aded74fecbd0808b1933b96a8bb7ac7604f18ddde37b1b3c099640b8c4d467ad4a0958b794b18b628ab2ed334c69bf914bb844b49b62a708908cf8e46c253b1ba7c0bef8357e9726ec138b53b2a2130d3e3cbe67d93289a2ecac96f316bd548b93eeed3064932514f082a4441e95f2251a2fd4a8b77c9ffad32c4ee3192695c35d1bc8bb12d33be61548a2c4b8d5b773b796884c4610a05c2483dce9fcc5def91a46a63165648b43249d724dddba154616f256221eb49219129160f1653f88cee75fd6bc381222625a99a8b4122f4c930e1123374cf2975))))
(br 158
(pk 9 27 0x19977391b7cb6d77da29af1b5f6d74bbe555374198f25f9f157d79aa6227b288d04a7d19d4df526bc5c43a9938d6523fcbba462955cceff43b16f8bf790369c794dd4ee1d1f6bcb64b89dcf91ca4ebae4bc5df66be4e08621de6c0cbe6f5f2d1c5ab38b6dd967d7953be751192e770c0a218aaf6917a1dfefa6ecea23ca893a8ba4e6266ec52b7936a82cafb823ee7d87db841536175b9ccf3981997d5a899d4464bcd7aae61a60bccf7cef8e61c3ddf43874e7176bdb46a4bc537fd133fc751dea7fb3cc3e218aa2bc41eb1a8b6e7c7baf5e555ab19e8f09a34a784ff0442b87b5e996a3167fd862347c412ae987d0f17097adbfcff7aebccb4107d6a8a1a89c768648f33d560cbac3e1d45eafbe0748e36ac5bff7da2bd457cb83a460a92fdf4949ded40d82c8d6582a8da3c49f7e28b665ff937ae45c7c9791a5dcc93a9bec4f1abaca55cf83e354ad)
(br 90
(pk 0 0 0x0)
(br 164
(pk 9 26 0x11f2b4e92e943b52eb398970a4c135e468d55a84792cf1185e33da132add983175b544632de08cf524792c2b6a884e2f8a4b607554dd59aaf1ae949c67e151b710545cc28c31d5675533bada494d835bf05d63d5a86608ca536de2468cdf1ceea623464750cd37d51bc8425c1bc8cf2553b709cba5b6216ec2aba3a504aacb160f2eb0d171dd6c6e9677cb71dd254510d6634dc6f16f7cab04d1dd6cbc9aadeb316f098528d03b171396e3befa988c579ea38ded0819369564babcb11e9de48947b250f136c1e34bc85ec3ef1aa378aa4cbf5e4460c917c2370cc95df8c15eab1b5866f1a1383f96fad6823458eb250584a54e047a35a777422b2a21d6086612a6c473ae5ba886d5b8c3edf7cdfb6926a4d3b1db4463ee5bad6391df446d2ab48e990491eb9f4256c635f17d49cdeae694f1c3999611056c92640b1ceba23bc58356de46bbaa3e1814df5b31085696f1c1a463b9c96f864ade57)
(br 125
(pk 8 21 0x410dafbaba3add2e23558e46eef7d35efa7dbeba8dcdd0299b86ef4b9f355c8cc3d70655c0c07af4b80d28aa09a2910dd3e1dd056c0977496f12851bf19651739a9b7d2f2365a99a37926ae0996aaa9e515de5f86d938aa5b520456f7ca47484e99cc9319be88c410a05970e6b6b4deab96e7527df3064bba14bd6d13c0e6d0199fec7cdd5289719a6c558b8f9f43e5a5d1bb0df308e39860c5fc5cc78d9d495248faff9)
(br 174
(pk 8 24 0xfb491bbd52454ce53ab15e6bf49282a2bf7c4ffb897bbad1fd9b4fb61fde0ee1933992607f37658d53ae5ee9236b332e39d65b0a926ef9791b16493b1b2c146987837d51c6e6f399f63a0ef7ad43b8d11316bcd86d458f71bd539bf633d355be8a6bb24c6eaa1b95c0d06931c1646e8d175e07ddc441f628e6f60f157ad856acb0c0c945f8758d1c940fbedcc66bdba3b1b03019197075476c6cd51658ddd3ba17bdce9632d9d5f4ce5749c8da2b089e659cc8c74be4551e5b71bba0e93c8f979d2466bcbb4717)
(pk 9 33 0xa494f5f30cc07d0e355aaa410ae726e8a7bc7cf19dd5672d6dd78f5883f14465b149ebe6ff0387445df73efb25533fc18cd931e6f94b1b3aadbed0971a845bef16f5e23b72496df304d559e890977d74c613eb3e975fa5ec2779592b9af4bc39495b31bd20f6364a6e63931189e5d4798fc8d79b98c7c465d14ada2bbc13091ac9cc332215daf4996ec48af4724a12061a92b501e1894f7e8c4da96a0eae14f1eab555f435493e4155ec26e9afef1180bb0ad96a6688e1e16d1fbed792c9c5f87c591c928aea7148e271eb6faabca71f1c88a4e0615c8f1b78df07f0ebe62a9337fa122ad58d87dee47eb9bf2f2dd966f3542fe3c9466efa91f2ab2dd9a7a9396a4baf291a7cadd86ab83f919374de1f7b96a97b5c1c06a4f8fe4e64663978e05e24927e588d57e543efa7a6a9282419172d87cce553dc1a9f0f905264a978e15d771aae6bb149c28b60fba4336371c0b8c09fc84793aaa19bec1ebd6d1b8798b9170b38dea63c6c15274981ddf6352472ac78e90af93e71a2e375b48d1b0342badf6373ed2e236fa2e5b6bd8d8442619e3554236e8142a5b45dd6e68ba3)))))))))
(br 119
(br 114
(br 160
(pk 7 23 0x33b7ef2271797b0e3d4dbb8f44892f79a4390aaf3a98813442231c99cefb5531b37242abca218dd4d267a30cdd13339897d0e55fc5e739881d17c72643557d61a1e975979e7f724d108a0fe4f99fd251ab996373bacc584ea5e485f65a2353658b855efb9f2fc7b72ad1cac26e65ef56cac273f5a1cf96781904ea5942af5927dc52d5bfd)
(pk 9 31 0x11cfbd65d6ca764dbb91c49d5eeb71591c91c845bf46a8ba6cc8f79106654e5215a8b7d6ebcc5cea878be3b195b98cd17cb6f9f764e6a3ccc904efa9953bd2392856b5454e7aeb19feaaf31ec88b9b9bf1d86641b6f562977b6a0aa2ceba487a2e5a9bf879c5b6f91d498f6532c2be0684eb4a1655f2c67ca4cd53917377b8c662e9d760d933112717df59f2cc62b4da1b93c0ea4c96397d175385238418eee86e3296fbfd171cec8c4ab2d8acdfec04fd2ce3e32d3341dc26fb159fb7ca14c5c8bad9cd1edf47b68b32fef944d2fb1c7a26769666d19c74468f23b19df6a35cf85136dc75d9e74732c0afe2698c2673f4bdc5d21f1b7cf648be8bc2109a63ff02b3755e9d96c4ff6477b6da33c0e5f238f320f7394bfd6dd91dafb10bac3a576d9119746b170372a2b2fb4ecb48709fd1f62fa3bdc64ed6d58525b53cd905565f75becc9a32d8dd1e41e12eb292ea2e06c64cc97d04e8b583978c565083f82f7772b64a4cd39bbd6d73a88bf9931afc51dd240a6fb65290f8cdf525306624db384bcecd19a2a19c718fe5256cc7f48e5fb7132d6fb1737cb222e99bc8d4159d032d93e5abbe88bf94139564255fdfb71))
(br 96
(br 99
(pk 8 32 0x39ca43ceab6bedfe2b6f85643d69cccb3613b9c9351fd17127fe9b2939e132f491d7df153af237195f569f7056d45ce62b73b7ce973b0c7ab8bf098721c6f32a2657a20944cf2a26957a2fa64847b94bc884ac7acf17fe56e39b7947fae2630cd9d474c86ba5d543a4e39dc429cf448fdeb76123fd3ed6a9f191a493a6954ded51ccacd374ff632c3de0ccb205f902a1cb7e6c78134ac2dabadd7c55c2becc595df4e0f2a51f3255f2a1cadcdc9b028499a09a2761517a85c19ebf73d5d4e12c123beadf64abd5e3ea38d5b90bbe51731632a76ccd91c894ef67f)
(br 169
(pk 8 24 0x73a1c193b5ea35a91cb04c19fd27778d4c812e72092e30a837c79585274ffbe34ad137cea747f754ea0f33964bf3d913b5aa71eb59c433091c482eac14fff61e8d348cddf0f31bbb9f138a6cce5a8f6e6c8539ddd5b96eaedd2993b9e5b662e366dc9532a747f749dc4bf63a473666d823963136737b4ad9cd0be2da81dfb139cb355d2a710ba09dd33cf8caf50ec138b0bbc3a129fd1727dcf9111fddc774d81f64ea47f6a84ee74fe6cb886d393290ba513cc35685a373a8de904f178b)
(pk 8 25 0x8bc64ac64e752c2ca5a10ba09289e6b4d6528f26fac6afd1579b1c8ac1949d1eeb2577f38b38e217fb82340a71a243c3ae3942ee9dd8ba3f9360d696138c5917f6cc226868b235c7895a44a85c1a0c8522ea54c49c4fd19f84fa1af8be7bc33b5c5f39f5d672cd599138fa85df147f7a916ee834318d775324a419b6580e468fef5368468fef5e7b301dc43a8bec8faca6b07f389ddbe7a45e2c7bf1b374a8f3e275d857f36269cdda8847591ba9c32bf66d89b1df11b567d79b70979d6ff60946d0756b5fd2799046e4fa9ddec21b4fb6e4fe521f191c664c6457f61ad33be876145dde717d16fd8e5e84d632b6ba483dce1577bd4e645e5266bdaff0ea2ea2230c76396138c59110b8f517be10bb139eae22eb1a7d6ce0a2e45f9f3e90f20db96bee7f)))
(br 174
(br 78
(pk 8 23 0x2f9bbf98949beb3382a22baff8b2dcd48b518846ed6c8f561d31a399e2798fac876eb17dea32776ac3a2737cc634f9b2c65958329398d28d44f47f19fd67ccd23513dd7568bb233c9816c8dd91fded9818b119064f2be3522fac87a2cfe470be3ad2ee9aab722cbe2a43c9b8a695ab3baeb01e7af6e7416e3d226279cc092a4c69d915de749b2786b3f97648ff119ce2cd34443884aba32496ec695781b257791f792f2a321ef91165c6434af88c95966f4b6159dc94f6ac9ff1917fda28edc5196cd7262e5e4226d55d0e43d66c6545feab11835e8848bf74523854be8b9764f49a542153c69fdb5d1a1d25d55b99d8215a7f5d27f2fef28b1e10fbca17050f9958e827315ba4ba6ac8f9fc15a4b71acdc4242f83c221d15bfd57a4b04720ab7339ba591ad460ebe65beffb)
(pk 8 24 0x110ea564ec9d82b9f5f83bdf5643b0e91067664977bc9f704cf118b7d197e6c4fe4235217452f9bb27cb508fcd74df354d2bcfa7619aaf6d49f5333d365d7ccbe7206916c846cc1347213bdd6ea20aef451ac5833495b0dc255ff99ebbc3a759cb7f99d790e89c52ab6e7d9d1b2be561bf49f38b9d38cadc3915894659a90bd9add79fa55cf5f7ec47c66983a11fb8a112dd11371d15ea5f0eebefbb27315917138ea37fb3ec4abffe74a6e9b193d930e2fe3c7567b2c9a52678343233d0bb0a4e5627f981733286f584698a42aeb6752895f7a49fc3a238c828e06d9e2782a4ec9a4ab30ea3e2e1a6ace6632a34749353daab2fb2924d50f2ac8e6ac652775d111e9feae5d329123d7c17ec2fec9665f1a47ab239a9ea4be9cddc5d0eedb1))
(br 180
(pk 9 29 0x8b80bd27019878bd9bacc67e5b2e213e645d125f0b7665198c8b732e238f496062e28eaa5e7e7188792a2e76c89e5e5a51b05971473a64e1aaf84e0869c65170e92704e620fc92869742c3cf5ed33cb6eb7cb8cc84afc21d6cc6a355c4199021b13067620a5b330fb3eaaa9cb33478d2739a9ef2637b57e46dd234ab21f1a7c356ca4a8a91078697e8bb197413164a3ca0d2f88e8267a9d036835755e8f06a8ca79b5f9a34eecc47de7644b55166bac655528e4869bc99e9f126f2132af95221897c9481b8cba4ba5fa2cbe03aeecc6982a516518a789a6c09c39da5d6926606c1d74b64ba9f174a741f9622ace6b31057c6e51b293797d096554ce72b33d0e7d51b74519cec6dd0b81675742e3a2360bad88266e8c594dd49d556355c4212ba5b18ecd25ce46cd4a74708954485e28ab2ebea2c9f398ac950b9489b0f71360b4bac1d49a443f9654cf1e8ad1724d45be5f5369267a8c49d5b3664e12c2ca53de2573824bb25368aab612ad3e49522cadcbca8ccf65db1c58229dbfb)
(br 90
(pk 9 26 0xd336e975a4e7349319ce5d0f36c9abad17035adcd04356e83a6f8d518c757a2491f141abbecaba8db2e29b49ce646ecd443afb4937472a71590b9aecf96667f784171f908426b70d6936693fd0e251b4600dbd28984d7597cd4ca2724391d1c4a26597ccac5f7cdd6fb6328ec56e10a4fd2765f1bb741d42e3b9bbdf790359bd19bb845d5e62924bacbd15adcfba3db2f234d9975f6251d6c93e5f3a4aedf12f8be3cc608f33679a5d0aa9bad8c8d14f7fee7f0ea956f447d1a0dd90abad15321d45d87e4b33763066de4dc244ca9a06deb251749cdf9fdf6d90b27138140db0f33d661d09d6cbd545252d5dadde176f2475b2cc662cbe40ccdcbb841e5767f176644fee6c4bcfd35a178f1f19fc0bebba3b3497dacf907a510edd65961e93e3049c44e93ffcb088d6e4fa2bbdb65191)
(pk 8 22 0x45dc483cbaef466e9331e38e54a353d124c9ca2a4fb8260fc88d9cea18e60fd81ddfca6f86abc87994996ff1a51a3cea1d7cbec3d0eb64d63faf813b669391d8ca663d63b7c9499eca7745a9df69b22013a48f371b30ea4e60a3d07917d90879c0ca8c924155c70175f91d425f33ca6da37cd59d4d84e2145d1d95f6c115be6fb6e2eb2b0708671ca9a4d1751112ea2cf4577933d3638c43db1cf797da21b2a69335f251904cf47a17))))))
(br 115
(br 114
(br 152
(pk 7 24 0xbe938c56521d0ada516c30309359d3b6318667703b7ca494793dd71731a5ce6e90afc827e822f8f33e2e354b8188d3b7ca1d2c45efa4a629db7fec872fa2c96fbd50048b95442fa060e08588320ae97cb181df6c37d6c8d557866074c6b2f90e55310ab4dd58e490535cc8962ad1)
(br 154
(pk 7 23 0xd9291d717caa89c38878bdb967dd537aaafc659f55f629990be1d63350c8a51ca10d61d88be2fc5f6c0d63d994b0d1606eb3aa5f44cab1932d2b0edb1d5dd9586fb927c4f5d62131b2a5663b37133bb0c26062d2eb4a82062b252f8907bdafb04df33b1466cc682fb2d99e8b94b0d2568be873aa2eaa81826774c8f89b8718d175494b4f56e1f6dfd)
(pk 9 27 0x1f324b68ab8cdc42b718d04940e092a959dc0c0dfbe2e528f1081d98421223459dc34a153818f78edb29618dad8b94badd32f0aa3e6324cdaf8f559a9f19ea5e632a942a2605c9e6f97d885fc66ffc96a6270297b347762ef5490af6428f496fb0fb45f1e7aff11e3289cdada0a5b14c64a4b2d17e14371f31039724fd17dea97989bec72eef31f3ec4d51325ecd1b4027a5b7ec7149686915f4abe3897d5b655ee5a04bd7b9c8f6dca55f17a8b602472122a2e11c77ab77667d106894b1264a57ce92040e232daddeacf37fbdd154e5f0eb6402215375115ebea508317537706a2f163ba3e18b4423ac3b0f45907b0c1424a5be45c6966be1c9d44384dd8a528195f9f52c0b328e019210e7ad2a3b7d8b9b3de5f4522e9659afc694a0d25eb2cdd784df669f7fcacd42b4b8b997090e996b968c836eef4395ba62e4994f55d600a488e6d4475a71d4abc4fd004fb363e0fc592e62fb1c92239922e11becdc137587c42b7c307424ef2ab0d4d0e67905b52fadd166844662720fbe9d5324be48e435fe4ca486a08aaee512fa4c56750aa0a4dac08d758c54a4d1423a3177d8c7aafa11ccbddb)))
(br 108
(br 103
(pk 7 21 0x4ff6e198b53f8a7dd2e1d5ae65a967e9cc683ca72cbbc85c73ca638a4b94aa8a646633f2a6d413a64fe6d69fcc2965625384db51650e94d2a11cfe65a7291583056b44f3872171b40d32a7f24479)
(br 134
(pk 8 25 0x19a4dc723c79d7b26e82b094bbc6395b52dd0f453eda9ac4f5b4dae37cb22f4c5a8f3db6d6304d9b3dbd536b8218d6aeb93d127fb3e2ab8d4ba409e13ba0ea3f19cc332df7dea6ffccc74c09bd5ca5bf791e47e5610d77bd5d293066b633c8d0bb2cd80e95f2f5217292bb11a5e152d2f99ee9614feef318e4441653729aaa33c540e4aee056dcaafcbfb619f322f948d8098e73fc5d86f5df25f7209aea90ef05f2dfe42e374701)
(br 92
(pk 8 32 0x13ea54493a8e717b6c678cd63b6956ac879b5a993cca546b5a9b6be8744302e46c971ac32c6d199e8f443335295593a29172086637c74c6d1767eda3c33f6d292e181731cd2e181c66dc43054e6eeff83a73a27dbfd8d7d15685b6e60b6a738ba9a648b8e4a20f417fa1c525ac7b62d8bf20d105acf9fd85ad74c940990433990683a88565916a798d641db42e7748b4fa99a1038042a9945c9e6d2a2b066d8568be8c9f03e11051619a9d2727dd6f9ef3da2d46ca12d5f241e7377a3bfc5a85ceeb348bbd4a4e64f354c10671797b6c5acb8b24be4e11a2f14008aa2ef9fd9269b45b6a074f28730ea2f1ed0bcb78bbd65cea4bb2ecbaa68e98fe062e2b2d5ea1e642e8eea90236b654dcb1cd1743826df819b22e49c754fba0efd83aa71e7742315cbc7f2aa2bc3cdeafb7551c067f)
(pk 9 32 0x2174b883463be61afb2945cd5b708d86ee4a730a1b7a615e56d2a16c553512330e7cda10666d02b14d0ba419759a433499acf98323dc86b9b46407d54c9148c871a522295ba48cb6d731708ddd4e02358ad4d0e134db21723b596b6a6aae4b95b22b6ddf36459fc0177004da4f8029b065344cee9170ea3809de2c5bf75888a9751354346d8e77c10ad0e8b8daf751310b8adb6f70a9ab2e09a5bcbb5b135476d1826bfd44cd08dc826ecb66adc92f1fdd200c0298ed44cd209af75c958afd93e00c58691e4f701976174c71dff300a3fba4193549f0559bd53e2c411d6e5d1fcd57498a89826cda2e8c80cd78245c13544d1f0cd97710bbfe657c2fe79bba6aa9c5fd94ca99cc336d54516417536d173a8290eb4c54c0e2aaea80a0802d64df7b64ff776089f992ab86199de1a4a85d442602fad3358edd14e6e977f74a49ff0c31a389a9975c7284133a959))))
(br 96
(br 99
(pk 7 19 0xb63e55aae919ff67de092828252d89824bb17132e318b062e11311698b194ae56c9ba1ca6fa1542e45ccf2def1aa7549b08cff0f722126d88979b20b8986b64426a9cb139d51b80be6563126d4d67c88442224c7e8f2e2e4a4bd5ed6396714db1bbc85e88b30050bbaad631a24b438966e38856199)
(pk 9 29 0xca6bf9baa397da6d453231b164d65becbaa72cac6b653d233e7454d32538d8af655d2eb51612913d0e4a668320a159bc5c8e6b1194ba64f661ddef4ed821d28d054a901b358cc014f8ef8be182bef30bbecd4d324fa2ecf1e8ad827753474ca2daa19a199fc26c02564b3d4ca09294237516093fad612953b118b298c66ef4fff45088bad7facd271d47f35402c6c122d956e0745c45e7f4b2846ec1639711767b2875b2070d2327f3e95fda654445cb56e973ae8b1bfadf28e32093e477cde91c04a316d63e8eb2a6545f28b63c2651ad499a9394641e67b0a501c344f35afb3ecd6567ce4cc643d2f748664661991ad28d74419b350b8d5118b68bec42e56f9ef226349ca4c544972925f28eefcb7c2a2be4ee923e7f077ec36cc927a247bd22ef1948a51aa2b0ac37137c51dec8da6a81c027ccf8dba5ce58af056cfd8ca9fc27295294c76714dfcde8895871df0511009696ef58a3ba4ee198d9693b8731e2cfb35e1896876549d1e716091e5ac38c5a970a7ca50570ed7173ec7799bf6f915598560e0c9ace58e51d1fdd28b3b8f5aa19f547a476b21761995f))
(br 174
(br 112
(pk 8 24 0x490e66c1323fd04d3b8ad0b97dde1a8b86a56730568cc5f4d693a7f871194faaa25e9a2eeab466aa3bea76aaa7989fdcda55a34ecfa4f6fb188ba32563710ba7c8fa44c6b8ecaef220ae1cdd0cd1cea0aa21ce32fcee01eb0897e28df33d8954ca37c324adc0287364143638dc1a6a45fe66ce191747771cdb2f96347ef13fc91bfd8d745049b17d886a06dd6971895514319fc9f634504df6757cb33dde6b75485c8917e7c6344978e22f7730e4bebd)
(pk 8 29 0x172b3359aa112b68d16c3608820ce1edc9f0e04721924c3acd866782cb897635190b8d524dc6844604c44ad86495f3eed46e8a2a96f16b922e393fb253438aa0993ee7c22f49c5d1d0e8211ea9aa37770170ad2f0e0aca37476220a6cb31891618a331b968d6e6a93e61af8ab1745755f472f492374052e396d58643cf4a61335414925533df49f45fb3467ab71ac0527e631b5a4e27a3cdd253994a2e8a4f9d472370531778726b44622318b58754c3315441928a8f27c79554a4356ea1c1eb14ece6a333d167f23917d651590926ef33c55162304d6d554336183a19293997e9d8f61cef37638b9b6568e39f228bf49f36d88ef3d41351de6a236329374476429db9705724bee7d155788845e8d67f514b))
(pk 9 27 0xb61419e535be5046e6db3c72623890e140242e4f9dd6e391b86f8db6a308cd902a0be544721c42cbad8da43a8c00ad99e31518dc725326388761bd4bc3a3c9ba9fcd6c6aa826490867cfe6bdf21c43c95b90ba88f2ea526b7cd28f4ac8c682db27ca584e26b4fe42edf1ba6ca30961d884cc66cacd248272d4c1334694b93af54026ffcdd602ad879c5e1cc642edb04cdb4a6afd884ac758b2cc60ad8844662098dae845195a9adc724a7a9dc38acb2fd23b1bef2be5b24a1545b65267b09ad3f90b9428b779dc723710a1caa311ea498948026a59f78e5163064d135594552174afa12c34b0f54139b0c254eaa94aa5ee269d832375129616f99ef94fe42eef5b250d52e283e89f9fc6659b5be49fd8bad324ff2712263745c961e3cdd154a40c94a28b28ba7f6327c46372174b21de8b7de4fee27dca25c591)))))
(br 151
(br 103
(br 108
(pk 6 17 0x29b9a174387342ff20645448bcea5ce09e58cafbbd0cce7938a429b31463247ec5c9488d1d3606f939913cb1d)
(br 146
(pk 8 25 0x730a8862cbe4628f6b558aaacfa94a6e9465d14a58660c4d2d5aae7374866eb3a88bec725d6373f7931c38120d79534bc448c4d8896a67bed89af6c52f7629b5549359d0ccea924a14a55cfb088be4cf28d8c96130448c97b992a3c3c8d295883475b20db85d4dbfb12b9f92de495d6496519747322231cec081aa4b51e4dd7c88a3ca39b73e1921ce6b6253984ea983219c5)
(pk 9 23 0x28ca4a3b243b1a15c46de04d5a591d1b0eade1307252099dd8a6c8ba355ca343a5156debca6c97195692a6bc94a5e0c956674d8de24f50ec4ba31613ba46978327a5d1646294ae239c974cf119e84613f71bdd415e4a1c469d9762ed84aa5d68ae682fd8ab1e5899ac6284e6490a39b3c62cd6f7134ec53b1bc9ee9b43bd107ba8ee0ac6e7c460d138b23a5d02c5f947896f212c42bbd554d1c396d6ea4e68d1b18af31e2959b3c55a50996c333a94643d5cba49c6d618a5e5b2eaaecf7cc335e51eff47599ad4c6c8a7ed2849a54cd545ab0d61ca7cfe08bc81ac784e7d2af22c8e6a5bcd7b67cc7897254c898ca4c4ff49f92da572571359f11bec18e6db3e65e4458a573e25a64d8504b590e29db2b9b23a11633f63145c18a529c1165cf8d58da59d74826fb18ed9d2571ae89ceac3784613b0fee52c126c2aaca6a328a3605c76615c441943a76f94b26d66259b41851b99360dcf897171bdbb5315c630e37ad9b6d659d12ad2c971)))
(br 87
(pk 9 28 0x7736cdddd89a5152763bcd5a2e3936da35d0af0e4715d8cd2874a15cd1a90943b19aab34710bd3a862212be134623d98b2a7414384a2d5cab34657294f86aab5185755948828b9ae191d6c2ad49b50e55d3b0cea7bcd8135043af6bfc7c3b8f9469b73e1237109147818696329b32ae72e48f79c9f5e4624407f2d92d9ba5d6182caf245861d1f19e1d0991cf9b64d0ae47eacab497b56d0a76cd4dfb30d61cb6ec9b28bc55c76912d13ba378f2bb585714804db1d49d847cd235e328d1e06ab96fec8e0d77c728739a3cc4140cae55bdde91fe65b1be0eae3d55c88261e5362537d4c7aacdd2f2576d8572c86f86499b61457419214d5d865b5586a4a5718d2d1d901a1db7f6e20f21d008f88aaa73439d52557478e71a4a820f8aacc2754453b212054bca920f0e9d5571a5e648d3b22ceae2469870a519247a79062e9d557c23edd628ab7a069f1567c8f83f7917f571641f6b111aa20faf2c28eabacc5921ea43a59aac4e460fada17)
(br 154
(pk 6 18 0xc3d7f8ca51c066e3d4a55d9a2fa8832bca172cfe48f2247ab3742af463d465b2af865d148325737c4a7760f45d27e937d9ef68b25a90789ec66a14266a9db)
(pk 9 26 0x1b6a74bd9e31df14a904c63f399e1d7db1ba5bd876d2853a96f2e8b267862a72bf26d8286455d8f5433dbc6b14f91042b985d3daab7cd791d4bcfcb0962e96fdb0736aba4ea2a5d7cddc4aa314f936c2aae5d6ed67170ea6a8a5840221e26bc9ba7136200ef888a5cdbd2d1e3b90f376351f21def297e58a7e7b63799f0d6cdd51d41689463c31531dc4559a9b8a722e3500a3a9c93dbca9cdbc6ebc8c63c25936ec0aba312950c8e21ad982d5c758a3d2ea0c39f2c2b618d97e27aaea43a00827ed82a951713ca91dfe7245fb1aedcc8f7596f2eaf28f0abe551c3a8a0ade4a76a8e114ab2a391baf25d6e815041d292ae828ac61914f951bd8ada173e46ed4a8b6c6a3546b84352119f14db73166143237088286acc5385b641e1d76d864c5b870646e5d42e050299ec320fdb1a96d446f17016f23922f0ea710baa4b611d4a76d578a4d5860c8dd2f3e470ab190bb078b29b23864c7f21651e356390ba4ea266a91ee153830be6ada8b7bedb5ca1d1c0c0b86ff24a8f0eddb38a4c9586c3c592fd851c29756657))))
(br 103
(br 163
(br 113
(pk 7 17 0x7cf6d7968dbed64ac5d2596b22bdb62badb77aae52ce75857125dca99e25b6dc44b9fc33a4eb56e12c619b582a0a8acafd52af0ad2d270cf04312ba4e4b19f18c5de8c44bc26b0d6daaf0cd0b9b661c12d7596e9642e925bb5f3e16e24ad9555e9d8e54e19a48882ad8b4337cc42edb62377bc452765557d3)
(pk 9 22 0x14cea6b2d2928c960fde4ba62391ac8845a56c3c4b39d0b9c4d2ca94876f097bb59aaea6a974da2bc9e6aaa2e7a1d5684d790a48f6b6549ccd4a7160a1d893faf2ca12cab6d0e8a6ad319e7fb547cdaa0d0e8bcf9fe692962314f3555173e7d6955786625a1f2a3166895aae7f3cce7d4d953f94aaf5b2f22ddb12b2a1d89584ab41dcae74577b05b62c96ca6a59529cfe6da7f652b031f0ac4b35582b773eabc0995a519f1749c2b3a989b7175a6db1be7790d5620c6da56081a1c56e2de446da914c50a3ab14629657072cf6355d14ea8565424de9701989bd2cca95c528b96fbc6b870e574066792b88946f5a870af4b15f6c5bb3ccd5f9b0a1cdee7cf55b30e322d5d42e085dde976eab848e5a5d464b8c50b84e0c217406dcb0af97675f3e68578525dc409aea5d15ceeff9c4cc6ab884b6e58da40bd457baa6d911cb668e5c3974e21abf342e2a56046c5e5662626757c2e1d37a1dad65b574e0c9))
(br 171
(br 113
(pk 7 25 0xc4ad578965ade25f58359e8a149592d0b8190afad4a867a5a4f171bfbcabc56e22ce38252d872a5642ef925aaf0529558104cdd313734ce391276f1222a7475b17910b781dd7cf80b99c8c330bac579189aa113297ca4e712f29595a6188d45c973f9d647a56b0135786a5a38ce46211c7ada32dad6c257)
(br 99
(pk 8 20 0xa54ce8e9c58d26a2c175066ed0e2d2bc062be2e10b834396d4a7151537f96e4b32ae5a9ce2579946b9ceec43765319a9cee13b173536295316ea1e384a6eb5f3e2e52d276f12d954382ad896a28ec21a03e69c4d65714e0d9d517544b6287452d2cd950b819772af5b0dab77b84e67be1763735cf9754e9b15e38c48433d4e1c64abc24f98266cea0c8ea304be6962580f294621b71884a325549fd2d79096ec0928c18501c9c49c49954b5c93cd824c09110c392e12f2ae5aae13bdc1392d89f59388f33df4a8b78980d27c65d2bcca7110a6cba572b)
(pk 9 27 0xeb19f27ab9a1368ac194a9bb358b6b782b108e88c528dd84c3142eea3115e099539d0e1d32c272b5b0b672d1ad0258ae856a3346158da85cdd5b62c3f3649d57bbc85e286a5a8f0ea2e06ef614538b295c59893d9b118d8118ad80dba37f1318b764384e6c09d38df16368135187c9b8a374af6e10de49fc4a6a96610166cb51e2de7d266b656ccea1ac53891f3f80c7c96bcb28cc3051c33b3358df456d9b3bd1771614fe291f27f8a1acb32b81a5e35b3ca66ddebca7f5a1b4566b0c4184d98f9830d474ae7cba5b1be287d7942e4b2b2228f848e4e75d28c57a633cd08d43b2ae793b091e9453441963184ad0b87515de71090ac57cfe1ae4eb03792cc662d32c9d0e9fc26985d2dc71ee567b56ec7668bad1794f341e43c517536aab6b9e614ad236c72721f2a0396a4f35e4a58c97caef1f0eb2c23e7f19b461252cabe45ad62b65539297579279a4fcf8651d4bb2a93c7badce9fd445bdec641e0ca2b9f38946b30961e19d5e6314b2a1722f0e4f36088dbcca9952a584b368a72a2e0c9864e0ccc67f30f78c5c50ee7cd60f995b7daa9ce6c721c85ceea721dac336954fe4fe963af7885d0e23635a49cb4d0867949fcd092e3fcc191)))
(br 99
(pk 8 19 0x812549967176b599c41b11d4ae6ee6c0c8266cb20d66cd767c139524edebc8c41884de8a5aef9b6d8d4154917314b085b6c6526ce89638685b375640b5440ff881a621738ad86adb10a3a3c8ed62ecbc07d239ad8b70e2d95c35154982a5ccbe2fcf9adf306abc34d563614505174d5de25db18a1718c38c5bb16a9625b795e49c9632ac41a6d0e6546615975019d442ca8284a9b3a8fe68c5bc4a4b6ec2bd36c13ab54b605ee7b5)
(pk 9 25 0x1124fd7661f164ab92b58d60d9d25f19223dc8b9a2e0d93ad032599287d4d82d6a4238c2283c0301a59b0f8758f9c25310c8740c4a072f8429c1b5b1b46111f01895e4b6c24bb73ac4b8c42c21312c539d15bc7329045aabc98d2c1a8b84cba944bb71282e8775ed9ce525a4a062d8aeb49c298dce2db34549a2e8f532db2bde12adf9d1ebc9692c15dec28a1995c15ec40947439aa6f55ca32dd9949cd279b0ae3928dab22c92d4e1241eaa9bc3aff236cab0f5e54ce66af3e6a2525e37a5758c429a5de3528c0a3308cc444b6cec3d986f73bc896984b7949d9d16426252b92dc4b70ae254b7582aaec51404dbdaa299718d373eef0ae468f26d55738d5dec693b0f2ae192d5260a2b8492c5973e23712d92734bad4c5973e1984b58572592aae4bb5568a4467bbad36abb142e326b4a5d8446b17af27bc773ab))))
(br 198
(pk 0 0 0x0)
(br 93
(pk 0 0 0x0)
(br 167
(br 145
(pk 7 19 0x310d70a4ec313c0cc7bbc0d2b182aa9315a7496bbc82de0c65d0b874bac693bbdce0c8516cbc37a98adf3505749ea5d150e6fb791b4bcd28f73a4eef5b03bbf172cc4a62197b4de0a59abb49cdf818e2c96dc4439aa2d4e8e4bc8584a5ce57)
(pk 9 33 0xa49ee77cd8cb4d28f284191656607f93972e947f79d31413e2f9d1b4e91a4088e34817386edf38b9aa27b9dd20736aecab934c08b5f361238d2368f5b0571a736b0032d37257694a62e5b2d675274577b0902e71b5d32f12be6a6062b9a414b4d6ce9486b0bbc0af73d5db1cdaa1aba51f15e8b68e3668a4dad51dbe21b1749949eb09acaed9d5bb9c87a3f9030edfe25d908bad4782e4b0cc0d2722ec2f98aa5ae745290fe749ebe62c832d61ae744bb66aa5c8e3587b65ffb51cd979b26af885536e749c4bc351e6dcd7f857a4636d4525e476b7115de10d7bc4b37ed84a1bfebebb7c2ee72da9b7d36156a86b6973005e6ce6c4d3551e2a6b7c62f1622dace6614762e749916b685c4b94a50c45dbcba432935a311a4b1eaae5d73e6b65424966a149ac5cab8323c6b5b8c6f8316e1e35c3a2e4ac6c21b2722e93296f0d628c428a415791282e4b37612d2c3ed84a85fbc6945c2496066ccd5537b58cdd8d5de45c19270adb165c4af15db64590a9eb6aa74da3f8d66c9c45949874f5fed293917840bb64be3fdc815cb1a719728bbfe8ec69031a43c9b1722b173e17979cb406c9d7645d193e237a48175))
(br 175
(pk 8 21 0x18c9752e5f982a4e6b0ae1d824bb1915dd5ad2ac9f30549d4c5733c6e87a721e0174994caa4cd3780cc6de2bb88e22e958eae32573e6deda9eba4c63c5bb5d39be6b74c388f2d2368733dd38d9d02e9643b0429081629141dd90529c233d26df74cfe0de4296374fe65eaa1cd657b186639f99bda55950919a0ccf15d0e7cd2d82e95e54e7680457f78f99562b4ee92ac8af15a7f6160f2ddb)
(br 183
(pk 7 15 0xc42f0e7113d271af19b52b8452cabca6291f0ed26409746e8767a29465ae114a3fbc8fc16d8daeda1d987cbce22bcc7b28a66b0bbc7a6f55db64bb1165146b09a1cbac285d28cf6d85)
(br 191
(pk 8 26 0x73ec131bf521ea74fe6cb9fab7b9cb33ab53d3136d4810ada402e92dce22d2b27fdb2af7dd37232b130456e92f830d1bb4b4fe8a5bad6d867c2a93e62fae9495dbd5952590f55d4e12fe7567cc6b6c5f6f00a1715c627a579f317cac4e16eb4c7e6df2f948f4bb3f90ecf1271d6f3293ce20a2bba56c52692f9c5b65aac5e18149be5805d22bd17982db1a5692610b6d4c8aac022f89cac51ad43a268d162f2b397f31776a31032e9baab90baac825c8cd2639f85cf98ac817a82804f5d2b6109c4afd510b98ccf108798aa6255e7f49c00b3e9ad10b93c6ec519e27b79c467ed96e33d68532a5e4b6d99e5f45010c1e1968351e85c40ae88115ec13b5bc6f53b11df934b59d0d694ad5)
(pk 8 22 0xd943819e95ae4d9ab2ad1796ac6401dbad15b565023aa1e6ce5427d39b55c9ed3d06870beb764d67136b0eda42925bbdc4b42d89ecf6f98a174bb6dbc5a2d20440b065cdac3b64abeadac7b8515de10589bf0eb616dcac5e561ad692b2af53d2591ee2628aef6db05d45a716f768a456142b068ff72dac555a2dca9385aed9fc9818a09c579b45b6eda8359d623fccf5a76cb85b1f2616ced377792adcae47a5c575233cd2eb4b54384946068ac315f096e5a14768afb661294feca6b23693a5cc65ea0cc08e8e996d25d77b233cb2116e9bf145521e3d40b1921e5c67a92f2575a53c3b21cb7c252da95e14addb21c67a294ad0a23c74b52fc5528d7902e6798d291ec9c15b6caa9d891e35ad5b86f862b90b83f6d3))))))))))))
(br 134
(br 127
(br 166
(br 114
(pk 8 29 0x7b44b1a8ee3bbdd68f29ba64dbeaab0c8f6e750dab71f53ca7fb09c8209d71c98dbe1f14ac7222dcbb1c24097588b7dd2eec7d71cbfc273aa6d86c4ebf71d56e4fbb94e125323615cadc277d92d551cb0eac2e8a8e5b66688bbca16130cbdeaff921d6dc6e034b6dbbd4936b66116a4db516d3e27fbc7d5796f725cf3e0a9b42415ea2dd309cb90603fb0df0c072367)
(br 108
(pk 8 21 0x75ef1ca514eb062524ef4c7e630efad91e218c71916aa49d74c66352eebac0c34dc66bacbf411d2b5730c1edd16450a9255a9beb6b6b198d9a635760ee12783ba36678efb16eceb6737b9756d0a5b8cf82fb63ef319146790e391c1a2df30f69ad82ae6230da15deb51f1a7f7483fa4e1a9783ebbb760bfe435325ec40cdf5203930f77d6cba7316d26b5ee7bc5e3cefd7)
(pk 9 29 0x396c90c6b5da33aa7f11a3d6d45dd2fb5b82646c6390f0f475b96a477353ada714bc1b1e48625c7aefb7a53b5d21c931f5866c45d76718e792436e9b6d78b36f0c68e3ef921942526e3341424ba23311770cea90d6e31c7117fcc8d8c8988ae463974f844cf82216ccb3ea91fe2f3e2fb689f390dabaf4182ee3db1ea9ba14867333ba51eb639ebb0bec94c66e39014c624ba224fbd066bc591f866ee543dc3aa8145b49031140f251c8dd070490c25637d8551d1721e8a23295392696af41a5bbc3e6d0a430cd4f09d6e4ac4796953abdcf9c58c51623673e7365bbd4dc963dab23c87b0c443345ad8f4bb248f376aa24d4de975dc7a8f052563d71d2fb7a4a1d40f2fdd6c690d82eaa6d562af19b9baef458b65f0d6da2eba15f1e25d6cdd1b526372d55555a58f4c5864a0fefb25a4a2c46dc90c90f5df30cd2516ab375871cb753d8653fb6725dd2468225887c729c5be655e6e479b10f2323ddc1ad)))
(br 152
(pk 8 24 0xc607973aadaa2b745d82949f61a76516197df37ab6d2427c1b6de9d428941586a48bcbc19f2e0c8c6185aa8ff7a4b88a54ef7c06df5b582fb4fe6319dad171149056088d2a8b6d887b95055e472a6ef4d8d68bbddde460ddea3a5374484878d29dd254d829b61a3d45b65fd72dd8f5faccb49c3ccbf64d4a108308d1b057dadf7a4fb6d1e672fbe62575ae5ed73a3ccef73bc725c38974797ca177becddbc92eacb66d9ef1d2e57)
(br 192
(pk 7 38 0x1166b07a577b5d16ab6d53667bfc975e4aedfe3dc6d4daeef53c35578c5ff691c7d62f19f0bef5ceef6bbdaa79b49f1be95ae8b5591b0fcbcdfb68a141e0f91b7f93d4431afa5677ca7f60b5a2a4cb66f15c1584b42a5d)
(pk 9 27 0xb5e99e4b0463e62f773ebcaaccea7c7157c72ba2ceedf4922e0a236130ffae9172bc0a3d0eecdb07b78d4fe2b9cec32e3d871e89c8bf7231bd48df03c4bd9f727c9b88b855ead21c1524c2a14a1118da8af516f716c1c072b9fe7b849fe4887fc82fd6deac3d0585d0b9dbe87457b8ae8eeeba530551177ec577ab7d9c90c62f490c8262ded2a50bd4412ca48deff450aa4c979512cdf0e655ff87823e71e8aa8bfcb4354fe490d4890dbd0e63be578398d738ae463bca548fe4130e9fc2ba940f24b11ba9974ee722dc7436ef5476472ba1d1fc8f5f6c0c948eb68af6080f458dbe3e6070eea97eaab465e4dd66ba3367f06a2ee720a89eadfbc236e8bac5beb6a897d578857493bbd798e52d1b0c96b74868b374822fc18ba245fcbb1b49ba718becd0f333cce074bccafd8bf1732a352739eda17df627a2e65e303ef83fbd23bbc778fd12332a737784a430361b46212592ef56df503ecd20a21bd5561cde9103875a32cb0528486439177bd13d668b619ba1f4baedb6b))))
(br 115
(br 146
(br 108
(pk 8 25 0x6cf78268ab590a96cddb7cf7bc8e4351dd290e897c37ca97155158ab54255f33dd222876f543bfcea0ac5fd9b2771bba58544ddbec4579f9945b3b5365f6a7ac0bd5dd6fad640e5b0d2e454d08ac034c7795857796d5219dcdd9eda68e5f00b591d2f74969b214ef1a976f9aaca465122d44cd07774cb3bcac8d96af905568cf7fbe503c5784cee50831c8fd0855fe35be4861aa32e5165522bb0a9aac665805943428b58a53066a772f7157dcdbb6a098dc726fdff0e3bcae8972b6296b7c437645bb67bc348c25efe91de152b3194a3f99a014adf5f9b)
(pk 9 37 0x2a1edd44c23d04f0b90fcf90e5b456f1c414f8ef416ab6472c273671d9aa2325ca8ef7563ba5b6a2e3b02e576a20936cf5bfb825abc73b50f31dcf8891d72876d9ad9574cd8462bc2775572cabe4d6fb1986851dd213a099cb9b7defe9887ef0e5ba05ca1636fc271cbcabed72dd86e945b2e3b75583de414adb19f654dc72c6ef8a8b0b6f7c0390f7219ba69ba9b2a20a8b68be5be5a88c3515d336db35c5c86aa882359297d845a43882053430f21f79ad8764eb366a87406d23723cbdd6e43905bacaf7a282680fb62dc2c59de9f61a222d448aaf6f9ba6ecd57b84f554ecac8712b2d1e16e36da3d6a43a9358e446aa8ac046cc8639645ee90cf6aee10689d5be6cbacdddcf78e4134e589ea2f9454b94accef6b6d8058435be6e84f36513700372eb4a2dfb354ee77d39243fcc06c86ef5159be4be52aa85a7019a1da7bdb65f6fbe6581512b1afac872bcd513dd2c2fb1bde46dc3bbc6e6cad4988ca5f6bc8151e396abd3bd94337cc2b026dfe55d2eb00becdf93f1db677490cda33d22f4ec6e22f9c3af2242fd87f7aaae9612fbed2ed18eb270badc337cdc4ccd5115aaf456fa76b64b))
(br 108
(pk 2 1 0xeb17)
(br 121
(pk 8 31 0x7b0ea21396a4e36ba149caeeacf9bb0384b9f2363122eb54f1e1715499b26f2a4d96ef834a5376ffc646c4adf376d949ded7dbac1e1cef13d2708e3a2652d0515bbd7292d52e51dd5748ddfb49c67d4e6b6fcb7ef51364961c638698c6959e10f8dde6a99e6ea38da97e64331a8d544866aa4eef4ec8296f2486367bd2bbadf37633e0749c131091b6553b5e4cf51c31b8b6284122ad09f95f237477564361e237bf68c622355243121121105df790162e01eea84e987fdc39f67dc5f7c6344d7b601c2a18ec90c260a95a349054dd86ca8fe5f3a76ddd7121e7f)
(br 101
(pk 8 25 0x6e944bbed046edf3bcac8e0e3115a56d92c372b9f67de36da4e7123675355f318a5398afaa12b6c156e57475212ad0526e438f18c9e5102caef2949b66282a0737d2bfd1ee934a4c34b5161c610bc696ca3dbfcb3f8cafac8a918479b4af9b58b43a46857d85314afb693b1a3c947316a523b11b80fb647d9bed4e8a00a481c6e9bef36f2a259896a8adbdf207f1d80e0fef6b097edf3153822971e5aa2828a76c15f7f58c5952aa5a4b6d96a0bc769b3ab7edceffb2b882ca8c52fcdbfca2042be325b3a2b14db5bf0d33ccb4549c46dfd914bbd1e73256cc39df0eb6b465fb0d1d792da22c52a4e8f7b496d94fe77e50aed64e90ad79c6fb2f8972aaf1ba7fb72cd27118502b54cbb65e4d511f9b89f2365a5d6c6fb4ff0ed717)
(pk 8 36 0x28eda2edf96c42b3259a44f6caf2ef38a1d21a5d10d82df910d2a38e4d96e97eb355e47ca6a8dd86434568d4e211132a3ada7f555f32de2c96bc890df6013bbe65f88a7f7cb8b6cdfe523ad92d881095ed92d8202e553bbce636e33656c3bcc529d2172b6e389bd92ce2f0e63a7bec0177b2c51c916ee5736c15e52ebb8e90d153b7aa07be58287388532f7be6bcf74458a62b5b98accae0b1722f21b7ed1bd583953f9dc8f4f27f8701e5d79458f188ac2b8522f355a34fe21115e5f311dd31739be52db68792057dbf945c593991b2d57281eb375a4b1a3d158688d277a3d2b19b325792da2dac49b6227334be6776c94a8ad)))))
(br 175
(pk 7 26 0x2bcf45902e2506e2256687579fb0ae7a5591648789e5aace219b64a8e159e6a76117f94255f99ea702e27b0b6cdc43d6985745f9f6678afe61a8fde1c7edadf20fe12b8c78cf058a38cd9167f)
(pk 9 40 0x7705bc783e5251f0d2d4597ca5d94b4cb6e65a3f826b9613bbfc7c95b568c9f42e217d953885791af0c09d2d5cd42e0f8d3b996b373ec349d9d6fe4309c22ea3bb95b56196a93929afed5511f6e5708e85fbc456e756c96c391624258b07e3d84572d060399485c3e9b7f8d62659fce74790265bfdb29fc8f272d930af3676a62e7364172d2973b58262bf1160ff980235be7cd02b4b536629f3939420a9b3952897d40dc67786ad257a8510fe71d4ae34de7ec1ac64a556625b39a4e89822bc0efdb2686ad498ae6fe329b47d5e121a515feced73af28f2da89647a0af915e029bd82dffb45b28ae5973bbd1ee205ac57594865231a606a7657191b3b50ebcb9ca17afd863712d2eb9d27fb4af947a8b05145721057f7989dee21a213e7272b32885c42f8caf2637ce53e06d274b9456b1e65a4ca5d22bdeb1c535a5b159ccde52f94da3c121c7c3b2b1b9d4c4b68b1498e4d16e9f442ffbf9d9515829388774443ba20c28af84fb05158ae8f9fc0362d271096ccd5e58c8d12e9897e15e5d8ee918d7ff625373efd4f9b898cf79ddca25a1deb5c9042ef9857edbcfbc3cba6b2910ba2e99f70e2ead4d9cd1df22b653ecafb65f))))
(br 137
(br 115
(br 121
(pk 8 28 0x6dadfb4ae7d4c3f2192186493de07599664adf5ba5f44b9696c80efb4f12a09ed33c83d2f05674354e0749ddeb36cc992ff905a3e2c910642487bcbe67dbd08fd5381dde522db38b81fa2eb7b5276f948bf178f3aca7b6ddb0d148ba43599b63ea7b546acfe4f80cacd68972997a51abbd8c83c076faf9458e9e77b3c5a16fd4bf628a57ced881e355f207d9a5eaabadbf0ec5ca786742a2df25e994d9e528b882bf12e118bdbbeaf8fb5825779ab3b7727c44e19c8661f423918e544af4249f53885f3554a6a36fd3fe50971a2edf10b0dc490c5a2d22a3f42773e6a8bfbec33d00a9819639229f4527bcc6e20a5bcfe2f9ba283)
(pk 9 31 0x1b3219173ef74e24b03be594f97854153f897149b2b3ef3ea653e1c599592f64f92535a9ef8322e6a3ba5a4f8269ddb8854dee416f88b64070e75008d4ae6cde42b6fad883860192ecc97540a9238a513e570aedf92a5e2805797d35e8cdf82a4ed9b344eb034866f81b12db0c96a2c2db2d3731917d913c82692d4e6c2db6f9176d96e9725ccbdb6f9faee3f9bf8f0d49ddebe27b09c5b29445d28531c5fe5a36fa3f995a482ff7742aef7b41483c5fd913d85d51b95cdf96efbb669779c5b2df7b59e2521c6db5b10515c2a5b34b0affd9b22fa5e2a4659d34c9090d3639fd220ab7634b44a2df258d78ca482ef61056c856cc45ecc35a55f497b545dd6cad11f660a4a5a45e6d1fc6d7f8168beb0a49a8966fcd968288a3fbed24d56dbe6017d9fc0057257250521f6e2e2ffaa4dfcc978fe1afd0d5aaa25e719b7de2fc1b2c57a6c9aa2b1f))
(br 171
(pk 6 24 0x6367a0b8662bcbf75b7d2700f30b9969797c27030a71a4eef2d497ed15846212b6a6cb73f8972c92581d17)
(br 166
(pk 7 29 0x14c0ae51a9d3daca7a3615cace7f5d08d7dd1c8b5e847469b24ff31dd5a5f297581d141fc6307252f259ce3c8f8b97d2f32dfe69039c4131658ca4d9d6ffebe67a39490d45ca34a1514fedea73742ef06494961a5f03a2e7137610af3f8d65ac355dde8a93617742a3749b6896de0adb)
(br 158
(pk 5 11 0x7caf2d9040a8ab456df3124e9e7d8d168656d)
(br 176
(pk 5 24 0x52bc83fbd585ed74265a4c19038bf8b8e63e43ae8d566f9479f56b19196be2bb9d4f03)
(br 83
(pk 8 31 0x179a294e751885dd1137818ac572da9f24e213b6ae840e8b814132325f7c94f5ac54e528bbec5646bab26fbca3289132b246b116e828a4f5268bed8a30eabc6d7cd5509377cf9d52894c5790cc7c73fdacd0e199cebf55a9f4c114ae22d510334f054d9d4bf066f03e07f65715fd17cab3881d29d4449f375172d8ac3e2b9b8bedb53179a794f5f7c536db18d59c40c6d1b80528896cde2b15c82df67)
(pk 9 34 0xff1285af47d9daf52665aacee976c19738e7fb1697df32bcdd0bef61ddd243f94d8ae1ad6358976d9d2f8832f3ec6a6deaf684bf62a0cb9df25e4ae8f5d0afa781b454c277cc8265bba2b9a8ff1cc2d1064be1d33df2ef174ae7ce1c1b367128ad28d30afed1765e5106511af7415e899ef937a1cb4141fdbf2e5f8a20c97d2ada6f0507f612ff9f19920745c5a2d6787d360fb3d2184e0755ca3d1be4221f7c9a5e849a3ca84708c5a31d088d7a36e8266cdbab598379c6b2d0eaad66926ecb9d665b6e1d289f17e24288ba4d2b78cf1f615f0fb6ab59a5ef16a8d3cf7730954f3ac6aace6f7a25f45ccf3515944ae6336d068946aa67a95d2eb4620e658965eb6b3a15f192f82be9e5f03e106ad697be51fce169ccbf4f2fcea2b73a5c7d177d80e87ef29b55ec6ef7ca52f96ed9f61f15157f6e77797c4b66f90aba486138be35d3c7ab922579eede73013fb55b38ab6b2b8ad2c314a5fa4aad668f43b88a228914a138444b0f4f45d24e2d6b692575365f854141fd)))))))
(br 146
(br 119
(br 102
(br 180
(pk 8 25 0x1da277d3754653be65f477ae92f20d51d547b5792579658363ce601da7d44b842951a8ef0ba2835ea3138776046546a49955f2545a29b5cf8b49441bcdb8beef3197a563084e9ebdfce5ae7d94c2be8b066db192f3de2a0b3ea14865a77c5afb9da476e33196bfdea81b47996508d04efc9ce4f00dcf8ea3d0378467c90dac25fab083d56c41303ca7c905298e2ec8477acf2f9250f03b0850ec84e89e33f2a1381d8cba4e7f0a384f9da07988f81abc741adb53b297dd2077317c19b31e40db2c599249040dde486d545a2d1)
(br 172
(br 174
(pk 6 12 0x19e357928d07edf4eee93d1b2bf674f76cf7466fdb0af91e3c5e6ed584f6331a6d8287615675a5aa25336880c8e6a8d458cb34af8d3f74f)
(br 204
(pk 8 26 0x3cb898796106b0b4fcca34953c1a0da7adc565218697383486be2fd2192b2ce268c83c5fc4d051451d58e170bc2f9cc9089a1dce8823ca9c277cdea23486d51048a6d279560d6abd8e364f17a4b04266953d7d6d40f454955bd4e62b73e53ffcff62653cda39f3b0ec461c81c3a2a34b2c5f73823b065281f851e5b8d3e656ab94f9d4555a4ec8cb0327fd1ee51b9c6f48d2475594f6e348cb9f1ab2719184a747066d28cd513c9bb74504dd3160376425c2a39b486f523bd17f0413c7f1192719f960329f8214833955a48954e131a41353c8cb6ca7e1389a3d6fb560aad24abc0f5f8f61cc28f03879a48e80d9e6870eb65b5559fb)
(pk 8 23 0x9f03806c3d1703dbb5396c81ee177d60b0a431499cdd9f65f948d2ddc0f10e8ec2f9d138f0923d957a2f2cbab8f6227d38e9e8a6973a9d2637682b76558418c6c17aa2cda13ef2e7616327bf2d2187b03d3bf8bd2893a66aae657a44f559eb9ce1761c6c8a1d5e53b2b1d453cbe94dd9c9828fa7126b48d33b15aad248f7bc4c53d8c729303c09c7b4e49d0687091d64658cde7ca94fa262fa2265303c2774f24e9c2e0ca5ba1971e483ce2a5653c88b1e52741c838b11b89a08eb2db7ccf456c143a2a4aaef27cc6ec0fca8bf0315b298d1607aad3e5b207cecbc84d5d6a2080f4f74a2cc3f661e7abf512f315561b5788f2afa58dce3595ccd928d85f335d8e4ce3d6a8ddbc8ee93a13)))
(pk 9 33 0x81e52c5f606a7b6482e755514732adce8a0785dd34a9e61d929d49171e39bd67916a30fb09ed9ba7ae26cabdd6e926953dbe0600db1b7a98875447aa5b28f19f554a55cf4a3495b929ba90c82a724e9bec2c48b8f035559a18a9e81b2fc592fa768b86af0a58a9e632e65f20a2e536c8f55aaa6e81c132fa768b86f219ac5575a013fa51cd8c2be1b765ea0711b9a7d2b36548822ace836ac41ca93ab8b7a4f98498b2c7095bf5712838cf06e7c83325a997e4c9a7cdbb554bf399422caf251bd473161290cf57d941321e41e074c96aababc2fd5eab20bea2c5967526072db89bdd553da7309554d96a930aaf2f56c906aeda969eb9f9217cb6aea78bf673d04eb129f956e2d43cd2b24d95aa9fec00eab571d5e4b4b57c9ec50452cbd7eeaf4ca39a40e03ec868dfa7e12d99e31ab49196e6524b1e450360798bed56ab96a679294ece55ce1481f2aabce6bcb9ca36132b176f18c6f55241309699c2ae71d2fdd2072577595f24ef6d451e4f)))
(br 174
(br 163
(pk 8 24 0x14fc2d93a52593434f5f4b65e6ac5db324e9f1e18c7a91a15f08b41c62f3a3ab07f53cc6f4a413abe185978cddd96910f47904729daaf23605d83ca7c5a8d04bf7c44f55b3a031a43c9381375d23429526522fc54690ab3afa92d7649a602f2d5a6cc20d5f268a7ff4f09e49a080f26a9eb38f14d0365f691c8f52b3fbc490de1d0ef18c757f34598e4323c9e9da9e5918e3cb667c5)
(pk 9 38 0x16efa238ef06737b62cef518b287349badf07fb3254fe2797e8f1a2516deaff1a73158b2df06648d2f50ab3cceaaa0e946a6b78e625bab020e347d9bbcd96d51e7392636fb5635ac5183a34f4597d06c9a23fd0362c97ec7f4cd1ed494864faaabcbd41bfc92e6ab1da95451634558df9832dfc243c318e0bf65bbaaecb5065cca44da487a60526df5b413c692ff9797d536b3e8ce976439b7d9fd41b574f450ed3eb2f1adaf51da8c99af73e958edc2ce90f1653f8f81d959f78b2f9236679b3a30adba77bfd4636606d9c87e551dbdc5662776355d79558dc833027ac85710c1d33c87afceff506bd2d99a52d23b44e7bb542bb77b4fab32bb3d0079564aeded7b9e8afbcb724c694ef23c973082bf0c85251967b3de59853be2caec3af9ee881b1d297743f83a3eabb672cd9d35d807ec9f3dd1a44e338d0326cf7ff8d54b4f0558dd92de37756d07f146e6f5158b243c953fb3a0c8a80d5fe325613e7b263b33659eee9ba15df27f8abe14e3e49e95784abbc82f164f6a3c67a3662437a4ab74febe07468a9566fbd03208ad160bd6ef95190f7d45c641d3e8aed7c6ed3024aa6bf7a9ea141fd851e3dc64690f4559b9fe9))
(br 96
(br 180
(pk 8 26 0x2fecc3b8c2a5fbe4a53f93e6290d955563243b9c82f48ff11ecc84f77a3de5ea738e8d2ce2c8b0fbce4115cdbe2773686d990eec8aafd6336e0a79bfbb2c641def2096e03d577b5d2e3b3541fcca90cee5d3d632ab9aad24dbe9f5a41fd85ed039aae98b1e89c77e77f8d332be5b96fb344732089b4c9059474cd39948567d436c864580f3d5f1dfe2610fef68558cba4b30bf9f17e28e7f190e58dd92886a9a9ffc677e9cc540763ecaf9b28f9926dec9)
(br 103
(pk 8 23 0xda9792f34feaa9df34929d36e26a261e89df97953a8e39b24ecf2cf5b813370ebaefbcc451491a6267719264a3fec89eff45e124959dfea59b1b9a6514b353caec87b19cc3514c5ebcee92cf193fd258c8afee3c6fe3cb213bbca1d8daae62a7a797943b19926794fabd7e23be65f53894acb188ef27a9b599272b58d9ef514ca2c7bf627aaa45ab9eb2c649f53597e8f59b098b2a916784a7efdcec64be2af3657c462b632f553f2e304b3c94c2a4d69dfc86b456fe6d44cb505ea2ef3e45657951a7bed3b4f8ca794ed24c5bf55e7f)
(pk 9 30 0x7383967f67d8d22c74bcf3eb740fef294a29632735177b64eeb7478a3a6284efb3b86876643bf197abfc2a522b3d165282b14a7995bc900f153e056c120c54863928c417aa674f3fd81c8a52c6d4c0eb70f361ef92fc72b3c651c3bc57aec86de516df81c3cd66f535503d851ce76953513bba43420d9bd3ee28836fde159dea21d45c664957b10e739cda826d649263f79ce9f7cae8a74d949a5ea3ccc7861e53affedcec27dd988bfb07164c2ee7dc54c83fbe4c648b8474e6539ea2d03d1d36771a7df4a5308751b30ef995b727cd2be6339d1e55e4bec3516a4bf1cb24e311de4bcad42fec94672d21bd57955d32fb5111b7e77e34106ddfd989b2b45a7c006caed1eb7c69905e4a1d37f21a9a49429da2d45b227fc8beef5d6b0683bf673294539634bb9078418f47e937f844f6326ccc80eec9ea08fb0ac7c529c60e84e6aa2af8bf6e1763c955f28778b495e5f67daf93ef91fe07675f281e94d66786aaf27c6ffbcd6bcc7acf192664077da6526ab97f29f3169e2e9f7b2c25f9cb29d9ecab04a31597ca4476df88d3b55e7f)))
(br 90
(br 186
(pk 9 24 0xfb4d91d7c0a34f78d0af6c52317da7637336f2e719b1fce1a4f333d1e6e9379539f632c2138acee6e3dfbef0f506432f247e7208533681ec23462463dfbab882671bfcc49bcae8bce12f9ced61e2fdb47e8d7e3bc1ccefb47bed3c0a52296b17f1e73028d17f8c98f9c13ed9f69f9d767dc51a54c32a273e6722ec9dc5ff38320489fcd366e931eb711946a78f688460e7d97fa4231bbe3e633d03ceee98fde6dfd91e3dbf33b1428eae2b4929f196f9dff57c545f8be2707f056d98cefb081c5d610663db215df7956bedb632c2237c4ee931c5d2fbee9e53dcc5d73807d119c14f5218da15609debe5d6fc196d8d2dcd76d965fcb2ccdf5f0762832318f3663a89cc521d3eef2348e8bb66fb9f55ce784fb4f157793d92492990c527206d59194f18c7becea5f30c935d854a482a399)
(pk 8 25 0x2f237e833255d499aa220f78cf13b082419a658cb3d84ce3af9adcdffd309e88dc907719452fb9924ab3d6497ca367a29268adc0361049f55efdeef997514135baf2934c73e1558335f1a5246d3d0ae758cadcac8e1197ad2e90ccee4f937f48e568a995ba4c865999aa7039ef7a9e9fca43ac60adfa2a4fd7c42fdf5454f0aaf21d098e7b5653f9f23fcc39410660ce39591cd60b87795b2a931cab6bce834e7ef20f4819fcc72ca99e3e757bf2e8cb7a5b22c86a788cc9fb2cca4077f89d16435d2929fd877c410a9c4d4fec5fcd8e71c2b6f89dcf9f7f17b8e5443de75d5b9cf25f4395bc64c21ad93ba9df67a92373e574c37591ea08b7951cc29b2d7331e73be6fa99db))
(br 112
(pk 0 0 0x0)
(br 204
(pk 7 28 0x36c55e65f2e4305ed29fca6aef5162fd544f2430c9b3ce0d1d74b6c7bde3118d5daa3177a07875f2330a83b46bd6dbbc2a0e3bdb24abe337e53fba4a7d417f8cd5dd25d6d94d319a1d2fd66f9c20951825bab70aa7bedbe8f)
(pk 9 28 0x13eca2fa3c274a4685e4aca5a4bf47a7fb32ce642f8746f485319a2052fb26a43e7319748179d451e19d353dbe265ce94e77312db9ce8da9933be064e68b6fd3c8b7d558886690ae67d6e813e764d53dbe344a99a21f64e32a7a2d949f4fe9b8f2901595dd93487894e6d2a2e753c794fe4fb7d4ae1264bc83b084e996058bdb1794a2b02af926653fb9d4c255fdb53dbeba73928ad45b2926334ccb7db68b53d6a4864a8b15875cedb291ca7f5336f7c335549f53d5651fc8d9632264f9afe1e13957c658855e6764662fa43669ba55fbc992fc0f266af48641e73254fef90644f7b4d532d9d74b1915c709f7e476c9218df523c78232773b70f5117d8da353a3c4f6590d1497651fded355d2a6c662c2facdea98d316e9243071a79f3bd9c6ab7643c7b1e3d2b37514735ed58abe2d3bb73bd8ca39a6488f0cd541b3fde4c646cf7b198b317480e8fe736729793d9917eaa31a62b23e4ae98c9ea8c29ad0447879de4bf64d598268b55c82e72fa9ca595fb)))))))
(br 115
(br 108
(br 155
(pk 7 25 0x53b94bfbdf2013b8752ec617c5497f433677a571d9d5fb32c679291b4b97df62c96af9630307179ef8a45992f384efa231b8f251dd5af967b8ed854532770c936414c9ddeafb5e5969c8645d553f89726f2baccf04c594fe4dad5e5b2f5ee8358c1c07f4bca506d136665ac0c80cb494cf7d88c866b01dac9bb23eaa2da21b2613ce9a7f5b)
(br 176
(pk 8 22 0x995e4826ed6e6aa2cb7dabe6ea0083a3a882a1bcc84f01355f72186f2efa32d16a2df7cb5e56e1981d325e6380698cb28813a6453272d1ca6cf2f9aaf77cdf4af0022cc8677ad5f32d654ba7f9b24320833a15175af2db40f6313d169709f844167a7f2d2fbbc32088822bf607514bc2385f4c32620cd80e1901db2be00b1f79fefa97a6c522b94ac33f2a973fd33f6d9512f815fb5a29fa695a69fdb55b)
(pk 9 28 0x3bc568fe81ef9256752f0d32dea6ecd210f15785c15f326dd5d26b02cb9967f1ac324ffb603918b4d3444aa6fb359d66467929aadf7581c87690c94194d948cf5a89b1d1659d6b0af6140f7ca7f15a6dd64aaa9d40407945a83aa5945415e5078f1291f8688264ec5a81e51da81a6df5f304c74a7840aad61655f64b67caa808cf53520706bef2bafbc0560209af23a2dc3f632e6c871a7da6d10dd20cbd587e2f980e4668d6cd5075adf26197c6367bd2e51c2cac66aa0f121b085794135a41e9fdd64a52e921e6a8519e29df65279bbdd6a2f93576c294f32533c0c19a08da6a96c0cb5813d95120f14de453d732510eb4a974111854b66ab0bead68cbc964974d86e53e59e099f35e76c19cc8ca4b2e03c2db0116db635a53abe66abeb6a5aef6ca8af22b03524bb6e7f979132bbcb4dd8c1b7785d326e0dc753603ca6a96d6efaeebe681e2b77a7f7a869698c0e2def0d359f40d481667652f0a664af0b4acce86ba52f5241e6cb491b16532ca9fdf22a3486ef8eeb2850392bed2f0a96d84d72e7c82bbc340ac25a95d219148cf154fecaf905db5f)))
(br 96
(br 180
(pk 8 29 0x8204ec9e921cc9d642a31bfe072a7f23facb52436913b3ac93c41e93286b3329f132759933a4be344c9d648c222bc21d64238689427584f2bef14ecb496b36658053fb1bafbab17a3dd53dbf32431f57c829267a07dca9e645f4a26da62c9927865cdbda77ef365952f4c65cea5c5490dd5e93a10ac98d28efa35842b2d297ca5d15868916fa2b237962ccee82ef0d4b9badaadccf292d7d7cd2467894fe81ebc99482c20777b570415b2dfe2330bbda27a492e35f10aa4dd2c207f5)
(br 167
(pk 7 31 0xe2647877dc81c3aeb2d8f45279f5a4f5f122cc882f8f4ade43087f781e226ff7d6593503c3a8fee85f134243caeca14723fb5a53bc0e4f164b35228eee56e27877a453322946c90e28b53f36019f7a494adee54e433924377b3497cb91c6869534a4608fbccd25af2524990c2b224bd3e46d144b4fc253ccd2438a4b20a5c953b2d48b525a1a6bf9)
(br 161
(pk 5 16 0x1f374277290d0cd16f6a5dbecaf8be44b3266ba52f)
(br 192
(pk 9 24 0xd636904ee25f99bb25e45ee90594966b90c3b3235fcc1d6f90f47f7fa5d6e981fb25c69bb7780897487dd8b3ec03bbc8bed947990cdda63b21e93159a64580e9f1b8cf8e4dd917be2411b4eb0ecca5cb5df21bec5ac149ffa5eaa9cb015ba7f5e69e008ee80adaf8b898686b233321be643c6f24459932c94d2c2c13596bbd16a64c83a5df69fdaa14a5daa8aef45b053f8f53f1c2799479105f2cb49c56153efccf90d3faf25aef7ccddadd1c3517d24929e9765eefa8ff6c99e4a5228efed0f779ded29714ad3be5e7db2fac867dfcc5cfda5e459921eb77cc0e8b4bb54931c34543bd8ccf9b4522f7ccef6ed2fd925355849b3ff0a8edc4c9b5b7ad62f26ec09852f72d6ee3b6fa4cd66a8d22a011b41c1d7cd2ef967f809f17a7ce4fd958924b27f223960dcadd793d4b8ac844ac6509a78e5f35e51f7e6112b5bbc138cef15329ac969e1e56b898791a9fe6c90c26285a6b334dd81c07ca9fd86e51422562b21a15c75e53e65617d855c4c563caf2a5d212ecbac90e2b898acb0a4af3324d8277e2357fd)
(pk 8 26 0x222cad32d9d749aceea8dd60ab3ae959b3d36358d3669e53fd4f4d97da9ca3fae84a1128fbeeb3bb2509b3d082b59fd8b35ad2f531b50bac4f243e94bc54243d95a3422934c33acf0eada13a4fa3a5e2b26742d61f190c3a81e6842a4a66ad4ec83df64f9b2cea9dea6b32ccd67bae9fde15e1053d0be20119e1fc822915fb53d859527141545299711434cb5f35a9914d74f33526e913d87e4526cc8653e5e4f874aec34a5f7de15fccfba629eb49856d54b9de4f8af094f759bfdd6b326a3625d0f279f61566ad14c574fb47cc8bd94a77b58014b4f117de2ca07b7ccf49866f989bef2bb31bfef6a857796527ddd3346b97073088a3b21b1b5e4a3075ad878f7ba6924f28078ab599)))))
(br 118
(pk 0 0 0x0)
(br 90
(br 186
(pk 8 19 0x3790c15bade45401071a5acf439fa02415d65a351616dba109038d76d6443735cc828015cc868a0a3714657951de6ffcb3dfad3215ff13bd6c8659f371f19977243512085321cca28dde9bb5e42613cdf2cae76308ebe5acd4415796fa38ac8c65bed2e09c2db01d7ceb6b164f9646773d1605cf89fa3edde2a75fd5236d4b65d60ab328e645315790ef6623631652e1ae8584227f031434cd33c19056352bcbbd1fe3bf2f26fc4657f3)
(br 174
(pk 8 25 0xdc4dd3c2bfec2bf9a7f7cba4f4e7c33fa04d462fba71b3cfb2f99666a5e8a0ab65f6cf7cc89d511c3dd25a93e4f3ef1ba2af23be6c57959e88d04e93aa824fa4cf5f5792d8d09ba7b2cb32b15e1b965148bd27d8da63bcc3d7f218be6b2fa535b5e4327d7cfac479197144c878dcb533446330ed12982cc7a2b9f5552f154da5dd27aa20cef8b3eb67a8e63faa24fb079048f0c8262f9f69e2bef6b3e9f7df3b1b3de32cac286788946b351d9dd089a227ed151340493f33d5e52f759451e6697e1a51ef7d96fea9e0658d2f3ddf2fe1)
(pk 9 28 0x1bf1665690c342095bebaf7ef2c19a7f22009d65f304c11dfcc87a57793099641ea2e96d944685c89dc3c4681ea747995e4932e8b4c13a4d864a16da9ba409e17582fc764340fef7cc977788cea7cbbcaca77e6d8aa659e209decf49c13bc7b2fea291ae9ff7bf9903b086bbc8a07addc4c1577304f211da1a7f46d33a0cb08682bbe494ca785d2fb02e0a8a2a26b5adecdf3346fa359bf134c6636643490aa64b7d63ef7afc5bf91f2f7ef41128bba151e54cbf8ee26b73a93ea73b9ef7a0798dac6e8af9a0a7f18533246e77477d6fd463dbc845cac863813728cb35b24a43358dd2e2ca9801a69f03b19a3390cc25f32209410a921e097e9fc1df55e77c659b24513fa8c88cd248c99b840109d27d8fbc7cc664f37d51232236e32d2e90d27acc6d7677b1987854fe8aeb05c63ef5f83cc51d9ef9cf8af3d5b92765f3fb3ba636bf88bf63294fe97054bc1951152b8f)))
(pk 9 30 0x6d8f2fba0af90cf2d3667a07bba690cd3b992653e486ea4c83aaa7ccacf9a6e2c5e4753b7cd16920988c4fd90f2e6457a4a07a5d161a2b8f2cd25162b75adc34468b4490d32f45f298efa8dbbca8cc3c79659cd966467a51ec9aaeb6500ba7bc4799c13e2fa0822a6e3aeca888d2ec275b5be95a3adc238b1c86b8b27df3617dbeed4684412b2bc30f9b0c3f6435d60b362bc134125fbfdd1baa72e0d15f2620967c892acdea4bd7e09b18dda4b549a9d3c97fcbad2e2ae925ff4478cc4d8ac666bb7d36b4c9fef1052937f2c2784c41371aec2badbe8b44145b2d2ce97ccb1bb3647f489e8209b5645667be59abdeeb6f9e4da82b73e0149a20accaf531571da2befd9440c82bbc66b2c8e190c0c826fa923083ad745160eb3c8e8b75ecbec13009d6419726daa064e447b5a924f188246442215462080c958022bef04dbe8a5fbc8f28e391ba6e7635405ef2f9bd5a6c804d54ca21a3d1600a8a4d6e45e5f4c9ab1c990ca49e8669d8ac9b51a07be624027dedf90c3355eaa8ad3b5b)))))
(br 151
(br 103
(pk 9 24 0x1ac28f2d4796f4535d854d6a46f5b1a48cba738a4c2d2c3c130ab6d6662bcb291062f5d99ec6489b35645e796487cf88fab13a2851ac3f4f0c42c9a6558d77ce8a33fede85d32d6604eae279d521850fa9e5f4d9bd7e29e31ab55cba291f07cacd32fa6cdf6041a15ca3832ca8f6209ab33df622a7d31e4bcad514369f61aa5bf5641f3588cdb6f519254f452d42387a203e342b6d157928dd08163c1f47bc2e0fb596ca4b506d3309661f452958755c9651d3ca7a5eb951d9e869731c4e12f6d4f47a282af2de2ea9e1fb027b5441788c15efcfb9921ac0f13bcbe4b02967afb34acc1f47bedaec538f5247c50e6d6521d5f8179aec28e26c4d7b225896196ca43318fa29c4c2a95089a0529e26bca3ce6de164bf285840acb2913c191a1ae432fd6b239613579f06fabe10a9aca4bf51db9d8c8c558d088fb088d25cfb60f9b646a34a6c823b24aa4e61d3679f16652c44e0e7286d227390c087f6bc98437e6dc612e3138e4795e5cfa94bce6be1b2a48813a90ccb5758a19e18dcc7e1197169e486123caf247c525a3c91bfcaa312bedd21aa228dccc74f7597d3b2eaaed6651368a6d7da91f08b9ce751af2979183)
(br 87
(pk 9 27 0x90de83544e6d9296fd1e1506e19497d94b651e6a9dd72bc916d82525d2fb00a6c467a87ab4a476e97594a739cbf3a88273613ff6503dd367575c8cf4f8c63812c5441340f0cd5569547ae4aba0c9083668f40f39a8ae8e69394d9063cd90c02e7499d45649bf71149aba3c9f1d0ea41f571174b09a136aeeaaa1c9f4747de49206574136550e53bd6feac438d28357104f4244587975d3ce5e6ac4f0cdcf9191c8eb9ab6e8524301c2c50351e7720efd94ba415590797e153aa1ca5ce5a866e7c3a34275c854529dbfd96f9baa7a4fc956db0196357519bf55c149f24e52e8f9f9912af14abd3c53794860c0706544e6539a44f749dca4e75589e0cad4564533655c7889a34a064f2a2340ea93815120f40d81c4fdf0c54e11cf8fecbc9ced65a9643ec4e9aec1953147535979615241111e617ee6c34f0ab7a8e34f7559e54f516c8a62b0fc8a584131ecd88907be41a149311d90323fd3ce79453a93eca7291aa3568af933cfb455e50475452c94655e5db1f11d218f93e22aa849eaaedb495b)
(pk 9 25 0x6cb08e6a77aca4b47aaca318852737ca43c2a72d594a352abc8c63c55d4a4353b9cdd851154a8a3c968e5f63526592a43510d09f0857a8c5c874e04bee767a8829475711e538521becbe5aec815bb3e728a3258e4354e297ae7956f0172a90cc4a55ba1123e430ea8b7ce65f452ae6782ec8dca3411950e54eea610a11bc896e26f2c821152a1b5cccab7616643146136f1bf3e02e347f7cc0b805572512d4efb7390f250d55c2aa3261d3760ec518c868e0cbc9f305695655be6ec9b6da35d1bc3dcaaaa05256152c4e26e612e1518e178f1b86fe2714756ec3cf3e31bc974db1ea50ce4320979613d738387073c29452140aba2efc8948f53b1b09cdd0b21895461761f9f0c803c6c675e918f2d545b2eb18e3ca333ccdf93ef288793c142e695cf94a97e518644b62f17fb66e8cfaae5d6b18dbcd6db1f6dec4190cb6f04d1c4f25b2be41911c2155b)))
(br 155
(br 103
(br 96
(pk 8 30 0xdfc7d136923da5dfb26cabb26dcd6e775301f9a1ae77aa391edab3921c3b36b79c2334d973a9be6434f91e13fbfa270e7f8370d108fef7a9cde5a381d456a9fc17979744d0ed6eaa942f55cb64bfde438f988362dac5f2d9d9d525a1cd97424ac3dacc36e35c5a76ff225caf22af6fe43c3c685888b0a9d6e9dfd847c725be53fb2acd2e62c6df97dac9f2df0b3a31fb1779a56466a3d570cedced4ff6bef33ad9c243fdc916b0c5062dfdb4b6e45643e3785a72873584f44d4ebc9dd6e734ac87cc297bc2fb4a5ccd0ea88686df505e65b7e785cd57f912434dae59d5a8cb53c52e4ee2fb55cc1d8f2f)
(pk 8 22 0x35432a570acdf6669aec0bbacbf6cbbc30c87de6bb512e832b4c234a30195aef1f1ae3d790ceaedf6e74bbd5bf23c3639dfb2066af0d60f720ccd5067081b453b6116adb647cd96170d70efb658872dffb654584ceb6a3ed41afb8ba60d2cfef1a63dbcef16e1e28876f7738548d988d2fbfc31ad064957c35eee71f7c819e84b02b5019637907cef0d3d71ad6b03e970ca8c75c58de92bcf79d4b57f8235509486b35cbe5bf4d9461f6b8f21c87198d22a62b5920f307e467c22d8f9df57d30c5934ba67942b31b3f8bf15cc7d8a8b6a768c79312d1f7ce5))
(pk 8 24 0x24303249a317cf570fdac59be578d31c5a8bcd98fe55e1c6ccdad88f39ed5d4153671b791c4865797df1152db542fd7e7f73a4c8b2fa4ced6f9cdeabc86b5857e117dfe2df7a1da2d84152bfec1a486b59d7fb65367545a4c158e5f4a0d3ba1f00f3996b73b8b70f8eff6b07f0819752ae0fefd17f61a709cd21aae5a1ac4ef0d61947be58d6d6c99716c2e7796038370c98ff1a8b5cb0c930a7cef61ab1acc4199fc1a122c91f8444133baae920cdf692b4fb9fdb545aaa16fdb15b16cfb5a46cef61e41e9fd6d7a9a7badf16c7f121ad556abaaa46d87904c7a116f65f207e3d56fb5542761eabe1cb4c61065cebca7f59c792a4c0c9f7cbda486de5a0673a978de5797ce7143081a99466b92359d5598434193583bfce68a97d1))
(br 103
(br 163
(br 192
(pk 8 30 0x3a5b532d8c07079656cb364180369810a36521e4b6d48bcea45a42bc645bff1d30f9775e100c7483dcfbbdcd3269590ff986892c21f6378c24965fffbd5d213a6bb0aa5ece9c087997e2b26f095b30f0728407ef6783cccb87f422d857256a33c0c940ec36611319fc55e92562bdcf9ea996c90cb78628d92b0770a2f384fad55532c27caccb49a6f33a3e612786be611da8da91753d2c9661583315e77e116326ec57968df604d766322a7a498ae9057854e7af9f3e496fcbf870c6454197f4cdf9422798a53e63e11675bf61daa9043c196adf8b46607253fe5ce6a5913a79cdf959bf2bdacce13e4b55e69339d624ac3487a655e945b526331df9f36b18ae957bdab)
(pk 8 25 0xc3e3abc97eeea98340a9656f140bb0f5353a94fe6b0af2a4acca340f2d96a1563695397e09b1b0cdbf0269f55b2af2a6b330521826e9630e8bfb215f74e7daed66e755a4b1b5e5bf53525e4172acb07f7890cbf8c0ebb42b2fbfcf59d07765578d2f59910d9d156908b09646935d95da917e2cf74060392e7cb67a5d0f80fbd4d0e27833ab60fd2a0af28cc4a59d33a2197cd778c2a28c7d0f455a29a9c7cc50eab49db088152fc7d48a5691708d507f6d0f049a1ef196ab21109c1e0fd385641173965490f25adcb5060ad8ca9d4add9e65d9211873e655e59ab00ec3de68557974f55730c3b7edb90c52a7495b99a065ac47cfbd83cb58556342fccb1d0d6b21d2441e0cdeabc0e1f18f0b6af9869116070b1074b2487bf35b4a5))
(br 171
(br 108
(pk 7 22 0xaca48babd6b2d54a53fa3af2567af9b6af530d30da0c97918a5d6348ab644077786a9debce33d85cf8c9ce9fd95bf632d616e0cf4c5d4d2abc3331acfa7f179ef2b229d191d4621c75de445314ac133596d7c55e5625222335a894a3c354c4f067ced591adde5f0982b5f039bd9d0d0ea3c459e55f1519)
(br 96
(pk 9 28 0x756950d26d68462ee3769c4ad60cc0ac43ab96321e68f379d63dde51869bb385d4e1317c7e51c2ede9fcef5a2ce3cb54e9fc66793bc2b8f23c568e270d9a268271bf7ccacf2a73a9e2f0da750ad3e4f0482b621ada99d7e2c55ec6dce701ecdac09cadce4ff346b09612fdf26f3e6ea24ec58a74a8beb412521528efdf9dff35389e71e4ed4a386a2cee45a7cdfcfcd872df93e0aca40bb19431e5f32d135b9e462330f63dac62b4635f5136f17cf9df9baa7679bf2794ebb218a416db8dadfacd0e12566fe439b8a610534acbc353f9ac8c4f89e65390f7e7536a334711624a355e45bab7e567c969184636d38644cc2a7e625a7f632aa96a979680f954ccf75a3b12aa4d9d53b4f3486e26c6cde9fdde5a8a67db9f28b2fbacb5ac49d30b7988cf4b14c518c862f98b58c77e77ad4a442f949a531d9df7336258f2dcc5bb2e58985566ee4c2564aea1e49597acf998cbbc4f47b2a9bd50ea521d387549d0acda47c864dd8be2c87da8b1795b1933b21f3460f78284974c515a554ecb1cef1155cba90dac90c90e3c6c9)
(br 118
(pk 5 16 0x1dd2475222308d5d79316f30e321bd7d1e5a8177cb19c612b34feca6b30d813d)
(br 204
(pk 7 26 0x51a32599a428759352f4ed8cee0551a3d7e59b2d14dffc94c4a7f39b9d16d4c681d4654957632467a86a7f73b5c389dad093c94cee8f6226c148cb9d5569633bb07a3dbc0759ada6940f7a854a36302ee77c9dca54c6352f77417ac6fa71dea4617381d7e1d4ed1e22dab79ad16b31e425bf31674340b96a2a5)
(pk 9 24 0x2513659b12ebe6c0a3d21b9f4f314d3ce496c43b4b07a3d4ca37c974b6314fd590e312977b7e959488b318b9dbfa65b29c205cbe32dac4f3e7d3fb2bbf3aec7796e1c66189a53cc1da67b433b31db2f14855a34a4323cb4147973e05d2a7f657797d365babc1d2e8293c235597dbc43f79ba290ab35114ee72d9a557a2c0ba434f31e2f4913e998594d65b13cdff2328513d8cbbc66a54bc9790143bde5f19a7f067f205c60cd556146cd70e4a555bc81e113756d5e0cc2def8735929be88d2a43421996a4fc388aaf37975bf21d1b16e953bfbaa250be53cc094fed27696a7f7c96ace9a165b9c2dd5e0b8ebba7f02bf121af2a2eea497e2216cd2f2cf192935b10339b0953635549e5e5f2b309d13c13de529fc1d5be53190ead07622655e83c632c79c8721f0969492d592196ca363655f98c83acb6f1df0ed6112e919376ef5e4bf555262e3cac0ccad6643ad8a02a3f87997e50e10abd495159358ddd73a5e6b0deb)))))
(pk 9 38 0x8a1287cb4dff27b95b55566ddb92fce025adce8b2f8f2dda41f457396b3a87889b9f39f9228fa41f35ba4a302b48179c4f1988bdb038d39d2434b7ac2f2de565a5bd811796fe7cb7098df241f198a30f91fd70fde1aed689e5243c521d426321a14131ade8a4d63e74b9f6c922d697382e319870fa8e99dee7c56b302e0c81b1ed67af94b0ad8c86c9039bc9f55e2c9f02c9a6849353b30fdfaae62d2250d7f8540baae62b52367ac95d91e83ca17cbac4634bbd499a730354614478da635de4ef7a13c9214b65c3e24cd9cc46973de73bdd3141819007f758edbf2d095e51e6aa5c32c40cf7b6c8898518d5c2df718c93ae6c49db72b096c4668a5b86c389787378e54643974a1335572d599262d8c94896de34852db6c46e6146738759b7e5d20f73aae8a4aabcc69897b99efce1a2cadd147c08c69131305e11b13e6567355ce7971467343b920fb7eef632a5141e1)))
(br 167
(pk 8 22 0x1d623de972e7e6eb167dfb2a6518192d94a43c2209a429dede6ca6c68a629876ce716e7c7f9bd550d6c9b36d45612e5192e5aa77a8c34f35cdb6a717b50eac58acc487b6e5e6d43b3d0ad8455dac8e567fe15a7591ed694ff73be633ed5188d0d6b496990f14e73afbc28140bed9852c4a1aa97bdbc1b65e7cc317ef95e778bca286c7830648d98be4224a669744f29486ab979ef0331708bcb48934341be4bca933b218c6ae730646955f0850e4efc2de77ad8a101a5c1977c7af2d677a3ce6df0e80c8fef6b23f08b20ca2adc64243ef9b5592f5d064a37387566f915)
(pk 9 27 0xef655b2c275b15bb7d1473ef55135ce41f9a43053f3cab6a1248682e7ddd3153b54ce96e65626f4ba29829fd4aafe675b65eadf4b8d17708c50fce53411f3c2ed01854df21916dab59846f6369fdcd65f99e92756c7a9b96cf982b8272d2180418b9f9ae8c1c2cac45b9fc44a31b4f457a995c79b25fc16377875879058d9463aa1e2a4646aed54c35b6057bd0f21835b6ab26c9f35a86b3adb76852a76956aaf28f6f33adab0435a4c165805f6e4c2863db666badb2c16b23c76edacca62ac44b23d8a06cc6ab9ce5624ffa3b599bcea93c294dabe60744f59818ae9b64a4cd35dbbace854ab32d30bfb22bde2fc5662181b4cde57b4815f8698183454b214f7adc634cb6f42b0af0d3d674eaafe351a28139edb9a624d5d8cd31b3d935678da7f19ecb6095662441543cdff3308094d2e5376e3205772ff6cfcca300b19978393137bbc97e6ea868da01632f418e14bd934a4d62c9bd274c28c95e05698ca6ec4a4a6d615fdddac7ad)))))))
(br 152
(br 127
(pk 9 22 0x15d274c855ee81e8b9af7cdbe2bc572f2ba946b15d2740f0eada0bd2f13dd2f7ca655f09731dba499a1d069d8dccf4fe4ba939fbcddf95080c7b270fe1cf6e0ef998e49bab6bdc570a017dba521e659d7fbbae916c54992bbdc632bef9243f96e0e10fbccbc7385e92996f9280f36c1e5585f901b7d4c44d742d594432d4cf652f88d89d6e6ebf26fec876e065b99f4382995e7971ce973cc1fc05b72fb9d570bcb79796e2536c730d95564657ea1c4e2e917ca99777b8ae3bde58829678d652750ea4e90f188aae0d174b14caeab9324fef5ce371ea923e5924c9b42901f3c91ec5ca3f27b8aa7f3df2cbca25e4ba965c43ef89c51970a45cbe57636a4c15f51c57c655df5271954a1c828ba7f5149e4a5d2cfa62a66a99dd20da0c9725ee578aed9d39d8cc6578bfbe0cdd438c43f896acbc9105b78f04e920a88c29741fc963735)
(br 151
(pk 9 33 0xe755b1554dd47be582f68c9f338cfb9f7d2adbe5707f0ebe6f891c88465e7df70aebe15d05d51cea4572daace7677e8271d2f9f6f2b305e5b65e6fcdfb1c7fc88be3c1e33a1e7737fa61c2b99e3504d2c43e540ce62b99a35476f04a4557f4577cc1fc0cabdf0ed13a55606796212ae38bf5773e2796c5745c3a6f1bcce870313ebc8ec6142e95c59ba9897cd5209ba93334bf45cf2d03cded79da7d279d34407f225e5174af1e0323c6d870db7933df4631caece78862b82f00f7ca52ac94b513c1959817fcb29052700fc621f1a3c9b8e1440fb6a4ccf1ce73f2eebfc068fdf00e3d2c4add1281a086e4f14b78ae25a27385d91d257599058796a6fc75149c94e9c645dd214df5f35922ae51919055e46a39f9b37b46bc8af232439cf914bb273fee114b0a105678d427f425b6b1a3d58dcd9a200f65ceaaa4da32ebdfe9952c132fcee075105112b91d048fbed22512a92fb565d099ec1e43c5937425c97d7cc595331069388fd79564cf60f1677c6be1dbc2877cab2c360f259a4dc5394a6fa57fb)
(br 121
(pk 6 22 0x96036c96615da5778303214b335923159d313d2f8f348742ae96cb7ecebbc1fcdd04ca303fcd101b3c277b80b6e2cb7e4bfb0cf88296de4bbe6f96c807bda9bdf)
(br 119
(pk 7 16 0x12adc7a963f9c3a678b3be5f778f5d2b712f3a7f8b8291c7a9649bffe01dba4e5249477cde87294db184e2e8558e2eb71cb48f45fe37394bfc879a4597b56e089baad2777e53797c5705fb)
(br 103
(pk 9 35 0x2dc9643d5833188315900e899886681e5f92ff2213a9dc9e6d2a25d1af255cc4acc91ce4b0cc191018679406ba01914968caba5917a21a0f21c920c29251d6d65a62360aa6e04124d928327c9793412f36f73153e78e1cc395c01a50515d1fd264be7230188b3c629b5e5e84b23e310a995d7902ef9825890ec6bcc9c120a466e8bf46c8f94bb5655946875544496de14e349d9cc60495c948d99e1df32ea5e926f09ec89b25e2764de730cb2699ab6a1db189e6740d97497fc9cd17749eb241e948f7c99a278ae41e0a6f359cc17a2eaec6266f39907c43127126b35dba593483d4206746634b366990f1646bbc9b20e6ca8c51829795db31465e57474b3351b24b12e4e5b2af6945c4ad6b73664af2245908eccde6ad580ac5ceab43957791644bd281cd9565725bd24eb305e25979ccd95d26cae478e8ad108b974861e65fa2eb68e48b84d7798d16571a8968f464472b850192dbc2da161c9706232de63672deadd504e8c672b80c5737a5958662f070368e464cb0ccce93b3c0abbb2735f)
(pk 7 23 0x23c0ca4f440c94791b6cc573e624ed618e6ef49df31d3f9f3bc819e7167457935ada9fc1fe2eba3923e98957eb6f389e6f15df665bda73f7b4a9f3ab1bb8b8572deac8406ab2127e7a206e6832752fd743e4baec32968bdaee97e528bad665e03678f6d17a3e50414dd9564e7f9b466f9b3bec9f32c86f55e2e57636a4e972dfdaef2ee51dab75f))))))
(br 154
(br 127
(pk 9 33 0x9725c07ee918b6356d24fbe0d990332423ef3e95e2899b956d0f340f33aa425422852ccee7c2718dbb0cb528f591a40fa262859e142a296af24e95209a312f2ac3d86abcb69d832a77cd7eaa84a97a74ec50b11b9c5e632227b29f2ff49d6d5988b7d499e295a0c03e30659d6fada278c59a5a064696a67a7f886490def7a778da864444f4a072d4ff2f006c6df32d4c3acecbbdd6e921a945d7712a92aeaa41374df6680cae03cbc4a236ba032b88c82aa9babf3e4ee4f37cee93323bf792e775b790b5e87f0dfc3b7312def2769dc4536faab2d8ae997b8f6485af41dbcef52a388586669ba5b15e5c2b87f0c5e96c241fdee9299872646c79be492b8572313d174fe6a3d2d510afdf23c1c2337077fc1fc6a23d68645a0cdf5f779cc7faafdd753219c6da73ba3c7399264b2ef4fe5a343348f4bbe5083fa4e7377e530c7cdb96be95e7712e5328da8f8e2f997193ee715cb66e0579b4969c44f2d740715c1fcb4bf2332cfe23622c36323fd4ff27971f)
(br 151
(pk 8 24 0x1290f1e621d5e45317096ae88d7766518b32f95c94d48fca73b990f8cca3e55c366ccdfa3365b5e5f4ae1f1593748f414860d1d04ca20fefe336415c79ef910dd1c1a03c1fc6afad9634cdf37e8aace729c7ec8e7879794f1c9c9b73e8e13af2753961d61aae1f7d4bc90dbe4dd17cced2eec9f5e592c52d95f7c4820d0ea5cecac32597ce64110f1f8c83c3547bcb1e8f5466c18573b59a43c0f346f69f63dce47d58e8570fe3d59b0ccd90c7968e290ae6a5fdf3ee35f890d2a891eed2fc57bc8ed2892cae90f64069b487f215d7649564137cae0bf8c69a30e74836f8a16aa3947e827ab7a0d251e95d27350be22f547af)
(br 108
(pk 4 7 0x5f16689cccf2fd953e6cad)
(pk 9 35 0x679a5572fc2acab4b976240fab98d918f16ecc27ad16c8663681fde5d12dceee9186949a93b43349c0eef3517d460da27caf97097b3f37bae55533435d3240e7561a50aff889295ba24ec9daf681dd2f8af30e09bbd2199d7dc62f30e6a48682188355e09983d29cb7134eccd6fcb67503fc8ab8310e8e7691968d2fd94862127c3a00d4ec91354e7f54cb7362495eb316487857917483fb1ad1dfb215f1e12626e21fed59361bbf2316977ba44f4a717b07a0799ac6633527d86ba4db39ce0394aaa190e894899ac6ef2301a8c4bdd245de210d2d3483f84bd1a6e3c90fe422ba6366a3e60cd99a3e70861d6e4396ba5ff56354264bfa14295b297919ce9f2dc13677a1ba8f177bcc413d96fc03ef22669be6aab1282e3d1aa5874b3c66707f118941caf4414ecbe4b52ff4cd0e8cd236fcfa6a3bf646a570968ae92e4b8c2d8f5f20c5c63df1abbca792b340f3bca7df23622b681c8c1fc179ced273b98ab49c0c574a1da2516e93facd7926f9c4435070971bfd7d7477ada73d12fbd410f77d1e1a5d7783f98dde5d55a4e0fe0bc5d92f698f7d7e358b80edc1d0d515a2d117ba8f5e0e61bc7947af3762e0ca5e4b49cc42bcbe5))))
(br 166
(pk 5 12 0x46e4e4b4b9777e9d05e0a05926928c0c1dfb)
(br 164
(br 108
(pk 6 18 0xab0af6123d69bc31b7026f529843f8bb3f944f9efc528cc96c474ebd22f4c9ef44b62b45c3aab7f8dfa762986466f4fe5d465f4d216fdd9)
(br 151
(pk 8 27 0x1b2be1ac359819a629e914ba5177b41fdb2a63a4da8b8485f5326acbca4361f660bcab45da452361c7031451626796d1dc274a6c81e4a67c3b7455acc83d8521a54b0c325274547acc2ae9472ada52fd318c3cd385298f9f2d64b31b4c924a31bdb3410b2c3ed30f2098d9e4a93ec8a7a4281ba553473b84e4b55b17b69d318bb449e35e679a42bbe035a4ceb6bdd727713c712d11a7e91d269d1e8687b864a58d282258cf8e0592fa4f1259fb2de53d25a9da5f87587a4d864ac26799d4e8c6f9a13b0ebcde37eac277bc73bbe9f52cdfb69be63b20d33d6cbe636142ce8b16bc6296776fb4834d24657)
(br 127
(pk 8 25 0x15e17894e6771aa20a8946a2e5f8c76e467725bd12c5782d54251aee9a1495a15f1e5b525ba0a89c13ee0552ef9be6f86a52da3c320da15f6ef4dd7d2d88e6c311e94bbccd4ab4466e1bb629b04df36bdcfbd4a5b1913406d57532088ce6ee96e2d297ac65b55c23f6bdd1ea6771a679b7c4e7d6eb38b4517b254c47145aa2370fe558c6771ac5be5fa7f5d0da157ef1d7496b93a96cdefa139179257)
(pk 9 27 0xf711f8c69bc8ee59aab7103c2baf890655501ca35541987c646d2713cba09ec98d282baf97494d762a15d9e6f39fd319a392966cacc179cdd20fe3703b7c34cf3748799c2a41a66cad36479614fec32d209bc6e1a21f5e94961284661e6cf2cbbf482a6e7c4b6e370d122e9e86c96fd59ee923a3d74c504a69d924e15ed45dd2c324c3d7429ab21e4eef45c4b84e63d0a6e9bfe87dc6d8fdd6e1a2a05024720b9289fb215064572ac0a8f05cabfebe615255d015775e256aa4e49ca54d21ba493858cb50aef8952c34ecb7d99f4d95d7c59c2cc2ff83246c2a6ca51286f48b2677d6bb0938dd366c2b45d13dd31425975a4e68a490fe6f292d33a9807a1e1a6cdde7349d86c21524efa28ed11276bdd20737c686e4f2df0976acee6921e43836dc0a5aadc54b4ba3751db09bc940e0fe45f7dd2695b497662d8a4618dba70a4e07f521d31b8b90f451b6490e62fa6700f0a94ad18a1eaa06a50a417ff0a81c6d6142269385089a15dd1675ed45ccf09eb64b7c37646cad6fa4dd24af881c2a1ac29fc8799e09b74af))))
(pk 7 15 0x2281a8b1e1195ca3df2d058eb68bcb8277b91904ce3d0f9cc82b4871237e395cdf1b4e8134e9cc562b8798b6da0bc0cd3f48b8ae5b354a56e5b4e78baf4bbe96c9346df0a8aed7bba1a0a971c947f62d4b00ce155ca32fd69142be4062b1c868fb9caf)))))))))))
(br 165
(br 137
(br 127
(br 136
(br 154
(pk 9 22 0x5b89fa699d66ca12d19c4d1d131c88bc6a9b331af96b38b7673353b1f176898829343b655e6c6ee16fbb9fc4d17cc3c68a8e79dd337d0edb52f8fd4f0565e3837626064347ffc1f978eb77375fe50d4feeb7388e40d4c251f0e0fad8876736a12eebc8ee62b3334840c99d940eb3a181379ae92f7210d32cfa89959d26a7a5d0f1cc6eb3cb45dee15511b4275353d2eb7464534b43ea5967653cce6a0fa1cbf7cb46b3652d092cfd037183587ad5b4158e05c7923fcd83ece19e87f41bd60fccf44a6cbeac065347cc3c3f1c8e0ed3676758564c3ac701d361c9b35d728894b4a4328f32d7590eacfa1d2655f2f238332e14aa94797ce64b0eca75b12f8f2926caabc195e58612f6a5ee23384ace35f2cd43739f7346b5d579c5864bd746a5f477963ec7887c60d8d9795098d4d1f7f94d27926cd1d688e5bb92ed7629af2e863963a53ef926cf21d74e243a89c848ac9)
(pk 8 23 0xde9a131fef26151bbe21fbfc825bbeb6b4d1cba9ef8647a1979a5e98c71dbc1d0a868331ca5d4d7d93625327e2e0d45c752ebbad078bedd4e627509df54353c2472fb4b8dd6cc653318e1c8329c99ba4bad2deb8525a98a7cfbb68ef170977927edab19a0a8dd496a978604cb5ba5c7ebb751a5f470564cba19b2fbce4827e5feeb7052f8cf2d28853db2651978d0a2146a5ea6b7e1d9f41b6eeb5b06d3ca6978696cf639d700cbab3c93516e0a832075b99d952f8eea1fb9cc756973e77cabfb1dc4baf170ff92b727db50ae368d3b4d86612b64994e196e5b31c7fa3ae3b171))
(br 116
(pk 8 22 0xdf494bbda3abdcbc884b424f77716a8b19dfe835ed4cc664864df8aa79a91c55feca11777a9de6a7869e31c6ef53a8e4ee92a1954ef53d2f83619d45a353fa221f97903f8fdc1f1fa0db6acaf573ea71c537ba0d8798fbea8d58dd03cc7d9a7566bd5f5d606e7c652a1271797922c3d06c1fcc6836bf9220de3117ab281b0c1fd698c1f2fd6b3c7506ebcc741b6773ef543848fb1e8647a633913dd4eadf107cce395e5fe3f03e35f4240ddc27ef3978a1d12f38d799cc25952f284c7ea2d50ec979e4f78836a366f561ea6731b5177786e8f795b54f0f93e6a6fbad946aef716b)
(br 106
(pk 8 23 0xa4cb8579031c855ef45ca7ae1f4f80abf3503ea6fb0a9dcb577a2e9ffa32b5e0dbbffccf0646b8aa0db8839714a053367f4924cdddaa6d72d70fb466bfd8a7fdc25f8369d8cb06ddaaa88a2e6fb294cfe2fd9536df050fd661900fe9c82a5fbea8832a7a2fde5b4ff7b5269fdf62a55fbe8369d98f2b885395f4cf0fb18dcc7de155a92f17e34be716d54f4ed171c9aba936c2ca63325554bb1bbccf169a8e4e265d75b)
(pk 9 34 0xef04b79beee54d4fda714547879972961f94fbd4e530f338a3c6d4f8a72f4d6546245f17b8904d0cbcc77de6ce66adce419ef309dcf897eea6addf10fc4455388953ae54375096ef67aa88e252e5354fe92ce233af3393e8258a9cdbb8f6c77b9ed1feb91c456833d3fa33c7334b70c8365319d8c7033ae6692cb44bc7c355444726e7da5c443415365a3947ab2382379dc8ee1a72ab7de306bbcce572b6855ae7c2f4d06fdb096a5e494331096f18867538c4a193aaaa63259c9feb4a6b75e6752fa9e1a22aa832ee5a94c8f7ca0d9ba4efbc79d716f1cda1e7d424ea5b9e5bb8c4eaa29b13654f59d96e6dfa3bb1bfdc4fb670f212fa62aacd80ca5bbd8dd6f97c44b770fc6e720922d649bec2834a6531caa778b5d4f56ba5f187eb68671b79bee4830b59cb79233e374b87e6f1de9ad75bca23a5d7991e669c41bedf493c66369fd8fe4d7375799c8f9ef5a090a6fcabc873844bab4387e2e35))))
(br 115
(br 136
(br 154
(pk 7 21 0x15289a98ecc5940e5f29bd519e823df920f49a5e4dde62f94dc6eb7d8b9434da4c320f287c7662f30c8b6cc1320f45cbf3b0a78e5d969e22ea69ebfd4c9527666a19b662535310fd11ddfb515c81b0f3893795fe464033cb2a1cb7e8011f535f4e639a653c3091ac9)
(pk 9 25 0xbac968cf948dc1519a152a936340bbe8d34f2d879076497e6e817fb298054d7d4be2eb38f2f34949c500f1d1309f3a805263c244cdcb6199ee824aa18a4e4fb4e06626ee547740e796555e2f45dc899c89c517e45155e584c44c8ab7412227fe630d45fe4921fa1e4535d904335f8116c1fc5d7cfe04f2df36618d329637c526212f810dfe025b22ef40d1525f77e0449a94b874b4418be1857ea143c4330aa1b092bec6ead61ef92993c2b509881b1b758177b4973b096f5251c75a649fa5349379b64ac7dfda1943a781f780a8b45dd5300435266f9f5264f0fd476d92b5c83f290ae6d154e66a88526fae2e61a1835f64835d68e9b7d0500874bf6f8ad28d34f22ec2be6a45c8b90e37c9ba1262ef052b4771d8c68b95cd8c57c8bb64758627c18b7249b45eda492f92c568765fb22ec349a60fc1c4d95d0cb7fa257d0a81d57a48799d49f164be1081a1f197e63ef7b71))
(br 106
(pk 8 24 0x18c14cd02b1ba855ea96c0bcf80f7c9fc55de4f894461c0d436faafa6b726d7d2e3d4f96c3595c41fb2bfc340dd65bbcc0eb4f2c5dc764dadbfc35d6ea9481ad7d0e5acc7e97b7dfe0cbacbea7b0917017d0d25351f58df2152da6bce0d88aca8b80f640a1359bfc6a45fbe98696cf64cfa354fea6009d454ead3c75932872ebcc93836072445dc56eeea4d2f6129c57fa5c0c0a05c794920acfeb4714fb7c4ba91c4560d936348bde66f9afc40ab7c1503c138a0caccfb1e71802945bac5f8cdd7c96a934bc1945f286b64f6ced6d20db1de60042af31e4aa3ef2a1d03ccd0fdd61a9dada8bf78fffb4bccb13d36970759878b8956d755fe3f6571364d4ac9d818aa0338fed1)
(br 101
(br 57
(pk 7 19 0x8bb7e8bcd6c6ef38917ca222b1a85706cf102bf6c4d73eee8b7067df6a22e4b6ebe0abc573364387fed029f706db5064dae57b5797ca4ed644a13a9db55ca0db2babc767545724cebeb3444b43)
(br 105
(pk 6 13 0x1c62f95ee55366288a4a0d9e2a1bec6878ec618745d248222bc854d61167462d093b37fb16a1e873606dbd1)
(pk 9 35 0x2a976c84ea18329334ae5f6fa97be4d767305455b434965ab34a2aa4d846e52a4f832ef3ec960a1ab6a4a2a5e5fca4bde66518fd32cb51546eb36f86a6c19ee8cbf73f8064557d6e13d361ab3fb5e69799693d9136393896b3fa3cb5de6787255311c52ae444d22f39b6b8bfb8019b5b16c5b5bc5c2fcdb109ef17793e68495266b4741b34ae47e4dadd14f149a39a5728360e03f8ba0decbfc6d5ac9a495f4d4f73582ad551e874bdbe0c966df9a967366c82f78262d414cf6fd1ecaef4bb1a89c52e7da3dcabf64fefb151df8dc47177acd149694cad7172dcfb69eab3cc17e2e82a3b389f714553f5dc7f5810d2e6f349f3ea1a49ee20a2b18aa6fd8f28477361590c9b2134bc5d2645d89efd53ec5543491171faaab620b1838cb8dc7ba3aa696752f03a2bbd476e7d262b06c4fe35065f6014baf37796b2af802620a553ec559b12b58559316f3fc54922e0cb3a1525d8150c921f81e0db3cd197d45e0fc47eca7f2d6fc1495de679c4132dcaa1576a684b6add0eb02c46bb91ac893662197b62e78994ddfd3e9ae0da493f8aac6f6b2b47146bea86cdb8fd724dde66b7fa5d01b5810d50dd53c5f56f8ec92493a87ec683694d911c28a118bd1)))
(pk 9 33 0x4710a76060113ba65f6b02e27f5f0c906d9a35efc8bb3c1f832eb1cab4d84193abfc2af725778265f04c1b2d008514d6b1ce304a0dc38a6d3a1926754bb7ec60c93b6fd9577c5e29174d806c69910d60c53071da31548b80e180dde750658cb48c9ac1320944c8a6d43aa9b2df8899ac6ef50ef25bb2ad9148b3f8f8caef2a82622fb396f735b8ed06dfea193b1104e99b336eb00959b22b04c0cdf836bc8e4df220150cdfa6c3637112d4dee2b350058d2e5f50dde72c8365367fca71f8853d953d2e6ec35bebcc47daee819a501b1a979f591950cb6b9920970cb5b192fef37ff66224f1b1b389499a8f6fc7162fb618364d8504c502b7e633f979af8bf1700dae9f946bf4a7819cb26faa47e8c15836754e4a680a5c5ac5ccd048269854028ba5e2856926a41b25af30af78259529de5b45caa77ad633701d1))))
(br 103
(br 139
(br 158
(pk 5 12 0xce9b0aff0a1aeeb9c327a2fb1028e93bd187c675b0759e6b)
(br 140
(pk 7 24 0x9be716e3143e70d04d5e33e3b3a73e126c74ef51309819e333d9d61da8a426bbc681c3aa266a4d8c596744f33e9e6f06cb83aeb7a9bddef7490761d8366d68cd31f7bd39cb4292a33adc1dc2ce872b7da9e92a0e9ec3b091bc1b7e4fa6c3686979274dd81d4fff2f8c3fe75b0b89e81e4dbd04d259497dbf0756c5186f4260d90e12b592b056a6c9a24f4de5f637b)
(pk 9 32 0x1dd527a5aa9e0717e065ba8f2914bd4a5e40caefc93e4b41b6b03e5d6bfb096744761a4bfd4f30e864f8bf12836d641b4b174aca5bf2df78ef49375748e83694efa7895bb7d906d88963c4a966f0681e0321f032eb5bbcce0d3d2ebbd2ecf13725e250fd447efa7b3ab45214169caeb07a9a8703174490799a1912265fb194aa9d06dac568f2d94b3aabdbf0577d98f629cebe633ae10ac9bf0f43167393bc1bde4df6a1872d63cbebc649b96730e65c391d83641b530e70d3c77d0eaa774d21d4b850f5ac179d60f364b94a6c33e7224ef5d1ebbc36cc5d149435db30c8678e0cb0b8982a6d57c90f64c3a12a69724dcb8a41b30894bc1daaa1d958c34bcaca43a0ea2854ec9bef3d14ed54f23dac9b1c833a7b12540952c2bf942afa67759beccb8365392ff1bf3ac1b2b3ec7cba5a96c197b)))
(br 155
(pk 8 22 0x75d0f51bdeb5ad2f6123e892c1af2c1bc64730f1ab5438c3d764803c1b4b996ffc65b2635bfcd50d8c7defb68c0235554bb148a61eca67aea0d8d447b5ad619b32cfe3bdea2b06d84961b37a07af2353b841ba6c30d8397566537290d8d32ad2fa7f7b23d8d0d8b4d56cca90fce15f909039dd95a33e69bdeb333c8ac6ff39bd50d81cd5ee4a30f0ab9d2ed1a1df38d0dc994d439cd2ec4739a92a4e8892349595444267a5eb6b58b6e535fd9ee9324f296d2c95)
(br 93
(pk 0 0 0x0)
(br 167
(pk 8 28 0x125de599564bef2670cbfd25dec281ec76677f3ae8b54f9bc966a3a89ca4ebf912850e435530d83561b35ab706b9d26ff2bb1b4c4ce7f74bc0e50c886ce628749bbae724e74b30a064c574495b5a6a14c36eb2d55ae5436b2ae2e1ad9d6e5d32d1703d31acf6351ef3aab038db6b24a9ce0661b21eee9cd268bacd9d40f7c966b4140e5d06599564a9de5aab15a866738bcbab3922a23c95143095ad84163b3a931ac679c13b3a8ba4c17bc4ac4d4c25ef09bfc8b8a98c6abcacc6d32decf973ae96eb45d04e6a2551777d5bd007b7c697c519686cf121e1f674ab0745c83dce7b451582b0cb8a3b358d2f41dce52930ac1b)
(pk 8 30 0x3aa6754539fdc0d1743b1e4beef50dfe23f2b59ec8362561b32bbe4906c7cc652620a1e66e87d2e6798c63860d98ecc0b3f8ef256284ab5d34a5ea5f108682182f0f30eafccf284592d4b681ebca3deec20130dc1b5fc559a7f3136ad70e298950fadc83714d70eca56451153bdab0b2948e89eab29a4281e4f94de869ca396129836b329be1749316559b5bac77acd437f9e23a345e4958b97c65c61ab340f2d4a5177b4feb42945f2a76dfaf2ef3743e928707cacc6d612739ad0e717a8a94618366b3d286ea244c794fe714ecb68b8836959e8aef27c2d2561b0265696057aace86a2ec245c95255d)))))
(br 96
(pk 0 0 0x0)
(br 169
(pk 3 4 0xd6ee9e583269)
(br 73
(pk 4 9 0x10855be8a796930651db297)
(br 61
(pk 0 0 0x0)
(br 83
(pk 6 22 0x24f6534ec851cf4aa1172f293fa58556381ea1994f706c7bff14f2f7a88bf41b86ce7515333bfdaef34d959b2a1d3c0271)
(pk 9 28 0x3145ea68e2227c4209895ac48aa09c160d9de7b44b34fe8af65d012a5533908c65ec2637453663bbc7b8366ba625e0dbba074777efc97946feca1b4bd3c1362f0d9c64e768514836f64364a9743bd3ca319776171eb9c8c89530bb4de62ed8bd1faa01fc36b3b88cc1b2d7fa7f651cb7740e0393f06c33b4b9f7abe2973dca6333f8f5aca6bbd3bcc77ae8d5acd0ca44d170f929cfbf5e59d37bfc5d30916321f1bf6326ef4dfad421624f8461b1a52ea46fcc899cb7520d969a5bccb1a125de9c4ea877d50ad8cfebb329ee9a19cac27bc9faee9c12a972b07d275142b7b27cba876a6ad66864367a0a9fce30e10c5e9867ab45db27b1ffd9f686d4455360108e9689e5947bad94565499b34c63343632d6c2f52878681e01052df38bafba68e2a9eb06c5d7b758f65d41b156890d9d57b064344abba55ad2dacdd62a887645d3d6c813d67bc64d53f809f6495bfce6971dbfd4dc4ef41b053dacc6aeb4d806281d49b49cb1b87e5b474bdd61b948368aca633fe0ca1b470d38b7db32e5609b7aca9fc4abdc8bf3a12bd506a99089bfbc4d286e28e560c81a2124d374ac3e3d5099a679c5de0c83574f2cd2d67deca4c546ba7c9)))))))))
(br 139
(br 162
(br 151
(pk 9 25 0x1bf187d2144523ca65ce8147e5f50c49c5c24a478f3fde592d6626614e99353c77234d92d431bb108ec8e4dd30a2265236904763354c7499cb1b91c063f14966eb7eff6ec05a739a3be8ee135b16ccb67572df255153d148a0bd2ff1ed0c7a39396ff6ec9e47b2914d712265347729197f910d2d8b3f1d374e071109e66ea826475b19e9a335ec7748d1e5f3486926a545e9f79f08e861e5dcf4b68f16543610741c944f7f97c47fc09e5eb9f41ae97bee14076cf82607333d9e8844b4e2929c8ce653c760f844c47cf311db347aca8467b692c6722de291145510dd91bce75e398cb4e53b9ebd4dfe47370dcdeff6fdbb5b4e84a752ce6bdfe73614527e88d77ab7b61942a3c27a653a7cd73702910258ed99daf379d24cc29d2c4a71ae72f8c5afc2d91059e5380d8c783e370d4f8c76e38137b18b0c47bf29d8434cedf94faf475b1bd2f0432e088d49e2e961b9ce60647ebdac6b7c46ea1c9)
(br 161
(br 172
(br 124
(pk 1 0 0x9b)
(br 105
(pk 7 26 0x4fc5b496fb2559652d99c633ba38dda413ae6ebdc77768269f61c676f1bf6543a64edee45bbf54619d9101372d3461a67512e84f132ebbfc6d6088b483faddb2676540b4d03ffb987aa97dc94d7d655eed7439dc7ca6e191c1c0d30eacd7eea9e2d25761b41fd435b87ddd95ee8559127765774f105d78b6bfe9bd)
(pk 9 26 0x29d11c7b66c6ba62ce9a761baa0e1f9da53b8214aa4ea21ae5fe59a84f16cba4b66263bb989f6729b4e936768388a860363ced860666a29861a06b35b4cde91cc29281594eac32a9b2458e2e994d0ef94450e80d91920f5bba4f9631b1c8eb6037892c9ba18b6720baf35e749a4197dd6950a6db230f5f907bb92ced1ab93c5e83a2fd6f1b1b1b536da89f0641f8788ec7a96e94bc3f167687468e98b0efb83764637b5dd398d74ebc3f3c40227b31fe831acd29c0e1e0e8a33c740700daf3c4cd3b83fd1424b1a1dff10f406dda11276361d9ff820304c717e038d7c4ea1f7749d00e93b866bc8bfaf44d839432d9e3af53ac4c22fe83cbc1a538b37183dfe3417b0f5ca5e43cf1251b99ab6b1875cc7d8b03862633cb5cc10e2d4778792cb61be18442f22e39e9da1fb4834d35f85c2473b834a6ee5a3bec92c180f0c142ae501cbf47f35fd3ee17feef40d5f81dfe634bf4f6ba5fef109f04e9a9aff50d6e68c88da7dea80780d828b23b2af9b018dabf29819b9e92da4c667875d23bb2c9583e29954df49415f166807fb2fd7)))
(br 154
(pk 6 19 0x11fc7c4473f16b8fb2eb6064bbd4992e07a219d7e7887c1a25cc074ae932b5dd2b71b0f3b586d9)
(br 176
(pk 7 25 0x1333df59e7de90961a1b4599474d7617398cf4a5b3291328af7e9702e0e45a930a8405c4e9964b25e9c66ef853936b8f7163db2d4e87499fc4eec7f19b8729f77e2852c1d5a2840dff83cceb0b907ba4cfc64b85)
(br 76
(pk 6 24 0x3df5c8e45fe844db53d4581986da65ee80792d943f4cf4089b9a198499e36bda5b3a88a89b2a692b0da7361998678de9167477e0da7719dac3)
(br 140
(pk 6 22 0x17e611a0d07164ed6fc826f618cf7a13ad9068549b7c3082c589209bdbf4a06892fc5925285b3f41d01b3998c29bc93427467a09859cdd835eb7e5645b34c6b4c207e9)
(br 188
(br 166
(pk 7 24 0x14ec316b91dd8b52a69dcf12cf5c0e9592d4d1ed420e30959274fda775852694fe203ccd82613e8dd7807c297a74098e5bc4cf0f3d59c700f85dd537d0d32d2e06427c403d87b5e99a9d61308eada9324d0a3b8f716a7476b80faf01ccc07c2447ab353a8e67035a530adeb5c96fa1f25c07a9d1d709847416ccf7d2694ec98247895b5edf257c81728526d707abcfbbf)
(pk 9 26 0x34fa2d8276cf8dd9537c526a74ff0da209998f6820681d9b788b1aa241e66ada0bcaecf137bba146798ee4468ad6d4995dbd013bb2352c33c699ab6a6693049effd48ce063e2754eacc5647f721e876576326e1e52acb338d0f9eb5ccb2bb6ac82d9f3c403cd253df5b4b332c03d87a2d6d6fbd8241a4d7e2c0d33ebd5149896aec1b4e9e2d9970a1ff0302e1fd2057f54496340c53d20578816679d01f2b031aa20941e4c5e6ca58f47997e49a2bb1b3489d9f531437d646bd25c849340ffeada8b1bc3d26e9070af7e6367c0983ce59d09d4cd6928cd35645b83c0f87897fa6900ece1f0315acc6afcce9a30705e226f49a27d266f5b01cb54ea62f0157e05b3334443cda89a5a52f8119e01d7f87e4d14e3688980ab697e250369430f123c93ece9bd83c0fea582459f535b2693ba87f40509b7b384b6719133d97e198319d66443cacf92c454a96ca764ffcc1dfe1))
(pk 7 22 0x196d707c089038b3d82f60f6bc93708334d2f814feeed9884934a120f53b7639d3a0dce8562743db674c0d69eeb7e21674ed512bb3ba274954e907a08d245e11f1dd1d338b276a887d9d3d05e59a57884a6363a8b6112d124ded982f109db333e31fcf6ccfb16c3c592ebb4a34e109d6bd4ea9c55f66a716494cec27592ccb585af53aa73384ceec98248ec7d1377e210869a49a4dca610de9)))))))
(br 166
(br 119
(pk 9 27 0x3d0698f99b1b6cb7d261aa4220c3360f0e69e47e0894740702ef912295f9ec0cf75dbd8ea65d77848e34baed2cbaef5d4d37975da86fa561226629f1eb5d26b9a090acbe6f259f69d62a260cc8b3aec50b763da694f5dc2e1132a4f1bb53aa609a49a33ee264fb85dec772da4b7aa18ac9f1b4faf62f8682ea6eb098ea8e1c89034d91f0a9908698e65bba6686b7df2a7027d65fdb59f741bbe0eccc120e09c200d8c4d96761ff37c357c290962d204e3667cc20c06c26944319f2909d2a2841714b34039e48cbffac5288673708acb6af837ac821d8f1bc13b2d70fdcd4799a697b5665ff907999ab49329d75709cdb3e6cacd7dc4df11efacb4667754c351d1e4641bf25f3e54d96537c9acb5f656bfabf1807c6df1647acb479491c747bcd08a9dff538a49cec9984b98a49413f0f11c1debfd1fc3526d72395e31a4f698cee58d38247f07f879ffb51d3da1afa2159b5d4ec780e5f86675474370867c7f614690e88bac3ff67199cb5660a8f1c92bac8e2b5f87526341d2feda53668231d4f396daa3fa86eb7f8e4ceaeceb8a073274c8e6d47f2395bac960efdf6915cc062bd7ef)
(br 154
(pk 6 16 0x388a6db5093c434438c070ef1fd278c52a14b99abf1ff8cbf293375cc6f4fa9798d9cacc6f654ebee4daeb3e768692fa79162b53ab495b27a6307619863b1e0d73)
(br 105
(pk 8 25 0xce4a438d9cc10fb9d51eb304d3b334154a2cee690888648475cd70437a3bb0799c59375ae69497b1e8f8927aea3dfb9b852ce97826e415ae8f6371c8f0931838691f04bf1cb77297d9a46e7b65c7b00e8bcf6e5a2cd27b705878467299d83fdd0853b3dccc0a13f10dc3cd0ceee684e8a8f7793e685e84145e6e88848d33b6cbdc4febb0cc64255a618b3a669759f0ca98ecec93ec2b7935d65ae5f3494fff19330a3382e8a52244cc2cec67668a197b7e09fc627bc3aa2b397297c77f8752edfbbdaef2c36c4856fdb2ef6e8f63e6de1fd)
(pk 8 26 0xdad33394ce413ae338fdb253a67ff1114fb686996a6098eee4cc627725f1c4ada67754cb6903f1d4fe247537b492396df688bfc477fd3258ddae7b7749057548ed0e09ed8e694fb8ec8bdd5342a684ef7111b9ed25dd03a66a74ebcd02b998c7527e9bba226f94e9a7a1454be6653aa672315347cc724498bd92396f4ec792f47d72da65a49dd1c42a739b0ceaa684b5dbffaa445a391dd4dd1d5bd4d6fc422232e49b6e63fe9d09fa3deb824134eb152073627c6303c724c48078eeb4e94ec910b7e39eb9f527fe4b03f26c5bb3fdcd3b9967f8343eccedadb67054bb9a9316a52633838c50f3fdbb3b5e8dd305b27b25ef497c7b0bda9da953a06675f))))
(br 171
(br 101
(pk 7 17 0x6fc0f18cba725ada4daf857de676d5148ec9b1d851fddf661a1dae711c68f5f3be28bffe6b95ebc5fa2e74ff15bebbcea9bb93197fec2dff8fab785ae35921e8e1aef1d5971647a5dac8e1a35e351d7c8e5f52a247eb6fd9d5cb0e1b)
(pk 9 36 0x2fb071875c6ee684dda7624ed3fa5b374820bf8c6becd6b75987e6ea9ebc09a582bfa9f31ed4445f32a772095f78ef4e63a694418370427122fa8a5cd665c7843d60ac8113fa21b9b26f184ea297060359b05ac6ee9c0755ec6c10fc8784e8c967ee9998face7358364e3c1f819120c725dde45e1fb04c107144362407df8635e1593f8feb6aa698d2c44428a1fb0586eb35f4e138ee33fd09c1ff89f1f6fc2b2f9f52622078c074e479b197d6c31af6a038a1f23c7b7fae29eb9bb2d8ef863901d343f6543e22c10ae763bed407ee21119a730cc6562199982ce8f1f4adaf45d660cdb7f721054e39ad0d94cacee15f5412be60cccc19b339b8ce8e109597cff99bac0af5ca467dce6f1087d4d1ce3fa60bb8d78ee6cd9831eb92dc916c2b29758698dbeffc134e637de098eb36b90fc62dc530d040d2b454bb5ca56d675966b47c58b30d7f97dd55b996d753d7a4c6e472286df692013fa5f59904cf8cca8ccc619aac9affe7d9dadc6e22fb5d6514dd2b3e8e4cefb1f036cf04c2fb0333e2ca7bf7b))
(br 176
(pk 8 28 0x1f948ef4badbae2de8a5bb30e19daa7582019d546392d431dc848e87b6a65983fea77d2d94f5ca4a3b72645851e5b9ccf47a4dae4171333a7dd635fa149a98925f78cb1d39630f7e0a6663db2393fe16d8754c88293353af00eed7f9f230bcb5f8272db1bddb733396242ce0916a5a3208089ad61a5c161b298134d7a1b6dffbd16c604ea1d7b52e53f73a47e7fc932d82a74a443f673a1b7330cacef6dbec82659496f7e0573b30e3026c79987e3730913e8f89f06c13ae2c074ccb0187e03f69f47c15b3ff997f6266ce75c745a9b462b7a15cb807fb17e07291f4fee699a8e509cc283e0bae15a987dd28efbbf7b)
(pk 8 28 0x34a8157e86c971bb1b5bcffa675a6716242b41086fea869d819bd2f1bb7e92ea7215a760adfa386a91bd337de094d163eb301c7c69e32084e29b3c365343ce6b2c7b3a428181bd3f499ed8ce27d78eb7235a3dadc2e415bb0c34c736c9a61d5e376d88bfdc6bb35cc73a4359354db6ed2cd7c3d84e4143851b869467699958aa3139d72b72b970578d2cc3dfbd318d2d1c7618aadf90dc586f79ba03b184e04fd674b6f1a8ebcf7b923af9a303669df66631fb0c6b6bc37fc6bf466bc49dd87f47389ca2ffc66266ece48f634b4bb7f4e1d384c7eeb3758c4298fbce96935eee53b7d7cefff31b592f1e634b7a4ce49baa622d4b98eadfa1dbbd1caf5c2967133caebe9d))))))
(br 140
(br 125
(pk 7 22 0x8c471229db15a9efc1acf22f23b5fb52fc12d608dce5fef13dbfa740f1b71d46651e1117e09a81e4f8899a238e53c3c8a94a6f3a06cde115f062f83ac245bf16503d8790532e73d99f3b2f28e11235a3be3ada8b8e99c5623f7c9377b2a70388c958cbe7320a2cf667a285)
(br 119
(pk 8 25 0x257a021bba1bce2b5e41283cea73b78de1d4f824debfdea79cc0d759efb4cd37a9ed9144c690d9b7d7ab199c8874f21df5b649504d3d12b7f7c72383a5f7bbac9553d9e12a39b38def43f23d31bf9c73679f34f0663212a3a2b3381a9f4487cebd5be730398db2c3d6279dee5bbaa729058ea22b3da0a3a1eadffbdc06a7a699c505abe1d03a8ec9cb4ccde73227b4c914dd0ebd4ed0d077bdcea681e4cad97c255699e12d3b984b4edfb6297d1cbfcb62b06f39437a2211d91ead28831cfb3de1292b4f6b)
(pk 9 32 0x10f0386b0cc43ee9e72d4a2597af21183374e6770aad37bf78e8de1f7a6733d2b3ada90f039ba5fbba0a97af277398740d1e4fd396d1c4a39cf2d1bba926ebac965bef3db4e3fc1b98269f28fc307d4a5cb416294ce7a20c99e735e4ee8ed61872475d09e90f39bdc2d4320d1659d0640d85282637c7f3857724e643d1703bbae84f5d4c2463e8d979ce97bac256c3e531ec916585174b81d8cd1f3853bc13f43e9728edc50deb59e5312f3b598cb0dd60a6783ad64bed81e392a7b4a67d6f4ba28d744952dd3c538a0a5253ed91eb56e4445a608b19a60a3bf3a2b6c23ee24a2134322b765a1173bd169eccc50c8fe8b4957c452323f645b337d4bc7abe6ed9c270d637d9921d4df430756d2f39e7637fb9438e6d96b1351c4f8a2db591e49dec65b3a82604c6f05044cb6245addfd1bd7cf7476da2b9e664a958531cdfb7984a59ada889f6b612bd6f699)))
(br 154
(br 127
(br 136
(pk 8 23 0x21030950d361b8ef43a68bb790cea50ed1a6d17536dd2e24db74deb3fc1fe694594a59c675a2d75032ba50ee4d1ced2ff4b4a64d67cf2d0ebc84ef887d3b1b4936ea6a5dd7ea287fe7fbb48fa7a5d374cfa0c9babc99a67aaf1b9775e14c92d43bac3e9db3ab639e4e180c1f53a19e2876d96d4d619191e4dbae89479ccf7aa4ca2a4c60668ad30c0c9b876274635ac3ca526926675f9265394c3d45e598c3ff88cb87983d8d691846a72e3a8b574261c2339b079bb599490781ccd9dc716fee61c92f3f5f2cffabc9343531bb3b29eee10f6ef5b298d1e0c777d1f8b)
(pk 9 24 0x2264d1f034b86445f736b907c0ed08abc7c69d4dae183ec3c11ca5eff00e6d66979452e19618680c3f83c462c4d8fb0f3168ccd01de421fdf1c42a61a4de0ffa0f80f1f6cbc9078688445b667b0f3195fb0d3fb5e97d3887887d353bac67d7fa98c451f2a31a95654ea797244a533ba49e2669284bd466be5ccce7cf7865265ca9d98f5eb45cee3e7d536e6974989e2ca9d66bf3d549eaf9497db268b28feeea5c351729c607fbc63f5226277e18ba1fd681953cc63427b1fa81152ff2cfd8a77c338d9b37d9a073bc74d7cfea6873860d7345e3f28653b5476525fbbee4cbea7794f1972ca70361ed2aefbc83ecf07c694c3ea6af2a733ede3bfcb60fe196fb68fe779de352e476323933c94a72f8c0777d11debf527a9de0d694f6fe9446d2774db613cd9d794db9f61a863cdbb8ec1fc5e7e7dcf6b1329dbb16475e43e1a5fa218177b875eac3cce8b99e5b3f98277b07bd63a2c1fa267b3a2159968bf0c94af2a7e923))
(br 112
(pk 6 16 0xcf2d4bc9b1d3d3198f31acc9514e4af38bfa7888eed7a3b64f5ae8f53c4afcb3652c1dabc67b9c4442a6bea7f53d667b3b18c8792a8b1cf8d7e97bfd4f11514977f58476ce799)
(br 167
(pk 8 29 0x5322c9b4a0c94d364af3ae4fa3f174ac4ac34399c561d4c84a084aa669e6bf042b53dd47a8f12afa7521ea79078850ec8b47ecb0533243dd92e8481c4699108956dcbcb961adceac14986a2ed9287de3d3ac915a9fae22ee442e911a1c87b05f58cb5e7a2b5a077641e6936cbe5284b9dd241e12b8ca6a5d7666bdcf94f5d1e27a1d98de99cf7fa12bce6b8fc97f967d2b104fb67b2286970c2548b59a5eb35c5991d0c1823138203366236cbbd74faeb20f299906e19630f84a819d95d1770533240e91bac254f4321ea5e74ca48afe24c84ae3a7c755e674921edb0387ee901c99754f739cd2ff220fcb38168c590f313cc6a4234b5983eb4d9eb0d95ab950c42690ce32298f4c91)
(pk 9 26 0x69661e64b92475297e0367b9c324703a3cc953e48deacaa7a2eb54e1125db16ff9372f20f35ea60d236b97e8b8957d25c6319e8f7e2a184ab346791889f72ace3a90320fc911d9019255551b9669582394bced7f87afa621f2d45ced21ec6254931d8f942fc9506c30951b1e2ef3ae56e1d093bd0d4d0af643e2865646c31dd0eb1a9c8c247bce29cda86bac38b17445e33b2f7920691c10bb16da9cc7a47f4a75349d725bac7a1163490752c59d222b95382687ec3495d7d07422eeeb0ff5c1853cf2f00c86a4ccd2b288647e1a9cc6d6a5fbe424952f1d29339ee514f2a1da1ca7af4bdcf4f1eac6ba5a52d71cec710ca18fcb586523dd73a90f4a2e95856cd35f4f30db20cb19488a2f820329358c89e3a256329347bd5b2527ae1e7b94c640df5878195d3d637c4f5410c081704d50ccd47a9e83c2fc83d87948d3c58c8b6bf19657d2e99c1d06471fbc927c8a5d6e6076cb6d25f11188a2e4103ae6228f3d49e5128312e18a469da5d8e978cfa79f382e799))))
(br 158
(br 96
(pk 0 0 0x0)
(br 127
(pk 9 23 0x45cf794c205caa1a9babd47b68d82a6a861baf032668cd53a1d7968c299ebf3296b0ecca1f0dff1af231e6114c1d1e5f854387d797722be65e02e50fa907d6e761f2bb05e1d533aaf235ece1572c3534315300fcd67fa1f891b88b05171b6cea73c586ca59fc948f6289a148bc335f314dca6243f2f2c21f0dee62f1c0abc8cff5fef519c2c8a1226b6cb6a1851b9b7f25e62e346723163a62eb414893356f1c19dca28e7e388a1cf13725a872e4606e19752d99e2324508347543cf76843233c508ccddb3dc82f8a5dff1e08e39368f5ca2a877973a9c7e33a8669553c7210327d43cb3a773a2a3e9867628b22dd5437fa99139c0cde4231f53d4d4f0e07d9d4d79317db9c8fbe53210ff0474851d31c328a0fdd4db1a47c18b9854d4e8a53caf575bddfeaa846287859d1fe88ebc8bc95d)
(pk 9 31 0x126124389775b2f574919bb0a0e93d2e0961c122fca4b9c376f62cbe978251619026288f268170f1ead08c1566cf0469373beb5e27bae296624c4bec3df25b0ec0fc4a6c4e58bdcefa0675e8b2fb38cb16d914771615ec11bdc64fa657b1e159af1e479ec44cd7775edf92ea4ed1c8a656e6a4bedbf632f96a68e536751d13b0adf87d0ef9c1068343223ecafe2c8f3da9c2fe3c3a5b158c9b8a104e83a52fa0743bb3b6aaf6fcce2b444c98bd2f6f8ab8dec8197024500d8197acb0791726967840b878b281e59f33b269dd4c01b49a29daeb63281ec2c1ec3c67c6ebf1425f9f0209dc6cf5960f61ec65934596140f7762183a0b8e448563198bbba09a2ae5b54590ec66c7653ff3b5041b9340baf1069d87b0b7e61fa876072907569188a09d290a977a1d04875f496f8a49163c32e91599ac656a074d95a1924d654d907468b6ecc5d85726729758560f07514354f43b4bc6ea1364375e0e82e0eb351e4f5b0a48c7b1bbedce92df538e83bdd75a0787aa903a9c299c231a81ec26bbd22d6b9e3b5e4708d844f7da3f9dac14bc54433c4829243c5540f4bdd2e703bfc195a99fb65d)))
(br 160
(br 127
(br 136
(pk 8 23 0x4a49e550c499e4a1f9aeca1908ceee68d6bafe944cdc237b14fc4dde371ca4cc53e5b8cb2627bedd6976fb9d4d297a9692d0dbc7b0e7ec38a7773db466e9047c7a91e1851931f92f66a9a6d6e4982819753387d49f29b379964aca735188636ac65c1d774e6a25165a9a5dea18d5e1f0533d0f84756729fcb0171a53b70cc8e39f2c7926f6a758b94ccab7759ef86de2af7fa8625eaebfa7fbd96eee3b8f8de2891b9a0c9bbfa1f1bc29eceece21e7b34ab35d62c8e30fd45eaa9ba626f8a9a7719db5a26b717425be65bdc9b773a866b71f8268ee2139072a528461fd33ec391d69d666a9bdebc933382b7dfe0cc9)
(pk 9 22 0x51ff33eb53088f9d653f4720e92ebe1a6fa4d1548be129b988f8533b935e72154dd2f7f847123b26774cea4a1989ec7f2899a9e99898dc3e0f9f34d0e0ac26f30c4c723ba8b56719466cce38843586a684bdaff1c82e30d34cf5e5bae68699e50f9965b378e499d347f7b442870560bfd6e7b1f8deca8eb745bba0ce66a6051c80f434bddd02e8a0c819b3ccd2e538e0cde267bbc49ec8b1ffa4623867940659cf67799ce60e973e4dceead2340f0a633fa67ff98528ceff4b92befe20ce5ee73ff7c09fa8fed7b0df6e75b9d54da1bafd47b37d959ccb50c131cbea6735c87d177fc929c3cc9a8b0b3a078242bac39c32d31fa626f887e5390b04e6888fa2e7b07c5abe48c051fccc935a07f33668cb39d32e41fccf6a0fa66134c3cf983c1fcdbbdcfa5f44dea16e532fc848aaa20fc0f048539e86ce2d655360b2e4bb0d2c702bacc425af61118692bfe1c757ac95d))
(br 167
(br 186
(pk 7 20 0x22cff450d22f791948c4953394ec392efd71197543064568e390f98bd3bc572f0af9cc35e4bbbf14e7b16de3a88c56621588d04dd29534df8202c53426f4be646e9bc2bdfa8660ccbd8c3a1a644a99d361252bc9bd2f1d64917ce7bfa45443739bc8ef7af)
(pk 9 27 0x207c5155827b18d1d86ee07ccbe855076bc565388ae80f87933848b8c33474a48c3da3a5bc207730254aa27a90aa81e1583c0e291f1125d75d697bbcd7f383e19055999da970eb9c4f6311975f4cd778958a637d0f94823f71d311ba5eef2664b9c53148fd677ad914898d79155770ad49998261d78ac195d28699a0f067ce522a9ae632f1754e6224b635e3845798b4396d4d117958ba8f864761975825bc4d29d1323bd0fc0baf1bb39832e91ff43074da5e1a525bfa464cd85bc39a3b35ed535137f96c34de0cc26f63a56d3b4ba12fa13a7f8fd2f05e733dc543b1cf5e6ba1ee737f58052a8922d7503c2a82e19e9ff25d6d7b9eaf35f7e116bcd79e88c70d2e8a787826b8f8f6dc1df69bdfedf917e92f03d0c47d72a81fc1674999f90b58ae967417bffac56c115499a18472f0ab866313a45090a50dda278682b0fc563927d4c8e81d6bc4f75cfc08aa2b494bca743d74e9292eb9b7ff201c8c824529992e87432778770f739e225417))
(br 172
(pk 8 24 0x458f41f610efc9cf87bad740ea6beb04ce2b3b84fc83f942f533e283a0ea55a1e87ff2df8e69c5d2a916de1ddf5866f2bff29b9d6cd7a92292cbc9223ae7c99a123e448e81d337e4aa6bddd0748a94bc776bc535deeb4a1869594d793d3b8e43f0822ad3b73ffdcdf8645f7e1dd0733c12df4338161ebc9496a5e5bfa4668c2472bcb5c75c327d2f29a097d1524a2641439e9f426395856d788fdc50fe5da68ccf25631c9daa7287f7fc158e69b9caa08f0d143e49ff5e543251cbec583472978172561e7699e232d5d54db5e0afac1ef55a33c5516ff4acabd4fdcc7174953b78e733fe5f4274826bf0f61a2ca5fe97828aa8bf59878cc95)
(br 177
(pk 8 24 0xa69f16fd831cba60bdbac77c31fe47776347f7b48ca7b58b22cb93ba2c8c23c1f714c8c391d863f05547453d9158143a9a6ece59ddbf75b39d645c5c2750ccb4cee97ba866c5b7d435cbac3f4ca5d3e4dc91743a7b29fba299c3a8768bc83cee372f99e7b06567d150e44ffdf84e92979591c8bc36fc8f1533ce1eccf43907a2868078aca9d3646daa67e8faa4b4abc446d32cf65fca2d6e9f4ac876fbabaa7c5ce22fa873ba9b4eaa8ee2bf702be9291e9ef21153b9e981339d798ca43bd5e9b03a2e41254be9297957b382488379c8b6d5ec7d23d79cfd611efd32de612642a28ad24b40e7b5b)
(pk 9 30 0x1ff160743b6f8b29783281efa9929c3dabddd6f9ba11e575a07a4c8f3275b3a5ee72db7809a1b7b2fd2f8d12c90ee03917d92b9dbd175e184c795bd2f0aa4aa2eaf32ddd039e957955af09d493399ee720f0a81e054a12a4f1a1f1b8658d7b0cca6c30cc6fbf06514ac5391b0eb84a92a288d682fbd73850bf57ed58455196c736656ea5e8763704f8a3dca05c8b36c2b51e8f8b587492af45b39362d62832e749df0f75f4321d916f44e22e283f23f91967befbd8154328669634bd9a0ddf4592f0fd96618643e2d65cd78ad292a334a10aa14e059424a1afa6ccabda5ee702b9d2b7e14361c3d2f3db7e3a5f49fd1d648f78255e255fd7b786f4525525fecbd60c081437f9316692be874dedf91432377ce1a69d4d7940f20f73be4887cf692ea827320decb2302e925f1ca1d0ed2f21de83206446c4257fc8e44943eb44cd85ce5a61707ffe29ce92221332453716ae05f4997ff584613bf2e43274fd8b57b635b525d)))))
(br 196
(pk 0 0 0x0)
(br 136
(br 127
(pk 9 30 0x36a62118e52f4da9cc4c3f5cbddd4ee3ba95778eb866ec62de6598cee4aef759968f6fa91b926498d24c3bdd3bccef502d9a97583a4f25029335a9960e3163498753375a9e977752f1cb7525cd642352a11fa90f1ea1596c6fe4f5298f3e41d0af89daa792a3dd6f549db4b698bbb7e38c57ca71b86752eb6f91e75f73de4c123f317343a0fe9a5c0af598e9f13f1706889a9994967f1bacaac5c4f21e11964056fc2335dea1a2f15f114c79dc235bb0b18b67090cd1e0909251f9b7a16f8cfc76276cfcf9951a5f07fd504d5519d3e1391f9a314126fe243b1887f3633f55dc1651e770cd4ecffe39f7759edc78124d37091323f7b9b44c774e5948dd1fd9ca7b697d3029b7c5437515506c4c4a720dfe5367785a6834ce631b964ea5ff70474d7c94d99826bfc8f6e8fe2e94e11cbee9ebc78b08a7ecbe76a668bc9)
(pk 8 28 0x34f47d2327c56b70ee462b2aeb94d43c779b057ae4febc49bbbaf148b92fb53c24d0385074aa4d93dbe8765f759ea0a2a87e2847b51a6491f2f1a4553da7334accf5beeb998cd0b2148ceea4bafe83a1f9b14d59a66170f6c96663655c63185313816aca2b6587badbef811a4be97a516714be934bc605481f5262a7ba13b544e2c1d632fbe5d64147988e646934bd4f1af6fc874d2b37c536c6cbf3345138a39b499a93469c640391e1e7d7a4dbc4743afeb35e234987469671643ca61d2d47a4cf17587e5514ec82bfb2f3eb6648a6e859e9fde0ba169a2c0e76be96b654e45ccd8da4c4f63978e4dbe948b71d338e54d3a9eb6a22f4fa6e864dc91eccc2b20a672f21e295f53dbc118addd8ca9a45b79335f3d6bd4f17))
(pk 9 24 0x18205ff13cea87636baa978e5b3958cf4e11949731727def163389c3945a498cdbadcc9208a98e8b8e5b52584e9b539dc6e06127b998cf6e338cf33c6117a34cc932f510a2c6e4d88d3375a0788425cd8f5c3ba93608ee0e7a1a4681e8f1a4f6b3bfca6f3ea188aaad93d6b958371f11096bb071846a42b27bee98a69ed30fca6958a6888dc87b19e8975a3e38e62b921139258169c8e7abb17ef0ac9345c3a81edf47a92d0fb0884bac6eb26fbe287747526373bc729e2c0aa5d603f7bec93278ce054fe304ace1b5754d0ed371d171e08ee4cf65d7f80b1c8c721fb763d43ea18e4e61222ce09da8697ccb11bfd4d19c1a6d86c40e8681d66140b146ed298a1dbbc231e742df7752663f10894dbaea74383170728f753da66a61f6323e1d829e5a605ff269d))))))))
(br 143
(br 127
(br 161
(pk 7 22 0x6de0f35978b245b42993a81a9ac6626f8a9deed7b5d170d7c6c38ed7a9afa5d064442d42a4a521f8efbb79423ace0de30652f73a1d324b5145c7d7ca8992a8c7675ce8749ed99e3536812a036761caa2ce832b36da65cf6e8bbe8525ee7c7e76b19)
(br 152
(pk 8 28 0x64c510dd67b40f4be5251e506c75124f8a7d8ca97aa5f282abee73195aacfa8e325e4bc562e3da2d24cee741b40f22e0dba255e4dd40f3383dfc72b1b064959512f195e44549962e8fee7d7a1c12d6ac13bbbb95450f3bd77aa989e1d40f74a3d476c6c1fd8cb7d1fcdf624a9796a0397f908be5742ff6d97dea6773a5d0e5aadf198b34fb11931493ecf22edb35051252a07a9b9d2e4b8eb246ef2c5cd091d3e65633af23c1b02b39af45dea4f98a0daf917fb22ecb16ba3b916c1654cdca8bbed24450e0ac656cb6badce479273e084ef725e96fb1963efa88164c2977511ca4bda99b6c15b61cc9b6290876f193e8fe4a479930f6229df18d4e511f94cf3fc2af2934d7fda5c1f8a59e5e29654bbecead1cec49779324a3c3a8894a52f8b8a5956c95)
(br 160
(pk 9 24 0x1bc167fe4be826380eb5534631219374751532b1722f2e47a69784952193735e8b98786414886e0ac33788b3449523e2931baca47d879bc8acd20db7629376124d28390937874b552c394c3cf9668643761eebd78df75222d353dccd4b8e46ee51de49bdf43381ef623855be138961b5c45f43eaa94f36368b76fb3864fbaf02c5cf737586a66ea6b112ec56d3a96ddf497fa4cf57d47773fd7c92ce3168432fdd3e0ceef24bfaf24bea2b3a5f32d1711fb45ae8ee750ce511db9aee1b890f8666f1ca1c448376ea6d7bd9178d0fd20dc5957851bc7ea75b0e4c26241b6fa914a5caa2e72487fd64729ac7dcd7536e40fe482f7d8519c164cb76ba4ff8cbf26782a4b6a97ad8d7bfcd79e6493e7be68b68ed7bddf6a78247c3991bc3e2143a9a058e14a5ffefa9b6d42af725fd6a67d8b4399c332e5d6f7937dba9ae053ac70ccfbfa3bc9a1d4d62534df1f9d4be93734ce2d9249fafb3debc8f8602afc5c95)
(br 162
(pk 9 28 0x35ca21514979f14bce6f57775cc6554ecf6a59bf2a918c141b2e131a3d860a27276c34c77b7379941985d87a8edd6c2390933c2739ac76ceacd8d4b0f7c8ec32e6525ca70fd017f182f94aed26c2a40fe58a3db3c150b245f3d5d20a7c08a1df37c9e493db5c7c698349a6b839af1e3da3e147fca67877d79902a2a9a1fc057d0be77af1f432deb8d8da2e52865cea97a3d321f6bdae1bc904a9a7b33c4f73442871de9dd2d7a4ae5f6dd6c494ec6e5b03a5edf37e28ebae6ff422dc785bb71bb12dca33cc70c588bf54c302759d2774b3949584c6c28fe43cd0bad2e4a4f6744fcbc8acf5227d829792dc9f58814c38f1b19e4ccb2f96d33f63ea4dec2aa73105459af2feb9d6b66a12728e415fe09885ee0fe7b73ebd72076749332475f21e9b539a1314bd2e373e8dd0ff68b5d)
(pk 9 24 0x4bbed1e9792e2e47fb91e1f84efb67028b585d4ba9992164dcff2d7b1d51e4b5b89e7b5a91e0a5a4b8a14c7d72d8c405dd5ae993da4a28e40ab65aee49533ba9977a686fb69254854ed0392a3fb0db43cdf6dfd7bac0b169737d748f3acf5f905e7c428a52beebc372ab09affb4be30ce525a82beebd4d8a13ecb37c77c71e9db09ba35f18514b7f5e5356afab63b8d70a65866eb530f3374e5a5dbf1d88674faaa9d8dcba41315a11ebf25be31bbeb9ccc6ea97c5c95064c335e3392b24276329b0956321f6d536616727c93a0709cc5dd9792fe84c3d2667292d6322a2e927197426322a9da6ca4b66f53516c309d6eeeef847319caa1f25366334d60a2cc651ddce85af4bd9e04fba9a7c92b64740fb719df57dec6d5ed1f5c35e163b190f9bece632df0432d82ae56d519227e5e3de3f589fc39935)))))
(br 125
(br 152
(pk 8 25 0x1ed48cf34a4892d8196f17b2d7af8f64f22d29176cae8c3d776c8ba588b2b2545c0fec5fd712a4d450ecbf40f064e6df964fb19f1749bd4becb1ecbe0e0557df6d715dc90ffa453dc974962c9289e8b03ba7e40c948bb1daf671172fae8d4022dcb222689e13b0796ff643cd2f6627d8324d9dd2072dcbbb6d73647f2f0bf2f284140ccb00a999dbea293164e627854d7e97a81ffc338641feb96d167c648adb2fb032278b2a6d77481ccb25c6196a105719febe6bb74797b247865d2dfa916b172eb28b974f8b5d1e4b0784e159bb09dae191becf8baf2d3b1747ef93349f2db7f2fca476bcc414d78dea5eabe27e5efb35fae3b8efaf86295ba99123b5ea2f57b2da5f13faf173aab993364f64b6d5f6d75b17cb63f99)
(br 162
(pk 8 23 0x75ea9afd7a5ef66718d4f493ea68025645b7a9a766ba9ade50be7b6192d7062766704ada5f94be3a58d1e47b381baadbcad78b7750f1c92ea9ec277687bc749037bbe28f5fd724c5e54ec3e671965f74accd2db49cbcc50d8d69c5f0343b33b08d24f09d0ac32398f5e8b2d91e561f33b1b33c4f49a1b61a98d517640ac325ee98b5d08bcac2eab6dae5f75342d910d8093c8b4f9da36e497cde7b4ef5e9331029596d865dfb3dc11774365b6c8adec5b53fcb0309fca8a65c72dfe227f6a096b8fc8fd26167188afec652b9b5311d7d7415c75309cea5b4367b009762ee47b0371f5b5cb6a1267b737a8a9a06a6105aec4ed651dd6e388e0aa4ba1f7fa4cf676b296c3f6ec366282c72d9edb6356b87effd794ed7c399)
(pk 8 26 0x6a6723b5d72677baccbed7b9c033245db1d5bb5d164a5f618050e6715bddce5d59894900ced84ee72da2d17a2d7addb500a1b7b36d9e1bcd7643dd660b1ca75b6bc0bf2ccb0c569217fdd0e97adcee8b994acb64792f66bc2665494b32c5893942fed80b0ccbbf7b9b614cf6fb64487bdb5e5b5250561a6d244ffb848264b45eb9eedfa98ad16c3056cd10568b61e62c6a725258170561edfda9052979de6c9b5b23eba9a37af92c994115a2d25866b1e292fad116be4ac20c3573)))
(br 119
(br 152
(pk 9 23 0x37cadf463ae1cf7c6a254824c89e2554a9c397476e50aba499353292a5f21e0dc932af26f41b3daa5ec09b6e6f839bfd625e78e23adb95172fa4cdf877711c950a293a517df35c7eb0276a4c0b241386453ed37f2bd10427ade65f430253c38e4498ebe6f92affd90c41d836230e4bf604c877b23ec89e2c9bc077da9dae77b735c823f1286407f259f1dfe232debe4b67b632d92f83b17ca5b9e9d2295f8ed71b31dddd51d4ac8ffa208cd7968d0e472f9a895ec95c6017a07e534b99b256fb12a473d8ba4c8f0e408667222104d8da07e524d54bf06465667e47b3b31ad45f87547221941b67994ac6a7b463325affe393d25548ca47d78368b97eaa8951af5917e74b1e994446f3d52eb19ded4e382575cac99ce86f2b4cfd8a79c0a29255957c0bdeed702a4d6e6766b9d4cf890f1dcd12a5f7394c91bfedede9db)
(br 162
(br 151
(pk 8 20 0x1ea5a9e497e6781cc4b30384ee6be2673d0a03bd4ce76996e697d85a453ed81ce6ee9d8ce77b719e7a6597ff67dd90de3cdb7ee4523f2a9cba0e85334ee210605e47bb45d253d8a1e585ccf61e35df0a1075497ef9ca7dfd32ec966ba5f33d3b39db42dbbf1dae03f719fe91c291edc1d8fe2cedb240e91658179a32b2ddc37e2913d5b4c5ccdf25ada739d9d26a4f0d414eed7ff)
(br 163
(pk 7 21 0x25cec7e8adb6f9869a0edb8f7d5075a113b1d617f9178892ec8b5750e342a6d33eb21fc13bd6719d95ed2eb0bd4deb72da48dbdabdfc46749f9621b021810dec47194ba1670757493f14ed1e0a0febe07fd71f5d525d6873d2ac96ff5907f1130ba995813c95b5b25f9a4a58da76eabadf4d09f4de56cb)
(pk 9 34 0x1a4ca2daccf76ee687e76bac8bc8c9ebe9a4658e25457a230f4afdc15babd84762f32b9eb91d743ee11abdc1413b73aeda7358bdfe98127603d0e933d2bb73e0fe6967073194e549b08d494cb5b41fcd09da6932c77ae84e84da04d957e7bbd91d741fb6d5d8cbf1ff1f2db6e3b742684de5b5b5ea38ab9dcd1efafcf9361d73bba65a9c72e7df17b83fbfdaf6e6f9196f4fa419cf601e3904c42f91102ebe51a7091d74db464cae6e720f49dc572432eb9e88dfe7685469fa232d77d7fb9a419235cd394bac2ea659f10fea60a7e209e561109056feee7e9da82545676b996a70a989b9f7b838cff5f1534913b642acec8ce04cc3ecc0cc66aff2dd90efef47605cb36799a7a0edb9cc2aeefd2480f2dc881c1fc4a04de8b5eccf375ddd71ec941fccb12bddb3ecec6cfd497f96c36652d7b99dce6e81a3c7869d72d7b41fdea52ee9ba76b9dcd1a85169b31d747a30f7b6cfa765b3da8ecf4163be2f704d6e3b40783fed4153fda41434bd02c73dc1c1fcb51f956e275f)))
(pk 9 29 0xf72718f51c4e0980a2763254df9d81932fbee49d1ebeb1317c468ad724e9898262d665dce7497bbadbee65997df13d8aec1931832e6e692c72ff92e7dee233d537191b724e65d4798904ee7a0c8267cb183237b1858af70e6d22992e856e09a6f25832bed93de508ce50a4467a465f2417382c7c64c676a47c2298a05db23b39d4ee09d321bfb69655bb7df2937581dea12b1732bec5118f764077709b0b9515beff75877cb1ef911eba65f6195f38da363218e5a692d0e4aaf9be494b81e2cccbbeb697c9687064954c88d8dccdf04a5c3649029a8a6cd03dbeeb11a2be50de123f383f7389992efb61abeb2bd8358a0cc2acd1e6d9056d39cca7649df119b76ed975bedf2cf5b18c87f25d6e70388bc733a4c0eee8777cbeeaadd4d6524848dcf52ded01eda471199cf497b6296e99765f639c3665494543836e5529361374f50dbee3c7de334cdbf72b0f52c4a84a8517c1bdd4c9212ae60fe0bcbe237be32437f6b30872ad097b62672a99d446d922bd1caf26f3d8262ffd8accf529daccb51ef77f819cd8c91)))
(br 109
(br 152
(pk 9 30 0x1bc4abaa13af9281cc71717d9d15a2f2e656917fe96e9351fccb3b74be231e1e5b920925656fdf175b6b2f0bf6e23aeb36e9d84eeebe2fa5a9a54eda07670128371f2eb8c6be255249746026c9314b80447190afec41b2fb9f188be2d77a158323534b1931cbbe2115e4ca5f132413ae632920737b9d2e417a35f2fd92437c9cb172dc45f11c805f44aada589236a97559d7d5b904c68b8296c52192d40e624a897f63bc1bf6819fee34edce9b520a4ab68cd8b903e9897d56b9dcc4198cd09bb7b5d22540e5a8ef1727daec65f647a6f615a2eba39c2b928eeb6fd28925d4b1703a0dd124975f20bdae2eba8ac5f674b524cb9ba0745f28ba9348b9763f8836254dce8b85525dc118362ec97b24b49240cbd18977ecd2ce0f7ae67052e95d9f17688934071efff0f5124bd45cabfa10284b39f2963d15758664fb292a31c1b5bdb)
(br 162
(br 166
(pk 9 28 0x66c9636128e220759f209ddf26f8cd2b68136214be718578d926a766e99a1fb731821826b6bd309d3148c1ee74cec70397c5664dca88f1ad98d98d830432dcad2f7ca762def9d2c4dd1891f1b1205c9e1596e637ae69498e23749269241bec28043525b4731b5b51dd2f40f8cc69f018f94ddcf60391b5c5933e5c927fc023aaf9f3d22b3d92456975590af5cff771af8d96cf4ea0fb61b8c4b66f334a4738c3e7d88a4db46d56ca4c38da48265e6687edc8ef590891d8634c1c78a71cc5745f36aa71ba00f05eddcfb7c8ee93692f8a4f8c2eb689d4c37e3fb524bc8cb6e361183b385f6d8aa5e2323f49e8c68fb72f89e0705636db34b38eed92fb6cf4d2cb0b297b65b6b62da9a760669b6f54a6daa293eb73db6cf40c276bba445b76b91ad12e5b47a5efb6c8136e9b2d3384ea737e362531f1951233e6e8e4b4ce564ee5bc95134ec46065dfa04a9457c4cb09cd2927a375380b8acc5b233e116e8e42bfb0e4da3389c53f131f130576e6e8aea5b918d94bb08f24192395b1e924af5c0d3b4b)
(pk 8 26 0x33d75b0c15f413d163675a92f988f5a4b6b32cfb7d4764e95d0a8d95f2ead25e46412dc460e0566e5b842ac305514903749eeb98c7b19debaceb531453b27fe367fb4988c56e945bbd969591428f6c313e0cb6f8a1b05b686ebbf65bba4be22d705ea80c24f4ba0a5f5bba40ed71496e2804464153b0c2b1c24a97d81dd46a9d9a127c026228b09bd4a281c022bfa455b2dc8c5fd74b0b5e9492a9adcd2411961f20b2a393d61eeb295636690ad2ec6dd50ab5d152808297586535b99c56c4348752a28046d0ccdd37a5cee2b49fa533da7cfb5bdb))
(pk 9 28 0x2fec99e23f656703c1d6cb2c1dee87991f0f1645fe13ea599a2abe49783fbe19be22f89d2e751c94c145637db29808254caa6d9137d8e4bacb3fa155e831918f929794a722f95f52f259a46a4614e39955d8179b7c4b70bc6f6939cdadd2fadac37f83e7545c951c96eb67aeb02e0724b709837355bb7eeb0361ef97b11c29544937529899e5a826f94b37d1e4af9056c97e2897f47b5a1565c1ac7478aa977cadf086e45f6651a8ddb56fc02151bb0f64b7ba18b8de9f0f988cb0aade563d3d9116a7f84c51bad985dc7cef918dd815bc3aea95659c8bf40525415ca3d5b339ed7c7bfbdb52053e414b52f5b5d25f17d9d8cac0819632a6012d9bf15cedb7592a09924def612b2e2492b846ffa2dfb112383522386c22c245c2da98eb84149540f47a9dd68b976484afd29bd926dc69e7353a58628aa4529b7e9cd261db924ea62ceeab7e49fa1ee75ce2703ed8933606c656b27b2e1764a5cac0aae7b7db2316724b6df9749f299599cf7b34474ba8e584b579653130f9bab7310dcac2b23154022215b29e989890ad9503dbf7f989be23a30c953d8f73e7b03d7)))
(br 152
(pk 8 27 0x2dcc78dbf1a99ea452c40eeb7a3a8fcce850f72beb4619398a58d7cb97d690c76dbf8708de475654452c837864907f32ce67724b3d6e6ea1c3a5f8b85624c5c97fb37c95f7b6a4dbbc8443255f95ec0a2e4e60bc97cd10c52a7667874f6873b88830064ad8dbf45cf44a4a9c9340f95b5517c50e77052f3ee31071c20de3b3ef8bed2f5b53b6fcb53da8a2e6ea1c6a0a9f3e4cb7594a5ec6d244465c605de942668d503c97865172d4cf08c3a882ad89f2d5f2cadfa76db0e92829884b5306c1aa940f2545c19df0296e89f17703bb6836495b222dbdcc8133276c29271a917c191c818569f4cfc81d5249b94f9b3e14b2e3475b43a5e6d8794aeb17c2a1cd43d52c5448f3b1b6a5ec95)
(br 162
(br 105
(pk 7 18 0x7d9cc14576637dd00e74856d72754892c931cdb9789451427acea93ba75472e48cd87c01319e4dc0ae794f7255c8f2b361efb658692d827192f29bafb2d1a996be32e310eec5e684be7dffbad66021123b0c4d65ba9ff62f55e37f732b74e62d888e995377e895f688c3f4d5ecc61affa8a280e3d8a97e5328523)
(pk 9 27 0x19589499e8f1aa6514271c85b07ed3878092c7fb1877a47657580f6333d328f23c51c805eaddcf88ecdc1156c7e02eb1d563619e3375172996245201455ba3911eb0916648c13e8c839473765f8fc4fe0f629b7a2104c27e8cadb04de88eb736f50247e99012d03f9907e95fe0ff1b095ef3e47f52d0ab4888b48c284663867f9896c6e3e017a487b0cd09ba372532d86644562f450a9d47a461d0fbd64c6fb1b511a76c67b197d492c6a872e52a4d32f51c8e24b649d618f2adb5131bbaa640446b71d489b623943e4f9baf60e64bffccac6b72532654f80282b706a8aebeef45b8e2dd3429ccaea22d1a97a111c874dd7a96e4ccb25b130b3aa21811c996ff230169c7c4fb2a4a1c822309cb3eb6b95b8d4dd04dec684c70fe26312c8e23b3ec3627b3745b14be093d00b9f3da4d3e9253fd833ebac6fe18a63117c509d59bace794c6132669ceb9794eb32531631aa900fff0e030a655a7f98c5532be0f5d5499437634e119329c7b723d4cb2cb91d196beb63a85532da9ec7509224f26638be13db77))
(br 174
(pk 5 18 0x4a9544ea5ded17d9612a3a926d864358b9a127c254ac96c2b30347c724d1)
(br 160
(pk 8 21 0x7a095926ed107c32af68c9145e8fdd49253c7990eb36a548af768475931d49625404495244a2461d43f23b76caa949954155d5dc3ac728918ee25263a1dc1f92a1f06494be131c1320a6d8892f9110950af6a9095fa81ee7d557f804f4acb97b33c26c0665eafa5f0e8de9d4a381c822b11d72df7c8e82b0a93438044e996a69e891dd3367c6e9f475ec9953d10ac15d2c26581d44f6466fd9e053dfb5b)
(pk 9 27 0x1be3d12a3136dac33a86af77a4d89027295a9265dc25504ca2945c94abbe22f9648b3524665159897e9a092922651cc8bad5f3be4ac714620e3846997d9261fe1534be6317f3cc4d92bc76598a84af3e678323991bd5320985110e46ab34bc6e67b4681e12af7240a0900b1afcf6b70f98c660fe65d605d03c6e551ba14a4957b40b94d7329a3340f3d8d44f064cb75beca6cc8dccf43f742a90f4bcbeb30e8f30952915447be17e3bf203a4a9e8543a105e2e0a1d13f184ab740799ca657740e1f7c82f598e07a5c658ea50ec209592158fb199e12b6612eb1143a5d877d26dfbee3c49ca2ab09947ac79cd32120c92afb49a1d843581e23b3e45511d388b7fbe6786adfa93e4478e2ad8531d245f2552c47521331e9312b17b36fcea75e161ec318798c73a8525398b347250e84b9f492dccd3bfcf63d95d1)))))))))
(br 145
(br 127
(br 152
(pk 7 19 0x33d6953f99cbe52ef05749d4194a81e40f8bb9c93de7bd5d111fdc5d922e8d2dbec388e0aefbc979a20c99e511a9fdeca1bbce492070da62fd170386e31252f77c7ca651388f92ab7d5553b73868e46a965580ea2f68d25929e2462f38d0e21d1c1410c1c1fca14bc7e654b2f2ba7c976884e934997)
(br 134
(pk 6 22 0x37d8c27195d649256c5b562d98cb84be361e67caba45fbc4667a498e5329193eceba4be4a077384ec27533bdd6d5177a6429171a39)
(br 154
(pk 8 26 0xcb8cca3eb3532925d698d9e09abc6b6968daaa99efa2518e5e9839d45b2f089c94f5e2fd9c8c06632507318f89e1e64b33ada67a841fc618d788558fb9ca1290963f7ef25c4e3a9764839157b4be9b47638f07c7773e126747a3fbaae97b40c917c92f83f9e24bc1c8f3649139d7afca67ef84a061f3ab5e0d773380fbe07d7e970377ad41af109c78c90682f8cb51f7912f0fb26aad75267737c699c0cb98da8b947bca41a921f3badaab7d2d94e309d1e4b53534d41f11ea64a3868a59e0693cd4355f14adbce477c99ef69492ceecbd6ab99)
(pk 8 35 0x11d75321f6bdf43f6523cba6ec425f0d25312cf1c7399a8e5fe520ad3093798d274d37f5e558e72996863bccbe9f52dde21f47dcd7a7f1d2ea95ce772914ad92fcaff92249a9ef32e7778883592f60feab09cc6350e4b033954cda16d0e1f0c9765c3196c55ce8ba07832f90fd721f1b493410c956d7b2668a5ca29706574277f92f95de14477d534d4a6a2e9fc32772653e6f89ca51e1acd8c729965cdf7502ffbbf0807f2efb0c7be5f4a647f7490da93af09df4499925979a819e71afa2145d4bded33c272df7b38559492c1782b0864cd33cfe4fe0a871caf21f3a8da2ae3e37cbbc692a89192f032460a87f2d4e627b7d85cf9be7733b182867055f87d260c8d1d63f86d7696c4639fd50cd525942747ad03))))
(br 119
(br 163
(pk 7 29 0x1f8a4a5ce4abbd10c0e50d7e339eddedfca81e872f93e876ff0d128ae31ecc8c643babc9544340f3750eff4ca58ff0aa77971534c68786c53ca4a6eb3092872556df456ab033daf278acc94456910c1708f4b67f3bd7411716f)
(br 99
(pk 8 25 0x4a5b997f832313527335115b4392ccd4a6894719320c8ff93da14c66bef18eaf318d6f24174bfd551c9eae84579264190a55bac14d4df255f947bcbc830d4bf5d1196f0a4d433117c9795d8e47a8e30f4d51cdd498665abe40d2dc4ab2868cd32f2534a4e60ed1357c8182bbd8d4e1b08e94d49b995340d1e2384778f6883fa397e1d6b2d9bc5d7105613df38451cd6b473e5945d4d1e233663df9534b5844661b4d84a36391f6a7559c33c719dc56b3f450dc5f147374d2a247672d92d84330916566a6f389b389a96df33233bde1a8719d2d4d4708688145294cf350d6669c95319ec42254cea1a3a9adf0691fb8d5a036fa50b0e506b9ca67f)
(br 187
(pk 8 23 0x8eef23936e6065a2548cbbecc47fa66350c471d879c45eb3098718e2d51a6f97b0876b886bc92cb41489f21ad31ed9f0d91ca1a9b38d532539b734ebf10e2f6c4c7aa2e71c48f668f40f11065f38c9677a899f0d9694dace7232b3bc38be9fc98c2a8edcd25a66ad9e4b12aef0e3de67e36114fd672cd26a25ab1ceabc6a185313136e72bf891d0eb653a684a82ad169c42a09b9a396d5feef6e8d1bd095a624716f1e8e3d686d430608a5cc89c7b0ce4ac7388e2465b1140f0d5745211b881c590f309d40f2ef397c466cc5d558adacdeff4cf741abbd9d0dc9894a2ba233d956a66a1ae10d49521b0a12bdd14fbdcc236f498de961794a6796a931e655a8a07b6bf22c8ac272891079afc7a960e835337b88ab7b35adf70b4da4b09e7f)
(pk 8 20 0x299999534e2f47f437458cda895e77d2f8d7560ff081d6b3a9bdf414be0d6d4d8524aa1d855feab7131bbcc29639d9d1e0fe7881ad3aebd1e9caacabc27392b441ad1359c584712562fee33bfc139aa4d0d958d68bbdc4ae50d532a18744a99ceb63559476a44ad128f397cc69973379442700fce9412b568f170e5fbcc8ab29fca93e4bb47645d286a4b10c6b777ac7ba26d0d57dc435074d6a61b0cf4709170de6b56b4355b0950e8897cb672f291e4f7c3694815c67f))))
(br 158
(pk 0 0 0x0)
(br 103
(pk 8 27 0xd9a21940f0ea4d328f4ba9a3bf652549b2466cc5cf747a4a2e930ee33659e3d4b12ed6b4566e9bd84140c837d16ed858c24020bcd0c5c9b6931a6dac1fa7ca2997a0fdec92ba151bc25589ea39aca75d3d97e1d53f71b445c7e53f735f79df267ba991944acd5f629bd5e51e2eeb10ec949aecf969374d99b07e4aa4c2409d94cc9364aca6f60fd745d3666425435332fdb114e086a7b2873d12a05cd7612474b50fdc1a829a664746ca925971f38c6a6eb299e4a0af75323157cba64d21a8dd5d9784a91bbc0af44bb21aa5d17107b3d03d359f25988728733cc59534b0acf82a9f19ba6ecd63dcdec9bc3a34cca5e1b)
(pk 8 32 0x2e9d6668bad28ba3c443a4b4ad62ec0f1544a8aec2bfc0aa58422e9566f903f874cf09c2a228ef953be6b14e105532d5d6a1b0f253529bc5f223d4bacc5436b0f81ceb11f4d4ec8aa25312542d54a7c38cd832141b8688d63584b89da6eaccdec2966999498341b77d49198481edf0d8e26bca248d60c8d5ceeb0ea52f8549f29e121dcee94935a8ed8548e5c3635910535bb8bc96f1c527286f434bcd332f7053bdb46b971af184aad248c6dd96c5feccaa6225d2b2889549a2e8e514a5def)))))
(br 136
(br 127
(br 152
(pk 9 27 0xc46a154b6f90fc0d44c2ac949a1d8eeb7ff08b97f2a13261cbc81904f7af04fd22c8c7b7dabc62543af22d8fd87a309724dc6576620ac9b5ba11180c9fef1adba0a1e60eb0eef3962c96a0c9481e3498d4bd331c523bc73afe57e41526fb2f295be351541547e1afc51d4e34cb3a4c76bbfd2f03bbaf9334bef50d2e89b2e01e31fa949299a23b745cd7297da2e1984f79ba5a88ed3b21135d3d6555ca438cd5bbe2f75a4dbe525f5325e3f8e6ffd96cfb3b88c0edf7b19d1c1fadb9ac3092ea5e876f928d648c7949447c4d655132504d1c87e67ef359ae8ebe2f83badd48e24fb5dd7fa86a664fab78b803c1fd2f45d44e2cc6473defd5db45a91649b5a1daf5599d241b2e21fceef30e2e3a955284d13e4ee9709c9f24d6fadd163be1e2aa8a5ed70e4f2417c43f30c8477676bc6b61817e47ab76a43ce501729c6068a7dcf2a261998a5cddca8cd14850fd9e382a33c9b0f14ebd32978aaa26565d17926335f252e8ba9be92c389f290955a2d445387a226eb1763a2e236bc130e199f255ef1dc55097bdb)
(br 154
(br 160
(pk 7 20 0x7f034e5394e1b2692684893507b079421fff227a3926a8d3e37c8f817313b5865d4bb468b2084f594ec6c3d9e2971788e3edd04c398d9a4a190f340da8ed5605ded284cd499dc2483d8ddd7589e6a0d255a8972949937cadd173998c68b4eb52ab33cbc130e66893435b9a8968fd)
(br 164
(pk 6 14 0x11cce0ca6dae771d7ae7743d6e53fe9f52719458d4b7fdc72cfa77b4eaab2da76eb29e8beaf234df2ac68b5faebee9d6c74d)
(br 188
(pk 9 29 0x1f26796582bd2f5278cee6f932f74a7ff1cb76adaab458b5251ecf94e348b32dbadb462fa393e215e449a920c35566501ed51e2c074d19dcb313370f25a499b81ced68d170df732a8b24d11e3943bcb24cbc4d79cf324852e586b3d111e4d161ca4d06d159b9ad196d5603a6f38758e8b512d969af4deb328431ccd73879ab45a9b44c3a8ea8fee58f2b6e575a6c8ecee768dcd3ac48e4cb563b62c1344b51263faac77a6a38d124f8a909deeb32d4e2f33a2ccd55b9ad180f5147ff882395babc8f13f4e7383873fd44ed59f0d334f9930c88ea20d16668a59c27db48ff560664c464b9f1526ec7593737fc47a7064cd8724ad85bb6bd48bfca5c09ad24a0929ed93128f3ca5baaf9c774dbdac1e67f58f833c7929b7b946dd4f679adafb0d38bc4ba33470e6576a5b50898279c13556ff43c794ecd06ad99510d131d4a433f447fa8fe3e31d791f598cd8b07dc5e5e689f2121f87492d5d)
(pk 9 29 0x1899cebbc9dc6e4d8320c97932dad3474d19d9a3c92667a523e518bac3cdf267989a8423b3d483261ad534b3ffe2d278cdcbbe68d1cd1848e4cd67b4ac38e7379268d4d0f3326ad1690483c2432ca2305cc3e1ffd899e2ee9daf50d73e4d3e4f9522738bd266ec8288605cf96ff5a1d81c975a9bf4e6fdb583c83ccd59cec5216c9add169219a225d4e1d527cb9a1ca5439e1b7483dd607f93532e749b56510c0ba1c5b2ebf0eeb6a561c3b3b493a0b2b5eec1eab4dbac83d0e66a083cc1c2fdee7b43b86e69c5e5b51279dd4ba2cddff8dd9cf0794d768ff97ab29eea13cd75b3625d56b4564680d0afb4f6db45b57934b6e75d8bfff1cb7688ed553344dde2f7039433e18f8c7caa266a09bea29341f1e3d729c5efb60f7f89ee72858d9176696c83d6a7d493ba3bfd5652a41ea7335265b439267352cf1e2f955918f8b30c81e619c3cdf2dc3043d9eb57ec1e1241ef9655d))))
(br 160
(br 119
(pk 7 15 0x1cb559ddd67699cf9df14aacce368d3adec7cf58b2673dc380b866eb3bb9f09fe8a54fec1d19d322567d1e48272afddf446b4f90529b56f730d0cce391dfe8ce8bc92dca4955b5df61a65df4434ca5)
(br 99
(pk 6 22 0x24df2d2fb916bbbba8fe43ccb6d4b9f52fb08ee34773c43f8e0cd9c1533fd82b177573a5dbe99)
(br 161
(pk 7 23 0x501f9d176bb534ab9929b3619b078425dc2da88bf9a0ce2c9965a3fbda751a61a9a1af6a4dfe5ba9d0f5cab7b2659cd7871aec25f20a41ea763739ee226b0782eb74399ff478b0ad0fc3bd3ff25229fa7d47623c5d47331a1947fd0e0dd719b94155b2f29803f1b9c0e87064b4cf97)
(pk 9 27 0x23904ce5d734f612971cadd0e0c9eeea4ad70a455fe1d1777c2732c0e976be500af3eea7950cce4a5a6f342ca3a89f937f8e41a8bc5fd7f7056dc6844e23dbcc8379c3549efbb8751ab74ba38721f239ba97da1d4d6bd313eab379bef6199eecb7f8177592b5c8e1943b761329f33a9a1d83c6b9c274bb5df63bc9ed4558d4bc6a537466587c24ba393ddbd2efb09d6e4ba4c32d725c30374fa931365513286ce1f3762c4bfdc2ab77dfd37d2e5a82b2a8a6495b533a6c275b865df77376da9b58e674d9ef32a46ffb3ff5ca3f47e2659d3382a97c879acf81755e4133c0a1925ca1fd5a7cef9b54bbe7ac138de73ee3ea904c3e5d33c19208d56a0d5ba39c5e97b5d0e7733c820c8d5a36681453f283c0fc98cc0ebebad48912e531ad752198e4ea122114bb84ea5e313ff5133750e5a7cf58172e99e550d0fd5ba3b2a0eeb9f5dd164b846e8299d8781c34ba05cb02f17587999a5af9cac453a6bbce67b0d514581a136f7bbb9ec6d5384e6852efb5c9bb29b4c42a266e833376799b2afacf7c3127eff45bbb849bb2f26d4ccb5c93e3f11fddf9f16ebfb513f0e45eb8eeeb17))))
(br 90
(pk 0 0 0x0)
(br 166
(br 188
(pk 9 27 0x1f26586adaac3a6bded64d55a2d25f40c5b6686b1bf8bc65c7f015f93a1f8bd7d4df5dd55c5c3789c23e4764cb71dd259e6930ccfb434d87c6f675b7b81ad1f17fcba1ef1d5174a2fd6627ba5beff5202f6f230551d64acf2a5a50d665b4d209578cc5b0985506ab029d63928e413f216f1bef07e7434f4777a1d855beab931bc33a265d16ce2621e93a727d368871e17e33ef2513ff2790cd266ec275b93e757ba999c3f385c48299a05b33fcb6820980e89957a9d7452f9390f20a369bb7dadd261999c8239713abd783526c20a520723c3cc3c932dd782a93617743b176f926ef8766fc782bfe7fb39268b9f56dfe5ba957a99fa102ab71b3a51db565812a72faac72372fc540bc89b1b33b7d483aa1a1d855fe6bfda5ceb91fea3937aad17fb1f3be0e2d9d0b38cf26498fadc2b4f01581b528bac769453d723b692627d263c677737c2a1a975a637f265834ce742b7d4e84a43e06975caf8b6a78fc7733926eb1c92298e390ab764bd58ceb74d96b9a0563d346eb329b56fa2db3e8fe2fd27f205416119cbeb639d788ff2c2e95b43f49a865a29972323c37499965f0f99cdda93d7ed2e95cb)
(pk 9 29 0x352fcfa493e14a1f7927d224c546ea60775758daa6d4ca5d6768d24955dcd71f875f969b75bba9732c0ef9118f8554bbbaaa88e292e771386f3ba87cf9cfb1ab1f3afa7943028aa3fec8e933bb37af536e75dcb92789bb2324f9897d1ea78a924da139aee9774ba371ca6fdc93748fc8ec2921fbfdd09965d3365e53eac7753d6c4dd3cb60e55a498ad65f5b54dfd875a6467dc5eda7c41dd7bd5560862329b3b02e1e608c550a8fef374be7f8f91e341ab6c26bcb7f6a789f9717e2e636e498a42a2e8f4a0aa4c591ee8526465eeb74bd9c520fad94d26d4d5b2ab17339db1e1227c19bc128b1c37d79f68ad7a848f615d0764c88787ef87a854798b2b6c792acdf25ab0f75ac767ac9c5e6f4b8cb7f83a97068a855596ede05c1e8ebf12eb7148f3724d251ccb2d4e2f5d054a7172329a1e61989efb6f8dd240f5e1afed74be99cee1a8f7aafc7737a9ab6924a5ab5efb49f79248ba9aab1a5aa388c1593165f2c2eb4b89e638dad))
(pk 8 32 0x2fc0e34cd40d8cd19ec3dbcb526606c19da8e4dd0cc0dc65b315b497b7a2ff41d7d0652f53c7e0d9d9ed119d70c0a5ba4b5dd2bf0bf0ac9a340b1713c0a0dc6cb30d0c74855b665494d2db3237e17025356d3716a8b89e61c3c0b86d13eadcbf3c40b8d32d1fdd20721eeebd45fe7778338d2605f6d30ad4c65b498de2e33ade88dadb43f94329a36760d9928adb2f31d3c510aa2e14f72321e5f7aa3fba75c751d54fb6979a2518be1d99eac2921e386a4a6b094fd1856a05ced931e62927cb60394af387be7786829cddd516ff5986ef49b5e4d99fe81665cea78de52d71a35f2693be947d153ec9b098987174d956e90a2ad9c5b494643ab34bcdd91c54cb2605bac309e152637a51a4bd25268bef8a21addeb1af177491ad))))))
(br 102
(pk 0 0 0x0)
(br 115
(br 152
(pk 9 35 0x1ba877f6fa4a773c4d2f57fba42a990d3e3b60c86b2f923dd1a95159f20f073925aa2e6ab73426ec4609a3f0cc69f18cf51d5241eb3e5b27d4428a67687023db0a1a8759f27d2f4efe4d1b137d8c13243413175f8938df2198e50e6ea76961f6a4797ed2d8e64adda327d860a63f9038681d4bc96f9922b33c33db5143f78f9476361e7b252edb4ecc728a41d77fc9f234ef6797e35fda766235775867db5e961abed2fb619b3614977d8fcc64b31858b8a497321a8d7f3be3183854a5dd50cdd02e9da2f957c633531ef907acfb465f924f8909e84866065b0a2caaf4ed0ea2f6296561e53ad544db2a66e9174a10b3446118859e390ad898c5cbbd6d4a1256a1a3df70e25072dd6c9386638b3bdecb6cec8f990ea4fa9313e4ac94289699253a98bb8cf3aa764b858ea255)
(br 112
(pk 9 30 0x3d50d57bafda3134faaa932fd3433374ca9052ea73d42c919a0e0eebc92a76d7d07eee22fde8a0b8333902890034d7d8175b42b7a6e8dd89f5af75849dd4302eb698c73da5bb207419c5d69cc8b8d60f293352e3e45c7985abe62e230aa5c05fedb3be1596ea74d090aaee6cc739f7a38bc27e422f40dfc821bd4a57c7b433643bfe22e33fa45c45f55743143bc5c47c5cdd9a7c824bf0b6649393640a5550e5f18c2638ad97596ff4934d8f4ecc48ea6f7d3cc2072b38b93deae93d30b85568b54aaf0cd4e5f50d1d87bfdd645fbca617ef692b7471ca6d68d16d6134be2b026ea97d3bbae64737f8eb011ad953ef8b6d9d3c8bb64872b1b8041a3792a7b0a4c6799f50cbe19fef53e3352e41fc714f9dd375a9e8862cf09fa304f398680f1597d1704d6d06f5aaa52e278d4d18b343b8f98b46a6d3848ebc639510fd87bfeaf104938c3f15929599baa6be427283e6fb1508a435beeb53544d53b6b)
(br 97
(pk 8 28 0xa6d9ebd262a8d4781d6d09de5a7837e4c70e0c87d262315b0dd60bdedf2d30ceb4493ee14e55f107865a932b18339befb333c9f312f9de1b10cb32353f648f29749e832c37599ef9053139b7da32d2f804bf1547e27c4652a6266b1b7589e702d594434bcdd03b7df25a96cb866cbc51dfaf39937445fbd742d9008aa234ba3f081f0d32d49287e8868aeb02ec3dde4bd1452550eb0dd7444abe6781552b41df9db290afa6ec334da1c243e371a92905b229a250ecc4139ebd4f0661324be2fb5e052aa4b0b8521629453e2911e181855eb47cc8196360654966cd07f6c4ca967827b3cd427acd0f8ca25a9941318a63d0783e622d4d40f645163b34b94f58e74f149687e155f14e56b)
(pk 8 34 0x7cac9f458e4f6fa871d401ff7ddb53d47bcdda9e9875011f8840daf310976c0afedb53d93e06a781fbd0ed2f4df536014cd0ca1fda2e198266e9054e7b3bfe85b44d5be996ca5e994a93e6ecc4428b14d61807bc6d4ca5c726ee487e077226e86d6194acf6216f81be9acdb994bd3237a97c61be818e51ecb4c06027d2b2fa4fb924a6aab4ca30e7b45804c6620c562dcaeb731ff2e20fc6c464f98bd0d5fec6a7bb81588c2bca8b5993e77169abfc87d7b654f51ef29e0dbe6ba6f52f8d))))
(br 152
(pk 9 26 0x2f5f6d96c68ac8267cdb42a7029273afbd43c9f904cb538113f56198e7bd0367c8f31f2bf0cd1e5ae1e7b01e8623fccc9b6a1894683abed9029f283dfe397bbacf6d92f97f3250c799326a77cec4ec879dd078aca588be3ef209c0712d3b1ab7674564be631da30cc41e5fcc8798d504c6db2c9d6352fc965fdf3ea1e2e0d7d04e1b563950c5761abe1ebb1bbe47d9248fcfa406e3a490ecd2148e96057c08f57c0ae7320e494c76c35df1f234d2df55e31de76494b36fdc6e8a91f6413db8c63ef2265eb7c564b4ecbf1709733fea46d97c92f5d250ead48662113ef63d95927ea765d310f6a53b27cbe63beb3e29d1a1ce26c6ef2ea7779085b541fb068be5247d59954b8c5f6683b436da760d626daee505293be6a16d49cc0ef975a38422b55910fecb665648d14c5dddc61afd31de452064d67612f397cb55d32a5fcad636473920f36b01c28d19646bacabef1ec5d28979c3327cb525d1)
(br 112
(pk 9 31 0x1578ceeab96929dbe8488f2855ce6e8ce6a47b173639f4fb25d68a5aff32bad6dd911855ce0d53b8ed64712e6a6f6a3916659e31b9adfe4b61455b7642399aaaace3c6f94fa6b4f065daa0c7920d5a4eedc4b3977539f4a747358709bca353983ba5847e7d535cf97df14387ef6194b59c68379d141ad633cc0927fce3b495f19f9f32dbe49f887e15139970a2a1ccb77517acc75a9a9dd3df50ed1b34720c99e75b588dfe75b987e157c9496adc1686186860a15fa749aca63a288d4e8fa20e5e3a792db223f28b5c3cddb35b4a419610a835687e09a22d8716af6658a6cb3c5ffc87367f394feb5396d0a5fef19cbe2fa9cf6eaa4d605b5232231c848d675d2627773ef4778689f50d14a5deb6e30fc6a06f742c73da1c1af472ff53d31dd256ea7170275b9ba937c4f50eeb359a87e92d93990434595b51e53ef92df3320c31ecae353ca434b531bd02e39ca5f439427b311ef7fd8ee9945d435ba9edf7d8cefb7a7dfc48ea79ec684b53fec3834b219c483b1d176fa87f22d148d1ba394d993bb7d4f3e8fd7e05a6438e41a0afd50d177d8e56c923dbec6a69deb5a72645234d9eb53c12be9d8d5ae1b)
(br 172
(pk 8 24 0x15618d4b0f2fda320d0e9a1cfb792d59be5d62581b4d496be61b6114d53b383286566dbd9dcbe47e1e7b8ca4f9669282a4c2a5e4f96694edadcc76632c94b05415ce6ed58c3f1ec987b65b52eb465f87414f446768546ed5db430fc64a528aab2584e0a7a9349ca3af2e747e53af8f95e7eb09ed526eada6694f1f8a63428cd11ebfa782a86055f250645eb24edc360d06c36b422f4b295594e465d5996d18e3652407a7bae3a9bdcb4a7f4948bf3ead12a5a9e3d77258dee344a1bfe6caf9a994fb4f17)
(pk 9 30 0x7d4a4127c196cd387a3549ec6b99097f4d99932c2739bacd499ce94e0cfb1425fa99436412e851f54d292c1cfadb7c4828a7b7559b0893a692dc6dfd93440a0e29e77589267a25dd914ef8b5a79da55856a77c50d86f01b1277daa50e18ede1598a7ac1392e760ea0a9e35879fe46875ed559f324c2bf24a9530fd141fc1bbe43929254904bfa730cecdb86d4f59b98f6927b44e8ab76ced4db2912a4ea9f9d02b1855bea7b650dacf8172e9da870a7731a95f28a7ac2be0624d3b6cdd1aa764a0d3aead66e763527ca656a29759e8f46a1d6fd253d3275864825223148da25106bacd41ce9ce9bec606be16b4765ae38ce94517984d766528a35d583764e91fc76d4daafb6deeb41e853354bda1e6b6968ddbe27a9e2949ed9751728347ae90e855324a2b5b4b429e9a2d96740eb323a9c323dda8bf5f6b317fbddd6c249e52cd7415163c0d5349d587b4f262efb)))))))
(br 161
(br 119
(pk 0 0 0x0)
(br 103
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(br 167
(pk 6 25 0x36c0e8a373c445123725ef127eea5d3ae1f91c160d99c0cf76b9c08853b0325239bcce9d81d34515e106ae96954a76ac06ab395e4a75935b63ed93d598326b)
(pk 9 29 0x2906c6fc1b3b4b533e2e0815c4e64cb7ccf02c58b92d563a75c1c7aa6b07bc60a39e8514ccd98e20bf225b2959de2b6faccee0bb222e1495ea934bcee13a6594b07985d8796adf7fbe5d267a2ad0296d0ed9cfe45d165ccaff349e96acc568b4fe976c9daab265492ddf8429991cf291c0e3a530396d2e1509d7b23c59dac377413de7f959bc45ca4281df2caef7155ed80e5371e700a3766394b9134d2dd72324b8f997e236b0cf6751734fdc4cb6d4d236ee72dd335677cbcce61157cbbd497d70aa6a17388ed4e4a5af96db09762882cf2dfbd4764da2f4bcd727f32eba4d86dd87b9fdc5d4bb5ccf8632cb87c0b86ed3087c7f1cdb211afb6836a733a5e0759c380b85bc9906ef10525e50fc18098fae6bbdbd40ecac3238325aadc69d2a860eba86e70a7100f29d41640796993fb2bfdf38472981038e5fa9ed779c4cdd73ae0d3a773d19a6ba39559929bd9aeee142740eef1ba1ddd1ec12d7a74277e4c2ba1ef5d494d4efa957bddb06ecd33c7983cf643bed959de2b4b3e77d0d8d419338d)))))
(br 113
(pk 9 37 0x26f67bcb45a6a45f6c1bf161a7f4be3a2d4373e715c8056e5f3bb04a6ae516abc7297b9f0ff2a8812e0b89543ec28ab341b651b8d441bca8b98869942886cdf6c1fbaa6a65aa90e6f71521a86438b2e0a0d9428a24a7d79b6f664a69de5c836a69c4452f6187d1745a3b052ea2d931f723d260a9730ed93be7ccab5de8369fceeba09fa65553acab38b84ec1e2cb2a43895ca5ea688447dcf7eb4fe3541b349e8f71b4329d7586a0d8d66432d3a5577028ee9f973de894dc4d7acf65bf13e02f60d7b7ae61b9950c051f095c88586f85cde6ec6da74c1a64cd12eb38837af35f1c99d96b364d98e35ccfd21b2987e9dbf1080586128b5e44cc36de0076d06dec994a41b8f32ec8f7f4658bfba7f265c4ba6bfb0d6db264d53f8260dd38f7dd86017d5ca2ce25d65519235e11a1b0c02df92cdd6cc36faca5d4bae4e28ba89593222a74f)
(br 96
(pk 9 33 0x45c4be150c2a13a9eff2d5986bec457592473aba4a1334446ea183e6ee5e9b7a835f7fe476848fee731ffd2eb396f53eee53e45c9f7fa6c7e14a2dd5720a490f8e5fff6cf948bbdd4f33a86e710bec6792875d3299d886752715fa74d9a238b04529f34aaa396cb0acc53945244ba18a9d0fc27498e146e25f4ec526c634e87327a067ecc71117df5bcfbf623fbc6f4703a9ebf11fbdf6e5a8663c22fb98883b45be2fe0c5d7859278dd960adc27674bd9d03b9ae925365ac4767da27318765259d7494dec739db2be06e32d5b5ed09dcece9b2be45a1b0fbd2e3641dd2fba787dbf1bc1b144396125a19b2b3f1cbeaa937792f383af23c5cbcb07aa6be4bdae4ff3dc58e6a3330d87199739ccb5f6ef14e6572dfacdde972fbecf706d160229e4c8e7e4ce7c6aab94ce390fa286e3a8ffb8ea2738d3a3681a8e9b25e54c9bc2738a5d4ea18e6dc13add7c4bd3696c95407d780ff447d91cbdd6ea6bdac16d5d2937c5cea71150cb4275ca5e7bef3bc3235fdf17359ea2ddc8bcfed7)
(br 109
(pk 8 32 0x38eb8c2b611c69d9426ec9f30b18fd3a4b47778b6159c5653b2e41bd735f672b9d446cba9bea23beda295a39bdce49a7402a7bd829dc16777427281dce6f6cfda1b20db29950dbd9954968f6a759d4f35d7db635457da503396c725b94469d6b906fbdf2fb2533c67db2ab9d4453b29fc6abc8acdca77a5d03d5b52f6feb92cb43f94ca713a111a6979ebd94dd0ae84402979749f2dfd9bcef47bec2a5d15845ec93a13d87f044b60ec95415eb81d851e5a7b446a778b989ac197d)
(br 105
(pk 8 28 0x16e138beca5ed1b0a7f7fadae3b2e54300cd995df4d39ae525a325c62213804eea1862e36e6cc38a6adcfef4c6ef7c94bfd0e9624adad0f20385db079b7439ce98e2db3bc15710fe2eeb59b08e277adca2de3b21d2e5a9415017b14bbd1e736cc5249cd26db754f6a5c29c4a18e09778623cd241f27a1ccb77bdc52951e6c4be5a64b4500c1b0843bd2b883cc8bdd1d77399c1ea51eaf8d5f5793e97dbd14098363504d444736b7ceabccedd6f7258dcb4d622aa9eecebc7b6087c02fb6e5b35e7b4d729786c5a22905ec6f06d55305bc3e6ea9ae4b7f65d)
(br 196
(pk 7 18 0x64d1d5281e4ac153993db086b17008fa99355f5c82204ea5d7af992656cc6f4886be207cce106baf03bdb7e978e37e65441bb68bb0a287d2ee60a2d97d680d41e75f39842a3d145b221c773a99145ffd077becebc6bc143b6d47a3f90f39a5e5a018b9bab9ef)
(br 140
(br 87
(pk 6 17 0x1178eb74b882d79eec889af92ceb9dfe09fecfba18a6e4674745ce6391ab6c0ef6dfa9ec37d)
(pk 9 30 0x44de21fe83ccc9cb6a50eaaabd3b36a44c5ee5369c93792647bfade0f63530ed92d6ece4a8a36fd4928645791b7f5bc4841b7b2dc906a1cad9bdec965a1faf3f5177531a647dd3a1c4424139cc912c9b9949253c4685a5605d2e77559c13bfdcfee1d7ec353b3ffdc7299a19f7b2091c8954d09cb50e8b06d79faf413e0ebd72d9933672d4371dac0b9f4540f2088adc6e3bcd44f1ba2b39848f99eb3bd32146733435da8ebef1a8fcbedb4cbd932359b7e24c86ece7b44de437cc9cd06e9c154c9bfb24545f1bd08be36fbd12f463de089b25f5b6df58c1582243a975e1ed4fb8347d72978e1ed8579116754e3d8fd141d450599038342359d117559f64e653af21f94e24b47bc68a4a369ec71def6bcb6d4e6b32d551b9cc671a829be651e1fc7f3e9b2ce73113ea867b33ee3daddee731cc5ca7c1d7ae68932021b31dbef888a0dbac99a7265e9b75573906dbf5e476d5f4c145f64b6283a6bd841325a5edf96eca2e0fe94d7a0d8264103807dc8e4740f5570506edc6f2396fef78f536e95546edf5bba85f4cfd75bda81ee92da7932e63789d726da3d0cf69777))
(br 127
(pk 9 36 0x451116adb0756d444ddb6c671777b0797b4a2dc1b1ec29ba49411b477390ee2a974d9d58372536ec398f25a9f28e24222f620fd0c299ba76c2caaaf1b472f68f31128716c32b6bb652a6854f25775bbdcdd93ea665ef55ef68f311de0da9d430fd35866f328476d82ebca876f92c429dbdd4e7a9bbbb0cde5362a1aaf1b4723b8f8cb8a47db42dd82937733ada86b68dc97d253d25cc5b5f07cb6490aa710a1c776f61c1b0464a9b8ae4ddcc9f15ca9c6d6194d9d741e64db65f1b86e78b0972ba750da1178fb7d736e1f91f4f6759a5d2728931d4ce3e373c4dde543bd86d120519dee8fca3d8d0a84972775d07389be36fa8ba72cf94ec4948ba94b4db7b18b8a6cb76777d38e32bdae4e261453cb50e4cfe25eeb1ec7d4d1fcbee97de52e48f4dd29fe283e47a62aaa8c74d8297aaa214388be4cf6d9b8ca8dc3e22a69d7297db66f5543fb704b88e62e1334e9a6fbb929bb438319bfa8a57ddce61153b910a1c37db75b6a38fb94e7f376f64cc90e6f717136a612719962c336c1bc9a7655e15364efbd86226687df17be506e9f520fdd5253fc7d7)
(br 116
(pk 0 0 0x0)
(br 171
(pk 6 21 0xc332dc40b32da8f65bb93747a1522ff4d96eea2da64ce1eb8379963778f8ea4ca0dbda69bc4dbac908d117e9e3ba0da4bfccae33f9279a67)
(br 158
(pk 5 20 0xf6ca3d8bada1c0245cf42a878ef529fd96852848a3e67995c75d1ea7a0db9dfe67)
(br 155
(pk 6 18 0x1ce0fe3c1b23f78dcc694eaf73bd2e4b361f618b6ce9394f6f9092937b63627a39965f41b3147e55a0fad4cf)
(br 81
(pk 5 18 0x41b37b3cdf109cc4c6d55472a6df25826ffb759bbceafb)
(br 163
(pk 8 21 0x12665170385442ff3743a7b530dd720d94d32778762a0da76b61f317b9ba021383a7b5994b1968694e6c26866bba93283644c694a69929a637a215b20db1004884e3db7009a61b4dd75bb420b7177564add8442997a84ea1a9fc5866b8f8530ac61d6f80a757589e021d17f8cb55b5156b6a77fa94d2ebbd9172669a9d6d32fdf2839657782699e977f87e3d8363043f754a0511993427fb1b1d720dafa4c7b86e26f)
(br 77
(pk 6 24 0x3e2ee98be4156050eb775ae497808262adac3608f6387cf6a23ad1cdd60a9b170087d435c82372eb0cfc7923dd33973638ff9ddd541bd7)
(br 183
(pk 4 10 0x16e1f23d34b9297d173892d66ef)
(br 175
(pk 7 19 0x2b6dc566a6eda389e8f615b9977b19683d49eb9331e3d44d3b0f638078c4eaa1a60a3d30a372dca31c31e8172826b31092d8514b5de947aa26933756eaa8dd4d60bbc894cb61a0763778f8e2de194f8f4972e6715b32c350e09fb7324a4b318960ebade4845cf33dd70a5c6aa870a8b724dd2e4898d2bdcde8ef607fb64a8ae69bd8d24b5de070fd1)
(pk 9 29 0x1f53a98be2702dcb6a494d924dc62a566ef2f9ee3a5c16d1d466c4de5a6f532ccb272e4a1ed487c5b0a678157ef95999569960d92a4dd22a5105f1306c0ae20939ed8935b609a4c7e026466d550d20ae2a6e191e8b1239b8a706e28778364d911f3da48f5821ba9db607399edb5774d91ce6f89ea6e86534a6d38dc44e21f32bd83e7307470102638e43fe7ca68ca97ed8166e9d451e4926c5e0a02f90fdfe81edaa6ce2aa9ec44274a5f11ed6ff55824f490fa8a8673a603b0a9a135b9903e6596eff398da4738f54a4076916c26ee009c79f07dba31f71c4f51c7af773ea6aaac46e44710fec5e04c370127ccf38f4c836db1eb8a2dc8e766654b99685dfae0034d3d388dc0af6b69424b6da893fae6f13681e52f73d18a84d74f8de5bdb992d35dc499373da4c76314d6d266f35c2b1c3f2edd87b09d23d37a97e8f2dd1f291d29ccb48ee2c69382ef2fa867a47510acb8d)))))))))))))))))))))))
(br 133
(br 171
(br 140
(br 96
(pk 8 29 0xea479e672cd7966f63989bcdf23b1eb13758a11f73a7e5373e626ebdd0eb7734de723cb5e65e6edc10fa4774e88ea8f337d8092b3f5d6394fe9e0694febda0fce50ee77fbec7686bfdce6fbcd83de9998d130c6ef5fd1e23b6bd3b2524e9591ecd98c77397fff7d9024f23efc537353e3930f75ad4fc2725599dede37db87c2c13f79bd3702ee44d8ee565eeb709ce4246eb9059ea7fae7d13ef51c3f1bb8ee9c0e69b7817ee4cddcfa3e47b92989cb9b329cfc0bb3e10fa6374ecbe77e72e75c3ca05ecd7c30ac867dcea483c33e3369524d2fd1dee29903fe1aeb64d7b8dd6893427121226089b0e4979846998e5bd4ea7b5d25bf1b91)
(br 101
(pk 9 32 0x516113d26f545479497e5f39f189f9b309ad698c73de537aa389f7f3aaeff4de1b911157e5262392d20849361a4bdda32f3cd6ed76fe33ed13796ff17888cf367039e28adf2d08ff919dd7fbbde629f9de59ee0b476b9df89867559bcb60b3ba3d26a640b3bcf2429ffb5d3bbce7e26e9d7f292d6fbd54daff66798a482134e5b3ebb8a787a6220d6f5147d79ee567ba1c39227bbcb2ac2ce6fb355257f2d35fbea24dc701ccfcd26d273af53df5cd72beb2993619ce698beb6faf943a8bac57799888c451cdfbf0eea379a7e6f7396e1d382c959d1ab9aeab1a4ce670227adc1a10dd61384544c8d9d4dc93a27bf3e5b0a7ff23a66a9fe62b718baa9b394f1e2f3faee0d06afb794e358d51e719cbcc6e5246d8fdc1abeea82d9d53fb2f3512d9585fa755e2b513b9cc27236c20b7d9f66f8659b7cf7bccc37be1454bd9d8e7dacc135b33)
(br 174
(pk 5 18 0x3909acfb5e6f77bdc56ab47026fa47630bbc2d66b960918473646dd64ccdcfb3b35fae5b)
(br 110
(pk 7 19 0x494723fd4ec561422784eef5cde6de15dfc2ba249e73e9ddcedf231249410f91cdc33fd538ad89ae9267dab2a412b04c6e350f868d68d9d4a2bcefe177dea7857f631df1d75d853f0b02ee9c2d7fab)
(br 106
(pk 8 31 0x8e27d561bee4a8a2edeaef0e61d3b4dadf4677c72ffd1e46e77a091f048faf3eeb824d3e72bcd14ea9ba6b32fbedae9d8dd82d7904ab8e3f32a67738dc16b96087e2409e72b29cfc87095b204df8f76fc6a93aa1df2c6c9e6ca87eef4533c9d892273bde481623fd6bc45afee2b73b7d7feb19c13f55797d3f1c88ae515f611ab1f72a16ef19f2f316eff4c679f3f5a4fbbf3ae4902de2d99d3645e2f3a26eab915b0415fd1988e272a6f209f7dc6eb77fa7e1f1177)
(pk 9 30 0x59ccc999bd9dceb929eadcd248c7ae394e9f06839d7446bcde22e77fb6a35269b5ca633de6bf87eb73a9bdeaa3f4517d5b8dd8947acac9249eb204be494bd7e66355fd0e40ffa76058394effa67bb380b6f1394e133ae8ae49f11ccf9b88e35892481609a15c93e3743a7663f63063ad8b17e082d8dab2d79a17354c6ebf91b4ecb6624fa8a1f9c9dbed25d65637d3c9b51635fd820993e1382182f19f1ce9cf7755bb6a5bd706f8e8fa678b135f2dfee7c62ce33cccbe3fd9d899ffced70591fcd0cf79bfc274382d4fdc8f2e513338dedd2f399a5c1675f34a70e1bdba9d8276e159a2c61980b756f35bfba49335b2b189d5eabfa89c85f755115a3cdfd1226782ef5e6eea981d3b43b9cc57f4fc2fecf3158d5338e6345e5f3135826ff05892764f8674c5e6248c9899cb687a7276de53392fe5b55eca87eff37a763975fa2f9bbb9f4569fa3bacab472513aa28a2209fd6823e0eb79a3985c341b44121c99ef35167421adfe9041ade0bc756b87ef573ff88b7c378dc129d58dc8c5fd82ab1a85b6a9b0a6f3f75c9dc9f2dbec8bf473bf))))))
(br 164
(br 151
(pk 7 20 0x7a8d06bb5826785658d98969e107bb63c1b14bfb0fda05e165207d4eee0d93ea1fc723bd56c086250bd0f3d54df79dbf2e4a5ea42271e33b965ff9c528d81c3e5cbd92dafff067d387cf61d7d47736fe8a7f8d3ffbb29ee6b12cd87d12591f04ceb070eac533d9df7e9281)
(br 154
(pk 8 24 0x1fe7392a76397587e87125d3ad42c129e472bbfa66a2eb2504f39e2515dfa51410cef51aee4bd2615f763943c929d2706cc53c49b96efbbf06ac98e8d7442414960fb333c83c4f23787894d2f6b3af56b90787dcedf9187889e61fcedf8dd7e232ea06d26f560f78a723c778976fd3988ceebf6fdd6f50f34f99d499dae78a53c1324a702ecfa5ed70f8847247bac8eb3b02c7e8af56d7e95744eed457f6754f5d28959334789ebfbbd15eaee88d6ed7c1c335eb32840e27bdcce06ccd3b3381f3ae733b4427fd6fd48ee8e960e7ddbbc2f3481c67ebdfe6befe8f6fc32c47ee73297fa4e19cef709279a8addfe6afd047b85fdfeafec4f751d70cf86df946cdae41e8a92b7297ac8bf771cfaff5346771dce52c9995bd)
(pk 9 25 0x55a559fd1261e00d892fcba932dfd3eacc01b2fc3fd7a9131da3e0feff18b7657ea3c3ee04c70362cd2647e74c6bf15bd7ead37e820ea3d4f9fc12675587eff738e56e920bc302cdc0b1775e7b6ff042fc7311e1e2bc661f263de092897d48215d9a7f3ee1eb86733c6e2b2d8d4513c272054f02e3a587a3debd72488f7b4eabd78f67631673ad74561da1ab311d91b2525ebdb515a6ddcd7ad674a386e70eed7aacd0a2e9d44b61da1665bd63d3cdab5c797b0a271e9e23959f50acf348e776594f1fa3c098e8c9cd6b87ee63bc90b596ff398efeaf6315109c3f1dd74ac2d7fe1e2bab0bbfe176395f38131ce65d2af9ad77a87f4e33a38131e9e3b8fdaee6b9c772b55cd8ffa26339c9bb04b99ebd56c3bf34ce2b55a8956c5ce53735eb4f0bfa3fe9e53e3c569fcee7d5b29a0b0c8153efefe9983400f29ffc49887cf78c1a95ce9fcfa5bdfd163ff5ed71ec94dadc42ab0fcb3e55bd77887ed39cd9d93b7d5b3eb747acbdd986e7bc13e958f50f0f7eb9cf7ea29feadd562b491ba678610efc815f)))
(br 172
(br 119
(pk 9 26 0x4aaf17ccabd33d1e6f40da7fa70036e26bf05dbd9d8173fc94b13d4d6e53bccdebfa1c12bfa74eca75bff01343d3a4fa8b744c19f8a9422ab43823a74d82f777382e391d74c6f660d3c921f88d3f379dd4d6ee68351e14ddeaf0ccf4178efd553bd44525da8773c729ccac9ff14fee1d5ba99df5ca7b9d4e22926bcfe39258dffe1634b5dd54dadd3b114943a3a7f7b14f4d2831ce033fd26de667e36c3cd2637eab931bd729dee5fe323fe2f2585d97ec64f368d4a98dec9dadd983f01bdb9a5fbdc4f13e8e5d974f4b6465680d2edeabf928c6c67c4aacb78c036ee84f97f8ce2f5fcb681b206de92a9f1e095226c1632fecc473b806d4e92f71998d1e5a2ecbf2794cc726b3e9d9e8bb23a594f5cf5737b84b269df60c8e0ee171ddaabd59ca2db0f3d53d0e672e89fdd8231fb5cf5dd9ecdef7346160fc8cb5df0bad14e0cf4f22d6e8de24b6093fce6d7a73a9bc0cbe23bcc7513e48736e39c3853ecccb4399ceabe05560ff9a1789e6f11ade3800de5514bf33d1e5d033749db79eb6694f7339da873bb7739b1c8f4f14f67cf3739cd5bfa928efd)
(br 103
(br 139
(pk 7 19 0xbf1dc1a6ceebd3226d70ea29e042459dbfb8c4d768f66c8bc6d378efaf9e633ced1df5ffc7b1f4e0b39ae6f9645e926e99d6eab7f80c27dc3b89d704c73791d82ed0f7421d5a7b9efae7bbfdda8f2d4772c76a4c3a8ea606ffe70eeca94dbc496a3cb3b76b8aa4ed6c3eab2b)
(br 174
(pk 8 21 0x13d9d675b98eac565f3ba466173fc0fd47b8674234e84ceab1588c2c5b6376615a3bfc1aea476177a9cf66c35d3d48e0b7faad2ecb196b755fcafe7546987679498139d9d1588c3f9efd439937c8ad868f694b8f6de13e9e9b5b9a3871eecc77b3e05887d5bfcee92e753d2e9b2f85e535bc7459ceb3299dc1fd2ebfb9d36ff31335aaf0f22d9c43c2f15b3a1ce1a9eba13c6ef35ae8753d6e9b07ed)
(pk 9 26 0xb325d597be1e27fe4bf0f8ea13866794cca12baa7248fb2a7fb960fcba1fe704c3a8469f2ece4b349826ff27c720e53ef7a329caa532bc6ea8bc4a9d78bccf7b446392f8adcd3136d556ff53671a3a6dd14fcef53da7612f4a6163d94e3ad9241292394753fbbdb6e0272a2df397f1c5505bfc00db4abbb55e41ec24a3b892fc552de331b678ea3e9e6156cae38e39e3ae9dde1154f57a32deb2096e9a33911d839cadb96e3c1f84f24f2e54b6dfa762a8478608f2a16de7cacc3a199ba03b71c8e733e926709d668f7b9d59d8923d6c4aee4ee9c3909497b9dd3b2aa7f871489bb9ba4f848f58e4766f19caa154e453c34cf92bd4de3bbf523bd18ed7ab564743aa3bb8da7aab3132ae9f9e63d37eded7b71a13078cfc6dbf3a3997c0599f39b7adc92738ed5913dcb39aa79dc1d8effe71bdce6ea5ccf7f96c19b9d25f25d7b2b0da5b39e994c7c33edd538252818e56e2ac38bf9fc6f53b2b7e1f1c87e1542cc20c2b6717fce75534996c070e7b1f7f)))
(br 139
(pk 9 26 0x72fdce936183412204194f05ae53b915ff97dc899cc8ff260d6ba3c560e4722f3818af0ca60b368561fcbb17fbf251d0b0c9e736177665a4dae530760f07f47accc2e2b75435bf1d0d7608ac174ce65de502ce706f6addae13c8f7fe183b07985dbf65970adced735c194c5622f0b21e4a27b7e9b734e78e5fc13a9ff565fd4dae658d3dc13492870cdf9fe0e7f00be72bea9ce06796c31c9d4beff559ceabf76bf740b4dacd7f65006daf2e5583bb459bbbff4bb9a1d3b494e0410c07f8b059285e8e4dd5937bf754b44b864601cceee9773a382cb586ff378e7ff01a9cd82ccb559d51c768d31efdd55c8302be9fccf338ee991865cdbab2e1031f0d97dcf7b708176928d641fd1fceacabf86996b92fc903a77f82f45b6a67969d57213a3d9549626a6041fcf2d7f3baddd5ee8cb53738d64c4dd55fcce32ddcbfcd30dbf2b6bbd)
(pk 8 25 0x14c964dd5a4c81776102b733fea2b608f4f4e7fe20447ee2b9b0f9eca70b7b49b1f94eee2fef45f734d09ff7223374279b204182b8f1dd1e0db565ea8bfaf9dae6e0bd4ff0fb041325162322ceec147a4ae4448b12b7062b319578d65207dccae06984940bd4eaee8ac1623a6b449ee81c3f7a9aa77375950f82fbbd732b7a76c318dff902c31b79cf71ac5a33ff85a767b2399c196d16617e732d94490b0cf96bdeac3e55bd96ccb1c43faa4577342658b39fbba6533bb96dc06c3073babf81dcfcd1fe755bbda8777416774599f6196eb88f4d87eb4f18e2dea61c783f45a382f47adeacdfbf))))
(br 176
(br 154
(pk 7 19 0x186a129a3f7e5b88497babb9ba410c38f23d49b91b77647dfb3cdfb0780f0c5fb3e760593306a27ad7b5df49d90ad1871ef350b46139ba978bb236d79049354443ce7f89357e2455cc8f4243ff59d33c134cc1ff7d80e6673cd8375eba1b96a597a2691ea583d63b510f975bf59f2091)
(pk 9 26 0x7763dfaacc667c2d91189aee7597d1df1a89b0c11776192e7633e52dfbbbff0cf9dc4e98c509147e7017335b8b06d7aad25ae0d25b19101c7c81ff53d44ff5ba9fd0f27c94fb903d6026910363155fc0be43f1e1424b1ac10fd1ea2a7a482d1c67f581995c6de05bff0cff37b8104f50be83e0f9cff739dadf0361a9e6fdfe131a3b07aad6bd4f53781d56a69d8163f124036a66f673ad0227634aceb7b1422fcee9547a0ed7ff654ded7979ced820cbcd8c5f9547d8653df8c2ed78892cf450a931c43e737c4f4ed8652e77760dceadfb184557ca7f70b93352a073de3a9e216fd86295e701fd0ab4400dbea8b7ee7c9a5aba058edeb09cd7bae9e6be991fce63455de7bf2d2f3c301ff9576efb0a7fe475ce7043f9ef32f3ff25beddab72d379efaf2ebd23c4f20583c4212d72e9bc16eb61959ae632eebc9f378f4dcb66b8f94f9d8ad86df94bbcfc066f33dcd538363d4f675dd91eba01c78f81f0865dc15323cc9a508324d7761ffa9c084fe72044fef4a76ebcf7e3e77ee7ab0ef4e6eadc5e63f1cdea221c319e0b5e609fd99))
(br 188
(br 155
(pk 9 25 0x8ffa065a776d5ee3bb0b9c4e5e7d751271e49e20fcba55e0d16d723d309f1e177eecb2391dda09598b334f3d596cea0fd963b63c55fa04c6580f6f23ca7561d2594f04eed70f3af29b2ffc8ed7fa9247b5581c3e62647f6719fffe8d641ffaa2c55e0b8faf6bf59563e8fe3cb8ed1da3ad79564cb55baf6b7f1fe7dab3e42cb622e6a3efe6f7abdf7e7f8180e492cb4eef740813c928c5bdcab510b754eec729b0b9dc067bd1b722ca2819b28807e0a5e10267eefb41fa98c639bcf7973daee7c5fcd4781d8eff5bf42d8e7d65a3ded5982fea5edf1f887ba957ee374dadc0ffeff94ca75724a2442acd340893a3828b72c8b1d64eb803d4cee3968f1b92a2dd43a781205fe226bb775afea4b23c12fac556e3b3fddd824da596cf611f71cd65aad66b436825cdb37f8e43032f2ac6225bc21eeeff617d7e507e7728983062f1ac974aec6e5b23bd8d3d509db533bdcd7e094c0fce37ff996038faddbf6b9033f)
(br 215
(br 183
(pk 7 23 0x97ff8ac4f5980d020eeff1b34966fbd7966965f840dfc2f4b985ceebc4408ad2eab7567e1678dfffcbd46be7e409f7a115af805e30202f1819b5f473ba3c697f2043dfbcfc3457d6470d9982748193)
(br 201
(pk 8 24 0x7ba4bacf79b14c561fe52581c45e0d3f24a98ad020373173374e53afeb9749356df8bebcc271df5c12b67bb79efd0bb0bbf777440d305ae4ce9fba875a6409179ddeed2697a5c97ea0acb6f9a7823a88caf8f61c3ce135fecb3ee8ea1783bbadcdfcd7a632e55e59dd0eb31796ceefad7bcc2f3b939fb9a19f9dd0772fa8cb2f1dd7d79bbb7757f4ff075e3392f67c11d007ae972e5985e8aed965b2e75e8731b05e5f32dd4f717c0e49e96ec09af3a84e7af2c0b32e9bba2ff76608754f663bb08665bba9782f59f58cb01bdad79eafb9997d47ad08f71133bbb94333550e1f92cb692d19ccacf700f5e62b3dfb33)
(br 157
(pk 5 10 0xbbcd1d0f559cc6b2876031fa9ebc6bfdd7240b7dcd15f599c23bf)
(br 192
(pk 8 21 0x4a2a81d8493442c9a27895e84e9d657643daf0ecf5159ac91b056dff424dbf9f4ad7e3ed58aef30aabaf90e5c71d51324b6d70fbe817ee4dafc5d15909ab30bb8ee3ba4894b09625e844aa117bdd965768fe2abd57f499dd3dd702fe979d5a6d24acd782d2579be979a4a9be9bcac5b2ab3e52acabfa23bf11daf059337afa479394cabf27c0e116bdbcf5fb7ca6c5506515308c97763d2b2e81df281)
(br 219
(pk 8 37 0x1faf8e6bfc7f04c425f6b8e50ff4fbea2ee798dc8f36ee7bbeb30898ef827d5b5100eeebf9ef5e0fb5c8bec2ffd517740ed7a4ef304e8e36b05af9259987dc6b2f53d72a4bec4698d2932fee6163ba3a1e059441a5816f7266fabea239c725a4c5ff5581497a7a82ddda8af31ce66077d83f5fb907cbe7d4bc70aa0d8206afbd23b5e985fc72791d0f23a5b117c971fa982d249622b94772cf701ebc873de3fd35e1343f1285a88d797d829996cf4a26b1267f63149ca2fde61e2f43d4d9c47f733ddd8d64aedf69703bbabfbd7acfa59b9bd45f9b53a8bdcd1b962243df7bf1ebaf06bd5251fe9e875c14b12deb33289103878bd0f5e6fb304f5257f09c0ebedfb78878341a978413afb054d723ef36fe7d0b7da4d5893ae81)
(pk 8 28 0x3d25b054e7584e66bfa3f979f74f7751c9efaf3deac67cc1476bd4eee058975e0e920ee24afe81f23fe1f1c49fb5632ddd0e83178d65d56501e1e203d45f2696f8bb35d9cb4ba4dd6e623a4e53dbace63709dcd61220fcc594debe17f5ebfa59f403dd5514baadbe0e29d47dd0e4b4912ddcf2c3eb91b8323a49aac2670d5103858bec2ab77704abfb0cb43c3a931a5cdf587807bda9786bbb1dccb25afbee6640843239bf7e679a3bdf134133da11369500f662f581490f9ee45dc8e6d3427ab9058f79a2fe0bece5a8aac819b0f7dc40910e866c1734b61f07e372d8eaf6ee0b25a49cbd753))))))
(br 195
(pk 9 26 0x59f0d3fc10c74b4c401b05957f58b5949e498f061736bdd57944f2fa5d78aded0da770965b9b596c11eff96cb1d8e8d644beb94eef58f77a00d9aa4a2793aed2f7587e09d38cb67cb6a77f8d24fd785c959ee55e6773ac8798b25e6592875dd7bbd415b2e3995ecffb35e67313e4ccc3b9e44f15eb875de6ff6a86dd79289e0e049591ccbf71e40eab3388ce74ca73f29e491797ea74bd0ecd76e85d7953f0431ac90f38ec8f5345e5a8fe55935dba17b53f67774a71edbcf5d60b45b5fdcff077a899ff8d0d36ba3c10c4f7426bc571fc0eee996341d37af83aa613a2ded7743e2b7b8de33f26afec7b9dd2f7a99cbf531e4d2ebd799e1f6b8ac27fb40e734fd33932043491d9767d8227a2c3446499ef5e498f5997d3f099c9677aae7ec923f0372b092ca110a7e5f5989eee2507058d791d726613e4fb433e6f7aa7e62f73b9cc468f4c7a9eacbca9fa989fdd2388dafa22faf340832ac6bba7bf)
(br 185
(pk 8 27 0xfa6bddc3a0b3546b26f39643dbf0db4c96777ac810bd1f7f17c8985c5d2b0375ffe0906af82c567b3d7b4c2eff531bc93ba7afaeb1592cab2e84c2e35eee733c5ed7f8dd700bf5fdd1744639eda66bc2cf516e841f85da4c174f5c228f1e24e991e4e08dc8f094b0d785eee937f902f021b95872c48e472c19f5ed826a9f73cc44f496df942cc1ff92cc4a624ba030b0d609ea2c40d3bac56dffd80bc1fc78b7b9ff23b125845e16374918d32b1a54e1fa3daf496543eb7944bffc561ffd844ff92cf30da076e1b42cabc45bcff2b02e3c05f9424f661f1d83c1330b86a2dfff5dd265397fbb9980b47067ad72d9af45eee9cb5335e34caa766654b26656930ea8e7bca7aff49874cb6697378f6b7f4815ae7)
(br 190
(br 115
(pk 7 18 0x1fa5bd30c92d869ef953fff35ed08e7f4d7f347d071e05ec920c8b6bb3fde9272af8eeb133c420b7b43f346ee33dec775beecd79abf61cb0ad1ff25ee81157897d68ceeb9bbb20473e696d316d1298b66d450efa0b2b)
(br 125
(pk 7 27 0x7ce7b19f5ca6d95332af09b3e539c96ca7a659f112db079a75642344cabdbccf133b3ec6c76278f711bb3e67bbbfe06aec62167b9b4a7eec3cbbbbf35ebcc06e62ba22ffd8fbe7774d785843188c466b48e8b0317c56ff45e55d)
(br 99
(pk 6 14 0x65475e54d7a6795f4cf59ff77bccc8d86baa0dd7bea3890e4277898197e26072a5f88567d4eeb19f3767b890483abd4c759)
(br 105
(pk 7 23 0x36be88d98fbb9ecfbebbb7346d3da991b73b38d2162ddfc99f590210fd97593c8475641afa3effe5204096fc1efb1e72a05886ac0b3defc22a6879b09e65bcc815fdbf7d92d0ef4ba379e9ecb62143ad)
(pk 9 28 0x61d7766a9e20723b09cb3427891d94740e5ffa2fbd45af3074eee6e73eaf36bc10c8c810b7e2f21d74422d891f178850ff51612f63be7994ef47778129b963b8ac9cb0583003e66fade652f86b111f2cfc44007adc3c4f462f3c0988f217ec761b96f30690f035cd96231117e2c6045f13f9ce73deb0f54cd2a2b7fbbf2079a10b282c6501ff4b6adfeb3f1f2827f4a6f445727fa3d392cc3163a93c36ac0bfcb020c24076fbcc73e26e700e6d5e7d53fd1c8d99ec3ce6c200f007fffd13e66266875c88d1c079965e0725b9c446588f5eaec8e4203cffdea3b28db3f39d024fd63b0b3e8a2c6f359f204bcd1b6ac99ec203cfc17562fc2401eea998899e55ef6212ea317f762c76f4e7fa21e0e1d559028b5f05f9e386c76a673133b1dbd5592d4e55a8e51089e31eeceec2c06be8b1a17e9c1a36de6139ff165d5b835af7b35e135102f5c98ccc229f84eb94b9a4ba46cb43f3d81ac092d472902eb179a842c7745abb069ff799034ca20b211e9799ec0cf6af2ae994c2653f3985bc43f4604b3e21fa328e52e819bc428bdffb8eb9980d0f0fdaffb)))))
(br 166
(pk 8 22 0x3eb2ded8e3e8d6bcd2be12eeebf2465d30750225e179dc16f6beb5faeab1598267f7530fae6496c5f8b31089aa6f45f4bc8787d8795d89e1bae684eed589bd740973266b9dfda29b14b987ccc3e5f2b25e5f15bc4ab15b5d6ff7fc4cc88ee9af6591f8bd2f29c44cab32dcb197f24b099b2fe2f36855534085726615b04ebadc5e2853cc88990856bf074cb35d8ac357e3c3dd24ae9a5e5bc73a9ee0b5e6e58bb8215bdbae4588b01e27cad9627dd13415cce1130cbabf5e559e974eaabdae5ffa6bbead8e2f4b238f4ac348cd24564ea4f1c92c55559021595d2fe1eb4925e6c10301e092b5b9d4f4fb2215ad9ee968b058c49e1eb427d2b493b902e26136f)
(pk 8 26 0x167caa526f1b49989e0b6b93313fea3ba151038da107b3d7e4b08c1c5555a3a2185e7b93c0746ca6563415895b00e35bf0865fffc9605ee3681f0f1bdfe36d38731bdd8302ff0ebe4a63c458affcb63692d686b3ce04ed9f7b55657692033d974f75e2113a70f977e84b0784999dfbb00caa4b459eb104b928bff09f04397fe5f86e971e7d5a3049782ff71a69e71582bb3e12375b01acf98bbb6f5f04cdf51e6cde6840fef854e1cf0eb9fe56221e17fc78b6b5dd73f5985029319d6ee44dd0bacd7693349a105ae46f99bda53d335d0f776c21a7b9594e7b032dbdad72057c45f566bbdc1c1a2bea9275e0dc1fb)))))))
(br 124
(pk 7 20 0x5399079fd4badefe9f9cb3ef58692afcd2bce617c9e5ea7d2b221132b3664c9129e990d0ddc5eda2680361fd18978b412dcbf3d10b46de55fd807f5eedf7d83f82a4b72b0da37fdc30e711977f879b3af54c567f996166714d36993b9bacdf5493794879cfd610f15addfe626770b1cb6adf537d1d074a3360c5c9599ce2f2fd4dfeee8e7cea92ae643476cbb7f06f3)
(br 116
(pk 8 26 0x2847d7697e7deb458cf8677bfa6605be9f63e539fdc396f5508d2674419795fee7205cb991831d1605d391194379922c37d2d7a539828b37c9a7ac9eacad399e387dfeeb4cc39f723e1b7cb572533be08dfa77a411cb73bd5fe40ae4191c8933373ea9f17578fa637f2ae657299a1ceee7211857f8e6e904bf90b7c4124d5a4be0a1c21a247739e402f0b2d60479373083a2c812b0bb1d7d57c990af067e266f456e7fb03f75a64c2e077760fdda8867701b2e11cba61123235ce3addb3f27e650bc9b1dee0d5f27e467fc49a83af)
(br 108
(pk 8 23 0x32bd471594fab5cd34fcfe05ba3d4ffaca7248bda94f5ce7fa650311db9ce71d6472bfa70f597abad25f4a17f94bd4feaf09f3b9ca670460d36bbeb26aaf2a8412b33aad4f4955efa7739b4e7aca7e6e8160ca7396be184fd32e04274cf79b7c555fd82871ca6c8e56a7a3142278dd8687339dd3245bd408e5a9efae5bdda361bbb5081ccf2fd449f9b89eee92989dc2eca5eafe05eb27aea284a71572912ad1d860ea6c44550fcee652b2fdea4753926599859ee11a7991ba8b538acb9a6ed0e3727cb4bf06059fe672fccd3f753d54f5c0b3388edce2b43a651fe816ff656fbba4dd14cdeaa618132c92ae640bfa112b1db3f7a9347fbd33a3a4a1c564922d75b)
(br 204
(pk 8 25 0x28470b91066b2d5980f26bbb00c8a9c488ed67d83cb630cfe4fe123cceea92d3719353f37035f9eabf84237eb2fceb2a9d74e521d49a0d088aa98bddd8385f99d2607fb04856406453f1e61765501dea6e5f8ceb63795f59f74c2b49a0f0e9a44e837eb31b1e6f534b5e1d20f293269426b61155664c5e252176888c20cd6c9a1a47645b5d24f4a69cb795183fad331c9263a4ff2e524a4f077096b04275dd99df6684beb3998ac2ec697e5b559edd70de9d4f25dd6a7839330386e976357f294b874a6ed53e6c493d3789d7ff8278dddd97c47733c317e6f6ba666729caa0639619ea7f30adfa23e0adc07fed78da03e697336317a03074dffe7ace7f8aa5b3d13a49409f6ac8e7d1164d10834fded4fe52eec6296249fafc2fd07a7f611daff0627928d99)
(br 92
(pk 9 26 0x3ecbff58a44b348afec817762747ae041e726979d698bc8d80696ed1da2b2d1cc97f49966c6c693179c094bac6e61729d2e066fccd1de80c359587121daebb3c20d717824121665d8904dc293abc76e54eb6e9d66e4c5e38bcace0f04cdb0510c95d6294bbac98dcccee7c5efb7a1495981b1e8689aa5499a62f073578425674a932f50fdd699fc8ed09a26624e05f384529982c42de30a9266f5be6365d889a76a21a798f407f6e2fca159a3378191b1bbb499a914e09ce3a15cbc46dc5e40de0f4b9293c1e62581c693cce052e523b49e83c6719e9d6c19e9c8b6bfc5f5782c8d928849e68735d4d6e134dd06e8cb655307a5c0ea61d2362acfe3d1ba6d828b53dae9fc2416684813d5dcce935580e988d80f2e11bd840dd6eea2f2dcac443eb05e717985cbe40b1b20f4fea780c7442eefb8bebfb0cb97f4ba4c564c5e46d4c83c1c05b2b7a1c24812daae646f97612876c2279079c5e074fe53c98dff)
(pk 8 20 0x1dbcf0cea7d7a063e959998172e618750eeb472b30c0c4856397be46d3f3d49e5018b7337391bf697996dae0b3929dcf36758ddf69e30efb4857ea73897bcc2c9347a0c73de69907097aa9ed72d954a65d76932513a13edc3f27f0e376a6c2b72a85da369925e38566fdd8167595ac0a1cb69b1bb6ad76bc2a834ca9cf41d53c8135f3a4c80dcbdfc2b034c97d0e7706c76b96d4e3753ca7abc102c45f1ceef5034b)))))))))))
(br 177
(br 139
(br 151
(pk 6 19 0x3a03cff379141be976abdf11187572e6fbebc9386a18ef3f08893eed8e46edf8446e625b6da39e0487873be3e0fa48e53f47ab53)
(br 161
(pk 8 23 0x3dfd5ca2dd500e2c2417828e6bf9a35e0df75cb3176e04b3436b45a2299be6282afd6f828ea99bd9bd1dfec34d82c34f7417826fa7ec25b4d869bf5e12f782f7f9edbe0e61bfe1b3eed4c3d436bb081d3b34b0d94c65d8da8a86d36249b9701a760b6fd33370da9b05a3b7e2ddcff185edc16f2d07cb7ba609bd17be31535086dab28772772cc1ca73f1e581cc4c03e66cfaf774595ca9c3e4cddc1203b8eaf7783fd9fd558341567166bf5c37857882cfad67d973ee1b7e3582d13e4f9eea8967336fe50681474e04b4ee50be4cf35dbfdaf07f1aefbf09ae63faa2df97881bb3314cca417bfdbe4fd0783807ff6130ddcf163056080f1d45bf4ce1bf7)
(pk 9 24 0x6258643cc69f0e5be1b2d29298664a37a08bb17e0d862a94a5d330a6b4fc6f05ef6d9ce7505c945beafe7715a999d8c331547c240906d788821a5e9751618171b704928e0b9990d8bb5a05b5e052b2d9f90d8bf9fa88bb60a5c86c7d33142a5f25af65fcd6db4fc2556d7dc8453f27e0cd6ef381510bb97afe5a7561b6f5e29ceee99cc3a26312369eb28865fc3f8bf6794a66eb4b9e20701976b94fddf667397f03badbf1b4f594434cc06cec9a53b07b5d862aafe345bddb6c2edf10b0765f177cd7846660bb4a3fe67be935fcda817331d02dcb2665526714a6f6119b0d3fe5c29694dafdb19c3ea6396b8c31f610bfa1765f99dae03a633954721e69f8170fbad8983bf14fda29999b83361176717bba97be4550f3499694acd7fa245295997efac29f8917e8aeb13ded21e1d19e4c67b305afe9ff7e5)))
(br 143
(br 140
(pk 7 25 0xc74e8bee43cfdbe9b355663c2e0bce174db7cb3238e538688c15469b5e59ad0fc05b9aeab0f7c82b0cb566f5dc6d4b86b7a117774eb8f5bd8205b0c353b59959ee7bb0c7968d829475d76fe11ead914ff0f7dd664646c0d15ce6f158d7b1eaf8877a06c32d6fc9)
(br 164
(pk 6 19 0x3fd82ba927a4b21ed71d52c143efa8ec3cee1dde9f02821ec7c306c0d81a9607c27d2117f15da617b4a1281784690ff5ce4b23292d)
(br 176
(pk 8 24 0x1fe359bffbe5394dfeedd6fa0b775a30563183ff3f1eb941bbe975a3812d6f84f3bb5c7059ff0d76982ca278bb1ad1b06ad0e83f82e7fb7d3f0fcdf926fad27fdd96c56966f8b6678d06e37d6f32a5e882a8d3810cd9fa5a8b7c1c0dffc5d5a8e7bcb82e53785b95823496070683fb7df51d2ed7d21ec96f8d605c6a5dea6f838bbe72491dcedf1bdda5b535387dddbd0351b6f8524a99bc15dd9e040bb9cdf1aeefa37d199)
(pk 9 30 0xc23d29fe259f1bb08172db0f37918d7427ba4c2706522643cbb2cfa4b37692c05fd205ddd73a5ca13a7fd28463f3fc4aed598bbeec0bb4fee6b77649ab3259abfe4bebaf8b35374200d95d9564f17b4cb6121ef51b4d203d72360a5e7e5226c26f4fc37ac777fe6f4bb5cacfa9702fdd95ddbda178170437d643a43c3f2d926c72cdddea0dd7895a42cfdcee17efb5c6505caca21b8dfe07920948aa4f81fb813777a53dc816a71cff1e5744762117fe8acb70e3d1de3be8acd2d75107060595d096c13c10a2fc08f2cf73496e321d457cf767ae9ec05fd21eeeb9c3f2d1ba9c96f69e81c17918167e05926e50a7c646cbbe7b8f21d536be6499318d6088cda2cf1b7c9594962707f6700b7acc8ac03cf48eca956d630a3bb99678f57d82123732c966b73969ee48d21d03ba566eec0bd78b301f252ed70b3998ed7df265bc8e694b91f0b5d24eef44cd103bbb3a1d78fc67c10df1c694ffe3d9f9871848ed373d92dce5a4f))))
(br 151
(pk 9 30 0x4bf3a5eca0d0ee6e0d9240b07bddf7340b7811977d0f24dc8dff3fa8f5da73fd0443ea26e933dea77175178d05c0fe76bedfc8ede111fb5e7bcfcdfa225df63989e2e920f0bb05c6a7f08eb90b0bf7c46d48a789afe67457abd23c97b468cbfbf9a35d2e63a7eee17ef4a7bef6bc0924665380de91e49026221c30ed7c5e92f5bc8e3f0f54dd510a385d11287929d3f0b11883c6ae45fc90bc615f93c517a0b93b1d7aebc293f49ff06e1192f5ce9fa59ee346f5bc0874e317df529c10f0c05927b1c1fc926f673ef383332911c8dcba6e92450f3c72d8f8ee0e25dc0cfc2a82d30de13c6eee6707f1e5ea9b9de040fc97b8aa6f09312ea7e070505c5b4761974929b29338f8ce12372eb96a66f7353f0385e610433799e05c0b0bcf102fe8c43f9be0e9febc3ddbc534f2e370f83f82f4bc3a1f96d3f338f69efc7b8f9977deaa19bb1b849743972699bc0e9f9dfff6c1f61866e68e5f4fa0747d1c5537edb282a6c8a3546980fb10b1b5da02bd4503ebc7fd31f8a7ff6d4dfcafb241f4797ab)
(br 119
(pk 9 30 0x228b56dc72f55ec2351e92ff80e99ee178748b822c817dfc7680efeeb6902d827235b6d8f7cff45031a8da12476dbd7e904f6ba4bcf7fa03831764629a6e3bebaa3b81858779da363d23bbbda46d57a99edf40c7262662e6b38f4a71c4e3a1230594e1d2fc611b78f7fc8f24c28bbe0269cde755ddbeed034945313354876fa4a7f45317fd3bf84a8a357a074ec729fa593f87f231137bcf814c0a5ef4f692eb13c3cc8dbbb4363bb8735079c5029a35d4945c635b0ef86bf4de9ffb85faead1743309662f7f83f8de77ae89e0fe6264b7fcec0c45ee1abd8f6721ac93c405358a379169cfc479dade091446471a859edd693ea3486c1425ef71ed83f8e40b230317dfd82356fd10462ec9635f2b33dd825bde23bb9edf4ceff7bb9a1fb0ae8a13c95d929fe3cc1e73f5c8e43a2799a37ed94e5068354b2d17efe3934202f45eb04c6c13812fcb629177c1a0e6ea7e1d0559e3b7aa25a076f8491996996c067c8fba48d08d95df87afe5a9fae5ecfa3fd7)
(pk 8 30 0x2b438840c3f7b5663298e280b97c2b0c751f43915848fdccab45a0c058f8fcf744ff1a7722915dc3f742eb00e2ff868ac551c97e3b91839b6178f44602f8de8d40c0e7bb10505e68f0831c31f1542709309b4db7aba4baf8e48bae7b1295accc2e7450391846de197ee02c5d7beed751d9aa210905c3a9725e17875f72d87e722b37acf2d10f72ee8ad081f7ff1e88fbcdb02f5b770dfa229edaef898a605d0a6c178d2b33396ae88e8b7e0aa120bb5c3a5af880bcdb099d67948ade9fbbcee5fbfc3699dedb436c665f8b0410ceef682cfadb3b586c105bda778b24075ae5d45298536ccfb19866ab3faf8d1bf91544530559bda6a9420bdffaf94de672eafe1ae7df)))))
(br 105
(br 166
(pk 9 26 0x697b3b46d096fd3b2e809d6c04ca8b77b5b374454c96db75eb9aff0b8497e6d44a2c2a629f77ffdca63da2c43aa456f442c7b9fa3813ae4f37ba3b0bfc9333d3fa49b79dc33e3154ee6f6086bbca12fc257f4b817842a9cb3c4ee7b7ee997c60dfcbef6a5ffca2f5be3d058dcf66bb297b5660afb9fde61899d17833b1b74922d71b9ff4c476093c845edf5869d8228e05d66db3c422bece9719e6dcfa9fb88b9b5325e3bb8923722cabd0f4ce9b0fc88ddf4eec76193e410d7eedd19d8b6c7ca2f4333b5eab37f8268e2225d88dedd95491ddef18c6c4bb0eef63e09fa0c7189db4ed6cf73dbea76c33d23e384589dc27e10a455232ef5536688b3104c3322f77d472dbe2973bbd4280ba9a3d829787ee7c21ff7d6da7e7cb36ae84497bcd821fbac96c37d0b23add2419e09dc7b4123b11bb9a1b99c048ff2c49c6fb2f23e18a65bc7677363c8f36db27e010b1edead0ac88948454cb7636c40bf73ffe904480b7aa9ffb7d9a115b82dec0ba267d05afc7dde63de09887e8e4babc775867ab7626122669e582c2375da29f69b38cf3b0dfa2ce33ff9e83b953bbd52e5f7d0adf33)
(br 116
(pk 7 27 0x1ee628f4a08d9acb4bf318fce22eeb7c8adb0e9eceb73e161fbb9f187dd4d661a148bf6661175fd8582a2d72df3b884797aa5c75924ebe5b6c3f61bea1dd7fe29bdbd23cbc7b5f77824c6fe611397f4ba048f3f)
(br 176
(pk 9 26 0x1f6b6bccdd09c5e69981c5209bdd1be567c6b83cfe44ab11210d7010b08c95baf32d8939c36387a37bcdcfa3b0556b70900d339cf760f999029b03846f35fd9c29c27777adcbf7d93e7a1f29cffbf2662a92df21229eea6d7f3c5d649b6f5dbe05ada2093c979adda35cbddf6a1b7e9fdd73b1ce977b93ec101074299cd18d13f85723cbedbe5b4ec968e00848747911b76f1bc4236dbe67f45e6212079c25f6ff3b979866377a8d4f13b5feee885f640b54026e99d6efb860f9ba215a220fe0b61fb3e81bf6f71b52ec2f993ce25df79c814d8057f071e572357a9f43dfefbadf7aa4c075cbcdceee498179d2efb9f8c3f676eb16e9f8840bbd46823ef79b1be4b4d18093fa62d34ad37a96fec978efb332fe972ffce5e61a97cfc1b840abfa5d72769ba1222e7479b0bcc3f4fec8bc9b97267ce6265fcf2b90042ca724d749290922f04d72c15e6b7fe1105afe4084e930fd87ac0177f88e7bce89f6c2ff6f803a54167773b1a9a89021ba225b04c425b335c9e84e1fe54157f6f3ec025ffe7bc9fc6e415100a6cdfbf7b)
(pk 8 27 0x2c7faf8177b0be6b65e30eccc99fd35c29ae277a8d6813751c6aef08f317bdd2d10235fa8e43efe4ec15aa00667be04fda69f84ffaf3629bbc07fcb4447907f3c53fee9aed6d10bd9bc7b998f7798f61649f687b99af30e83979cefec77befba6f2fef63dfba382c0fd61761ac6115f1aaad1c2eef37a835491f2ebf82827ebaf9c7b07fe13cb77bddfcc4ee8f4fdeac1008d5360ba7bf12a6673afeeb2fbecfabfe37b3ee11ecd49982e75b16d8f14ccf635614dbe979f38aa87614bcd6e93058f00ba3d2beeb8f7be5b4405b102d04271a93edf850e3dde94dd3fc3))))
(br 183
(br 99
(br 151
(pk 8 30 0x1aec93557b39cafd8dd3cb3c305bf9a9f109d5b49455369e25fde8194f1f0d51b5e64b776f911176f76fb6c204f72791b4bdfe1d259a8bb378183a14f7225b6f83b1f84346372dafc59154df7f2364b00f03619ebe5dd88b7c5db6c3f89346a677ec8152110aa17d4ff3d96cd64b0f8141a9a9d9d5b6663d19a522a8184083f9e2eedbe4f3bb6f0c7df447a3afcd46f95585c2edb6dfe26102bf9b428f70155a9cd8172a6f9aec74369eb083b36441b42fa9d2df99c5002f71f09c8137acdeac20f99b86008302d5e0ffd0900d142542a78264413a279affc05db7a13ce4e2650c39d2ff4b97)
(br 176
(pk 8 27 0xf70ea3c564f2cef335e6229686dd6f577afea787cb4180214338919979848d3a427bac1829dddebf86c708a9e136d10deda3a982b785768f3ba9e9f8675453e186d3c27ab1da086617156c34f3793db5532fe18bcc3b6bda770d053680c06252ec3156a4257f1552e3a6f299b7ecb617f1f65405ee0f9b579b05337b002dffb55bd4246d05dbdd3c450212634f727bfce2fa7a8653f052f2596cb43af575829a86d3dfd29d952d0cdddb6df6bf9eddefa1a2da6eb63050da6aabd7881179bb4bcffcf79b3bd3b6a2041837ac117e8e9cee1207863bb56f72fc09dcf60b205e586da19a3a67bccc626ccc04df0fe499032e14fa31541779b134eec32ac80c3f8047b40a5d43e93fc0c354cbf5fcb75e7dfabd)
(pk 8 29 0x3d0040fbcc6f0a38034c06d21d009caaf43e6ae37fb6d9d6fa9dfcfff507f3fd4979ad0a71b05561d971fc086a5368c652be01675d2f553608751e66350ef617a52950d87e8e36aaf0ea9b6c6af51c968281dbfa66357ae0ebc266965f5e66f4db3827ab43b3adfa75fd160b2d83fa4c355fd9d05ff7a7b1cbd4028e40a5c3fd62f3eb2950dde973746d12fd8e4143af51aa3e18e91f5361298d6bc5a8f205fe0d4ef707f0d574f0655d28fde8f3b82c0207d269adfdb686d86aba7b5ef54bfd)))
(br 81
(br 119
(pk 9 23 0xc77fc135bbc3a35ef83fc56d96da25fc22169784ef701ccf0843c2ae917eca75650c0ee93b9863b9a999a5ee6d12af80c8c43714ba0afb77b18bac744c77f06d8e463dd7eef3bd2a3e1c4db188de874c52c5fd4f1cee2206bcdf67b7be08148fc2b32d5b66618f9af5debe34a65314e9d2bd04ff2c4a4f3b9bc3f3197cb5de96612309e14a6771d37d6d7f299ef07fc5e68f21b1a3dd2f7bba1db79af98c7993e77bd96deb6c0e475b5deab8a68efea20beb046eb055fdcf8275d45a747fa3dbadfe5f5597470bbbc4f2fc8d9893ebf96a29ec1b1c695b7a55fd3df9f059a96d11cd60c137db6a220b08bd81e9bfc9dd38f756771abadee5b7da794cba8e5b1efd1769e3686aa606f60d469181427a1a661aa892fdcbff5d5e5fc2dd3fbdbe86d33478f74db653cd5ee5d39)
(br 139
(pk 9 29 0x613d388b1c99a503110f9dc1b89d9bee256f2669b9d96de93271dd0c07164c91109b55b0f87e6f02c7396f6d300e6f0411098a5f7b1368f29e1b6310f8a5b59a44322253592d9ede81c223e6af585501cdb4677754f7993da044b531562bd1a3a188a6e9c4287349ba7965b37be59cb22a049b77355323be0a9ffe7ba646614e599e4565f12d279903362a98bfdd53b9bdbe9dbd60b6a1994c49ab7f0f77f34653cd888848219c525df89e62799dc8da3c148bd45436fcdfc3a761f0aa0c779b04ad98d89ee3598e2fe645b7b346ff4ed7fa6f47aee9e3d76e5867f425a70f3ee373e59558cd53e26d09d16f693636bd9bac1378a48886acc6bfa66dab7e5fbfcdea6772ae6495f42c13eed0f9aec2382a63b5e58aa74ccca63423fe534096c42258aa0cf886892ae9f14de199dcbe699f93209de9dd4dbea18dc1677c5aacf14fd3360bece9c25aa24c94419dcbf7797d571e52f7176db39)
(br 181
(pk 9 42 0x14c357a39aeabe1704c554dbe5807902060d997f944e43f1387216625bf453ab368de87887b9a3e5588f7ce6cbc998e3d7739b16059aebbc13d58069be58669e6098723cbfa70591e86ddec6721f6d8ba557c9a36ea281fd228691b61e0e9ab6c4f75ad1b96c72e9be515f2c3f09f8ed67c5abad2a0f8669359f59b6a1b563c9c7682044d953466e61e5a37abc796dd109a37d1085887fa0b09fe1721d6c1a241fa220676eb29837b0d4b65a06c4a7c329868f17ad65b54ecc442eb619b4a74cfc4121f223ebd81b78879f6acc4df85b9aa73efcb36fa5113456180c6d1b93cb66f3ef58e3bc2b3e6f29efc25f2dcd4edd6f71618ae869cb04bd81a644638b4fa9e620665b60fc713dc769d87ea76fdd68a4706f88da23360e7e87dde9e28b1a2a9d3b618bf99355374f033d05fb116a26a93e5a1fb0d3235a7bfc467b4709cee6fc4d0e51c8b470511933f137d329e1fcc31acd10086d777f83f56fbc1)
(br 101
(pk 8 27 0x23631ac8e4ee8f3d902e92fd36db4c815f4a46e86c963521edb675be5b2070af1791ec6db6fdd2fa0a23206987df7a2be7d3cb677acdb73f563dd0f458079db3320473e47f526cee16326678a9b5878a4d9d71dfdab264154933df30afd3f13299e12fc148db192db6239b3eafbada41a6d266b5de6fc999bf323536773acb68dc6b6dd240aafdc99979b7167df96ef10f4b8a677ec228be953f11ccc6a8bf7354b46e9b2d902bc5eab5367543ff)
(pk 9 32 0x55bd91456d969a110a3d3b37a665b5388b4f0639298947619dc7be111fde296bbc028b3be9eab7de0bacc1a2169833377ba17db18d6fcaecc2e770561bad74a7b07fc0f8a4348c57f9336f2fc6a3048bd83ea7de61b5bda4cddc2561c5c729f3f0ba5a4fb19ecd191531f5997ec3ab18429a563bda7b5383a9f83f9de28ddbf37ea71f36b4e648a0088bbcc43325a8bdd165a0ac3ab60a7ff62ae65d6a27745b0ce42c5d2ac2d32a25b618192d0e774702e66f713932812f94f558ab2ba012bb2affca745f2ded3b94e2ae7ff2c72999ff164cada61705514cc17badee5761b1cde6369947609bfda770b09c817d97daa008bb82ff4ccbe4096ca7333600f1ed868e8b55e390f8d5470543266ee139025f4dbee5e47304c1350f85a661f8dcc1df35a1b2596b1a89da5f23264258dde8ac32e9feb4e3b279989bd32c34d8fc8e0f81e98bbcd2642f1766f6dcf881f73acdbef2dabcbe45168f97e8944991f978ba5a0c4c8fd0ea21a7222f1ae891fd)))))
(br 87
(br 151
(pk 8 31 0xa3510b043d2ea77d507c2df442418e1a9b8260ede66b5391e4f07f0e96d3b439664b87af3fa7faac6e1d7c4ee3436856f83704449d8f91cf6774129f36102ab5b53659ae96c3b4f60889dc0e1f20b7da40121ef4591a48efe0f85f852a976142bf85fb02c24944f6f09ff206c75b549f23ec137f237853605ccd62221f1b84e9294a9f6c3d9e82c15437b9a8dc9579bbb6fbd5b62cbe4de53bf2ac7bbf17e14a446608a7d5b06381d6d37afe34378d0ec991c7e4c0a9fb602d7fdf6d87f1e8f6fe0b375ec2edbe40a4c7a16db0fc2753dea1337e1a8d6b049bc151fe9a3155434c0a9e72c33110ea66c1bcc40b7e5fdefee28790f983bf312e8df5214240b60955fec3cbffd83)
(br 161
(pk 6 16 0x6be9d84d60fe372d05e0da2691a06776d4b5fe374753b7cd2162de098fe9ff16070ed6091903ebdbf7f)
(br 176
(pk 8 20 0x277af0fcbaea8dda34d9af05c731fd93bab20516010255616ff3d9de8edabd7e8f63e17ef7bf35f3637cec6f2213e1a0d56ff7d010263805afc13e825d23442221f3d8a57fd85f2df9dda62f20aed3cfb2e9046ed1805be4dd17a277af7f8dcf5a300bed36a455068f7052d3da3f484e777a8b3cb6095d9afff7accc187d0d881377554f50c3f3b94eb6031220543ff347bf109a32219936fb08855b4e5866128ef6112049b154182c778f164701a07e91f06f3)
(pk 8 31 0x2eac8116fd45b09eb6c7b4ec12abfa1f037bd1edf176db13d8e3878d177bd3bd04faefbcc7a81177d47da794fafff0ac9de1faf312220b3d8328b7824828bc13bd36022e955bf4a109af45aea896fd949f6140b37e4faa269cdac987ad1ba9ffa754dc44de2de7c6feac2d1600bb8fa879a4de93da9bf9d8034e13c020d3630f55c9b6d0e00aad362173e3543cb647d11e401da9f6767da706dfa3fe6d3c0358f6dfa1b62c0f4f1a37e27c71a86e0966148e558d29fa75e37e87fc400957f7bc5fbb56677c361a3faf66adb4582b0ff835e87beaa2c35943a89d509dec8736b6ae7fe829ea04db4782ef9851e7a0adb63fb3e90274b1bd45b06f3bf806bccffc201634b33))))
(pk 8 31 0x11c6a0b31c8d23e12373ef966d06b7847b513ca1cd9a5fe064fc47eef5d79ee44db1f29c99356db1a2dfc12f68f3b435cfc70d4050edfe7df51b819bc4445e7247f77c5829fd3c33cc6fb917af88e3eef6d40d8cb536abcb6e697cf65c3de9c957d851582df7c4021396887c723cda5e212da5deb3308e2c59f3047e3a2c43e66396bc1af57f7f97f5f1ea667e3d13de67ba28f74cbd7786613b9af50e8f5ec6ac61ad3c02392e8bab7e8dc9606feef4f69f8325f7cbce2d026180c8a356b2c34bccc1779b1c267e45b040e9e35f4e129b5acb6af71b884f64ce2cd4722e8f93fff11cda2708a3586ffa7354f577a08dc9ffba6613a6d79bd3d77e22f09d85fecf30fcb579fd0b))))
(br 99
(br 201
(br 96
(pk 9 33 0x6bfd8f8cb9e5804be972f8292a4cd74e0b7d8858612651f89603ae4bdbccd6d3a412a5e331c504d0cc976e9f0bde69a2682f1089130937aca44dc7233985da3a3a69ede67ee3aa9ca42566bce1c8ab6a041bbaad02fcbce07289e0b4996bba6799e0a866574a2ca4ce0a1d15424fb5d76ea6512e8fcb150d9482d3ef92efb11b1567eded23fadbeb6b0728d6592df53ecbe34d76092e9e2f99d4ffa6b90f331c96bd87b0e3eccef52c33fdef8e43f25e1a7b77e083ab47da5bba872d609efd41fb5e9faf06f2e0ac2bce64b9004c4c13ef86902cec7af34523fe881796205e845eb8dde12ccfbe2377b5661a0ae95e6f56feb96b045b4f29eea33ebefe5e62d9307ebcfe279611c12df082a1cf4e3b205799eadd0f7f3d666479b948efbf869e2b3293db09e5829eb5ea1bd67f3ed5796868894b0a6dd28f2a8450ed7b93082cc872b94380d3)
(br 151
(pk 8 21 0x1ddafe7b094d8e46e7d9b7b550c7902dfd3640beb0f08cf8ee92d7ff5527ab7ca73a10782fc467d2f50d84d49fc4f25a78bfd382807a8650f7c6105ca9b225ba05dca7926ede90de0b1edb335dd2fd4ee91a94903ee5c8391baaf53c89dd3602fa1b97ecb4e6d850dc46ac22de4094e24f66561b460a7b1f97f55fd578cf9bdbe1f1b92c4f33c456d3d58dc7b3af717605fb07e5d79b28d)
(br 166
(pk 9 29 0xf8c7dd8fa78c4c7c67c817b41467a1b05b74c1fcf11f1a60a7acba5d61ac12588eb9f6162cf8fd6e0fc7fe96e0d37df3bdf5b65a1d609482bddd67766dbe78d5853670f889cb0476cdb0d56125ff5dd7798debe3eeb82e5ca65f204cd25888287daa1c83fd76f86b04962d370e5bdfc7d42edf405fb75eb97d2e1b8455b3b5ee4a6a1bddd29325bacd76d76d97d2ef408d5eced72f92cd7ca9f784cd7a9ec9b7a6bfcb0507f56b735ee75e1d772978aac2f6ada1fadd831e69292da34b09dabe2f3f73cb3df5cbe5a33fd62fa378cf7774d2b6995db2365a775bb34225d8c6f4cd176cacb9eec13b5f6750b17d1e3a1e913bb8cb58225fac2fa4758eac13b99a3bf16fae7d45f609d5ecc62fedbd43a5afb3daf33b86e023a8fd823e14bd0765c298cfbc20fe97bba4a1811bde59eebe52b33dc17334c7b67d8537fa4df1642fe3f75982ba4f76902b7a6cee03d82ce29c7437f5a733)
(pk 9 28 0xbe2fed7eb815afa7176126a9bc16397434fe1d7bfd83bea4785d889da087f617f5e5e0a7bdb43f12f6c057a16697a87583331f65f7754320afe097b4a0b2d61375de221d0d356f32f335cb54ea1fdd3179a3c3fd6c6659564d2db0e9482deabf9d699821a7f7aada7b05874350dfd96ef823ae86c14bf11d87556120440422151edf7a49d39ba1fadd82f50ecce5cca96f6dc30ed7afdfb4eed3c3be9eb50e99af319f32a99bdd6e86dbfe8f5dad705b3a0f9ecbffb34b7ca43a11974996ddb998f4683cbdc23def1ae45aaf535d2f7f25f0cdd2dbdaa788ed4cdc7a5bebc7ad7bd75d846a3ecb90b008b77fad6ec108a9cee09803decb822f429eefb4bb5803c1624f891d87409eb4982b38ebea7dbdccc671e808d4687bf6378535c89aeed5b5d2676f9e5a86c149d36197ffa5316c7cd5116bdaeeebe34f3baf753dafab0a74fbebfa86a79aafa1ad70e9dd6fa9dcb0ef38a53df4d2f510a2d433b52e6b611dd45885f10fefea7ae7d852ffbe7dbcc773ecee02bcdd69444d5618469dee81))))
(br 71
(pk 0 0 0x0)
(br 195
(pk 9 31 0x8a3be59997c8f3de925450e996f535c965e93999ea02bcc8fa7a5cbf8cc2457a347a5b4ef330a077eda3049c92f5455fdbd52f6b9d333754379f1e8178751fdeb578943baf5f895942c2f3b6a5e6b0e8f596f599b347a3cdfc3dfb53db6059eb5d7f05e40ae48969ee987b9986a9d160bc8d9157ea6cf3ac75c7a9bd16bdb5c65cbdea09e5cbe47d3dcf91ecf39f6a8f5dd7f059b9f65b52e185fe9c797fbcc5d99aa78a7afe0a93f54729f6d7497ca6cd2ff79e53dbdd14f89ba5c2235f2f5bec14f6a6b93de3bd52f99833edea67472664cd7f05b5c363dd2c225bccbffad32fa5c4561ca1d68ddd7ab6dcfd3d8653fb8f6ee3e27f19a789ed0ffd99c4be91caad664b94f50a8753ccf8f61e27b0c0bf6c3bccc4f1967b0a05ef4ab20fe5f8062842f4c78cb1d23c4f0fa048f65675d31401ab7acb91e679f61468ee7d84526c79b72e0af5c24523c5b7289f14815359b0f2966956061fc2c370232ca5ea4b3352e32c9e408f2614bbb8b7b61ce1dfc0529fb045e97e8f2ea7817d43a00bd81698cf331c84b7cc844345e1fa6715d66f6dbd48a164ce5eb30b7aef305e7702e12fa5e1b)
(pk 9 32 0x1951579902b91a9579d328df7f654346f22669ed0d968f66a5fc4402ab1f14c3f97bb4f2e403ae30d3d297220435159fdc06d7af31b8d4243f6d5a35b80481346ce5a2deed3d86350575a866eae4971e1afb9af4a7480579ae5ee6a92ebbda7b4bfe2777d4f7355ead77a33a9e6099daebf8180cc4df58fd7b0c023d99d2996adeff606ebcf4c31c817aaf3771bc1fa3dfe5c08fb9ddeb05156d530547bd4b497e999801e1d1de3edbbaa6408cb1f6d4392e35ed02f339ebe21a966192f1fea205ea8f674ed0d530a5b4961d4ccf4140b941721c12ee4b7b4d60a6a6db3aa40bc36f307ac3faacb532bb47f5b467cfa0653caeddc02a71c7681adcaedf4a1775ed4b9e99c96f2c770a47b901a04c3b66263380f3e39dbf9f123c17dfec74adbee8ea636c2faafea1a9e396f99))))
(br 71
(pk 0 0 0x0)
(br 189
(br 87
(br 151
(pk 8 22 0xaa72eb6c8f8af4810ab1d6e4b45be673de9e516f3edfc8a05a23d2063f7e2eb0e1e14875b64b44d6518a9f9bf297f1bc2b3a74d16fb2b6c5d8748f4f62b92fedf53c0431bf80bcd287b3b1ef707299bebda2a7ae42c45a7b7ccf3db6fc5d82a3c814fd95335c88bb8c3f0a282a1cf03ea0fae56d23d66bfa765205ceec3c5b8d1b9a826897f012dade4501f1c1f05f528efc5fe3ade0879602c25b7d7fc8f6d8cb01fb)
(br 181
(pk 8 38 0x8fc1d780783f9a5858dbdd2ce81c81558a133cbf776b3342ee9a40ece902daae4cf8b7d7b173e2ac2d0f7c4e6bb9177ca207aeff7d80450848269fc9e666885b6ba7727ccf4ed0db1a8867e38bb17e80b8f4eb716809046e47c389ffeb6c6af8b9f6d40e373baddcd6227ca2198051f28dcee3e32fc2e27ffa9e6ce23d383fbf33804b5ff825b1f7298b783e27aeb24fadc6e86c778a1cb75bf3e9bcb58d99f517b0ee5aa26fa2686c5643e05c796ee69cbe20173e0c7b2237a766699e8a0988bed62f1bc2d56c3db63b93c67ff31ad8d406f6daebc13fa403d666961e1aff2046a455ad7a8989cd0bd7a78a216b77db7de8b45f9ac8661a3c848c4f8c79c8b75c7adf7c43f6f3e9ebb8eed19eff98cce6d1699dcb012ce074fd7ae406df82f06f3)
(pk 9 26 0x7fae81cee6f5e6876a76fdbe8ed7869e94979854781af4a2bbf602d16bdea5a019991fde9f8ba061d07f7b544a70d7b545da0adf8bad62a85fbd475c82cd61d662f0c762aa9e07798ba021eed9fe7a34eff453ef36db7eb900902ab7fe103444437999c87bdab93d9bc7b4416c2770096ccc2af79877deb140d35c76bcb66f02ef37abbf04ef043f606a2f6a73ffeeb8d79cb7c6339e9044e50372674edbf1b87c811d609dcdf8e51ab3fd29e598234fbc251288f9ec53ed14aa7f8082ade6c21a8e0155b05da3d5d1eb5fb64794e397ad7fa2882d68b75e50b7e22559d0fd2bb2da1db5e35ff18f1e6fccf985bcfa17817b6626122c777003f1ba56640b6c4f3e85e9f9dcd2fbff0178c34d7d590201e7c5589f150efba4543b205f4b5f6b3d7309da77114eddd6bcba1a376ded427a5a7834bb6f31551495f2ab05675822ec34d7d7f796e0b35ff68a776d8dfdd3b46e8ec13d6ffae5)))
(pk 8 25 0x23876d3d7994fc21b4265e673f4a7fabbc961c92c44c4c6e076e0e6df7cbcdf1207aa25c17ccb7fda338e403c1ca7f75729f9b60864bdf378171aa3cdf6a9dae68971caaf2565479da81f705e22119a73db09bddd11653dd9cb6f8be82fbcc27eede91b325aff2ebd37cb95bcb969ea7ebccceb6ccc27f1419798b74f7ba760b95821ad18a1e12d5d23c3b7f8a7cb7237b38354f351869e94a77ffd22f79eb33d78d27367ea3b256fc8bd17a46a3c2faf0306bea97e7c724fd1fdc3e0ccba393db97fcc9aa5ccccce03539be9e33fd0b1d525359a435beb3258d5dec25abcd94d57a0b0f915ec99fa81c45ff75cd785da783f996225b3da5c238d23b1147b6a7b7d9917484da626ee9f47dfe0135f72397c4ff21ef4e9bcdaf7f))
(pk 9 34 0x1ddc11c919eccee9204277552e00f4ee9d89a676129a7ca6f6371cdb885432dfaa616a96b2a62761e1ced9d22350c3ac32eb908ef304641378266aae4277a396129e98188ecce1660a58f45fe989c892e819930411a98683b575ca7161ae47fe08c371a3c17289e118392f66db047aec36d9b6f6e4ba0d05991e89ccc5ea668704c33dc245b3816db3302a6675599868bc0a99dbb6c02cc77ea19f4933876eea5e785ca77f6fcc3768f599293d62917b7e46494eac66a8d0f9e5a86675e6ea932659981699852303c7045e466799b6dd2c28e2ce38e89a47850437f88cd08492cce0b1c9ea99146b6e6467ee91ccede13915d51623281f708c478b32ba86ccd6846523d05e870e851db846dbdee89e02fa5aebcc813db1875dd2e88e5c8f074368f3f0d732608d09e5fe64ce6a9e29725bfe2adaf6817d5205dd7aa7e5b4f07e057c3d517282d7f33d0d995693b5fc293353c1c71cbfcca752762472ca9f106a788a1b6f0144b14b48bd4c8de9954fdc59a539f6f47a865b5f01a10ce04b48d7f1c874a70b29e9e0d06757fbdcbebbaf))))))))
(br 139
(br 171
(br 140
(br 119
(pk 8 23 0x2413114fdd6ee1a09e79041dabeef363be093fb929e9983ae1bc7753b30646477fa9f90638face5a6f4fdb532d15d6b913c0ca71cc2eed77a030f75dddcd4d9dec2bfb9a67db54796bdcdee76099c7e4fcb6afb05362db999dd675e11bc74d7a23d73c694ed733d349fdb9ee7ad7232fb5cd33dc1da245ff7fc8e7bf590475fa1649a7e5f5cbad605c7673110e989b9f3543f3bb466eb08f63d584475730fc82fa5b041e7b38881ce67bd58ce1633fdb2ade7b99f19f9a8e37d37b3dbfdcd0fd726eb086672dcffa09a9a4143b5c6f77533dc8a3c7b7ae72d2b)
(br 125
(pk 8 24 0x538ff06bf452502fe45f8d13e091ab93984e6b68e387595b29c0e77febfbbc954c0cef731dc4eb968dcd0185b381606038e6e538de0daef70185b464f02c46a6154380c169f01e1512d9df3b6b8de06c37893c8bf0d7b22b9dc09330d0ef4e0cce6227e3a0361380c2ce05ce7bc3cd7378a6ffd3b6ab92f9d5eede734e65f9243cee2b127f919c0b9c12c423d1a3cff0b1ee17bfc6d7388d262b037bb30ee0866713daeab4712b743e634e8f295755f27b5216c4a5c7b4a0d2323a9f1989dd1e0b411a36f339c5e27ccefb77a9c16bf088329c63b06863b73be6ccb32b2473b81a9d0ec2ef27c5622d18cc5bafcb3d193e8f370b6337788b099e4aa768cc64abfc3c7b471edbd4914834f7e1276391b059bb112084eabc132dad)
(br 113
(pk 7 19 0x8a672af1adfa1e9d1f9e628bf9e6c6add0fee09c2c45e80be7e7ca71e4de27b0ae51e48a74dbd617c881dfff8165629fa3e6387139df3dbc4416f605ad1ee19be76bfdbf3ed38891816ee02dd71d3f77afe5f7fbbae7817bf0d15b9df4ded5)
(pk 9 39 0x6f04859197bbed7f04dfe5f617385131219b810fdfeef5bbdc0767b1b9c6f2da3e5403c76e9ce6f6716c2c3e73a3c3fd08c9ba8e47abcc647f4cf1120b130e3c926e2cdc4dbc0bcaa1cb773ddc3339ec4ea9b817ce318f02cb9537dbbdbf0f7e7f82755ec9a9d97cea5b637688ad31bd2b18995fa6aa9892f84ef72366796c72a72e71adcc2e27b6a7373ca77dff08d04c3796dfbb8887d4d08cee9f84e526fe9c8203e189e318ef4c71e61a9ad39a7b9dedc7222ff3ebd73d4e0c7a0906759b01a39e8b6e47ab7df9d4e5a043c4eeceb9ac3fec3533abea3c909777fa67a289e414fc273988902f603a626eeb3e6ec3e928e8f2dfa57ae6ba9afe9d96c5bc699a391f07b6ac30ff7395b2a9996c49efd1c8a7ae87472304eea6bd34fa178f69c8e10d368f2dd1e0cfab4681273461894ff9eee9b39a4dc77a3bbd944729b753fcb52e07315fd3f408131cb51ebf81fdd75b41667eb))))
(br 172
(br 215
(pk 8 24 0xe7f9876b631af9e39112f9f48ca792f4ab09c4449f5ba0acfb8317c3f7524ad9ef4cde3eba9a165032fb9eab0f48d6c274917cddce9b771269f11b38cadfb9f20c743bfd7f7d1199cee167c84fb794e3c9926f132ad7d83a8eee37f2678f425c83774470be7093a256cbe530d23c1193729cef5022d2582d0eff32eb94dfe67dfb9cb63d05b599448823702c49ba75c30c3a6ee4608eee241d8c3ff40113fa1d7f8939e165f02f7e81b27c4abf17eb647233d32d323f9dbcac1594dc73d6099dce49996e78fef723d58070865b5575798c6b2877a29de9c9b54b23b2cb4c6f9cc4d099cd4f96d4c038e7a93a34464f75c7d07233eb9cc2eeab33ff91d8c6706be656b97c7b153f874466bff82c3f2da08359446221d532f8275dfe57af)
(pk 9 21 0x30b3d7eeeddd73bedf245cfe0de44d87825cf2ec6df8bfca522667b7e178eef5642baf25e3c7b896fddd1588dddb5134bf1d3fcde073c46fc6d94ff126782b3f97e976fd86920c0ae131b78b9d28c6c1ddd99667c993fb5c6be1e8e103ae0cd77b8659a4c4f5b416ab73fd23847f557af24dbc07851eb90635d3855dd73937f4166f3da067b42ccb3ba468b4f9722755903fe0275d84b5fe8a03c5b9d1e1f6305fd5b30d137137bbbaaf534dd04b7b1a3c3e225a7a5673806f74f9cffc8bc3c27476702daec29b2d88c069f3716c4600d818b63a8f73af8772305704775b479828faf16f9e922f9ffaef4e6b9e2f88ce69b3747b1f5c9b6753fa6096fae75478303cf8b06041789e3773525f51e6bf9f5612756fa06ff25fcb0f6b08cf6892b24d1c93ae84b61d60b197f9c73bdc0f5e8b3048c5fa7c552588824adbc687332c55ed23887fb5564080d96b68717fc987bc4e042753e2d6e9aed7ff91dbe4cd73daf1b335c7cd796d938f18e9a6f17e3e60a7c3ac6cdd154ff12561ad7e9792663ff0bd6d63635f794bb))
(br 152
(br 124
(pk 8 25 0x3d18d9e95b0c354ec65b21f44cb23d49eceedf55afeb905eff71d8cfbdce2782163921d6eab477bbd0f73bb50577f7b0ac50bdbb863574fcf28b9c2b67304443ae69e85a9d6e73ea88cca071f6df3685aac7265abdcfb6ad518d99cacf476e36180f94418f02c854e05dc8f71ce63d059ed4d330c7b567b9908473bd9597d32b75c9571db5408f45216769448c7a3f37a9903360599cb96f55e7ad19731cb6a67739fd1e88a3d9456773547ab66edb553d7)
(br 183
(pk 6 22 0xb652117bc613a659d637f29324d4902a74cafec26e8279d827ce8ddc6c9359512630716d047de36ecc71e06318d7f8bb2f9482c87b1b61d78ed4a6b)
(br 188
(pk 9 24 0xcb1e32c47df06b2e3c1aee1e46075e4783090c9a42dec2509ddddafe47fb64c70bbd91c87bed856d1cd968b19eadae4097c2f40d98461caaece44fda2075cbe1adf37633dec9789088ee33fda4c2f5fc816b8acdf8f0425d89ea178123c3b9517fe5486217996776be1a2b2849322bf9bb5b0cbcaf4b690be4be7b2ecb66ec0e3d96ecf84f12060b0afeddd843264cd451fc270ea9855aef6bbaeec0ec2b6a1e4bf2abfa06ffc1645828e40aadb555e7aee9fef606071e0689c89d34d837aa4747b39842f0ac2b62b609799dbcac729b3d819ebc0a9fd6b9840737c76b80bde8d1e9597c6753ff02c231e333fd1c1819917bd7bb41285ea78b02f65895be27416290720817a5926610bdbc97bbb43cabcf7576b3e2b37888da9378106e54068ea62fa36c236a4cf6d59776faa123)
(pk 8 25 0x5613a2ac8ab23a78149a9c56d59655aea4078446d26d5965567cb6237b4d6b6badc08ce9481e4fe446c2b6f279078f9caed19575e5ff11b15cb86eb7a4c0daf20f398cfdfc877dd88d9ed262b08eb8a6fef9443148f646c940749a17a5cc9bfe15444cbb02f17687862972a2764a3d7b499adf6a7524f1934550bc6f44327bb46beec11e744e8ed695b3e06cf099612f8688410c08632d1b29776aca913031bb4d5799eeec65ff91508f24bbe0cb2b2b3e3cd036f909d366b4b9078aa40d9baa46bd5794def4ca9e69fda302c85424435b5e5213c0368b22284a51137c8c7670b88ec4395209bb2fc76a58f02a0275431f8d984c6e3c2aa2665bbb81b3990401b31227cb588cdd97e675f25fa52de0f))))
(br 176
(pk 9 23 0x43b6581c9652671583f5675b98d7f02fb31309cc29344b6b0398382685e4ec4e346bff43b3ffedf2cf17e1196daf086285491b08d2be4777020389e6711b3c1bdd8cf14a9e66d603841f87fd26c1ee842aeec4665a4d3ac05a9032de18f00fbf7589e7b6bd3b0313ed7f7be4ec6786b7eee6fe3df66449d06041dd66be70cbff0f315bdd26f913df78c30f7c7b3b6781b26b1a4c46fab53f30c626497a6727e9c0c33e0efc0b35d33a91d6df40739dac790361bea9989c580c33fffae02f7e560fb04678b15a9ac1e67cecff07f56cb3e48c8f22d1c1c4fcc3e78e27f3b1a3760b45d33fc6f1e3e0859e8255b1319cd6273aa9c4b0ad573b0fd2e0b7ca9dae440367b0d326ed26957d63d27f23034c86269342cfbfe077fee6187c35d6fa138d63ccbf64d5b9d12740e7f86e27aacb6ebc25a55fd86e33ea3cac9fe762335b0c5f9841ccb0f33ec9fc1c17a845fbe046b139fe13a4d23f19046beece87e4067b108dd68d2ab53f9964f6780dc7af7fb0a76632b35f380e03a66b017866b4eceeff11d58e7d59efac4173d3b1982b60d2088a036fb03b5cf6c6ff3b95857f47c1a05aac45f656498bf6589e9b6b91b7ccfe06c33091a677eed)
(br 188
(br 215
(pk 9 30 0x2994d7d058cf1dae6f6ff29bf7a657b68c83cbfb469f890d6468167afa7b473a96bc081ab49e2ff94bf8913df61f61ef93c5285a23eeab3a849079b9ed1eefccade8e750dc69eeb560467844de215a13d7f1aeaa9bd957f4bfbfc343f7346e92eaa9896583309479e427853b3f3cf40cf67501d2fd71ed5724ab7e89aff37858ce92134c3c095f5413fdb8273c4f250eaac57282f23d46fe998b4f0232eaf4bdae53ff35c7c2ec1dbf2505e1dfa814fd1d8d9079423727d7f0399eb6b0f0e82c2d03e58f05e23fdab3ef589f05ffe4a05e2401e077894f7e6ba3bea482c1a67864c06958c6cd3f2364b8dbac0df65fe7024acce7547b6a0bd3637608567d7bdf817bfde8ceb48fd6b602f673c48787e0255de564d6119635f467e7c71bcf73dc961dabca17d6f8d0fccb0583f7363d58f51fae1ead06f3af85f7a22ee87582216105824bf777d33ff8eaeebfccb7130e89e0b11473fface6bdeadec9fa3bad4e43c27d5b9a65636cb32af60e8389fbf91d9e4c19deeaf313ede89ee702634b74cff0f024ade3dad04b1ca3d8d3e86b38ea37e54f23dc704f38f4bf8f2b0796729f9a33e116259d375bec8e5f7707af)
(br 195
(pk 8 27 0x19794ab5b42f298704bf25f3f21e1d2063c8fa70557d6633c58964f61e0ade8d14eb834eaf660b5d63b1549652f959b0f45ad85632d179448b64789ede4bd632d1ce6b37db5c348f4d63b2f996cf8775e657b8a7c6d0367a3716cf252a8b13ecf995ec6becfb398df585660aac6ec3f1bdf8d7ccce692d745d3204670584b5e214cd4ff800dcbdd7260d2991136591eabd787b0b1d074eb232fec93c11be6daf940df737196d7e368b326a9204b6b43da3ebdae8f7fa7e5f7d8ddbf45902b90635c68da2b2d22c23ffeeeea7e153ff7e4aa69323)
(br 190
(pk 8 25 0xabf1b31b115aeeeaca06c12056242775ffb2c7d8e735585ea740d88faf672d6105b119f2218e41649a7c0a9d036cf03cf287bd7b2a332cf8914236858249e37fd83340a367f9eb47bf19e7fb1611e4dc17bfc72c9a27bbb3af6ac25f7d896546ea740d9bb30859ecd7df96ad846c484e857bf2079c58ec2f19c078cb6f4fdcebf1965f0e9e2127306834dbce0e51bdf81797f294e81037565cfd67db51343ad59204ef8787b6fc2f678cb0b0cf31b46c816097cf76047b312d97f644cb1d9d64de12339ef7e0bff5240d846cfbec181dfab1d94e221b113a227b0929d7e46c22a60cc6d10cbf776de60adff9fe1ddf8c2e6d23)
(pk 9 27 0x1ed39ea704e9ba898de124b62e747823a70625e10e7f23e092a8d07c6f624f29cb5ce8f3688f0adbcce2fc8c68269c1ce7a8a3c731ad7eb1d41375858f612a71b5ce223df5a3c1a6e5ab6187ff8246da77399d84963544c5131a13f41673ac093c11aad1c6b5ccb39dbd4e788396a3c9548b3f63b2c89892573967fdc286cfb9c46aecf66bc1b0af9850293184ac42f6aad4e5f0afaa4081b07ec637aec121e4082ccb4992a3cc3dd7f60de719d7fbb1587584727b096d40d4e27e365f510d458423bc73ddec254e7fc5a3f81b2c070bc2b559271c0fe91665ba13da3f7429524d8b6aa70afeff84dc76204d72fbd08c5a99ec25248f0b1cf6705be9ec24acf71431f827d559f02d74b8f27b090adde3a91dc46f048115ba8f6a3dfea4e684d4c93753dabe31fa3dfc9fe816b99f3e8444f47204f6569b3d6d40d8213f5c1dc25f5a2fc56a631530351315826b3e0ea9917dff96845d4210b08bd91f1c8ec24f01b4e7ad7ff05a39edf617ebc1086be4cb17f4e5389492cfcdd5e0600fc109d1c5e96037b0848a2c16290596887b113e56452beb3e93205c4c2604eb127b7e5))))
(br 124
(pk 7 21 0x3bb59d5fc6fcec349a06d1fded24f083ac168eda67c6c768d0682c13f38a8f529f6bf0563acb6fa6c20902576f6a3fbfdbe078d89ee732c5644536999703abf1c863b5981d44445656cd73deb14fec8143b0a81d1ddd0ebac6fbd05987823053cc89bbeb5c372d9bdaefb367ccc9f6cea52cc4f67a9)
(pk 9 27 0x3e5036b36561902d76083b562a84e49b7659b7c97ac939904ecb8f4dc0b45b059d6fcfd3f80fe656fbd05db43ad1a5c5526694999b9d7ce3dd760a9019bc34cea6408a61134bcd994cecfcb6976d615932c71bd1eacfaa640a6def32465cb02c6f994581a58166b8324ce7f58de2b28b3d6ba9ca24f29970443fe1736d53e52fbfd56d1a7f75a3ebc30e7516ff0359e55fd0eb3ee7154ed4fe1d4b81d1b0dcd7e51a44628b5b17e339108326926599cea177167dbd759b97c414086f5609d4806ffc13d20556139ad179340393077d0a58a50a75d6c7d598113624112c06f5ecf0c70c27e2a908ddc709e0898dff423950b1d64cae177132d94d866e05b0ff99359e7d9fcc37aa114afb5c527a21abc4b08e51a05afcf73c959327a29c3a9fe5936f8e7a4e576a999d60bdccb376ebff2f82277c14905b3902656d4935825f99f164b8a5568f95ac55d398d855acbedf251a049c7f70b3bb9f578665d729d6ccefd0dd4f994cb14b58eb2629725e7e778e73fe9962c07abcbed724c69e9025b2b1ad94931553e40831f)))))))
(br 105
(br 161
(br 201
(pk 9 24 0x37f7a694d86420a33c5a1ca1885bc216eb2a4b015274336194c4484c161885178bfd19869f0853327dba1627f4c340da6e5882dec12fbb80b3559d430ea88dc6ae189fa613e6eef6e5344442870cd0deb81f0b3392efc0dede760a0b5b299dcb62cb3a5f0d734429d8163e8769555ed7377e972530b711bce237ab539d9179893ece85545953dc84216f374a3ba18a3436a92c6e8212214d262655bd0d85809d3713dc22e20a8a7bccd0e7b908f3ae34a6605d7374636fd2aca887e9dd30b8ef16caa86539f8ed6f2f857bc371dc77b9fab77c416a6b5ca6e2b62473f435c97c5fa25b02f7e511e5c4c1e446f0712835a454465dc070a92eba7f7a0b20a43fdcd2ab5b94377167ee7bae657b9de2c67530fc3e6bdbfd2cf7e375c5ec377dd4c424b37be94cca8ebd9f528cadeface3d616b9ec96e3af)
(br 177
(pk 8 22 0x5d99e4ee99bb78133594a6e2de6146ca11c4bfe36219fde61c369751456f84302bf57f0e9ed44d2e84ce0a9e2777b459776742d250dca5dbe140599dc099e620e0d2661a4cd87e3b335afe110702f79ee0da6c386ce2df82e26794e27bbd85fd34cc2d7ff880e6b27d7f616fdde5b43b7c7b777d1f2cd0d82b0cc51638163050178b4dbf9f82ecb986c173dc2d8d84f74362adf516fcdc7b910158ecd16876c4d45389665d82bbe3bcb8161b4fce044805f29b8ebf11c0d35bfd72cc2ef2ad02182ec3b660b9e29f8f608672d45be675fc29c5848ae04df5baf)
(br 207
(pk 8 25 0x4b35acc5d87d44cff2768bb21ec36fceeb322c2926d2511d1a5330e8a82e0ee342ab36fc17057a1de2c3659a8a517e0727ccf10809a615defe02aaf172169e56fd0d99ede7c9aca161a1b450f855d57d970ef15c084ceccd57762ec35be7a4a157ca2535fb88d6b30eb7ced2f98d97dca614946f2f8433812ce88eee3af068a19e8d0eb7bdcbe6bd4c3a7033f6fc3fde3b81b953fb0df2695fcc4f7c61d0aa897c176fc9f87c5f998ef0da899ddfdb9b8233662ca2c3a37455fd9dca5f22c77c6ce99e13aeeced2fafef647c317f6772a2d8fead)
(pk 8 29 0x54c6fbdaf1094891767ade006dc0b3a03a84cd6fc3e626bd7e3d09c699859f7a6687624fb8666b7ec70d807656f32e31bdc48cb9ace29a209657769f8f53f6f285ee15334bf674c45db194a8a660b8de149f32e99e771b7629bdccf655bc6f86c0bbd897e535fdeb4fa6ed0d8bb359422160f4bd958cca0b0d6377517c4674ce358417331c0cb9f569f77f1434dfc99d12894d059dee970a97f4b89d2ff8cf727f4d330ea8ec2c678a169ef0a5fca4127197221e3050d1ef5e99862610e28f105598f697ccddd97c3a65d73d5fcb35fc966b0f8bb7769797c3cddac3436b42dcabfa1b05429c5bf253db16166bc8acae041f7c771da9fb3a6799cef1b4d2f4b8218ed1531d14cd0d98d8886d6ef985dbf37))))
(br 166
(br 106
(pk 8 25 0x144e4dbd847b953747a10c05d7f6553b610a1f07e97d71dd2f3f17fd71d6084bb7e3999f63cb4cddd2f14c64cc4d1266be1cb0a974fc771f4ccf0208b2a1a0bc519e2d2f076fe6bd98ddcc4fd332672edeea93f05c05cdc2205c7c61534499afed814a69fb787c34bebfa2813d7bef7c930f93e6e8dc0bb7e69517d97d7f0cc46f092be566e04656af2af8e1f2674c934091fe884531f636b3176bac8c760f3373740b78bce65d64881e63e37db2af0c76deb52e686664a736125e4d8d81f2c8522d49336eacc72d33ca8e589c45fbeb8fb72efe6935d02266130fa2c6e5f4fd3b6549d91771f140bcb319cb4bac76c6daf3d115a0dc37dfb961f3d4fcf2c9f4cd954ed7e0f1f722b36bd6ebf9dc2749c11e94e66e7b7e33913753b6f309cd7f08eb9e9299a5f9f7bf71ff)
(br 101
(pk 7 23 0xa69dae5294b8ec8bc7909c821a6f5fdc471e79be0e3105827772a9cf5f298aa71788e04dce7a587178b092d1f4409c458d8dcd693eaeb9ae374b9cf4082cde1f20bcb1d4475e5c82c7951d82190f3c4226e0ac30fa9a773337e349e212b92876e45e1f6318eca6373c838d135a2cb858e2bf0aa4831dbb9bfe79432a92c4f9f74ddd4edbe1a5f1e66611d708ebc99bcbff)
(br 91
(pk 8 18 0x447e5df614cbd36fcdfdfc07c22932dc41545e5fd3f3b5a7aae7a881ca10172d9f865cfe3c5b4c53975baad1e077bbb9cf4781c94a745bc8fb6823eec1618e5d337418bfecdf88dfc4bd322f7787cddfa6110f975171934cc1d530cddfb8984bb37ebf02eb30bb04329a90a60a5eb37cb0a673f08b7f14f7313719ab407ef30c5ba557f3bbeaad4d3747dcc27fcffb6149a5c03e1edb7b45d9de55a629cb84ef6a2f30b98bfe14fda4927b8e8a58e5c079fccc4cc892b0925ee6e9c4261bc7987ec6fc37791fbf3d762a14828dcc510d662ca3e6604d738435961bf82ad37cb614bd1e0e617aee881599b1a8bed2eab7b5bf1476c897ebf9dd863e04cf974d950ffdff)
(br 86
(pk 8 24 0x1cc294a5c10d9c29dbdd6f80bfbccd7f3c0acdf2774a1711425d8150a1d4bc985f8bb0adf296de1133779f82a94708573d0202e27c2c51b8d749d12fdf61a5fc6517b69845e10fbbe87e7560e34ecc2e23961478944be0ba5d8666266a585434fdcc148542ccd6edf49afe29c22ec21b79af02e1096f1c968b15514930f3ca37f53f893f379ac9f631ac177df7842375af223acb9e776485247e210d131429348b05c45f4c522ee763e58ecce3f926996694953154be9317645e10a04c99b2a2373b5b9bade2145fa4ed3e30856be8612e169a04964fce2f9172dd23ae2dfeae4cef897f34addeedecaa9a7729eb9c4d722d79024b622858cdcd735ddab3efff)
(pk 9 24 0x39875d9bf71155cd3c85522478798ac97edf04d1e49f3ae0f2ac4e112feb7026a99c488e3bf27e3cff9d846ac223e02ee7c7642755ba2d9550c9f08adc2b3b3cb08525ba4939a4d7f7d854f172cb75f84e514cfdc226eab5a50c938e37735bf1e46610afe5f4950d1fe8552de39029f97e119996e33399f4e17752889c964fb7d4355b12dd7f5127d2655b9becf7df92f04e3b317c2e4a5209afe51fa71204ea78b7c7b63910cdcd1e4fbfe4be798c217173d1d82fa1c5ce6625f76d93e475f3dcf2e6bbf5e4cc99afeb9118f26724dd73c2b24fcbf1f1cd78cc8fde6be8622f1f2e698454ddee7cee9a2664f7c5e139049f1e5261e4c6e54d4d1cb73eaf29abf0ac9336689f5fb07942df8aed2694d692e76a18c1a71627fbc7dcece67109c82c17c5eb3edb2fa7e53a1b7e445facf88b7e4a1a268f3844ecc4e209a422e4acc726645de5301d2efc9625b3e11a191c462c63b6f)))))
(br 106
(br 181
(pk 8 23 0x3da6e7cdd1145a8613884e60b496b98d85c41db2e8af4e625f7f4d84e79cfc2a1a2df26909f7cdf85b5ca604375fa533acfc4368db81771f6fcf4f2c9566157d9a4be5982e1374271ba446980d96ec74cee0b2d9bbbf6faaf3b42582712cc88c66ef7aa0da6e888543ec61385c6c0ffd09df19d98e7fce03fc7692d71069ff9c5f4aec0f4471057dd79af3ec15eb9d63b39e82730541c18ec2c71faf9045ee3319ed5e39e167e4fc161b1d40993fbf4bb9e18ec7943613d36f3e8882ad)
(pk 9 25 0x1d4ee46cff2fc0b8525de8dddb104a2f5bf29109badb6f3090dd3e73fc0b9bccd3982d2f07feb7e3a6173e08ebae25ce70db9dfe4102e6e9b63f3321b10d8d6dcbb7e1e63d524360bb3c5fbfdcedf904ff0b8c0989e5367b5ddd82dbee7636db88140ae205ff266a4d782e02f4c3e371d77ee7fb4587494344f0aa221f4c3cd331e4f8855f3a5c69d7dce6059f964974080beb8f4f7e7ccb2985776d9ee6ec2763c22904e5e21b63c2213a84a66a61ad75131339b6fe944c3cff27d183faadf026ee3516bacbbb6b949f76cc6939fad1956953428ec1396999dfdce6db610b39cf4771f1efb9cc1d9f8dc82e793f3d73b47fe61a23762373f9f2827727c6e67d3dfc5028de86fe9339d8ddbf470faf8f40a7a76a66de70205c0bce5a7d7ba866e903fe61227d9693e19888f9664898957c4a4ce5c6843e6de54d2777325de8e784733483a8968d07cf739fd16851d074e6936fb9ccb196aee7e0f9ebe858f104cdc87643b63c21f308525c1c7705cc2be0fd130b9e28f447fc45e079fefc9db9ee7514ce2c2782acd0da86e8477121f1ba1c0a4422f41325be8bd70f7ec6fe8999b84343a51658442c0b8f429338b06b1eb9bf5f7115))
(pk 9 28 0x7ba7e87a6a2ab5bb9e23e194d7fdfb1348fa3724745e2399c2afe2ec9fa92ff0db1379ca623de53050de7efb1f2990589aff5fc137d84b5825ba37ea4b4d1a9b86f960b18abb64727ef96ff0ded24fbc0b8cd6fb4f849d337516fdde6fe1b1bb9f9bf1388f5244dd63c22fca4597da3ccc5b826820ce9b9ec252b647b0a76a21f436038536dbb0f171138e20b02d0f84156638a9df8cb68d3b370cefd92f468650ecdcf499ad0224e99d0b33286d1bbaea4b04e5269616bcefae73f780ba32040b4c9627fd1eb83e0b73dce22753b77e0dc882e663ec487d4d297ca7f208174796adc523dde86c15bf5f22a865b4fd0e1f112f9540b50cea24822a9adf2b377a7f83cdff38de7937eeed79ee272f9efaea692c6e5a7ba7cf71a5b1ac8e31bfb906edc2fbf20a89da07d198cde87312099e6fe0fe269fc2731925da793473b4361dbbf347864bde3b58de5827633b4a21692e79d5d72d85016c572d717e5bb76b605e18a1124bb3c1e71852762702c4b13c38248905c46171318537ebcd72d956fef4090cd451e5b154434d330fb2a6e96fd))))
(br 177
(br 81
(br 143
(pk 7 22 0x35b2a3bacde754fdddb09a48e2a4997653aa4777119ac427c36378ca2a5d87c2c30528db311f04dea6860c7ca1a777497d4f5ee69979e0d93436143581614425fcb246f049bc2a294cc9cd470392888dc3e86c03c77f723030246f5dba14547293a9ad2672fdccf73405f73c2e1fc05f7711bde5a9813ee03c0b25cf0ffd)
(br 157
(pk 7 18 0x3062afe3fe991b9e73e9d02b960d76d58a7b29d2373c0bd2755c85806d1d3af77704634cd53c4f296d82cee7211869bc2773ce788c35ecd6279a4b5cf562ac2d0e7beb39fbf6d9e223313b8aa9b7c35dd7cbacab93359a5df9411ca5fb9d4ccf53bbdd65b45119542399)
(br 108
(pk 8 27 0x14ee51269f5173a6ca4b66ea768ef6231ba9844ee5fc5957246de563390e557d602c47144423c69da9a6cbe8f4e3befc6287329cb9d4ea7f4c6a750205889ba9b73d4d1e9b95fe874360a52e9113280f35afe05fcf1a54d7949e294a17f96298b464108c5b7ea60de736d6a4e084fe0a2c395a6ec8a160aa6b9e92e716c366fa2daca77e8b5020c7c729894edfcb6e92f8e5f265ef73b1a4a9e5502c72e77fa9b6cb68e922399)
(pk 9 29 0x1c4231af9155d2b313b0ad2d357907942df7cbac4f53dbdd2bf3bb2adf8dcc4be6b0de771648dbe4946f946f66b7e67828abb6e71c4c454b4eb3e58201eb97bb7e47de1aa34e278bebba6925c611c363fc1ab45506db6537415bf7d07f118a17ea7bbca5154e88982c465a2c8210ae259e517ff4e7efe9aacc4ef7f36dbee77cacd151d25560b321bea6a21a156576f288daf252fd4f598391e04ee27c2f7bd0ddda5e46222072a9353db6df75e30178cdc13d660c4671bf94f031bb7c0e52eb67a7653df9af02c0ba1b7dbf7d6f0a3eb6cbf534ed246e679ccc825b88aa67b78de465a375305b19dc8153adf863b638851c48d8d4ea9fd1ef963a484662775817546e8e92f78b39e0f2e2e86460ee4a742ec148dce995cad8771ddb7d3287665cfb81cf7fadf80790f230bb5ae7b6dce6be9fde4592bfd0e77534bfebc07cf05a4902ab29857594b7f0d97f3108d8211d3a47d788ef022a38858b64f08dbb2fec4a5bcf73dd58f671e73bce2e04abdf83568efd655b9e8ea607021d3a2862c6e5a11b81ca738e2250baf9936e1))))
(br 93
(br 106
(pk 7 29 0x7bb4671d70b7afc4ce5ada9f818b733378dd3b34b9c5b9b1fe9f654cdd5228d34866069ba744f8e3af4d1cd79216d4d3ff4d77bb9e44059f85b7e3aa04933dc2eaca189fc14d94ea905888f9cf53ae750c8153379040c446e1f8b1174c7bf5455325b4cc1ffa0b057048cab3df0b042207ae73fac05a73f2af9c93336fe1b)
(br 151
(pk 7 34 0xe68538bfc36efbaa1dd7b0c72464b3e9dfb96c27530275fe814b6f74ec72097135f3c03224ae04e5917e58176a35ea6cc8e16276240dcf1cb7a9e021854fda33963905edb9c651c894ed4d37b6ac335d4fe99a9f82e6bdcf1cbaa4b35a9ce3567d172b5955efab021a36a87af8e139bd4e6c4dd58f9f77e4cc3ea69b86e99c93e8dd852681)
(br 161
(pk 8 20 0x115584b566ff70b73f734721adfd79ee0ba6df956d7c70f02df1a8e6e37827082cd2979e29761987f74d09862adfe089dc58169bab1f39a0fd5a3a7fb5036d9a898e52eff38baa24ea00789150de987cb6daa2f5c6312c2b317662074ed3686c3edab0c6f3339a35544cc75cd7dabdcb353a76978e50dbc3817f894cd434ece5d33a97336df87fe85b4ca73659f1f61be885bf16b7c03df5860b5cb6a1f7bc729c1472388cdbe52a143cd22ea9afa7ae53a3ccc0a5514d6b88ebc3e4b00f4b82d36bffc46bc24dafa227c84d0d862131ccdbf6f22ce6e182c371edb7f59f0fcd09c4de0fd3888dcd762868e234cf17ebb59f342f7616a9dd150566c96df9842dd5c130ba83)
(pk 9 32 0x97e37794e8dfafa78b2212fb7e2fc36b921bd729ec11f16acd82cb21b21bc3160d069e5e36b35e30b8aef814aa03b5ed771116d6d76bcd70def306fe4ba673f0d6bfa68bf778f83fbf266593e4f26be192c0a5514d471f3a94e908188fa575e25368b74d25b61d29e2d720ffd0bb537dc33e66605c16fc2e29fffe4a1a576d76149874ff15444daf2e1d1551413332561e7fa360ee108605854bb0bb02185d34fbf2c0a896f0a8767fcbc9da2dfc29058532c0b146273361108dcedd50bb529a39618f8c2e5092fdb23634b2dd62783b150366f2d3817ce0f0556091fe6646c935b614726582e34b5e6beacea394cd82cd2289f1f34b5cea626e37efc0512390ff79bf2858278a762202fae5fa6661df711af534553ae53f287ae49a0b29b26146e176073c51465afc953f05f78160a229b1f074bf6153a778a8aa372d7c92bac3ce06c8135e2c22e249efc1872d7499fea6cc14efa848d98b5e5))))
(br 99
(pk 7 19 0x184c23dad29d1f472e7dc5fd585816a2a7427e23deb9fe558b57e65390b3a98ee4a10472bff5d48cb820438b331ecc7336f1a4f7ce39a168e7feb9966f50e6450dfc35be99b297e0cdfa67887db5228594f9908b88c63fb6656cdac530622395c9d584168e408bf5a6f30666ab86c8b5b)
(br 87
(pk 9 26 0x3e8bfc305444e9d2fe07408d7fcb28287c454ebda63b1033b39fe27d7bdc9b512df1b94d16b0e298bba05d3ce2fa127b8e7d033d90252a7d9dae5be5b1b84ff9fe0347d79bb1b9ec24eaf7231efaa3da39d79e50e6440be8725fc077348d3743287265375e7106286f60b8c31ffc2e6dcc8d6a54c34f326543f739e1f2952dbeb13dc5a0e3897f91250dd413d5d70d58a4de14b82463b3d833aa39880dbce5b470d80cde1478fbb0ce25fd4be80adb639413b1abf28eb8b28ec306db38b58313910f754d8335c48878501f7c3e0304b137d691309deeade37ac09b4ff7b10f6bfb8f6e5a391814e20678a8661697b4f691b2987ea5c7ba7985d521bf887e8a385846df5b8b0e585945ed2308ca118b96eea1def1c0b6d73178f6c71cba6f34f6c5239b88edf161cb8e947b57fd2e706a85b0cb6abc47f2dbf0d459afe6dfcd7a3a3228984b5fe27a6d4ea787ee68dda50db6adf8321b8ee73c6c085395ee624ae9581e78625ad5026e9520928dc5a4605ccac345ba51c0b99f7b9ee8c9e3ae21b1fe469f08f0c145573deee9063e24c19ce1733c1)
(br 151
(pk 6 24 0x4fc461f1488d148cdd93e3cba5fe064b9b359c4a1e1972816bdf40a50a7eb36198b9a243f3deb97216205bc36f38e5cf)
(br 161
(pk 7 23 0x4ffba78983f2c60fb3a27503f1c2cde3c2f16126b8e9ae1d07239bcf207eadec1f3c69d07987495cd0fd8272d67cdda6c83cf1379ef5e01712d79bd568b05fd2acc6167255e1b7fd335bf4fc5401e1622754760b5ca74d771fcd71cb15d781b42d5bd91de23700716154d02cb2d70b36697be68957885bf6bca1711bc0ef79760e51d82dae755101e3fc37840ac68a754ecf733)
(pk 9 36 0x23b0c2cd5c99487413778fbfc3f14e0817bf25926421a07c2c34794f83e313e79bd660fd3aea9c5ec058fe11edd486d6609a9d9994ed5e734da498979fd5dc8f612263e3cbad4e9d57343119397d089ef5c810667b1142eadb54ecea3920be9be2c6daadfea1a763697e21114fc362b6ac240b5d16063dc3639372291526ef02eabce21ac37fd58f716fa0d6f3e9b572069990224459c91e66a7355437d2054eaaf5c8dda1b2052e99b05f472062a8f8f7ae4cf9c40ff87b5357212d7db4ed49b6d73db08e4dd289982ce20eef03611114a660b38e08f7ae409169d1edaff66cc4a182c826e86b8998a1c36cd81a3f87582033953816e205fc2e0eaacf74d3780dcde78e3335cebc05a7e14eb97608bb7c93fd7985826d0282e9b22ce47b113722dc47bdf8162840bd598b047ca698eb936fa40a2c7278bace20cd7b335d264a9f9e2279968b4726c2f791667944751074181cc3db0d24d0e2120444246d0d97658afaabdae6ddcb04e29980f7c72b36b)))))))
(br 99
(br 189
(pk 8 29 0x53ae587482df68c7dd553df4c2726f0b0d39e0c8eea0fa046755d5e53b4cab53a55858163e53ad537dfccaa6240340ae4cb1bbdceee9d74cca730cd61aeb39ffe377575ce26199815bb05a866f537a28bd1eccc3a5fc3629c16c356715cbbdb6a194efd3550dfd80bab55e11eac1628e4343a41376f8b9a673c09e23e99a991e9d50d0df38bfebcc8ee37bfd4e9dd02999337aa1a3bedcef63a9aae761a9dde50c6f4c39068a738566674eb91f56658e2fed63e73c378229fa572e6b9cdeb699c52e2fa3130b5b)
(br 183
(pk 7 23 0xab53895b5be6950ca2164112b1b09c471bf98e1bab3dbd2874ceb998c31f4ce9d22e9e1ade9a40b86c72213d87d4cb6dd817f46b436215ba66faabc3f3a5e9274dd832980dad43779054f632daaf7d47f559a63956be1c2f16fa0fa9bda9d408437157f0b19de28feabc3e3dfc5565fc107f8fa9e0a1abf96f9b142aabd1fc81558e4f12fb546b7d3c5332f956d599)
(pk 9 31 0x6b3ad7f388494b182eb982ab4360addb26bdafb3390d96406d74cc3af68b286dde659497299f583e86e8c510dbbddd057a0d83c8dbbb7cacc2a5f9cb2fe03c2494caddba58782e746ecb3579440f8340a1b3ade9c4dea756d7960f7bc3e4b599cd2286c246e0a77d7691156d117bb65581909d784bfa8a3c3e0adab6d85f615559871686c1f40b548b36da40279549bd0da99eb0dd28738a9df56745f653ad624ed581933da94d441fa76fe53aca426dd3c2c5988878c89c5b6ef61ed653c726f86c684081c36fa99a999d820ce9d1a6fe1a717b0ced5a674405d1208f9dd4f33e64524dcca2267a7b7799d561d53abe1e47362e2855f6055f6f7e21f84e9bc34ee46df4cea74be6bbd957b882799376a7ad914eaeb2671c8b4e9bb3546175ca55e7b4091dd2162af7b564374f32c75459aefe65535581a1b05e088114bacd20a15bfa3eb9d6bfa2d6c7b1ae979ec153abe7597d4d4e9d756ca341a5f4599df)))
(br 183
(br 81
(br 151
(pk 5 10 0x45065b056fc272f8557a5582b89154c40e1fa6b)
(br 176
(pk 8 23 0x3d92e9a3e081c044e9d09c826ec930a53a729ad9af521486e0cfc3de08f89987c1b580c3f0d8a4d6a7a6d3b4361107161ae38c186e2c6ba74493f2671dee8f49a9ab6f58f7bf07c0cf7f486c0c551175a044080a3e8b09c42c252c13dbfdbf510b07dad36d7be84d589622f92d4fe53afd4499aad4a7e4dc5adc0dbf7d3a5eea1c715653ffebde59f5568f266be98fb8d024709d565522cd61f6fd8c81d1bd)
(pk 9 26 0x4a156dbd13c1666a2772ff1e3dd0db65f516fd9d3dbdc639b330d6f87b4a8b11951bfadcee27ff0b71615c2637d35ef71dd22af47033d93ef735bd408876df2db3af5ee376ec392671718bc3d9ac40dfcb7f47c6f1b6d686cd29327d7f2863489e6c1386d25a7d78d7a5fa22f6ac1f266f6e95584b0e09af3dba51655881fb0da9d1dfe5b35d3cc2637797c5f624cdbb3494e3e1a71616fcd560a9e94b72687b1ed2b9baf5ba3902118b60b7e5b8fa088bf73d9f96d37ebca7bda7e1f3d3596dcdbf987aafa1ee9e81291026358eefe99d164d30b9aa7bbc408387653d69433d87c44814116b5edd817a4d7e0a3d30b6a64af63debca53335d3a458f68ba277d3a53eacbfcfcefe91c505bf3eb763dba4ddbddbf20e098e665b638587153da5fec65b758e23def53d79869d3bdadf6998bb2907)))
(br 87
(pk 8 30 0x1ddde06a7b187d4ebef341b8190f63671348593e02f0b12bb1a51b30a54dbec739ad67a450e5ecc9addea74253f34280d90427f7109da1f9a47b437346e876df4da043d4fbd8994759e0bbdbf389a17d3d5b276103ee12e98a7b30e9e6935415825b8b08250ce5b9a9fb0c53da04170d85d98e8b7d4f0ebed8211c182cd90dba41733396a69ec4629c75e1eb1a6ce28b102c27a8b0dbe1737881623735e2416775129ab64d82cb79d22b0c3f83fe1f8a79e9daceffb054347f21e6864c40d3a8f1eef9fff10eeef743cd7c5be8b53ac1e93a43f636f89acf666fe204df9aa957f4c8f61b30533261fa8645d3a07d5)
(pk 8 29 0x27c40a1b50cde6ab5ee94a1d21b8b4723858192f826dd3a0a5a9f8930b4fc3a16520ad3a198f9869f87482d647368a66c6b12fac134aebcdfe10da271107cc6c17d9329f8418167567eb6539cd06d7bec360fa9d4fd0224d0df54ab9b209a10596ca7d7bd01c82138886be96c1dd79af06a183f8263a790249c36df2545a6cd71f147b21b29c35785b7abe23c16ad5790271453d01c15cde908b583f26475b2fbdc1ffb322fa1db7c82a7a866846e1d60be277a1b10a4c45afab05a7e8b53a72253881a3c14116b290520a1d8758434ed499e81bffaf47f6fb06298dccbab3339aa75d2933580f5e138bef46d114269c2753516210e9697c3584717b1137d5814bf337f)))
(br 189
(br 93
(br 161
(pk 9 30 0x1848ea1f786ebf6fc7286d8c82349cd18d950ec1fb40e2272e996f3236eb932d7ea99532df884a10a0cf07437ae0ac6ff7c41beb91e9e98e407f753449aeea998c4d32a681dbf4cd6c2220afd8cb22625bf4bfba264eb85bc05632081c3a37d72d9bcea76873d54cddd15304a61435325fe2a765b775bf37a3bd9fef7670546aa39bc3514f73fab1dec68adf3db7f82994fc2c2e75df105eeeb7d322a6f20a66a60b7a6155b882c8382a99f93a57eeece9bf94b7ceec2989deb461e0e9f97e52dfc9a03bc47b8c177dd12fc7be1b9407998150aa68767783e1021929f2e04274825a621e6bf9497ecb66176e3af5312a733cc5330fafec25b2d450fdbf5137cb59f6d52e6ab9f4c9c4de7a50c1bba0b338cac63565cde243f6d5329da9a7533bba1f3dbdcb63fd)
(br 181
(pk 8 19 0x58edca369d4d29b431c56cd7c51bc369d29a9dbba5b53c129aa74dc53a6e5b5329858f9cf53c329a9d37908ceb906d3aa7f4b73aa9beae77e0561a5c7b95bf2d99e7f5be6a87c6e156d54c477aecf4e91d81c1515840bc3633077e285c467a6855af055e9ae3ad3bf4a6f896b2df43b6d79e7a9f81df6e4c321066b8d185a74a776a055b35e1b0a94ed5b7e61713d35febd80d87a7ed7be2c33886be9afff99)
(br 155
(pk 8 27 0x6760acc0edaa5e630b20729ec347b1f5351c2628df84b4ea4fc19950243ba64566ba4ca941f338d33e9d2ac16066d01e183ff40702e28cd5aa701cec95f4cfaf29d037d31ebfac2261558754f180d02724bcc106b322f4854b75c7681df5af25e994c356834e46bf299e6bc2e7e3d99c54f8f593f40ff88fae5b1ca9a6f47f656d99dcf22ebd8665031f07fe9cdff20664ea9adaf04e1b)
(pk 9 23 0xd78e4ce6136ba46e1f29dab04f3dcd2e5be1f734e20c8eff74aac2f32eb81fce91a0ddf7a2e75e070bb156b834552272c07ff6a94eaadeca75cd99995cd7f8dd1c95d2df0fa2bdd56810817a06b377435d27b4714e3e390e41d3a53b8247d73bac6df80d8d77a82037b4e582b6a1a7ae7905aea740b7ba6259cb6a9cd998370d379ed151eb3a65981c7389d214d7df189b55f4f481990164c919b90ee0bba1a39f17e2413a5ec72c8a03c454ea3fbba7b8edabe9328102eacf68ec72c0ccb734061f4c94e083e160f9c9bcdf3b708c6a692cb6e79e47fa53af602c7eac9940857756f72cb9de27db60e53b935848120a396e210915ab5c82cabd78cfcf734d7c70cfcf06559aa81531b74ef567940ab19965e99a5df1059034ea99ebd87b5634127b86539ef7e1eb0c14a706158acbae059d3152e1f32d726f3d989b0dbf0d23e125de99c81992663bbafca45d74fec21a0b74817b6692662a65408f4dc7375e1b3e5b38c7cf0ebe59cb7350d9ebdacccb33ff3f))))
(br 125
(pk 8 22 0xb42362c785beeea3d3259d3cc3c291f2e11f78c3c3d6c73a5737f3a499a6a8ff97f53af8bbc87a9eb747f7b4f10fba544079727520baa6b225fc8e465fddaef7b5ddb69ee22475363cdbff2faec7d1fdd54ed6f146f536662868fee628f0dc8a1cb4ef3fe5dee6582f312dd46fee94cb3cd1d1e3551f4f1107ae329bab78e9d8ddbf4577afeff0fa666fc8b3875d717f1c071e509e20b6d80637089ddfd1e9e119bd6d33d78ca06b3dfcb609ff9e233c7284bf77b0b7ddd01cba67cf)
(pk 9 26 0xcea2fb6d53dbf2d6f4be573450df46e71a74eae6baa46017d363b11f42d963e91f485911a7e695d7c529d1af4fcc34fb6b7f946e53fe996978f1af026db4f6f2d50df545de8a069719f3119daf235c8dccbbf87b47f48f12337a3a2b2bd185de2d8e753964612a7bed2e058448e2b2ae51fee308785dedfd1447672cbfa5c48f6de518f470a75befeef456713cf9a3390dbda5e9ff46e1ed2ff4de01e7b35fd313d76df8846ea777be2df5cdfc4768a0c450ecbff3d3f409ee9753cf667736641c8a1835aa6ae4e58891a6440a3c7872991f9437b089437b53d32628f05dd510233eef3147ba8c51c4eb86be1ea757f388e2f68100f5f9a72d6d1026545a7b9e5b675c86f3223111726b9efdacea7e6f231eefe73e65f6f9698ed3b339ed0c7a37b3ba54f0fc0be2b5953a0d315b6f1796c3a0d74b88cff219f6a42635ffe5a2a66464768351950c87a891943b96bebc62a1bed2ea7a643e376fcf7b90bff)))
(br 161
(pk 8 23 0x3ffe5814da15f753afe9745267fe20850ab4cb6df8caeb87ae6730c2c50e9857ba4fdd50d11ab23b0d0ed335592c0eb92d3cb1b40cce0b76b59eda35fc330faac3444b6153b442df9571df13acd995166499635f35cbe974db8915dd316fcca1ab3259933cd2392f968ed0d259ad665f2d34e4d07f3c41f53854364be31da71631535cf6c34113e17824cd32f745776e95fcf8bb54761a4103bba9b5305bd166768b69850394bbb2acf8cc87499a9c717f4d8a6bdfcbfa5167f1af8bee3af)
(br 151
(pk 7 19 0xea9b5cc1b99734260c725c546b8a7fda4d0ba42af88533814abcb3f3e2139bd72a6f4ab5f1ebe4a51c07c2b602af9c75e19aa51e288b56d78d088dcf493594cf3386b597f4ba2d3c81)
(pk 9 29 0xf83e9f5fdecf472b913f3f7b92e7a94ab8e5fda443737332ff4c7bc12fe7ba797f6a853157f53388194ef5725ff053f0b02d3f02eff4e8f6a6c17529d759c47bc15b1ea3807bfa2f4eb9151d4e96b19573b053547b5b1a0a9aec337a9cb6126755903cf34a8ed934d553abe3047baf7f623ff5d161a671ca9e7159949142d3f3a6fec16b0197f31af99c1c9e53e092fd6c16ff662f7aab53d4e80e38754f5e23cab9f94dd7a935f7f295286c4c61236b5ea69f305d49dd3d2e3af5e0c1b54b2cab6bde9af4dafe674fecf80baf50d7c313d3ab0d3302dfda5da1db1c975eab45e350c42bf8c59cd784c199e4c6a5869d8d25f6bc28a4953b26d882a99b4d79eb2cd793c676bf6c4732f5e1b63d3b0502dfcd7e0bac0d8b952a699699a9819e9da3175371a5cf60b5d4ccb3d1f2af7e5350dec0aab0775e390a67f8c52f9971da6e471f3077e5cd30b26dbf6bd334bc525d6d3ff5c590d4bc67a79d6879e98c5450b2d1e33a3cfc69bfb5e5)))))))))
(br 137
(br 105
(br 115
(pk 8 29 0xc51e65bbb250a67a1b1ab1a2bd526f8b7c156507f34a1da7ec2bfa1c6aef7aa4d456814c48bddef50ab46a692d0eeed8dbe02b4d6b202f687ef549a8944f3f178bda13a2cbbb13d8566696fafe211aa7e8a1e6f54994a8adff398a3952fd631e5712fed56fc15189bf9b007282bfe6fcf212b293e2a224134a86cebfd3ffb93641785cff2580d811153d9bb0fc27ab6b26fc0ae5f76afd91ff8edea93398c7bf3ee5c2413e8cb688a3ba24bb4a2f08a1c273d8d5ea7325b8966caef7da7f009ecd2f5499cc2a0ef4ca38b7e217b4dfdbb1097efd665a2093c969ef6463150158bdcb728c5cc757bc528c9fd)
(pk 9 32 0xbf9cf97f45acf9cff5ab72ddbd17e9d5f71ff851d26f74bd1f9404c95d6b30ef9cfb27de7d10b7e8a7f5ec13bc52f03988c4ddea8f2415d31b8731b97a1b24a930e3c0fce50df5294d0e6f10889f50e62df8f2074ec4442015dff5343f347ee1f6fe6e9040e6f295acf3db81f659bcd61bfea9007e2f7112990a3e28e77b1cef74c492c413da764fadcde53628a6a888040f1675413d33729804fb0e7d12624649f6fc3f258dc44df3603f6e23ce43ae9bcd51b98fa8a65d13b0c5373bd89e7579ba5081dea8f3c7e9f4487bfb62f342f73798b39ee5bb22dc4efba9b50efe50dec139ba9b4cf7d9ca086efec6ff32d94de15c2279ecbda2c3e13ccb50d84b8edee1d4d2599f9ff639c4e00ad479bcc586f76fcd0a9a4b33cfcc3082c62ee5009c43cbda1e869b1173c37b73798fd93ed96fcd092c0e9fbd))
(br 140
(pk 9 33 0x1f422c8af5a3a6397bff82190f1eb7eabc02ce5178fd9f6be6924efae46e19fea524cb9f65fcd19eaeab9f4c82226f09c30200a4d0df1fb2f92f39277ded3f471fe0a4a43c25d36e977bc98dac394f7ea6805be53bfba40e06977d855159510f142ec9f7cf78d5274d444f8ff39d427c594ccf89f0ddb2bf44acf0bd8b5258983dd327b7e6e61fcf97ff8872d529a1f9e4961ec313c6ac2e9775df1dee9fd3c92c25f730fc3edecf64be81cfa06f71cdacbe05d2e7dc5a28eb728c98ed62079072605d36df7ddfc23d15de934c69399ed433c5f5f6ef04c9ff074f0476fb06a27de4d55e09bbd665f6161eb75c04fd3d9573e6e98dfd17ea7e53e76da9694c7e4ed2ba4bef8a2c6fcea7355249bf739dcd86ebab37e1ca6c7a47a9bde3a8b4ab898f20c4f8f9f6c25f923da724ba8a6067a92d1a5e3dcfc317f067a536483f29493ae303fbfd1ff17fa6755ba6c3d07eeeb455120b0add7739bc37f5693f637535cd0aa8b0a768709754beb93aa39eb9dec5340c3eb7493d8880e3ebb0a76dfb9cdef7a78dff3d2586cfb221d1d3f4bcd637a780e2cce5f3d77)
(br 154
(br 99
(pk 8 26 0x36bbd11168f94fbcfb2f8079ba9d116b58606875d174b220b0e288bd64aa713ce2520fb5deb86d190638c60d5784777f1a8dcf5bb1c5ae29067700cd98671ab175436707929063500fd35cdda4c1343b466bfd1b99d4e2caac834f08f860cff2211671646e515d3b97f2945154e97566373b83ece2ca9ee611036b9eaba35211eb265757391deaba53cd4356bd13d35dbb1ebb890fbce6a1d7a8dccdbfa5df25153fe7ac3cbe736199e6fb0c598a0f8309e5d91574f52f9cc5dbb437ca73b7dc412414500b29199)
(pk 9 34 0x145bf4cd34bcca5fca13c45d9141ca732467ebdd671c136e7d676742eccfa92ea2679681b1afe76dca7e6184eb91ee22e9ddea6a63535ddf78a7d3e79ebbe653775c992e8a3ec5653b4cee329dc81c8f3ff1faaadcf1c9f3ae29127fb3cf565711a9d25d4bfbe4c9377b0c3e0ff3e7e099b0ef3f4777b39bfd638afa8d3a2ec58a332075ca5e677ab9eef5fdfecea869f97c2745b5debec2599675be971bffb1d32fa3a3c8a4f55e533694fbc0744453f09e3713e0c7df109e2e834fdbeee13ff5dea22ec8d9489f879f70c5f4cbd59d6fbd2651e76b1a888bbd1d4d87cf29c7e510d45fc5992ad746706773ee1904c3d7cfbdedfdf86707e2977e9f719f4d4fbcf4bc76975be8764100a8ed86beef6753ff77591c1f4753556fa127dd2b146d61eeb01cfcb33925e651e4c9ad3a4c8d47aced59754ebadc453aba8f5fcfb6a9c46a5ffe90444a3cf29e3512755eade2f9cc627cbfcc8f8b7d425665f1334e839153372109c9bf53bde0fd1265e8b5de6345f775bd567ae17eed4ce525dc4d73573))
(br 182
(br 63
(pk 9 25 0x29b4fec42a197dbe9b3da2df2324a8a5f6ca38d649cfb729ed4fae612070f1366490ffb675f14ba2bfcc3efe733ed2c6ca4bec0ebff757f5c095fc0ee7a2a4eba761f738d4a3f709f6e701a581c6a72c24dcd79f9f49396aca6fb04fc3d88f77e3511d9cb4d84f5a1fd737f6637493db3fd937e6293257fb2a7ef68dd3cc67cdea2e71f9ce7d7ace2760d8d0ecce0a8af503a8becfbe77ba6cf5732fb08d69d3b8fa9392eaa390f04eca5f777b97f03a192ea237456125b9877fad209dbecef529a4b00fd9bedfacdfe27b292f64d907c1514bb379b2274ab7707c14aaf8b8981805ee5b7ed2693cf07163b22ecd98f1bbba05dfe29cfe4d364791d9eee59ee96f88c5cd144ffbe175c7104c76ba861f43b64d7fa6c476098846e1befc0c6efdc50e512d9c8f269201b72391edd4d491b9ff94394b02b2bfc4e73d58d3ee055f2ad1d9c6955db4937f23a49b437a26ffd80f5cd7731ce6e9d99)
(br 70
(pk 8 25 0xcb6f263887cf6353d4547bec9b0bba2a651127bd917f93fbae7db38a6a87f6f77558ccd285cf8bb74b9af51abfc96972ff386be505fb19daef4def89af14131c023dfd14f64194dcce739fbf3cee01dcc7350b08219e94dbcc356672ff1e37dbf7c56deaa86a709ccefaa69cc1323fb92f9c47ef9c764530a0637452ff26d72989dee396694c1585f1008164cd96712fe9a9be30bb6a8ac3259cd97aa39f3db2ee6ca9be207739cccfeb32054d7a65a8adfbd5446bb22d73378e7f4d95f1cefe28bd7d2d0ab7df6013da7ebfb3af537b137c4ef162848d8261aa4d775ea2cccada5a07c1fd8527ec2e4bb11b9322edf64f517582a99ff630717b3563c24c81dcc38ccaf8e60aa794388d69dfe9d)
(pk 8 23 0x510f745bf7f7b8936b9ecdedfd1617ae529838f7f623e49cdea6f477a30a3c550f848d473bfd129ddf2d31fd8040e498b16176be0acfcc25f2487c6e7bd7d92da7afaa23738d3a144f19e6c952e7df7618a7faf46edfcca8f3897931b9692c99fb065353aa2c3fe7de314e65cc732afa2a74a147b7ec6fbca658b0d5d54db9f09c03c3f612858df516a2fb657adfc64d711c5bf1fbdc67af9bfc239fa8f550e513cd7c61f35e89326a09d9f658805992fa5c01df75933fe655b529e5bdd156673493dd3ad977)))
(br 189
(br 70
(pk 9 30 0x17f1f03314cb7e4ba79c4140a1f313697f05125392cb4d4a7cffd0eff79e53d97dcb6a892d8c6abf91903dc8dccac2f9450432d28bdb18263c7b289be21f1bdfc19cb25eb8d78e5a1f3bb18720c96a69bc04f5d1ccef73f2640cce776173f7c03ca013dbe92d4d4bca717bc0d41f7bfa7ddf956c54e77a6ef1698eb956019f9fe996799cb25a7eef7af3e009bb7cd76a87ee7bdedca3b1879ab19aa2ed1ee7d874f58bd2e7deaa9c9607fa2f8932ee2d069787ef71bbbd3fe71659d4561e1fa6eec8a0e715c8d415eaeb02aee359f8c37aefbded14d4f7b1a9aa0a8f31c2314b8939f9787bbfb9a894d4fdf1ef9c1f7fb282bbc8bcee7a8b7edc673283f71cfb716ef6ee531ad3c0577f729ae79ec7c3b80b29b8970ae7321fe0299097b9a38e4fe3e9872d50569baf4e84f388d58cb4bfbddfe6f2d636fb9ecb4cfbde4b614fc73ccb39dde8e7a99aa9fb281d457f311ed1cf49ffb93f5a72c069665c38cef35d74c863768bb03bac967bdc9cbd72d01a669e3db78f739bcce77d9)
(pk 9 31 0x2fe5a1f6fc0ee968c67cee234c2496a71b94f9e8f4f2ea5e2af0351473fe9dbf91e9c441669e03c1ad1b314e97414e2f8bfefee9c2374be497fb901dfe151ca3d6635f53fd47aca2a7fb8157b9fb647d49008850ee7b6587d3ddd75855662ec144545f13644a3defae614bcceb337a8b64016badc67ccf1e54edf9c40e12a781dff7c33e073b9edeb2d7def0d77b27bdadf7ba9c96075cb64bab377b2b986aae5f51faef8ba5eaceb7e67536d51d2f6f81d3f389bceef49712f32f51b69d318ee5b4e92e9e4bcbca759cc60e05df2991d969d61b71969de786f3f7594f2d23fd75ca61bae87e1f03a7f755bf7b4729fae5cd30eb829f21e64a76b3b32df39f9f7f14ca65dbf8275fe87c6ea768899021eb851b99c969781d7f53d935cc53a774fceaf76f8933a1dcf10a9c6e1f534676f4fe614b2d2668bace66a2e8194feb2bdd8dd66f439eece7371144962409a75f63a7ee7d592ea2bf9331db503bd4b5d54fe97b09d5735cb9e376f933ae774fde83dca06211dbf29780d8e9ef5319765fddd92b0a9dff321f61eb9dcba6738ecb1))
(pk 8 21 0x99953d863bd34de062ff4ec594f5fdcc990faf877a7b380f9f0ef566d267dc7bf3968ba2ec969e788bbfe87534960653b2e63eea3fe98409885cc2744f1aa3dbe1f9bd4d1ba381d139c15632d7a81dfee95fceff5e91c05a74e2df81f3968cf7f39ffdd25fe9e4c9097fa29fae5176e61a2d8cf4e3b238fd8dfbd61804e21f7d1b38d1e9f9ea9d08ccba494182eb8f7c6635d31bd02e66a9d7d01cba770a39b391dc4a787f02f4e5))))))
(br 143
(br 127
(br 99
(pk 9 27 0x636f96f59a4fbaf3fe89427fe75ea977b738b676bd57c76b59af2ec353bd38134e6e3d872e28e496b699cbe6579d4e7b4f710d57aeb38cb76c16bae5515828b37b5ff61a3757b1f47867c6ae2c3127fe146b24c6e2a92ca71b0926cd34879d79efc4ce21642b9cbe1f55e0c30e5e1cffcb5ceb94b9262af89d7080e3b3ab30b3d7ac4a2d737c9d766ca8c2fce3c9075e2d12f3af99d0ab8629f5d675bb884d22563db30cbb164eb6dc522d1c18438780dcee2d63496a8a5dea0a373c5dd456fbfe3c36fdda36760916d5fb5d02a65b586b1cd6b01e3dbaf0f6104d6dc68a2cff9ae37a9fb1acd2df51614733b34c1759958faf35e14673586f1ddd5d1cdd794be4ceda9aa659ac3e6bd74f6e600bc6f53068a9dbe1553fe672eed86b672fdf250815c6ed5b473293dacda5843c92ebddd0476b35b51ffebadb30857aaf87b20b9e8f37a9ce63977055bca14b9e063e05c714b541fc323dc8a6dda3f8088ad6cf005cc279a9fecab671005be674753428ff0a97bedbe7336cee65be52f59b0ba4b6a48f6b1ad9e4b0f8736b67511aadb265c803fd51e475f38bec331cebc39ebd1c6ec3515d99)
(br 177
(pk 9 24 0x233598d8c042fba5e391d4bda4509c463f1e526e78e4186f538510a892d8d4d02b1eb892d84f37e3a9884725b24f9ef60a571a9a1252e6c773d6663628738104dea1614fba7e5f35b287cb60085b0c726e05b9e453dc2dd652131c7b9f829a817af31b5ea6e7a4cd56187e0a5b359af2927cd65b4eca6ffb9e7b2dca451f035ecd4c7043532b114fbfd076c76b7f9ec1423055984b9f85be99650b3147251debc1646829a36235831a87c8f860dfadf22cb91f9effa69309d74526bf2b053f2d0f9164c1f4fdec9345eecead99af299d8152634ca9fa9a2723b122e33eae814c727840685e57f81ccb0172d43bbac3dbe931577661633da5c3ebae74fda41ac6d73daf8ba0b17f95323c91b2084949885b09e29059ef934b5c8792acdac5f059abb9266b0561acc0b356337e7e6f9ed197f98f094fe80b305ebb2585ec39446319ac2fd7807289a6fbd769f9f4d5fe0abd91c8da4be1adebb2d5b5cf4991f05be31d788f866a314b37cd70e609edbe27907ba4cf1768747c2055f0d384d68ae7e31a6bca4f69fa29ac37ca2767)
(br 161
(pk 6 26 0xed0a340e33d3a5f1d3f025b3d87cab20d59d85cd691c94f0d4d7f83404878670ab37f819a52f8be7655c9d4b7fa1fb3ad7)
(br 93
(pk 8 24 0xcf0b78e5ccd25cf63ec24ef1b1a82814d73f0298dcfdda19eb67b032d0f8d42ad2614cb2a91aeda35867b5ccc729a1b9da1a5aeb35e50f869998e52c49f9289e352d459edddb38f68ec2db34275ad97c9414c41f1882f0a0302e8a4f20cc80de5917dc6b4c8d1894d5b633cb0d2545a396b043e198e5a79c7b9cb61e9ff59961a9b338b767cd2eedd48b3d52e5f0fbdd9532b910b5a3ae80d32a6b6828d5cd6d53f3386975f4bfaf07bdab49a15b8e5d64cadbe2068a6d69a45d780a8a0eb691718690639485a7ef672c3e796e7ce220857d00419afee3de7f722d93f7bc3cf735114189f7be71bd15ee06fa3513c2c8a7b7b8dc6a06014a7ad985bb6b338b59ae341adf5cf586857216b335a1d81d32df0d5d1ea0b4cffbeb38fabb6d93)
(pk 8 28 0x7aba56d1b56e1a670096e08d4428a7b1775efa2906799b74b86b2356b6325d748cc71c84e35975d09179f5b9bdcf8b23a2d891dbef64b9eb32627b535a41530a5030d4d25d1ba5c3ececc91e294dac72e784e1602d7414f102f6c06f6ff0fd3f7597d4dd79320f828f714bbcf0a9ebaf359ab27ce0509d0ea77db9ab71ab6d360b5c9ed6c33efa3d4ed6ff630fa9a6f0903058597b20944061600bd96054b487be7c98c6167262138bbafe75cbedd6d77df71753f7565)))))
(br 125
(br 151
(pk 8 29 0x7a86e09011bc0e9cba6fbd82f185ffdddb529f35dd1df9c5bb6973d2189af9ece73c7e9b29dcfee7bb48b73f258c300f38716bca32d3691de5e3b8d01ad7bef122f7412b6299b73e38ff22e4de73b91504b6c3b24fd497379a514966e8887410cf6b68d4e267b927e0213b285bec977358799e897c678c44e29ad6b37f96cbee7350e34764438adc3b4ec3543b17667e19868264d0629ca65538f8b317646489dc729d96cf61f6190ed9ed21aa3d74ce8a771511adc9a1933d62ec9eac332cdf060b1a97cf7ae4767989dd66626e7cd5348e385fef53d56dee05d351764b9f88163f1dd4855d2475f29c29eef69fbecd9936b84faf)
(br 116
(pk 9 30 0x2b48579ccb7742d98ed66cb1a49a9773450cb47a896a5e17949f82faadf02f64328cf858d37662c33b84c8ed52391c2cf69b73db50330b88e3b3162d7c64816228e97bba3886ecb6a05bda4c0d85645b672f426530d68cf98857ee19616e6dab9d25ba3182a3d6616922700be76932ccadaa2cfcee9213ed9cf4e22c2c3cf3c2b9fa9ceedb497530c159c61de16531b7fbbadf1a45a3d96da84e479f9eb4f9d0ad4db3724584795910434505e4a8b742f561819d42d4ff627e37736f8cff4845cf755ee87033b90f05e8ed9739a123b76fb4fce6da84e1fa9d7c25ffd14e7942ed1634a7b31ce394c8f14e2ee350271239176a7d1825884b1cee2ef0c71db36d8d6b58d95f73a7647710503538617b737a81a5ea7056c9dcc4b4821604ef6b915a9c2673ed8173f0afef5e25cd6111a15e74d573c75414bd721138fd9dcdd0b1e53b0355ea793)
(br 166
(pk 9 32 0x22dae058d7059ed2eabd4ffe6f0e9686b8affc738cf722abd4ed22d139ae48f617d15302ca2fb96f4b98e7eab93096aaf3c5ee6e9cd2edab5c978a05c15db039f8ff9fcec2934b7d4ef68ad66e6a214d77c4a16d40b996938daea7375664ae973c0b9426b7c62c0d3b051420245d30aae4b6f54fca3bf9d308acb66937b7ce22da2db37fe26177b58d1e8b674f574cbe38a22ec896d16a72532bb69d8e7f1017c1e8e0b7feb76bd36567816d4270353a38514b5fbe055a11d70285e0affcdd1e340101f3c456b8e4584c2b8f1ecd3d51ac9fd72d8f805b2d66e6ee25adc7b45a3cdd177240cd702eb37b9269c090f348bb3b5b64f942a73719d3b71b580c347c122b771aab6734ec2b09d0abe04b7a4a9cb4276bdee1f0d036bfd85f3d84469bd42d796c6e0b13c30c7b38acf14bcbf13d72b327cf7f65a5b4df176f71a40daf9e2e843e1ec165d927ecc2e78acc1a6d522fa1e2cd7ffc581925b7d99e2c478eacc3e5b22f51533bbfc5f7b8902c6a2caf18568e295f7f816d67b4ecb79dd9)
(br 110
(pk 4 10 0x6ec293297741358ed9e7309e6a1f)
(br 180
(pk 4 8 0x25e396ceeb949b5dbefb)
(br 82
(pk 7 21 0x7fb58be1f458d40b0cf8393b223af9a139f39eec473f88d6d95b8fc5f4905bb9b3be05c9b6c6f0112f9fa763755e37edb2a05c75ca2cda80be277313887c0d9cd7e34ec6e8a6ab3ab74943633e09fdf6572010fa4c0bbe2a297fb)
(pk 9 33 0x117b1ac87482876bd4d0b8a0feb3349141a27997150ffe7f8925acdf1011e48b9d9586f7385ad9d4275c8cf1ce74ff7c02fe7011f807cf44068f24d7eb856d613fec92064fc02563509d72d75135f74a693f06138052e8e5b35bbadfa60d5f2287b8e5692ee613a433c2cd63405cb9ac04798af559bed3b5cc98be1aeea4c6ae22d90d8349e2b6f97c3e678165b9f817243513cb7b50170980e29673b09ee2f64b23b5b981623af9ba2239c2f6c6bd4eaa24365f7374b6a6a88a59e14792ca46bd59c0b1387e3997ddd720bfeee7ae06b9b59cee205fd8b37b36bf65f922f9cd241984a4d6df3984f4d294c498b189584424c44e99d8db5e310b25711bb7c06ed13d2686c0b6d5ce6f6bca4ee8f27c07360984e05b8bfc6e5b2f9ec2b8b18c984e8d1cdfe5fb3035c4bf3b22e28370b49354be1b8fc1a9373fdc0d11dace3ce04791b969eef656315b12e768a0acde170dfd862116786f1cb634f75f17e4a2c8b50968f28a9db58f65f1f23ceeff2fb7ded35d9)))))))
(br 119
(br 105
(pk 9 31 0x7f9bc0a3e394f6e7374b701c69add6692ecec8fd950834e7abf2699649be934ebdb17dc638356eb02937fb9db2927127864d9d8d06a7f6e8f7391d7cd2ff6dbac598dd9232474f80ebae7d24e26b23b06a3dceeed2f6175eca289edb32bd88c14cb246b7123ee6393eff4fc229799c1dcfa2f27e13048ee45e1599db9ccbb2410372b8c72df9f04cb9920deb2de7e7b2107572bace2ff04368d7d6e92db6fdcfb8127b6f43a6cbaf8b6cc4b437ecea96bd0b9f76dbd470f4891f1d6e21118448ec790888585dcb9f8bef28eae2115a6e8ff2df727c821259bec137e2925bb8a1def5c6f75831d94945e7a9fb5d6e23b1e51729afee65717d9ba10b3d2c8eca6c8df6e4b6b9b28cbddfe0acb132a32ea9312c2624d95d23e491ceaf61f8b38e922e8d3b89e4b5a11b2936bad65b96ede9b49052e8252c3ffb1b31cb4e6e7d2475f73592dba498f6de0a2ead37585176c732e9edc4627b33c3fd)
(br 93
(br 151
(pk 7 25 0x45579893e3c8bb47b465b6d40df69ad908a4d85df776d90cdcd36be905b50285c71cc0cded705bddc408b9bbb598592626a1c726260b3679af720ae871d95f16d1cd4a68cb5b93044294b9a4f8bb0368daefa357c4e25356ffc459d81615ee7113c13492fbfedc8ed71ce9b3f08887736549856c81720989e91d769c6545f5db)
(pk 9 26 0x16d77d43b473d5ad6d1b4ce29a167ad7ca6baf93f5ae6e7db50de05831a7ada8375d720714d0b670d7e9cef127efbdd2f9191d89a876152fb6af7b706cbc11f35ee7bfd9b3281347c6eec4f4eccf3588d145f35436220305e129a1fbd29a7b73b24732b98a74c0a289ec29b8fb222c7070fc1b5cec28f1a0fe694bd0f3f23a1e159d77b9b3d60590dcdfd2dcf7c6697d09fb2d7066bbd39db2fa5f73e05dbd34486c9eae6352f21e225f8ee7c137bb6a39fd238fc1a06ca6904d733f5d0170e5a6cfd3ea1e4ffd4fbcf8bfaeca3dc2d94be3ca76674d8f2feb9fa680e875d0174d0605dbff8f79f9bd4d2bb08f6a4ffd49fdcacc0b4a5d7d33b664c5d3acbe1bea7bb7d7ae0e5b1a9c415fec2d1846f54d366b8fcba79643fb96807234c092a9cd7eb478e5fe8704c36e11a0af3847cf91e63b3d908dcf6e159036f2de9a47dbdf32a391c4b5c4f4dbdce20aeb05873c6eedb555eb696cbaa6b65ea4ccb15b6df73c9))
(br 183
(pk 7 18 0x87c20ee69ee4a5adb24f5adc960abea67bcfc92a602ae3850da9d1e4739c5228529cffa49fb49cd978580bd2df2f919d6b69cc181342dab9a8c5fee02f9b4d3f017eec6467342d66e64b1ecf446ce97b6a87635ef829176c457347f1381682c6ed08ce609a9d4cb6ff6a8f7675f1a6147d9)
(br 192
(pk 7 26 0x4b320aa66905eda9d566faff93eac9a5ac2185ca7df3d49c93c4f2cb9659a1fb755eee697c3409f320bb6acdd661749a3f86b63df0f3ea930eb388f33cd1863a9e49323563fa4cfb9eaea33a67fc5cfaa4d2f13c3a781610c08cfbff66585dbed7f643d59ced107edfe5b53498bef4cbd909c15d6879f6ca1d3c4d697a4d32f53e5afeba7e07)
(br 101
(pk 9 28 0x4fcf76553b3dc5395b2933fe28ed6cb789132231b990f3c5fe93457345d859fe7be337831142dbed94bd3f6d5aefb1f8652ffba4f5d85b235379fec2daa4db2e6c532ccc94b02c63ca1a067b22677353b209750d828d569321125d708cfc3f7d05b646a11056cb26a1b730e4cf81fb9ae10c6a7ba7df69973e1fd39afbe2ebb7333beb5dbefb933e9d26735e7e4fd3271509a11742c9fe4d26765f5cdf617984be04c4b0884f5cd70bff3da64a7c9ae6845c6496c381637916bb2acd0d9ee8afa9dec9940cf63cc9175d93d680b3ab9becbe3cb7cb40df4ce14d93504bf73d99c0ccf228afa3c93e55e9f826eabedaedf6cae5d4cf31137c364559a4dbec3c149446994fcd44a1c3c8f2c29afbe7bb343f1d615f6879270bb6406d5e05d1494de1fe333e9d93f6c9aa1ba7a684fae4ea871120a9c878cfbe97f646fabc171c279ae234cb7cd56caaf13d95cc166f09f2af7504d4ffdcde0b17f64d5a6a380be96fb5c03cb52f4fc23ca3f7db137dae4f869edd509314c88d1d6c11dda2706858f90be94eccee6236c81603d25f631dfa61c595cd925fdb)
(br 115
(pk 1 0 0xb)
(br 55
(pk 6 17 0x12ce2757a94e6175fa97b6c1b48b3cc273cb8e47b70d77c163a7311b7d144f6d828d56817f13dc878a11ca995c8da8e62dfe91cc9973e16db931d4e24bf6ce33e5b)
(pk 9 29 0x124710d0b6fa6c0e5f4cb98079cd43d6e1c0c90fc6f7a9ac2fd9364933389a4fde0449d90866cd810bec2fa4b4bc4eb705bd40e23310d662f0d67983fba46af97ee1fb1a1cc5ea4cb2a9bf4c2d237ad3ddace6be96af8def7711a40e7485ef50437b4d66171b4be878369b9862727ec24b8a9c46eb0d39b7bdf7c069a5d3950e6b2298cc82c0b5ae6b72fc71ed84fa12fdc6be6d4be8e45a71a7bbd4f27b93c2df5a60d3b5c41bbe310e31dbdff323dd7c4799df2d3516a679bb2ce3ed954c1fccb7743025f922ffb868cf988faed2844b14fd63e53d8b692d668ece92f6bbb2ea8ecc6649962634a65e040b9f99417a8ed3f43c990fe472d259aa995f7304e03c173dd1c37c34946b1d9dfe65a99242dd237869efdd8cf7a6932d60d9f9898a71d3643c1ff9ae6474fdbe236d4144f49bddb6b430b3b9bdfad2f3fc13a5fd8e6bd52f92be7ba3db9ea3ff883797cf5138c2e179e2eea3b9acf24c40e1a2d29cc4e9a8725a3ae425b3faa9b986773df1f65a4bea33b9b090f7cb32c493796a1d9d6b22201e97bedcf9195f2dd1f6a33b547baff345bbe1fa9ae7653f75))))))))
(br 109
(br 171
(pk 9 22 0x8f16c5b1a5767ad33384bff4788959957bc615b7452772d3d8f9934ee8f69142318f9d0dcfa47ad2b38ae82bc66ea975a4bbb114ef7c2be68cf8a095b16c2c6199f1e0861594ffe74fa9799dfe9db48697c98d49765b25b88a112dd78d6e223cb7cb46e8ec3674f69dd99578c5c42b098566e9da2aee110ec690f61a9b3a46351be351a697cb9c1aa3b6a26a317a1d874cb6acc780b2b112e8348caedb52365af5b33ba8791e922251713d7387c929d889e82ce04dc4aba0699f8a1199e5de3b0ad2f3a33d66712ec04e6e8e43f3a2b24a582191ecb05e5362673ba84ce94395ac47f5632bb23fbb349bc47f525ad91eb467622339e236a8ff7743c33e30f9425b2ebfc35cf3bfd13be79a91c979d31a39c46e0fb19a4d5ca474b2e896e7e793b5a2d9256be290ba22a3b208af7cb4ca3f1e6f229f7269a59e7b39ef518958b7da7b03c62d8ad7c5b71188c4acf444f56b2d6f857cf6742b5b4bfb)
(br 91
(pk 9 29 0x1c019f8ded5288ad3f61a9c67052330c039d73f9cc362633e19f9d44c35df88f60cf49793f1f1db4fffc82a21d2b05e8e4fe9db501c193f0a33f148a3db9ee6974b6a79fbc42b476b06a8a86c8f85f175949acb661da91cacf62eb8f3996ee56626e9bcbf27c2a8a7b19f3c4ee8e672d7b4cb6d54e060bc5dea88e984bea67496691c968dd867c41974826b6d56d30b3ff82be71523d9867a3ed288ad4e876772d34acc8215659ec9125c54e9f88cee01d727e072d98c626d786d1deb24d23136b39d74f52373fa471450ad4e713d8f6230122b5bacc3b6b135cf74f38f79d7a854dbfa067511ddcc32b5d12a2ba73cc15e19ed8d15f5b553819d69823e729aeb54e785e00eb9e8d14e68628f602672d22eb92a06c15c6c8a0cd224fc4b575cf313dfb1a52e7102efb632da98f6db6300f14cb9acd2748a92fea61fb1ad686ece0b24a2179aea6ee2db69ea6d9588d3f27cce5ad71c84ee786addaa378ad4e372d51319f02efa413386b9f311ca5e5)
(br 103
(pk 6 22 0x90ff45ec4de26dcba690ce460218e5db195bd6862a6e693be7c027024b2dcb2e09369d5e78b6ee5329ae8fa49586bca5b0bcdb3953957833d)
(br 183
(pk 8 25 0x2a3b0c4f75a5e25e468a8fc2ce93f1a82b7cad448c2b6a9cd5595384e8f6d59d1a3ba98e4e2eacda5c5b8680bac9fdb29f3c436351e13b7db652c6a297539c41ad53175a53fc8a3753b9ab300f1ad661052d4bb48978bb3d882cedb631ddb50136b368f02d38670bd5675cf38db84e388aa5cd2be537553697ba4464511bfc96c4d7359d1a07312f831ecd62b920732497a6d6e96130dd6710cc44ce5631b2b4101c516b09181d741ec050ed0dada152e88d9e6cebfdcf88bcf13d317e49a44bcd24baae7e26bd)
(br 101
(pk 7 20 0xf892904dfd25d0a99cd5a201ef96139bc8273423ae4173dd4735ad0db49d22a2f84ff6086b68be8ac2390abe582ad9f7beb717dbe30c36db2ac96e890d96fd9ace6fcb68c1388a5946dca773d06e45f84ee694cb84699f63db1367ff)
(br 105
(br 207
(pk 8 32 0x7c698aa5b3749f479892c94de02353b38b0c14c64602a5cda8f25454defb3aa2b597581c9fb2817479cf91bac96a2ce9ed6f12479797c3db6d3b31a7f622801777b1a2dca00b2a2f32b79ba11e54670d621ef293c7b3c8c53b1e4f6678d50d8b9cade2452369dd153f8f0d51f861bc4a5c28243f98cb53f6da88d49727967d880e146f1a8fdf19ccaf7f625a8b6dc47125f2a8a5e3547995f2be8afb4b6e3da399d3f1a8f7f66548c9dc5054f817dbfdb667ad239e48f864d808cb3665db47253111a3e9995aaeb2dd1fcf46436d6897afc7e57b5f724a633a9c70d29ff9c413cf359ba3fdc48845cf624ec6ef96b5903a5eeb2fa3bb8348d741101208482817251effd24133126e39dccbcf9f10fbaab771da3cee62b3e4134644dcca79d7)
(pk 8 25 0x5d16919ea31c7a299aa52e45233d975b66da3c7b45e9761975694fe20096fde532a3ddd868ceb4cb149e0b7d0810c8cd394975d6b98405f6db0a7db5cf615923bb2f58f61ece7ddc053b3738b0cd745e675b5ef2bb9956e8f73632fa116b38f2c308c377b0109b231a68403cc2f74ceb6e39fa6f2c5adb453468bc02117b75a32388d2f7f60088c786e8be6eeb7db2a76f6b69e5b0fe2119bea6f67775a5c7b3b8938846b609fcb1686e46d5013b71ee76fb6dbadf168e898645ef8c930c2444eeba094bff002134b7237d9aa2398ef983cf645b6cae555e4ecf66ab196db6abdcf9dd954f8264b6f13f3fcf6ea9ba7504de7edcbaeb512586d8fcf))
(pk 8 28 0x25c7a9971f25b6010e6baafe56133855bef532cb997ec113ad15d18daf6c5f77921bfe32957a3833c4dfb68d65df53bc9734be0133addaa3d5ad8dcf0a82b0d844bdad6ec6f7d685d94a88a4efbed275b4222d34f84bdd72b786bdf86cc6b62db106a38670a1178d8b6e652caaf039190d80c063b89da327cd52d20c7009f173c269f7c399b01f3eabdb6099ba3122918d5b686cdce253bab6bae1e594659fa5c4f6d5cd3481bac23d773d4cbeee717b)))))))
(br 105
(br 161
(pk 7 21 0x5a49ab3c28a61ea5ea3aad6f9eb8515ed1a156f8261d9f8b48ecc27933b443d8df186e17949637479b9ff2297c6aa21aed1ff7205d0e5a5f3c428c785ed25b7d453f2d1acc9994798e007ff8e3b05cd6ff1a03e55131a58eee9a7743b1835ac3adf4d9ed62f7b496a3f15c9956b9813ee77259ef2603b9a6dcf96fd)
(pk 9 36 0x12a92d20b079bae4ea09a59f0fb0a80ad289ff86e4405cf8dab029fbfdd61982645eb977d186e9f3fe89d5417b0046f2401055691d80fe8c3320bddb8469a01dec6f0e21037dd884afb7b7112905a316dc8d49f0a7b813026446ea2f68a75404755c868dd8828904a7103fb8a4048c783ae4fde29b6eabdadceab88aa411c2ec42c1a08fb80122b4eabdc508ba9ee6a2fe1b168513ff78f3898b7409ae4876d8dcb1780aaf4bbed45ec1214759fa9a0dc04ddf8b8ecf22dd25d40227ddd0ff413dd61a9f82dec3e6305c05bec044fb8a8ffa3df4010a62b61a44bad15852402b732aeedf2e58a899cce5802654023cbd490cc8f217d39ad88ab912094f83b3f25a90c2f79fa4893707713d6f1b8801c6c6ff117dee77755ec7d3d3c5eea6a4804134a6a7c438daca68dca2f6cd1dd69f4fa154d493896b74b7312d858b7f72dd4db906dc26e09a1c0ff858e6375a39bbadf5b9dc0405cb56ef644115342ce6777aadf27c5b371fca033f96df1e44ffc2e05b7605789f2fe9c5c765f25e5f9b0fe515dbac5d9c584351fcbe1f78123cdce05f17b86505c2c0b623cb996c7))
(br 99
(pk 9 25 0x93457d7b8df5bd2254c9c4b62f8e2994aee1bfa8d715cc4b859156acc8bea3db98cb6b6745b05cc8b42af89d2e6b334b3a0b9265bf6436be02749ddc50d77e3896c30fd14b5ea7bc73d830449952c2f93a842d2b37b46ee6777596c4ceffab1bed9d16afb1bca450516f2acd266f9c65c1d0b0ebbf440bc26fb0f597e3d96e43f7da9a9b04d4e8a9317cd4d643cc9aa0a538f8b63bd38f8bdcdf6ea163a9297d878e4dd53a9b0d8157b65534dd7a97c135a1ec16ee86cdc52354b1d605e5439dc05eaee874271adcc756902d6cd51ce1b5811f6b6e497ef97ce68922a261e9765002d6ca4422d208c3784e643632c2a457c15f635dd7600f32b5aaf04d4d61e5f1ca9506e963505289139b7c2a972fa9147acdba76746a0a518a157dc99f24519f154cf6d584720a456c43b4645c4caf6f41386b094b02d4912d538cf83ff)
(br 93
(pk 8 30 0x184230d6656cb48ad64fdd4c234c6038bd6254cadc27c5a712ef4f64a4c8f92ff5865a7516c02a761fd7b632890391e5e86d8639f32b67530e4c977b1ef9f2d1ec0d1e7e0af58681bcc9ee5e1d92f7a4bc34991dff13384a7d4a54cb27c3361c729c7cea86ccab64bbd933264bcfd0ecb435facbdcf92feb196f4137fa1e033d16dec52d501bd64c996b436750df8865cfd149fc99691fac35a105ad78d667b2ce645b3f4363d9a8c795863c8e56686c6a0e474fd9647be5f0d47b38fc4b3a708c493fb22638a7e8789e11838f663b25c7e636b319ea50e8957c71063bb0ab3032f89f3211e500f95dd80e1434b6043279a58412cb2f8d4f56b26445c56661badbf0d80c4a271c71e948f67e450a91b2ad73)
(pk 9 25 0x27f0783a5a86ce1703c7307875ac7909c11a6ff8e4c63ac36ca1aabc6a1f7b0180d14142dbe00c361fcfc03a1c8d8983c0b5a871b4e9750dac76a3b43e7b7489eeb0fc72ca08e7f14dc0a7b5f017d34c7f22416429aca56638a5a4c9b3c87df2eec271c849edfea3324fc1f4360a2ac7c301fd1ef1d98bb33c6a0adf3b4e21fb4625a7650ebb065a5c1e61ca99389d4232502e52c5f37fe1d70788b1b584337cd7144a3aa2c365c918260b09e7b454c81cbeca32c160759bc2ed1a1ecf948ea8ed660f9308db5b8810dc89d385e5143823b3f1cf255e220bca100a1c131b90dd39a5268fdd92c68d87810d2d669fe321cc4d4f699653921b17d2b29489c76a1b2f8ea46cab5e8077a233bb3f3e23b48c72ff4d8d388bb0502725910d3597e1f2d59e522b0d261f3dbbaca6e1d3934c766ca27bbb9f81c966921eb9498bb2d15069ece2ca1f0510af85f118e4e262f4dd04eca87316d4f62175618917c0eda969962333433375361ab31ca1d260988ec421ffa3105089ec3e678554a4d66eee6417))))))))
(br 140
(br 113
(pk 7 27 0x4ffbd0d4d22a71eefe5ad93676a3dfc526b91ed4dd60abfcfc231423cf374e7addbc33d3fd3547a3f18bac171c7b0767657af02d4f7714feea7bdafab9674be8b9214faf0eb7a86926eb7e4fc93af6185a9e53fd1e5166ca2d3fb118572e37)
(br 125
(br 89
(pk 5 14 0x3ef7ce35e7a5cd2b95bbfcee7c6994f24d525)
(pk 9 32 0x35ca2e67ff34690fdcf6d51ded617392af9a127f72fb159eed72db0a2d2e74d10438a35ea39e9d4d7ab964bb645967517f2c73684d2b7354923f35ddc5b0a6c9b2de8b3437f3df9eb915bec2ca229cbeb94ff5f65169db9df62b5fcee6e1b616f71c87c6829cf05fb3667ea1a2d9c693815bafe6745674de2d99c69a1439dc6fb95113c56791bc4fdbd4d1c82f5e8b50ce79149875392087deae74bc936a0b73a8ec80baf5b27605d18e00bfb8d1b53f7c5be8af55fcf7e711bd90fa5dcc6bca247df5cfb738fcd7b5ccf9ddec50c6a89bcd9bf9ae098eea8dd9d2fe9f39a4fb79aed535f3fa6349bc8ed778adc2c4decdc9afcf35fd24fc7e8b0b7656ea74584c9026393ee7a868b5c82ba4debe7b93f6f0fafe8b5cbe28ed77b05675cf6ee3d9f14fc68bf2c93f684bfc7b3a05f492746ef561754be390fa2f9c4fc538f7f22f73c354e6e888262833f8acf8264916793bd6ebb9cf66f972492467d9b68dd16f732dd2933657d72d7fb060d36638165342418e6340bd329d6c06ee285b23e0ac59eea2f6461bcbe159bc2db51bda17c42b33dc9af2e6fb2c5fa2e91af3c7b9350d168e37257f88c97775fe392dbe2e973dcc074cefbf))
(br 119
(br 171
(pk 9 28 0x1ca6ca4ee9fb18bb2929d2a763b8396c727c72f71d49b8ec64f9496e10e070b07a6c166f734535dee0b7b1ec93dcb5acb9fb1a30b7db3f58bfbd73d4d4dadd7e1d072d9e9c256ea6534f98991daa53adb9a7b0de5a465cd0ec79d8cbf702ce4a73f0c63eb8d14d33ff91f1c948ef65abe1bdec35ab2b743a999c877a6e91b314797eea875ce5a5616e1c3f159515b801fd50599c0be6a9ee70d53b5c5ff79b04c923bd9ba2b238adbc3b9bc5cb7dfd4d3748bcf8bd6d12748c95a4972ddc70eb579dc6a6e917ff8b6dfce44872168713b12675c98d38356e8c7b534de0732d1c5687313754ee5fd17cfa5f27ce463369e86d37cdc703f8e18b1c7e6eb84db7621dda628f59d3c253f7a9ce3d30779b8e449b31c72f874e5a7e393bd38be3ad68e5ffae3cc91bc8e9f1c81dd52fbea4bddae9fbd83)
(br 176
(pk 8 23 0x1249dbd849fb5117e351debeae584d79f8ac33c67023ef1ad0a70b2dc6ee0cf89374134ec44793812d18ec7b2c924eee70c76c2229f88ec592d0673a91ec22f70b831e56d2fff25a2ba609d0e71d9dcb686fab76b8f4b4ac7b1c2d7bb60f5bf4a826d70cc25f25b8c1a23b0606afefa062b096b9dd1d7e476f5b8bb6df79f6a79d69fc215dccd91e9ba5be34ea1fbac7bf702dddf493d71b50b03671bc545b458572110349517d379dd73fe494fdd2731d287f637959bea4a65b49378cff650cad85f79dcb)
(pk 9 30 0x2863408d0c1a57eee7378369137cec0d23d57b026865a6f0611da8de9f3741e44adb3782bd84addea369892beb66d9ebdeb209e3d2c4d1cd9dcd4796a88d11d87e075bbd41bce3da6df1bc1858720963035989e685d3ce1cd0c138387e49d749b6a09a74e1ebdd8da5b9056e70fdec330d5bdcf438cfa3cb4c4dd26e9c921607f43d4b1c0759b9e7e02c820719f7b378d4073f53b9f05b01b1387e3682db521e76bd2323d6a9cfd206bd5f0d7ac0b755d3be53757aae4a67b5cba43f8e6fc988f4edc7b47d70a1f3a8ae6768f2d316b958342b4781ba58417cff6fe3e93e410fdf25f9d51c06def6a707b47063ca76357adfceb4c1a67f704ecb2ff2f0160c1c5a7bd74fe9e3382c0633ae69ab7776db1c7616fea233e73afbd8b6d514cf419d5ea3f01bc4bfef9eaa73b31f593f7c4f54cac05e75cd3fd80449f1d3f053783164792da9ca46af55cb5c56b7bf97f1539fadb65f7b8e7bffd77)))
(br 171
(br 105
(pk 7 23 0x631e098bf5ca4a2b2a68557be7fce596c514ffddf58fac7b9b9ccb6098242ded3df1afe13a38d3ea8918170366edef6645e88988ec790fd3f1bbe5241622111ba678684ee8fac77231e6630d514d84e4a8f879fe0b7a825dc35484416823b9a31163bf3fceaf40d3bb1e120bedde9fafef61b88ad)
(pk 9 33 0x184b6df125a17f615cd31f8311888d50f93e5aa68e5e19bb5812529654dd064783655ddb511ae4dd29cfc4bdda32b208c4a322fe1682622d2223277a71e234df376eeb1efc3983a7fd6478e5dfd8d8446885b7725d893ea71196b0c3f7bfd8e04c0195977209888c45bf8e392385acf9bb5c96a8bdc3fb7144e391904c272d84a9ab753888e5fe4704e9f3cf747b9ee7d6043f01899b0faee0b53a7ef78e5ff9f59f3762205cda8b9ea65aff0d6d5d5f605670ca5dec6dfb464f8d435cd479ba41318eb77facf8c3daa3f73cdd96a6d7c228bb208489ee3b538540befc329cfcbedf8685656ea75c9aa9b0604323019104bbc72d936eaff37054032fb0dbe19f23b8f05a8b8ecf102c93c35a0ab99860b778e0affb9efb925c8beb7775fc8261e3f30d6ea6a9cb79e10789b9e8f8e7c5f2439a23196affd07f3614ad223bfa80ec65a65b3a0a81c37bc65af847fd369f8d648de8e78ddd520b46ee5b7d97c46a6a6d44343bbafd117b))
(br 155
(pk 7 19 0x145cf21e788015ff0c7261d0c454e127fa5006cf8f20cf68b01c073f03c71b8f2e6bfdeb7f2d9d43977f4fddd458082c8b4ee904a9fe96e13cf24fac7b92ee11efec65a019309eee035fc24dd364a8b8f)
(pk 9 24 0x3d75b0d4d4d59b9a4fbbba1a0a5f613d88a521cc92253b961da457cc6e99894c8ca727fe458f22812e68f7fbd3963f02c477f1c08286beb9f615fc25dd536fc71f48cf67b888dc3cbd1ee49a30b5306b5ff9848314450b3ddb3465f8f3edfc620e88d077e3d52567d1062ad77778e1f0569a5b1dc8be42c594997e2314ff047fee6a6839bb1abb50fca2f60af740253fd0037fe782423c66b4708e89fe8dbda0af7423df14ed8ef3f1fe13ccf936fbb86a8b7f7f1ac17b129c15bf3fc2f0b3fcee377770e980208b9a294e2dd7ee33e7c56d7f73cc5f51e6cc6a71c0efd86eb3dffd1fca100be81dcf39f7f2ffdd1dc7e10c011c0c59200be883141568a18f971879591bbe262b700493398eff18e6955a635ffbaa1d33ddba27c269ca612448b361b857fc13eff4d1b5937a9bb0084ef7374e6e92f8fc770717fa6c345f3c6b77c922afee7a6d6e6ec27fa110975422e67fc90430dd69897e88793fcee9f7b08c3792f418ff7df7004451e1131c5295758b2bfbd5879abfe3d3c883bf057e9587b47b7efa6e95a927d86455a0585e490aefeb9931e9eccf83d62c909ff006fe0c9fb1fb))))))
(br 127
(br 99
(pk 8 31 0x25d85de216da98737f1b4de1a0fd0c02c23e2034d10a1d4e4160bdcee3b8cc0082eea2d655b4dfbe1635c2c4aaf0da3bbab0885b63cae88e17440fe51e4eeda885b6ef7ab3816615d24e9bce472c6da60fb0401a1a9daff7260bb1f75803aef5ee86d2e87ceef736ce79ce750d1c1f777b9be65cd033f43fb6ba3ddeda8fff711f2885b6b5c76673e2ea7c664de777342dddb901f8aa68f10a64142cde05c38e499630dc7cb41873ce3abd7ec39c23d5328a16c2a6abd7fdb5251058854d07e64d70119f3b9bc6f3686bf346e166f55e8b07d9efe33ce4976d497eb7ddc933dd2679d6c372d87d8dde5d73)
(br 177
(pk 8 26 0xcd4fdb6970d02e67bbb7abe5857f1947c729fba4bebfb0a92506a5ca428a4ce375cb0516fa395b29a63aea78a6ce510df72d8dd3f6b99ed221d4dce8b4ff14073f298fdf4d2675fc8c26eeb6ccf277ee8716f9e6f739b6ee2d82e24d06217c94e29297d7f1ae748d0a8aab990db954fc8a6e391209f181fc6abc9346e990dd7c596503b6c728b4506d04c429b339297e3733dbe770f81b49871ba53253c543a2e9b9e056353c3e5a8b26639fae83923d32343987e99d7f06aeb9e04cbbb92ede13b9d4fef)
(br 93
(pk 9 31 0x9c54e06fa1b8681a3e4cf3a5caec020c4cc5f709cdf7acfc27e2ed4df4fd9ca6636041f05d49944994993902f3a984eda827c6d6c1f142240ca435eecb0e4f71f7504ea7ae8e7cca2ca43fae09ec2bfa947bbcbadb0507d1f29c54e656d4520e98d2f70feb994256c9fb78e469fa16b947c37f02ef933dff4f019148a8f1f8f2eab6d5ce01329841bdd3b538dd573f1141797d400c5657ab7cb24fc8b2eeeccf03a847aa3f28919363b088ed748a5d211daa6e71a7b514bb03337eb3880ce762873a82b4deeeb2842994ba7211d7402a6d3239bafe9799cde39db3e4b4e2f10a286803d60869fea4feac7c85bd65d8984a8a27c1cb9a13381cb627e8bc45f942c0275b90dcca73fb904de397d0b02efe05b38056e659f9d6ebde1b83e16410cd4f31329a47b732d4fa6537fc07ea5fd9c02e5626722f12459f9bc0a6f5b3e2670310bdd73cf27e61a78081f8f3914e3aecc8c71c8f959502c7dee6501d793)
(pk 9 33 0x654b849f48c0e031f08f6adf608c4b613cf16a5def1c01f147bc77fcc9cf22836f0b7f65d3a88d9c978f30a3c2dc1f8d3ba791c03d32fb373ec66c723fd77928c57514fa462fcdcfb3ef2fa8bafb576d39ee85328700bfcde235346f3f11c4a2bbdee2331cfce593f8f7c43e5a39d708d1497ca1f99c1b6d03b7d1e6f1cb991bd8594b7042d70bbef79f4dedff961bbc1fee7532b0a5d8e9e7d392ae7e16038c21fc43c1c2ce7cbdf2ce7cfc9479075dd5e7d9fc5271119c8174e1187c14044fbd01b4fc1fc113da4ef4107f7ce7fd83f8c270dc1f450b2e8173b5216645da3c9406870cc6e76868f974c501b30450e17764605a77b84f3c8ddbd49f335176c118d9fc1422416870ae31c4a2324efd1489c8e820946c755e49a27a9a13bdca40b15be370108c82155ac60588e7e2efd8ba05c75bbaae69a160804dea6f780f9f4c01602cfcf19fe8dd3f6377a9ab67bbec411f73db6ef6302aec580c461bbc273c043e160fa080fde49e301f555780e7e5d16d57f638ef84f7fe7))))
(br 116
(pk 0 0 0x0)
(br 177
(pk 8 33 0x7128e7760e8dc0ee7843ef0291b3bbff8a05df3880b976c4523657498b811a57c0aa58cca946918fd73c440e711f25d897b2dbe1503a29286bb5d09c082a5b08624c726f553890a9a567db573c94bf111b92634fab69b19f4899bac3ef293fcef1a53a5b0d3f236716f989189794f71fd902e292fd84952632a6c8dbe54a493e5fb347761a9dd096d254dfe1461cba9a4bfdbb3a462234be4dea373c585f5f2217f8901716dde2986f71f993bc46b405ca4dcca2c67df145228f968247ebfa4b6497c7475c5ff1a2d1df10089e1a5aef61b069e4929050d063de8a9b9e9fb39bdceab)
(br 115
(br 171
(pk 9 25 0xd2ef4e33e9aeb02dc43f2d8b6117729e78ef866557ffa923a84fbee54134de35134384e5b374a6eaa6dd68b2502ca133d3f2e7bc1342745c7a1d7f227791958a244273ab04b63719f45afec3497abeb9e7d5bb9e13b054ddca7b9f3fe6985f4162ec9795d67fdfccf2982dc4bfb812b3dce2772879a5ced5cf538dd82c311bed882216a2f502dd6fb0fd1796d827502e2d86e7be8f8359faee826a5c72ef4fc2a385c884e5b3de9aa76087d861fa2dcf295f1f595243f1e3bb8cc85f98277b195a2f29866e8a230b0559e5f775cf7d5a2f9cd5b33c3ba9d0eb920f3fd4dac91ba6c49a7773cc77ef294533dd63bb89eb28f7f8a52c99f74945e736c5e39eea9b058d55b58bc15f721dc489f4ea93675ea629b6f821918ee737d44677fba3d26348a9911cfc5b0906eb6450e7364bdc4e388eeea354e225228bcb53f2d95bd)
(br 105
(pk 8 21 0x5d1ff02cef6304b1287fc27ca316db8128c5228a1ca9ffc422ffee9fef57f32869e28a9304d37bbba117a65eb5fddc1ef97fca246070b23b0c67cb0a24cd7c4bf95ddbe4a4ed09d14171be03b48edc6c07937744b1b4d855d61af92943e748b5fa2617af54fddebfc798d2e5b470fd3f33d44d7f23de9dcf22fe9711bd729e2f90d2fb0842abffca133d14eeeffa25cf41f702abdcf947135de1b950efaee9d57f5a01)
(br 99
(pk 8 24 0x16c6e77742b949a8a866da3ce27f8b51d36e580249c7e98b73532e3b6d57f0fd828ed523dce57b8b7ac8f3dc05960cd32ee165351cb66552fa8b3b933866fbfc05cf8a0de9d36fb58175928f2717d2d60bdd72da87761c996bdd0e8fe4afa531c02f11e26f8ef33d2ff5c9aaeb734974c96fa9ea277a7f994cb32e6a3c15975b0f6652e378aa7a89bf1dee797dd26c53e5a27c69e74f75eedf4700be9ddd45b147e2f70b5c8b6f472c13a8cfb767b816028ed2734a2f56f9aafb4da2a9ba89)
(pk 9 33 0x8f0cac7aac37fa2be43f3251f72d229191d1fde53c39948995d42312e87a68fa391e668674a5e9e47e79de01ff4051bcc808379900326e7c17d51def4a15b75a9c7a2375fc8eb97da8059315005f2f7143954f3213bac48cbd5286c084605998a0518a8699bffe13c990b1f0dc1642539e826eebfd4c0e314982621990f84f8632817236eeed97f53a1c8dbba143eff32c7e36310fb197e4a5a155fc50ed54ee97cbfc02c3a7816378b093717942017135b4596f4f25294510b0c3fcf14c172668402f52fa2dfe7a071a534711a287ddea7fa7d05babb9959414a586378e1f84f5b9923fb96b1bbdfe1186f323e47872648833f334d2fbac059301003cb72ba5fe4aeb53d3c479909d2f7f3a80577f547a1dbbdd2f711afeeb070974cc989eea2c011439598bc14272d75be57f11bbd8c95fe7503bd29996654f479d44765bf41185a25347afe7aa78d691d21613f69b))))
(pk 9 25 0x2774d3285bbcd237d91c94dab6187d4345995b3245f7fcba39246192370b4cd11868bd59614cc81b32370b39cb7a40b0f83e9f498e8b77d3148a64557844dc27472863e51fb00b9ef592ea19d3f1a7fc93b673f4932cb0b55e9d87c9973b6dbeeea7f1cffefa78ed3080a9fd327a3c274d092692c0bfb09c93d92fcc932dba78a7334403d94782b6c037f29acb621dd99d914d0ba613be24ccfd724daf9d2354301639e7012982e38dc6f29c7a791ca7e51f3662d6c06a268aca278ddce010d20a8f3785a3a29b40bcf111bce4658f86584c964b86f380b44efea702b78de16ff14272b633ee40aa68fb629cb8a418d5f72380f73c4fdc84e9a10dc2cce2083f941f13a22c3f50165c97a6e79a11a354b7ce0596df1208dd1dce8f5b99d88cab68e96738091e2de3805fe4a8b843e3733bbb7f9309ea6cab6bfd432d6c91db2161bed9b3df4f497719cd90b2b0cb1b86bba13b4c0b539302ce466d5e3b82dca7e5ca38f8de0a50b0c3eb9ff1899bb20aaf650fae53fab23))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4.result
