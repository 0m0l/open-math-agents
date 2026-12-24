import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4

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

private def cellTable : Nat := 0x4002b2001cf000363d2f41ea79e00172799e5800294000f6001be789e13c6f01e477e0010f000d23baee400284edbb4779d98005740014e0009a759d53aeea4002ca001ed00023800111d073e0021d0010d39ae640042ce5b9500101800001c871ce4b8d000ff38ae24004160001f00113800879c06fce0b7d0000837ade1c26ee0002a6e9b9386dc1ce6dce8b6d000e436ada400328d9b64749b13a6d81d86be000fb000b435ad6400172001aa6a9a98005fc0034cd3b4c6a1a5356d240013200087000ee8001e1a067cd0b3c6899d800214002e0cdb346719980046c0039a00080659958005199464ccbb2466191346c81ae63e000cb000e18000f4000c8c5b15000e9312c418c61e0007c6198531ac24001f2000930004f302c01825fcc1afd000778002b97c5ee0018b000e0800641785de001e9000e32eaba4000e2001f9000138008a400080b7adc5c16d2e2b64000960003b000142d2b4400430b3acc5a9652d6b217258cb9ac45d9612f2b017a57cbeabd000a58006015c56e0010b000682b2ac15a55e00123000bd2aaaa40033a001b2549518005f15053ca9a9c5594d2baa618e52e0019300061292a4400248a3a8d000568003714450ca2a85000db800174000ea000484f93d27e9e1404ee001b44e939800451384de0004d0003726a9a40035899a65000218008540007e000364b92d25e961304ae001d44a9298006c400072001f44992524e9212848c98a450009c2429013647ca0a3d000b78002591c46e00137000452328c400112000570002a22a8a40038a001f700102222884003f887a1c4490d2268611642c8ba144690980047c001e483a0d000cb8006110440c82a044210123a80400166000b03f8fd80068c000ee0005f000311f27c0fa3dc7d9ec3f0f5800300f43ce00133000761e2784001460016c3b8ed1de760f23ae000a1000861d2744002ac739cd000de80078c000320014f000071c27040001600004378dd1be6e40045a00222368d91b66c0e235e001fa358d580084c0002c699a50000a800048d033c6899d00115800330cc32c6699500012800020c831e00220318c5192620d430e00200308c11c6604000c05f97c390bd800598bc2ee000ce2e8b91ca5c0ea2dc7f96c528b580063c00190599650005b162584001560015b000cd15a560ae2ae0014d000b1152540aa29c5794d0006980023c002f051944290a18005dc0018c4f93c2809d14a4e4002a600073000eb8007c4003dc4b92c260958000c40005c49925000068008389023c4891d0010611a4640041200207000101124408a21c4590c250858007408420c4c90426881800368801fe00161000710fa3e07e1ee00119000c10f23c40033e001881d8758004b8741cc3b8e5000b5800360701bc388dc1e86d1363640033200083000358006ec0009c338cc1a0650d23206a18e0018c188618003506017e000bb000d78006a05c16c2e8b5000c38002705815c2c8ac178558002340017c298a50002c8000b40003a001f21384d09e2605012e001df0002d80008c000342388d0010808a2240006421884120410922004a0fe0007e0f83d8003d83c0ec2887500062800684001781b86c0e0350721a0540ce00175000a40621840015200069000e5800784003d6000500a8290561402c09e001e5000ed04a1202608c168440b82105e1040016a0013e0781d8003c01c06c0f835000738003901805e0015f000dc80019c003b00982405011800244003ce000340380d8001480c02c078150004a0120401001c0a80c058050320203200c358042d001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x21000500000000000000000000000000000000, 0x42158400a84200000000000000000000000000000) :=
(br 167
(br 102
(br 125
(br 119
(pk 9 25 0x1ff926557d91956549ada633d3ce9ffeac35976ac6ad562c98df32df1b02f1b0fe9bd62addb9cbbdb3e4998ac559db3daebc712ba7c6baf4dc5369c725e17a6c11f63ee7c7dabb4c365338a69195e978d069541aaa1b27fff21dca9bfb6bd8ea265076813ecd7ed3561b579b7f49bceeb06277f6997fed345a5e27aedaf06a306c5238bfe8faceb578e2579f302473726ffa16e2a089d7f13cf26563a9e9a43a648b3fab2dd3e0e9f46a2b2b883aa623fffb95044f0345d999d13effdc47f31f158ffd3eeb72a567d71fd9d65747074de9a238fffa388d94f0646a719e6f55e83b6abab9f23b7c9f28c2f09bf6978d6a2dad3379d6ba8d839a9c8a32559d1ea4d4ebb69a0e66950298952bab6b8cd7af35e7aeb32846aef7c83b399f60c2b81a2cd27d9bcf52e9d9f75b7c338ecc2dd5e9a4d5b4e9e5be65aae3759f8939f0a97d9ea9e8c0b71098fb17a742fcdc975562b6925)
(br 143
(pk 9 27 0xd6a8fb350d76ddbf6226d0b7dff9f4db21d2b237b3a471aa88799e86ce8b5ca095fdac653d0655662b869ebff3b05e69494123818eedc9ddd03a8a6b3aa0437d47df588daf217a9a74c47ce375f6696bdea4a4537434dae57990f719ca323d7d039d588b5ff962cdd675e9b9d044d03aa4a12faa98fb12efb0d419d7edd606f50a1c42894f20e66b59e9b9e976e24291b94faaafd21acf4dc4734dd7a3486c98947ad3823ee66743a5c4409e42839a6eb3cd62d3d0fb7c348502834d2b9f5ca79839a6e7ab7a7895ce9e6a78399ad373d07ce2df169393b0accc7dbb4f9a61d3ec79b8a62699f7047d8d06fa93f2b2dca3ca69a3a11e9ad3e8b237a90d76d76c0a69ebaf16b94faffccf69fa10fb5a6fdcd396a8f62a0ba406a2e721e3ec69ffcc5ea3c9280562721e7991743195a7c676224cbe7afa7fe252d538f)
(br 103
(br 118
(pk 6 21 0x3d48f3ca670eda62856dd3e90f168ab8d631e27a57ab73bff7aa28fc2fd53e939a890d409ebb4f49fdd145a598a2b11a3d71118d867239ccf4ccfa9f38a5c3adaf50d21e2a699d)
(br 110
(pk 8 27 0xf42b3aaa7d9d0dc788f4f63bd4b76adcf0443ed488d7e28d392f43b68a9f69fcae82e8cd61b4ad80a9ec2fff9ab3576ec0434aee43de4672aa36f0f55f7479b106d1ec6589e9e56c7d7fe6f145b4593cd6eaaf547ce93a876eac5ce265b9e87c467ec7962637a7e147ff478fc4f3ff43c202ffe9e2cac4c60f957c62bb69378fdf1eaf90732a45d4c5fb601711cdc54fb4d63818bff6d28bd5c4bb1c4f63c9438aba6a4ab0d5886c27eadffb7c8654af93585)
(pk 9 30 0x22d05eb1e9a6b2185491aeecffd545acc0bb73f5bc57da2ee9d16b17291cfb53c7e8f460d875e83f7911ef2e728a6246da675424558f251ab8955ea1a7af1a9e3f11b33d38dc4148e53d378f9d3cd82d6c9a147e8cf20975b9c4d0addaafd2aca928af942b37acf05d47766692b70ebaa9d31b533a3dacf531ac5afda4311a75e91e1aeb493d6d7ab8899b49a9d6ad9875046a7ea7493ccfb47bd77c73aa8b147ab4e8abb66b5e2bd9e41098d3ff3755deb50fbd59379d8f3d4940d8f711ab6b19ed6ebacfb7aa8147db83562ab9f26895a422c79adcebe62ca247d2b164fa0fe9fff9bc8faa710fc8e74861a1c42bb89290e2cb7e4d93faf3e9bca2ffc57aa2bd3e671290cfa6f0d9d0eaf9132a5ba588d9625582e1b4e9e6d7af921ed38c4abe42c3134eb742d6b3ccf2c052b15f5e2bb78af542da793a8e6a3f15dab6e9acfb31944d5ea67ffcffc6c9a95898db48e8f2c5acd4573f6ae6f763ff4e8fc7fcfa255886c57db7655d395)))
(br 105
(pk 1 0 0x15)
(br 99
(pk 8 27 0x7167aa5dcfa2b773197c712a4edba4562fc26219f075163b9d1c48f4c673515f5e8b2b5086668e29ff017a4e8aef5f625c6b3f3a71820d7af7af315e620be195f279bd5d9523dad414c53e6982e23e326a49f9cdc6bb6bcf39238d888d3bca10886aa5e54cca7f4c482fb58a4b942bceee93813b944f0c9f5e93e8d2f3a3dffcd4fb28b1de6d3158a993fea1c5c70526b1604876ea4b94a6463610f1db21357af093ff017d9515f6923532cd69ce93fe398f313767d632614f502e9a4cfb1a61669171412533ff3ed19173e4d6b027a6a222d0f4d8fff4d5f1e3ed628f0d95)
(pk 9 30 0x1aa3c8454a302fff13d34ca797ef1c6afd994548ec53ff3b0ee48ae8e02eab888f7c1d1ffc5c98d93e47438233bc74faac45eb8f08ee2ffcd6996fcddebd47d86dffb7d3e1dc79ac11ad3e65531553a8c2ba353a6e67589fac6ad1e5a5c6097da7c9f38a245a1b6ad3aa623d7b741d94c4f69534d9e4cef3698b8c12ddcaefb8f2ac47a7d813cb4b1daf10df29fcab1e98c9dab4d23cbee9b6e82677fb2682dc36bd12ca277f665b77a92823139a562aebe425191a6b5befb2adea437ec236954837d6568e95ad663d3cd4293a7e3ac6dbe0913c0b46536e829c5eba6116760a469a4adf0e8fcd79c9a14f14fa7c71686d168ca79d74dab8ae86533e86345b175684c32a04a92fc128cfb26fd8ed3fb56dd2763c94d47e545398e54120ab3c7eda72667baeb0db48ec7e8f3551))))))
(br 119
(br 161
(pk 8 24 0x268a23e552755c578a1674c991024f0b3c6e7fd5b96e1fd7ac48a364c9afaac7035bbf6e707df409ad96914a2df827a6e7ffc16ed450d9e85efd8afced3af82daa6d22e77ee68faffdec2215e4faa193ff239e6a7b7722e994d0f9c86d185fc8c4f5781e22e3eddc54cd9ad17dc4d47ffa75bc07dfbffa765c89153788f77031beaa752fbed16efee893ec87b8fb0f29ac44e2c9a819f57f5b94426790da6a28af7beb)
(br 197
(br 164
(pk 8 23 0x2ec0f23b3b0243cdb14c5d0b317829a4c516de494383adf37a7f6d9f0fdc983ea9aee25f33266f233a2d23e2993b32438d8232d1110836667d56ed26cc7a79327ec1e473a4ea3928bb5f86c5a8923e4eb36e3e059e69791d33ccec2e8903f869f5fd6c89e529e02e4c6c3e058b40b4cf21c2f0ea0b174566c3bb781643a7cdeb612f1f557fe0d2391b4dff8ef3a2d81a740ac8b38d173266f7c9d1199b43ad4933c3e2285afc97985e767da644de893a0f9ddc7c63cc99bdf0eed171bff4f83edf7d9f21dd441dd9bf524f90e23250d945ffb6c0ff2b9)
(br 171
(pk 8 24 0x1c333bf647758586204cf9cffe294dc7ce733b95ec0b8569360345ce5891fffed50b51202b71f2db9416de3d87c8a6645d5545a669d3829c5989173302dbd34ce363afff3ff9a17a9da7be27d3436536b4f4fcbcb68b36c16205fa99117bb61d72bff1ceb25bc6f02b12624d7cf9bc89bb6e553c51a9260c37110d9a927d255c33cff19be8e36cdedf7fe0b1770db8d26e693e736e3ed6fa73a4ca9e0b49d62e0b396f2aab1a4747d70d3521d58afe0ccc98a6e45c561e4f96aa8df3a660d0603bf93aa65fc2e4c01bdcc41598aad54b661e3623ce8b7372285d0227d9c1cd7f05dd4392d3d81f1be31bc5ad7afe4dec487ade48061d932f8353fae6d627df69a9394fe66a78be358317487a725)
(pk 9 32 0xffcde9af6e1aed2403c9e93b192a78eec5c8e199b932de589beec6f824cd5317b71efff09eface45bdb72589ed4c4743917ca9b3a490f372d7876752cc1a4a06b3a296bd48077619f45d7b6ce9903d3f9eccdff8cfa64706c54d9d3922cadca2d75f18ffdca45d2b2899a9ef6791bc944f396ad5e44d917f4ffc5e43c8729914cda766e1682c878b074940b993ffd58af346caa078ce23ceffe179944fece97c11c9ee9e1955d988f34fffac1adf9bce48f90e6715fb128b57e378de920b0bbffce995ea58eaad78b4fa82e5df1bc3e4c473ebe4d8b88adf4cee3ee19e562a739c0ded2b6f8fdbdffe3ffe7eb2645e39da739cefcdac79b9ff99e297fd8e117d594e2a0a567d2b853c09177b1d0ae1adf9a9ae65d72f01e8b6e1cf8083f4f2baddb5d6de1e67718f623cf5f268a4394d2b03992835afe33e9b0e9e49aa9fc1d666043a8ae436c686e6a720b38cc0a2faf3daaa56605f7f66db79d9f)))
(br 188
(pk 9 30 0x117058e93f05fb116941f29b2fc07fbbf417cca6807c56f3cbff69b9c7137f5a1593eaf05ece4bc9e6d8e499e67758748e2cb4afd94caebcb944fd5847ffff54e6d823ffe7335f9fb49f7264f4a65732afe53a80acdeeb333360f1bdd61faa1c9c53e1789d265e0d67df1e47126efd79c53322fb915faf4d5f0ce3bb60d530b0da9faeb4c99cd2cf3d359aa68f4d55d4e5343c3385a9ca6cdb4d1111881712df1b0f23a17732a29ac35a94d1a0f93e551dd58931d73b919c6c676aff64ddea532f72a4d07cde77127dff48a444fb9d7f13f57c60acc9e41d829a278ce1f71a2c0f7e8bffd8bc7bd547264ae9bf9c1f5fdc49422cf929e4ce42476fcaefd6d2bda66f6fbff6eeeb1113e4a22ffcdf7626074ffff42c556a419befcdcf84a34d872b61cc252701f7ed6e6afd4593fea407e7f025753f566afff22c69177282f388be9a575fb6c5017141b4f9e61ba67a9e0b0f9b65faffbb8259f6ee0fa299bff1304dee25223906c2fac9f0962c264f27d4c4384bc309b78877ec2f5fc3a4cfddc99f344f55be1acab255f24384c8b95dd6ffdbedddbf1ce9d3a3)
(br 98
(br 233
(pk 7 27 0x8c93d58f31afb5da64bf49b3384dbefd913ff7b0e314266f9b89e1b853388d9f39d94dfc103c8a7995c0f033dce8376e1ec4fd5b51c71c0ca81930eaecdeb731a9250abd586d120b098b2b737b1d99ab43c6ac8a8deb4444d64eab8686c1a4a07af24dfaffd3e4dde95d3f999ee9c119ccae9bed)
(br 251
(pk 8 20 0x69bac4f99c76ea9ff9ea59f5675868950555be9d1b27d0f24c88369fc8a4a66d1d78fb1f6f4cda6fd896dcaa33574eb7f1c28bd9f6fcde1d33aae33ecf6250cb4c44374e08abed10f1f6bf9115ed2b758bac0cd4ab3708cd3569ffd927af08ed0d4620b929263619551effe7fe254ffa96f84674879ab2eeab504b2762076dffa240eec37b5c47a905e367576664645eb19bd9d6366bcd798ee2f30d981ffc65e731c6910943ce75c41f5b99835eefe6ee165ff8bd7f1fb3a6f6dac499eb1ec4c83be0be7cdaebb779f7)
(pk 8 25 0x338827ace9f332bc5efd05e9afd4f837028cf76f1045e6689191986d3fd632a2c9f510d9e4df141b589f65791c55b792a4d806c79d71f0daeac05817fee20d0328b6a6e5733588def37ebd9136f7639c471256fafe4466ffd3988c47b8bceb46992b9b61b12a0bdb9af6f94d3266b73cccda4dac4f29f38b1c4bab1bc1b1b763d48f762c0407c6c70c95dd6340ef2f589bc6de39edd634805c7109d7dc31ec64dc671758ed9ee01f26e22c9106dd80e8be74516d8931ae2eb6f8d83612b8eac190db309f6f0c4710c35f36eafb0149bcda269033d354d53894366757cfb6023ce4fd496e2315d9eecc098ea3087dba0a4ce3371996f85d8133cf807bcc88e24e27d5)))
(pk 9 24 0x1184c0f4d45b56eb6bcccf26704fff24c4a3627927be6a7fe037eeacd5fedbb88bd8366ad1a755f2117d678ce0f12a9c9f6a654dcd58e80c688c266ae6a4ca6a9f0eb8916eb0dc731c3608fb0e86a6b56a79f5d6822372426a7b2754c46cdfb5758fbf8a29d18567403e74e5c7cf2279f64423e7d75eee2623fdb945912bff22badff8d836ffdec66d43986b3a157257758e46c6af649aac6a445f275767d7fe734e4feee5d9c86b56eb2bc59c70ffb4d9a8845fa9dbf81349b42b336ffc1f1648ba7d7fb5223bb26ad9ec36660dbc82cebdf128bb1b9f55f031c69eaee192a3ef1f1f726e5332775e82df1172ede049f717215535fc0b09b0bb0f5fd7672994adc32fcf20f9176f9108bd93afd1bddc126859e744a9979b2746c9d9fc9d12dd81a2657a7c71994111559ec9f237279b4eef9bfd64eb31fff9b4ee993a6ef3e3ed3bf605f5976263972a6595a609e394c19667b513ddd6ffefe2f39d8128a667d6245dc7dec36ae93ea63966cb6797593e676ee66d5d29a6e99df1eff6471f7058e2538eaf17)))))
(br 135
(br 113
(pk 9 28 0x1ab9dab13c5a716fa15995ee178cead51e56668d4bba811aa9abe1fdbb93e873a4cbccaf95b1e578b1762aaffc2ec8f30c8f8a6f7b9edd33ad593ad762aa06f3bffb9c8b8ead7d9cacf3a4718a7bbdee935ff9f434f2a7a0b9771e0a1771316b1e3eaa4b1bb22e7ff8e27f18de794d7b07b6a5363e2fce2302c5432758e1a07d19ec3a8ff719514b4ffcdec6aa2657c3713d2f6e9348c0dd1837afa253e4d862f4d378e539d04af9174c77149873348646c7b3d2e8f05ef62dda0675bddda457d9a8d89b3a72aaa79ec8532276adc60bea4b9ee7585c70afc7994983754a69b31dadba57cad0bea7fec75709cba13d181367a29f87223a7cfaaacf10de5be71fb84cb3cffdac99a7994af550eed796798657a57c662f408ac9df63e5646cffebe05f8bcdc6901cfdd17028610fdd5f6c7d1259224d73e4ba99f18acfb0feb3d35266adb3c8c357d3762e9f28a1ded4bd4cede19c6e8a892bdea6aa786c5dc288d4e741e5c86ea25faedbe3ff8a8d3f2e13b8b836d4120aaebdc77c72f15cf76b0daed26b3cffc0bbe8dea09453f168de22c8c320fbd5d6f6d2e9a99575bb90e7d2cf8a77ac85f99b2174fd66566957c9d3f0ae77da0b7ba7)
(br 155
(pk 5 13 0x927a45dd90bff2c5ed55263b7ab7c367111)
(br 109
(pk 9 27 0x132a54ce72fbd4e7ff53a64a20a7d0b36229ed08cef7628ebc85cf1ffe47ebdee9914d1f5389ec0829f562549bcc323f7cffcec29ceab22d75a5cfa936bb2ef6954ecaaaeb17123c6e333cb7c9ce77fef67aa5c6c38c171ed4c36342644e74e37d997ee21f9c1a2f89f164eaa4711b1eece8a2d0565d39591b64f44a2bf6b9a6aab9c1f569c5ff9172d2e636fa31c53aa631760675eee77b1c49c2ef1e9ccaa244c04a6713ff2758bac14362d3921ebb13c76636bde858a3c691ceb8dd64eb37a916a73553d1c46e498b8eecbd7acf1d21f72b2ae559a8b09f1e47cdc3d17865188d5d3c9b617ed23df63d2baa9d93997c101d7b752467aaaedd916d647a6fea6635f5962e35d382a0b99d75813abce33b2c3e49411b2665c130f4e45ed7997555d1f61d0a6524a736dce9ffe1e9735bacde1b07c2c7a8f5893b8ba5ce58087b1e7298ac5d682edd576ec82ecc8beb3e232db7)
(pk 9 32 0x8f6e9ed3f5fcb8f14e6217b75d297ce95965be899534fab4fa47578643b0ee758e8d2e6f168a67e3484955c457d9d2f4d4537bff604e29f49b3dacff531b5ebb392b857ad3a4e4f34e93b6ea24eb1d551a56237d8c6590eeaade47a7d5e9741048fc6be772c5a4e94d594d63919ea5dc44ba31dc7396094bc5b4e10f2caf9ffaa1dae7275ffb016bce2335798cb6df07d76d13d82d4f2b8a68dc672366505110c7ffc855ecb155c89243cc34ac777a1a2279a7f6e8ffd099df6b10e5ea5e9fc5d6bc321d4e6dd19ba70d21e3b0a891eabe3b3582e3861dfe74478fdfb0dffcafe3f38fb4eaa824de7999f7c117ff4edaeb168f6a997027fe22f6e4eb799d8798e26df1da3d55ce2d75a30e4447287ce8b57f20f399869cf1ec76d27954b6c71d87cf6638de95a1333dbad1f3e10a322e2c8b443aa27ac581156744428e46955bda20f89cdd7b302769f75c53ac7dc113ac53f8ed8123053d3369243cf311e3b8844990b6f9ea0b5ebfa6eda05568fc448c5adfaa667b4784674346c4ca08896e7da3c7eae19575fb4dc92aa0fafe9f758ff1c28ec82e27b498864e66da37f7))))
(br 133
(br 153
(pk 2 1 0x8b551)
(br 143
(pk 7 27 0x49ae6655d5094cab6e9acfff69a4510a6d57865fff4a993edee1d417a8a22a6dd5505352499c99864537bb46ff726504a68936d2e3a55693dc28618314c9b27ba29face9763f224e9bc1e3ec10fb82a5c4e8a66ea98c74de0e912502c1312d537ae61d2ac5473943ab149b53d127d2b9c8fdff829e9bc8e0647be25edcec213feb)
(br 163
(pk 5 18 0x10fdf691cf69fd76720a9b9566d4add671e3aba9fc9d6b18deca998fcda76b73d2135)
(br 118
(pk 4 11 0x13e5a54525ba23267dbd41b3d46eb35)
(br 151
(pk 8 29 0x2cf5fd5f57050bd3486a04ccab0dc1d2bf7f694fabb33060eeae434208e3afebb2acfad7a6b7a74877eb1d54aa3ce75fa9a2d720915df64eafc06fa542aaf916ed5218eaf263715f2b3f8e5ac5f12f3b4f3313854afee4e854610d9c7e0a922d1315cf70b6e4ea489d267dbd10bdcec069d053ea284d5d24e68badd1fbd8d8631e390d76cfaaa3796ba6c9a14c7ac9e4ab74f504d73e0369)
(pk 9 34 0x7fe431be7c55ceb95895f1b9323654934521afe13d159e2703a4637951b2bcfac72d4c113c45aaa20fb466b391b06f865f87905b95175ffe358a898a7ffec73eef8aa3657bd8c67b670f655a33ff116e9b6f56d553949939d15c728c5f05ed214517feacb014ad627d4b93b273ea2c74e6657a9f6eb1f8248e2d7eb74723ae9b4d493bb52b58b946b0a7d5fcce54a1857d7e431fb1d44d7f4da6a463da2d1ecf321c5a893ca9e3610f466745a8172cf636bc5a3f35abeaf7613b762e95074fcd6456e9b694a97588086d05399edb5a833d2be4c53a513c84d54bbffdca3cdbc180c61cf9c7ba3ba6e271cbec9ccd7af27c241acfdeb8d76d4230671a7d39afec73d55a6e2fb75af01ed395a93f32273ed5f57420331985f8dea28cf876d2b4c5376bc122766150affe7d0dcfb34b7ccc14ec2101b92ad591da7f75a8aec15cd6f44052f2a5b4f29884d45377ab516806f53a7e056911956cc0636d12edf76ef7))))))
(br 108
(pk 8 37 0x833aab6e1b8f3884d3e5bbecca3f17c45fd53fa81129ab9b9960f0d39d99cb2af5a5e460f9e4ae9ba2c5fb713dea9f3886cf6a044a370964ca927556692751c251d07f961349239108fff15f5655952f7e70a80f5686e253486e7f1a6b1a4347e7608b3bad7cb9c0f0db566b5886952e53d17c188b965489e9f1743f929fcab17c3a934ddfa6b6ac0ccae5239a476a255df0be46a2ba675d6717fedf6ad54a25739c7)
(br 113
(br 161
(pk 6 19 0xf3ff91c3aaa5de3895eaeb45113ffcd2b4b4860c45c1edf39c0f1296cf2f54509a6ac4a22d09095bdee1b)
(br 155
(pk 4 8 0x8b3f1eac867df454739550dbff)
(br 156
(pk 4 11 0x9d2bf685e9912a2c86aacedf7b80fff35)
(br 141
(pk 9 24 0x8a430b12875d62d318d6991749307895ce4df0175cf84bee091a99dfa17531128323ec2e632194c9d5dbec2d7993ea2263e8d65646a5d3ec0ce80eb29703c8b256053e439d73c9b01a7d2e871f7ee09278344a0b64da75bbcf9446e29b6042784d9d3e486fd82732d328c2b22d3e1f04a1751bae2c3a2785dac9adce5107d5c1765dce47c261bbdd3e55931bd89a7db5a393a1753e07833cc9d717b80e6e4581d7c353ec5bec372693a5d4713ef93a03e2b48264558f19a407ffbd49c7af1ec1e4ca3aa93e4bcc5173a6ce21756238a64f29a27c60783eaa3b35f2ebf163c66b23ab84c5af4179360b7fe728560c4eaa5a01a3d64771f64743e9274e49a4de71c4699d2bb5e79d9e348bcd63a6b6be4f9503592b53555be6f96aba7b049e69f6894c1e4f9c7d48322b1bdc7721ed)
(pk 8 31 0x2b8a29f3cc774699719c41dc6944519f4d349bec5d671f380e5e07807b65c09d89280db58c263ce79ba6dc7ec6be0fa159633ab3d34991a4a738c887a106b4a5e079ac9a4e89a8bac7daed5c3ee2fff8e73c83db5a231190c0f04b5e0cfa99721e4195c4bd215e4fb6deaa92b95671f3bad2f31d3c06dddf39c715dbff1a1284af51bd88648422ae0d697581eacb6a9e73ee08dca752ea78254432ae994e24babc97e7146b23383dd69912d5)))))
(br 145
(pk 0 0 0x0)
(br 143
(pk 9 32 0x9a37ca6b13c956484caff3838f01e570581bf77f018d0a63f8f463d41b89062954aa226d138f62b0d32a8817ee7b81905f68694416de39487a6b5f55ea07a4d91a2508ffdaf7bb763d4f9f06d7426ffe894dc6f1e1a270c8beaf90e62b9f5314d25c4e5a789f53f733695ba489226c5ffb95c6fb10fa9bcae21faf3ece8e27a95c8887cf819b46e7d8e33172a4ac6ec27d1cfff3683c32f523d26734dc8f4ec5a28ae8dd3a8d4cfacc7fe460f99dfb75b0f22f1e0795247ef9160a7c131fffcaf0599d45d6df7ec8cca8354346d530d47a0b0289b71169bc89b12b93faf3d4a1e637a4e998462113fee49d3b06e1dc3b7daba283751145e8a35f6e85de0bac7fee723e744d2e068a7e4eb9d059467f523dff9ffb39199b2a5bae532abaf507dd62d73bf66f1fe98160fb7)
(pk 8 38 0x15b5b5f6f86e27b7440582b0d8b2665dc17da4dfd4b72d3d0eab24f9574983699ecfb34cee1effe3ee7dca2bcddbfab2be97257317135ec6031c406af5f226fadcfcd5a6ea6412109b69e98c7ebe4cca2121fff481d8b4d7aa564ef2a98fffa4895c573f07c60cc76d5418871014c84d3a5118667b7164e3b1277949cf5e298daf938c9012f49c1fdb98d7cb7c06f4ec6d06b7729bfea72feda025717fd6bfe558222995f23f6983c554ea986c8ac9fe3389e8ec8c604cead08c66f24ae7d6bc69ca923b0ed0ff7)))))))))
(br 97
(br 135
(br 166
(br 115
(pk 8 25 0xbfac43f18c7eaf71f2296e48328f80271d88549996d7ff754917dcf6ac0555310db5f5e06c295680bac77492cb218fdcf35bff6e82db8af8b8c5debcc0bfd7d64c602b5db09f54405ea0bb7401218d05f78a28d91c26d758a489e4449b73cd62114cac46c35bcffdaf0ce0135dd7ee90035f0cbd17d965b42211aea90c4f1dc586e34fe6d832ffcd644115fec6495679a7fdcffc35b1f70d9524885b5ea990ac52f3c44dad4a627a7c27ea0d2fe84f32bb010cb7c362af53b1afcb08f8678d5add65a7c5e5686fd5ae7a874fcf565ad877543f4766352bcce559eb0102ab869e637c2ed11d995a540bea537b)
(br 119
(pk 5 17 0x3a8ffb91658e5b3899d7f71c9248c9b75e531cb33dd245595221a423f)
(br 113
(pk 8 27 0x1322537fe5dcc48f8b3cdaf1d905c649ad69b86908d42614b19f23598dc642aaffdafe78fa5b44a6e8b4c994d68e5888a14a67dac8ce26f63e98eb423c0a6a191e364d4572718268b605150cb163d7cc5da82684c5eb7dc5793215be4762b0ebd515679f8fa33995153427622950962866b04fd5be6f2d9ccf85b22530d8ec15ee6f217138c57a1ab4853723e5759e9abfe1acbfe9b3dfd4909ef62798ed19ee426f554d59f1459eaf9adcfe3712281519be7c5da34d2b6be6b051db38c5dcef9812bcfcac9590af623451ba7)
(br 105
(pk 8 28 0xfabb2137b9e474c82a4b1ebe1a49217106d64bb3b1f80cf57c3aa7043f995382b9f9666720d5d86e193e999a52415a93e67571591fbd58e1dad5b15c14e4010dcd4767d6fb2c34cd266867632d99663ad02b510b8a563b8fcae66df7a388d996861171ece3b3cccd24ab2186c15bb95cdb0cb7ce5180bea7ad79a93733c5c863fb73d4cb670c9591a9a716e935195c15afb1)
(pk 9 31 0xa33d5f09a499ce96b02d6adc650e63f5d43a18ed6455602918f65b17379e255afa2caa86218e8873235a38ce8ccb5b0875a444335d6455ad2f8af4788a29fa10b65017a9080dfd1e6763ab509e67d13c371ddc692f45f9caa9d8197fe82e95aedcf2ba157c763bb8d2437930bf8f0556576213f718398ff86e190db3f7004c62bf146bd0d3b69f312e79f596113f0d9ec61a6e633d5fec567bd534a645479953e2954cfa71551f55c155a35f969f45864af0e91a117ee465f5109d8b1cb1a4dcde6b17d814595ee30e82b1821467d5d880e587647592b67c877263b877b124f61994d66bc9e411ac732fd4658cf32ec54c53478e87d6be3f8c603af636714c47c63658ef9e20bb4f5911857aa2a64d2575539b4d3ca7c82f578bb869579528a894f9b3c71e2e2638c126575450e8d02b18d6ca441018f6bc76931a43763b015fcf476ad36ce5268e4b5)))))
(br 156
(pk 9 30 0xaf844a3f062c833e70a6ebb15ea615fb4edae7237a3fdc78e137b3187c4cc2876d77bad8c2de54234e8bb45d59e9a9fcf4cd85e0f99aed4ee3356bab5840fb01725b6aedcc09bca507c8f8b42c5320e11553a4c453486ca15e763cb365f85ee79943aa9c144cf5799b1dd0aedcd7cd02a7f18e6b18a5c3e6baed356c4302b1bd8f30b1970354670885eb0f669bf7c0d6d63004e4d587aa9b6219d8c6723b21b78de0a66f6294f4a93380293378ecdacce576163597369f8a6cce1f1ad381477ee1fa285e8f0d2a5b30eb8474dc26f758fd2fbe1d8247768b0dbffe1d9bc8eb9a4b172195e0935dec979a45cdb29bad545a99460499b08ef8ec57a9b8987adcb61a66d3fa3d26bb1d8762d53759c8af222a613f1e45a14430ee5bc616f098c16a89384cd813b53fb449ac68f5da4ce476336d5316d3468d48bac2257c466c44a62a3f07323d277f7fe35eb42e1f8cf0bd9245ae261dff5)
(br 161
(pk 8 30 0xab7ca98d767904e542a5c675604cda2c778e2afd4b66541335fc836e1dbd20a120e5907698e12231532a9cf5c6bfa9876667b84aac247ae0cf09f609cb691dd6e1ab2460a53328abd5ec7b95e76f17b6df568891916b66f086545a2be5f1c13b710fd473abe088c6bf13786e4757efe4b90ecf3d11f694c462075c3b53e58d7f392ede6368adde2f522c8b69cfbee7e1ffc5b658f354deb13dc5)
(pk 9 34 0x3ff31c532c59d26ad6a270531bff216ecf98e0b5cd188d6ac56789bfff198ecedf13c637916b4a8b2c72c5f11ed6485d4322c744c529a8bf54e48e358d7eeab0482eb4599a3d2e5321c8f5f27c2b375c53557590d5ae305114d17c54682f650f7652191d55cc32bc8cf2d8bffe2a0931b7d8c4fff8653199d9bd12438753708cc74cd38c2cabaf70cad2f9bc8f09ff9503a55522347ca38ca2b621133f7194776147ca08b21333bdd7fd70894e49853e8627caafe67597b22914de4525ae6a2e8edd61d4caa81263b9e8902c2fddffe05cd378985664013454ce18c82bc397137ffeb32ea82671bdc882dd693565256a52e58a98056d60aaa70c64bfeb98e1f2fc12a514a768cffd24deeb238ef7cab3e2304043b54014cb1d0bd1ef5609543b7bb4cb1a2be6f42da09c500434972a66cf19f6f97fffdbb1e789ea0b9bdcf15004235a992994a559f32c68f4ed129a97c2e21e75d626b0ca6eb711550527d9b318cd34854cd74d6713faeffc9e090294a346a9ae21acfc9176e5556cd711df249d93515af3cb5ccaaa3b7fe72543b5547d59abf5))))
(br 133
(br 143
(pk 7 25 0x1288ca6ccda7cf29db3d21a68a7df547bb5be178ecc663930eb5e2773d7f0521dff895a5333ff573d453bc43af46108e831ad5f037b61b82b7d626db7477ef3a35f3221c851bdd15a88edcdf108e9f8840689056b554513c6b717fe3b337215d0adfac42ab)
(br 151
(pk 8 32 0x741863889546234d554c98d2e0684068e7d11dfd5efef73c98dc32173c32736fd4ca4c8e5890ab8846cf7e33dc6e21713d955e9ef3eba8867bd14dcfad611363e55563d57d98093189d5da2be40a014e62fa49f576ad59e0048c54ce275d5095552d786e07de2b9c53eaf9e9562ad23b06e42239358b44c69715532484442aeac4f4ce3a3771b669f10f79c40cd2dd9315d7)
(pk 9 30 0x8411466a0bcd59ca6aab76e8ab4a4711f8d24a99d2edaf298aac4427716a4b8c6c38c8952579d493eadf4c42ab01d9d221ff46b77249b1d6e0dcad7f73f446f913f3d8320d9ffceb909ac447af216eacf6610cecf8d3993f45457964fc3bc588f158775010fe7b5b98e67c693ee09846be46c46d684a910eea696eae0bd8c475f10e8861938bb7279b4a1d4fb4426093499cc67b3349dadf58b5e358559ccee398fb41bfd076a8e49e23abfff8e2afc51c63a1b5fd1f2ffcaf57e732a4719aca6c1d579d15db6420f93be2aa4e89825188d268b341306e2facffdd624c7f48c43a970de2d29943a828a2c899e53a9a7e446bc7426c0484af2a489e60089c7f3ab7455fccdfa09759c6469f559eccebb431ca4cec17b7c7e1b62b3895a8d67ac7bc759168c7c7e695523a693a8dbac56d7eb88c1b571fbf58ee315fdc6bb13d95061e46d377bb1cce9f38f4c3f239d388abd)))
(br 125
(br 141
(br 114
(pk 7 28 0x21cf56b174262029721cbf10ebacd9d230bc6b431ac6b9f4e84c972d05145672c932760bb59cd996f5143fe1f22d11dbb48f46727dc72dca0a35db8d7a024fced8b4c319cbae58fe3390cf55e4499c6dff93a5fc717b966b0da2caf0499a68d06950286f563f1fab75da76e7c261b0fe57bff4d1510f047ed5f3996f5eb)
(br 95
(pk 5 16 0x676581b45620909a321bac991b6f9bd7f59e7a6b)
(br 118
(pk 7 24 0x1bffb95ce09daf688776739e739a493a9b266d7d59f9603274a6c6a324c5dc0e6e033584bac7e131da9b84dbbafe7de77aa289ec4061a3fd11b4271a933afd4f83e562eb7a3467d0483ffa48b27dd58d6060cbe9d88de21921a4d24ce7d3d13928129b953ff15129e8b562ba90ed864760f9499f53bc61b)
(br 75
(pk 5 23 0x1972bfd033b2bb8dce25550ec6d25cae79c5ab04b5eb15b8b5d69f7fed1)
(pk 9 32 0x4c49fcbfee853cd620906f01003c63454cdd6e04ed27f1d87c8a92aba8a9eb036e36d07a233837384d549d9a1944afe141f2ba86c0582eb12bc82ea91a2a50dd6d12eab12a2730d6021371835bafe93ff815d2b14d5ba7dff83e0b15d58d586c4a7983e5625dc5487688fc87373eab837b94691825ab7ea6e9f7fe256727ec56f76050b7d5850d139f5b55f9e2301b3b010cb45ceeb4d58a640939e7f22e3b588d276dd3e33dde58eb339522b8eb5dc286dce2e85efd4c8fcded158a6b6c982171a254dc0cd5a38321f214af37a6426d773ea69abba9ffe59ff849ce4e0ea339e7c13eb2733f0186f6800abdbac59819e760ba5960f92304b684d2b5b998f3ce0dcc9b0e691536ea034d251539cfdd616b40eeedbae36ad26cb674adce9f5d43b79ac5af7ea6e92b768b9e257feadb3c2a5961776715a34aee92a41939dd48e2524aebab2ff371511d3656330f92ff6221f58e39cc1b6732146adcf0a7d4ea64876eb3c6e031f469c48dab5db58b443756a7d26fff7c1b068aafec0526cb6713c8d2b0359dbe2790c8e992bc8d80ceb5e929b999bf35faffc4a9f75ac5a27edbbd)))))
(br 105
(pk 8 29 0x9d0eb53b1a8a197e80e5d67b5e42e79ac128c37164d781dbd786d398346ed12366e7ac4289f37606ae4eda7cc98a73707f0351a7323ce80daf9189379c574de5c932ceb88c32d206ce86cae9334bf412c645414d5d41b9d7e865af05e46e70a1011d22b4b9e42866ee0e9351b77536e7836462231fc0bf9c6732ddc3a47549d43cb37c1d1bf5167c9ab435ea06e206f5edc990369d1a1fcaf45c121bff35bf53e5351534db5e9b83a8ad7a6edddfa8cd26323bd08c07af66b3d26e7aea7a193f)
(br 99
(pk 9 33 0xd70c3713596c1ddf1efb629664ffd5ee9b13d768b5d43b98ca60919ddb7e7d6214bbee2d7b17219bc26aae7952f11533266197a27a7d16e9b4baea098e9ffdd8a609098cf7ec5ae8c5be541077d42bca85d4ce3999bbc524f2c2ea1b61a68af43a5c7acae9b037a985bec7268532bd4a66bca031f068b3972fdb0aa2b2cca6f05164995b74dbdb21c8acc0c99e57a898c6c63e24d9536ffb618cb2e8a43bd4be0beddc937a2b164397fd95ead6395adc6df1d8ca871955c89d428f72c540c0ca56399bcaf56596f40f09968bf6c7a6759e3b15616587c98e3f9ae658a33b0fa8e81863a0b39b2c871eb595c862bb505f145d26431f2daa4460ae565b777a8ce3adf49b5eea0745e2f931f6c35ff063ee9b61053897e5d5be32b08eabc0b3f82f2ea655ff063ed777fe9feed8414cc75219c77db0beb68a7ae581c19d0551e944332a4dbbb0b8d622a1d4de711bd4a921c167a08fa11db4a7360a07bb863e0faa8b4d4a5589ae52c541116ce4ec5033a6d985f337285218cf7c65f52764c8bc089d8936dc554665a44a2dbc99464987c8a8b33858e9eaf21ea2c14b6071532bfedf2a43ad7eb0f64fff2287f758add465e71b)
(br 87
(pk 8 28 0x6ed6f3f0b1ac4cedf3cd9b7ccee74dc61ac424dd1b036c6c77fe764ed836df5547d58d5b346004643b23098fcc6c56df59f260fd9be8d59291c9357766af5cc36e6adce8b231f864c2e7636a19d8e4ad23304e772cad31bd18ccc0a16c73ee885d8edead7f5b825a29d62b7284d247e3b09d8c1844da39f95029ab5cd5cf84c7e7a06630cb455acb389a457acc23b10eec417277fe9f5db184a0139f8ace969198e9521ad1f74abca6134874a9190fc36e7d719953960ddb87629d58de89d196ba335c3f13eb0a9aa650ec6c633c82fff2ea4a6bf38f5c7561ab7b158effcaa13c4473e0936c326f4cb1c4f06eab7d358b83687728370426e735fff3e98e134fbff0da0b9dc41b6ac29a467965d999b6e33e82b7456749d3306451d82ab5753f5b)
(pk 8 29 0x71a735029beb895963b339c5258adba9759e6912faedd3d5d5543ac56b3ceb3dcb0ef563f42631afcbad0486366cbb116df4663f1bc99af23062a0dc4dcb930ac210e586c3b8596dd238be9958909544add2739c21e55886c4baf9739c24aa272756e148e091293a0b2e8c09190654c973b0771cd599849d350be0d99c527d41b3363248fc4ee739c94ab3b66ae322d8c2554f3cd784f5a540c7c2aa1c23a257a1b8144ad232aa9e8a6d2471f86ebaa68ba3b639a85e6393074363feb11b9d750dd25267fe148fab6b)))))
(br 119
(br 161
(pk 7 18 0x16c0f9d32759e99112feadcde579fa36c79906f6a5cc7af89d479a15e6b1c204944f0e9bc27ce23ef8933b32d357d99ffab9b6dda229b04f9e82e5786d08d5ba4daf93cbaa6fee063d99cfe6d8a2b9512855ee110b9facb76170ca62a5b04eaa3)
(br 98
(pk 8 27 0xcab89cc33d156ee49daac731dc4bb5b2ea9ba4d9cc057559e67450d96d5c990bc8c676ed389e613299f576e774dafed789c0d2e192acf7ba6db1273eb4fe58fb8e5bbc62de1119baaee7339f57f13952237b11b9fdc9dc72cf71e99eedddd6ffc55c59184cce54b4d7f3ece60e38e67036be74367b23da2774cf61bc24472018d913d9194d3fab1e4473a9f4dc26bfb099b29b9e7d139292699026ae8c8ed339b3cdcf2ac3b6d7bd)
(br 188
(pk 8 34 0x9f722bf396f9d3f95c5366eb11198c87727976bf6bcd4586b75fde27fe538a17aaa339f09179e0f82f4f8aee77c47371167d9b26b7915c672e238c10ceaec5295e29a992ae3b8cdeffd3ebb63bb8638ef88535ffa311a9bd2cf2bb9c7ef3a2a32999aa9e7dc0b61389156d12e1832ce46455308e62228978a944734776f8d8e746da66264984cccded5ba4325b0d9399c6cd37bb7b833af35fa238b5ee4d114d99cd5068e46de4aa44948906dbf04770b2cdaedc307d7f19b7feb6279044cc25d16dc4476e65d3)
(br 197
(br 80
(pk 7 29 0x699b94623193ff575d58e073e74ca6e6a7feca45f59beaf08dce881bfd66c72f22766279b13cc23660d07af276fe07786ffc89ffb38e436ffd3e549d336e70d9405d66fffe2a6770d765d9dc8d626a39d15fdc4997fe4717f6657a34fe7115353cf08e73ad1bff72b1613503b71af4ff85fba639334eb5efa53)
(pk 9 27 0x8400939c427ffca07cdafe5bb38365b8ab19d26d9e59e4a7d11bdb44153c9943f956a05e6e748940940a4c4b5f66c79d58999d4f8197ca3153d9f469ffa7c4f416388d9c1b7126f9b09c45ecfbbe26e3407b5a2dd530e232674ed89e008ffb1d7f7494c473a0d9bb4c4a9f9fc324663cdc8e7d156e9378b3a0ccad7f11db98e4a4dc9bed5b36e021bf8f3762b5daac93d131c4b75068de5b12afe8e8116e8ec4bb2bf377fee799b426ea6f3f8be4d3473a7b4561ee189e447226b54f80211ebee44edd32ceb45a67ffce39d588c4e5489b4dc546c5bb706ccda1573b89a2bcea329865144aa05ba6feadaf3367959ecc1935fb4d78d281d135e844f1ee099c460d6bf9c9466bf8655c7b224ec51df0826e0d186cfff09c77d8e8a252dfc439d8643111e1e85620e9157d3584c2cc1a545bbabdb5519d173211617b06eeadc2a2393479d0cc653ae57fe470764d6eda721b75bc937175d67913c19c3a630b759b6865a2c738a9fa9))
(pk 8 20 0x1ef5646d786864e20d9184fd588f7d75759812331c6a75c5c99c669dc269898ffc36716fb1d3a9fd62b61312953ccae8ab2e86b76e65ab411c8d5fc49cee39cfc24e92910d1ace7473a6990359e13c8357f63ab8cfff3ccd331d5dff9531dffa7c4a8ba26fa7d148e2a2537dceac4ddfeb16c369d6999cf319ebd9b0891b7d3effdd625131184f9c75b33ff72d5ac6df1731ccc73be12957d31753)))))
(br 115
(br 153
(br 166
(pk 8 30 0x378bb2d34da81dab16c7cf36e8ee5294c664e3b098362784cf35894e48f679b2d62534176718665cfe471b6b5960064a24ade79d33f89edd0991d62143309fb51f3f1bcca27a682d40a49379e4702b38f7ea558cec5332e2b415629ff5ebf028013f36dbaea92cb7a053a598656c191da6ba6c0139b7fef50d9565471851fa5cffd9ab9b40e85ef72c17c3132cf7af06717196f6c477117be2799534772db75c6bf8ed05cbf29540cb9962642bf5150d8d2b2d7a5d08e36ed89082afe6ada558de366ebde4832dd262def60dbdd4cba973de658b69560abf8ab3dc9278691)
(pk 8 27 0x37de26fc49354ac3d8107c8efd329bfc33366729addec7659e1b6c3f171dc0929c9f10d3d5c68b95b0c482533d4fed7a188982ca71876d5cd7bef95a9a446c92c3cf5be0db306d4ab72d17f6f71f0b45e7e1eadef65b2780a537b6ac4f0b1b5bc7e65337189e5b3d4d1d89962546f972305a0b66537e82476130b486dadb490a999f87967ce378bae7098fd4a62ece1ffb8427e44661a23ba08d6adc8412663b61e336dbdca602bd2a360ddf6efb8cdb3c9089de23b2396ce51acc5444ce5f83e932e09828886940edf524bc485a57388a09941f3389e2d5652ee5d59340d37b8dcda1897e5299c4e37f38248e05fa94d6ac23b37a93be0d530682dfcf1b70987e55efff11636936ac8ec8cbf4494a7a9a0b239ee269771))
(br 105
(br 77
(pk 6 23 0x32f68f86cde12e52ea675b1f298c311cd73c1bd126e07ea27a7eb41b8a03359edea4394c4f41722dd3cd62af9ceb6cb)
(pk 9 29 0x1ce4c53a6b74a7c924f6e9cf5f29bd93ae75bb744f0b2766bd4435b8a6326efacc93ab7008e7927fcaf88febdea6b21a29a9149ee52fdce22537893a1609d284f49d10019d29b5e096e92be7270e976c7bffcae6a2ab523bff694b77b6fa7d14ad1fcac0be7af802234fabe8a119d23a6433cae89b9f206c276e2d06eaa0a7dffa240abf6fb9c0f96b0d9b86b9d271d373a4e939ffe79324c9f954c657ab28b18d168f3a4cab835566775e5737a32a99c861b1d0d7a2755f1b5b0d6f72caa680a39a8173f3d5891bc5149f6fce91cdcdcdc9d6fd64553f58b1a9065cf34e72b3bef174ea1fb587e9f2d12ee0ca39f4d83f6fa7e6e4b84c405379d5a6352dde2c004ffd44f9194e6d11bd78fff9f7435ce92eaadf7a84cfc7fca5059e6f10c8809ee5883ce2775e1b2ade2e9b45ef8013dcb098d2c5baa67a94c162027a1ff3b74367ae04d2c51577c4f280a7c268cb1d7d7c12cc9266ba90ed874738046195e9db78a286c67ba568eebc275353b61db1ff6b00a334a44ab274683ac6426f88d998de21b2d8ffe89254c4aeb42400a39af0059762319ba01502d123868256305cf32b830120636aacb71))
(br 99
(pk 9 25 0x10482dee78f51b5b1e8bc833416132bc4f4f8f5c69b91595e564a95b731edff111e8a8bc656636c2f503ca567d49bcb865adcb0f6b4bf3a15ed01195ea5e745dc2f849558c2621c5f09de89de56884c130ad05c4436ab39441bfb29eeee27594cce9d5ac219d049c562438bf669f318f89e58712705a98f4ec1dbd2a4a15eddd349a579506d0c43250aa6e8717716bd4b8c5daf4bafe7373a8e622e9b17c361553330321ec4ffc24437195e2d92a681a5cec2e846748626631f1282ece894f42d9f3bba6e44b8c862d0fe13295ff90eb11755e58a9a6812cf957dd42f9d86f943b295cf3d9759d034593e33cea2c4e2a307aa505e97833a23f11e35ad41b536ac825a0494caf07d97ca23e53aa0182c6d0e4e8df164f35e6679b444e09298be2d21c1f030b46f7c2a356643fa8c62519cb55628060b68b8c365f23be0b4b8be6da0bc48716a288894194e8d8679daa556307c07c8c1706fd413cf1973a4eb3b7c4c1784d3fa5c86e7877df129e62f89dab3182f331b688cd4c12226fb120b82f7a33858be666ff2cf88c8236df034eb2d2e9f711d06426aa4313ca6df45a69edff80c1656a6485ffa697c09668f9299aac608cc36b63b15e7)
(br 87
(pk 9 26 0xcd94e3250ff15a6e71550d8011e9286c1b3f2a06e399096d2ebe4ec1ff250495af53e9731c915ee7b56e34fb7426636fac44455a4d5830761f805c6aff48a8675f1513c4abe4d2799cd8ed5e0affe8ab73338a744b8b89d115f22aaf4d098ece6d149d242ba2215ba5ffb958bceadc1666c56196eb568a2bcabd95f1fbf5c6b145a28c6661912ac476719fd8adab80b83f27a81721c76275b9986c4a00b56f45b854d1d87c19abc0127588ffba47762b34a2d24c619688ab78120c190958c1b20bdd4ed14e2dd17fab25dbace57c89a50a38289ce325354ddab2a79b449ddf048b4864eb7c6dca921d826a8aa369d6ac4fff8263b420da4910ecfc15254997032744416b703378fdd2f66ac7e1db668caf82c5692f4b8dbe0646dd19ffe030f705bcfc31bd9c48e68cc9e4dcf6673ed5856dbbdc91731fbc99b3523a08190845eccc6c433b0fca8d57fb1e7)
(br 91
(pk 6 22 0x9fd3e4588e747ed109864b6052791d527f8b35fbe6f1bc6c9d82713f67c74657b96d1c1b1ffebe74a6009bcab5836af0ef5663)
(br 75
(pk 9 23 0x3322c890c1cc3a90040618f9cf9717c09eee871f84a3d9121d1c1da3cdcba8890b94a51fd695f9a12ad975239695614cb6a8d45af13d950875e2f956aa2fd0f3e1137fdcb6e7adc7672d53c82c2646211c7ee5bebd6261a2473cc30a9fc1b5372ce882446c5a43b02ca215b24f3ce7cdc7ee5276c44226719fa075a1406de4a7a8a636896f94a3b05a5c8c3592f79d713dc2247e4ae5adbf90edf4dcd4a64f01804218fc5bee1b13c14a8e22d92a24c66adf9f10864a50589d247e12853f67d3fa08a5213cdba97029fce9bae221a9b7c0b624fe716f96d63139609e8f865d26a531d87ee5df37c2c5a3d6744cd7a31cb3adf2eab653aa1fa1c82de4e85bea364fed7bf487dd35f3ecc7409ffe2d294db41761edd378de4a0cfa42693a8ee6f0498e08fea8435a5f30f4673e49efc670cffc2c6c0fc866a47e941771b337a4bd8ccffcfcf6e1b4466a633df0941967af31cb847be793b13ecec465bddbe3b16d50db8d6266b64f95e7)
(pk 8 24 0xcd1eac2f34b544e1331bd4d22f8aa4954648c361d95f57ff78875142fcfa8111937aa4a63157ab7428257fefd061315223d9184dcaf10d869ad33aa222af5450f905fad4209d8836e20c837ceb76f96ef6ffdea631109d9f3c2210d96695e4479ea9edcab16f884761d712a91a25be1d9f457afb88564a0d858567ccd84786894b94adf05494135bd5463b2fe9709b32b58deb3215219d)))))))
(br 120
(pk 7 31 0xa507d3fa7cb8821d8a30ca7f45ce956df35bacd6be576548eee790d333a7d1645a09379c5142dffe3c5889b48e3ab551c4c6e36adcf5d8ee43470d80dec8a8f38d688f8b4d0490dd625234fe7b6f86dcf5dbd514fc04c7868fdee14a8e3045f496d)
(br 189
(pk 4 13 0xd59ad344f3d1dc36df7fe13318fd3243)
(br 113
(br 161
(pk 5 15 0x135e20dd657abb1c367b58a37aa2a7432baa65a61d053d)
(br 153
(pk 5 14 0x6ae32bceb9d49ade579c5ee0974bf485a269)
(br 141
(pk 8 21 0x173051a8560974b9d512e7035e95d623fe4eac6652e3b26f7c8179c949ab10606d4c137af71dc15af5b9f7443d2192b56178b5d61d4bb9ca6066b4215ef46b07ff8121356a7432570e8943b6ac2fe8d64dd5d25256f4aed5a5dffb48ffc8dc6d5cd3e963a22bbd4ddee711ce139f4e8641f257fd0685349740a0971a398edced58f7ff0ebf5d2696a349ab6ee6956494ae0d9dadcb106b125027563b550e9bc36674d59e4357d312b9e47ab75f2b10aa54e876b179b04b8d3707ca53779fc2ee3b6c30eec7c8416cfe0d9d9866ef5d6ac130636296258ead5927c94576aeea97359087b146c7bff9fac64bba4d2632bbf5eedf9d22c36ac95d2d6ee2e8cd8ef56970a87)
(pk 8 28 0xbf6f826b6798879d5c420d165d44a6ef3a235f8f428244f3cbd415eeaf7ff0dde76641f7aa5d35ffaffb3871e752886b10981f465f8ea582b6bcde216be757fe65ea296ba2ea4b352e73c5cfb7c6ee6bcc6ae90b7d3b75997aa5d3fe31f2641aa95af21cbf05990cf4584ab67191e0177ad2b9c4c9282dbb73dc5be9d0cd89759fcbb97578a642091d82b8fa6c685a5d5ef581e89eee8c32068b8a0318599264b48634266eeb9f5a2bd74db9ce2093481d50aff381abfb81a12a1576fbacd20983556ac1556388a5d5952af95c1b555a692adce58836b39))))
(pk 8 29 0x3b634b836be17633c69c53e1189cd9697fe939e26b1108ef6886b47fd2b356cc3b0926e371f89d25c64cdb8cd5dee132cd4d5f164de711dbdde2f5394d3d276c3b569c4afc94acdf27da7fecc1b6780d93677b80f9afc7a103521a27bd9d1059e29be6f95dbaaab9d45f5f2f5ce6d1fc433e29a4c54604d0f58a6677a94a6f1a7d9d73ccce6dee2ed9c7666931e33b1b5e72eb0557dcfa64eb9f8c331ba75ea8a9a6f05759f857cbabd32afece07c84fff4b9cbd45f0a3deb39d76cedc67738693a8c7b1e177278cfff04fad81695147edf570ce75c6b717c67141cd7f3e89d24de717bb5e5705b1cb108cef57b9ca75af5b8293ba65b918ec6467b1cb6f93ad3533d86da457e6e9f3d85ae20975bf4374971adcae57da5eed6c7)))))))))
(br 92
(br 166
(br 115
(br 105
(br 96
(br 199
(pk 7 16 0xa5c97b5a3e1b179eb3486b1218bc7e9a0ccb84eb4b9ced898d8e5a7c2cbff70c269f49e925ee5543f0bd59659ae01395d4fec002f6aca76c9f7a4300396afb9faee9d48f724c0a5dfb39557ff752bf000ddb74a2b3d56bff71f1ad96321b552fce70f)
(pk 9 26 0x92449bff64c6c5cf450f51513bb924266f3f6f6594562561cf9bb91cde0c94dd89ebff23ef36ba92c43e49facbc861ee6d553ee7a753d26dafc2782cb0f974901fbbcbc6b5902ac5e6eea4c5de92e8d3fbe0d6f2b14581e57b9e45e5e02b050c817a5cd4272f92aa7e4506857aa18970eb7cd4f70f7edcf13e5835bdcbcb1f4edbf6ba94fabe7ffcf05722aa289f2fd22757dcf550c9f8b0d76d3b6b4d91ab202b58a7cba94f85bcd832aee4f898326ae7a25ffefb2cb143d77248e94537831456191acbb76207bd51563e0ca19fb9f256939fb2b53e53416ffdcaaaa6cfda1bcd96213d153563efd859431ef878112e16b3abd504595521a2c9b0fc9f5dc0cffe57844ffea6d542ca1b975dc43165ebd5277cdf9f2f97fe8a9d4aea434db1b0c7ee6c2c939623f6d8d7575dd3e92bf01edf05f3c4493f2ce97ec32140226362dfa256ee790c97cedb024bb9e89fd8b0c6f9f25faee7ed2f723cd81e8a6f7fec05752e57e27f131739b4e6b9a4ea8a2eeac9d363d47323b9bc3dae3d1a431b))
(br 91
(pk 8 23 0x179860bba2020a8bdfb322bf757226bff65856323e448d83be0230caeecb0d0cf0d49ff915a24c6d3008f2f30c8cb2ee85be39319e67fe84010b22802f16e864ffcc32b86d0c2ad378a6e36f2dbe7fee416630ee73614f322b2f9425f265a1bb621196b10f3c2a9cc864e6e4c6358d1afd619e635cf92b28f8e68170ee1a13cb2bb93745699a8c802df2786327a24f2aa430ef3e2acb03520126626dcf3ce56234c91f13c6b186ba82d3227b74f26a47c475b5910ec5e221a1b70015f9cffd90add39ac49a1cd9e4f3d32784d2f1785dea97563002272109ac72c5530da91ce29bfdf0bab1579f80b136ffda613bca24e6cf362ee79372c6335b91cce61a0e61159dedccb45698686ce4c68681)
(br 106
(pk 8 22 0x2b8be0cfd774f9372d55ea0ea7326e01ba817b5736f36075abff23a6ec6318d8ad5fbdc36f50ed8732251912846affc9b5f6177afec4df7de60d801ffcaffa748536e6c7e7ee045f9efff21ce6538048bdf0028c53639b5f9e7a64ca690f2cfd0b312840050fecc0b9e9ce7c89b39b2ad623bc4859655fdb4cd87be0f079c0aaafd3e8b0be798c3fdc501e151640f1757e1cdefffea05cadd15decf34ed801c04df31a0a4daa91737aea4aefd57d3b661939f9b0c331fec6ece6362bc50647325f7c3f3cb5dda6df234fa2c4d3f2ee1fe2e5537a0b7d3f2485acffc6d14d40fd7)
(pk 9 25 0x35877e795a57e93ff3789e4c89ece32f76e5fb7c1541cff5aef5af6ffc896fe21ac8b18f56b19e19dd36e2bb58e66e8506ad3e973c6b3b865eb5a49e53cc6c3f5ba2dca09caf5c6b1a19d52531b13011314fd6b017b270460b05f16a702f4cbf7ad69e6365774227d1584ebf13255536773f11f6ee2e5697cb75013ccdd4495a44f31e6a02bb62ff0cd771677c3f7927304c9c3bdba18ade93cdae325cd7ca7359e7369b877798beb73cf881dfff03e66e079cdacf3c5b64dfd5acb7f4eaba9273e935c649cc88d65f3740fb13cc1ce482f17559154c5aeed86221fdea7981e8a3435ac49f2c2e62fc5caee4df2c7e87dc157f6df0cf1396e7747337429c39db28089cf2d6f54561e1db2badd7cbf53b7d26bbf3eb4dfba90d31944f317d2b7b58804237feb3dfaba96bbbd9bbd257b4a8a19e7ecfd3b61a9bac43a2f84faf83))))
(br 123
(br 125
(pk 7 19 0x36c8e275d5d20ea7d7f63d3f0405e986002db958cd277c0c4a6e95c8ac5f3ff7a92d61e996aa2d9c72fa8d8f4253f3292b6a690d036279ef55d40c3a1b6306c7eb3d376e9acafa661e6da490acf395ab74fd47338352d35d45f1a9b75b2e3cc7a4a603cf0d28b74d2456190d95)
(pk 9 25 0x7a7ec3abab4dcbd5ca35b955f1dd7fd7c9ed6ba6ca7dfc9ce560dd8975c04d33491c894fe79bf69bf6434b9e926be7b66394269db84ecb035324920de509e20363ea44afcf53b8fce52fea91c921cc7a9de732abd8377e69bd4ffd1cc327e7ec90d2204cfd0827e51f91f12b74e7b588089eb17a238fc6b1dc87d43bc978b4c0c6dc422713ccc35628b0310dbc42fcc36db7c45d213430848e9cdac36df07373ee09884260a89b990d288277f5f23d93c7bdd18c227f16098e8651b24e90c8fd988e6474c2bbb32babe95b75d23b84c7e23620fe5edc134582ca2e6f4cb77dd5ff50d837e39f4dbf6f70e9f86dc8bf30fbe4ae3bb2cfda64a25f605145762ecb958c65dcbe5c8fcbe62c5f8fcce466f6ea658106a41cc5de6a45fe9adc3af40a0d7b5bbd5eedf276c4041cce7c94dd3e4e79faea47bbaccdf573dec4e78df2b50fe9eb1602dd550cbd59eaf815a8d60a6a09d531589e60e6ffcee3d44cac358e72e1b02928e7a6c3fe7b173c4148886d22b913679aa95dcf62e2537bd0eed52eb17fe4e602b10fc9d8b9bc4add348987f6e3d1a09e9eb10894fb13b864b7aa58b529e26727986fb95))
(br 135
(pk 9 24 0x1cf588745eb117e2e2223d64b10dd8acfcb15fc227e7715e97bffaa22b432c4372c451ad7753c32ffcaf30c6b7a07461b9e6b2bdaee2f7fef1b738c7e22cb10121a1f71aebe008455c5592f36fd9b617ba437005621d44852b5cf02bd631ae85d2cb2bc9bb31e8e9bb7c9d2148ac6600c9195cda2d045f95e28ca36e40e8bc365fa7c8ba2ee09b74e95ffec5f2b88aa82fac8f37509e136326e30f2cdd9a65bd26fae3d7ec47c75266d8642eaa61e9795c4cddcb3f7370cef95791362b71e84c9e1d074cefd99a662ce3d7656a17d240133abeb12fe7ec0b2ce517d43d2fd960090c44b2bff17dea9bb38517eb100598cc6c6600b9155943aae56833ee72af90d083a47cf34cacf0ddbab9abe571775fdea920a446eb90dd8099a73588645f7b9ffa1497a95a44b11d09e1d6b32933e27f4e0d6b2ae6b7a971aeda812184d5f0ca7f067dc7efa55f19d15850d5895)
(br 99
(pk 9 26 0x72905ca6d81b93a56048c165fb5dd9888cec48473d98669e4593c773945f93c65ba83acd73234132f4c32f42fe4afe42191dc3a498b4124e5cc8ca328db184ff27f66651303a67af623ee7bff2fc4f1eb1924eed7719e5b944467622606794b3c6b19ee7a739930ff6186ca7884f4c3a73e0ddb1cddd484f15df9e323b8992799dec07cf97f43044cffedbe1b33c5aea259fe489bd89e6e7867af9270647be54509bffaa1ac251dd15867c93cdaeeb10c8bf65b17d34737a09ee79edc63dfac92f8b11dde6c2643273d71d3c17f2c8684b13c6491f726e654f9bd14257299a7f170eaaa39eb8491d2027a59e82477c81881d1b6f84f4047aaf42b03acad4651fd3e467cb7fe512fc237a0cb166f552fe4b306a57f4c5320bc745f265661b34acfe50d6ccf359fd36002cabf87f17c1fc759619ad22d8d2ffb6b847d7f13c32f54f79b0021a927f8e649d774d926ea27f1edf3253e47bae6acc0d4899fb97d317f22b567ebde24fecbf09a76ca28a30cc6d772b95e82a7b5c3abf830d65fbc48a4f7a5776b915b0f11144513cc45679de9ee782c43130efc6f36c5c0c0a36254b84f193d95)
(br 153
(pk 8 31 0x2f3d1e9f89ce6d96af9a4373d7dc37139cdd8987ef883379fc13fdabe6903cf427ffe35d39bc364e615982f29f4e6186b186193cd3ffbbff1479e57c6cb1bf83614d244f708bdb9e993f599a45dcf7cb4dcf66a44c9981e79a6feeba9177349eeb80ddbf257f34a9f74ce5fa9ee78df53d9938f645af2e4c874de9fce6dff86d5f2884f4cb74f63a75e35655f39b0da5c29c6d254dd4feba9b729c024bab87e00774cd809e54f4dce9274122b539fb0e61b6bbddc8976b8276b7a1ff4d84c36cc1f29a919fa8c311d5c322bde3cd86e9cf5ee7b9109bd5082211b328cfe4c98649278f7742657ba94fea5d7bd965d50830fd66a4e7951fb5)
(br 159
(pk 8 26 0x374fdcdc7ebfbbd76cd239e2f97905f37ef57dadaee1d0d9093727197bae427d01666e89cbe15d7cadc1cc87bccadd73c618ee2f9a4c68f8640c8dc0ca3ee509aba730044e26fbbfb74d8be1422b748023709a9e272a556a15216b97e2762ecb77a5cd2066ace2490c28648d3e279bd14bf357b029752770dadcd206cb4939b74d8398be6aa7a5ec42737b353f589a5243644d77974febe49d3e6b1fbd777233c3c01377cd84e5f3cdab9ffb19ff98658a3e6729cd46c66d23b9ae322edee9a95c8d3ef37241d12599f8cc6cce63ef2be9bb2cca497b73113d22fdabd9ba7ffcf22352b75)
(pk 8 31 0x1b00c7e3a927b3beedadc01660ea383b4e631dce4325f36217bbd3edf358665658352baaaa5cc63b9c9ef4e0083999c323ae6cdd2f8e41dd75f2b75898c5f7bbd3f70ac895cfff09c7aa5e3a434fadc8e890bfdc15de9731bff420e864a8e78e9ed7c8298d7f4e642270ab9b7fe447b950331afe73679bc46eaf81e3d4dc0dd9b5c84eff36a786dcf08461ee86dcadd624de5c42667b2736ca73b8f644b113909cd9eadc0d5f3487303bef8523e9899dc6f368a008f69c1cdaeb10d9a4f6ef5ba9e06543d0a328e1102bd86c4a217a578655a5f29c15a82af4e483be39b690292acf53d240c0a4e22b706c77e78f7bc92ef37dcb31d57)))))))
(br 119
(br 171
(pk 7 21 0x2a25e35388afe7d0dc4e06491d089dcd4f7353949c158d62417a4cdda4d45d453585d290d0dc0d2a0c074e161a39370b5b8d55c9f7ffc62bc997198fa2f1137793bf05494cc5f24c9bdcf4296adfb6c069301962ccf392bb2bbdf69252fa6198314a9cd31a4225ef)
(br 178
(pk 8 31 0x2492489725b37917749d3aee0bd273203ff6bb6a05cf974d3b99ed12e22e8a27b7dc9bc4099b77daf31f0983bcbb6c57c2f73a81edde5d364ea49aa33b160ac4a2bfb6ecf417d3dea43503caee5626b3312937067a0ece6523964c68aa4e9ba64650d290ce5da8fbb5256fde26fb71715ded96d4f0ea339f4f527556217a89ed877dc45c34773396f8c7ed272e2dcc92ebf036f99caa4e13d88e4958b9e9f4971a517b9521)
(pk 9 25 0xfd9998fbf00fb735ed698f3220724a712a38772a0d62ade45db4a4ae6adf8d48a9d8effc220f5fcdde2999145e1dc6d91495fce49e7e1a15dfd4d523984f7f10cf9779a66ef315e7f539aa6ba4373d030532eaa7afa4bfa924f8c2b6e920d71827975da17781a7f4925181149ad40a7f37cb86a4894844e067d2235498d92671b59cc225595c3af52473d358ab7e066d2908eeebf869e6d089daeebb55f767002b3b9f9a4014f97790bd484c33914b8027de31c600b3aeddebb6345db39e58780242ef535454fa7ace5d9380ac265fcee2ee9fd4e17ba562b7217351fb7f3708b6c3f663dc74f729061dcf129734f1a8db322383dbb80fc5d16f52e308e9fbabe7a4c9c63ad33917c0123b32edc6254200fda1d353d1521f7670c7922f34c3a7e2f86d4f238bbac66e3f644a471e0467255d9c83acd73973dcd617b77238899a649bedaa2ab6add8eced36ee6d874cfbd341b6e43faab62953cccce13f79ded4ef421b588079fa643a6a4423c6150e9f5c6ef45852d540abe6b1fa6b683beda080f4d470dda569cb9247e1dc757fd)))
(br 113
(br 125
(pk 7 35 0x11ad90cf864f306cd4aa91f62e279e28711cfedaf534dbcda6e1bb75fa6923bd41cc236d359abd21c6b6d9f74d93713ad89e21d520b68decadbaf5294c43bf194446da1a210d577a88c180f8d3e2653fa4361acb7b486dc6a143744c9cfa1b90ee30c9a575050d9284b4e3d3f)
(br 161
(pk 8 25 0x141a96d2bcca07307a680f8adf9486b3cca444d5cd96e473cd2b29b3285e9bb0c3935295730214850bdea798399fbb70a56c8b9addd150ba7f1ad32a202b5d38510bba14fbf0a371c8d7ef8e7a9525b457a93cd6e6547a7f350736e8658e1bbe8b4deff8c4729c74186b8f6d4d59e5785e436943293217eda61d4c86e47f182fe98eda5735b751ea71cefcf666c1cc13273e9bcaee0781aeebe0e6f03ee49d9efd2bb7442f4370371bf6c725)
(br 179
(pk 8 19 0x1d2afb74ae9f28b8d16b3c373d77e46251627d460ac0b74f373ce5fb8e110632a68958e09a88758ffbc0cfadc9f07887578940c3b1614516df059e78e37fed6e294614b1c0f239f2149fb07fe88723033c815448bc72d86dbaab15152b0584cfa52f73481e2503638648c39885cb60507a2cca578020699472dc878de8f7454acaf16e7c7b34a4291ae9b28acf2b9188c79bd0506fb9a507a5dfb8e4503e3cfd8f62b76dc720f681419116d3cd18d7ee57add3f8181e25a7)
(pk 9 26 0x3c4d69c46875021ab73cce6db4a78add1a948531253abcfa6efebd51e6e83c78c5a9d67e38d679b1584fd21b8d6e44f1ad4457a70ba29460dc70a2167f3e9ef6e6bba4e69b2df7428857edbeaa2ea6aba078a49bfa58cd36e7853ee578cf8eb7da3928b9e7bdbadbd0a41a02e38a7025f8525b0d6f7a7d15edde6c2998cf9cf5fa6a9d2b174d6b738fb289e991770a702f45fbe8d7baf502e39356cbe4ae5483996d1edd4fe55a38885f3165362053545efe9e0a49d3fb1c3706ea70ab7113eb74941773917ed6afa4c2b17133ee4479a131d6cf71319fd40546ac928ae0f04af4f3390058bbdc84aedfc7886dcfa1fff491061dc7ac5cab73c854f09e38d77e378cda2ef6833e86e2728a64d54f089c95e9a4627a71a8557d1605539f56ee7f196c841b8d1a9ddba2388b33fa81e690d2b9328e659b97cb5232923c8700473fa97aff95efdb4c77216ea64a21cc2ba32d868a494039f2a7c797))))
(br 123
(br 109
(br 124
(pk 7 20 0x4b95b3ee6cfef932bd514cf962672eb27a759239bf365f22fefc1d461f833e937dd3766a4679ccbb56acf55213c9b67a30c7a3d8fa79d3ea47a776e87e5f3949f70755c3f494e63c6f93c9944f3ee5963590bf2e9a929ef1dd18657e518bb391ed)
(pk 9 25 0x1989b0227864ce3189e14df92b11105dfdda174873f0283c3ff72644f2339b5f26732f0f8f10e3a7e81e67574ae650ebdc97cb479e44628e95fa65b5e9bd8d555936f7916cac5cb12affe262fc95ed3a44cdb62b555f29728fe9b4cbca4bc9956493b6749531cdb0d5a17d995cfcd324cf66569af94799852bdcfbf8cd7cb4dba95994ffeab6976619577c5f9bdffb191cc577b8ace93dbf85865793cb08b6a3d559c3f72a4becd0c672cb817688f4bdcc09f939c90647318c43a738e607bf7688f9e49063ed3c6dbd167fec74e5df7b84bfee25ecda7b278268b3f4763c1d7ed9cfd98e4c58fd512fd2aaca0d2a8537a887b09b7c3a5371cc84de5104f31c7358bd4962f8ae7c2f9276cbef42abedd73cbadd975e939d66e59fd3673dd32493f361576efce65d55c65a5f7cfc3ff70fd321d6f995fb1749b7c97c97dbf6ed3c4730a0f7e89bb3491b7212ebb4cbbfc794f222f166f93ccb5369cc5dc3b99a3ce429cbee13d8c1742edd4b324c0bdca6d26c45e6a7f1708b851b11ce2c0d32ce3382efc202a788b93dcf72b9d5e2262edf413cb1f649169343ca6ce4dacdbf13dcade2c5165948c45dc0cdbfb55450991f13dde979fb9932de40644ef653ff5))
(br 125
(pk 7 28 0x257eae96ea76c4a43cce12d6b7ce98f0d83211dc32930a0bb370eb4d750730c9a53576932dabc1d465da4c68d7b4bb749cbbadb3e26a7def3c33064dc95a69abe576936e99c1abe4015da4cbe0e6e902e1e3bb9e7b7f06bcc3d1b679ba7b96927d)
(br 114
(pk 7 25 0x7e73fb378fc8b9e4739647a322eee1472ea99c1b79bdd3e3dcfedc3af49f04ef66899ba3f04fdc365ff6599cf24709a6a62bf6523c3ad3b3c49b18aa6ff73f11f7409fbd69288a5c2b8be9bbdd3e43131a0c6e5efbb9529a7ec1d66c79ef6790d5a5fe29323f21d7c9b8d114bc588b9a4de99f5)
(br 120
(pk 7 30 0x7994f2f92f9f90dfb4ace96b58b74be6b4798e8808fa4bee1b05d3f8f23e76c1816ea9aaf807fb693774cf7930d1e67beeed36acf2c41a9e132ae1e690d31a5c4a27f5376ecf74e6a7f3c8ada09474265f9175d526fdb7e691fc7b2ea6aeda6e7a31a5bb7f)
(br 106
(pk 9 30 0x11ff5bec055afdee9a41860c291abebaa4c075cda4dba7b0392df3e97e498a07927f6a7807d654f21b2c2a6fee7be983d9124ad69b97c85499f419e0f139a76fee0955dbefdadcfa9b8734565abe7e039a4dc63aebe804f227abe25cb09e6e43e4d3e55a4327c1eaa69ee88f458e6df8ba667e45abedde907f1f24dd559ba0c3f27cab3bba56c5fa38362524d7e8c06a63991ce6eba928ab4cdaee1446cb2ddb8aecb1f91dd8926bbd6833ceed6ba9658d74f0d362b7a55c5b8af52dd3cc6bbb3021861a93a7544d8be65cdc0dd279a29395a1cfdde8cb438878879dd3b627ba51e79802e7b764a2b01330557cd3ea3dd6d8b914b7f723ee90f7fe377774b93f55a647079eea6c5b5babcb7fd87b6d645b17fdfa91cbf7fe4b83c8a7f373d52e63df1562bd10f961e5a6637b349cc6c19e6b4edba5e6c774d4730a5d518df4e69f3d4bc4f21a34d553ccf24e6d64523f1101280818f8ab1b1cdb5aa9346b0098621a808518c0ad6f64b8df5ab63d3f01f241ed)
(pk 8 27 0xf0be0c067e25d9ed658ee1ac30989e46a5ffbc487a76f6b18863255931cda3e6a4abe5709fa78741ba47e81e01da6621f24ae69fb9d297bf88ee525dd23d37031ae99b95d96aca4c7e1d34f771dc32559b6650d4917f93491cd8d2526e3f10169a2997dca24fa4d991e0c43dac9f4d0d5f2277ff541319eaa6e1a5fbff450fe681a7f15887956bfbff1566b3c877a5ca93ba27e691c3a9563f4dd5f6e9adbb81e06abb5e9ee3950c1b77499ef96018076a28647737d8cdb24dddf9ef324bb7cda87458c6d3cea036d453ff5))))))
(br 125
(pk 9 34 0x1ca055485c574f07c9977502e99cd871d3d9c10bfbe670db5153679eaf31a13ec70feb3c689a3478153135a4f68d49fd9aed1ee55731d964e0e60c8bf4991f4584c87a3c61f96f321dfac726ed5522ab9a99a7d097f5db8c3a1913c6199c373f93e6ad2f40bd227f6a4d052ac3f99c4c853e0e633dafd21a8136d9e2774a2a88daf363b953fba4166e3f19885ed391c6a6586c657ab2f951e17d9c68a96b07374a9c8e3f5db9eb3cf46e10c3aa7359ee590ee9fb1ac4621a893115657e90dcc7634dd7cb58379db003aeef566152cc67ca34fd8fdeb341a1b91dd282a76eddb087b58cc6a6e3f9fcf50e8fc8e3c3a5ad9ed0a23c565fdeaed6783093c72890f4d5fd0469bf716134137a64a2438748bc71cdb1ccd80afc1dbf4ea0dca95fd6790fe32ebea65f3c366731c3a58fa7f7ad42a71dac69e61860c6bba335b31d5d1eda9bc91342acf496580b8e8c943967c8c3733b68d6f864aee32a50524d23f7d1a51e1bb69acfa2503b7)
(br 104
(pk 5 16 0x4d96fd9ed1ebb0dc2bc783004e4067a4adf1dcb66b330d)
(br 99
(pk 6 29 0x4feb17b87f3362fe584d8bb1d620a974c90c014589fea7ac780d486d0aa40b81330ef240f163ef465b59ba62469f129968e627b8d7f35a7f0dc36c0bcdca067d)
(br 120
(pk 8 35 0x1ee3284f09efd199447162ee6341c72e735fb7a9eaad15e2c26fd8bbb7475aa5c8653a8a811ee0dacf30f705a2d5a1317f7ebb0caffa5cf3c728967fed3505ea370ae0cfc06fbf1dfde48460c943523dfb498133a655623af8f719e9f7e846fc1d43f75fcd2515db9e2fbf63f49abe8ed37e807ea8b7e91af96983991c7e1fb755cab49909e6435026b17d244b1e0fdaa4df4f13787f2ac8e43497ed8e0f01ed)
(br 100
(pk 1 0 0x1bf)
(br 151
(pk 5 19 0xd7eda123e178e83b26471dc866d98d2e921babe55ac43669)
(br 103
(pk 3 6 0x3f7eb5ddb4cecb49)
(br 163
(pk 5 26 0x8f7ed3e00aedea4e6dcc6e32accd4f02e5a490e4c9fa4ccab12db7d8e476986e6b)
(pk 9 32 0x999b91edfaba9ef52cb718fc65bd21e5791bf51505cf37eafa6e5717ee782655bb2b91cd37e5b8c5773cdb4ec65dcb9e6dbf8f6a1a8bd2f8e1bda9335ff507ad5458f3e56cc46feeaf30bf37ed53e7abb2311fff1cdc95a09994e6deaad17d339636bd5d54e00aed5f7aefcf336cdcab38f74fdb92195d2e153967f6e23269eb7ef517ce5a8878e4749b48f465b959e17a5c59515b9562025757d763ce4dad09bba3cd6361dd5acb2a4db6ebd45f34b4c7eaf88d5dfa7b4fa5ec5be2abd72ce4db1dd815b36c916234e585f1755776d0cdb82c196d88094f7b4ade86dbed4fd34ab9aee14013f69f6302ff2dea1da7b59ccdfe3956435026b57d25982b553bf2edbd4253dda5e1d0c8af659a9f96e86934fe9f1ddd2502cd8169ac59643604cb0a2157867a812accd77bf49b6a629fd3e47748658e3bd50a7db8c37ada430535a7caf1e2b50b1d3f91ce629cd4cb5014e6f52aeb8d5a0c3cb55c3cae85b75087e93052adbed363b95398bcdfc79edd23bb90ab4e86cf16fbf2acd68aa70558ba486dabf86526c769b48aedb07487ea9279fb9969b8278bccf7e37)))))))))))))
(br 174
(br 115
(br 103
(pk 8 22 0xa472ae73643cffdea3617aa8c6f62201a96b6890dce29721782973b5b44fc1b1f90108e4dc0f1ffed05ce27b930cad8e625e0f1774a4edaba5efd82b909bc4166721852d2a76d5f1869ba81ad31973d1001826714a7de4f32bbd843d85c4f3ccce0f0dd5da089f82692279e6e3f54d485fee21caca246c863f1d04386d73ffce53f334ed90cf32bed117898cda5233ef556ad1819edffc6d548781e005ecc65f34f1a6d21e57a6a433da20055da50251c3a9f0dc4ed709ac4354f7b95)
(br 96
(br 38
(pk 7 23 0x3a651b1fa27c48b9974c52e74c91cffe5db47ffe265f5093127e4f3ff42b9792f7edee8c923f015bf627236ee310fc027ab781b6ad052fff9e57315f75ce1d6d0b3566513cfffd6687e02b2b82dab4bc1e23788980f61e9a73ff666c1613aa239f)
(pk 9 32 0x6a0eaf3bb34dfff8b49b12009aee4d443d2e9940949b6648e3363a36ffe66dee0eb265e5726a5e346f27885ce79cf51b5a62d17ffeaf9e9cbd6195cd4fc39dadd218b4161af7133ea7e0f3dd25627a9ad702db46c4f03c7fe206fd34d0d05ffe0041fb43757cae3dee9fff3cb9ee7a83f2cfbc961e7a7213cb29e21cc5ba536cb1fb9c27540c8f4e777d777b959f1461c619d358b5dd55eae72c86edd21723789046b77d5807b57bbcf97534fddba09ab9ee5200b49d206d39c9098ffff239a60f4fbd48d64e821a008163d568c880b75eb0d408b1fd17a913887553e7efd4c5c6abfb5ca140eee9ea0b44d29795c341646e778b2d352e9f55ef001da449f869b46c9203c36699fed0dca05a3ce7886f4a290dffc344fc5e41d31748e41654bcde0b03fdcd2a5da6d4411addd587e07d51efbbb456786e9fd3757de2e537b568c3506bd1b359e48e1d14b75969a977382f3f55ef02dff9cee43ad5cfddb))
(pk 9 25 0x104d6d19a2236460bc17ed1ad8c7b4697374885a432a06f68d0ad3c7bde0dfbffe4ae6e052b8a84c7765a5dee22d421f2be783742f77b9e73d8dac6c01ffc3a99c7af65788fa34b858ae0099c1b029effe1b341b4bb7ede1d9fc36b7ffeddc442f32a6a4da6e4d31828033fb9e6b950ef3934da95bd93c3de9eac959adef3e0a5acd4af0d4fe676d7b9bc9b3ecb07895b2de9a9bd25a51e85b5c26476fc3a46e70dd5001f511cf7eeb12b87f3d1abdcf608f73faa81ea79f859fdcd078fc4f2bb773c9949a0b890aa3a65ce14b19ea6f1b0e8d36f73bc5547e2f9cda6b404ca2afd8a54db7e788dba636e739dec0ded4725c5f03c63dd29375cfbf18e2c31ed149f9245ae317d4f04b7ef5f7ffcf105cf8de631fa0e88017883e279ed87aa9177ba64164d0a8c07e5b59ab9)))
(br 123
(pk 9 30 0x1e2d599c06d59e6e7a159f51fea7ff34de26b3b9e0b0f631cd0ae3e856e7b59ab66f50bf42ec3dab22e2d1ff8a3c493eb9e999aad4dd2e2d4ac7ef7aa15799d2631fb5666c8bb96b9bc1e7a8d9ab36d648b9e97e4bc4f3399b47ca15a6bddcf47a2d5d49b2e86cde79a9b0cc1e07bffc2b3249ece41e0f9a64f1ec25a9eafa6d5889c3af52ac357cb44cc0787fead7110eac7dd1e5cda49b9c77cb285d5701fab02f783029eee4c62af4f73dfd5e60306c0f0a9906f69e60372aea4deaef9a395ed1eceaf067b93360f21e7d53c97d6bff17d2b6b86b8d5f34994220c1af4b3c0d2e978be1d34a6eaeef08b39ffa9b36cd00255ab335b3d4f6478fda4d2ed6bf10f69fb8e6a7b9e39666713ac4da5466d443bd9ab47f28e75cf55b079967c8f2bbeaab960a8cc0e5c9a872380cfd2f24eac061f2576a5caf14f8b7ff3ff6727cce4f2daba79a3)
(pk 8 28 0x1ced5810c1fb7dc7e7206578755a931f9553c2e93ca9102b1338be0f9eab526156a9f4d462ba7cead25cb8e3cde391da6d2336364591b9e134983b81ed27dd27257824dbffbd4ac068c370121a0f21e4391cd3620d6a21899ee7e5423bf37feb1e661f84bdd7ff91cba6f151b0fc9e15fffb29a6099a66c9ace4d8f3cc9a35e79f5529e2beaa7cce690ee3f7847830db503d3753dcf3596cf4cc7e15a37def70ac73cce53f04390b5ee0b9f0d2383c5dd2e354601a3e71e3ffe98668e689f730403d24b6a88fbc33a9e833e6b56dd411b31c0f4ad626d5b53dc61b55feeae231b84dbaaf9a9ea0b7e6b004467accff5c1bbd5ffb4c067e46d10553cb6e7aba6b3d3333679a7ce5bfcb)))
(br 156
(br 134
(br 172
(pk 8 25 0x8eef8914887e1a68cedebfb8cc220ac1904f5268f921f948893f8186bbcd4db6f5fcb214cacbfe4359eddc3a9239860aceaaca1594d995dee333ccf04447f084aedde724088f85d23e8e71f8a7eee88ece0fea929eba49d588e8f6fc376ef3918874329c376ec994e45a9c30da2e70bbc84ceaeb7858aeed539aafe937b3f47a8cae8f7799cd2148532a5eeb238d77e231a45ead042172eb74096f29b2318bb945989bace174cb5a4c48e8f8379e36e5ed59bf83843e03b731c221e9dced71a4cd21a0d6a0db5254bacaf2b48adcf2214c785135b9df9856a60853de1946b89726a29459a5d657a110b38cf5d22c16ae818757799c3fe32809fb2b4495220215abf1)
(pk 9 37 0x821d3787d0ac868923b9d4f4febf944ca8a238576612568b9e1a0df848b54999a3cf50ea250ad5d21bacca058ab161ebfe0b20fbce2ee310e928b84579f949eac22285c3f4b43edb059148b43ebf05a1265499cb6efc24cb62a9c452b28a4da30de30a3527987cb59c2d0573c8c2d12e10b17f350fbd5fa85666cce98944da6573b8cae670b3cfbc35afe0b4dc2e323055744a51334201313848c87bd87501d23edc28a51226ba54a7f3399a4dba251279e89095b5c8fc3a9aca499128fdfb32a7f0ebad26aeabc294fe574dc373912c7843e1329c99ca2ae998a53fefcc2611284eaa74bacf719acf4deda12b6a129d84ced7bc25110de3a0b7ed62996e9444a1b85bf114b0ca4066625a718656721a66297781945fb0eb86434dc75386cf311b4a45a6f058639c5d33b46a3ae139e84c3de03a733fa80c43b54eef28a569fc9322f3f1))
(br 171
(pk 4 7 0x7fe5484124d0f895d3c355)
(br 198
(br 119
(pk 7 23 0x5fff8d46562290d82959445f6ebbc0cd76a5dd629b574cd969def71021641008dba7832fd14c5089cb4cebf75705bd205917e13f9a616736c99ff952082f6adc8a4cea74bcdc2215dcfe8aa5d36ecbb25)
(br 125
(pk 6 24 0x1fabb57851e69ffcab73cf4520fe2bad32d473b2c124e99d28ff558a4c0bb47a852d309a4ae9325789bc34540a20567a5dd6c2e33aa2d228d39ece35656d7ab8c64f3)
(pk 9 31 0x8f0919e9d04a7749acfff7e2d7a96d7f41030a35f70f63c694f24ccc3dc93e445628a2d3316dcab6eca7fd29c94ffdcf3cd67b7533c4a65452a44485c22f6a257532b4d8bb9e1204d9e7a51335fd7c8284b26dd920e7f5bcf645e1e45c7ea1cb4ca39f2494492dc5fa42532b6b4d1495fadff22bff4dc936fd92576a4545d880db5126a9a57454c9ecfc00ac265654dace0defd17649fb87a622a02b36fff3a59ccd8057545abf3a58b9b5cbdcca8b3ff3f58894da44ceec0bca524901585aa71ed9b9dee21fb608cf866ea1885c45ca628f72b208324929e266e7a270f19a4b6c8af10b262ce110d6d42b0303e85715040b25aa174bf61ec5dc645c1689156ad44cc352f78a091dce6b0dc0d165759e9bb681609e7843f4b919fbc9185c40516536b3a8bba1c619fbaa056101204aa67879ee1cdf4b310223e162a47e30aefd2f52069a99e5f82e62490580ad33d2b5db0330fe94c6b46686673691d4e431f8cc1648c32be432b8cfdd10edbffc920f39257e90fac434cc7b8915248c985db666c36c522324cc86f36c2e30c4099fff0a4947236e485b7e1)))
(pk 9 35 0x3367a91534aeebb30cafc5c87288fd2f695ce02b37a248ad675167ff3cc2bcce52aee1e45a722e33a29689af6cd924950445e1e8444246f336326d8f71dd7fe79e604a53eeda8af5338e5b63c66e9c891a7b8327fdf852d457ef1e74f58dd9b585de70e243484e5992e890abb62292e33685f9dd166a7f7a90e4515f5b878bf2fac4373cc553cf6969eb4e3743bb68beb161f5922ec6257a24438e8b78661f3384449135d32bada5397eeb2d590e5366f36fe9b55e991ea9d0843ed39ebf2bcbbb367a8b54e8b2e1dce562066a2d21fc661e6f458b3f43aa185b7b8754c90c73362c8b42062f9e6c21d25187e1471ee729a527a6ac24c54d97ee3e39ffdba8f30fea9cfc6ac87e1875d6aea3c6abfc52badee3e459ef84945bdfaaa9e48c3fff30fc209d4f327f30dfe297f2573c89326f21a4b4d5d6fd1e5b8213e23d829bccdaa9988b5fa47bfe95e9721a694d9c83effc3bd4e85bf6b8addab8cdbdd9c442d0a92e35db0b))))
(br 172
(br 134
(pk 8 32 0x7b56ef28b90cf458b44f4f84d5a47d0acde467b369449ba2f9dbf6881ed66acdddff89e34f0d1ea6b506dfc7bde379459f0837efcdfa8e13bc69ad76f547cfeae872512a7f647dab2ac0f5da3c19ab6fe4c73effdb1abbf1d966d1b5ac0fc34e6fc37ac29e0cf28a6745b6b9eaebac16d41f638dfced5827bf09f086911b5adbf351751e35b6b0b9e6b252b5fc47856130f51e875da4cae54b689ecb3f24d1e44510547c03d1c57b7bd872dd5149099ec4f5745107149f46eb3391fab29)
(br 182
(br 161
(pk 8 32 0x7b6555b1159e430bc47c2553c55424377484fbf4fe61ad29d5ed1369125726550a05060369fb82f7b2489dedbdcd452daccfd0a41dd8c2a2c62e18bad2b6b4c2b12653da7f09d5e27f6b6622f7d863c7dc156d7e10b95e0c7aa2dfbddb0c2f5bc78f6f7f042f4144a490f04e11fb23e1b715fbb9562f9246e7d212da695c54452633ef19b537eda57111549bdc29841aed1ef6f9c9aa7998a34e8f6f028d3d542b3d95598f7a6296957e7e87cde2153e5e37efcfdf382eaa99afd1c0a0506b62fcb6d36948edf99f890ade2476954efd4bcb518a29370d12a73eb7e358f6d30afe45ee112ac180eed0422de115b346df2c16857f6f15cc1f33464d17b5d571c0fa5e657e8ba337889ee33585e9a0afd79f5)
(pk 9 28 0xfd82c78f5f7c2427ecbb982b237b0ba5a574a88f5fe588562af113c166a2dfaddc3732b75ea616bef0bbd6a703518aeb8f2f1823d63c888d6cc5dedb64b32395d9785c6be45a9addda6eb1126f1ebb309995d0a4c9ac27b556ee82cbdf9c6548f350cdaa3ef0efaa1ae35ff69e1499565fb86222a42ca6d3295642574d3549957a5768242edd30cfeb846d4571f9c65a3c47de9224b0ba2d5a57718a7a5d68f6b90b302577e247e2ebf4bd6e6d1768ff6c5c43bd719b72dcea6d0b1775cc42f211d33bcaa2c232f9a554949a5eaeb4dd6b9d380ce5c277d54990b2c17770578d85577e496582f77d545f3994ef336fc4f6d04bad25aef13288e3a88fd887d74c542f32b7ec71750414f6866d30b8a9df55aea762e0bd0c42ef8f1972d7e226ddf81f13d2f32e3c5))
(br 198
(br 70
(pk 8 29 0x33eba9e3309c4717f176b8c320a33e70735139f7ead39c4f2f4599f0873775d5937558f46d51baf3c2eaa219490310bd165d59f0df2bb1baa2da14f8b8796d592189cdeeb165c8b57c94984e302d0dca2c5ae739d2f2f2a1a994e7be5d6696d14b2cf5999cb6d715ef7ab4c5ba8b7ed5a4b94cc7bde6994a0bd63cdae72206708cbda27329a40d4ed6ac96dbf71aec4414ae7a434514fb99f385ef5554ad7f2bc554f2ac97572d987bcdaf4177f65bd329e454e338f16daf761648a8e52149ae582d73c308eb7bf04eefe78902ed547149bbe9d64ef1593f75512cda6af9ab02557a0ed80af9f0a2cb6f6d5ae7a3caa5452bb510cda9cf28672ef514a15a3daebb116f3f)
(pk 9 27 0x61309fb1fe99464e98fcce7a98a6aba61294ad96f56fcd769a6d7e535e4cae73bd428ce9c55951b600a10fde244516db73f4ce3f65b7e82f7118a1514a67b94463ccb29c895c297a1aef3481852dfb3728aaae8429156d3d53fb854446e55f5043a7cb6e1fb2caf357ea7f5bb904e7e8aeb0d45a5e514beb8433d35aac3d5965a2de2b76bbbd33d2f7b82e7eecbb25c5aef417ab8da8a85316bb60a2235927eeb9cb7e3dc3ab098f95a92e3729b8856d16a2061a82e70a63c51396af7e6df70a4d5b45936d1f2856178b435ee30a8bacb7572c45ea23d54d4463e43b0f0d4bd16f14ba8b9c439f254f1217ed16972186e2d5ba4b0852e42d2a5b6dd31ab8f2a95ef1abbcde49bdcd54f1a88dfd1295bd4ef6f4bca4efdd09fb4fd4255e5308b2a7a252b37a6e935da3c022a8044f20455c2292a3d4965ad8f12cefdfbdad61974d818b863595bc70a3c374fe578bff70a8310dfc6b14c926bc429879ded852b636afded95cde5bcb30efca7b9eaa925b227b7eadb3f09))
(br 78
(pk 6 20 0xc2da3f71f5db53dc6cb37aa96e538b956fd96225ddbf0d2443e10fc9e04b793757e26662e168256467c5e9ca7a0a678fd2576d15b95aee9)
(br 94
(br 114
(pk 7 22 0x11ec2d596da6e718ed5b9eedea5a37abb80567eb3a88d1e0a4fd8e676d4d3388bd4a451dfb09dc43f8f8b7c45fd0e34efd2b9c7886dd97c8fb6c5fbc43e45614ea4c6ed6e2d6fc1b8e4cff526d75abf1b4d86dda92c9770acefe5)
(pk 9 31 0xf735392963b09e2ae6db718703c7d9630a68ba548be2d3d986d5bd4690a14c58f113cff6980db9b452c71db74b58f747afe433587be384c3568becb3c47b6b25ca34c3bf1e86afecb57514a2931b7c41f726d3783e7e1cb6dee7b9f639877e35e3147b94f5231f238f17a2d718a26f3f23952fe6b28abac79b8c2da61db9aefd3753695dc015fc5b0ac30c9f7a81afe13b59175a359f92b54876ca4c071cf135e58bfdf8399ab2faddd2e5bb0f4a40f456999c8deec70bc342ffc41fa8b6c3fc5c86e374a7ca802b610201589e29d64f8a2b1ed1edf95c579c2db6aea457ebd63fc5ce8566b6107fbc28c735ba9eb68f3ebdc14d5d36bf94818565ecf9a9a4689f292ebd473716e50bfba96f6a0853ab1196c8b32a2a5e9751c70526551cb1ef78a3a614addec0a297a2516e97ab3db5cbf5ab293d8520c2f7aa3d058eaf9186b58d5eec77aa08aefc4f95e70e429cb555117f12e75fc7b8b36db9e3eeefc3878269b67fc34971f6ac37f12336f3dd282a791))
(pk 8 23 0xcb434fa8a6fd0f68855d7fd815fa6a5baf539add5a6636a15bb51a97cade53d8512b4e17cf6f5392a5d22d058aa285b72d345da4669a6edaf4a42fcee14f88681998bee55b82fdc2f8af2960463f8b6a9ca6c1b9ccc4f353f3d4d4296773e58068fd7e5ac099bf45f5cd6e99e9ae537f882c3aeb8d5b948ea7465b29f4cd5bd1af382fcb1fbd4429bc7f79ee659f91))))))
(br 176
(br 182
(pk 8 26 0x3288fbcb6ae8a25f917175a2c62c0b9955d61753dcab710bf393caf23cd5def77ec119668d71cc7249287c2267097be2985dfea05dd82b2baedfa7a0fbcb44db1dc85cb6e29128297f3e084f34f9489f5d7597e4561fd96c0cfdf79f5bba65344f2334b75de4a4fb53e8195657174caebb73796e25215e1e71ac11477e04a84769c77d39f452f537ed11cb05bcb8a2d9299461328a484551f07ded96dac5b2e8891f045b413561c2e11416177d3f6dc63165e7758cd055e7b6b9b9c525b6943a2db087dd6476f7ec293f6af32e6a289efd3296fd47e9eebe380288a7f0dcf314b6a8b08757323afed147c9e5b75a33f)
(br 198
(pk 9 24 0xea73852ecfc5aaeeac4a661d405b36d4563f11ffd9fb6de52df3cde052c8de1f043764a722c83e456da92f50679edc1d4b0c197bbcc42b743c0b20f3a2b0b9aa9eae9c8a81adc2b0dd63f1107c9e89b11f6588f8eabf0754ea4e45533e7c5b8fd1dea6192728fff66adae71c9ac1187ddde7a935da3c25726a4261721e51cdbb784a72a147bf6f55b8c31389eeb417388b681d741ec93df95de52674f86e697ab560682dae7055b1148acfc292575b9cceae89e9f2a5756eeb37d386f8a67738754fafc247a02f0ed456ac66ca7bada3c3f2a61f5538592520a9c8edfb68cbce3f574885a5be17593c1655d77f3a3c3afd8a8fdea3a8d794fdcf984da2bceef1f83e8f7b8955d1133b942f4823b39bc7e1743e0b396bf0ffdb01fda0667ca749cf58556c2e854fc5047f9ebf359e61905ecf4e7587ebf0ac3390e8ab9d6ee91024f0168fb5c3452420fafeb71647551)
(pk 9 25 0xe57e0a56cfa72f7e51cdbb1c920c16cf9505916ad81abac089eef470a5cabfbda08f40f3d9a40e9c15a749224f90ef4e933588bdcf6921a79b4c91f71f2885abf7291c44a484a7cb47bbf685fa8b1d2e2d490cbd4ca278520f412fe84a722eb6a4f97f5bbc5dffb0e8891d4e8228afc8fe130f38bf4396bd28f8a5d6e36afded4f239b6085667d35443b4e53bdd15ea8293759bc8e1dcb27f9cc207b1d4eb73dca9f853de413d86a9c5494f121c8e254fba5056eda6b8f10e2de480fdb85bf1ad3933dee2d2a33a385a14eb3f61719127c4a02b70a69ee43d856123b9ddecb1f9c944dee93368bc794fd8a25ff89991f7382c53caee124723e6f3cc16ce842fc5be23d9f3da4c329774b44cce70254eaf7262ce66d117eef0b7a9e677f486451a7da154727edcb704bdd8ea777f28e529cb37f0419edcde090ebca84e5149bc5a7f7653c471ac15fb925113c67c77594f21413f6afc5fa7ee678a6f9dd25966c8aeb2fcef6707c4f4fb9c1a4a613f3930fb9efea459d7)))
(br 178
(br 134
(pk 8 35 0x511cea28a57874e7fd99ce747b52b4fea7ac5de6913cd4efd59de35cf04d99ab2d198f5ae388e4c7b7639fbc94391bd1385315d9a5dea206e79ec4f16bacd4ce9c0f1a8e70e59b40dea2503ce4f63cda876b175fa974c82c6f49cbd1e468a1bc8e784f246bf4ba641603fdb75a4eea37d74da61a4da9eb10d1c9391eb10a2799c665a1d32bd4ef250cc94e5143adb1661d58dae46ae3dba140f0dea2bf75830297307a108f07afda985c4ca41cc986aecce5235ed7d)
(br 94
(pk 9 28 0xde37e1256f63d06e788776933c8b5ee157202b6833e89dcaf534b9e9306b56ea4b09ef7b6bd4ca1d7ba2d055b85ce07819e4e5cf5da4e399de03dee41e7daeb7a9f5375d9a5ab49a3dad5d0d595759ad269781ee504de1e0a72e70147ada58eac151b8dee55cbc34149c70a3872c491b6866956b2dc697bbd442bd6f7a715d033d9a4342a0b954e721d7b9bd8494570d56b8dba9317d0461abee7349adb59601ed625c2236a5d8d68d44d5f79c335c7a10514790a4e1777aba14fa0bd765a2633919ec5ae3569f524d6e77bac47b153f60f301972b9e70aed4f77b2dabb7042570535874ab17dba07bd37add26daf712e39e5ca82cb5b3dcc249b73b4d5262a8f1bc94f5536358164e2c5bf0c4bca2692a12dc0e9e2c537728339d580feb0d5b936ca02b9f8a287533bac071e462a655f8bbe57189c7777802da2ab61ced30db818af4d8f5251624b26d5bbc7a556edb1cc6b7b96cf5d639038f2fdb56ef230917ac88bafc0c5fa1987bc9d66dadcdf9649d5bbd44e51329)
(pk 9 28 0x7a8d745d440b1d12845d47f6b10ef8915c0ad80f82abbd3c896064d83a0e9293c8f4153b0b5dca577ba4840d3cb6ce29e4a5b6f0ab09af38cec292f64533b9c8f7b1442ab2f54bbdd2f65ed2dc52431287b3d23129a5ee528f738ee2790f94fa15271e83397a4568b5e9e47b96e749b45c959c70a48fbc218f1686b2d83cad517266f721b2dca28f791ed0cef6da179405ea1b8757390c4acbb139ddf0472da07d384a4dfbc89724651076cab0dd9eb82d1ac67869574b44a93317c2d368029cdaccca46bca3772903f2c295b0ce2d6e9492807a1a701e10957b6e15ef15cef427d72ba5a26698a731a94eacef5baba72a1e719abbc6dc4f574872897ee74d48ab2cd2c70ce2fbc3726ef54e45ada737b895a2db620524f374e657349f40cd40f0d2885bb479fb88d2e57e711b3d7e1dd82d6602976deaccae5a292d84fd1029ddc7c0dc3ca4aeb0a4d695c7926d09ae3def15bb3e91ec26b6e738abd8b76723c8fbb2ed9a40bad36cb75a2e2c31b74f3d934cbce5d99aedf9b19f49865e3dbeb1cbf5113)))
(pk 7 26 0x890af3f0e833a6b70fca43f2a45e04c3fa42b5b9a8740f9c19396e9282a9729bb0d608ac7bc8ee5744ac5cdb35a3c25d6369f91f13c792a6dbc4d21d49b44340c4af6d62eb3de3fd4e9451dcf48da2eb3499c0c4b4e1f9f50422856932b8ab5539850cce2523758a44c73947081f3f05e17a956fd8755d75afe071562d10d7e91894cc87a4c251470949f51ea763)))))))
(br 82
(br 166
(br 115
(br 133
(pk 7 23 0x10b3efdba1d93eac055f699e7879bd4f118fb7e06297aea598357b8d803ea3b6d8d68e0627248287f2bc4e06a26919d5c631baab5bbafc1d374fda6433cdeb2e33028da9e332711ff70586e3b3cc0cd257239ed88f5f737eab240d2e271d99d5dc77d517c5d618811ff3387f3d42a5c84766919231eb18a65763157c373cdaee98b5c8562f54ca9e27353491)
(br 125
(pk 8 27 0x5f24a514c5ca009386c3fdd0bc7a85a66efa86e216934d4c2ac27b7401578ba82990ca9b8c0d4ebbe9a29e60dda8bef469f51cddd4141dc291584eb40a13a7aa9c600a1318d15e5c05f19e558d6e89d4f7a959e6e9b31886f94dd754bbd414ec248d8d55569bd808654f232ba560a5123874e7939e69ba5d6c7ad68334d2e8af51a5ea364ff164711587f569189800fefa5ae69bd033d42647d160647239b9757a81ebb95c7884f0f4bd37239e801d305e974d7286c522571a6f3f95dac06ddbe42ebff0d8a5acb95046b992bc8e574bb283229b3cfedae69604ae57d50c0f2939bbcf3d402c3c98f484e8b834e5aaf17af9b394644f3d46d6cf51a77472fec6a733f77c9ace3ad0c9e86e9e0335005ae1b919a434f4cabf0cb545255ba9fb3)
(br 109
(pk 9 31 0xdfeab1550eb5ff6e34fe2022791f92178177e7bafd809ea76a794c291255a3fe3a829fb9753c26e37ffcf0a5bc7a818b75ac9c1d58bff5d54c372aafce32ab5a89bf202ccf562eacb8cca149edc6c5f0f4b9453f89e53670be847b5724b183ad23599c3a634e630c1d17ae61499a731f98d9463978148097c98c7e841d5758bd14c4f23e5fb5cf519b1f5d4b028b73cce69186659490e99ee20cbc6198dcb24d27a2c34fe571b3748830cf5e34fe9db19b6db1f4e69f3258081a93df7e8e69db602b3caf6269065fdb30e8ee6738bd54c835465fbd3cb1ad3ff972c49cc295e7dc269db551c57e3b864fdfff252e5719b4f3cc5d09cf0a333cd94c77923be52b4ffd8bbf6c0a682c66a53782f8aad233c474a2199232f28caf5291b1c6290cf22b0c94649ee84760a972f8e7b2b180a19e6619389acce1b37ac5cf2b8ecfdf1e98be05e2e2fe29a63a62e674ca689e46825737d64c6568ed083a27a4a097f55e85f22497fee519b7a29cb04260cf633d24a988bd8d)
(br 85
(pk 9 29 0x4065e479297a24ce13789bc86b1348138a35324dca4363db1a697c83ff60d218872e57251735571cdfdc25cb0a21a06fdfda645e4baa97710bd2690c8e21962a5be4439b8ae26495b1c4db0331895eebe48ebf38651d731745c4323f2827b397017b3af938b9d5fabf72a5efd91c0fc41a475698e640d0eaffd2f78afc5d22e99239c5ca36ca0535b24251a445b3c9cf1a09d959b2cdf899ec719e7f64337a67dfd4aa9235a6eae179bffdb0233cb58a240f788cb519724fa8882ba3b312837b9f8062f0a56b819174ac771651f1d84c4e424cb3d51950dc67eeb232bf596e373cf32e396a9eb9eb63365ba5fa2f8a52b3cfa8f2654ba568e0d1485fc02e5f37fcca79210cc6eb91cf4790d14d519d5d2b2505e4bd946c99216335c4e9247223c9120d967e3a3f72e536ee134e61784e1bf51bc8e132baffa9ef63b3d7dc6f7a1eb7afc84446f3fd3)
(pk 9 23 0x551eeea4e50e8fcf23b4ad2f0f2ab1dce6d2b4731e4ec87ea55693d2c5e635b4c9ca4fff7e61ea639effea99b4052f69a12643a586339fcfd9756b470fc09c5a08fcce97fabff17918b1fddcc26675889b4e49fbcb57982b2782fddc07d65145011d328d010cfba90d587ca793d9279e528ee1bf539e1b53ce53894a5b53eedb4dff81e3b9e7c639e19e710dac5bf26f3fc91dc1b79b179ccb9bf671295ca1b26e929cc5fb127f273b01e9fcf5acb2cca71aa1b7fb69875bc33fda18b9f8b4c4f06d626627f1f6ee430947514de5864169bd4fda1b7e2910d188b83cb1279eb14271d1c47b62ffca652b96730ba41f521bff2c41ede7297f54bb6533db7e29230eb17457fef52698c90daee9bf3c5773171d5c7f8cc338c33cad187cf69b5c866f7fe1b420e84dc5ec5ee62eefc8c52fd81eddc72f8a09c5940ec9454c8a7d4f5aa2721978d)))))
(br 119
(pk 8 33 0x3745f36dba7a9ae93cc596991f1abe959bd7c8be84dd2729e776fc52b104f27373bd9835f44999c9d5c5dc434efd094e3e85167984f6247094f34d57cca07b4a9a6c8e5158a4b8aec930d47373d5c711569b938b2fa175baf66efeb4cdd2b949981a9b9294c3753b4d753ebbd25184a067d332bb4ca7c72e29d19e95d250f25cfa9266296a068e33e4dd4219e79a7321e0d2242efd5dc99ed24fa01f264c5ca19e8234a7bd9f5d2ae2bb503a297ecdd39bbc95bf06bd33aa3e9e666ef191c33c9563fec5ccc1aa57fe6f3e96d62199229138184a87dc14cae7daae3c080d09fa07945a62927113f)
(br 123
(br 108
(pk 9 27 0x374353ee7362ee13d0c7fdcf004af939521cf062d5261fe4bdb44db0f1964bd2ba35b3928796b6a3dbe455895158ce323516487d3c30c9e128fc33d7c9ff27f7ed7e0fe64ca0f0fc0f22b988e5f71ffa9ee12c91fa4db1f22b2a4017d0327f37aa7a98acfcce0c8c927b334ad408fdc9139ed3fba6b486558e69b956009cd8ed5f12cb8e93362b6a2719d6a398948655f78ce3fe972a526988d6bf74ac436d377ab845a65e8e8180e6eafaf909c0f3f15c03cfd9646677eb40514016c312bbcfb8ae686ecd497ba6074c31158ee0993f4b7e4d7b73d5f6a26975cea736ddc3a49c56fc9a9dd1ff004ab1ed7c92ae9cd37129f5df3f8fa4373a887baef6fdbb81fac7932ac91084748f1cdb284e2fcbc9bff553f734996a32efccb1aa644f932e85d8b074ca9b142fd941e32a1c6a0d487f6ee7d27fdd03f4cdd10e4b311950c009af792e2f8300f4fedd9309952af90cd4892e2fcdc45c43a94ce4be173ca9e355488861d896230cce4f3bc9c933bfa8d)
(br 109
(pk 8 26 0x3d602e7c7a5796e50dac48f9332e5cd674ce6427ec1996fadd34c3ee9e58d1d27ba6ae658ba97abaf14523d0fee7edee8b5424b3b1819b672b9e1b589f5bf4d1af755651d226e57b81eaa1b371d25d5893fdf23d99779acc67e3e91069f562f7568fb1e7ecdb4d927edec571f6656292652732cf5277be8ed4a571b66513aa09d8cfd83e92665c49194ec4f964dc0a3f948f0c31eec7f2cfc1af7421391c562644d816c36fc8b95e1a22b14ba2c871173f7f68e6df90e7bd2acb947e1d4ca3a7b924ffa688159e37cea40d4d3c5dc1a49ddcb32e39997cea4963139c919ec77e6fc9e65cb9bf3353672f79ef323f6f16589e0629a23813ff5)
(pk 8 29 0x4a2ea283990cf63bb9e55a7f33496ee9abe48c0601fed1aaa495d34ca7b73c779321d5f0c6e99b90d5a7b73ccf75a60ebf649b2b4d555f3499a490de8fc03923ba4d7529b2feabf69fcd2b3cdb60ad627d4981abc05d5ad4dcab81332b49cadc5c06863d46249299b174c4f31dc693fc569fb8f7fd92fa6651b6349363729813f133ee67aa0f1e8266e9291773d16528763474633f175a6034964dcf653303ff72516516a834be0edecd3765f2c0cfb9e4f332f7458fbbeaec43e9e589021289387fb90ee5279ee4e06226fdc4f0d4317731a5c13ce5ddcb49691bd0b9e10b7a64ffd432b1a3d3990e0e6be41de9e5a291e3a1dd51eb3034ef752e7d15c1aea9bbd4d2e51ff784e2bad2e93ccab32a49271e43063f7a91)))
(br 125
(br 138
(pk 7 26 0x8b0a05d34106e640a8cf43734bf5d29b818172c27799f57563a0af91fa6e0dcb3964c45f4c8e1d06ab855693f82750734dc7faee7afd3cdd203545a61d23852ba49b6ba97e9e6f53dc3d764657734b324cee19)
(pk 9 30 0x1c61596d64702a195dcc6cda69973d750a796d23346478cacf02c99d2e7bd3cc53daacf13be8146c619c4ce19e66d5344e1d63a62f503730c36d37a8040bc6639a9dc55c78f527a78370474ea0db9b53c4e8e6574c79e3369198302d683a478cdafa89c9a1b99c4e5f9c58ac1b828fd32359e23c7135aab4d2b3e4cbe7a751ea33f8ccc772ba76eec71859936ac70bf04ce3530ca7c78cc194f691dc01246376277d32c0c80298f3c55e1e14618ee8f13aeda6a906e664ffcf1dc5f72a9f05c53dff94da39b539e4e490ddc4cb237a819fb6b4786fca1c64c33cb2388d98e86a6350e219ea6e799e59274f03315e3b8caef4f31a01c79a4941862f932352ba098f4c4e52b8c9fca5c704fe257ffde926364594a3a0deea1eafc277611a4f1df4239fe3c69a7f8f17fd406460df1d973126aea1b69bd48753c266b03412a428d3cc4a7631da52b7aaec33cf373d163b0d88bf532b1c8fd31bf2c82d4cd26578d518d238fd4e176008d7198c323b38da90f0cf74e2b3319bccd2a77a0d31e438fccaaaf52706d5c94dd638942a1))
(br 138
(pk 1 0 0x3d)
(br 110
(pk 7 27 0x3a65c6c175d9ebca6b06efc5f0c98cae1b1d284db72a561d557a3f6a7b9dc1b313dc6e3d9fc358f21f24231b62799f43f0a214df1cdf852e5b57ba99627721e65899972e65f2b1dea4c63428b51b8775881b752b63bd7495ce6cab3ccfa69059313863067afb8f4286e79b4d24d34e25)
(br 100
(pk 5 13 0xd57603da47e975f2afbf4144a5590d24b127)
(br 98
(pk 7 23 0x52bddcf72ffee7bd49d4d8a6e58cef658b481b94b81df8f7671b6a7afe80dfc419fbf22b7b9eb9e3d9fc6aab8837e326e4e7989471c711531c60cab4fe7b5db9eaa07a65a66928a6ecb3d351388d9d384eae1905)
(pk 9 38 0x2083a65e921bf60c85e94ad4a43dffa2d7646619bf6b00ad5c71b754b5f6a3d33714cb6319c1e059a5313701e7f1e0cbb972be6f3590d328b1f90f05f51ef3d0807882e61b487e5495c194c5f72b55f25584ea98a7f0dc4a1ead5fb35e5a7f699159569b8698ef961d21ed5cf7a4fe974dd3465a137a5fd4be62b0a989ec4a5484142634bb512a629fdca558bf1e343d45ffff96fd3d8fc9fc377ecd31e2c95da82817a44a989bdcacc35df8d5cb76474f91f9ac6a771ad6a565734c280269931ea7a84c78e0b25317762e97218ee934591dca2f95e3ccc6c73f2c9c3189dea532433585ead4ac878fd7573d370cbdc14e2843711d7c0f0191e58c61b05666db7e26994f2df85e2742d2abe4d573790c0f1ef96bb4adca6f6047721a5c4e639910d1c65cca6944c69703c8647050f90423a5fb74df96663b95e2531a69440f4b91c8775aa35819561b4e69a6f0dd5f13a67d5a669a71c60e9381e99699469c33dcf17c34548af4e477ed312349b490c2b98bc12a5aefc250ae91a9f91047bf06a6a4d2dd66711dcae0a3f74bddad88075c596f73786c8c1ac4776fcd26653a713b951ef3)))))))))
(br 156
(br 151
(pk 8 32 0x1eee9004fbbcd5248b4a4af336ac90d04091df705688befdfae1004093b8c2cda11e47930dce46297185e76195b6178ffba57e26e35a46e9d824841984191dfb8592434f4cce7fd34818ece3ab3deed2e1ee1213d4b5548e66c60de52f556b4708140d99a487bc3173cfaaf93d2ba68741d2d290598ce2698f0c324e3ba4745a0aec8489de690d53134cafda1595ccfe20ee15eed1338a9973874de7bfeaec0644c6465b0ec2ce7d52102827948e53389a64c63210bd2eddcd25321cf71da7)
(br 169
(pk 9 29 0xc6c2a799b0fbff33a9d1e6daddde9bb8cf368aedee6604b54390cf3334732acd29bbbc7e2fa0a2d4e3792492cc9219f729110b608ce9c5f0b6c4d22ac19ecc630f080e3cd5a9bacaa19048a5ffa3d26799a577bf3bd768f410300516cef271a11d806ef01e10dc5f7947b95054e3cefda6b10e8ee1484b44280910fbb247e822fbad76dfbbc156c66c92616f77a3ca90caa9dece4cc1790cf0a4c45769947969ee6606ef5d9099b5b38685c53e51a04b8806d5a104377ca52b13ccf6d106c9388525dc92ac86d11dc14f6822f849776e0d0c3297187fee82bb0c3d586e4bb487742799336effcec064422ef530a65f068a64adc772ada2afa4c7fbf3bc469c920349f72d8280ac444153a9b30f353bbcd293a6a7adc64336e3ea602b0c8ff96d6eb3f9e29c52c9d329c245f4bdec6984aac7e0a7250595c65799bdf83f09729486aef7ea1d0421fdca6ef56b8c8be9845fb4e049f9fb9783702f214ac5c621b8c69de1f1)
(br 172
(pk 9 34 0xcec6294ce578a32d51af597e8b0350f7a0bdc8e1f619b90bdc0c32e3eae95ed349bac9a528b23a095c533f4b837bc37015f88a66d8699c297b237b8bae9bb3098f445770d869c6a291f9a5efbf0e1e10480ac7e9771b47c59adc8235f14903539111e9373c32ba925a9346aed8d370358da4c3c7c93a6f76fcf653e880ad6e6616788c3e324445fade3c86146acc3eedd34819a88105a5dbff153d7693319d96c6a2c869556e05b4ea12e9539ab3dc326604c31aa2a87c0ada7845652e9a1b90dc6df84867a3c88ae22e95b986049ff17f766105ef06b7ea7778cd24664deaa6818dc26753028042994ea3248e432d9bcce5677e05b775a5c7e14a8b1f8c94a4d1e06a9ebb47a4dfaa7de0d061fb1a3319c20a5b5bfb888155db60b3840cab0a4be47e9b94a0647c3ba14f791ea69353b7ec606a98fd2e9319efd1e57117180204b183e95934a5deb7204296130b19a4bf11539efd206b76fccc2c5331bf4af4b8fc52b7718282d26ef3b79)
(pk 9 26 0x2c297902cfe5295f6f0299ca57ba173bf02dfa9c773cda207e6e65604a579448eed145834b4633f0ee11fa1f328fc12c0874ce5282da266decc24bb36291fbdedc1a5733bb137631f879b3bdff4157684c21aa73f5e5763cb9e1a0abb42e445530cec07d0ba4d1edfa25812954c7902c74f66533a9c15fb6fdefc30528476b75cd4ebb0488b090e117b057b94d18590c99802bb0543110968cfc35b0ec790a0939422e76a54d4c56e8b4dc87331f949a433b5df9ab531a913cc3380567b57c24ccf377dd4325b169377923846f945b94293b1fe10cea5164ae8b0619dbbc32f41f21c8e3f29a137f4e1d9aa694d3147a6ec2a70610948ec1bbff7f11946a29c7785977ed5b773494e14dac95f25590cc62fe99e3fa4734f9c33c20a97550671be2aa47053b73f79ab1e5ab31e12d02b7e7e3d0d0619dbc7e2d04bf4af334483e42ae8291c0d4ee72badfdc9a3386e9c786303c2d5820469e676970688b44cdef1e0ab71d05e6f3cd76e32adee32d519eadfa06b168828be3f0e9e31e6aedc45ec0ab70429a2516653cc0b064ed0c512490f9e3c36fd16ab8423f8bacbf07dc316f79bf61a703ebb5b8a53cd71))))
(br 164
(br 182
(pk 8 26 0x1de9a676eb9cde994bc0d37450ea08ca06d29bcae995f2477391ae61d4dea997bf7890aa8d3d5f2fd3ff55654995e5710bf7961d4c8935609bc1a5565250741fb869877ca3fe5b05c3fb031bc750526ef6ffd4fda0955de826f1dfa8149cf566c52f8a7f0dcf33be4c424ab12b81bde51d14910c58f1148cf5789ea2c7a68cafd97f55a96c4b762b4855e9b8beb121edd68b8d14a6f5128b5165b7be387bd512918b5c6869c129e3ee4dc731c187555c634ffd5d6263a1353eb7e55828a128ca9b874772dfba9d7c85ad20d06499302d9372a08d7b9392544d4fa3de4efd622f1ea9e5b2358aea6a7defd71ff974a6ef478745fb280f9cfff776fcab34de99eb3f66b16a6867ac5ae7d3cda257050d13a4818754e82c732956c237fa91)
(pk 9 42 0x5db5da26d864d724de91dab5881e8217c958ea73dfadbf534bc3ffcb5391f5329d41f2b59d33cae6f29b2fdaf5470d1ac47625557586649d31e7d064294e44067a5755eb9ebab9d62d12ba4b86501031ff749f51e0bde165542b0906a340c8d12e14cbcd95c766f74aec0c8de18ff8597e7d138240b0a1dc7b3604d3caa256adba4606929ff87ed946a67a2c0c5ba7629744de0b29ea809655f8ff834648fee5134d1e17b645eb29c364c1dd3b0b02d5832a86f784314052152fab948e21ffdee8b03c857771e0a9aa0bdf8e1eebf23a5dd6f36272baed541534cdbd58e934584ad98ac2f3cd853497c77aaa99bdf825492bb9eab76c27b93ac5a3ae5391113652a647fc5beaaaafbf4af3d03ff68b0ff8caba062e368fb9fb1d4d234528a5cf5eb49932e5bb2381955eb4ef6c1bae0d256ac3cca54d1b8e1386f79577eb1119153f1))
(br 172
(br 146
(pk 7 24 0xd3e184cc66929a6ef57b682471e233f0a41804b3b4c3757c34d2d4ae827ab77ef56473eb4406b50901fd37a923e7a829aa6d10591c49fdb31ca2eb474cc6575513c2068fdea472b2d786b73d44dee820b0a617b94f7e09f59a635d5865bf688ff5d57091cde9a192b98d2697759b6c09f5ab0329b7e8363cce0a09ebadf9c0b1983dbfa7)
(br 186
(pk 9 27 0x29d51945114eacdf84c2760614b2f159558aeeccb0e672cdceb6ae62759cbab52835ab46551462e38dffec8ee56595d268252b1c45ae37018a4d5b58f11f34cca6d7078c7aa07a6e975da3edc5f3851ed7659854c8e93f724d8e8af7613288d38529771f2149b0f356ac44cecb63bbcf2eb6fdca13f52082d0991d372934a09ec78f49b8adbbde0798103d35a2ef05f5017bc6e05b7269d91e0d9bab08f94124709fec8ac5fbd05e0c5878640b5659da23c968f5e529f76acae0aefc23d70ad8a629413d17d26cb77b34b8a642efeb14cf26f33bf40f5d87517c5dcd5ded5a5d6fae34d3e9897dd10e514bfed7629e58189ceb2665fb655b701934a5971ec720bdb14efc6a37145bf32e5cca148317f858e82a530b7edda73f67a6501c7f7814bcfedceac3d8e0aac9ca76536fdfa062cbf53d5deb66fd058e6fd706b490af5232953b455f4163aed96df94dba576bb0913f)
(br 182
(pk 9 35 0x29452a998d55e888415e58d14908898c5a8c0c3fa4cd218c469444f6df79fbaad56e0bb35a25704b9d4de371ae6e69ee852a34d114dc288f0f1bfd457eee231782eb4da9a79622b7e71fbe723df843da88acebae1544ec2e42e06ddcde9a2d62ffb6643238cef917c45736ebd4c784a79194a2e8887ec5ad4a68f9d38f319a79649eeed7fd01d39ce2eb8d6e693d6fc52c217b7753bd5fa43cbc3ac5a9347ce8f6fc527aa721bf59637fafb86ba704334dff7145d5baccae42936b892d7aa6dbbc6bd4c622eb14b865fbf4f5a6ca7799b756e0afef46d5ee8ad7c717e2688c1c785244bab70dc57d5088bc6aa2dd2685d239655653be28a26fa707947835fabe437b61798c4596d3fd2d95453ee354de732c9b1f0463c73dd8fbf1afa8aee702efd5a4657bdc0c762fe6add12e19ce5d41378a467ead311c27b84ef770ca64331262555757c2fdd37956ceae33dd73f)
(br 138
(pk 6 28 0x3dc3f0d7be177908bef6d5a93219aef47e74efd058e691ff0d73cf7093094d57ab4de48c7922553b8f3c330f19)
(br 198
(pk 8 25 0x528fdaa8b373186e13f7812bcca49ae7963f62f95d961b7575f795573bb26f2f019a9eae71ea25cdbc3f7deaf90bb751ecbaadfa691f27ce498b0cbcf0433cb308365b595ea8ecab5da4c9324cba5233c0852431e30fea3c8453de3514b18930644fd8a5bc0a11d94a5edb9d9673e157d5e3ddf9f8ef30b5574d2062fa6e93aa2909f7e1a8aeb11d700c2e38479b8d57377b0b5cca828b7ace479959635b9ca6f6d1ee1a24fd6e6ff5c65821fb78d7ad8e8bee328867e28c9ab4de55eb4bc3f633388bde9c29334973c152f5553badbff509c35d6d41242988be9b91d04375b907dcae231e651ab4853ea2135ef5392f85ae3bd3)
(pk 8 25 0x1fb108a4fda537a2bdb0a63d4e556a5547a9dc67d672ab5c6f4591dba3194c1fed96087fb678423fed0e14d1fb9ab28b7ee73dd0f1e70f0f05185fb46766149eee67e75346433790e477ec32296ba5c761483d04154fa639deea67ab3ab02d58a4a6cc6ca2ed0b0f73865a27d5bb5c1476dfe38ce516582bde28586b1fd60166a82f5638f6fc154e1ad76110dd910344fe1b4505d5a1ba9d85d2662d73d2e8f0d7f6f71ab9d4ed7412389fa64db9994cea68a08cc3e18b5a2c223d9a98a7ef75210dda1e3bc8d4e42efd65b7e57a9a49f5a22933b0f2171f29b63d51f4882afd4f))))))
(br 176
(br 182
(pk 8 32 0xb61ac54d6eebb2ff2d24ce5791a64de0d518efbdaf8ee7146e628b1bdc6166cb824cbdd9465617b22c7bd41740b99c2211096de8be52b74c83e2da56179dc1466fa413872c9906214a39ba32e5ab85db99ee0b26693e867cba719d85188e46920c06c631938ec6349afc677a97fde4977a98671fdde574931acf1acecf25b2fd7334819194fdb06e8edb90b9e57c243aeca6ae9bcfaaf89c765fae663030733391af949f3b1c4643c35ee43ae5743a2fdbd3467b71394dcf1e4a265bcd54ed2bdb050bc8efd328a58c46ffd8764f288f315d6415b22a0cd16d4e4a095bdce27b7e8f499066a9d15d6510a56dfb3ddfbf5cb0ef1c06c2f17ea33f)
(br 202
(pk 8 28 0x52bdfac25b4c89e6531f5dde43bdde94d35e2456316f94c7a730b2cb6632bcd6997ec15e29a318a77e279f8057acb21c5b14ca9a27a627d72a6e34a746036ac5afd0eb9493ef8f113adab5bb948cfa09050fe6d95e654d7bbd937050fe7998d34a5961b98f5f29b45ba7be13f2d8be693388a9cf61d0d6ffd43190c649ee7bcdcaf054d53dd686219e7e52cb18d09eccee52988b1c1629a4eb9af4e5b078d761319a8240cfdde676ac360885cf5b8be82e57490c5a79a488774536794168ba45b84b3852ee8c82c0cae3fc22730a6851bc357e17d24f2d705c98a52213b097ec629e53de4936b293b0c6a546237ba98a78e10d32463b4e10e3f296b87ebf34f7852b98dece6e9129ba5ca82698f25)
(br 146
(pk 7 24 0xce0f452921c3a3fef124a38c24af212eb92e161e75cfb76278b779e925c88d53782069a849dc6543032a55330b9e7d631a94c2907c7816053794da15a682da26936de2f767df82ce137a3fd453a7)
(br 186
(pk 8 24 0x610a585737ea6797e3dd59091dca510a5ae475d92b363399b7ea67b95ae73cfa99e32230ac32a1c7e77e39d85a2c87584ca337ca4380adae1161c3c5e378a43ad5b7e3b1fb439879fe04b622856bb4cf72fa80f7280fe7a99323f6fe080af7290d3d6fd4ec2761ddb96c81330243325a22c80ac212eb2fc0dfb07f040f17e527612b7f8e1ffa893a84f3f0f39e84490a7724eb87e04bdd8e1adfa9ceda23fe3b8bfc261fcf23b5f020375df5bf2d8ed809990dd94c753dc309d96527505bf57e22b71025b5db5dca53278b613964f7075c2d735336fddb89e53378b5d6a71179)
(br 198
(pk 9 28 0x3f5ab1acb6c777a9c75ae288a3fa27abc1294a2773e18bbccde11af8e29533d8e296497eef174959c17731b38a5acdcc23cddbf65bbf9c12dcc251d778ba6adac78c72fd4a3d336ff56639642972caf7ea1c6ad4a225317434d584af21d965f6bb9ff614b8e279990f0acdfb9e0b36529095c92d7e7050310f5908a3a0a2cc31ddcf51ef6cbf35412df1cc7dfa9dd67eb9cbf7b68562ea0b38535a53a1ae6fdfb8acfb8b76721dae4a47cdfe39abeb10e9c43917ece7c52d82c0cf258562bcaca7513d941ee3476424b8444051143aba52937ecd54edffa8e3e4257a0bd40c58699e856fdb0bc3110204b597a8537f8ee79fbae289498ffb5286794ea2d2d86111779e96c25d2196bc31226d9aec33d248443ea4f36f1d9f98efd1d81aba670cf1c2b0bd45b2514a51574b6c05aec2e66593ccd598496623dc2bd40a4a79a62536676ba56c2e33c5b28b1d2757bb0bb5c9e6137475fb213a75cd4efc775b7e514798f4e12fadb8f5b7211d8197e12d7416d7357ec4e3f13dd651291cf06e3a954c75)
(pk 7 27 0x35dded47679a566bb39981d5de76146663c23e910ecce5fda7502a12189c7cdf8c9876e31866c659dbc779db08880af0387a4c52421974ad3a9a5315b9e6f747aeccc442b0d8129d5ae2050c4dea6c617b8cb02227d03d111bdcf531056112adc879e33969affb5f91d1e82e9481731b0f034cf639e692d1308ea95acea73d4eae3e67309114a8452a185af5bf53))))))
(pk 6 18 0xa7e12535229fb9d161fc1575a611579147fbf19c09259309519a7ee11eb3dccd817e9f56ef6d621d75a4c7fea0fda8a63c66b7a7))))))
(br 172
(br 113
(br 184
(pk 8 26 0x7b7b75dae70947b7c09696acd4c653ca53a19e5d4237a09df16f9cd273ddbad4f6acb72da74a419e63d172738a5be9d3586796c4c2d9440de8fc7ba3c667144d26ac731a74ce1349a3f7e0fc3b6696d5b91dcb7fee614c4a91a067b699cb60b4eb8cb1f78dd9a42919163f34299306fbf0d467b9035e9a42695e137e5b09025bf4e9a5b435ef1361ddc76e760edb6bdc5198b0a748984a2d14ac69dfd3872528a9d0dc2dbd059d33a8a97b5785ceef6395223d387a8e8b56a4dab53a7416e751005bf0e9726747a393b4ec72d8eda48f396396c0787dce0b18eae8830de8bfe31a69a9cac83c7943f7274093b28b1c6beee73f06b4cd6d173b7cf251130a7b91b69156ca27bceb099c699744d8d44d2b0dd7)
(br 85
(pk 8 27 0x37ea702ddfd38ed8eeb73cbd5a1ef0837153a065149b1c77b44eb9d71c7db30b5dacda93079ae3b0d96ca42927dec4c0dc54311d4e0994b5c5a3b69b9fddab16b521e09452b6744e6d3b4f8bf5106edcce03fdb06d08a239da078b51526f6e6e17f35869c4c7ded8ba14eeeaa8b8c495b888e22a3d6476f6dbe2d8e645788a53af75b0a4b607f5bbc420cb716eb89f5cc5b8a979c4d41f2e353dd66551c734f56f4fd1ac5faa93b8c32091177b7c511b1de16396dee7b83694e181b7e61515189096c76c77bbdbe73f)
(br 74
(pk 9 28 0x565e9daa9ec7e195388dcbf439da53a56c04769d420c0f39cd65bc2038f1103684118dbe883b1bab31c28c7bf1c97ed33da4dde07b0a3da4e30dd72edae0f82915ab5853e5db9e95bd1dcf6d16f9391e47bd4f9c95e431ef09154575229f9875c723701e31358e79cc27b0dbac0ce4b6ca691e8d11ef4f6baba756611fefc0e63f6b83c463d3683528888d7e4eefcc5635ab03dceeb5bb5f1c234fa75093bb4e2078bfc2d7349d615bfa7c63e185e77e6b035da9d1364563c81f480f7d3ead29e75261b3da3c63032daec76193db7d1e097a032d9ec14a2190258f4443ab3864ea1d70f71cca8a98b09edd360636d4837602e7b0aecb6479e4367b4e9acb6b702465bf63ed36adf44c74211833f111b70b1c28794eddb8dbe3d6305a70eda43f3d9e939765d8dd747c9f3186f4d3f79239c61670f7c279d389ec36fd38a7c1f16a174b7da219eb71db09560913b8dde235b3d88831cb683dab119ec687fa6211af6b7c348671169ec0f06eada63f1ceb88c6ddef4fd4f8240f4ac7722a8b56e3276dc7e74b6916fcd20b1e87)
(br 63
(pk 9 27 0x6c8c132385d3f9a5b29778ef2e8323e286ee722a8b7ed7144868ae77581b7eb76be388e2e82b5dbfa70e321a8e38f49c13d3e9cc60d1391698de1741c78a223111d81bdb2757c34d2d42706c7ef89aa2363db277b09cb7c723a9fdc2709fdcbb8f3db4cf436b719e2f97ad7038b1c44742e8b4f9188e9d6ef6c765b8a874731d8fd4e9a92d83eef6d4bc6d9f38eeb7af731f7e21911b71663db837e726feb5c3f16eaaacbf4a4445a5d759bd4eef638f545ce16efdaed4bb74acf4ddeda7477bd6753b1cb66b0d6a445d7140aa7693bc4eb771977a29a6336a13acc74e7491061360d31c0c36f47e4c62963ead06a2bad45a024c7db012f4c71a1f914e8eed1211d91e680edc0b5a23f068415bef711a706e04b57befc73b5af812c76907627068b160f49cad1a099afd5b8b4b69bbbdbf34a6213291aeba3e0d02c789cd206ef1da2cf7ab)
(br 52
(pk 8 29 0x515d44ef7b529b945c6bb6384f4e35bddc9f82ca71163ce96d6e5a942393b0ed4e6a1d849443c93bc4f672e30ca3c369d1db1a6e8ac149fb08ed6f13604cf784374ea6ec753f4835e13f0e62578416af88a74d6a728adc84769bbdf681e0a34e848ee747abe4dda478481e4643778ec3f5b6106055bb6b4b566d0cf1491590f2dba43295b8c274222b7d71ec37b1de46b5161ee19088dfa764cf7b4e9f8183609dcf0da1a7d398e63835b2288dc4431b4ebbcf6630c81fb41f813766fceddee3555f96c279784e522fc2853ed898d7ae6122356387e0da6470151d3917ae078a7bb036b93fbb564bd14266bb5615388b48064514796ad5c7a1c31a76c186deead613571ad48d)
(pk 9 30 0xc6638bf512d9ecdebe425ab0de525b0dc0f6aca2c777bd1442d71adb1dded11a02bd6b01f1e6fc5255867b567b5f21ae3a78637a2fca50905fe17ac76adbf95837014edbcd8f4643f9d3da4d1ea79560e68f85272df826ce1e8dd9c6550dc361433c1a32a78c6e580a5c43efcec3b39063df705fbd35290ff7ee76ac340d8ad08840f479567bb7b9c5d23c1b7e8e4d4331b9d2f847e7b4e9808d57c09ad35a4dee195d8ec1b8870911f7b8e0dc7b09fd309ac1e8f22f79a20c7adfa10ec67ed1a88fe12114b56611ac5644191e84ba52eaaeb2381e6ac76ac7a0d4f393da3dee2973db844217a0947c1ba2e9b26975bf31cdee47a2d84e04c26fd8e7eeb0fca434c25dd86e76ac3b8877a21773a7c4c0ac1fb904545bb8ec5b059586cf61a6c252619e1a6710d6a3d7e3bd6d2b4e9ac4476024096a8a873fc047ad59cdb87e0cc70df71ea3da9344c761459a9bd3a514ad6e87d7))))))
(br 145
(pk 8 28 0x34484fad76ed38255a66e737cbb3cebb916451738fc12ad337bd7c9daa111ca8b755a2cb9e9f6324d2f34b9cb6ddd2ed16d7b66aaf8263988dbe14ab35cc6f44fa899dbe9d3d4dc68e434732f1ccd26d534b6abe339709c14fc3942f4e73d57c263f49b1efc4663569e45a3f6d4173a5ccadfe942746a31458d2fde147bc7e86448a903516fdeeda76216b84dbe43111d9de14ce46f7eb0a3bf29d19dfd6436ee977bdb81e210cde3de8a7935e7fac3b4934f4a5d040c374d4bda2720a0323395135eddedb4a23ab)
(br 153
(pk 9 33 0x37920aad169c42fa330b3b9c718240123ba47a5f13925a4275285f1b498ff7462e522d336a149e96c3a8be9a8b23353b377945be730a750b919c11e8b66a136d90d44f1232948e9a510d8a53281e474d9d7e81465774e4c45a1a0790dba6773ba4a50dd07dc0d168bae4655b416117cce1373eb8796b04b7cce1b6896cfa6a9313bdd7669068ff5d2b1ded35edcc09ec37d608c651ad290d597291ca5335bb6c7e6f0cb7cce53962743bc29a3fe0926a334846375db6da9b8f2579adbee7058b51f2acb690ef1328359da572b5d16c282276eb57ea9c7fde0a7b1f944cd8147c9ace97919b9b368ca9e47cdfe73393ab78472dd09758e46aec5f4981c5cdffdd290b60b9d4cf7e8ee0921bad7607a15b8fd38e103cecddef0db2c19b6efd3bf4125590c762fbbd76eb659a4528e5c198d8ec89ef72b9cce2dc26b288f36e72aff94813cba43b546295de7a07c988cdf1499c4eeb4f91dc32516bafab0ce37f8c6776d4be454ce9bc5f73ab564e358cdeb93a5a492736e11ff7dc97ddca5d6510dd041bde5bed8f)
(br 161
(br 143
(pk 5 22 0x26997c5a54b83f59175146b476f945bb9be8b0603823ddf8d60f147696c47ce9bb7437)
(br 115
(pk 8 32 0x2fc0992e477788652ed13189f6b8c761323e17e0db96d4701fbb8ec3a945bd0eeff9b5a847c0acead862d7890865c6536976884dcf0621e46d834716bc4792cb8cc6133550244f1461eed03295e2e7994269af60dabc38de45a2cb9552bd408889c790613e70de8eba8752afa2c3979e709918ed372be7f2ea23da7369fcd5ce21a7f063bdf0889c7613bd6f95ed103a788c85ba219105ad06f295a28eabba2d11de5e213a89ba266d802ad048ed166051abe57b302765dd6fa9ead3784ee427669b8884fa22d04abe8b232bc77bf0aa3997514d7ea67829ecdb7884c65dd2368afc32e198c27226e918d9bf03dfa72b25108eaf606ea6b8d9198c87818b7dc6ad73f783623b5b7c0c3297391129)
(pk 8 29 0x144d79a0a6ae541564dedf695ceddc6b166f4d288669cf5fa8b4dc3736cccd4b6acab576aae1a3181f73d2359e97df80644a282f6c8ee7631183fcdda091eb5fbcddca2dfc790cfd07832f73b045c82a2d312323fbd370f40fddb1f2742aa80d8c27790d815aa5c034befaa9b62041f464b9956c236bde4ecd2e803dc90203d813793bbd35cd82759e9b9ee04cc125283989e7bc588172b588fbf07bb5834769567a5ed86c624391bc52e2303d7593ddc79050dc529)))
(br 105
(br 217
(pk 7 24 0x1040f6eedd34824140c2cb9c8dae7bc26a4273c731d89fd7b7276cf7cf09c77bf2b3ee1ce143184b6e772d773c4e693d81e11e103dba431a03edc202d4a33e4dfbd012e772275baa9e515bf35c1e5a28a9caf0d4f828ff909a9ed2b4ea08ecd2e76fd8c1b3def0c6dd4ac0f4ed3b7e3b5026b960365bbc340f8f)
(pk 9 27 0x25eaa01f4ec32e4bbd8463e40dcbd54120dbda3e426db2b58c695c90101f7628a9e4dee1dcb742f41a067b5ba5d553e80ba2a3184bbce0d9a4f5ce1a061df5da80e3cf7cb1d86b72ab3a09457b49bdd762749de52bc8fade5f5c3637f0ee9e89db7df836dd5b35c687fce4f43446d66963256b72a79c5b03dae44c5c26e5604bf6fb9cd6bb414dcf63c76479ef7b2cfd2b3852e74dabf3479aa55613d8a77c79151f3e5652eb6539a585ca5b47952d72e83ff388f2d476195f358726b33b9edd3d9d125c9e555cf05b469c8f96dbf10cc6a3847b6e24d2675760c69274190c89245a430d30d681aec1e78e5bbcef8f1deee01e113b9c0f08ba8bba2026a07985455f34a4cc63e7b4eefca901dd80e6dd97110d28eb812c63ef47623cb47917bca777a6272df359a4fa0d832adb9a81e224ee137fba39e72ae5985ec0791837be3c2d39d709b3bc0cbb16ebb9e0d7acb6fc202008b52e9384539f5bd3a06f6118f274376e8f9845f5b9f52b3493bae7b351dbbcef6bdd872f6dfad1ac99ceb968223b2c1ee72de3c9e5d9cb0824f407bd96cabdedf658d71ee71df2977))
(br 141
(pk 6 25 0x12726477cc6271014e6bb7b86c1aea8e695b9472cc06d5b55f270e684cd69d29416fd6eef)
(br 193
(br 57
(pk 8 33 0x433b85267babd356e52a7cce7b4b8775467e9318ce5d0985d4eeb8f129794bc9335d1dbbef9840f2ff4046e81ebfeb05dc23635dee297bbf13b85bf35abeeb1755a07a5ed7d284e22e14e62f90f31b90d4bce6d3756aedbf3e8ed5f2189f3bbb7e979acce1b1d95eb775bd5101dce98de9489c45a509b7cacf59448e9be5987564bc97e11d9569b86b2c5f1b8df3ce109b02e89d52314cf21cbf23b2d555a93e741020266a5290988adceb6b0bf299a5652ea20d2886f9d8168081e614575eacd5efc72f7116ad545a1325e775c4de782d437d1c445172491b02b8914bf855a6fe5e11933e8f5a8ab49d7c51eb02db8f72c9df7a7)
(pk 9 26 0x248a55a23ab4ccbfef45b5633e747c8bf8a1741ecb1ce665f47ca2b51dec704454745ab5443eeea49aeb8a2cb1a35099eefc6aea9be7ae54e9d2ab386c8a15966ba3889245f57c35ab738ec180fdc0f3772381ed7393c83e0b4ac47df4f80e696dbf3bdbba6e6a674f93157b7e6ee0ff12289dd3d63779d663396c5daa9783b73811ceac578d94c988e933b335db5fc41213319e43971eb5b8ba0361d59aea282df847c27a61dfadcceaa82eb37fab8a2694e589bd629ef386136fbbdeeab4e2b45267051d889878d7eaa43318afdf34baeb73f4ce22634729f7e556ef96033596c86df19e6861a10191694920f13a286e2acf7080ccf4e1ab0d4ea249e5d64f711f5c0e08bf339272e474535aab5fbe74a71277432e1b8c778433ac94bbdbe778f41a4ab5a5631baf47b4e5d4b9ba34dfc511e4c29d58a553f58727b855a8aeb6ac1bbf5102584df67046dcf7c9ae093397ce137fdcc613184a4d4bf35ce93714db8529d04a084dce49b19a8301675a27d4bbdc0cd5d6b7a77b))
(pk 8 30 0x7199dfa274e9f4c3c773c86797d71ef951609e4deb771eb184c7b4725dc6e2524deb4718da2dca63ac82c367b70d67b18aea43bf7563dd71109a75bb9acd28c06da9491edc57e1332945b7738bf45f56aecaf230be636acd6f53a7d11032c7c8aeb23459ac76ddc453a710572b90760a1b1983d3793475b8f70c935d242647d280c4c5e4d440a64ee9a8b78b91c8cab01e0cd3ee375ab03e4da537544972fbf5ee7d077353e43affab5ab7b9541e133c94adc936361be504660a637b69a7d7193a0c0bbe0e649b89846c93d66b9127f6b88b4ab4d427fc28e6a0f7b80facade9ceb4d33415f206a7114e9472c9fd27cf73))))))))
(br 182
(br 166
(br 141
(pk 7 22 0x3d52818fcabbc9bc6697b853242a142194ee8dea7b302f3cf30a8ed976e2683221543c29e51e8dc8bbf14fef8231ba5762709f1765b94cd6e1d6d1f87f05a82ac6e334bdd8b86b2d256eef25)
(br 134
(pk 7 18 0xec3b671e9524e121127091f8c87bd095f4e39305327de3e9ff38d08c2fd292cc297b0a0d65d3c4c919a5c6e3e8ff3c7a7dc78b358f59cfd694481a6e33975b4e7939edbcc177f48fa65866274c90a4e6ded99a09876d88e7d8e3962faa53c54e0643c858e896ee825f91198cec4c701fecc4d5264adf4f60344f488a48679250f6f)
(pk 9 34 0x77c9b749ceea92c5dbf70c8f9a99b1ad68f545b4cb7bd883bebad95aefc2328cb84bf5ccf7d722c9b68fdef33aec77368bf6f92b67ee38bf15ef5a924e750bbf2499e9c0a36bdef3e8527ed6213524eba9d85bf0d7bdebdc99f76e23398edb333e3e94e85269b819bc42d4bf01829f93533b72c4c69e9a2561749e6660a6d8fc3f63afcd6b76fd24eea834d206da7b7bb01379d2b9bdf9e3d9f261ad2638b8d40af47a0db4f6f718f8bbbeec39bb7431d40d5d9aa647685de6efcf22e4337abb8e21d82b3a565b38d0c205cddf0110e39d2d66fe3e1dd3c06c70c37a5ceb487b9e7b4f962f62616eb08ea9894a43bf56790f6eb5c4ac7356ff8d4f3da5e9356bbdcf0d37b0162ebb3b815fa1dbc5808b26f39b53f09f8345b3faa58852d8adc593b2da7dde7130b7b0162edb075602ef5d8e262f6312603549888c4fd3f050eebbe78671d54a4e6d1491f309d90f11e39c635e65452814b88392ad38c29d237202f843cf1ec4d43b9abe8554edf9a5ae19ec26b4f0679ba77270bf7bb89bd16c2ad13a137e2a8a86351a8d6d1aeb9a433c4f3e8a6ec33b8cd2294c54edd3cc15854aa78fc432738fd8b02e5b38d7ee921e791)))
(br 153
(pk 4 10 0x3383be29616ebac548ce23f)
(br 161
(pk 7 20 0xdfc1354d232894e42dfbbf1c82143d9ae798f08cb14c73561ad7ea940c86c20a9a5b18f54b7bf0cf5888dbca8b611c72d1458e5b4490c5a6f31ee8a46f5392873b5aa14c56e894779610bb7bd9bfd68f)
(pk 9 26 0x2482c29cb498a9297ea79cf8c4d58e4ca895e28b184a42b76bbf585b6687ab72a49aa7b31c95ca07fff5170eb7ee1a4b45363c5d63a344956b7198502c788495cad71ae12abdf39128f6391e546d93a69df569e0a551617aae514b86b17d0c79952b186df29ca4aaabf04a873d3383e97bf45d22e990971dbba2adcb67c5bd573c4921f548d2f78b6cc8ba55c723e55e527c4bce7d16ad98e3d12a2d9c67e57b62e8cc84ca2a2d055f9b4cf088d27dc2af74e3db5d854eef0763e098e28a30cffa4ac5cb68b218b4638965bdcab1ede1454f55962d2204e54524a129ee2e613b852bd4d024947ab697a2c686d94c918bb771d57dc36d181f2fcd6f753bbc95252f052d0c5cfa920a4aef2db5d85c36fcd4aa1732510ecf843a312a7f4ad340d24a26ee8e1d0aefc09c5dcb140ed50692e598e265afb994f304b745245a7036122778954ebe423b43a8b048a45a24af6fdb4ec2e82f79a85d225135a7c3a6d831ee235dde4663a8cfa15a24de0f8aa719f9a158f14874f6f1eb023e722994d77e39982bc5a79875bf7bbd1171218d348aae3ae0acb14b098cf68f1aa3c340ccd4e5b3d1db1c3aef82ebdf))))
(br 192
(br 166
(br 141
(pk 7 20 0x5fcd8b494fb1889c8b88eef22dae9aea529baffb170ba692fd59529351576ad4913b9e693e869aed2dc3bd36c37bb77820ba856ddd7ca6f6e8a149defc6a1b8ba9a8a44b71483c696981e061b731280f459620ccda6b9e3cc6ce90a03e6e9f01e371538b8f314a940a222762ed400b8dcf0d13b7e2905989eedac5d6786e066903edc3bc9de9295)
(br 134
(pk 7 21 0x4419f4eef04f62f5b4f63d929308837bdc6fa2c46e7afd65a6e294934a7f1ff7781dd8767d6a62e84417192a456d30ebbcd20665c9f18f5f482f122709535fa0b033ed88c2f62e37b04b63370d78cfbeb0cb11ebe8817055eac40ddf8e3eb1d4e7b988370300851263ab9b4c6fdd4d26fb4434ebb1bcab7e71b02890cf5db011db520905ec2b1b)
(br 120
(pk 8 19 0x2282ccafd2e60f268776a5defc0f45616dac8d42bfa0cfdadd5cc0fc5c14f34bde6c0fdc33c1642192b3765cdc71c2e9aab26941e5db4bf516c72ee7bb69bfa71bf1a373d9ee93ae06c3bb8a50eee2920a7e9598a07b08fe37bdd537e1d0ed64bff7554523a0a9daec271b48bb909764e6d14c9f3c5ce4a9c9403ca54e5294e0d5a1ba0a64a76a149283b8e6b9624fbb0695e925b5d4a7f2103749970cb8770313af96d357d)
(pk 9 30 0x6b8374c8d004f30d801e79320f36a109e0c27d680634a4f6d321db5ca4d6a79aee8d24a05a711ce7ebbd83f82bd30f9929b74b290959f74b92419a53e7beb9256ca26b9a8d03d0465df882872cbf2159aa669c9322d3933ae07885e80cecaddfbdcf7b449d7051dab5bf566e677926f7036d6fcd46e3d501442d4769723a4884657fcdfc1aa356910f78fa7bb429d7b71a5b74c29de9bb370d3cd80ac47bad77c9095a40d4f0ee51539e52e7b2715a93ba799cd8169d623b5cf7724adcde7173d3162e06c0562798349f694fa63d421bc20ec597a1b63955bb81eb3d163b1dc372c4a584588ec1cd67b1cee5b0d8db62b3d4fb74f909e5f94a0787517c69331d08a28a469a07d3b01005e861654d03d142ac4846d64f1c5c250dbb36869a4f6250da9de610db830f46198f5a6f49a9eb2dd129ec7606002e7d6709c49c1dbd11ca576b71286fbc212506ca4b67b09f680f1a064ce3926772e06ea76e86b089ec75b9acbeb95))))
(br 156
(pk 8 21 0xd43585136a5ae7a39b7b34c3afd31cc8d4013d063d5b1e4ca099b8432ea3525a269ef29c29edee0d6adfaa4049691ed494ad7413ae9caaf6555f8541643e1b56a91e475229c5aa91d32852c48a5ae6516a54bd6a761f11bf4154ad80e5cef018eca94ad124c290a0b5c0203a76a568908a57b5cc55818e11e51cabbf0763dae4bb5f68b45fadeec50de493b3cb45cf7b81c56d53bbc09d36bb87ca6ac54792d9b6890c8a4352e15ee78a131984180e9c2b1e15ef25)
(br 153
(pk 5 21 0x479acd05b44faf7496bbc4a4df0adacb2941bde3fe512db0adc7ba723)
(br 164
(pk 7 21 0xeb1566dbe22f75fbc5be79b5cc76553b2d2e47aa16e2957dd2e23fa15893c518df7ac278c5093691ae66523a2dce8900f7a7734465a92dc5e18df53dcf2e83e1fd3f81652f13c5becd9b517fa51778763c46077ddbe47e28b44a943b29d32166ff7e088d841622e91f4f34498ea51ddbbba48fc34125)
(br 176
(pk 8 24 0x2dc1e43059bc4fa8924a5bf4cbd17ef2337ae3da38c2f6a76590d4a151774977cd0a454ec14bddf25c29394ec1e6d49728a6dc9bdeddc463c28afca94a997a079f5ca2fb5d5a7b24e4b7f5678a640f6fb288f0780f7b0441c28fe70ed962a65295e29f3cfb812ef294f30c90c767d5bb7c5f729dfae8222a773a5dbfc70b461510ac7ab6bbbdb58c43fa3cd4d5f290c51c2fd36cfa0b4cbc5bef77398d4e3a1454a8f90ea5dcebb72b5c8ea77b9ed0ade253a82c3228b1d8dbe9a8c4929486cb114981bcbc4c60b196e6c625fa080e9c0bde9ac701a9c32529ecf28e60b1ff213794f6e5431f0f5cd7ee55b25)
(pk 8 28 0x35e7950e82d263ccacb3d1ff6fdded701e102e9cdfbe39d1fbe935cc55e414bbf058d76468a255b8f2a20741b2dbf22c2dce2ee4142d76eea777bdc0603b12a0d4c306d7219300c4a528f07854d6158f9a1280c4bab6bb297614aa72a127d1c7daec3ab7e8e915948ff7b723c14d54ed7616ebc4d77b31a2bdca773dbed0cac65ccad31bd95759f404958f496582eedef1ec74bbd722d3a8cf8e5055bb9efd3ea4d8756ea6799b9f3cbdcd5eb9bd0ac0f49416d5b1b54f8f23294ed0b9dc679b45cf4ba5e7d055ba2b56156adea0b95ba933367903c53a339e340aa5349e43a2fa0b94fa4a3d28897bc51df9175dbe3b11c7))))))
(br 72
(br 232
(br 124
(pk 5 13 0x36ac584b18f151c918dbf41f3db56e775b1c0f)
(br 164
(pk 8 30 0x3089c7195350dd1df1f7cf5c7ae492927ccc56c3aac8ab0bf5169891d76eb17555ce8919262a50a805966fa7e9dc90872d6e744888e56c2406eb92fc25b2165b9824f8a9aa0c79848e82eb3b3c786394617ec7f14c91dcf0cbdb557388a0928df97148aa4bbca2e1aec7636138a5261923ef6c365b6382dbe798d4b6611b2b4ab9718e72d1e4bf79de8f61149d9321d63bdb2bc76bb4786c8edde0b7e6fdb4556234bcc0c4e926f83c8895e2ee191f138b28908afdcf1865b4dd96ef129ea11b70bdb21638ab4a2da8a3c6547148cd8ed59d)
(br 156
(pk 7 20 0x5253953bc440ff4f6516fa7474ee09ed62d133303241f6fa68c6e6dab128f44ab168a9ca85b827b6f9ed51a910be2a122acd3d98ca287e1758474d21bbd6234b34931cebacf6097ea3)
(br 60
(pk 5 21 0x2ac90307d8b9a8eccac74ad7672febad3e462a72220b78a2581)
(pk 9 30 0x10f9d0583e654111b16fb375a2ccad34953945d2194d1c8e58e6fdad1b0a499ce8e5e49d4ade852ef116bb0f059e585be4ecedba4f349b11d9ab738487b85af044ea11488e58c79de55286fb3466307d1f074529081b7eef6b95f041f3d605d6c7233f2c4a54fbbc769b83ec2e831e3914ae7c28222f635e09ab1cb16fe1759c964e739478a5bb1496ccd98ff44ef283ed32382c8ec16f1c2cbdf3911f02fd0785d538a59ac2efd2d8645b091f91f336631d994cb72c11e5cbce1c89d4def9bed76948666c841e32f583ccfa948c138e6382dca63138879d3f4ece5c081e5b988871d8258efd2cd509dcf21659193bde8f14a3f55032a4fe393fce7b539c8a5224a0c3bef6d62923b4ac2742418f9d3c75628849bfa647a5fce21a5e4778bf58e61902e467e288dfe7cebd98fd60e5aceac52576c3dc33c81802dd3dbf4120dc72265cd088e6f0bbd341666427b0c8edce4aa51be74b9330a8482c97d7659bfde2930f3c8953b629242eb37c88ed4a005c528a59d47c52a7c13205c09de6daee18658e958b2a53b8ceec8476204f6164249f93e23b64e83cb5367589)))))
(br 212
(br 164
(pk 8 24 0x1d81fdf23bacca1d9854e5b0db36c70cf88df66de98403c017df1128826d0f2ab6cf123b7c369787f37e9cdb175fb878c775a9ead63101586ea703cf7c5bebf1377e6783b0fe174485b190d8ec2c72b6f88a88aabf512df8f1de368f3b3d4d07c9ac47c43fb4caf74a2533d4eaa26d5df36d4a47f0c0cbe26b3b336aa52e72111250172f6ac0c1225016e5abc27acb77b7e99ec3c8476a7a29b6aa8f82295cac239df2dba40d26a7052e5bf2596c71cd3c4a13c781b87bc72a72ae323cd6c472a494a0b5529153bf69d8f77e2aa95e247c165fa19d)
(pk 9 35 0xbe63151b294fd06e31cb5abe12bd8e69ed15893a6f27249d915a4792252049fadfde0fe7508689defda0e8f31512b11169b9d326307cfd1dc1f6f6aeb23d26529a5dfe20aaafeb281bfda7108220d4ffa7b8218d57f5e247078d42c2bbedf833ae2d9553514a23f24b372a9c826aa76058fc5fa0dbdadc6a07d0f738199894f6dd15226292e0f865e60e58e24ec8b36d559b2298cf74e5b13305bf1528bf4b6e73dcd5b81f18c6f02de0eb6b9c3278a8a5cdadb45a6a9dca7b5ba947bd31541b79f161ee198c1b9a417b2191f7397eb765187afc1e06dbc2c5a91b3306fbc55ba03e9cf11fcc407ec31be5e0db3637bdac499aa6de5df36b7c72341f21ddac5f9480cfd85cf6e3294c086e49312709e562fc946f1eee86786d98a54236c54368f8343bbdb13bc258b5b069be3adbca4bdbcee1256630ed62a72103358ee193186b6a4c87a2a496e7442f4e416554df7ce76f8cf3bdbe25e537c1f96738df0d414cf3363ba49ed509c7))
(br 222
(pk 9 30 0x73804f6577309dcc3be14dda9c4a1963bbd25343febb0cba51e933a6feb8516da13937dc64476a50581e43c33c25359ab1ccdb2dfa078c5c240f3968b7c25e747998ad09335dcacbb4223d7748c2e648d72e7c1a1ddcb7e295d8c3478a91f14dd890ce9fa78d882d9629b7b22449633a19ec604e2235a97f434f3459d5883e190493adb059ab2dbe2c4aa5d4ed79f1ab5f9c6ef760931e386d88ce83eb999b69998682c0f659e432df45c7731275be7b6b90f2b782a8f3cda2254c53b3e27018a2e66d723e5f9fa44e4de0b318ec33f024f9e235e736ce90f276b5abf6ce78f22e47d14c362e90c8eedc3f7296f3eb61c8637384773cd35de1a12955b8d65c0645c6c0ce8ec1d09094f50c1d0f91e47c5b020eda96fc3455ab8a4e917175320f9e70f11762e9d5b0fd6d94a9aa7452765dc998b7deb76bb563b04a33f48ccc4576f67e86f749e6226716798a6307c6da1cd535a67b0b228bf296758121a6b28536c7be3603c719178a49764e9fd84f67442c76e8580b47ab0a49753956177928bb35ceb9daedf9f02c8aa506fc47a4a03f6bbd12e701fbe9f8f71)
(br 202
(pk 9 29 0x14e4a7b53c35df04a6c6ca53368ade22fee2e0ee046f46b71e70f75b2c0f638a2b71029889533c33d2b1456ef23c90e6ac768a4d14a553d1e5fb78de0f23d9b9f30f5b1aa48f2f68f861f8b86cd227f0f970059622437784a2e048d46f94b10b1d9fa729291eaf26f048a823604f3c204a23205bf5cf2fd2f1fc82dfd3984db528f28a19e9582ca23b911444b967887f9a3586c16510fea3173c8240b183a82ca0d94acb61f8130feb052de225b61eeb73dae0f0c612791dc32d768a5692df8ec33dcf294f71c6592a31e5ca9219e2d83c4b3f546f3cdad83784d6b1c0d2e27f165997d213f7b5c294ee30d095ddc6008b72562094a5f6cbf3544a0b1cdad67647cb12aad859e245c44bc366375b96989dab15f553f8f17107871c71a95ac422276a39a784373cf0a9b70bd1ab2b1e4786f7e35eaad984ecc3ca04b0a3fbc0daa94a651de13f2c4e2c29a8cefcbdf)
(br 166
(br 67
(pk 8 24 0x7a54ba5bcaae622c722efda60b1f8dfbe22e8f0d1176f34b95bf4c8958e3a4bd39bf37f1f0447cb9e5a6df8fd05bf341d37b6cb114ae4d4841b6d72ac51e52ccf1d8b7242bbe4bb6a4b7e451843d316f336c60d14865be726656914920ad925e499ec63f72d504687bdbf4307638a1a79ace5be5bcb3db3db29492dcf87137afdcaaa9fd5a8a92190d2d8d46d62df1a9106d8cb12c4a92e1)
(br 37
(pk 8 30 0x4cf232a2219334913b6cfd7b08915b59317eeee4cf4244b181b464299e175462e755652f21b4a276ee825fa9bc5c95b36c3c451b0b0631d8db9888146dec3c8b89f021023b790548d517e35caf2cda2a23be06910db2cfd728bcf06d6c72779d889e637eeead2b6495628e59b24ad877be1511379e93b88e22911dc8e244f2fd658cf0ec3b2935116fcf365a4d88a6cd7945b14cf8bf6f96c3fe369583ac6223d6a0d9514a8953c458135451efe91f3f09cf6c4dd3d56aaf28f4f64295b948fb7d622711db8447d622a1bb7)
(pk 9 30 0x226057e97aec32d34b9176f63cc41ea657ee245d2b2e7cab64c4b0c98ef9317983d3542f5586f243c71e79310b23cf6c48f4ba65bf89185316da2a3d2e4c42cba945dbe791129b1b5b82ab9b09aa629792f31bd2251dcb55861e975151e226a8b83fe38989774dbe8c3ce39ea679cdaa9ab0a9405e3874c6470ba8cf24357984dae5d2b171aed26038f72adc4a138890877da0b3c81d561a494f5d9eadd2477ef638c2ef53e62d26647bdb34a4b6a4ce5c7c98afc327131a24ec196bfa3be620b21b69adbe6b9635616d6faa9ad8e16ca5276fadcaa4cf8b70d9c51a9453586351bdb6714b86a48e2760dc521e69da91adcc84272333c0bb95714fd534ce455a46a7e22ecb078b67ada47d14363d9172998fd6a7087e4613949a45f10111df2b9a4999cf3934ed0fe4c3947a6238def214d3cce3cda33fa1621bc0a623f35869f6f639a24d529c972977894ef2a0de371262b145cda389487b6f0c9ad3998464a3d1816891f90c8f998891723e788bef876f20a830d389a8d5a5ba23c76f9faf54ea51c8aefc47c4352b7f2c3be5156219577998d86d9d8a9ede5864b61bb73686b2cf373c1629210da24458c1af6c6a533e87)))
(pk 8 31 0x6d3141092bbbcd9ec3243cd54ecb23dd715bc0945dcf7923f7c6a7bc62c3c796f8d54e43a94a6c8d9651ac8cddb85d2bd33dfae5455be3905c4b63919b9247d622266b719bc73c858fd66c45129b72ce445cf0cf05d5795886cab356e5b23bb11e366db2dfac761e47ef9d876537810558236cdb4dd66db9e46cb3cc8f9fa16c65504935ec7647cc6225b659b6b707863793d81adc84cc4ebb237e8eecb604710936c0f73d8ec3c0b3b89072516f25edd9b588a2f2c204ad915ab528dfbe3cb5f9cb7295b40560b36d4e99ee537b5d19845295250a451da39c2c629586a91214b96ba4aa82ca5719f))))))
(br 62
(br 202
(br 134
(pk 7 28 0x2905aa14cf89e82c7658869c25ef23e4fefb561fefc29d627b47959f513e8051295689f57ee3412ade8c36fb745f49b7ee9bc7479ece452344fb59fc28cf9bc7edf0fc8e0f4112e12ab1ca2df2231d1e72cb7e994b247d26d0c48d878aa0f3f295045f929b6b13b17e4f9ac5b54f6dfda4d6d1b)
(br 146
(pk 5 22 0x45995d66ae7c55525c1e829f0a6c4e1db8024fc9386f3025c9f44f71ba5eed711)
(br 124
(pk 5 18 0xacfa8a4b6ac5de7d149b63da6250d91f37b5cd5ee3b)
(pk 9 40 0x3565a9361195c2d35b57d24371f83a4a9fd372395595d787a4ccd849854a958a2256b22bae9cfa75b54103c09cb1b4d6ad0cf53d2b73d62a72a3d3f49875bf294e38e8f07ab68faa2529437de72b8647c8c362d1fb4d1e47296684ca2d25ca3f4d5b3361261f122d83c4e0a7d35294a45b1470f23e4f05b3edef7036124d414f815b948b8b44f26a0b96a8e22d22e72aade718590d8b426d3613d3fd616c4853a8158fc4f22eb64f87b3ee1b94595103d044a8f0a948a2d628c913c5b75a3c3a94aa7358946dc67d7b8f7bf0f0f5a2efc3c4f4adca529bc2bc3389f46a5f71a48e285bf7be3f8829aa9745807b8a5c868a3ff1238fa79f29ca8b23a3c7ed39a3dcb2a850b7bae5c2556a822de395768cbbf395e284f1eb16d812a604f33970bc1718756a531c5282dfbdec45b7293c8f9d9375c38b0bac8cfa822747a9fc5b4d4862ae789eaa44d323c1ac2e2da2ad76583d0c499c5c07a2e0f41ec2e2b644cf87785c8f854fc353f6f73cd58fd8c5c321d4a47f2893352fa7125ca3f0ab78bf9a2bfacb615da22a707b7ecb6adde52d523356ef492da5ee5415388b6bdc4bdceb8fc65dfe39ded71bdf))))
(br 212
(br 166
(pk 9 30 0xf4f61b854f6100ed7884f197295e33d313f69e52819d753d6dc92669944e6c528239e5395e94a4e0ffc4dab4ef6b8cf5d648e5afb5e622835b5e652ba48bb91b06dbcdc71c936d43d2b06f1852d46dd8829270cb8c7b62798f64a5677a5c6db4a2c73b18ef4d70a65dc944f6fa496124949f6dc7b4e1e9c56eb135c21b249e6b11d90e43d8eb7499f5b7bf115ed96dcb68d7bf2ccb6fdde9313b1d4e61da14beb194f35b7c6f0fff4a5277786c87a4dc66ae96fcf6b730b92a2694894e2da1d410a6283a3d1bde2946c862783bfa0e958f02fc7e437e94a8b6255eb68653717d5476008f49c259336c91beac8759619e2fab51555ef4a7324c9237bca71485495555f17db537005de274ba4a1c2a128dc791ec73dcc450136f4b1d1e2a934e65b722d940539bbda5b72c5defa141b67e2a6522f2d8b90c73759067eea3ca46d83ad77e6fe0b68afc70ad388b7189dceb84aaa278fc990ac765b4db54e821c5ceb8fbbe12959c7413b47eee14eca27eeef6d16fd0dc5f7)
(br 78
(pk 7 26 0x162894e63f68c7c37f0cd4de0bdce59365876936d111562ec227c5069a83717bcdf61455b2737b0ab5d869c1b30c5427b4ad4f3d1d9e671df15758aff70d826d33c718f37d6c07f0c42f147b635565b78297b9db0bbcab96b123ee7112d9281b6113c4562a765f881e6f3896db63adc5456efd)
(pk 9 31 0xa585b535c43a8fc456a587bac5add71f8a5365794ea2650e3ab404878d8134e18c77541e4d3364f3ad4407ad9bb8cdb8e38a214cd212da0e590463c3122739a6396dced5b7e4f62e0b65ecd98f85c07ccf0ac994a2694ae452e23963c48dfe38ee0bbc093362d13c44a58f1df072c07d3845ae3608d4ebe394a8b336ef149ab0a24ff7c9798e4f37e9cbf3567152874863b32a3d14a21be1852148dbbdae4313c43d56103d4e3f29ca23b631c7dd1249f0f023366b4113d5970d121adad77b86d26f629cf652a24d71bdf2d9bfc737cfc5796b02cb28a2f4937f45b5524e6936648efd44bdd96ef0edc4f145d33c55c628a529c70f1c584cd8fc8fc331893c5ac773ba54e4a1e69227688244f3d90f3e9aa9c0ff163944517165a67b86fd4d16b6cab6e0a4117bc271df788f78137f1e613195e3631929456ec71c6286344f8a09d84bfa13d6d962bc5d22e5b457ed56f)))
(br 232
(br 166
(pk 9 26 0x35dc4a5604af5b919445411151fa5cc6aa8943d38286ab5261ac8b47bf6d28b51d8d63c350bde6ea9ce6d049cf721f2c415b7516d73cc87ba5ca3f23a6e1fd24a421e3f5b8ec87ee2a14c7bbc941a273056631ed24296d620d1b78a813cdbbcbce7f784e4ae91878461471cefb4d556e93350d1d924f713ef94981d702f8858689712644a9fd76f749a9de2f6dae712dcfb2cf18f0782bc9c681e51493926494d5ded714d9c91ab5735655524586e37b82a5e6aa76fdc41a5fb7e2acd9b794df9de3bdeea55a730c802148d6e8bbb7ec737cbb5fb5377e5065269ca7a04abb4c0a4d6c78948d9ca496deb85292490a879be93de392d8286ddedac36e1da5f621159da7dc643c325b6eee91557e239570e048789c8b551a2511c1e978642861dd81dd8831b73cc5b721c7f0b5e81df02c98e30c851b630ec512935ba5e79aed1f028d8e717779508c4f6e9aa7e5e18197bc5124313d3e579513ac45f0a0879bf579e1540419f8b8b10a1b6ff4815876a7377b181436e5139636e3b2940b408bba0b7e4d13dac7bd)
(pk 9 25 0x13d4ed77bb2d1e0f639c562e196d8b86c6507a761436bb65987bad94c2e356ab6ac58e2242e1b5c4f1562e430c83c303348e959459665aac5dfac603cc3d8eb4db2d559b2d4c9b2defa2fc40789fca3c555aedfe3b0f7eb2c126312b4cdb4586ca2a50635fa88a2e209eb52a899b32bf52ee5aae1863512ef56711ff046266dc8e3c36b1447b8e4f18e8f9c55155299b6bcac28a96c419b2b8e8b6173bbc941ce1e2798794256c2db94ddf386eb13d57dd1f3e1fbc51e25729ae4bd446b12b1a2c869711f38e7ade22977cc75b0a5f452fb8a2e28f4d9f23e1b3c4ee246af1cd5b5f951e3f0571ea8cde0516c222dc97ebb37f956cef51029f5462db0c981f123e23e18b636617295814d0d8959672768b8e4e239b6fd4e43c6c8b87a771e1d93dee38e3895761dd51bfc71c75de28f9f39476251113daedf5b82146a89e1af76d15589f5c3448b1639f110dbd84fb7))
(br 166
(br 67
(pk 7 25 0x24bdc6c8f94a3f0470ed65b1d4e63efcdbbbbbc1b2a6b8ed9b6567158807cbcca88b08dee49c1ac60a46cb12af40dbb396a3506dc9ef28549f2961b737ee321ab4f56e6fcb869183a526312b2ddefa3d15288a5dfbbd96258f)
(pk 9 26 0x157add0dc72f31c8730a5aefae52b7bc0b6e2dc29cc90ab5cb7729222a208c48a4deef5b8cf0293f8d1aa4d89c9e66f77e12c489713eb02e52db7cca4e605fade4433c8bb8c8a369f0dd96e53893f888506e1014666e3ce56e923c7fcd6b16bbf402ef06b5d5acb77a4c0114b09ca6e95b7c9c19e2913ba6ed6e11639ecdb5b8951e636582bbdbf7d988d42f9f5c889b63c2886867b0bc456f7b7e5f45b6c6dc9b1ac7a4ea434f8506d95e75779fade1b40898b93e83c7d1f54a0af6153db736e5cf94798d8544629aee2c093e1b22e38b7919ae4f1ae5872d40fc249a714628965e684a09d73719b6218d4bcaa730a974dc2700a7f0678c8d5f5de1192ba43776dd12e575c15b1799ef2497bdc7e63efc07bd8a51e45f48372501ccabcd1488b11562e6f77aecf3358a63d2e936e3dca4296f151bf5c251b355393526dcddf8c5b6ee7e08adec8ae6acb0fc092f152353894358f2e150563094290782adc368b1e273b73ea9f2c6bed0de57287))
(pk 8 27 0x3578e07a5d3444d5a36f9698fe27d6044f295ca61e730b9122ee4c76d935c49f03e2854358494c73f27e3c71296567b0f6c22d6ae68d8619f329a84b9c4f2fddec77496d8bb5c448fb94fa45ce2a2739597b451490917169be7e22d33772667c1e393db6c42724a588e5bbef90f49c421778b44e0d259f38812fa2fe4b5d26f73911f122a7f3366d9ac6dbc6f288d473ca6bbebdd14e219e63d89c6f625538936f294ac6f8f1bf6f4bca5605152ed59ec4a8f03c521ff58b584a84acf91f1ca526af5d2b13d96dfbbcdb22eb612910a485b54e37760b49e3f44bf5766d895817899b0d9458c395b56c4dd5d88f6de5dcb99b7b91fce4783e7c32e9129170ddb88f256f9144ae222e2b364781e27f29160b9c98cdb3b)))))
(br 52
(br 212
(br 166
(pk 8 21 0xa5621ab7452102f28fc292a77ed22eb9de25826b89e0a0f029de3b8e1503330d5b1ae35c74de2772a9f3e65ce5ad4106f7ac4d77d209db88290a66cef8f6bef8a2d35b895ae63a1a715e4d693eefc72a78edc638cec0c1407d254e3a70a8c9bba110b887fafee7b8ec8505b4371f7bd14b1a723d620c0fcb0eca76d72b523a41f5467fa6d5b01e5b6d8d3723407b1bbc670ace9b12c51f068d83aef250149cb61b42b5b8ecae1)
(pk 9 30 0x31864f304916b50adfa7d1ac7e0a43e0f02a0f3fac8cd8e4017b9ecf318c654f7587dbd6e8a759e27e25c3c07897a45f9d9e3ab739443f5b6b85a3cdbd6e252bd4e2d8ea52bcd52a91ca50a523bafc5b5d299eab15aea747a0b8844bf2d917169e381294f3c316ce33b779f4856e220a662d3c859ab1a2dbf5390bbdeed71ee28026d91715f87ba4453314b02eb21cd79032d5aea771bbcdbb74dcfd78a88cd9562bf40169bacdb21bbcc6de22fc786611e608ba651e58dfa58fa4d9d8820cde42666d9070f0cb865a3df740fe15b1e42c79b1d9d61315d2e1b4ddea771087e2652d83e5365782c2a3a616f7b8dffa1d86b8aaa0a9c946c334d0a2d7ea29456e605bc6347ca6c516db2c16f758b9cb666dc3279343499b503821a33d749bdcb63b14897ed498e4a4579b452536a7a8156e13f0fd6c16d71842bd84e66fdcf73b078cc27297d3c52e0b6ba5e78e2e458db89847fbf088fe3c0b2daaa6998ef2c6ad99c596eb4d47aaf7869cd47b5498ffbdc52d71d9c43a9b82dc321d4bbe778fcaa256aca21aad2a55df82dee356af7c84fdd7c7))
(br 222
(br 156
(pk 7 23 0x1c6f19756c594ef2035793a44376138da8f18bd592fa64b9f9e25a0329d84121fd6a6283e8c466f63074753c4dedb01f8a2d650afdad30ea6d8fc0ccae516a18526521a3cdee97ea4cc5ee6e5228a8e88d169c94c2d58ca12f639df)
(pk 9 27 0x128127b3938d965122b1fbda997b443bf0269c30c47dfae35b367b6f33e1931c4a21a738c845f94b58520c0bdeb12c46b7f3a14b3adac70309f4e7d07cf20b589ab18004189c3562ef4fe36d9ce82dabc258b696215bf2149b13ccc00f4bdedc6f04a689e0a421a8f88ba746307b94fa03e4cc3ae04f7b2cdd399f6acd723c77bef8d49f1a6743a052545292746bbcefdb1e0378896c4d5ee8f39214ad26dab03eec07b02e33fee90242b5cda7243d810d71887dd90b0f0c86e632b584e52614b1c5c0cf39d3db0b2c6dc9f4b8d69731ceb5c4ddbcd48cfc0f7b2a5b9bf3d9513d85ae1931812df1f98cf38fce13adc73ca7991f61213e828241f05b7dab5b01517212fc0104832e4c6936274fa3227004128aa5064fa0097ef66f8596cdf0f86dcebc84a8a420937b0f8b2d81221e212dd71952110fb9f443de7beb8121f109291f27409f15b0979c2312a296d62d7336ddc3757d1f7616df26f847d18e4a1245c418f083d8e39d59b68a254784a725258955b909c5ee295ae713299b9d6e6f11cd27c2c0f14a217113cce28554e4a3f0a63cc7760aefe2121f00f7232792d23cdb23128e3966333393b))
(br 134
(pk 7 19 0x5111b822a05250283c06341bb171b7c9fde61177be8f337939686d81294dad5edbad968f6fc3f291282cfae425116d6ff1c052514cf9e26f0692a12a80f8f63a09d81484abbf0d329f48fac47622cb77b09ec368f51)
(pk 9 31 0x5775b9faaa546cbf6ad96eb1a4a44f3ddbc97d702e17923e0c913c78c6b72b5d2b9f015e4440f71a7d6ce273d8ed771bbf7c6d196bbbc0115280888338e346f5b9e50805719c4dee5966aef21e9067ba0bd3c288f2512bbbbc85bc4a079c4b662fbec3c65e616fa6c472ef2fdc6b12da9e8a5161e6bb88881adca029f7d0a53514ae5e58b86ac40f4cf213e9c5b649938c77249baded8fd05622247c6f55128d85fd511278fd1b37cd1ce3bc8e5c4388a236df8376f87a689e9f1294052b37f886f41794f8956e47cc3d6e360dcd389f40f99e14ae437be353927cab7f1e15616fdec3f6fd3e714ea439f3785969cd33d5f4adbeb66387e2b1e722d36b8894f64e18e82f2eb539a9f569b03dcac0b946a9c53e99edb30897bc153881a9e6f5f8b7c2250fca8d91f75b1ce5269fa7cde47290a72c5771ff793e0bbe13a9f6de5b6150553d6c6909708a8554596473ef63906dcb61fb6c6457716cb50c508bf0d96e6fc26b658a5de47dd60def94f3f729b65b50166c246b2aef9df04c5e5e555b13d3e8ab12361eb71c8d89484f6161485b3f6d5b94a796fb7ec7aa6acb4138907bc149f94fef659283471f75ba5679417e33b))))
(br 86
(pk 0 0 0x0)
(br 202
(br 32
(br 134
(pk 7 30 0x36b1d24aae49f1281e55512a253521c714b0c567570d26c766d8a50b6173d850a2a52c82c8d7acf67973c28182dc30c90b0ba1e274482c825843b64230c3354a5f130b45bc688df24d4e461d573c67812d17593c9f7d0f73e2fe26c47b14a4a440fcb20f13ac4deef2311d3b1dcf47a7f7c6b37f8e6f759685f38601349ac42de0b23604692a511b)
(pk 9 26 0x39144d7216166c66a97e5b14a433e7d70c0ae2270e4792a45a73db69ed9498e0faae183a6f29ea72a14db8c329c1e21ea7a19f0a5c33c63cc729e557e4ad09ab88a27a0067f09846d9514bbdca92255b091284bbc1600a4b1c095fb9e7d235bb5d84b6eb53cf6cf6e3d4f449ed6e44f589e00ba5b5aec20b2de1e277bd882abf6d4545a24ca38e381e78f582c1dcb17e4f588ef7137ad959f73b15dc0ad768d57b9ed24860b1e5bc888697a7d0c44d6b8f7b984ca9f41ac91fe24dccadb24c22a7605f3614e598eda9782b0a7fbc1db0ead1ef9bec282d73d13c1679493d94aa777b2d2f758b48f4caa3d6fdf2db2c0cfa0f2ab5f1c7dc0955d7ca72f3dc3024b4a26fd38b7fa52a29cf659577e2bd4aef328a512c0bc8cdcd368b5bf36cde977593c298f0a584324a7b3f028de452b21328948a160cad8f2a24906b71b))
(br 134
(pk 7 24 0x84533e3d4cb2c76425483cab1c34d2274581bbc9461926650eb7e06c72f91d042895a7265ab6a04f8e073e2fb7eeb3e8a3df6237aa9ab7ea72781392a3ea9a8be445291ef954a24dc33dbc3a238409cfa7b4390cfed69954078565bf512dfb69a95608fbbee7a9ca22105c737ec4fc7d73d1f35607345a083356fc2527f6fc26fd4ed6511b)
(br 110
(pk 7 20 0x12585960f1577906679870f23d4a03dbf052894a0b27919caaa65295348dfac0829f8720f1fbbd6c72c3ddeaa0089ee1c53db3db8a1d5125b13c1535c6c0b2d62f28c8692da3f2887484abbf06fbba7f13cd5c9a5ce5cab7c71879e652a256fe2792d89c5fe113c948f38a67b0f3c894973f47c460a77e1e729fa3cd4decbeb)
(br 222
(pk 6 18 0xba96f356f8e31e3f3c49747c56f8d89c25a2420d8044f23c63afc9440a4cb6df9f14ebee09fb1095296fa461e360ab73e867b8dc83629424de2d791c86c2c6f7b)
(pk 9 42 0x14ad8b72df9b6135449446ca53e9e6d6f3e2df28255f94df7a9eb157c34ab437354485ba0b2ddeb61543d1eba9591baa6a555284f9b036e5e7a68191a962ec08b252abb846a46c592953e6b2bbf89b56c341526c0d8f54597890d96ef57cd54f294bf280c172b2992bb8c8678bf9585baab74aca542e322bcc4e2bbd88361d416390b025af206fcdb954f58aded360cf2bb895fac74ad3eb12fc4ede37e148a07e163a9daef735fbe485baac3c9e06fcd94452cb12bbcf51ea7ac55f710090a2744b8dfa79adcb7297789e6f79612135ac5ae010829a32366f7b27c290e2136548533c249fb7492dcf29580207b1c649f3881e255b83a71292bbad9bc63ed094fca54d412103cf42906c2804da1f95799e6f7e3904abbb44fa0c8a649cf27aa4f86dec9f0486d040f47b525c7233afed8aa5509796886a4957c41188c924f4a409395b4d2a83dae2d379ca46367beb0de097947c161c616e25520247c4f0cf4310c81a5654ac5ca2bb9f87ef36fa3ef787e7d2d86b942473c240261921b01f1e15397a4328b3a7094a46958de7e03d6c3653be2d8324bdc8a7574a1c12378d8020ec7b2c8f7c1b8a6f93c71253d91)))))
(br 166
(pk 9 27 0xcdcdd4fa009c6613a556da79b95b1e75a390e999f535044f6b57dde58f8ec8f9bc73be71a88713b051ce14acca5b53c0a7e2afa4799f4cfbc3f49af87e5fc51cd696e292886b6bbd5fcbaa03c4a3d14876ab1d4edf2c7c3bef6b9afb6391ae17e8aa567d057b3692a4ca56e0a95b8c01211e6547361f2057b3335f7cd71514c5bbd5a6a395ce11ad44ff984e2cb77abef70ecd55f77beb94146474d6d888476365cc3a719f40cb766d4650a0dc70769d6234869530ba5262a42b71d82b2ddeb1da1c4a5dec239da515b1cb5c3728a9c6e5c6f32a6801df2a4724f33368d3e92f264bf79bed42bee6fc130feb2ca3a63c46c825670885d0d4a22d63ef6f0261f127b23e21f540cfc28b21e19330ebf54f27925bc53dae59de73be49beb19de79a9e711fbdd623d0d2a15253beb407243def66723541df8dfd31df14744aad069c957280f3f2901e3cc51287507778f)
(pk 9 34 0xaf4dbff124304a561717723e1fdf31f60587945a62eb1bf533dd2f775836d015648973aab2528a5aed58aa9dd6aa8a27f114aa245616f06c798361452a9e95ac7f465ec2885c08e7dcaa5582778db8fa5e48906c828a7d68095e411d70f449bd26c4fe26b14abf30252fe95544abce2e855fa6a8a279aeb699d9072c53a905d62299ec0a6d561e517391f2fd94fd1ab793dc5e19d6d5a67aa8363aad8eb2bccbe2e1c2b1146c2c604dec60f0f121dca61ebf74a5e42c2e771533d0555126f711e4e53fab5fa6912b173349818e2330a25ef6fc0922e1bdcd4de420b6be38091b2ab86f2b74482d812d08b09d614164f08703d5769a7354f3d7b937296ac3894b8436f76b8a42c296106388d1a45f6bb9c85cc6eb0ebdd54a526d3b33c47eb62d8e3af261fefc358883e3c43319d94f4d499e999c8edb72c139c5d297ab5ab825670b777598c52d704a4d547fde3dd2fae3f03335694a3b6fddf8e7b9c6ef71169efae8931ec54e639fa4c2ec79527b0d95df))))))))))))))
(br 172
(br 102
(br 135
(br 118
(br 141
(pk 7 23 0x3e6da1d2383b370b504fcdb5f26d69340c6ce97a239fcca039f26c51ed54cc7fd5abe4af9ffa8cc98b8c180c24091b20876fe67afb13706a23edf31448fa4f5b5ea7a8db500ccacb0db4412afb64378203e93e9eb5934ff7a997b49c9b81cca2e9acd5ce7d91cb3c5d3f4e9520937e6270981d3acb23238753fb8c653f7aa9e6b4320be62a5f89c6813ab)
(pk 9 30 0x548b462113275e5ba670aeb9fb977e4afa8bacd10e88d46a8843ad6602353e32c3a513483b5d239d45139b41dcb53b0f4d4a9e060d1336a38ee574ca2f9e54f6bc1145a895a8abe8ccb3c9c49ea8b49d28b7cf2a753cfc09d5eb7a6b919f7ab2a86a832b456ece99d3e4ba6ea2222704b8cda38ce6fdfa9209f8f5f46a54459d989069e3ef5626bed946033a36b5ea0fc19479c8a3d0ed507412e3d5a6e41f99a44fd5da4dd1c8a459feb03bab071aee9b4a2893f32cd48cfb53cff7581d3f4e6e898376adce3f06231ffa88c1928d511d681a2b8e7599ce6af9d5f3dd76632f59c6e75513cd449cffb349af370d575f36e9f91353ce30623f507424ce824de748ea725cfc1fa339ff209cf953d76bd987117b4d50512c084b0f30225d1e1d9afe6d81aba4e73a0670ef26d0f8f6ce03fe42b4f02544a715bb4f73446fb3e6870265c9cf44f99dcda8b2f8ce9e6d473f2d5bd15b05c1e7c097e4683ff5024654f6ba2cd7d586bfc6d7a9336d69b4be3fe6a4ad9869b476ca76930fae4ebfc4f9a059cc04649599fce6e1f911b))
(br 119
(br 146
(pk 8 31 0x35175c34f86c8e1b89cceaed12a4cdb269075f6bf89f34974ff5f25c97af9f57f8a3fe092e6a2f12f37aceb0dfb96797c9daa1fe32fdb86bfe5703e8735b027d15afb4fee57f29e74e730f352ea74fe55b45f25ea875193a34721b0d62ef4e30bf879b84f00be3fcacf70cfa70e62cc65d2a02e30c65c5cad5f8555e45efbacf41f1e8777e86da83ec5e7338dacce059ff7f1fe1d469bbf7ab0cc873fd1f297bdd5434579c663a47759c7fb338d6290f4115c4d4e9b9eb7db4b4720aa3e73f)
(br 181
(pk 8 23 0x18f569dc8749ce68beb3db2f724dee2fbd29cc7b7190fefe04f44687e46f7270fd3a1b222bf8e544bb6d7da295ef88da95feb08daeac6fcbd6eae80ac59356ff0af3f877a937fdc8c4bc5f3a0d06f565f31ca32e4ee58a2265b968fcee1351dd9c8542db21917ccc51aa1a8b6f8d46ad93317cebac3beadf40d4fd5353dc9dbe0cce8ff0eb68aa3411fabee23d26cea09cbf52e7f9bc791b06c1bbfe7a43b0f3eeb1598945badab4623f360dfa9274388ee1cf270c6d7fdd6fcb5605b56cc5b2f93a4fe3064f2420fb44f56eaa2733889692e72ab961973a1b47ee1dc5a1b47275be260bd967e1c8dab4ccab3a13168fc5fdafb)
(pk 8 24 0x73a3664747cb68a8bbbdc2287174aa2f7d88e0a9ccaaea5e5a31c3a4ee2367f5a523bf27944b0e2e9accaa75fd5937b1cfc2d7385a7ffb0f4fd44361f95f51146abace34fe72fb1f78e498bcaa73043fbf89782cbad0a2e4828c5f65bae2ceb411a2a4fb5bfb9fb56968aa0e9f659387e45bd653f7560cb8dab6a3ecab8e827d710fa740702c3a85e1d6c8b33a4ec11cf2ff71af0f12f72e7b52131687757c47877115a2f3f027839cb5f3af44613cfe5c46d2eb6ac61f564481d168d04823f68a7dfeeb1bdf)))
(br 155
(pk 5 20 0x84ff0e82c874edafe6606938a0a958c37cda9e5b2df3ec4e3b)
(br 113
(pk 9 26 0xb514e23ef8d2e1ed155c85fafb73b7cf62d0330f147b9d46793dc8577d6264575a5dc934473a4ed7e3c7b0fb35959d28ce24d8a9d3c899ce4737e760b8e3d67227c58e99a9dae8e4f9ce8c80c26864e8e846e58e6a1bab44e9a358f5da886c06473995c8b55ca6e932add8241b4980d5e680e3cc0fb935c4dd271871b1df7c8a277922b1e743b9d8b4f7b41bf876eaaa75267e5cf3abe2726d74c3b8bac86420f8744751e90db581b03aba13da4353c76aa427d89dd62d6f9e43a3df3fa8af833f5f60be282f7ea2fb6220f26fafc5c3915c48b679fa5a21fa98e13c5a9588138d54638b0e8fdf0b4df32bf419a5c7e706e6f98df606bb3b03f9f63707c3a517cda2c0471e935acf3df74122d479eb264e4522c5de77abd9f86c9aa8189d9ce287f2e03e300d5c3e3db499c4e69d3caab94d5107eeb0ffcc8a864d33ee9b49bc30eef8e4f3373747bc56fdf737caaf63706c1f8dbd86f7635e95d7d091414eb7b1a57c728cf6df7d1183bcd45bd945ea58787f07d2e1b7cda8516882b74fc9c4f921dd887ee1027e21fccaa4efb3865a4fbf4862723f5a7)
(br 146
(pk 0 0 0x0)
(br 124
(pk 7 20 0x84fb2be391f616762b0f1dc73a27b8dacf0bf3a551b53cf2eb6ebe67bd7c3215e87fb22085f8afb575d61fc268b6a22da9a5f975a5c866975350da5c0dd6762d91f3a4ed5350778a3666094fb47693e2fb4587a7476d9348193a0fa7d56be09659e415444217c4cb4da23426bea5510a3e7)
(pk 9 33 0x1af719c6a22e90f1dcd78fdefb52b5d95f8f34a7d34d53a4d551653107cae3b269e6748fafbf2637593ae5162b9f8ae9bc623f701faa878f55f660eee75f1445a74ebdc5a34dbea7ba56e9359e4f70fb5e57f756799d353e375aff757348b5ea4e4781a5c8f0ef017d89cdd3f04f2bf7257760ff0113cc46a341a6a9de330e5ae20330ec04dd359cb37da74379c1f43bfeaea755515af048be38e74d637dc1d7e83ef9865e6e4c1b46bfab4afabc0ba253fe49d715d8e46ea2b9afa6efca81237e815f67e3e74ed26fc78e29d1308d3beeaea6afe84a72d074afe391e5aaeb75fbce0afd3b1d5d7e517ddc867648aa2f506c5782eaa5783e17bf654a2b0e2bef217b9d3f87f502fd0daa91a281cfc26f538857c8f8f7d54e29db3e9b61321ebfb012be7431c53884ff27195f72843f09a769e29ebea24e86da45f37c53ebe269a4703e366fce8caa20bcfcd31e4d04bd437d78331cc77d90df33598ee2aeacf602a7825b28f34a6afef528938df270bbe765a5c840d189a9d141f6d95dd385e1b81e1df3419d04f0f02c6c821f12636d657534b471f527545a91)))))))
(br 119
(br 143
(br 166
(pk 8 24 0x3c9140f34a6f46825dcbf338fd59e33a6732e6bc7dcd392681e653cef88ccfa62ef6c12ea2677cbc57df67adf28ec8bc23ef36efab8e5bf462392ffebc6e0dc97460799ca213e7114647d974aee703d4e3432a8b0e7f86e69ef81eae83aa3195bdfa4d7901fcfc312f4b99ba56e8bc2e359774d391d30e9a8a61dbd46247dc305d976d4173bc97e0be2497132cf1d04decac46d2b4fdc467afb230d4ba8c4877b8fcdb047fdb9052ce1bd3875dd315da77353a686f7d92f4a1f7a6e727064f4354c9aa720acf41d48158cb463be3bdf682a738c690f6bcce46b71d07482fbeaf9f6e41c7ae734aa6a73935868d63a0bfbc28ed9a331bd5)
(br 161
(pk 7 17 0x6b55169fe4757c17c13f3cea35e94470717542e3a4bb788a265cc1cd6271fe5b3417ef8e79c09d54d4bcaa70eec1956e1ca6d3075cdbe2db31a60e03b4c1f136febc0761dbe4760adc987890a21ffca30e7d106f75d944888c1f61c076f7b6fc80e4e0f)
(br 159
(pk 7 18 0x368db55351badca1d3285d72d30e5e8ba6a654dda71405d652f551769cda6bce51a2bac1f3d22e99957e330685b7a3470f81e25e1f43aba65538f54ea6176681f0bf5e5742fb9864c3b9699d605cd03330cb5f149ade9623450d53bacaa8a46aea2cf47aa6d17582d2c9b2f36f2995a62639e7)
(pk 9 30 0x22e0afe07c16b7c1f3947b472da6653551c83937b806cce4be6d554383dfad932aba5556bdb5cc5a536fb1895f6a08babfbddded95ba33dc07b319c05c8e3fe2d8c52f394e603af8ff2ee6b930370790e5777956cbce1c51e943783e980c68b9cbecf2ee9c0ba6f07df9071bd98bbae61a8ce75cd2e2cb4dc9cf8701e9526a77e994ff59eaebec7db4e28a6ef119b5560f6bc8bdf11b5bf20c973b7174373ecd6ce2756acf37a2b4d5d6952cb9b4d152feb17370df92e6a68cde226b6fa088dcabaeb7787f11e944715b3341a155983f688dc896fb329fe239aaea2acf1ce95d60ce98b6b7779feae95dda1aaf99aac469bb22f2ba727dae6d910261f4c8ad377ae6a04eb4bbb20ebd0accc4b03d5a8f977bad7fc8eaeb6434eb65aa61dfef4aa23358754d2ac71aa4def70ca641f70d110b16e6e1eb8cf80f7cff039bda6b753998e81bb979))))
(br 171
(br 87
(br 121
(pk 7 24 0x772d3ecfa69cada24593c404d316e1c43c815fccd760b1ffc3dc7d2b09b440f03bf238f0ca95fd870b66813d39d3864099f185bbf9f9593f3c6689faaa896e176fe9f09f4ec39f601e0880b18b0ece4ecd19faceb73c5887b5e3f7a75b5ffa55549ced7b3ef0e42dde9a2049d191f9bc9d1a2aeb1ffdf13b314fb8f88089eb522afc9b545be5499c5)
(br 187
(pk 8 25 0xe711139adb223dfcc3b8ba5af21e722f9bfb47d952a86dea4ca7512e6bfce954fc3ddf2e761dc6d78eead57cfa72df17c55b41e0bbbed9877315cc4a2918a0bbdce714e807e2b73ec31778ad734e8be40439e1bfc7fcfe75bd0abf24f2a526438fccda9be03bec879c83af66de7199e9692e073f08b396c2db7779bee2510894628fb539c47e8aef2fdd66b7f00e0f4bcec170b57f4b9d77fc3657b6998fc6e1f8f7ce0b39c1c0f27cba5cfbc5f0ba2603c37b43f1d30ee209c54efe89f271497da745f21e51778fb7d69)
(pk 9 23 0x3ed70edf34c646baf3e96d7f4e888ad8b725ff9d46b3f8f5d71407a88d5888593fef8b5f9821eb536d3a510b41fc3043c1da8ffe3779cb577af93491d273f8e65cfd03c8ed13d7d04f72e5823e9a9ad04a2af8c8ff391b95f222085bf4a96315f29f21d593fc3ad94df566d22dab56afb66287baf4b88b3ae4e31b92644fa77b4d445b4e5f1a953ec569edd455ec7c9fdca293fdf22023874f376894e361469df4ef4ff3e2a5fc833afb38d156c68f67e1a36f733fc3a2ad91a8d836fb06c97d15b3dcfb661f6b67e1316dc461c7e479ba7d442da70a25d03a9cb9eac5b3f099c7bc7d92f073883ed14929c4c9c05b31399c1f098b5eea91cc5a666a3eeaa491c1d5ac2dac9fa0b7b12426dbc2085a5f4c3a9177099ff6e3d8136178706e6f2703ae9ce83ee5dfa473982e196f3ac38fb4bb5e6b39417e42ee65a961c72879f30e0730e4f448bb91ccaa5eaa2775a748e411339d67c34ba41334bb5e1a2a9f6ad8af7c1b959334be99568e6d157c4edf22ee60bbc9974accf96ec399cfe3fd0e7d2dcdfb49f2a0f0fb828e6af8fcd69fc8e09f58bbb4cffefe7)))
(br 101
(pk 8 25 0xf0ca3aadd65d7392d40b6dd4078bca7fd016a76dbac12eb01714c74976ea5b3b97325887d3b7300b81cd78bd6e2aaa370268e76e5a53aea7a1dc6e7d5a38c511d7516ae6aae71fab5c975568379d5fcaa7e80b8b69dc09a77fcfc8d5cc335fd2f9c1a6d5ae44b179f98a5571d2866962ad7aff9fe57905e4c7e5d74d15a80e01f6a7eb4a72d111ad5ad11ff2db90675adfc93abf96dd26a8a6623c65f097d3a2ab674b692bf8b47e7a9b729ea9167c74aa4fe546f9d15684e3194ddf93353954cfac66a9275e9d7260c8b554542f3882d3a2f9ef49a36e4eb485dbe34dd563fe937249a7f22fb)
(br 59
(br 187
(pk 7 20 0x1cfcb46bdeda9f3bee6778d0e9de07758b5e8c39730b33353d4f81fbeecbb30fde772ec5b3f157586e07e883a517e496e233174ce0b1123bf29f75868420e0b7e92dd62a0c5f670c5dc8ed10c8a8894dd61d5f9e71f65172058af072d8d80f6c99c35de71df14c0795116cb170985eef53ce81baa1a722aef27c747ef6388a38711f1b379fe2d4ec5)
(br 97
(pk 8 31 0x1760e8f61dade31f9a55f0dd267a05dad6acd21d0731caab49c5e37205bf2711f96efe0301badf9e79580ce6240eb92a568741aff34b5dd7305a24db1573ce93a5dd0244a05ca26d4e54a6e95b56896986cd2f3667759b63f5da4aad5f3d49aff05cd58e4747fdce9fcaf7e5a23f7d0fc1d5fc27adabd4eeb06f0e2d3ed50abad09a28a9fbf9491f88b78baaac1f169c9f43a82e8ad34e8abf536e2deb47d9d74a56ba9ed14228ab773b461dcb565dd6a7454445a8419d7f62b45e31f8bec05562ae4c37348e76a58c3dbf5a8b169fa8b3f6b5f903eac2d178bb82f7f874dae30bf73827ee0173650e03b8d5f3d9bcff698b5be7e2adc926d35fd2cad02f8d805c96be55f5d9feba8d95a72c3b6abe5b6f84da714d9471cceb3)
(pk 8 29 0x1ea4b4698e614639f19a51a38dc9edd21b956c7d3e48e67e336a9269d68f603ad6ac37bc4b078f7b21169d3a4cd97a71cf8a969b5ec5643c6754dc988cabe7a2de0ec8334e1a11f655669417ce96d9c698fd7323975447ab9f48f60f2f99f0ba55262bc6bcec08fdde9b853935540a096e0e7b2558ab9f2ad394ea22aca2346ada4d42ce2fcaa99b5e47150981cab0ad3974373d1dd2f1fadd2d0b8bb3db39375111156ced06eb9d69a282a773752dc3fef61685bea52f9f1c9ff3a22830b11038d6a955fb4e1a276e70474ad5d90f0730d333d0776407c98a2fd177bd7f2feff07493e3275fe2da71e9ab699ab432d7b57a64fbbdc63da74b06a4e7f27f74896a23fe5b16b8df96acee19a992dc69f07c5aa73d8c31150272d11dd5f7e46e5f)))
(br 52
(br 121
(pk 7 24 0x2fe6607bad16720c9abe19c4af55987a2f186e131f880b334bbd34cebfaeca60c4ada768d28781633ad501e4feac9c338b275beaaba9c89c0f45498fd3768675e6acd6721b864a9698ce02ed4450cf0d260df4c579694c4e691f950184cde9d5d554a94fe9b9acbf9390f34aec1bd78d06bbc9dbf89fefaa699524cee359f9de0c0b8a05b92ebab51)
(br 146
(pk 7 21 0x3363fb4ab24fd4a6ed9539ab1b83607d66aefe77aeb5f19bae02e6d29c0f938e67a92a39693561b34816cc97ef09876a9ab3f7d4eac8a2d06eb3fc8e67ac89cd2af86cfd1fb78ceed7f4e8a9042df64bb646a54ce9f7793e3a2fea97ffae69a522df66c30ea9f019746fd37ee5c6a3eed07885f8619c2cff77eac83d61f75f2a2bf64975d9ccde7)
(br 106
(pk 7 20 0x19afa6b7cccad031ac5ed01b15a4d5607da403d59c4369d8a00ebfb51cd36086b0b5a776d5af2acee288d37533734c6807459f6b51455c6190d79b15fbe6ec1a5b3b905e7f2bf375d42df1a5cba82470d8fc19c73a6d8b6326f1dd6e7d6d4dd5616b56d2aafb06cff61dfa07877514bc5a3f55a7)
(br 81
(pk 8 27 0x1753560711156bdbe69364565c1b8a3ee7f1f73a15a709dac9707fa91add8d5bec5444a60c2b23705a7e5c3a5b1a416fb2897cdb8af5026b3490f6bd2e9fd37ef14c5aefa7aa1d75a972989c69f0f563f5029d2bb88bf7fa43c6756bd75152171983d3f8fb066be7368d47dec81edadf1106da454a24ec50b69f63ed79be28b36bdac878d7de35839a301fd0705b8c82e6a32eb457d9bac3405caa662ae9455303d7c9aca23edd2e335af93545063557734834d9f73fa9c06449fd7936ea039b9575f1c69d7db4daf348ab0789e212203d4d7c8d)
(pk 9 31 0x1de56d7721ee18ffa39a7f4dcaf8310fc564cfc05af2135b8c3ba88694cb98378cbec8487a7d344e0780e37031096f385a2f34afe8a6d4dc0cd22b7526d26a7da61b07ef39fadab0188e66b7d1957d7534afe3473bee810b40cb7549a03b9a2c34774f81e35274551bb2dc9d514adc63f0d34ba57f22b0fb5da9cd2363305c7d8fb9a6a5369adc9b4ee934a6ebf86b1baa2d1760e7e6bc3e3a6bdb271bed562813f3bd6d5e0e2d74afe1bb8c5d4f82cab2af3bec135fc169f534f9ad1aabb82f0d361b06a739e2c4fd6a880dc6959a55f3eba44e1ba9dac9bbe9d04c5dd312e5f84c4f6fa5e2dadeb450372176a0f01d733545719a57f61e05a98b47df49345e61ea8c89fd2b0dd154ed90613b5d78e195674e986ea0554872bcd6fdfe9ab5e1f65dba874d38a6941d5b3)))))
(br 73
(pk 8 20 0xf6d6cab505ceafb39315b5281079a451d597c1d03e4c2f9f6f4b98f527ab061ce2b5034e3bf6d7cd63560c199fcd98251495d4d24983cafd38f50176b0e8fb03494ea0b9a4325313b44fa23113bcb7f1a1ed023bb4c6e6d3f5b836fd27f567fa097fa72ec1c9f53139871467de83a5a1274504ff03ddafe27079c407d6d872fc5d03cfcfc97e711391f6d059453e26058b436f625f5a2d3db9aa14f685313cf96bd771cc8e67725f8c34dfd29b5a551352fe7e69bd1525f01b69a57f3def13f8d349e8e34bd467c37157408d36e53968373f1a7bcd7b47698773754b)
(br 91
(pk 3 6 0x394d0eaa94c4e9d)
(br 121
(pk 7 23 0x7e44b8dd562a57aea5b7da7467767d01aa45f5fd34a227d45a443e4c69192811986ed155aea6b3480d0f5d86cfae43306a05d353eef688ee1bebc33ef1ddb1f4d4a2952d4513569d03d7c83b6e5af27952973f334ce9f1bc639da27)
(br 176
(pk 1 0 0xef)
(br 80
(pk 9 27 0x930682145a83c441a6f5e1ecbe9581bf4a740b9cb765d4ec7c55a27eec9c9de2faac72d213f8362b2bd34befb1f633fda042883cfbaf8a25d97db255a0b4dac7206d7a490a81156c9563bb44efa05d0f0d4be9f3ec555f1f93eeb03e6be82fcfee3527d3ecbb4ff8ac54dd493aab2ed0f1f75eeb15a70895a5f03ef77f140eac0f21eeb116bcd254bf63f57c54d4d5b87b23715ffc86c9d9afb1f74e078ab7d0dcd62ae7f34e1c6a7b1141735865af34aa4073f12f1b1fe1e13dc322e7432d34d7e540baea6af36e49dbf9096c72bfb440c7ea230f27abb8d593c44a90dc87afed7c92812ac4cd59ad5f03cfa6a75fe9a6549ac6ea7157750c8558df5e30f0caaca26abab91ae680da41ff9fd2b5f95a69b982e6aefecca703389fe7d81e9d1f8aa9fa904f7595e06afbed3f95f9a43a6a4a903c9599b51ab5ba537f5731dc1cd7f2a4d64d75aff5f21e9fc873eb45f93db7c0f647d81e1b818fc066acd4c0367de2be0db2fc9ad260786cd5353a54d865303cbb2b408395fbad9b177e47df799dca53820343ce2ea7a94e93c3db4c5abb558757562b0bc1d9bcafb1dcad7d359449a878d6934d758b5809ee9c7dcf89afb1b1f5755497f078d)
(pk 5 15 0x3955a1fb43706baba4fae717db2530ebbc45bb6a39823f))))))))))
(br 164
(br 166
(pk 7 17 0x1d1d8a6b57dfb2fc83be6fb92ec1e4d1c83d5c57e2d5d4103c881d9a078a6fb1a605872106e0fa601d1c3a87937bc1fc8905ecad33d8a1317e6dd534fbd44ae9b41edf699f65d609547407ef1dc7d91144cec38eef76f8d492715f4728ba4e4823a6b0777caecbda7a5)
(pk 9 31 0x187e72fc1f6fa7d7520726c10ffdb01fd4b8f88175a2dab6045f13fd65b2b861ebf15455d05b16681cc3f39be7e4d22d35f997876dcaae9be51fd981eb6adac7594702df2b9d6b61bb1d5d039adceab357a6e437e8170fb205d6aecfc5448fb0b22be98e87b4c0ef729afe342296cee5d6be55b4cfb1f916baf772b97a1fbaca2d3078a24569dd95dc3a81c82e5304ea9b8d14576ef4b83e47e3efc9a6fa03a2b15e810f5a2a298b7def76c0dd13d2ef1590f1faac694d1a576eb519fc9f698ed9a2d31b8ebc38fda64750282efb0ab5730fa2df7ece33455cf73bd02e61eec57bedaee030711eba07d87fcb92ec4737ff65169b9da1f946fe960fe3bd2725f8ba673a6296d5d4ba5e1b9fe03fbd0b9abb09bf5a56d238f6089ab67e0709bbd519f144e58783dce61c27d626a7d2b61dfa653fd14f40c9bd7de4faacd1721b8d6935fc5f0dc34cea62715df64d5d51c2bfad2f68bf29b81e0fcb8fcc079c67bb4b3afdc8a5b4f83e1d338d616ad5d89e4d5))
(br 101
(pk 8 22 0xacaba1ade87fa7cf2df1b1878df1b9cee72b756b4c85d8f878b5ffaceb8a11219d0a7d67b23bf68afd130881df93fd142c5bf5d50683716829d3657f102856bb6899ab4e5144e9dc5e5e22abad106fbe6a7d94c6c1b910584ce756bd8f6aa764885b43a2f02fd33f00797c5a9dfb453d574b4e70ffd3c392f6f27f7dd6aa27f8daf55675fc2a4e5fdec33f595aeb33bd93bc675a99ce5f274f6eb2b93896de25ffbdf38cf6205b50b8f65685a0e9d64e73d82fe39f39ceaf66883d507c352f75b7cb475969ed1cb991cb9fecfc69ce9edd6c38f46a5eae8f744e353920f)
(br 87
(br 206
(pk 9 30 0x6c1f169ee2dd62052e459516aec0e2b2f67fcbccedf2b7bd279ceb35bf765a225f9cd57607174873fd731b559a0e5ec6dceae6924bcb5deeb9aa0555371d1347555e845cecd1a4e9d716204ce722db739c8b9dda0d26b3881c706ccc874c95b4dc7c84ce9786b458e0f8b43997df5b9bd5467d60f0fbe759e97a9ce76a1683c35373d01fa63d89b49688893a289b549aca04d915e7adfa63a68d9761df6c8a40837a50cd2b8a459b165ff4d45df06c6e3bc6f9c73b35b9b1f73a6078b3e567d3d75a4866fb075a81e43eb467539628a8fbd939c6e5f2d633d34dc9372f61ee39ed9ceb2b46c6eac4b79b4bc1cd7672a04205ada29fc3719d479da03ec80f03b305de6d7caaf41d8a73e386dbe57b4cfc7231de5f95509995d69f2ac55eae2a2da655079cba24ef781ff1c6c09aabadf4369583e6d8a864199b9ab4cad07a587def352eba6cc0fa29952f0d0c89687816e4f245d317e269d331fbd29dd6221a58fb45312751)
(br 185
(pk 7 18 0x747b394d977b07b7d735d674379c7b471efadce773da7c8ec707da2af97fc1f2f12cfb75a9d8e4755ef07556095407cebd249d77fd2fa60382f567592f1ad59ab655f7791666f4df3da5e68d8d86279aef3d95e1b07dbed303c8e7e69c5)
(pk 9 25 0x25f79df3a22157e78c0e738a91b03aad681babd60da762c8a4f13a5fd446836eb8b6fcb9074c2792d541e6f969af7786dbe07b4c0e77bea0b8b5eb947d955ea0b8b52edfd597f4b81e159d2bcdb07d12fc86b8f8371db37b0f7586dec979bdb279039deeb0e9943fa883b344baffa67b8689b52fcb8f8814906d5314262d2282d590dce52e2dd59346bd5bd89af63deacd65b495b94573169958fce77a5d3533c9613139ec5a07aa3dbd1449b547709e5d1628898a32f16a38a9152f60f31cd5cd22b2abe45d90384c0b51146aa5e63b49168e4b1279c1e4b81fad9cf8fc259b0e74548a9fa7c8b1b3bf6573e732a29e91653939ec54e4ef157d817a28a9f4b83e3a098fd1c9a47aa4d0d9979d41d09ce77b9a22aad0139f4a4757f0cf47e79339bd3e1b0981d2e4e95216ed4decf138e77d9ea9cca4b664eb58fb3d4707ce78bf6c3df38fe810fc3fa7c871507d7332add1439cff68abed372b62ccd4f5f02717a60d81f97eb0cde5ce4ac6c0e9f35994e7eb0f3d734eb69ec8cb545537d584e25b6bd9bcf45dc27e99f93f07c5a61fd60ffd)))
(br 161
(pk 5 19 0xaf969966aebce1791475fb24ecf2bda655a810072d9a651523b581eda7a5155)
(br 73
(pk 8 24 0x28c456cf885879d12eab8c72f60f36dff2bfa54536a5c96363d1d36b5803e759d8777905fe8a9fce436e3694f5272f0f41e934f93e9603eb4fb394569436343fdeec926d36c9f62f89fc713ce4cae1bdbdb4169a48b437152b5fd6e073fd5d22fec74670d5fc0ec76f8c8b7d37907ace3f9a81e82f6c36ef4f9cd52dcaffd0d5fe821dd296e1a9f2acd67fa0a5eac4b4924d38a78ad3e324ebcd34549cfe69dd84cbb9d11275243a97a0aeea8aa9f1791757de6bc36536ca4abe7a9d3b9264f949d577888af48a66a7d0ba372e59e9f4bb6526d593e3a7a4e818e1eb46bfbcd1d5a2abe19698753a6f35f2f6e62e5d4d70eafaab951)
(br 80
(br 185
(pk 7 22 0x6aebe3669219a22673f7a6a73560f4bcb61622ef21e7b34956a70dc9b2ed7b4e744ebec691c5b577ac7dd026ac2f11bf81f57c0fc735e758ca693a349d5591d2c3efad8e2df9b6ac0e640b925e9aeb25c135663b3c5)
(br 199
(pk 7 21 0x1b1146d9afe7b12ff65b031506f64a94d50222968840e7e52f0e4d7b0eb0f0985e0bd6fad2f15d9a5f8ba4b0de749a4b75a38fb75d7cd33ada41e44ea0f63eb3d99ac06ce0cb5d596d7f4eabe7e53abfe8f921c370793a7b9a4d6aff64e8e9092607951edded119875a86f2f0ca4383c3abf86cd6eba047dbac5a6bb26c325c1e7)
(pk 9 27 0xd124da8daecd30dc595f1a533eafe698dc1ba779cc5dcac382c8efb228af73bec0cfaef2986ebfb57349370c1e1db4ea5c0ee723bf3765dcd0bf1430da41f0dafe067e69dbe532cfd15024eafebb559261ad37d8ab1ba59d65b2d055eac181d0bbf91d2f0195636a041d822ac1e0ece8fb0d23bac3632f62983e2d74a119b4473cbb9298b5243722b53ec675f2694477ab5a27d92eabc386e969267d58a3b23acfb32f3b6440b86af92eeb724179a393499db3fb0bcfcc53ad1dec514261c93722d61e2627d90f26d9e675d54090fab1a8bc66a0764e46b559a5ed4e6af1dfb038e82d4bae95f3d90874c72a8b2f018a9a3de3babe7db5e61d82bad145c908aee6966333af0e961b8549f63b33ce701b4ec9265cf9c8efdabe514921e6ad521786ea75580f9370ec3c74f2afbf64d514bc26c28cd018e9f6d93665d2f438e77dd746c7b26a5b654e7d8c3a8b5f14fc952366ac269704e68b52f03dce5790cc4989c9f6b6aea48d9f)))
(pk 8 29 0x1ce1f7b29a8beb03a361633a9ce4099ce75339d0e3d898fbae9d7145b678bedf349f58090f21ca63bb5ed124e56331b867263b99c87b71f61b45ae82f24c75ac69722f97db5ed9558b3c75d6af15d1d7a5d9ea1248dd59351c9a49b307914071d55da3303cd61786c545f34a29eb5e9624c75761b8be8aafb17574a6aa494733258b65e359e87524ca93331557c5d97d5d23995d62ac04d20fa49eabed7a5e3dd10617fa4a7726883c935351)))))))))
(br 143
(br 121
(br 159
(pk 9 32 0x26b15a9e295c766b21819a4e20b1114f3ee329ed2a6bf01aaf780c46e31c58bfd129cbe1f37a1baec0ccad79af8f5ccae22bf3bcbe0dd56779d82898ef6e89c5f031da3caebf0dd1c4703cd68b21b902beec55f94cfc6a8f4488afcfadd689ea2d3a719a1781e796173f32f17f4e23c3c47559a27eae9baa6430dce7685fcf90c169791c230aca72f8fc43553cb90f83d9aeb2bda52307cceae994868b3c91c0d7335b454ebf349564e9ddb817c7e0b219e66aba6f10e8e8a39179aacf5f93552c3c5feeeb77585723c4d7e1d4162f865ee997545bf55d37995d655816979eabafdb3c69471a74a5709c4399c8e721f0cb4ad7aecdeaea2c16d12bbf7688e550f90d7e22f0f790e3879a1edd83e697194c9a42e8564eaedcc79299f87eb610c42f3e47cd5388f5fb4a959e8b75b77bc553391d1bdb32bf4c3cd574be77a3e748f059bdd7a614f75389c3473c8a67ed39a1fb4eb485c44c6ddc57460638c7816ab1e95d0e29742e95689d582b2d9c485dceaef11ed1ea3846873917b4a5383c9f8b4e9e447fd328fc276f30f61eba3deb0bb61cc697a4caef5d73e9d05a62e75217391f88e9e288fa759)
(br 183
(pk 4 12 0x22df6572dbd22c16fb88650ac867266a7)
(br 153
(pk 7 23 0x83eda2c26979d30e97016cf1ed2a2c9770daf3347ef9bc9d1359ed19a19e0b6839b65d85c13e1bde744ed79af8b3783e2d46568bc9aac9bd31330ca2d2e83142e9120b0e717201dbade56c14c46bd7bf5ed916e4ca4bef9345e8a234d37b75e93489f8dd3b3905db807133947c9e46d478756a2acff509b168ab73f3d0bd5d34a3d051cd0143)
(pk 9 27 0x37cfd045d38b59c86e01ff50ea7f91c4fa5398b2bed10c03e5fb744717aef3ec6894c4ea049ddf7a8b5de710df6cd1c40f1787177a381ef533aa38a7e287fed9359e6f8e44744a93dfd4d4d20ee2df62bc983b1a6c717d839a15aaa6ed1c83272d16bcc60b8be1844fb70d3e4d636bc8101f6b0fcec9c0b5315e35fbe83167a6d90418a689c273a07c444e530ca76fe1bd2f974d13aa8b4f42f2384dea896bd3eccf509c3ff9368a755ea636bd9c0f89f0f8b6a826db0c3a84faf09ee64fef934a6324d43c0d374e572206345acb6694d22dbd2f3ffd56e34469b6bb99b90784e7acd4ef7987337e62a30188cf7d87a5c2d9dfe36e08e2871ff126fa683aaa37e931979314737dc9871788cb439461f69447f91c92b388b5f69b14b994eba3eecf37d34ca2ea1934277a695682d7f33aff83e55a083c359db711dfa654bccc169a2055d174ff4579b33cf85ce75188e28fbfcb4a9aaea7d5adf1336fac787ea394cdeb3cfc678f7784d2617a692f4379))))
(br 125
(pk 8 27 0xa305e75cefd8f24b5552a4879d6eb9cbeb3d162bf291c98c123c6a6e11945a73b766b15c95cebd0e5576a3d7d9ac9c519f0a2169cb720bed7c9e8309d5175e1769457e9b9dc34ac8e764e82aac4786a2d55ca7a079d68a7d5a3a73fa8d53ae70369b305551388ec1365499a36a1af516f9f67fb57392ed7a35db1add4cc3b3a231d9c7d4d243479af698acfb5d40725c741b7c31d1a074bbd5256ab2ab301c5f3a332897495e88d74a4700c34ce059ac5dde9ff3a23289743ff94cad2bf21d1f7be2fa63e3ee4934fbe18e39d3313135e8ba09dabab448f1e4deb126f5bba601a5d4451dd699f66a276ff48d5b57375a4d5917cca7da5c3a7f81c367c20a4acf1a471fce19a3f553)
(br 110
(pk 5 12 0x3edc307d34bc978ae711ab91cd21d2adeeeb)
(br 99
(pk 6 30 0x1baa26b0dc16be4fa2fbddea0a62a6e72d9edabba25be674edb0e3b84e9349c069d7cba6c1d6b7cc2f0cb4ae79d568193f1e53bec53d37aa158d15172d79c414a7bb)
(br 109
(br 124
(pk 8 29 0x1dc8f47a34d6717dee54a815188cfc30eea297ce9148cfc0b09a5d55af791a6ff7bb5e9f5742697554bd8787f1ffb63eda7a51a6ff5758787f4b84d2f555f2af07f17f2230eea21f04cb45117c8a7fb74fcaf03be6b9952289e74cfb13aff3c8c9a52d11ab80b4669b3c1af9f9574167fa5e9f06f2edeeb34f9cd92a514aee07410fff297759441f0fcb57ca5ea062c4661775bd3ed353e699e514b540b3144180fd446820f)
(pk 8 21 0x105b5ea1447f175eb544679d336dd9522f957dd16a72be793f03f98cfdbc41af8fc7753a2c8dcae6389a67ea745c5574e70ddb4de5107f0fa9c195f7b6894d3741e07be19c99bbce46197ab4aeb5d40e4f84178e7873ec5e3285d3f9a4d925ff063e4fc731f83caffa987758380e660971a38f0e7f9bac8c7f5ff716791bdd263f4c5122c78511bcd38d9c8ff72cfd301d5f467bd3ce819dab3cfb57535c6d3125ee37136bf3a4ef1bd4fb3d4a34c63cf70704ac7cf9a4876dc6669d29e663720b6d68bef56eaea54b4c3337119267ee206f26fca4823f51bb375a2c59557543ab45aae90bae6df2bcff413ef6b4ce19f816df0383cb990e65239ce8a3a67f8b9cd6983934fcafbddf3b3c82fb8f11c58516d46e269f5bd53))
(pk 6 35 0x234e81f554081d16f6d7316b7caf088a3557ca33ec97e943a339224d45a41baebee636890f6bc47ebb50ad4f2b80f723f055ba2b6422465157d3a0d76eb))))))
(br 155
(br 113
(pk 7 21 0x22d9e0caef3632b580da8af26d94d139340e5675d749aa248c4918ab8dc4d073f8d40f38d3c6cc4ea4177d8d0a207a29e60ba7f39145fa9ff4ce2fd8e2a7b28d4755d438a38e1445a0d1a2ca9)
(br 120
(pk 6 19 0x1063d5f6c95c351669aa48d87b8623e9ec6df0d58dbec3c16360185abee44bbb00e3c6ac63cd3d16afaecae5f06e3a4d87)
(br 121
(pk 8 26 0x4f9ab1583e43388ec16a20a0bf3e8dbe26e2b067e947f610d363d0b8556a3b9ed7734767f919c4abeb0d544ab4dd7f38818d0be28cdd30a67b7ecd24654d3d374ac760655b4ecf3bda63b28db8bfb442bec51498a3a65f2d321d2f0dd524da046abe53e66a0476bb3fc8fac0dcd5440d371a4d71037289995e7b7cc5a079fe8aad2fbada6ab06526fcbee2c15fbe332bd1e5f3c99c8feb038751f6a906270bf5d63805975a4e5447b298ef5d8357864cd40aea273fce27dcd07f3d1048ee0707cd27b77aeabf882e15f63ed4df94febb6bc2ad1e5d3ec9cbb1b8d05f7254937270bc51460ba603ea27626cfe4786cc5a6bab5e19397e5408750dda8ab0197ca9b734c377e41d4d6098f330f2af510bbfa05db85f7f9bee231add191e9cdf97dbd82e7)
(pk 9 31 0x1549bd6569521d05c51ecbc92f9bd8167db1c6cad2a6dc7a5f21da50a6cc29bd6ebe6e74baab8ca9388e9f6bb24dba2b6418a6a20d6d7ad5f459f69b9952f748bef9b646a3a21e367b02d374c565ea1cc706d2b9ca2ae1d654a5edd21a2abbe66517ffaf4dfb2119474b7920dbf50e9af5c60eda4b015dbe69bb75317a9f6af90ee366513b198f36e7da280d4c461623aa29bd816c71a7e8aecc0baa23e30d3b0f6cf344d66a20d8c75fa303a5e579a6eb0da2a9e97be6231d2881dba49ec7b36ece3043d09256d576d789a7dbd4734c50b8c14f95a919e8beb9bf5fb499f60c7dc91955f1b8cc7aa6ff01b894f3fc124e571057640434d9acb1f739eaaab86da81e1bb74bba78d418d4ae0730cd39b861c926e772ada24972bec122fdb8069ba9bac857c887ba87abfb99fe1d3adf6032f95d5d9f8f1ea49565173883defdb9c4ef29f2a5be8b00d5decd603d93be4c7d8d1ec43c79ad5d6e86e7a5f1db1c282f70d3e1a6cd61b95fe528b64c6e37269))))
(br 159
(br 103
(br 125
(pk 8 30 0x27c3a42668a06695073233a66e73cf905e487ecc7926d7cafb4159ad64d2fc7adc6b6a19a3051527e3c6c9f2b4a8d2b4162c35ed64d2fa336c585ea0567b441a94febf91fc6f98aaaed4aaa975904691e1aa62a961adc6bf1fafe9fd5df30d1750415d64fec7c79b52aa97999a580a5acf0eb745f4babe6b4e33055fdd29fc355f6ea9eeb298aa4a5c3a8601f63573b1194e349f1514e5f6ea5e8292ad1572a68d35b50731ff0afcc2b3726a7d1e9b8ba96602ad3192db1f12cbe9b9adf3da2b8bf398d587a565b29c2d3a9b9d87e824b17dce92e55cd3480baa43fa3e7f38d4f6ea737286f444bb7bb)
(pk 8 27 0x1fcbf8f8a1d4366f0fc374ee731dd3732a5dce91fc6a48f55ab40b11d3a1ea76d113ca081f3f73914698d1eae159a68a29cb1e22e35282daad1fdcdc9a36781614f4cc331fab83887dc81fa74d62b17f8729d04861d5762626a0dcc5d5488714a704cf973aee88d649df29cd5a693444d8ee7b3cf4d15da73da2bb5e374b0af9c47f0d116ee9cdd932697f1ee72a638ea660a2eacf970d74e53ed2bb9ccd087ec7451d368e6be1d492aedca7153b016c3c79062a74361a93209ee1e9ac0b9576be5ba6f405c76e71563b501554899c704ab4dc352c5689cfabe15e5116719a2efcc3f8962a3712d3a7a2a7e4d4306e2e8379e5c33afed2cfe92cf71a6be7243aa63929db5351f156e5f))
(br 95
(pk 9 33 0x4d095db5ef52d3d133da6d4729c37e319ce621ff33194e9a264dd52961c86c27a254a69c41246796d554e80f6d8f3e950aa9f74a74fb75d62a4693098fce6266d3343268dd2e6dad29c6dd2a610e192b7452d4f6eb5e8f318be1d699cbd15d30fa62a1b23a75152dd2667ade03c2b4e53558de53a9b4c5d2ac69b648c3a75cf281aa67266e914d5e9a4e94d1816e255c11b4c39c7caa79522784c965567afe1b8686f44db05241ba7499e9e53a678e31c374f8874e502c6399d376eca654c71b098e64da62fa4999ea088d7c39d17ea68ba92827ad34784c289676012719a0f8f67c82861b92b2f8a7e1fd493ec6da29a6f4e6986e3c9741f53c2b2775e4fb326827314117e47412ebd486e4ae9c82fa2d7d54b052b938dba29f57c16dcafa127dca09b953aab8e748dbf5254e56a9cd61a7172918378ad4db4538249a9c297767824db1e09b9779f33da9aa721e7d6eb4c46a621f588d76d7a7c12e32b9f5678d05e9a544fa3b74bef)
(br 99
(pk 9 31 0x82ed53b35ba5304a7c37de051ecf8f42ec16948c7a9baaa5e797cdded6dd4982938240a27ebcc7570a7cd7a092ba08dc54dd9078c20cc78daf4fec70da7c3729b54b02fcd298741f468b4fbe6229b86e9d6e9e8fe06da94c2ec781ead3d0dc4649053ac73c9569731b45874f90abe2fb906c7d086ed63f944ecd3b134ef4b7583e794b9952f3bf9c98fb9d5bb89a749f049951364563f896ef32a2a75cea1fe0b81e9326c79504b4bcaf57e37799d7f375de05910998d8e1439e353df493112f897af12c6e923bd5cfa0a826b07db29ba7ca48886eaa4bc6da88c586763f64d373135b7771b5214ba32ff76d15f3ef34c88d4ae223663163ef2b9904d6e5ba1b9ba9625a9eabbb08da9c95654a4ae6aeb749a140f0de7c463b2113b8e9786d376add0debe08dfdb22fbe625f7b0edd2ed5ce53b496bc4d4b1d852712cafa201b6a9d37b964cd6f9f7b9d41f2ac45c5696d103d731398e374dca84e1dd0f4172ac15af15f1cc67d4968bd137bf9372bbe028225f79046c555f0c93757e736888c882c4b7d53a7)
(pk 8 31 0x15446096a4f98d5a939abf809d31bb74d30a47ce8370c7cad8b06e1f02d38b1f69cdc9aeb71271a88a4e4bd73da87101bb105a6698ff5ead0dccf6a814994e730a60b37e61dda669a9f4e712983536784e53d9e218dd8ad5a0aab4b0254e667113a7331a14918ad4f2283e135db19a9542a3d052da69fdd25646e9ccbe1dd4eeb32a7c8fccc860a829fdd22705f4b6dd331a4ab84febcf26575aed2da617d541f3ca5e928b1fb5b723d3575388be72ce69bd7c29d3ce2429b8855c5f05d935edd1d08ac61b84e149f9badcd4a94b6d1b62ab8134beb228bdb21fc3a438e18cb7afb4db2b99574ee45d8aa15374153d764e8f0590f5394ec6138dc13d302f594d2c3a92d939d126e315a5d38295c3a25f5b644bd3213b))))
(br 163
(br 124
(pk 5 17 0x6d725014ad76a7e88fc33b57bc7afe0aa7210fe3b4e8eed3)
(br 95
(pk 8 35 0x1355576d33d87f3eb753f8baf50dd7f75a741b9bdbe934ba748ee353c6db3d2d1ccfcf582bbaae7d12eff4e75851ea967b2b82afe5f30e7b721ec57683097f94bda50af5b1c89e195ce54627cf4c4bbf8be34d11517c19533e98dc69fcc747110fe2ebd4373979b5fc151882e63c7b2ec68edd317cf6aabf030c889a71e53330d75919560b5a23ca95c1cccd7f13a091e2733daad638be73d24dca71953c87b75d6c709d988fdd7f568198cab41394782bd09cab3357cec6b7cd8103e1de6cf656d523bada66f2a0d7191eee55a310bb753e74f4994fb45f4d2b95e9d07338f1cd7b93d5d8eccd7f13f29a6afa108c9)
(pk 9 34 0x531393a44fb4e82e06349baa45f14e08a7a6bb0b44e75d507d3e093dd4d0ab403e84569d545afc94cf6ad13b573ba5248e3f6d13ff0f965646bb4495ce254da2f26dff026fe26953f26bad769d4271a6a1c2eb1854892e57d126a5564d470bf21f6cf853e5f50601cc5d4f836d2add6bcaed329e8723aed7f111b8afee29c113a48bf1e34b5a8b7b8ee2fa0b4c5a225505be6d1d39edc8533f666f9be545aad3db45ced357d1e92e917c7e470a004dbd4de47461d5567e2053efda4df9157b4ce9a531cc79b5ec3495f383759f92ba769c61e73a39c5bac40bf2e48e8f356d29c113f9fa09fba7548a7eb237a8be3f3337a3dce47bf9311567eeb410e6157b45f4fef537aeab3cdba50c95dd63fad209389da73595e8fd34b29cae2b92ce31ccd40cd7f2a480e2dfa2bd699ba5a63f410a64b5f8ba3f5f20a829bb4d750fe2721dee578f2381a9da1b9cbd2758e6b748be921957d05cedf2b91c7e66da4b3b)))
(br 133
(pk 8 30 0xaa6eefd95e548ba9a9d452a27f5d8af4b5f2fc9518c285b552eeb0a8def3f3b207f9d7e41f169f6d1930fc96f4df1f73a4437bd97c8e92d7f19d5c8f9517dd25795692af9e897af0735fc570a053fef6c8c6442271a5ef8145526fb22d3e0ecbc51b05ae1ababefc86847554b1b0fe2af7c3a0d49ab658e5f2f67a871a22d57d35fb3d3ed260a227e4c5879d0b475f95d93af60dc52ec6b65c955ea44f77b64f41b6a7a94b21a48b769beaa7da286bac1f6d499d876d79afdb6e3ec87b01301720dc542274a95c8794151d4fbac867227aab7733b64156e223b2598e269a2fb7c92be5564261f145bea452109aed2440554373dbbdb403b99d3bdab3)
(br 125
(pk 9 30 0x2f26c79fbf6c71adfcce8a1762c3fd923d1c343f549ceab07da7f3f354d33a2aba8162b0d47a5a7c0a970fd53ea5561c44e1d340ec75fc5f1335710968e896f9ed2f3a354e9d25474477aa7c34ab1b134e29d82e8f23cfc57548af20205fc956050df4c135e1f91f5753d80952afbd262af95c6a3f16dda6843da8beb3d5f2ac7e4b13cae4dd79edb3ce73c78aef457ce95a6bd217d1e12258ab89f7b40daeda88faf85b704c7e1d07ca6a434da814e8f51fa74f5aed23b64ab3ed6e8f57d98e2c04ccf649d22e9f6549ac9d576bc34e7f5e54d0c7d045a4489a4987df68bf2aa0b0e81c0bd127e49f5666b352b62cf5971f7d64d1efd71595f352a1f8aa58cd551c6af4150b7ec8697a2c3fa5c0e359a1d2ae74da154b71156569f9a8d9245468dbea09c79e86cfa9954961758d5f5daddeae718c6cfb09e341d9d3b)
(pk 9 33 0xa623ca67b16f282de77ecde5b3f1cb1e3a92b668714738f16b5fc34f81cd55cead7272c501e2c073dfe43f1d0d39cf69d4fa4c3f81334ae1a8b132a6629c12a44dd3e4c643224fc1f5cd7c874a9c88a29c4d22d45b64fb330aebf686b6d8f4561c0e6a9f4e87434fb2a4db73bb1cb94cd37d4571b3d15cab41218ab6b09f19f473af0578cfafd3ed5df90ba722afd7452b4d3f08dfc35268f33a29173a688fdeaa61115c9ba2553e7d99aa46361c0f9570d35f95fcce8a0b298d8d13fbb19b4837318fd3a6a2026b04937558ae0fb7daf9cca7b46bf15bd4b0577e305a0bb0e8f4b0967e9b9c412d9455fd3aa789916569356abee93d874f4d214174ad7da28fb9d07c3af5410b4fcccf4c71e8423bd5352bb45498ab1b0dc1b577e4d216ed15556e22acc34fe9a22f8d8ad3b6695fc14374adf638c79e8e67d2cab8e39630d569ed5f739097c3ecdf3ece29d33a8149afe2f90f4d7af19a576967a765d9a3af1dab43fafdb8531bc9)))))))))
(br 97
(br 155
(br 119
(br 135
(pk 6 28 0x2b836475903b0ec5d12675d58adedaa7ca02e30daf68888cedcfa1a2b926f6e457425b87c3c9cf19089d75113395cb41b3b866428dd6f14486d8b83ea623712de6edf15)
(br 153
(pk 8 28 0x19e30d612b8d93d9f4f216b7bf83cebbefb02e32baea7f88d3b6bf994a67f8ffd11ac6223063f12fd1871d7eb0bc437736eb329d586d4f27f802972b8bfb27d0f6d1aeaeb3fdea7648f94d0832e40b78643bac5d46df3fcf3ce2361ca917cfa0b61b73ac205fe43875047fc5459874272459771cbf65c6c6a2c7ff5cf6881ca61a7d5d6bacc0c959c2cc7fd39ab4775da56bf89ca62a675752cae9f44ed1399b836444b71)
(br 73
(pk 6 21 0x1aec46448acab30bb932aba0ded9f5cf1ddaf1aa052b5d43257694221116efaed7533aae395d1168dfd6e793d)
(br 165
(pk 8 31 0x66faa62cab27c6ab4fd0c7d7f352b46d756c80c744b6c3656603271b2656aff3385d5ec8c35baccf23b8655c4b711ec677f2b4695cca6fa5874e91b1dc3384d90da681b66375e032a059ba6f8d4e60c40576e78657550293388ab64afa2337d490bb7c6cc7fc4e6bb8686e279fe9f22aeb44a32b8cc6ce2e403b37799ceb1b5fdb0c3f9fe1d3c99535093e61c2c0b797580f646632073fd26a845ce6b98e3c38d875267c4f5d0d52e439962de6cff552ec8101aad7f2b80f0aea7db72a91)
(pk 9 32 0x74da686d5d63adc71fd9032a5752af0ed107c6027957427d1513954f2d793e0c541f3e89e626bbb915c571b224f864ee6ca7fd48fa42ce57497c77f8ff14bb0c1cd913bd89fbb3303338af5432ae8d0a8acf1ae60d459a47756b9354d3eaea2ad94913cf9e2445a193ff7cc047700524f52b1ef8d4c9f3a4e33a4d7667cc234c2f21915bb2a6573eaea27214103b31ec7fdcf498b4db2bb5e7907de2073d5fd5d63e04ff18618613f159efb90cdc7874b98eae828a212bf788af5e6bd15bf84e3ae80f6e53491b386796f9a8ab8cfa275756ece2bb1ccc05e14d499feaeb9766a9b2c23957223a37c3475c426efb34b0c217f5e0dcf273eb3d66535d8c3387c6fc8d4644e6cc871773fd8525d6531b3ae81126cd52058e80e24f10c7cd77bf986ea3aeeaae671150401e33a4bb9d2f6c02e1bb3052c567be0d7f44aea57613d0c870dbe5741b9b307d876a0e8397329b9e1b0dd2b0389f618cdfe5d9fe8a0b74956bf8efaf68869f52764542ee731dda2856e9d9063e4380cba0f8070b1b3678629c5388cf0816c2f406ce191760dcf0c9860cab8aa12ea391bb737c8a3)))))
(br 140
(pk 8 28 0x48861e4f6460c4ebfe82348f674b06ef455e112cd793b68d99f514a609c6c7a4ef9852576722be2410dc641a46ae175c26735aece4574ced6e15d9a3cd6d473a5b0fe81b1e462a84820fb5e30c32bb3daaadcce4672e71527d08e8cce713831dc9846763770919f4ae277886599ed26bb3927f70c197f5da99ac82355a1bb9d5dd90241bb7caaaa6ee916832b8136ead5fd1575418f17daf495d95dd29f43a67336c90e886b1ad0c7a68ed26536fb48f435a5c7)
(br 175
(pk 9 40 0x84d992438968a5cca2d05917f26fd98f877a53397e1d2f4ed1b5e0f9e285cf1b612230731adc34c2dfa6dbc45aacab4a6d9bc9ea5ec465f2ff82cdb3d2fdf92943a420df89951f2633ccd55c2eb01971b452461e98a921d934aa9ef09c5d6a621bb028dc576b0f638f4cf6ad1b19d65a517c893da3550598f09ac37758d5743346491b5506c70a91d0bcf419ecaea430d058b56756c373d5f0a637e4d628178ec0e791d674dc31c5767b2766ad107c366fdd466d117dfa0f82cce7abb5fdec7a3ab72103a30bb83beb4665aa3c58c973305a489c590ebf486f21b15edc1f5d9181dbe7b1e7883acd2b68909b21607186093c88f8dbe1b7cd354c073d9ea4359835730eaceaf990b99eea438c319c6ccab73ca6aae10751ee3de31b907982f1e536176886818591b5758e614d5758e06c6442a70a02ee7be61907cd3d7abaad0dcff5d9f5fa7133bacef2701b7ba6ef2a4efeb0a4d3c42986064123b2a42b5816273c9f466761ccd32f8cf4466a60d2272358be1b1860f9e4e26778866ab5485f220c73a9146a33ca6aba1b56aea23226700227710c9f4790a7b1e1c40df97891694b)
(br 183
(pk 8 28 0x2dd8e2bb5e857f497a157d5ff0e56e8f9175fadf0e958b0ee4e7f9c5313322f7df32ace4ae55e9518874aec7832cc196dadc6fa5a4ded7f497a421412630373189df30052435e9e33990a0b875310495c47d29fd767266766ca98f9b1ccd7f35b5e4fa9adc7630f14df8b0fec3d8c5122175281c3b2ea3497a11bd7179b13a6209051879a0706ecc356e4d30cfa4ddf3185fc7c9134f6add933695bb818a5c5d7cd6ebaba6dce1a0b8c41e9dec87635a2094fadc07421d0db4a9705c75725f7852825be630314bc529bcd9561d5ff07356b7713afe932b8ed358ed2220f10e86e570eef15cefe313b65988ddea663074b4e27f9be46c78b497a44a68d91ed245d75a87643bf03)
(pk 9 29 0xd79fa35828dd3f959f9afe35db9cd816b57fdbf4999c78edced288937112f8bf42af8fde71ed873e6096f94c1f3ce9bc554ad1d921ee4a31d876bf956aaddcba956d2ac8756ef9bd34c88a967842257ebfe0628b17418f87726dddc64ddacf24321d40995bef5341452f3877bcef0c334ca8a7a9f2afb4cbe5498488ece52673602f7888dc554aae8d248e63e439ac778484d6612e90f5939479592ae9b4677cb9b2d4f1650abc5fa52cd0ab099908d59cd6e9b565bfa6186ba8d06dfef6c92667b478e98527ce56efce756930e94455c0272b148526f50bc5d21cd43fa2d5a1dac8899a36945fc70fd24c28ddeaff86c4e6174cd3af9a4d322f6c8fd291f5a051ae74b37e6642e9cd375b8ec15d219e1d0448a9692ae9c56e9cc930aa54dc363da2d91144176b0d8f47c85e17c6c2fbda94e39fda249bb5b8ec97de05c702c34b391ff47aece63e1fc860752b65d206b665f5285e1ba56e90cf2ac875319efda229488171d6e8cae24a321a683475d2d12bb64cf0908a83)))))
(br 135
(br 156
(br 124
(pk 6 22 0x276f6c5034fab576c7fc0a437199be63f72f71ddba7cc76121de11e75d33c0b870380b72793799e74d7195d5f97cdeadd4fe1f49b8d1ef703395db75b9d34863febbd1)
(pk 9 26 0xb6c5c3ff8faee18aef2f982803c5abb7dba933f02ec98e2d95d137c0faf0fdd787036d1ea09fe3f03c238f5d2e7b4acd606f99ab0fd2456bce8ff6d039e4af5549b0e0f9adeae71fa5dd641066f630ae02d78291cab4517dbafd3f3fc7ff3dee8f49868a02d43fda120537cfcaf6d03397e51e15f704da18d782bdab4db74bdcf53aaa0bbf8d40f852be61d1fb8a5c2935fc26e1cbe1222c1b8d8e5f9b6bfbf5e25fde4fc03634ba2c1275ee7702dbec7d122a08d37c461f2a234eeb8093b935bae723e166fd6817f337e09b68623f7275a6d518770fddf973caf479caa9b621c2d0c88443401033fd54866a2bcb8458cce7b03b458704dd8c38320e6bdae1280a7d3b6d14782a4dea1ef5f6819c987ceaed987bc816037b4bbad1e729d05e9274021fddb31eba4f7df4baa9405d6f503395d95e936d3b15fc20c9a8cf0bacecce008a9f3bb19830699bb47e333b35980837ccd4542419aa157cc13a23301e02f99a9a4f5ad1fabe2b2e0a81afe12446b8ef08028f4999d3ebb0f632ad6f83e8c19a1cd6157cf182f98ec771f8a848ff233100780ba4dfedd478a88b8f99d7f039d53))
(br 161
(br 171
(pk 8 23 0x11203a2db26cb9f0aea5a00fef8e8f5643a19223b02ebf79db2ad102279cf161d1fdea52e540733d701dbc2a2242d75b1cc7d169723f89811db7fa95b102558723e7eec81aff857a42a2604d6f5c03a16c84dcdb682656ad8506409ad9dedcda0a42120cb65eaad2add7084e3b6dcb3dcc232134bbd40db51ed797c3e1547908b50432daf553b5d848f667aad07d755304fee2a17786c2039d94c898f6d1bf5d97be6b95acc3237bebd51e47a98cdcaea6c951bcbe0c857b)
(br 179
(pk 7 22 0x1840abf470beedad90f984889e3ca2445f95ff32e1c37fb6db10c7845fe1557aecccc08f3872d01edc7939fbebb5fccd6e9d378e8762d7e4bf8a6fa986dc3b2df7b9f4e43a0af645aafd)
(pk 9 30 0xaf72bfc52e71031ac145ea76f8f75c711d05e653da280f7de22fa749d07225fe449d8799d22ab844507dee23bdd6ca6bfb5ccd3beda8111d1ccf68a2f366dcf6e9c9b8d9af851395daea0413b453ac82f169ea9d593da75ac7ab76b9568f2bd69b3186ed111739ac2fb3ce7169ec180e102d63a347dc4e0ec56ca0bb69b24b89eaa2de704865e21d7aab2cc1f0b48be36e3b061ecbdc3fa7cd6e32fb85e44bcb18a7417ef94c67b417d64fd1d2be7ab60bde21d8a3d61b3c09d9e12daece56ef10e832be45d7d2e5803e1111db7c65cb0f6ce5dcead2c10ebd5158161c8e7f8aab2de210f81ce2d615026ebfceaca25f961caff884703969103e4f0b5e304c3c54e807cef61271488459505b257b79811d089acf20741a70cb87538656b220717c06e3be2a5ce0aff6583028e1d0fb9454e916ecf7df03a55bec6a7499d95acc6b10fb82dbb683b35a17a152bfb54c9d3d81c9d2a578cc19cfee29e88de84adda330cec8ccec194edb93a4edb9862b41cf9efbd1e95ebf9bce7ab9cef6da30c85a206f76330e549bc6fe70641c2d5795db2bf816748e18b)))
(br 166
(br 146
(pk 7 25 0x1f0b290efd294ff239ea4deebb3e80faebaa3db40a541335ecc2aa68f44b5d75461518d1e288e65aa7394c7466de4313191a2cff37a4dd2e35658bb0ed7602ce05ef9ce6f62e2ad955057205152dbaf5dbdcfa721d43)
(pk 9 31 0x1fa16c5cde1ae473872a4ce359143afd4361d961ffdcaf22875a84347aa7122b5eff3e83a8a5f2098dee432da1105ee162c9c4af7eb2c861ac3c78464c8b61c474352934ab4f6e11152113112f5314e6ca5039f45f29c84a54d23e132282b736caf65a31876cbf4ce46df2d8ee6345c5da6bc22c3adeedc67d6588d1567ab48a78c59087f238745e61c6e088bff57536d55c9145ff7d70c7143a42eacb0e459ada21fd2d9c4d6d93f428844c8a428cdf6bc59f5e809b50e91cf2f70361c5e0a8f2190aab310aece56eaa2fb65b40e1a1be2bd07c9acccec7a18d09e5876eb8dcf0c95c6347109111fc5a54d3c59c536b79af551d155eb89c6f1132288a336cad073dd0c54afc24782b0e2c8ed8bb2c55879c0ab770417f38dcb238f50a690db203b880e56658191cf57521a30359a298c0117dba06ad338cd0e129ccf8c6643ae234dcba91e591dba433199b08676980b8f7cbb6f997269a433335b9c57a332b8df4c054e54a710dd9153))
(br 179
(pk 0 0 0x0)
(br 105
(pk 3 4 0xeeed180d4dbad7)
(br 165
(pk 9 23 0x730485d5975bf4216aad115bb09ca315198cca68c770c956ffb1cde1ca35b23e5e75c35d042d189fa42bbfbe2ebf5cf2a4c653058469afde931dd81cca0fedf826fb5844be331d98ccae79ff7fcf2c28e1768e8c72e91fd87178093f41d968c5d6f874ff32843add1826dae091028937c1109be45ba66cb7cf088cecc63096bc85f35c0c4f37bf2ba9c8abacff6fa3c388e85c0cef8bfdcd731c3fa69fef55d5af1d9c81b7d1c9822c211f75baab2d198c4f6e94c531a29b74a85f330bfee2d553c9970e08e56ec6bf745be66365abeb711e154843a3d708ef898a605ef56cd7fa46ad60a0bd08e9df1fcafaa4652a2310f5f5698ccb8c4cbe1826de217569518f90b9510ba9cd01be635590465c1d9a42e03fd2f8e3476f1e15030ff54ba49d377180d4c1656813d6e13789b868b23b319fb8cc6409c1227875e308991c16d7aec40b18acf71e8855f4099317c5317c4ebb73cfa6ac3a7d5f56b5ef53fdd62a931a15ac846ccad276e88df5d60cfb868ab475ce94115d9b8d3704b640cd6e42a66826cc6b632bead32a3dd7f3036fbd5eec62ac857b)
(pk 8 25 0x3380f93b46f52aa5432156b15e6877d67f875045f2a8740ab6f48f19c2ca72a9f23c4c462df13ae29d77501f0baa7b84d556c7a2d8c9ad2e76841df4b0ec9851fbe3d037cdbe19359a3854c1ae3d0bad34ff0e95dc67a7d6889c76df5d64c461d21c8e7fa2aecc7baa5cb64deb2aec98e9adf0e9f5b2532bae3dcb7fa82ead658ab5d8ea72172bb64a6b3d269bba47bad3516df1a16aa867a2c74af7b6d29be3f91cff4116cc09528638e6383bd4969811781384460c14ab6120b3ea0cc5ba607ac2d31c08c7c42617dac38bb5245ef80ff257c2c2f75a0c531c4f55f3f702587355d84ca97cdc38f1f516694c3488228a2e94c1f7e4ff695d66b0d6113f5)))))))
(br 143
(br 161
(br 141
(pk 3 3 0xcae7234d)
(br 153
(pk 8 26 0x22c791788c2f726d7a6bc3e46188b236652be62d2def9563d2349b9c286401c2da2fb9eafa4d76d2ab48cd7db9567bb26d0489f745b8bdf3378ba654d4589d841ddf5d5ba0e6c88cfdd7eb828bedd1b8bae16941f2af9e956dd03fb9ee7a5b0dd16d281c8f44d2b0b74ec33dd36839f92e9c3e732bddac336dc2270383e439fdbc25f96c0e2f25676b3d75131f9abb6952655adc3739239720ab8b69711f2d2ad8298bf8bf52ef736ce646b3e2d7502dfc072702a7708d11aff3348fdb1e5e2c56c384d5ad7612bc1f1869ccf40e575ff07c9e2159473be3d058a4d0b77c41da0e2f11b5cae824d6bc8cfabb390dda3b40aca8a059cd679af7a6dc20517b7d7e964d19e153)
(pk 9 33 0xd7b94db16b0f859aa8c2cded9ac1f44b87fab72abd1bf84f45a8aab5a378388f81881aacd3180eecdab63b7b9c95659eaaae57cf113aff2317aab24c7c6b20516062d1b9b645a639a4d3b0507d144bdf2ac85deeb759fa51cc99b23ba737d4c4b17935b2d4b983e6ddf7b819b5c839afe133cdec8d74ead49833d7b7dee57491316db41d8acdf03bdd246437efbe9876d73ae6c9be408256e6b5fd17a26bc27bf9cab5b26a1403ab82aec3a27337e5734d5d43fa4c40b64d4ecaadf5305aab22f689c3facf2bda206bb390654d5a936cfaa30cf69aefc9fee79a9f40bf09944c1232852af5e4edb8ff460736c99af7644b09684f0e956bb4995cde7fb7ccafcab2d2ee847aee4c354e7b19be7635a4caed91681dbe7263052ac764e6d03319c75f53e7)))
(br 166
(br 105
(pk 9 28 0x3d73334a9b64ae0d2735b013d218770dc2e90df87742ef5eb4ff218f4748cd75e0eb9cd6a8c2ccce6b5530f386e6a47cf199051b8f85eaa1a537d14e4934ad46ae87435c9ae26b54657f9d5d0eaab74adc561a559e87f0335c98773d48c45962e9599a489cec14f9dab19a6e70e8500701a1f7daf695189c5d6ebf534db615696d5d03122cbb57c009bd39ee837196966b772ac0df7d1980bd6125f5fa618ae5e6b0baba467f90e566fa6dd46763156d789e7109b4a6761459eb740e7fb8663576e6aa96498df0ec9c1cdb7495cccd68c0c5752c0eaa1d0d4dcd51657d29bee525cf6bc15b34e12d2b4e663039a57d2f04ae00253274637e808bb530cdd5cf2694dd29cc0cf44f0584dfaddd5d666991ebd24baabee4d3d287a8cd67937b7d2efdb984099c4e2f0c35d429279c3482861fdb31e6c3276c0e1fcf40a168c873784db28b21b7706d388f9a8b21a5887d25dc904b97469213d7887fa21a6b5e3a0d19d4dfe37d192f5c67aa21c3a7fb64aeaae7b5e9335ab4133fc2f38f4fa23bb0d336a0bcbb78a33bef)
(br 108
(pk 8 23 0x34d399527a39931e3063d2c0cf253bdb2bd5d45a6b5e92ce4bbfc2f0652ed4b75b6cb9c4bc2aa631855e06633b1b666e7554b98c86d28be34218d23493947bdc0c746bd998c2fe9027af4d073358ee430e8be576ee33971ff0764854b3aa098ceba86e21c5f041b85f3405c10ef3aabf4871e2a4ec71f461db70c46ccf27f9250d8516132d9acc3ce33d7b7fa48a1ddd2a866351d3854a34bef)
(br 93
(pk 7 21 0x3b35c5f23664be980f4eef074d749dba4ebdcf01df4bb1a0d7796cae6ae973d808c36ba499bd0025d6ec6802b3d5f19e572ef74d6e91ff33218ed80a4938321b5492e7458f1ab01005af0eb9c377263)
(pk 9 35 0xae4bad88d5f3d931757cabab3d3505a53175767ae926bbe8b78088d524309ca9c26bd5661f71cecc74720c6febd3985a7ba5d54ce7ef35c1cc2d641099d847760bd7fef379e51630cca6024eae9de3515f045e192bf3847e6f5dc305f8117c6ba5219047417c519ad9acd8f831ad14208bdbaf9874e2276bf4f7c7fadb9c698be5c5b3b90c17e9709152638f5d5d13da5098bc0ead308ecd7de4304e0771afe3bc2f4277d208337c4e8c6dad9cf7776c789e55d0ee991b862e98bc1036eb9dc82327baaeda2c863b387a5036e9ae9c067a999b537b5e549f5811862f8189cb66b219ca9c6e34970732eccdb21b5cab13a309efe533d3e81b7576d2b7b81d855a9606bbd85ee93ce9a0d5b0c8cdcadd4e6a4325a29edabd514d8c13a286f93a5c10bded9527aaeaa874359aecfaef1861373834f989cd704805c3b6959567386dda4c1cc55277a35f29f432a6f774a4c78d727f197bcfa066b73d5d4535ea82fdd272d915876d80b8c1d3b0c8075bfa9a39a76cb6e795eec32e33013b6a3eebc178ed5955c20ebc57fcae195cdc6579940dae820b57515cf69555afa70ed8c6addee924b67))))
(br 164
(pk 8 35 0x746136f8eee94973cf5d69aba864735d699529314f69a88f641b4e392d9ff14e562989efe5fdf5f335824da6bde2fe0054db4ca6a19048d034ac7fc19bb7ab012db74ed8409f72a91825b44ef735be606ae8f0171eeb35a6aba5b0cb7c769323fc5ee7a1469a0cd57ceb72390546235585dee826684da29f5d5beaf9ebbb9beaf2fd0768b64d0b84d37a77baea9b4df6b0982c789a47dad679eb0956570bdbba095e5f9b519b536ea1db7deec217ae68b2bd9d3f91e0d7f7ccca17fb6baeb074b)
(pk 9 37 0x2d7295213df13d812bdfafc8ba7935f3983e0702ad9cb5f5684badcad5d1695fd8fbd61917812bfbe1bed16cdb37c4aebf4376759e0578e884ba3daaf84da4d15745e6a15d9a5f604a6ddcd2650eb4a2e9bc877b8284e3c35d6e9496c9de0d65c269fe0b4a34064edf5cc5d7abe61d16baded9bd5d19a7c14b642e178178d47ab40fde0d0baa6bfe8ed163535d9834ec3235030a51acd4cda67a203aa42c35daac03d75b0d75da2ae7ab5f641db0fe141fe3d1905ea660d8fb3c794794db456782c918eb98c0e23bb575bef9f3c336ad77ea2da26d463b7ac98b617418b6206ab91575fdc0e5ef05abd40d1b159ebde178246a7679b723daf9c72fb6673ca18cc3628395b45a6f73e98b72e8b3fc86cc00ebc4b0a79b1934f445f49f5228e8c3f2ec81656d985ed78cedd244e5303d5319ce9f37874d6df788dc2a73d))))
(br 119
(br 171
(br 156
(pk 9 26 0x5b9779b638c0e73b90b2bb093ad5755a97b8752b5af39fc8c5c65b40b9cc102e0cae3598e4ee3992eb2dca8cea81644058d4653e7faeda7cbbcaecc67a2f70327fa41f6fbac0644c207eadb844a8ef876db0ec5cab7a956a6bf29f75987aa5cf447fcef3bb8622d33930e32039618a9df141f423330f554c9b9f90cb336d548bd772161c663372ae037b36c938d6c72547b6f91596cde57211087c41586f78cf5e334b34a0bb5dcce0e38da387226f855b7b7c1f74c58d38b9d2ae1c540703f5a9d426a28167b27e911ac17348e52cdf6ccd1993ae4543a42bb6312dc533cc40771f61cda6a892b8c96d763ba49879bbac9faa22cdc0caf75e89872b6e2b46dcecc454d22052512d153971bd870ceb50c5be4b25d083ae64715298de4534df722dd53f)
(br 161
(pk 8 29 0x57cbb0f605f95cdee27215fc3afd13cdb238b40d763d132ed7e533f3c30df2efd6881b189fb6e43bdc8e6d1bc3270c19ab31bc9df9239fec390ec57ce2eb5aa637be9764bb4f9dc7cff78ebc0623bf40c1f16c31427e85e5fb18b867f8b4e7bae04196d61d3994cae960e11dee17b0bb5e1744d5e0f80e5a6ca110354529af47cb0e192d37543abfe5a031acbdb5cc7383fe8ba6ccb91df917fe334f36b3ab02717b94d95cf6c3ca6c392fbf12198dedf270701ed36de22783ec393464e7b71dc27e95db92dc7b9a545fc1d85c586e961e03df565a61323b8c548842d3259ab0f076f9af22f100e8556aa217ae337f4400db9ce5441421f10292417eaf97215bb5b)
(br 166
(pk 9 26 0xc385e6bdbe3fc682d15730e91c7a0705818adc5dcd903a4c775bebcefda3fd0e0d7b0e8bc8adfc38c5c6a2b89defde78b4901cd78c0b319c0c41c1ac6a45e2c31be0f2b8b12edc45ebf9c95d384fb1f2b82efb46e92367bdbe8f2e337b96ca71b754be970e1d13de25291f3d70c3a9b63e8399dee5b1edcc178d3891509ea5c666a716326fb682cae4b186c09b63df3a9c4ed8fbdce2458d2125ee6bab91598b73a8c43a2ee47ce269612a018ac5ae6f138eedeea312113b694d910fa1af642361cba9b7b9e83a5ce5c8e8b25d4afd7b8bc477bf38370e2990950b0d6c574e6babf5e24725c9c1671721771ecadee471533c535e73247a611a9cfbcfd13c552e4624f1317ad451b326165b337380ee77f81afff521f4ceb6731b216841922bf4167dac910e6b4cfd22ec2cfac5ca885e26fc50e99c8a444f9f230e0e7e95130442cd45b664c5c42226c27ba9f19fa36dfede1192336d05f5a0388ec95a342e8990e279b6482684575e36fe9a46ced15b71cd9088e114cba39b2f976d2c897ef380e7b1a08ed490bc4c7e6e3705f7510d385dd2b5797d3)
(br 91
(pk 4 10 0x5fc348729a56eb1561c4e7d39)
(br 106
(pk 7 19 0x3e4e32ee2a1d495d96c69c5bdc4f3fcb41cd32eb8641ac917d2921740dbf8738c774b07503b0e7fdd8ab3d81d12714f92b8ee922a4e21c54b7379c82eb0bc6f22d6c1c6fbb39f0e9af14dc1f4731934cc5716891753455f9550cf3fd59495cedcc3c5)
(pk 9 32 0x19870d4dcd41bb3519e17e987e91e2a6cb6e22125613830dcd5a3cec2692a5696fdceb27c546bddf5240624f3899134cf617f425a332fede274f85ea756467b0d343b5a379539c1934de07def133dd83e0e038895619b0d6e9a56b525b03071a2ccb0c6bc6474f846eaaca480fd64c7dcade919f78e3ebb99fe43f39ff3ac97d31ec68a8892eb603b89dc57d76ccfad378a4c602cd76d3788bf7f1dd3701d6bddc6958aa984c5c60d7f698d38917b4aec2f704c549c771ff4b3449f6c951ff490275a67eb21cffb70a62eaec8fce357ecf9089dee674ddd6a761c921d01d6e7b25d641884a80ebb5b04c8a6d5061d3dac3d735fdc653093975f22faabad9b57bf38aba41ee5caf449c5c67f8b5c3554de7758aa6e577ba2e1cce335b186688a7357f4206f3a2b0f557594c0efa550f88a4977e2322e62d565dee32dc170d262d365b34e7e102ff4134b069e2e4391d041cab4ea59a6ab289005cae95cc653e5df1f102922489d538f9df5e116cc4d67a5294ce45977682dd36aca25340d3e47066be9fc3773daf499c40729cc4bac172b9acbf380cb3dafae3e35dd9b46d48349c272a6bfdc034b17a48fbd62d91df))))))
(br 175
(pk 9 30 0x1f9afdabfaab64402e32573573c7b9233270fd0816a7ce8b841b95af71673b930bd3645e0aacc7f879d24e42ff71118444e5afe79a619b9a57f985ce9af6ca6df4baecfcbfd15a6f73d82cce8b1d2af5879c2474580f2e6cf18f537a442c273a501fac796c8f2cf764ddf30fb86fc22242bb3396d17a6532cfae8d8f601c85fec2361312cc2f6aeaece55e0de312abd4506ce5e44f298d03af4ff5cc969738cccae345722aa6ca38af462d284757af8e4ae4b8daa91d763f2599ed074138be73c46dabcd1a6667fc584dceaaba91d247fee3686599ede27f92b8a9fcce7a6bd2c974710b695a8f9217e7aa331f95a843fdbed86cd2fb9b26c9f9e9edee1b0656d5a8b178f2927f84db21ff3e9916676cb9ce3d30d8d10b8cae922723867421c8681168e42596f7c27409d685ef3106aac39988ed8879221df4a0744aa55da4e9f8854a0dd13ebac1c0710ce936a9cf852b2adc6f725863e06ddb9deea65d8875759e5586b0912a934fc3a22061aebd93ac7ec24ea9b8c478f835cfca2988f3b5d71)
(br 73
(pk 0 0 0x0)
(br 101
(pk 5 13 0x7aff63b9c5a1338a2c583685ce77b34c5ee9b55)
(br 183
(pk 7 21 0x4d73b4c5a368b22f7cadd316917faae01e1dbe2af6533f673198ce2c4c1b2dd74bfe5752cd5fe73d538d5a2f1feaaf471bd0d699f457642bcf83e4fbc90c55fc79688ff0729889f59c7faab1c9c038316c8a24f55d4ad7f09909355c9b54a6d971)
(pk 9 33 0x4e9733f1caa8b67909b69f87f84dbaf309537f9d4fcbf5732db7d160b55395f93a712238b38bf9705fca8e1fe383f55471b0267ede15f6a9cf66f070fd3b872a8d052b0e3f952195daffbdb3f61d294d818bf2c385ef6c8e47db5137329a299435160b0e244acb6dfa117938d1516c2b73a05ef8cace77a2bc4a6c3b4434e3547133f28f585bc6f7b01c6cc25ac71d1c8db53987df397e4162dd54486d731b6f645f18d93f2d1d22d7ccaff07455731133275cbf2aa1b1397716ba30ee35ff0bd8b97e36276fa5dde4b2d868b4f6133c8e27bf15797337bc496bfe579b65fa5d544eef06d4cf20eef8b4f6139f1ed2ec224c1cb67e3d85ba432791fe264ee1c6ee1531eccf3f8576896a595ae3ef309fe9711df026d2da6c161977b7c0ee239718d1fe6d302653f44a4b0f84cebb1519a5896344b3d8fc27dd0cba40c7caab8657bbfe354916b5e039f92e4c1a1db03b885b45a755c66f6e4ac8b4ffdf38cdf573891e1893258bad8620497bfe61db6cc54bfe8f94995f64b6dad790cf82dc3e3987431258ab17299cb5e22923f1be7))))))
(br 95
(pk 7 29 0x779ec7fb18740e36ae17f5a0a57039ef4c5727728be1306fd476f7156d36ead815e84e96ef4b5787f3da49569bb8dee1d6156a3308509bd4539f3c8b4b60d5d044368ca813267b88863827a008db94e5766b49b68aa136bbe3c8f2bdbaba86414aed323dee9d4d699cbe6195da4b6913dc5540bb953414d6ef5d9ca4dbadab66a9f575c45663fac438ea7)
(br 115
(br 175
(br 165
(br 156
(pk 5 15 0x269e5d2c5ca533818ecc603b78aa0ef65344869deb69d)
(br 146
(pk 8 23 0x10c92faf0d551521614de06748249c4e99dfbaf0398c8eaa2d2b4be61e17b46d4d0ba204b5f40832d14ea562d098bfb540956577cdc6bfad4aad6db86717a69b66f2fd7579b36a317c8e5be88d6aea04879217cdf09aa85e144e5be891c16679fc38fd7c16d1da572020d6bc33b2f71bc0e178327e7eebc8e548460e5a51889885d3991fa442f541925c685e3f7b9a7af0fd5204d50b3d25b96a255e1bf5e4be1e2d23801afed661b6cd2e06d95553)
(pk 9 27 0xf99104c9c8535b45f230701f7dc7c5ad1102060be24766f3f0479e9d49052b802531da0b8ed98ba25566cf189e1a7e8a905f2e0ef992f1cc14b98ed9afef0260e008294c1209f1b0f1daed9c7c6440a245a9a7e5cc3f2e72e0efc89e2045a2bf782ea82daaf762eab3f4680d6b5edfa26173bc5e63524e8332b4cef548b4698b905c1c19dae92ed96b45de0361e2d1023b0bd12bb67e5d7dc98b777e82ba535c7af20b8b5b7a6d551b3047deccd01977ea499c665ac564e9138a38e790b4505cfc1435b45aaa35aad8c0cb78814bb0b85e2d44aceafd29b110fe1594a1a3b058322adfcde9a1a3ccb84dbe035d4023fe79b425d4ecdf1922f4a6f85b329b9d2398ce2591c61901fe6cc072ed9778ed8adb45f491a802e35fc847717d2413afb705b05c3f224b8681b33dd52039d95f27069991f78a911fc8d6457af2758cef3188802092ada2197e4b6b7036bea92e0bc0f87900badc8e2d100bcac00b1b44ae55ed4b)))
(br 156
(pk 7 23 0x1fef69d074ee34af6cbdc3b90d09c676332a5566b1b68e1ecff070523719f30bfc6346d8e8c81476ae06f7dcc4344fe407db6440f935ea99226a1869e496c657daf3fcc7b4664977e808be235b598f826d34a60ced01d8dee22d786d510cc6460c69a9886136672b99b8dde7b0d31b0f23eb98af475a03857d68e96a4d3076f5b80e8c9aa63d91b31b6633b553f)
(pk 9 27 0xaa779db680fbef995a574b11c880eabee55d2874667799c69acaec2ef582b17d2b7cd5a77b8a18a2a4931f1d1af6d4171772fcaecc8434cf2e0032e5336dec2fd4a13974ac5ddfaaf26ebc16f1368ec5d65d76cd6d91a2f8741c33d78ec5f2bb6624df920d6d0e8bba481c769a98f9af0d4b12d750bd9c71b33fc26b61d8baabc68bab98b1f89454d17c5dcba90875b75e5b497a8c79aa2ea1eb357baabd7fd8ac7a86a8cf5ef1086afda46331eebe24d797329cbb587a1966dad79182cf60e5514c8acf659433195b1df543bed4b25c67af1d08f641a39b4884466228fdc7a3b238289d5915af996c618290bd17ba427050dd7b683552053b8344c3bf70ed2d244b23a73a03b7c074e832070b3be8a7b9116bc918ebc4da79f6cbaafc1303b44ca7b4bcd1ad754b2b4845482865a230c1f2f12110aff5e0c82a597f1e67496446fbc8d1d7a588ed1cf22137b9ec1f78bf23cb3bffa621111e8e97c9239fea413bb6d13da5cf528c9d064e6af6febde2c567a9227a73cbfb20e8eac34dd3031e48955872eae05fbed93b01c4bd655e22f7aa7e1af9dda094fe0a4d1d21275c7ee1259f6bdb4454bd63)))
(br 171
(br 103
(pk 8 35 0x6fa69b62d00b36b748ec661243bf24255aabd53e30da21989eb5de1a3b71ba513ce74b6d7c35ed77e7663f87e1febc15b476423b6573a764e72fa493b8ac37f5e006be0b4eed138666d00ebdc6bfb44e9fc8ff8e966a044f4d21ab3ea68c176b3a43e4e79fcd789dc6e51a6d344683e556f12b9d21bb256fbaabd8d7ed16aa94a477aa4b38459f82ebd8ac86559522f95c0082636755f1ff1da585f56ad8571a5404b9eb415b2e26bc96602bf9c5d212d1220490e477a8450c6d093f0fd092ccdb25738c6b5e3b151b)
(br 87
(pk 8 26 0x11db65d74b7721495a9268c8fd143f1779730bad8b49a2b4fc1f617073d0ce9bf215d131761cff4bba4328b49e773a87b3f211386aead36d3309a4abe4773d0e1e8c86b8896e7570cccf516ff87f5436565248a7c23852582525556e073787fce04ec90826b625910fc0e3616c256e271ff7e436bfba524331fd921e180decbd2104e542b9cece935b339e7ff45b06c1b1cddead6fba5e95fda03b78f61bce5d47fdbee5664d71a491d8ad12213b5d4fcdf0af07e3e1d03123ec560b33a7cb61b5906eee36a10ec682ba52674090bf9585379b36e1a4e8feb49de72573e4af44715b028d950de7e447f)
(pk 9 25 0x57ddfead7bbdb0e68746b2ee6db9ab22bce5d31775ccab0d97718e9b67d209953959c44b605fb85ff899d216883a3444ce86aa2d04dea5f22b895936f3a762c1378a290ce7f54d07ca516aa82c3a712d88c9173528d9b46d71420a039f9bcbf0ff9db2099c4e79f913c5efaf39dece96bc760629f25b0982d3ec09bdb1f779af05f397ecc9209bdc77d79248ce8f4cd3a7b914fa19345f85816a51d924be4762e44adcfdde3661ce1f3a743d422aab13daeef66da253a0b789bcbf4f802f36acba6ce70f974b30fc88f56c09e51988a983f8b24e98175eaa1f91089862a47a0c50917ce0380fcf5f0767ce72a5b0fda7cad661ed7bd455a2156b7b1f2bcd37b1fa7c4c3f1bf9c3583b3338cf44619e9346dd25bcf87e66a601c6c2cd31319c675f1ade86e743f2235b8edadfd)))
(pk 9 32 0x3946051c3feeaea3c96b440c4a6df3f37e2a7c1d578ae2635ed0feb4e37b0cb30fc0cd3a88e19a3a0bbdb318ab69fa63e050a9ac2dd907cf6d117e0e03efaff98cfc9a26dbcf0661929b76b4876ba4269230d3f82f454715d283a44ce1247f6f9bddec38aab8c6f6070bc8a7e5311c19afda361f9bfdcd921c362d3da299b6bd0cc899a9f1683e7b6c30f67e42eca673023633d13450e4dc15aff9be678a4ee940d2eae1f910fc5ef7b5230b94c363a6f2ad5a277b8b4ce0f9ed14bffd35e151121db5bbbf26f570fc6c075a5599cf5fa963681ce9e824df2fcce22067b25a282426ae35ea194160721c7635bd074fc6c1f0079a7e8907dea6f05ec84c6b7b02d9c13337b86416673c84ef715cec1dbe1f956ee4d22f9a5c2f7b63f8f25715c6e2826ad2be947aed0dafe6d220b1d99b7d2c4d6cbe63b0e908d95768b5eccfd7fda50fc18bdc16f6d14ce23590dd3)))
(br 133
(pk 7 24 0x277191f718700b93a59d143fe961a0e0e4414db5f2da6b7192c16979d3a4ab4ac016eed16c847232e258ddf0150b6868164f5dc1a0ddf664eebc70c6a731ff749c5b44fde569cdb834ecd78692ca93af64583f4213d6b45b587bf26695b5ee32bec9ec00f7dd847df779561fb95bbf22b839a25484db10ddaa9ec6cdf5dcf9be570752e2ac8ec86c721eb)
(br 98
(pk 2 1 0xe78f)
(br 145
(pk 6 25 0x8a4255d6fc81cceaa8b5fdeaad1cae5eee3d113b5e82e569106c6875b24ec10517c9d66936d)
(br 114
(pk 3 2 0x1d3cb5a3f)
(br 110
(pk 6 22 0xbb0fc43afaef699c4ebfbac67a0bd426092b9158ffbade2df3c764d65b749c47e47ef7ba4d2b05)
(pk 9 30 0x1c63f05a5647fbecc1f451108a4dc4a92b8e4cc686ff3b98f4ac98dfc00a3f5e168fc4436b983e8a7175bf4a8123f2705f03b9c8a76ccc4c9cc2f84ed001df04ae68f719ff0fdc6c15b0b818b0f78a3d1454e241eb2ddda585b3e55bac268b038a9ad39a3c8e5014ac07662f86da2f702488578d2cda7ed95335e1cc175fdc317f8ca90a39c4099c1f0cc162d268f6eeeb33e895d2c363fe8ad90276db85a16b94161375efa18df1cabf2e13138ab6d9bf870389727534502c489f3b5762743394aa587f0adbce87e239109f49fa09b5813cb5a2590c4bdf479730ffce5fc4dc6259ff7e55413eb1efd4e3e9012dfd7b8cfc6fb0ef5dae92bdf975aa9523604db91ed7e89b41c4f8571ba4d61b688fd5c0a4ef1b89ce1a5467274add85f410daabad5a2ee95ba42eea9788d1e74bbc6e60d8e81bcfea472733f35816671690ce797749cf55ea569fbc5be6bda333fe2a2ed8d271adb4246be338a98095b86855b01c83ce71852387bad2b78c0efc91cfc6035a36bf95cbb14dddb00540bad1607457a95d3e472ec6d9801d79c6e2039397686b7d9ef))))))))))))
(br 118
(pk 0 0 0x0)
(br 92
(br 166
(br 153
(br 143
(pk 8 25 0x4d14a5cfd3c47fb3b56f9e429975d945ce46bf076e6f71fec2976cdb984db7b874cc34f297d70577afd0389dae521a6697650a47ffe86bdc61ebf673ca5e2892062d5ae1d2b70f78677f9877701c5e8f3cc1135041cf2b999440829b6ef4382f2b976c37972ac677a8261ddc00cacda13da838d6dc674ba9e6da49aca5ef1617edb339950457769e99e2ec3cae9625d17e21fd7eac9fe8247db6dddedb9c97df0bf296b987641c82d7124b385bc27789023c5b7124d8f1b6d28bc6d963e7d1863bdb86d9160fe28f453c65dae178ca6f5101f9c331cf89bd5df7f171efb20ab996d2e17a241d2791f7383a5930abc9ba57b7fa0a65c2f25802bb1b2e41d1e6114ed793f03fb08533595b28b30cb9f45b0713)
(br 159
(pk 8 23 0x1189e8f62e4732a4c96691b8533576dae973c4b7a57539b2e44798684e92a391511d70b3bd34e43fadff42a4b01f597786dccfd6f1c67217fcff6c8fbbdfb2585924693130cde20176753d6e3b816544708162fca8baacb02179642929ce339d9239afc23d67f613c204eceb25b0ab726e451e616d4989e1a8b2a30a34556a4c0fd729d76d7679710c4272c866b74913e5db6fd959411792cf497b984ce791c20a7c5590a058b3f)
(br 163
(pk 8 20 0x14b56ba9c9649226903be60641c1bfcf0861a3d0885c53c7c7ad72a7897edb23c27a36bbf60735c53be6bf380fee654126a1069cf885f5a35c9acf6908be2a291086a6da912653ba6d926b99ab4348dfba717f1223a1cd2c78962591da5c65670adc29b522b9500c59ebf8887459b6c093e5cde11052e4855d852e4bed2b2729739b5cd4f0db3c29bfe0de6893976eb492e6a425f19c777a11b5822bfcc0a66a7affaece4405eeda6ba15b88d3885d7fdba5482be682da1a2f7f8bf2925f5def8b8de3f9754be315cd1603fe89e14d3ded847c242ed6379109e14f10386e27ef9faac82bd807c305a53f)
(br 161
(pk 7 34 0x5fab8395ed0173aabe42ef6d25126f450dd34ff53994fa2e9b45f62ef76ca9dc86787bcc36e6ee9a6578a101d2d1e4d220b04fd7b238822f0386e2babcf10aa77b90e278a9ff163ce0407133df4afd95997)
(br 133
(pk 7 18 0x1321d8113c3a42eb99948e8a694d5fe719109e5cd6922bb96da08df2eff0e9ceb2e0e05dcc53e0f89e2ca3fd1c2eef267209120a29e4976f217b5234a8d2e47111334a390b114bcd02cdb3fc26c6ad70bb8393dbb844139789b785fb09ab4d67a9769)
(pk 9 29 0x308542c92ad7ec542aec967ebd25dd2f6614733f7faff0f7098648bf97c5c92a913b637ae9fa6a4b62fa5029fe576925e625d482a5cd3b497a78ff358928f8ffc5d4f23efd1641db99e447c022f739bc9fc4ee73c83b306e07570646bbb32bfcdb602fa426c6dda92b401397ccf7d74273a6800cd05ab45fb709e35d1ee164472962e62faffbfdce672da9e7d6c8292fbc2a41daeddd5f25b69ad5d690f2f10e9e63e7d0b085dafe26f3cc582f862491b83aaf02d6786e9a7b2bd3147caed5adbde438be05ab9b428160a7b6702c892d5d1a8f82038058f114b81cde5335c6d77b882073ff0f389820bdcc5f6e16627859f4da7717cc22087708bc4f3d4995cc3b417fec91387b41c2558d7b537498bef73d0a2b85d2d48be0829f56e2bdcce9ad17db7bcd29146898da1684009e8a5de1ad2416d227795000e18b4d3484c45de429317c54bf5a9972484e3c1320ed4b3174cf7e97e05f8b02e1a248f92edb34a47c2f8213d9c5650708e85d6f0b7672eb53141d7ec4f5ff0d4730310386e8b3022ee945dcf41d8262f1492ae2fa5dfe7e8ccbaef4ba289eb89bab2a782adcaef741718a9ea59a87f0d43a3))))))
(br 125
(br 143
(pk 7 21 0x146acfbf8a5b5372560cfa49b53d118bc3547346b6e3553b64340c1c0d6f81c7709ae5d5e4e595a284db45d35410bcbfaa35055ba6a586e17406145b6a2feeccee32ac06a71fcf98dcdbcf5b8ce964335c96d933e1511b2cc340cbb6a46076bb6a4f9c06d92333bf45d09dad678a4f56e7d8f)
(br 159
(pk 8 24 0x45abb6999085e24f189c8f062aaa45cdc2b1241a7b3837291af371514998fe4323d5f0ba34d5ce339aa0524833f9ce2615ac93452573f06f2617527742933817138e17d2c29272e13555d534c6b3c6aedd2b719cab75cf19d08ce2aaa57b0f60ada02e945aedaabe4d6919a1b5d37a724c1da77ed8e8a211790c8a266d4b12d8c898f39e54578a757afe681a84263f9ca0ff35f49707f134bedd19b212416f2351f8558f934db2bf9e57a7a9c266f5cd05ae1fc7e6176b2707e2f0ea0a6f383a2fc27fdcb84e0bb9c480c3773ae635738e8d224bfc3d999cf995d678740ba717d046c2717caea7a58520a7710b19d2008c32bb0f1dccf6e06e9cae1)
(br 123
(pk 8 21 0x78b7c36671dd267fa4919679fcbcaeaa2f8ce5d15fa33460dd7c8d12f43f9e11e8f629506e3fc73e83fc21a43b1d080f68928caee56d47339b033c86e7ecfc8732b506acdfb2b5951513a91646299e4bcfc8c3785b487638e95a21574c46afae933885a48e063287454ce7fa4cd42a486a14fc431b88f68071d17e3f8dfb20382dec5ff89fe671eef83a8c978a3d53cae19a2b9aa485eda06fd86e3f26a3d7)
(pk 9 29 0xd8913cce6d25d0469741a6aa79a02a3ec6638fe1786acfa4e392071adb821dd45790d5d990560de19be674b85eaafd9a5fa631993a6b9c740d92f606b3f124db8cc370cf73b8621ab8eed7731adde269d909cdf0e8d412b99cd94719873068fe8115e6e33e73183a36f9830af1ae9ad1b3047e47429747df70c8f97e2784ca90bd9880a7f358bffd9753e26713fb3e715c431d50227bc4fcc620b31a25f9eb45797c7921bc4cedd17c6c285f3313b9d2c0d573a5373f63acce7a9fb20eb38fff139e1cc57b71fb664e2b86d0904965731bd1ffce45bf40696d606afc4f338ba428a2bc7f0bee625dfe1addd7c87f7edc378816c3c74062f41a0a97128f086d3d1a0cd2fd1f86cf6230ae7a4c84376c95199088c3ae7aecff4989e2cf4db118d7ec2f05e0bca7ba9e8e934fc1ccdd972ea1a9784c25733b646da9b1b63a5bf0c66b66132a13ecc466076a4b88c3a4703abed05eb7368fc1d866e3fc1b36aeb9be050b6c87f338741de98f))))
(br 146
(br 123
(pk 9 22 0x3ace2cb9426ae827315b8df37317a7815b607448ff052e84046e449bdbbbf665c23e75d3fd7e965f87f0cb680fbe4398628e4ff7a2b9512fc2d4654d450623d3c471788fa50e829fbdc13837334973be1f30bc2d2abd81269a44edaf7d9195ac2bf7c1981fd8369e0750b0a25b65b53702c5037ef4048929b6d605544f0595e062a79877d5d978e47435afff50c06c087e47377558b84c2af7e9a99c67ae9fb748e806f4ae058b9a378169e261dc7e577e219b524bf856719cbfc5c671c987ee12ecebf6b2629784ece920a8e2b21422b5fc933c09750dd2f1ea1c5f91dfa95986ff19d54b74713e9e0ee43490d55c27fa9fca01e5eb3c8730abb020af6d34ff694fc1e0c6d44c7f8ffc2df92472b8ff9a3fd241e09a5dfb45b67772b7944ddaa5ebe5fa3fe681e434384bcd6b5995b1cc876fdfab7349eed02827767217e49b37f3d2b83116d4f47474cb92fca2782caa3)
(br 96
(pk 8 23 0x1189769464d28be5e6caff7526cb7f4f37e85d3f92f6fe69737edb5751a12316d95a8ac1435c66fcb8cf38d77175199b80f2bda54afe7a0d6fe9c4bed4711360e53dfc05695b0fe186e0111c0b19450ea1313c597eafe07a6ab52f55245772322b26e33c46de56efc9b81b7567f38bf0a22bc05c95d1dd65c3739e0bf4ca44cbcc2f2b53c659adfbdcbfe4ad4db02415a4eac2ea78bc8b4495e3a815e8ad12bf17899252ef990ce6c7e650cb8f9bdbe4f29e179649715e160f15f57a70aec3a238f)
(pk 8 26 0x5748e9ca974b645f1faff80c37688de9c6d282921e83edc4b431e836fe22b19cd6e7aa91cdb16649a5ca3238c676457efdc7c57a9b37fa4bf19cbf6cb74274f002dfb91e931191bef9915a2918aa9d75df8bee5726ec907e468e66a19459a5177c733f8a81828c769d764139588adbe92670c8ce1427c3028d53d5c6b6e6bbba49c4b15e72af3fc57afc267a8f8332e0b0c697c4856185f2e8c716971d4814bfe3e2279d4dc115fca3391e29ce3f3387f20adc374fe8dedffd90426c738cb869211f3bafdb6dd2dc9e5b952c0b65408194ed639073032bd2b570025f0d138d7cf09fdcf518bacbcd662b671395a15fa13a59f382005e907dce7aa4df9595af7233db703078898e6fdacc7c0c47e9cdeeafb75cf7cd678bfbfdb8411d3951d)))
(br 181
(br 83
(pk 9 26 0x4bc54e90a792ba62aaf999ca4fd23d72ed098c2b1e1194b50a4888f720c43234b1bb8b6a2e40d1e466737b672c345719b9219fcd765908a4cb0a575f20a72dfe0bcc7b4cb4614c5cd12c448608c77265ee82a7f499ba541fc19d31e8b3199c5f110ddf8e33672dab7e5df8916164bd9d54291fcd72a2bb7e5142691abc9bb2472ccdf83364b6ba944ce79db6e6d60446115131c49fe25e59087fbf5519de69c131f9bf2f10bdccff146d4bf64b17d2e28cfe74a5c32ae413786cce7f90c8edf9534e6ee294b9fe676539669bf239eee8cbb6a781b5dc6dfbf646548a33f95c323bab4d5d27a33cdae50d99d2e05bca5e464e7bf0c9bbb7951fe5fb02a7d5369ba858c061aff773184ca72c058d9b52cf2448915dcc04d4eee4ccf24935190d8e7a433c669feed9258f644d178ce5dbf2bad4c5e1)
(br 69
(pk 7 24 0x35c5108cbb7fc714be6e3728be822bee05461aad00524f7d733060333493e89dae2bba031169435fb479452c0caedcf2e9afba4bda14b7508c6e947bd37e218521778aba1792d1621cd2a5d0c9bc7323e235102e3aba526fcf5fe662891eb82f820fca45bdfa1726b8a5d214eee58daf453deb91452d1e7957455976e08a890c428daecba7)
(br 62
(pk 8 23 0x296728a6aa91b089ecb0c72f6ee654d697863f219bdca130bdfb134542f6755729bdfb31d443ee5899183f9f9550c3394b5d854e8ebf14e2787f21b2cb8c7977884e2cdef18b2fc963c62ca5fb2183a439737fae45ad8dffa458994ea26199e37fbe6f2fc7f1fa2f2a6fa3e04ca63c5fe04cb4dae8bfaa591ee7239465228a5ad49b34e825394f2e34516305d5b6b82a5f2c2ca5d879e84cff2304ff62925ca83a2a1337cbf082613c45191c36df430a4e5b4544b510d8f89)
(br 124
(pk 0 0 0x0)
(br 104
(pk 7 21 0x1e5be056fd78cba5e3cc3130c59fb5af52f9aecfda2d8cdff7338732e44efb87878136ff0b2fd62e28c31431e4592fd3479fd606a88663ae857526bf394794b5cc23a5759ca71a3385146a87ec614ec896862879616433c2e1b1d3b67a9fd76e94d51130971323aece625c337a9c011bf0b88161e7fb0244b3ad36631ef8a6a3)
(pk 9 30 0x332324ccb1f9e4a5a8e71deef9996c62306574fe231a3cb39348ad4889469a6972c17efc09b22b5384432365875058fbb8d5b63c29219502f89394b802bb31aa86409e1f361c9443a693daa2051e9742b44aede4aa6a791a11c497e84633933f1224f2ab8105384dfe95d952a73d0991887ee1a54604c5e6247cf59980a1639869c28a16f950b3171491dbf0041b76ce0d7945a5e42aee04ff0d864b6df1fb8fa5c89577c4c5f7e616709981aa8fdae305d7887435eecc72b978a5cf4261b85c667cb0a5f4613f23659fec0bc417ae06194f9b0d3396d8f2424b5d960269156fc0174aedb461e522aaadfba5b5c98535bf150bc7439293d5b125a9b384d2df8a8c8822f14b5c680b7246790e86cceae06e12353b02c68fb3a8ca6ec4aba2930cb90cc66ea39127e05ed4d30354e961792fe0b06e16b90aec7ebf224a244a31306535f48f3c72223963154b))))))
(br 124
(pk 0 0 0x0)
(br 174
(br 115
(br 62
(pk 7 21 0x8e278a8b24113de32e3fd18df967f64bcd20b17650fcc3c1f2f218722e964d2b66252ef3692a7865bf06c6b78590293e1888e2edd0dd961d11f2cad49158592788af5cc077e005532f25839ae6976e99486548fc527aae4734fefdae66513f64321ae379b11070d7b5257c5c014913c8fb7ed90ba44159c989ac35c6a78592a47cde5f8972ef36192b89ed9e5)
(pk 9 32 0x301296cbc44047ee76bb95c590fd4db31e2230d0b6673f9c5f0cf3195f681926d48ccf429e6e26cc3e9e2a2233270c3c17858c89f9e491d17cc633e311157a750cf0fe9feeba90cdae650eb3073cf3df35a91f98cdee199c5917c0c404151365f96a49e621524426c4914b5dbf2febfba1cf7fa6a5e5fa9b37b8cce63280826c54e791112cc1d9585844be2a41969b71c91404283fddaf9b427f73186c0b2331e9248be4f1aecd2c7a0d02f68b2cc0c54142a96196fc023a599e8be1bb017a96fcae636cb8d4f39fba0cfa79e2cabb837b5223ea02318a48daee4f0cf1e49d240b0a61e015d4b909d2eda02f0b536e961e902e93ab0bb86f1378338bbd3a8012ca9ee357c1b25994f495724a26d4f351f818be1bb236cba59d2579472af81d7527a0cfcf9206da19ec0444de0770c4f76cc05bbaee959e43227837944b0098645874524bcca6fc3a1632bfdb4de164caf76941d0cc5f9dae2f8da4317be6df9ac5f0e828f31f29cb0fcca22e505875a82f0e8b1f073da729501da88a5c0e60c5f22d8dcf3423c481ae67a22c5eaf2b8bef70fe8c431fa58334b6d4736dd40b959b6e6549751a7a1b994da55ee23b19d244573f0fd2ee5332907b9b))
(pk 9 24 0x23db4a9e9c8550c2b162f8fb047e579fe31a5d16da463f6a2cb2c05864151a181ec63ba37ec97893c82c008532c67685ff725ece2ac165d268d11bfc008dc07b2c15e88f9ccb3f4b0d45498ed9a060ea377bb65d3ca63818563d2e3f2bc86827fb2c7f4901e3ea58ff973d1fe3a6603cff05fb8d77e09e7f4c4373526fb5d2df913b2495b30f7b9146017aef5a3b87726adab88f7e273c92e5921719b7fc65689fdc40a4b90f7728c17ad9e4ca1fce7dfaff99987e943a1b962bf967a079feb83f1748b1cfae786417bd04e0f1feb9d3b407950146edfb502ccaf235156d03491a0dc3bbd72b6a587e98999f48e72a5a3c569e23c96376972cc71d12c472e17eb4b4d9f8b23295e06866b0eeae1dfdcf21b2ff1dd752dd1020569797ec3c3a279e42cf4e58ad0b0a09e14073ccc540406cb0dc3a21bd15f3f6a2bc1e05471fe16dd32dad8c6b19d64b91197ecb329e4070c416204ce1941fae18f2c745fd3c5f82d1cdb247916428677fc5cd29))
(br 209
(pk 8 21 0x4bbf62e85e1fd54972ce16b8d2c17e8399c8ec32e7af6c2f7887497ac9fe678935d95167bd75bcbf53bc5b222c0a242f70d8e4b7ec8ed29f8e723b5243aba67632ba238876b39b62d2f17ffb4495ade7f8ae7e4ba33183c1d739a53f7900e6826463c4b0fdb1bd09e163b5c7ef08bc134ed910fea826674630b74ce0a059303638b2fd9d4cba3c0d9725f09e45dd5f0981a2dfa544b53aad44e70596b03cf7698c0e930e975005ca9c3d6667186515ffc25703b8505265386a468c3cef13381e574d2bca26a46692ac974bf362b868339e9e6d8f39db4295fd9cb)
(br 114
(pk 7 20 0x30b74de634b8526301590568625360e09d9d48cce0aabdfa9798c832e722fcb2c0a2c46473495dfa339487fae5f90cd71307c5ce194ea6c81076eb69a5852e415bcdb8f95dc5fb390e09b015ad360083c07b022052b5a6c594bd518eba288e5990edac75d99c13d7478a8a4015740f103124d5db79)
(pk 9 22 0x3d392ede473e139fbb85e4c3ee4b949cf76c57bb661850cb4eb557ea6c7b94b9db505bac7d911cceec3dfe575859c309dc52bf5db652672fd98d2e61985180f8f19c3bafca8527397f842933c21b6dd2935544b0b99d87a76d76515fb9e44378b2bb6fdda7559d569b015aec2bbcb0f28a6c811561e670ff6d91050998f863d089481e7b6bf4112ecfae0579364bba77cd1293cb1e79e6bb9d9826008379e19dd45254dfc5419e771862384e71994be62a65ecb9d7703439e77d774fef983e70bd499e42b76008cf963cabb9db215722eaa6c015db30a88c7e022ab38a7aa8e1538453d22abdbb0b205614b184455bc9a3d14a198d2f4bb6c5f9e40f8919cfd8f59f09cabb8b8ff4bcc68c3ff09eff303cd2e72b9f40ce4158e55b651f047cf0bdd4e7f9181ec7e5308fcde933f77734aba7fa0b9c8db249913df1c4c19547e6611d739181956576ca3d27974f)))))))))
(br 159
(br 134
(br 182
(pk 5 15 0x25b8c8cf7c4af0574a3c47343abbd3ee76387f)
(br 125
(pk 6 14 0x15b040d4e3f0028c40b9e29923f0fee34732b89cd2097cf08e7e14b01ab768da973e6d21bb)
(pk 9 34 0x12cd5a09acf123fec3e00b91648654b641237c94d378540869409112c46b44dd0a7f0cb643416ed8961fd76f2cda68f499caf233472d8e8269459521a2f88efc3b693087da0af46f9f3c436219fbc9ba6fc85161d03cd2eb0f88b1d264b04a7cf4fbcf06d5636a5c78960809f82dd6e473b44747d255a934c472f25486c43995e8f67d5d2906b1761f4f12d33eec148a6f9e9db53cde44e2ee505b4ce2c82ca2b6e9081f015e2ed9356ceeb2a429d67eba39dff8801587c812a4586da89b7cc7c5970ccf0c4c3d299e25e4bc20623e52ae9732cb6435b585c586bfbc8e5cfe3e22f173861f412a4f299e436d8c3ed8a436d0ece62e8fba54f7e5182a4a48112f47857f6ce1e2e6f428c3c3f53902964407db21a9f3390206c5d879b6ae8288b68fe4fbc4aedf9b72c448eec9a79218f2727ca786c4ffba42e7a1fcc5e9e79726e8313667c44a7d0e2cae6d5fec73310d0f46d5249671e403840b466dad119110ddbac1baea4c078e61cb478205e20086dd6220ba70ca4dba4d26eaedd52f6881ed27c398165f1e4fce52c2bee40da227215747a1444d14b71a9e6573d0e21d2ee3110fe2c994fc43e591bacf19f05f4b1f9ca394c5)))
(br 182
(br 176
(pk 8 24 0x25c970fb9d7609cb6b70314d8207e5c1229239f87e1f938682a3dce2a4bb9b1c2bee60db3f4387d2f7889ec3c168c6ad761923d2da7f7cc145fb5d9ab526bb4792d6edfa9d8e3babb14076e4afdcebb9f0d79f5fb1dcf5db0b44fa6ba3ebf63a3199afe8ee2d952ed088eed88e4c128f19851acb67d153cb1dd60ac2091dd2c6babc57d38f33e0ac2978d09a8dd67945bb1f949052f57f9fbc439cfc22277a5b452e228a4448c8e06e735b5d7ed12bcdb73cccfc340933da45df82e59d23bb44bf215d9f4544f07c12457a616d658a9ea3344d475e5)
(br 186
(pk 8 26 0x1293613f494ba3c136cb719fb0930f6545bac3f10f358ada3fa184251cfebf1350e55a7f3d34d1c1023290902662bf61e1f9e96dd60704446e32cb2fdb0f498a8753dbb63660bad99964ba34104dbbdba8a66fddd8cda21b9522a4ee155d0fc8b47bf03ffd6d0d5fb2d8c7ccd76c66f421d7e8c670466143fdfabb4e1dc9a8cde2cb2c1fe510e05cdc7107bdca8abf9a90aed8e5f83aaac1fb7)
(br 161
(pk 7 30 0x140e121e42a755fb5cb642222a8f56a4c96290edaceabb66ff366b807e6c53ab3bb25f843b633bb6e19b6b3aa334f2ccbb5618b6bb9885266c2902eb4dc51244e586bf9f4962242d11536d375db5ab0d6753d65f3c2fcd59f1896772ed75110905019078fb74bf5d9aa4cae9702a5a3c544484c252cb1dcfa09a788b764567bf0fdf1f478e61124afc3de271dc12f6f9c1f)
(pk 9 32 0x1f92bd37258b0d24451bdb7ccca7ebcbadc60a09d1a5c3532e7c4fb39bf923ed2aba27994f25dcbad371421c50cd188f3f763bb9e3342259575f782782d1a6e989fef19a31171a5d24bbcbfd1985dc9b3e79329779714651fc4b6888a4a5d37f64e7cf13f764e0fe4ba780c878c5e464e6da5da25732ae6061db5ba49f3d91d375da6b210d1511698352f09b4cd730ea274971b9e221b977a71ebf228bb518a5d97156a48f8889e1bb4ce7cd12f08755f9fa3f85864e4fdcc59092d3636f3f8faecaf75ddb4bccb34cd531215b8bb97f7b329f8f8ee092ec7f6f0971972c86bf8bbf2cea42dfa5e2212d7f4e8f0f852d719e14bcd4bb019af1f5a6c6b1e5deba089e7485976cb315d6232a5db783fca07cca97ae61990fec160fbf2e7b5dd697f7a49fb3779f59e2c82da507d2f32a6c54be3934d74be7))))
(br 198
(br 70
(pk 9 35 0x6d15f49dad9c2493f79b53c013684925ce5010a558e7d52aad35eec39f85afb3ca6d369f829381b25dca5e5ce7c871497938f41b97e1081fda694954051baf9565937761e328fc61e29f37f36d73b65fa30fc297cfb5cd63db99384e014e655374d62ae6d99b8d6ec9f9253aace78db8cc2ae613553a48566393db709cd4e4017195d76da092fc6a61e3f07c863ca5fe18aeb2d9b2d5aed7345aba57d730950aabccee7e98c2ba852d96d4dcab6fcaefcb5c86e5761b16c5ddcf9f3395f06ca42c50b0a84ef40d7341493369c78434df0a6984741b416a4d218769d16473277289f67ae23b9516d75f255948cb67b5a7f314a5ee57ea2dd6d5ae6d756b4d372ac9fd957cd2b73396c0db4141f53c4e00827f66adaf766d8f0a42be489dbac090baed2f14bf4d5169a8f66da55067e04e9f1d414d5ab4589e99e9a8a13afc52b9a2416cc82b69900b83edac3d1f0c42b32f4d759fb1b17dab348a4d5c50fcbf35c09172c0733f69eb82c0bb59824b24795ef)
(pk 9 28 0x12cdb557eb9dd91eb9d642b2ef99a92d736ad5a2a8b05a5da77733c1f12db453de259fb9ebb64fbbc7aae8453886ef5fb7efdadd5f15d0ae6558afa776331f11fbb62c7c4eda009ea6e43cae7b371a26c6a8ac8ad32bb8e482f9f85936c50d66456734d2c4b6ce1e35a792e4305a5eaadb22bf630c02e7c27794e4b458fcd6068f4d218b3962a7795edc276734e48d78caa9d4cf899f7776cbb33421aacf5fc67cf39b8a2a42e7c3e6c3e621915b3187862956572bc372597e9f0315778d819e5265abb655f2195e55909567d39b93092c28296d1f9abc41bc7a2b2adda6987b96fc2d89c9655ed10ef596475a90813f0a827e7afd5c0090c54e428e77e426db74d8a4b8a4aa3fa3c470a4370b7e978a8b215ba6ccf12d14b6df86909aae6ad49a3cc23f94f9a03b70d9642d80576421bca39584e72aaee1094dd987efebe392be3f0dc25747c904e43ca4bafc96db0fc844bda690d1cb6f287f1ec3c4b8b3536d74fdf8e99151e057e9f8d795e225b9708973e55b71ac9ef09))
(br 96
(pk 0 0 0x0)
(br 194
(pk 6 18 0xacf8f7a336fe9e86e1fcef8f0d9bf723e91a18ae21fbe7c1fc8f421b99e353bd4e7a873a9345a7398369f258fa8e7c85f90f7dcc9890fa4ac91)
(pk 9 35 0xacab5caddeedab0cb8df3015b4c8a7e89b22b7490d810cb17f25dad89e3c48609bb1f86c4f6ac8add3de92574b4d93964010fe0f8e4962a22b4d89eef08eb667758885b0fbacce521a2c88e4ead71a2d5f13cf19715f2d8ba1f1147c91b515a3fbc8bd586d43a2fc6ba01f5bdaf10c81faf92e4eeb13d7f23f54ef78b08b2898239e509688ced5905175d16512e9d302f9fc5df9c3cace5f8bf5fb73a9fb2eb7761ee73bcfc1223c3bb0da9ee7bf2278b2aa78bbe26c056c2ed3025a6b61fc86970a649dee5216987cb772a7332b0bb0f7e44f27de212434bf1f25e0f8cb6c30ae61217875186205814f99da3e24f99d178b9056c2e33f2b5613f48028621fc0bdf92bdfa2b5d25dab0d0dc299f03616fcd346da22789193e962cb7e896127091c8fe3684c78d3096ea25f913c597496cf6be2396d7faa0817d10da542459614bf78f111eaa9df9236123e898ad11bc3c3280f32f8952eb4fa9e4b3adeb564711e2f0f13c8f940401728fc3e09b8b87fbb74b0bf60fa4cfa1afcac8ef674483e465bc16113e8a47c457faa8e558f37bf63c6baca123beed150c6dcd23e5dca176551ee5f13f07f2cccf))))))
(br 155
(br 140
(pk 9 28 0x1f3759a435ea5296575db0352c1812c3caa48f7d23cdb9e8f68c4b0d03c23ca1024f6c23bba486a976e479d7248c86a29555feed8ef9a4f882c2904ef135948129f7d75a56460b4b1aedc3a0c31b84295709f5c50119e5da135dc82a34641c74c7aedaec7d901cf68f719cb08d32b49ce62be66b49b9d54340d6e55bc4e7c781c32afbc90976ff2325b33f635c74bcd27a049d656693fae15465711858ce484d1ae1a9e9f1dc1229058aa5e1104a7abbacd3d73adeb557c017ec4e5592d76c770ca4c8cce09639f45628a0292af9562753d8c5fb2fc010ddc37a81d1e3b869f4558fb21640e7d5db33bf61a8f75a4cd26b259349cbf0486455ec61e2c9ed5accc3d28f3a5abc4ae63c91507be78bf68f0fef54d5513dd20f9f4674f16416194e6e3495b909c84bdfd7d1)
(br 119
(pk 8 27 0xd31740f32874ade97ec67de9a788f4bf68869089c5496068d136c26ce2e61fd8393f1524228eb369bf5bf1488908aa4ce5d67af201adda521d0585cf5546974909d2d9c2edb38a3373c1c0ce78c38c8f4d16b2ef33986480f2ec5c6c0725b8d54cc16f5292ff0cc1ba58e72e781b373b4dbf113e868a9d2e78c0df1cc466597ec228eb34fe69bfc5f4b9c888ab9f086a372b1683703348a467aee55927c40776ce5269f15463ff0a48bed45d4d005cedf86a4c40461956d1113e8a8c8540db2194ae6e0d74d84ab0d13b3034ddbf7a75a0a6b58e30609f201c2cc6a6e337f956ad3e89fc376632960533f8e7712d9f7c4b9a71427aa7fb3210d3e976df5bb94f90c8e9ef63c91be8ae4352b3b8d46bd2fd5d8a86435375535a357)
(br 135
(pk 2 1 0xe7a1)
(br 175
(pk 8 29 0x14199aef13caf1759916499c1f0d9d21b79135ef89e20e3c84e10297c225376caae17e4c261927216bb17d9a3030cc37be78c49e41f1c8599cf64677833443679059ed7607d91d268d41cc2f589a3666aaeb422355843de3c833fd25bf1e6116aa82c01495d9135aba068773af7c2bd3e84e445586ef6c0ebb75868317505819d3048d17deab29fd2b0734b98dedb4a0623848f72577452c4b12c6f8e478f2c2cedcd31370334d19fe7a2fb9e69cdc3be3b98dd6426b575f30caed6e8f3e824458ea9)
(pk 9 34 0xa9be3db4cebdf4b31e7c4b8f0a25be8be1d1af781b84cfe478effa690abbc877ecd51e0af7cfe0c1b0dda7841be795f950aad4fe06ef6e9f55c1be91a71638c68c8027493b31ad85a6e56e610d758460fde668f3c9d754570b0ca1308028b3eaed9aaa864872a461e78bf2d57d3e08711af97ed3fc6a5f31b81fbb90cf6af8a44f4de5e549375715f770bac8bf1df043bc8feeb16b02fcb17076d7e0b78e1e558370dbadfb168e6d18178bbc5b2615f9874554f655856633bf8ceba30fccd5c6465586815ec2439df2a4cefdb095c34ab060902e618a163546797a89e2ddf7e956f1662af0f22dfd54eb4bcaef609ef01bbc32d63e634db273beaae938d4d69528a71a90657219d2f66ff8b362b5fc77c2eb3bc267f364297a9ca69ed5f574122ffe6d53fc98978d06f7a4cab3eaba6b39033bd5de85222831cfcda2fdb65341b168d3ddf0a62d54338e37c6e35063b9529ba695c327b1e0535709ece48da36e5751e464896353d2a709a4ae61d9374f6527ac9aec29617225e38d71e2277a163)))))
(br 161
(br 143
(br 174
(pk 8 29 0x73c8211de4408020a55a297f2f0c4ca89acb1770d69b168e78bc4c17836653e15802bc3e239d9875b4aef100469e17883e6b5922f86dfeee61039b641bddf322402698536efcd52657688874929029ddc8066ddf82a561bd64267fb9e936948dce57631351fe52c633398f0472b2f22d2cb4accbf1dc0132b8633c5c260f80ff173a15b9fae36e10701995c61fc0f0bc0e973cba4884b4bed1488fa8773a4d5a66b0e9eb776d03cb233c5c3aa1884c0112e083ff2b9c259641cdafa0a39003ea127488e370610eda53bf215bc48ad84b41973694a3c0e22f56f)
(br 182
(pk 7 18 0x20b087fa2c491ce6f8815564dc62e730b7e15ff89a8887f03b18b86fd3ee98f981daf3c2229bb39e61dd2591f5d8189fb44d92062fdf75c6ada114c43703f1055b29ef171904b42f7b65f8a4bb71b6e88dfc7c5fc51cf6ab6036d4b344f4bf71f456cbcd96cd496145b55b3185bf8b54a745499a80c0e9342b2d5d8c35547824fa0f92cabb7)
(pk 9 30 0x5367247003a268f883bdb031459a112ac1877e7a9e08845ac45220fc48fbdb5fd8cc257c1a56bf9a8a4d92fc5220533d7f24f0da3e2aaa787c73ae7cfa48a321b60b5ada206fc83cd4aeec1ae6a770b5b6c5dcae5c7c1d0c40c440101fafb6bf5ae47aa920af10a629e333d4f5dba56c5b14b0cd2ad371c96f683a7f7bafe8f498776a0abb6e3e197b6d90b488f104cdf9896c3123683eba9ee9d308f385cf170fe00b0876d76c327d11f6d83a4ba4e56136cd4245fb8fbdb490312c8462881184d42049d27c5bae3e0091f6312cbf0fb9c8b4f2db7998e55f01ff6db21fd14448b33d8ca7abba1586b276600813ca027979e1ad9eb8dade6632115ba56dc303968bf4ea42de9bb0b4142d23ce73bc4dedb1ed8cdbc199ada2d138240e5fe14995c972b937f25203e5925c481bb5b66ec293947c09e729e7496910b2178022ea4cae292fc440e204db0ceb9ae5db9749b48ade995f0bd144f55e4bb3646ad329073c62b0ba4d9551953cab33b7)))
(br 135
(br 146
(pk 8 25 0x46c09b206e97b61904b7c26178a4a853b52b37e9ee73fdf327f01c57df6d538b5a2606b23e6c6e1fedc8de26748484f409a3cf0c9e8c63e64e534f2ebee149b55de2a78e452f70639b0269ee7f99bfb26f8cf18f021989c209e1004321b90dbe7bf304d824d6c62e19568f263ee1d6e8aa9db4280605f99a203fcc9c0714d673fd70b4afd539f4be031e217e6e9459bdb2bb499f54e03fbdfcf981db5eee373bf26d94dab2c0b86d28745f7882b3)
(br 174
(pk 7 27 0x31b46255db2c6e48f9eef2dd79b18d523ced17c72275771cd680229b86201b92d1b5e5e84cfd90fe79f33900473b2daffc2344a44345994445a83f33fdcee1850ff738e3c829869e1b43109b9e9301fba2b1ca9b455ce862796ea081adb5c4795c1b6453cae3a4db45f06609e85a44f111f56ba3)
(pk 9 28 0x6f9857e1956dd2ee7b1716199839fa8e891eda5cb54ef53281ff6f2c5c8cc7e3e17c5d4b995a51edfeff506a80ede2fc2d79092b3f90f22d5fa6790cd6fdc2b0ccb7864be249c3b8b4cd84deb72a911563b769b18e77417aad8f2e196d120a327ed4f6310ad1b9c9788f0a9ded80ffa2ebd41365a33fc9ae7391cbda5e3e7ebc986dcb63c9eaaf6f11a1aa8985db668c323ba67b86d286784e5a5e730f3c5b1d6d8738bb025f84d04cc32dd1748970d813fcbf68adc77c3e2610a025b0705749b66301f0e05ea44226328c7e2f26391eb81586fe11fa4127d3d3a6cab0a0c473e7cf03826c26bf96e189ee6ce11497c13431b701ce7feded826cca79102235baa2d9125a47c746c97e13c246936f3655abf85a5204ebf85e6c77689f43200ade9e3646f3b9fee48f826d7f4cf17d76c26e7a9e1bc67a1891f6e9405160739005cf8565ff171e4b4092047978f0cf98f2896b6cafec76d0563195e213aa4e1bd5963553fdeed714d83afe190e50e12008d87cf13cb4a78b0898a47ebcc59843ac60c78bbfd2f6f21c5)))
(br 123
(br 171
(pk 9 29 0x47d34ba970ddc31de0ff64db520347deabab644cfdbf2278b5c7c1f7f83f81ef534e689ede2ffa53b844a1c4c362d3925bd47b9b2f03f59026f62d2fe679b269854a1bffec4f2b86186e570925e3672366ec124b064bc0c897521031f7643622d38e60e268b615aa861bf6da5ff9e1b688de441c13af857aa1b569dc73c1d7353c36a911f0d829ef78bb9793f1cd91752e2d45818a9e9795fc713cd90601d7e9213b520991f124b619c9aa25a6f106f755da9f6e0ee0e3904b5debebe4ab5d8bad15640c09ef5b0beda4b34b76d9826bb1103eb6b9bbdb27180fbc372fe4ed101c1f375cd3331767b0d83ae6f36aad467b4aafa3dfe51207c9ee3e0a5d81d4f13dc7da7e22dc9190e7fee5e89694d9570325ae65b53f945b29ef6d119ebb4c7b92559a6d92704f68c227750bfa785027fb45a5e972d2dd8e542d699139102e50c86fa44b8309e136633474bc23e207d6c06e5ca2188bcb40fbc7d4c2032f832cc1f0158ee5b7a838ae3cdc31061ddc8b626960eaf53171741c54b98bc0f90216c972e3ef9b2f5037161f779165d5cc2f83d7525a9e1304c8847c46f3d84c4f1ef8621fc56a4ffdf4d63)
(br 163
(pk 8 22 0xe01defc4c2c6319cb7813733c4b4978fe17e70d5cbb47eb3a63c41f5da51bde22ae043e7b01f4cae7fb5cba9ac675bbf71ec9aacb1850c7e3ed9a6bb224d1769e5ff7cc29e3ee6a2292da0cc2d609b01d9b619e2438901f942c90d7e2bc06b4de1397ab61bcd95dd2424fd896cc592fc15d2a7bd44f6b9fb4786230a39a566b0ead86726661f7acbd481029ce38e4c6de2ddf37cde075b)
(br 179
(pk 8 26 0x1bc3685c6e4bd0e651681c06451e567db551e43703c08c0c7347037c2e6db0c06e5e5677da54ad6f752381abc1301a3b4a2d0394dcd15e4b72a2b1cf453785b0c4fad10e54a6edaf745329ee99a534a877f8e40c84720d5487a1c122a13214ac4e37e634f73d5a7a13f2a492b54e1018ba95a2a243f9fe7bee238f23614d317ef64f3a4fce125b7d981b72429ab66f81f1d5c073cbf69b9febb2d959df5bb189eda51d)
(pk 9 25 0x3fcd5816c9c7a5055d9858c5a5b12b3658ddf590fe699fe0e8a2d07f07fe792c5ad2aede44b6670f1cb6ae3d3bda78432da54b94cc0bd27ec6eba95d9f6b4f984e7cdef0b6ba45ff796c5abb066980a0d0b9e573138b44c3d9e5ea3f9ab5dcf57f2596d730386efd8b415a6f1af83bae37c9e0fae6072d8f757d656ef5454d3dcaf68bbccdd21fd17024d1d09de457902050383f8e78b7c5d0ebd534f25a6f8b409f103addd2f64d480fdddec735454d6f0f696b983ee333454d7aa481909af28db21f17728de77334d258b2862ddc8fb64361d168391d242757dcaf23bde42707eb3d22bdca791b0dec1c57d64f162e0fb29fb2d1df7c7b7b9e8ee2176b3573d5f01cdb7b695a58d64e01c3a27f1f980e3fbbc1dbf8ca1d9a78fe51442e1f0de54f8c49de491b1c9392dee98a29b6e7bcb1e10def62bd1c1f0385e8ab98af4b6392e141755ee191f73aefbd4f6e696cef791301ce42f898e5ecd96573a9e85ef57b61fc445b4745248d80e0fef9f337b18372d83e966f95d12f52258d6f4f29edf1d2df5d35ff2f))))
(br 141
(pk 4 12 0x989ce5de8d0576c15b209119101ec679)
(br 198
(pk 9 30 0x1ab3397ed3fa6ebf9bc165a73437ab874d77286e97319b60777cd10e25ce85dee08f596ee6f4397934c6efad09e99bf73554b8c34bc2cbc54db4047e5990f78f9a9b6f8e8b497844b52e139a788749cf9822de2d2c9c95a4ed773d5fd8609874c7c613a68386da5dedec99536b22174d0bd150e0934db73da02df7181c6fe531c58618368697f0cd33bc5ae79a2b3de0736d5f138b427041263fd0a6cb4fd435cdbe6cf79374d13aa8117d17fb1a674fcd7f71f2b2ccd316b777e5ee0f89c750c0e73d8cd36f19d3cd36dbc4e7f3e0708d60debeb603bbee197efd86de222d74babe12f7d5f70d5db70a2da5739845a1d3936ab98c3734ab5d8335cde4dd37cc4573cdb3f2260fbbc5aaa9703e10890d2eef36dbc86084f2f35f02778530835d98da52ad274e0ba0e9b3df0467b5c307c0778b9c26f6cacb28812cf221d21c5d2386ee18aa5f4c5afd9043a2f0368753affa5e2a2d23b8617bf62ec595944fee12dbd55e37c8adf05faad15d5e1b98dc317c42e1795faef9ab297867be3a4d5b0af84d5ee42bbc083a438bef9a6ef70fe97a2cb66bfb1ac289b869cab4981bd)
(br 119
(pk 9 26 0x154469a89efe916f4c13f4b78863d32f08dfaf74cf167a4b4e985642105619604d4aecc218b323eb4de2ec0f3cb65f8388134d578f95402550995d0adc7dde5b2fdb62178a233a44c8e204ded30f973698d954cc1e3302fe91315111028560ff0ce426ee867553aadb0985ad8e5a6fcdb91b72b36db9f4260e0ceae78f9cf2269ecbbc724e22b19455fdd2773f6d308a69feef6e89a28b4536e382328c8afb413609b8caeecc46e32acf4d4ae936d926983c6d93fc486201d5e465fb37196c1dd0c41f13d1b645902b0725a97a6e656e81f85cf6396c367d0080f2359d648a80f232211f8998988d7fcdeffdf04cae23b99944705ce1d04c4e970bf4c0f268fe7ed2e99efd638ba7a079fe5365ac087235e7214622fd0fe2dd1fbbc427470e86c570981e7fe984e2ba119d437de0e344189c55b55f11b50e95dbbb278c5bb)
(br 115
(br 171
(pk 9 31 0x47c46ba04deda20f892ede97934b4f1ef2adccf10f9b46cbf9cf1f1e334de09abbf559005ecee1bcd1394ae6a086d12057b3bebb9e20cf137854de92ae4def0e9a7fb3dc19ee4f07768f6011ef9424698dd4f1af459833c9a1b553b8bf0904fc484cfcd844b321ab4f5c7d0acbb7b554bf211307c3a093c74d4fb70d45400ed78a1586c1f71f5557da25736a117dca7edce12220e895cc648e6cdce97a67b860ad31ecd4878269e2f95d5f3d133661587413da6d68f3ca6c0a1f1ef8f881390d88802aae50cf48e413661a8388f12035773fc77098271705e077a8d5cec9b7158678ba58cd2f0a09a249e1b20edfca13c27e27aa5c8102f5ff069781cb40a1f0191df1c33d83098eee780ebe0e9380fbc23be11f109ef12040feac8817b68242d10f80e3603f88f78b8849c442639df3c7bdbcfd8883c0778cd63)
(pk 8 21 0x7d12ae43a6ab46336cff1d0dc4b5553c360a1215f61a68d3a8b52f5b839fbfd0e6f7c96e1afeaa8a6d9103f9ed5dfabf00e9a1fd4e8942efd1315c8414cc5712d977d6efd80ffaa7889fa6f1113d303fab2aeaafcafeb769bf69a13f6ce718fc47cc44777c06e703b8c86efd937d7e4587c0fa29cfbfb40705f12f621bf8897b6d5513c844c03f7a2832f62d01d7e09b78881554cf564a6d98c7fa18e245f7f813e73d86533d73169fef19a0b79c966a0977865b4f440abe8a99ea783ef1b71bc45b9c96de0e20417c49be5a59f6e7e47e50b89cd2dff4fca2c774e09faaa7b2bda29fdee66a9075d435838bf5a6f2ea4734c2445752f3666ae3c41f07978ae0d4f74885c89973872f329a60e1cedfd8a95bea222ddf11f6fb181f37ab2d3f6c07820f))
(pk 7 28 0x16c155dbe6fb6ddb4b2b80f76bfbdc373c49c0ba26faac0ab60516a69cbf26be6cdfe94912d8b9a81e4389d4f4d7ed8c2ebd80e3f84e07c28b4b6f55687f12da8981b98cba72afb445a1fdeae9c72ecdfda544b12cb488cc14c6f70dd769a2209548c64b11a7466f8cc4f640f9a8e8cdb5b2e945b7))))))))
(br 163
(br 134
(pk 8 25 0x14f138df13787f10aac32d135ae67b3e829a91e9dce41017eedf35466f1ef88f6e7573f697840d96133fdc468ad7fa765ae6afb7cf7eb2ac23274b73a4c0c880c47f9bd5fb35639a59655a4dd64b7225c78e48f23d237c8e148cf423eee79526a6f5fd5d0365b1cab49bad1f242e8167f9eba44c41a4c5f4d1efccff759751c7cfdc8eb223d74927b5da9f7f25e394b3511230fef16f29)
(br 174
(br 146
(pk 8 20 0x4b05919ca0ba52485caf7cc47169132e4bcd03a2d2f01c6d0b2e162bfd4d20b24731dae9b73bd7a4e7e320cea5e2e3eba92b75dcbab488d5c97a78682a7d9e113e5f27376dd29db68a56ad2561769b64896d54f3692c85c2f7bbad1e6a57826d660c25ce9672f34ed3295d35d6bfe04a7c87920504832623d9598675b69199d2f030f953d1ccd2bf61ba6aff95dd64fc932b585d7581ceb970bf2f4702059c9c0e0b2fc9709e529)
(br 141
(pk 6 13 0xda29f9950312db5c8367f350d256564bdbcda72f772b312c672a16659139e07245db13a5c1)
(br 171
(pk 8 27 0x1a86799c2d267233dae3ef101c02e53e8580f8e2ef5a43828d585e2720a96b98cc815a930eeef51982e49cbd6096902e9f7a86ecc1c0b3e824010521cce0fb8fa4fecd75b1fb2585b93681e56331983b544cb9ae0b220a78daee1b6816e5e254c7393b81f4b9bc4be197ee53344e585fb304b1c05ed75a590e14853ad1c97bd62c9b963da781fe25fb70d2e8b69416547b3f984f5dac7038a9a8311a99225c1184972e03cfb0f1ddee9217bac575c5db4b6ee6901f09ea4956f12edc9bdc54d425b37b949255b8e449398e77724d7a912d)
(pk 8 28 0x12e07149cda0b96b9e85e0701e6a9eeb73868af6670cb50c65e4bafd1263b392e070b12f9a67431739519a48b417731846efb5265e71ba599ab927c5e670d8b377148a9865dd6892fc2f5cd16a78b5267897ecc34f16ae7338e71d04297fd350c2af506e10c913c4662fe7c00b961e789544984b278cd973d21aff9e24497eb41002431d761e61e52d28be4730f827a33f2bac293372cf8c5e7c3e30838885cbc02f6b9e7c1259e97e57cc43bd368535e7f75a0b4a2f27d352e0727c6700cbc3bafd05d65a6d218abc526f75faa584736f8aff829988a4bdd128f9d285e932fd04d497eb9afce6fcb))))
(br 190
(br 62
(pk 7 24 0x344fdfb93d55d91daec5dca07f0f45b9e9ae3574869703ee46faf987aede3a671f377c58e72aac3d6eae9356d2c0faa92f2ce1aa9bc8e5d99d2da61dbb98bf17e29b775865043516474d1a5da1aae498b718784e7686aba19e19e50a9b7459ad5d4d0dd10a6fea73ebd8e5962bad2bda9c297261867b5d0429d11ee8c5cf2dea865d62711a1112d)
(pk 9 32 0x53b5d546196c96af86b508cf65b34b1d4ecc529325ed21be65b9b59fedd368e69fd7f7cc345f3591d070a2daf3735c6b4fc63da62eb73d7371f284bb5176f69ad2655a5cdd5f7cd7f0dd3fb8d9c2db55712df4672bb09ab5c5a54da459603369eca5a22d1163adc548e54a0866d69c226dd303d765dd835dd4ae30c5afded19f58d36b1a6d2a5597ee78187bbb7d2dbd02c44b67a1f08cfdd6b952f0b7173390eecd3f1425fc29664b21869b488aa7c84cb6bab9bc9ce79852c5f267d578b94cbbb3c50b833c9cc26b4ea57525721ababb64b5b8189c55ecb7ee738b9b5eb5ced3daeb7891cff4117ef54e9d49b795eecb7212b27291862d184e5e2f986ed29520652475f89a6f2352bf169fb4bcffe18e45b5d7cd8fb473f6aaafe3215f6a15819e9a4da8e3daad26aa6d2d5dbdce6dd5f1158ae187b5a5729bdf322b5fb51e830f0ed8b09dcbd657cf1d375a1256f9a5eaeb8c0cc771a4c4eaebe68e6af81fec34de75a390d165403f99545a270c915d691d5f71f38d3c26173a5eaa72bb75b1d5fb78237afee1bc48895bc49f2cd3355b09))
(pk 9 29 0x56429b7f1168ee6079eafae64f93b4dd60f9e37f0512fa796fe2bfe3871f395ed16933e0a856ceafb4ad3518b68b6248fb9cb7602a78735d758a9ab2c1b83f1448f6358e6387c2042d299f0bb7f1ec2afcc24422f0bd84bcc37b233fca43ddd5c80d16431a17ef63ded2ac8c5945ae6c3c8ad96d61499eba0bcc2b76948acab4d2a005c8dbe3ea05d774f9682b2f25ed2d753e066a731e61af9e22d42118a717019ec9f2556e4f9496cbda55a92bcd56efce1e6d672a417e52f6c04ab217a23d7052f63f89f29f46338ba345ddf91ed5dc5d4e97dcc1c96afe3cb76f0ee032a8e57da33a927cce8616ab2431e953f73a90732a516a736ebe9846f7ca3476e5dd82dd7068125a960dc217b2c847b1690e722f8ee931e6be9a5fce2fd4e1fd0ac663e54a5e89b22b07d2576dee4471f9f1133e9e189261abaad7cc55969b49c478eaf8296fd622e7aa1ccfbc48627cf52c5212b67ec7a96aba2c83e62ef64569231767493561c3c1b4e0f930d3c2d22ebf10535a23422a22f70b30c134d6ce1e5817aee5749977319))))
(br 156
(br 135
(pk 8 26 0x20bd4f20717c124122e7a5c2f9b5c9b4291a5615c8f0bc51ea7985952e0dd6c77aef9be0a1ae7bd269e91b5016437a9cefbaca4437eee8024d3d424a8475fa737cdf72dabb1e60ebaba058bf2925e9af231c58be05ef8e6baaa39972fe4d2db1c2bfce7b515644c30479a71fedfd70ee5628147ff49e97e0743bf2f5059b6ab849a6131b9b73aa9adc9b27b6a482ca4109b1ea69182d2fdf75803da2fe14ba6a4e2cdbba008f4c75d3e6548b6f8ae5f039f3da61f761ebf9a55d47052e6ecbb62f4ef63090dec0ce5c60a55bcdaedb44bf74b3)
(br 123
(pk 9 27 0xdd15d18757f1eff45bf71eda5f3028bf43061dca987d522bc65e2fde269af8bf31e2dcc450a04b95f21bae6c3eba15e78df0a73a66f835eda916f98c785095deb1f3df664588e5e657cc3a7969b7555d61f22fbc0a47c5f9526646a4f11d51e07fd77c13625ce40f7d1533dfaabba6f82c888b666fa3efd2d826dbb879d2fda7d7330e99b60961eaaf54bde446548a9c2c602819ed9f59c34fbf2c71e62cebc3d33cc75d31df3331937da6d47f9eedf2b819b72f5505aba2fc097cdcf2d9be37e99a0371792e177c0d0c7bfd18f87dd480cae396b15fe64639b0ac635615fc0fad91b1ccc64434bc89146f97959d37943c917e0e51b7aa931df3fc3af547c72ab0fe9bbf4a9614e6f50e82cf486c0419ad737cd0e26feae6c5dbfba219fa0e797cd35989a0ef13c9a587b7cbb6f952924385be7a60ea698eba378187c0dbe1cf9fe9599865d2f67aef8a91fef61f3173581858ff61e63af80c2cefbc41f17d551580da4dfe79e40321efa5c1e5e01d9abe936f9a516f52ec7745cbc5567b9e433d49efda228f5181dd69b8ee44bacd71d1695868a81ef866dbbe07de0cda8aef8c9bfee677e87f957c3bb5526bcaba267b3d3d7)
(br 119
(pk 8 32 0x3a81dfb73837acdb5557422cb3bee783eaac3df9449b6f77eb8fcbdde37cb245c4a283efca5e9755005fa5b574db826712f2cfaec95652eef6fa7d3416f236cb67a95abac24177cbcee03a2baccdde23763fc16795df0c7f9d72ec27ed2ee3178a92ebf36df93087c16e7574cefdc5c359f6aef4bbdc340d2457a3e1d0b21c62ed3df4ffec7717ede4b8ea0d59a08745e1d4de32fd02c3e25c1a083ea77ea67bdc32c21d62dc7d6a52f227ac54cefc80b397e5d6f702f4d995c457a256a5d076816ff33b656a4874bc1f1dc1c7783b6c0b6f9101d6d5519a62d91a6b741dd6f361962eae99a1)
(br 86
(pk 3 5 0xcd4f74b64c6d1)
(br 113
(pk 5 12 0x7a43091cdb59b7e6051b81e14ba9cd2d2bad5d)
(pk 9 38 0x1457e629a674f9b64f805176b8dde6ffa8974f2b50db254874dfc77b9a93139661145a73be5e68c95537c129fe918dec10f25b40ff32a44bb9843107aca24db6644b580f7f2b2f2076b20cf16f0f2c64b11c4395f7d17b443bf2bf10fc3195fb25fb4ff7a9ac474b9a25d9e0bcc7a536c4bef01b4a1bbbc3f9a504ae34e392375682839bdc34a93488a25ba3790ba1c43f0cbf216d7e99cae066b3f97a9b6379dc7b09d30ddeb3beef68868753fdea5f99df9212b9b67ec267c1fe8745b8712d133049bb965f97e99cde6d8e8ff2699ed05a5e4b6e83a1809b1d62e7b0d0743e4d7fd380797819bda52f9b22bc561eb983e1daa1e5bd13ce5fc99edb7e5129a71875b4328e6fd9ca25a66d858ff5f9133e115859a6e487414f9b65fbbc1c23a6fecbf77a2ae6828b2bb7d1262ef536d4e076f4fda90f66d98d0e8aef0e8177f43368ff92f57e4078222ba736c85981f36eaa3c20d2589a77da4be2c2c8e912fd9bdbafdd3097be1649ef638ce9c99e8426a3c2df05bbccaf9a4c96dd0058c475463790e4cd25f310e2bb30a2bee92ffd814f7fa4bdee8f0acf37c74c2d27ea5e573599a7d0987bc0163a1abaeb7a8f))))))
(br 91
(pk 0 0 0x0)
(br 146
(pk 9 31 0x1433199a5920a3303da030926ab809dbfbce434633ac835edc5c269a7f9bece5e4bd1c131dc19e277b9195d0ac16fd459cf4b7f7e33e50b7c708c24703bf4e5092ac3a1adbce54dff580ca5ae58b8de330be25bb8592b85cbef842ebf68a621782c5913016e74d54db0ee49d7683e10ec1176c775fdf9494fb8ce9d917cda6517cff496bbafc4dfa337ea7ca6dc35719cd2084e1e7218aa4d4f3975db86a4f977994a8be1add49e71de3c07a71750cf4af9d2c97066358ceb56fb535f37e5bfc2e33e83a48282f02f02859bc972ce10e8b609b41debbe317c20936c97c7c16ed49e19b4ab979d1ea721bac641af6ab55f0d17c8ee5e71deec1f3df826deae46fd94ffcb0f039b60480247e1a7c82167e6fe49058c854cddead6098b41207230590fb70b751e4dd2d5d75b186626d229)
(br 171
(br 140
(pk 6 22 0xcedcb68fa8a99d4f3fd125fe9818275484e4b60b01f7d731cfdf13d12b775aa80e0bddd2b9b4c0637397eeb9be672df89847f45)
(br 133
(pk 3 4 0x1bd59788ee19)
(br 165
(pk 9 35 0x1159ae42bd3168b0f17115d50700d9b8f8581fdae3bdd9de7eeab4df962e0b73c84d76670c9c3b961838cd5216b4fcd8ff05f1f15f1d7e5d909986bd58e1fddeb601658656f9b669d48eee317c6ab68f0fee3e205548ebb1902ce58bdcc03a5c87fd030652c3f85e097a8320483da05e396e062f82440e1c3c66d761e936b182bae5b7aefc058176e5ae3ebb479afde25ad8cc12a936833180cbe25df26990e2058c412892d8bb37368fe4d2763b7ee95ce08d71106825b53c82e4cc14c79677c90d4061acd27dedfb4d6e036c90f19e98882a9e331a27351a5f7110dad02a15ed17c9f7bd5049a2aeaf8ee63c26d420574bdca883de2e817a7c7cc296333dc4e7fb8f8b50ad556eef4d49dfd3e5762b1983152ec5dbd3665b2ba5956699dc875c4c6ba592c0d048e8b0bc5d2bab53e0eddc262f9aa9e92e922c8f8512c857b4d5aee2701851765cd2c49aeab028fec7386d29560beaccd7e3e631135ca9c3cb12e3c8f1141df8da9627bdc77448a85edddea5597e570498c15d20585a0d25fb68a7f07f0ae335c96272bab599bf09a9aeb6c747985afbf65b935c168f67df)
(pk 6 22 0x3dc961a47dedaed9622420f899c99d6e6cf896c67be20413c3d81152da5aeb25c6fed25ba4d20fe17e48759))))
(pk 9 28 0xdf550b7c35534c6df0c7bedf89d1f25f96d5d059bf0afd258796f92d5e8b6312fdeefd5655d2d82cb56ee60957f69301dd957ad8e30cd63b5dc162a93574df1a0b033f6ff157e4db13cd3cb0f4b0c2e41ff4df6712fdd733f3d274d51855485c9d32e5fb170d330cefc2d9f12fac3477c556e936fdd69db215790ba7c3fa4ba497b9898cdee9fbbd709337f0aba2ebd4d65eb74972b92fd3e130511198dcb04bdab9c1115b90b1d76548abac26aa55dfb95fb17815305bf859bf5cf0581d3e42e9aeb7ec4b3cdef956fd417e5b2421d6d65eb8e9cb2adf92145bf43ab3cd6fda6bac5e6fc999776e18b67731827bcdf84c3496df2177c7878a3c8b592d8f36e4b8388bbf2c5652fe28b218ef9e2262d0d73cd3950c218962653fbf5239169cae82d7d3))))))))))
(br 155
(br 119
(pk 9 32 0xa2fa1771517871a9e52645c3749195414e8e3b5b9da6e4dd9239c23ecac4d07dd646ef4174b5bd88efe1a948ab9edc24b9e19ff24b648ac5f35a4ccac303ae763b4fa5c7f0e515fd55a908e9e1c52ecf6559feba8b5a6d949eb1ded45ff10f7753fe779d2d9aa57aeac26caaa4e4b9de242f21a70df59954678a9762eef1aa33da560f93845d3796a9db22bdb33ade8c32ace353cf1d2d5a41d6b28a6a0a6e3cb0e9a1d78a0a6fb275e381cf7e0f8023b86414c5337387504af23613fcd4f6e472344455a23969a11b0647b721ff1cd6b319e886bbbe319e119d09731ed9b4c1ff130ef13b8338f96a1a367586f1c5db3610dbadb243de30bd9c8b4d6e19e83b8ee7273f5b29334eecaca1c543a9baa9e8d60869b2328c1cd1453e9edce826a07b0919e9d23fe4d7a367a5de7faea2b32b6ca67a76f4dcf139d2d2d44fc5138a71c44a3e71aa683c61924fb9f10ffbeb30a465bf344898e1b454ac8cf5dee7616c9ecee0777ae41607a0bbcf64627b08d1c95df)
(br 140
(pk 8 32 0x39e27720ef65cedf62b0dca57e81e9a0612478d01d3e8b174876f81e958684b7c32958eda61d4590e071740f217a6b7ea69dc8ff98878caab46c7e3e4cf6bf9f524cc0a2d3ba9fefd16c54d0595ed297ef10303b3199e8b6a9546b8602c65be6cf0c8a12452f9a62a0e422e90e270d467cdb2bfbdb1513819c80d9decaca5e958abc5340e671dc0eeca39fc2bb1a8eb8fd303186558ee1904a4a560f8ed8e2b6e138eb1740e6f83d8599fe29b16466f712d4356754ac81fe9b2df2181e06f98be690d7e99c2cd63edb95a6724736afba4ec8b8e10ced1518cd6efd03dba0f8ecd55f69a123c4e54a437c0bb77191409df071e95b9e4255ba5117cd266927d0d41187738ebbd1)
(br 175
(pk 8 27 0x12bfbc41f452882c8b6434f6d3333d039a61d2156a95e2278b4e9a7877c7df91febf0d36c859836d313839a6c5de334890fadca234c6e1622c6d2e0b168bef237c93d2792107c8c6c43e2230b06ea2e554f99a6f9b305adc5f7b1c998254f55d106ca23b63c2113ea4b44f998dcae67b2103ae52b6895282e6642b99eadd37091daec1b1c3c7aea8d5a61a6971c3ad9460d83a8c5d05b3836662c90dfb14d323421db4df363ec311e2b2ab4c6e339a21b7025ec7ba28f3a4668f0ed641b51058168c7773c06c66ce2b1998dec03639a4d0dcf38e63a6e76b70a31de9ab883630f1b2368bf26d82cbf0ec1d9b9eb706de5340b5126e7a3731924145f030d31bd88eae1ef)
(br 98
(pk 9 34 0x1be9f4fe9a6332ecaeadd1b1fd931b905f7a15ce21b75a6728b57c6cef69c17c27b689acc25f9edf92bda57b66b33b9dd607919a6dc0c7363db0d8cabf234bf09dfa3d27b7883981bf7a2ef8ab1dbd2f99ccdd309d8d0168ee665698752f22b602e7c27b689ea7cbc55f0d6fcdc1d82aab7fa5a29db3db015fd6e7fce9078efdf0611a29eec81e6cf4d81b8cf69bb9d5f723d2f9de4ecc9fc0566460b21fd2c561b81a7c7fc7731824fab713e38e9675a1a599ec0abf1462836ef1a8b1c97556b44ca0acc3487acf5fcf6ab4ed986dcd91b9f44e5481b1fe631c6e7ae9935d843bd92f49867b771dda61ac20c7d5f35b945bbc73b24bfe663aa41d6121d8e8c8a49b94e6067b31c6e69dbafecc93375ca5e0f2dc0f3349b658f5a275d9488a0666531e2a40d8e1a9abb145c9f30091)
(br 141
(pk 7 29 0xf2e3029e57e43699edde2d6f95355ff9a72396b7a3fe9fcfa66dd03cd27194afef981d13afe15befd03c5d4d3be5600b440e0d955dabef99a8309e4f9ec2b755a0b3e67e94b4a513fc0f0ca697cfa74b51ff29f760734db80c4e4417c52a54f9f5bbb4ad012bd755f2c5d67b61abe2eed90dd37175fa7f994d21a726a2bbf)
(br 91
(pk 9 28 0x514d09cb9a8994f22ec511cbc5653f8be8d7f0ef64a25cc8c091d4599908a38b83e360ebfc979989c5d21d3703dbb7fc51fd1c919989dbfa6288fd1dec9ce988c6ab5a2272bc452a074dac9a2cc43ef8b57f844578a5e420620fe1c03b92deb0bf218b4f20b039ac2de92a038caec2bc76c2bf039dc431d569990d508d9bd8144dc2cf81c2fbd9e4ab3e8eccedd266642bb1d233586ec70312aca96c9f41a5422c757352918353446ce2b159b2543a86e19e4276b726b1c54ba553ad1a7c9f275b8405a89e422e818eee296f906cacec9cc7c6752172ac0c56a57fd8b8bb846525e6b8e7d688a52731c6e434d2a56ec242af4dc469bfa26a974c272118e54af97ef4b34fe1a1bb09fa0c53769adcca75a2cd5f8672f3d9f44ec7555ff7ea6e5fa1fbc04956c8318c8ab76bbf)
(pk 8 33 0x1be63288518a36ef039b2f61015595abebe708f61b008ad73a20eb48e67f2a47273c74a29fd2b03ae6fd04cdc224e73beaecfd45667ec989bb9f855f3da4c69f36b14d9ecd7ba263f34acf61b3e8a2d40e6349aec19f37f9b228f7a30a2cc8c1b6aad5d81cfa2731b471c03fcc3a460dc7156c3b20d0f82a4cecfd0de988aad5d58e3b99da693689f4f63b61efb708efc724c419ec3997b9fba39667895243b7584cee6caf24ed4b4c1ddf92f7f8c562d073389ff15bb9aa4d3f95ed33db74ddc2ab7fc25e0d840644763a73642e6abfed325eff2026119d6b46390f2fd29a6c39fffa1b8d2b57e8e7651477dd875b20cdf0a549149fc70dc6c1ddf8e48b0a329)))))))
(br 159
(br 125
(br 115
(pk 7 26 0x809754568880b95f34f90357c9609c96ce6f558ac068783a344bd3029dc3cd51b39e547909ca89687843abba1b719faeb7cc92bbafed300461b0119f191915a9e06d1e90562b1570c8789c3497f91b2265b42b70d4f0da5cff8c3b744ee32326eaf2ad0496ccbaeee065592977cd8ac344bd317c54ec42824323ba426d9364fcde2e9ad4f0a93818ed253e6763)
(br 99
(pk 8 24 0xce16eecc2f4ed44d9d411b9143bba330615e7028a9b4252ca7259ce9772a48dfac8a6661c4f972db8fad484d0b9b6477623aa2a52c821349334c50c67498dc2c7d98ec5497348a4beb2692c271c5b02a59f9353e8552eec1fd3a428e6e3150dc6d9dd9c6bdd92c867f12c9d131d45b3b2ef9f8614fb52f443ea5b5c84096692272d8288b9a9794a26049512f9c09799f015ba9282431db38181296eb6312c059a9749ae69798f9c4b2e8162acf02eebc4bf68aec8a554f8f0747602d4a05d3e390dcf6e88b973c90d2f36c660c871dceb441d6301fccddb98ce498e372497677b49d1d95f42771acf8d4ab5c9d4b1b)
(pk 8 35 0x55502e33e832db9e0184a1a9e930db65255a6605fa1a595612b7495399e5bf2479a5cf35a9d8e93e90d3551fba032734cd6d44d4b3b8f2e9eb61e12d1669bc5fed1fb65ce21c7898175cedd3cb8734365b0a6b1adab779d198290c8f1b49b2e5cc735af87e4b49b19ce3f5b92dc6a756a4d3a1b6c8295026cf1b6abac368410fac55b41a5db2d86271a9fa75cf59e429356c593a4eb56d0deb8b62a84a2f6a7f59ead639aa4dc6bf9f4140b3a1b02ec93aad66920993955080c158c2b4e174960ad9cb074d75d180ff76da0f89c15b21d41add045d32e6bacc6933b)))
(br 153
(pk 9 24 0xbb2584e2a127d49671f8f2e42a029567658d6967d9d1ac4b47d7276566e8a8981a2add7105e89b4ec0d151ff74864129d67ba9ba72456cc728f06e1a788f0912f453a971ee11f44cdbba6d27539a8575db6d74b9af3ae70b8678fe4c2d4ba89b6984ab2c2ac212398f3f24b7d1a1c8d53876c3723824fadb24714b896fa0f9abf20b6174a4b38ba956e92b4b3b5f8437230ed2a7d658551e05674b02e8aea15d753c3e4676bdb80d977882d768b218eed77eb96882426238bbb866d8eed15d84d5a8b35219fa563b6d2315420c560a4d437a55246f661770a9f31fd1db0c159711c2e28c3c5433c5e9e28dc88c186e7c4260a3cc54ef0c78b916426e3233d1da1119e60886219f8e648d3a998df0ab576073458f5b8d75d97b212f4f873535c134b712188677d6164fcbc42c71d70488c4d161da19ba33e52fd16434d230f29dc25473e22f84d2b9756aec5d46c9976d149ed057e6d47e35cb758f217c247a76399d3f27e1f950ee561fe8bac33eb134b5b)
(br 181
(br 115
(pk 9 26 0x3f5cc3ce1ff24b0248868e3593c56c422e86a24447797872c3b86fcbca186eee5e4cac39082b64452b0b08e7e267882c137a8c1773c9ab7e690d5bb753e5c3ddc13018afd1db1f1bbb95b3d4ac22271cad956cce95f30b8bbf9099755b04b31cfc2e4497e52b1742ec387c8f931f538ee9d3658b8fe6502dc4d2f1721cf66434c7c7738a245de563289ff4728e5c4b2d9baccc3b90590df9538bba20e35f812b6e1eee2fd0d24de2af171ff721a61f641623139f12c32ce61e79048b2361f88e2fc362fd0ca7eee07cba0077ef2e533c09bf82a12f472762634f04938da872779fc7caf87f750db9d5c7d01753ba4e75558187598849fe7b95253a222617e661b7e459157734bc3afd791cce81600cf9251f3e626339f2959ead8922ecf98733c3c363fd13e6177434b15f1c8dbc8ecf52496d14bc641c86c869ac084cf8f70e4b538fc7b3a191d91f3bd5)
(br 171
(pk 7 16 0xb388141642d707cce4491c3bc422554eb9829aeee92b76b8bf4b4165899fa61e161a61e9dc692d75ba699d973a09adc967233e5a499644aca18a5718f23c2efbf6b9ab4585e5c72cb239986c4eda4b3b)
(br 187
(pk 8 28 0x5f8bba3e5c96174bffc8cf3a73c88ec62fcf1339f963921339a88b7ecb6b8f3e29d270f2146c31cafe45d37cf8c0bf49652a5c8f82d7e1d69432674eb947623e5daa73cd56a56e223b70c0c962eb1d6cbf04cfb954ecb6b8fc364769459294324222979544de27e624fc9742cb7a5c8f8eccb9d3b82dfe416fd0ad3c36679f4bb94de4fe58ba19d10607c70f2e9f552d91cc715e5eb)
(pk 9 26 0x998ff929daacf331ceb8d7c3b4a97bf4cf54723f229704d95e6c133fe4488c7987199f9f8f4731643f96d5af9a484c5d4bacf1134b7e123936d3b0efd05348ba6b3a30e15b4cdc69629497ae6672941f11c38bf4b4bf5fb61c82d941415ab3e5db327c6d1e1127e3c365db9494ba17194bf045952f5a9710d99d54a7979d16c1fd9c642970fd634d74e9eb7f9638e9cbfabfae7190a5d3a67057e84dbae75049506c78e3f6de835c6ab35cf4fc2db99273ae593a3febb4b7900ce97a54ccab3525b2cec670bf9f554eb4a23b2844eba570d3e65c384c8ef2638510eb63cb39bf1b1ccb9514a44658f30e036d9f217553cb4a220572661954a7e96339096c5dda247e5026a5824fa0b45cf479ea24d24fed1d89c843f974dfe5a182d8527eedea75e26a131d85667deed539a2fa66d936b4826431ff7483493475d2e7927c0c6a84123b0510c763bab4aa0d7cd710caa3cd47725a173472cabb7))))
(br 104
(br 141
(pk 5 15 0x2e6439819a54b6a6207a6e358373b7e55ba68cfe07e093a5d)
(br 120
(pk 5 11 0x19faec261e7ce818241f1cf0c5fc3fbb1fd3a060f898462a3f166e6dfcbc01)
(br 223
(pk 8 25 0x29ef29f3515c2930aa274f239969cdffe4dfcb87fba0cf6318c5418288f68157a1579aa8b4ba9d9c39ebb0dd3735378aa4db5ca9af27fce36d39aec887ac1bbd3cd0335caa74c4abe62fa39a7f569b33e2172daafb7e078632a55218745d17e7cd51a4ccf1c2add99516712a97051e5d68b21a5cca0a263b3904f7ee71acb2a8ba67239952eafb86f36724979336ea2c0f612a9e4ff83fae23151f818e50975bb7b60ddd6d7ea5c23bb6719d8c0d2adb263d0a15d90af3b2c8e62ad97ce9db0313759c5f3d1e9539cee4ba39fb65ded377675c42c7393b9d)
(pk 8 27 0xbad399c7e30d2f2bbd533bf204b919d8c0ff9b02407b1995ac46631a18cd6f5b459696747ff09bfc737e76e775b6492d23590831cb63eafab4caa7024c754f2d28186a2ce2971a2e7a0bb6952c298b197e00a9e6c99c247a0dcadf9bf048c6738ea73f0f81273d8fcd8f400b09520784d2b0d05216d0f9d8f15fb9db2a79d2a6fc630ee63a7b741f285b414db8e6935048ff8edcf26237a97e3a7f59e9ba9efd5fc1206f149a62548ed045f3eb9524ab1fdd8d29db66cb042e45fbd0eafcb65d6494f96ea4c56a996f2099e915aabad16d155884fcbbda396eb3274b3731ffd7))))
(br 115
(pk 8 27 0x94fa5ee4e217c7bb4361237b93b877193a71706eba5d5f348960cf72dbf371a4e890c4fe36f232849c3e8dcc21e1219ee94adc69243793f013a25b2e67e433c9c52f33c5be1d25c6096db979877a92436c8e2443e07cfc34ab0eafc86c1b79e18df81972432e632b5bdd17297e7ceea5e24b3ce1c2c7fcd12582cf23f5fc1f2ba9091f036d1810ff45043e559a45f2380257e9c961add720369c6dd24206da3f3791100bc91370cf1b4736fc35b40121bd1e994f2ce39d973a9e9f63332a8774b4bc927e067e8b7a9e663fe0d636cb9dca264c4c6769d)
(pk 9 28 0x3944b6b9af0e3fee42638dc98746bfa5684d73f2ec6c33bd99e9f3d1fa5caf113287f75e1c7fc5953dca932d956fa0063c6966923a4a95692afbcd998023fe2215690a1ca58883369ca4dba9fc7fcab4159e2fabe07afe221a066d4b36bea48a9690058c61ca91ee4fad739cb7b525962d85b718ead2add3790a4cc3ed3e855cabea7b9dd67d3935a7fc3a7ca4dd247116e98e3c13e545a08c65f4b81998fd961207f0b7d271003b4194e44d2150a63f28bee51e8231cadb81e1fb55fcfa921a393181b720d08172c722333a81e823fd71063dae2601bcf8482c1ba753c0c34a88437bf1ead9f524064fe1d4f17edcc3aa898558e5b3f30ec0adc5f53bf3c306c502f8e54802822eb686c28be1adfb1854e4886307b69a45d0d494117dbb1e1153e582a4414e42615096e96e5f01257ab5ba09d57f21ea73bb8c167d0289802635d40de9d67243691a487b52c6b33bac443693afa21f4e839df9184ca9728681e697e9a953b))))))
(br 163
(br 146
(br 123
(pk 8 22 0x12b34598240c61adc3f6b19dcd3e6a9add612275c16f98692f7df95fc9d7cc0cd6cf59345343f99d3c6bd645fe7510e47f77028fc0a8eff18ba275d37acdf139ac3f66359587ad43709591ff1f0fc8e546a72164b95e7fb4aeb7b86fcc56b935564ce4b7ccd2c2676e5dbac4e477e9a9a4ff33eb8e5ae6b5692d879d41f2620c6b85bee33c373df75f3550483e0724333fe49ac5ac5dc7c2d7a0f8cea97e554160635b7cfc5509490371db855f97fdfa97a6e3f156ee61e24ff5fc2a8ef705adc8dae33d1759841aecdd15614be5)
(pk 9 33 0x98f568750fe0b4e8ee1931ba437718fce5f334e9c0bee1a52cad8f2dc966d063f2ba223cadd8690ad406fa0481902059a19e6d8b05687ca5fcdcedd479aa2c18f8973a672a4e5821b825b45f1a698abd06dfc0d9d4ac9d24d334dceaaa977e47fcc6c5c2834202ebf7227d39a9ac7ee5603f304f97239b6fcaa98cf4c5dac0bbae59241107e6e487459251f9c0095f2b02dfc1ff0a63271a7f32323a566ec95fc4fa24ea5edc348537e5e5f95e6daa91b0125f2b2ddce82925798633dfc0e1218d1c3e23258374897ce8f9cbda6dd4dcd47744b9602466eeacbf2aa9f0035b243b8d4ad6e7cc24d13f02830be96565e89f68bfb1d3f08d139da63e67fc9b4f7572396d85fb96b1ce1c6a7cdc8487e97ee892e5f3e93a7f2a785d7cdc168a9ee7b9516a73d1a7b6fcbc6ae14e6935dbadee068f66612327dbe958eee921cd8fb2bdc37616892f9c1a18f8cf4d54e9b709dce1a7a4b0f59a7fc27d4ad6ef73539ff273db605d506dd92e77ba864544b8ff8b58774f3a7d858093b2407d113ed049bf5c86b317fbbce43ae6471f92de223df0caa8acd08e979d4ad54c300ebb3e86b37b89efe749a36e9abfb38df3cdd6b3ebd7))
(br 153
(br 141
(pk 6 22 0x349d6ec95fd9c123f5da9e0cf726615349c9393ade4ea3e1f8387edd3deb3be3d1f8bed63d4b15946fd695a8676bca520dda82eb)
(br 161
(pk 8 25 0x9d013e2dfc2f735378ccd7dccd75259fe4757c5fa1a2dc9e24b4d2a07f4a4ec17e838f137d6439826b16c3aff8ba6f8fe2d21bf4ff697770bf7ba49991ca539a4cd5a20f8bfdadb0ec67be7d19a3ef73c744df4f01c738509be49669afd53c857ff749a7e8de0e6fceaeb847305e98705359411d9ad12bfefd6d055fba7f20abcdefa8121ebfaffb03ae56ad9ae471d9bdba14838534f36df94d21190e6dae0e0f92dd2bb0c8292ed7dfa7)
(br 166
(pk 7 20 0x1b49216335b23edb24b791c0b278378c0bdf3387fcd3382c84cb8719f1b0ee432694102c535a3b09ccf0b74540b14a58c3b4522f999a668968e1df4a0e7886757feee6d16db62bf30ce61df0730b582d388f9174bfd2b745f156d12f5cfd930dca76ba30d1192d1f359127ae522bc7f97)
(pk 9 27 0x150496db85267d3d7e89dae42fcbad2b5fc4b0712cb6dfe23905b73c4f7bb666e8ccfa274e6d866a42e6749badee5bdf3fe5d4bfe1a7a27c2121c9ff0486576da437ccfa9239270521697487a96e517c35b5d2eb5b90aed26f73b0e5c20a9678fe49247333787f565f96ee076bba48fb9293acc3a5b95eef9ba4f1d72a1c8e69d2e2a092b76e1369c6975b33d70bbf58b6371a5c27712db45bd721048eeeb151a0556a5d6e420d7d6d1f5a89c123b01e56059ab6b48d46e059529cd4557337b0e091da099e7c8eeebac80abf858be09758ecb661b7925b8e7099824765b7f807665b7e83e6fc2e631259accee975afe27053515694cc871db7c062370fe75d3fb9ca12fcb341aff07d7edf02dbc76279859a9e43948c2ce9230d7f26a4ef984f5ac4b5b1a7ac07d77101cdfaca9e6b416eed2bf5d6f10cf7dc3059c36d80fd78b817d253d08870e0f96a3))))
(br 174
(br 141
(pk 7 27 0x151afa09548193ab5f34f82d3435352670ff865c6a79f79472b5a58e6c884f7c813ba29e5d472900d1f9d5ce39da1cb58681e58f42773956eb9e1ae570db4166d4bd10548ee55ff3e994f4960c5f1ae5eee153914845ab48d4004890c5d378247ee93d34b6bddcc11a9d2e5985f32c9)
(br 171
(pk 8 24 0x9723a5e9b9a832e7ae110df2d34d6119d35d2bda356b8d0a429168724e387ec7a7368de7f845cdc8240c9305b515df1dee43b331daec2f4291cdb1c632757d167e4399bdd96da76611d8446999eeee63b95aea7ebc227788752e94acd6558198769463cf36a39a4da06e44416a3948e69e6de70a47606e305f280e5c4b949f92b1d9c80227b7773b6819a64c8e622d1d72a246207da5488e077d616b816b62909e0b4d61c2b94f40a5429052d30b68a84905b4f4720fb1f20bb19b40e44066f30a2cec14b67e1d975c2d71ff6621c8e3f6d1ff5f239cb17c540bee7ad733a727d354ed7eb4b)
(pk 9 29 0x25e1a2fb94db4e4b81e6a584b538de8f2f32e586d1a97ce272d999a5241f05a7c344e9bb6a56e19d78e4384e8e1db4d33cbf5c35c391e9e1bbb916e5d59490ba474338ee6491dc76c72ca3963339bba5f0e73d3e5f84eb0365ee596f73395627039d84beb7a077b5cee553c4f2f117b6eb2a6b91c5d4cf56aff99c97e57b661fac97b788ec672839cabf291942934ab526ddcd4472a1a21cf769bbf5a0b936e59d7ae0be52da149523e38d217c0f961aad538bfeb02e090709b62c9db671ceb83a81ca52fc407390a5d2928e82d757c4e2b65f9e4956a2fdc2bda57cd25d2e7b9da14b5659b69c6586a7f7cc45c66738a5eee361b774adc63b13a3e573d29948f8447348a496f70d2a1501ca58c2a2bd8dbbb0ef4d71850ba5e8e1af765b312c97eba092e16118b19d1c660e61fdc1ac603a4f2f9e7415ee417c1e131bdc4babc7f168876b34bed9ee8616a5e2790c283b9797431e944b97558ad63bfe4b85d979c55abfe2d93291c4ab774583b2a8b263e918b77005ba1df28e7080ecc29bfe03da5cc88e34f12fc2968e11dc8186f9625b2f5c344dec62eb958e6b2907cbf6e999a59765b5deda2dbb8b70ea73f)))
(br 188
(pk 8 26 0x2fc5ffe72ee3c82bc38ff3fe3b976c3f0d2e55096ee291cf2e8f94590dfb3e61c3e966b4b6bf393fbb8ffa730cba4975bed0017b99ce846b73a8a51f8702d9cb987cc25da58a833f5d21a975d4e1cd2fccd0e4fb0f8e4b84085b0e8945bfd181204b9470688f0f4f00e8d1e005c0c1f10292e9239108d9dc339330ca8c5a523ee7979a517e477b6d28728fb50e5d599872dc92125598e67ba987e789d0e5db3024ff88e774623cb9771e36848ba8f73c898fbbe212c8d2f071ff0c897ae6707d87a4a08b983e3be66bf380620eff29e248e9774f594e2aaca6847a7c7155e34ebfe9bd6cb024e52c831e4bf9c232447c129fac96067a27b75c36a56587038442ca58c1ae688a3102f985ff8e3bdb30f12234487dd2473f)
(br 104
(pk 9 23 0x13a8e3dc71c948c68dd626a5ccdcf76e56d3391c9783cf93a46e76d165a32421ca58497e1c66aa0e631109034a9b5a88a4c78d4cdf961dd682daaa7617e527ecb0c654775fc6fc242239d878b93b75a5ef99a55a43490361c3f23b1b94a43b1bd8e2596148fcc78e31b94f6f0f3e084c6da351a5ef161448fd4fa70f8c3d501e5e3df9c5dce53674290f8880e8e2e60e47c555461bdb3f2ed55ba2ee0fafe95997ade3ae0a519353f76ebebc70761ef990d16fd5fb4a61da234726b19764497c48340746477b65fb783fd541f1d12f9a5ece37707118f13ee4ceab4f1041c6bcfe3a3d13ce0399dcecb3b086698bb7a2476c3bdb3f088534f30b38cd1c47630ef7472a798c154e7fc676e99aebee2fea83f2972956588e0a51d7fae412ffeb90e23e3bdc579c6b9ff550ee443fe8477b4a79ca547fe3e747f)
(pk 8 30 0x368898eeb037253f48ed241103a9e2f84918ecb603edc2238fc1cd5a6aaa46bfa9e671dbadee2a690d421bdcb6a491c7fae38fecf8b2fc89e6f613fcc3cb9949f978640e4bce54616d298d1619d1a39864b2c4b823311052123d383d0729539a5964b2acf846c6160458d542d27088dbc72c27294ad8de0b29f1dd6e5c387caaa7612dcc7674b064dfe27cdc8ceb7b4c7e71cee5d66749112330f6e8b01d6c95e110dfcc2cceb3ffae3901d3fbb82b9c452504b9ed1bd0486c3b1afe0b8f0896c55e2149746bc22db0dd46f2ded1851e6a9c298f3c69e7fa29d))))))
(br 156
(br 135
(pk 9 31 0x4050d40bdd1e1fdfa932a9cda5661e6bf5051ed15f637e7a403b9a7185341677d0e1fd3afd826fa3498346f0fbfcd22a44c24600a9ead639a40d26f72f81413ba0dbf8ecf40a8f31fcf016f957e9842ba40644c3b433dbae40323df55820384c7dfe7aa95f2f8a7b0eff1954dd23ee04985c9dafe639877f44b67a7e119f8c29310c14198fcf7b9fa7cc246f77dfa9add29194f22cb741673e5da8152e2935b75d999d2bb5641f17cd29add4b9f929048f4ec0a3bb725f699d1e3de78f2d43b2a1db0f3b8868946d102cb52ffdf012542ac7c3c7a533e0fff2da678417ecef23ccbd5088acec534463935e53b147eaa46e5871e59955aebb9c1bdc82a9edd55c26af72697cc3375fc34013480707f09997ec3bf2a720cd479046ab241d2aa82d2e614318c0e3f6fa3a7deff322c980c13b43f6d44b0fae056d035647e8b49a9ca96e802697bb18e887e548d7af7621d4f556e92f23b45cda687f152b0d73957b)
(br 123
(br 161
(pk 8 26 0x11ec395e56429cbdc9a540e17f7c0a72db2d8caf22b2c38732aff9fe79d36b935a7a518cde96970a57e74da54b9b65b2bd373d1d0d6c7de4487cc2ef30cd0602cd0ed25ed83e1d2fd5969e14bc59de779dae6d2a688137e2c96f6cbf07cb6792acba3ca6aac526b0e57aed24cc84db2ac15deaa078e564699edefa17302bfe873fdf96510e5dbdcd10157c7b978ca67de03e944b1dbbcab2e92535525b01ca5258caf6d2a6b158302e38162a18636f34d84d41cc35f73c6db09aa25f961d5598a5b9b5cafcbd7f4d25c8b03b7bd8f6c20c926607ef30f552971c03f7ada3)
(br 119
(pk 6 17 0x37d9c5569ec8c373fc40a2cf4dd37f1cee202e484f7558d35f2a917ac7fd376fa2db2690dc77ef375be7b3392d3)
(pk 9 28 0x3a077786e4b3fc1f0a6dbf2efc8441c3203ad9dedb467ba292cffdd03eaffb625bbd5e11efaec12dd329172ec6390498dec7225c58f3bd8e4d34bf905115655629ef164d4babd5a7e64dfa4d1d036682c78af478dc1f029f345c21b785bcef2e8f77fc8ac257e2e779d86e5de38e4898516be6ec983b16f70741cbc054577e38e70bdd1c905fc7634af6966bbdf359e77e1922941243a3ff484db259a81d16f715ad4d2431db0a315d30fff74733170de5dd0c545785cd10df98a6982cc67fa126c5885d6a64c5ff3a8ca8a5d15f8e7b8f1db08188743943579a92d8e2e90e4293055ee2d878438f0ea2c771472ab17f73ac8c3afcaf21d7c9350cab5db65372599457fb91e8b5934d247462fa7731cb662c7fa297cc7fa2ac2bd0dec183a8b10f7c0b8b2f2290ea9143e4918469d956bfed37e97e066a3cf498d1fde1d9bec6fd56956f70a851addafe02d1fd31087d80adc15df0930bd934c669e1927e599c877542b151bd14a8a720f98e8bbe3d0345a2c925ed57303aa57e9fef656a5a68ca2e93f8e795ccff9722d7d5531eb)))
(br 141
(pk 0 0 0x0)
(br 119
(pk 8 24 0xf66bdf689c9dc322048ee733e3b0e35ec8e6ecd497b9dded108c5a7b4df0b269b5e6dc72b6958b67fc59fbe3f05b65ced336df9557e9e86bdd876166331e40ea3b973b4c7ff5c934cefeb6a39bb22fdfa47a9aaf99a137cf782411a8b22dc7d6d920ed36e1c835f209fb9c6615fce1d759aca572daf6612d9bf4cc735ef070f63a66e761cf3c3104b22048ec5d24d36da5c44164bc561dcf3a39399d33077081f438fc54376caaade9cb7da1c87d54352c3966f64e92ee6749ccd01d846db32110162eb9c112db4d2d9157bb0ef887bc39e90dd76f76c957696e495f689112d3a7ac2b73dc50fdad29dca2bad983e30c87865b4549d22afbbdaa3)
(br 115
(br 171
(pk 8 24 0x158c63d107c0ec04de4d350926c9345b64dfc936a8f55512ef45ba5f949b753c2a96067cfe0a34090601deaaabedf3b0734e7fc1fe99dba43b4fd53a4259807156f4e819117c1dbe14a81a9eef5fdc60abdb733214e82cef553b054edb60ec6fe4fcaac91ff0ffa4fd24bd86837bd04d5b496c601b7a6a7524890129dc642ad3302d7dde1a1d3487b6f4d5bb5025be964592cecd929dc8243aba4d3a6112a18dc85f0921da17dd20b07d6e624fe17db2120a5b037790cdb4eba40a76bf95acc4b3cdb356addb20bc63392150a849f84b9f038fdde5b12ceea8843534f6d1492b76a9e6c84818ec96c64fe06e7afe455205c5)
(pk 9 24 0x3f3fdbed10487fe983807723a5793a846b5a7cd3a3b0494db1734f7d148a720668cbff21df4b303b2f57d8c439e8ff6915bfed8db4721e22a3bc4f643d5a3b98c1f0d6d2dd50c9be44e719e9a2c3a8f956e944719f78c7be6f8d25f160398dec339d5cf9c0f911ed54fcab1429b077e9fec5d7fcd24b695174e620e88b1bdeaf92d15a53daa8137b5b222111b7cf3d33471b41f4d5277997bd1c84120657bdb694d22c7dbe553f04b337f44e3e781147dff982e852dadc1282e226903694a8f52fda4bebe6d1fa4bd83b5a6d19f7a583bfc8f3562844ab15f91e7bcc6ad04d880c10742267be347282e71bd7cda2df0f47f1a6c9504b171cbd87616d29a4141e826695390d2d92df3da39101568ee661d5cea7b04b7caf9261d34323f47ca15b86897cd04b679e945d343))
(pk 7 21 0xc70e9e9be963d6d2ad12be1247c7e966da5eaa9f21d6386790db2d172925500316dc68e1d09765b6cadc8524e51426c0ff7d2c7fcc3a1452181354a77a07fa4633b12edd7692870961697aa90c4b3f0eb1c544b79b4990219ebf9a90a9e8a1509226f897de3f6639057b))))))
(br 161
(br 143
(pk 9 29 0x3684e2683b7d1b1a4c899a56d5ba416b1ab7db2dd7220b5f71ab5e9c6b93b68251e3a473648eaa7266f446ab29cccb6f9a3f445b0f935947207d337c822d6d461d2acd64768c595f0a1acd8a3b028cc668c5b3b7cd5f4d454eb902ee816b4ab0b6a98c6e8274c1c657bbd18dbc47d716cd3076ea5623d29bb5a2371831063ef6d2eaa631ed3da8d50534893444fa9db3ddeb455f6fed4b1ae8da574acf73cd61b8b5a2092d9982b751633729d1da2efca79e2d49a9dd373cab57c1f21ba6a4ded768be657d6c7fab272e939b2234affdf039a7fd9135bef9a5ebfe52bfd75569e45d3586aa470ec5089e22242e1d23b405562eee4d176f93ddac9d37c1c725a390f8e62937457f2742876c459bf3229cd9aced8e46e31f19a2d34e6df71b334dbcab1ade8bf01f7cc6529bd7f57dbb8bf2e8e62a695676967ba2a5fbf2908c93ee47217df2d84744464b049e5f34ea4c2b64f16f9ac0e091d5508cd335d83e68ed11f39063c274add21ba6b522d5f8a453b6e9e83)
(br 135
(br 146
(pk 7 27 0x6198b345afe9d6ee9bbddbad29e81a9cd6614300d85cb75b6ffb9b085f0a39842874a71510ee6d180d85f36d431df0a83ae6ff48bae44bf24701b78cea03fd59e6680bab29fdb0da563149bddae37ee90e47ce738197c635dab5d29b90f719b6d147afe193d6ea748a294fed86bfa6e9317dcf56b744e63479e84d3c1cab5fb85edf3a9e7a5489e66a76d0363139b68bde09817d)
(br 174
(pk 8 27 0xf7153dda298fcd5f59ed97b9195f09318322c8e9c009e387a7b93c4c609026621d052715f2af7710b68c13a3c73c99414e21d3b00d1c109c77b4a741ad18ee437738bec5d079e0cb9efa18f872bba21a5e22f7418a7f9f310f6f5022fb741b830ba8a8e01b923ce9f3037189d8c735a4ecac737a384da3b7a03158f0978b2321be61d40e7939b21e1d061d8559e9b8643bd956b9e237a138ef08f263b92a01c9c525f1e5241d7)
(pk 9 32 0x1185d3cabee71fc9c144bd679490c14a6226075d457ec9fec562fa31fd679ac864e10f73d22d48fe0a37788ff08a39e4875916c72afd1c702a5e234e31c1b950f9974a5394e319490dced930eca4e110a57e6ee799c5813ba1d9bcc7461d73cb60af43b1183f888308d3aeadd271af443583432d959e74229c5f9a2b63b46436c36c87d3a66e7bdb6e9efe898fb998124567a6e1bb0f8216db2821fda07dce8241aa47ae1be62c05b44081d824f43731b90fb9c7fd3f8d7bada57fe67ceb4152b5fc9c192fe240ba2224c764da26556603fa0bf48665897893a9c770c8c37490a6edd03b6f3d3b843c8f18b218ffa62462fa3f86130dce7e939cba0db505ba41d71b2ff30243979946750ddd2792bfce474b887a525fae2ee38c7474e1c93e11bbe2e795ed28ff91d841f0c818b0f74b9d2e15048570b75b52e662614c79cfaf12030390dcf2d8e96806c39cfc316062978d9c2f116a8c5878ba30d4f6312fcb661e5e9cdcf056ebf5e4d90317a31e5d2f0f91c269d3f7773c5bb9e608d1293d1ce11d5521c5)))
(br 123
(br 171
(pk 9 27 0x8b44ef8c373c8b5b36c7d3b7bb44cc1f3be30d2b5d44419b46cf118b5b5ccd1332057f57c5a9622d12bb4ddd22f9752691889d8ad2f479a9ec5a0c97219feaa2d5fa5ee909864c68f0ea2a875cc4e13913deee12cc7bed316bd6c82768a4b9e0667be8929e6373d24db57da2ba89d1244afcdfd3439be6a32ad5517e546fa5910196e10f6a7b4050e1d85f1d9777cdf66bf9b3750330a38b554b9911aad8fe3d37c43d6cded5f93347aebde56a5e4bdfe2eba7591742eaaf785a4435ad0a96ad98e686fa94b44f60457b4a4b0b5fe0e1fe3b6fec97e1f0ea2bea83ffe497dff37eb256f7ae601c6e7289d45f605e26d818a38df7f91d2f8937da5e915e25efaa9b65d10eb9889bd262ebf2ef5523ab33437e62e5246cef9b6767d0a51fc865faad7c13e917e3a85b34dde257337c88ba39d15b06e13b15b909aec73a2e97783c71eb0e6622dfd7)
(br 179
(pk 8 29 0x23dfe6055e93ed99b7703b9e42d14dc8e3b13aa9596f90f68a695168c61395efc24d23b027fb18a6e578e5974c6cfb6470ef7c5d979a7ee7e48f146ef84723b57da21fc4ead6eec77fc6b2bd5f4553cf27b3fc5a6990e47df4b0bf0dc67be57a5e9410babd87ac9b2d1c272b0f8acd691886347ddc5791c18bbdf3061b2df87328b4db5523e382b85a26f8360496c769515bbbf29a2ff4d1e278514a8f56a6ef98281c5d30e57b7763aad813fc57e14bd7661af98e0c4df1fdcf68bf24701aa4df61274531c879a27911c889e48555de062addd35156c4ffb2037cda69d779e70b4ac62225b1d)
(br 177
(pk 7 25 0x6f7e70b0c5226e62d69ba4790a7b49cd1eef9054c7341233aba51e1fd1557bdee30f59711b2d75cc22dddc9788e94af01de20fa75fe21cc2df370f337188d9610388cd057b9c4af0622e1e3e2293b735bbcbc5a6dad4b5da53d95fed82b356c31e1df)
(pk 9 37 0x30e3cb7ae63c5dfa7a53e998ba6509a74ef7b4923e1d4a2ba42c8fe69b79a77ff0e69bc91c4797555f8668e8bb2239316f3e91185ac79d2bc4458153635933c5874e8c32109818a4c6f791e62b45a5f6c0711e2da6e2694215fb588bbd8e11790a22f444eef6c9b387062d15948c4a503abebfef6c8f87f7e45a79c3b4e3cf108bc9e91f5c7b61fc45bcd38f23ebfee7abe37e95a20628a8b77b5c962d53c0eff229bb82fa2b7964ef13b4a1ba6b0b818652ec2e7b0f7903101ee6bfec8f21f1c85d474d03103b58d9ef2583e77b2b180e3c8fee3e6ef149606278189b6c3df92208b7e88cc5d2d2686dfb6ddc5a65694af18dbbb4a077353f6415ec331edbfdb1168a4c44bdabc3a86e4715fbb8afc73fc5a44ae65d38ff7f88deba9a5d93fd4f4b92c37e125b1c3abc92f260622e8dec7471941c4b37b1c27d97cc2fc93ebdc14c2c6392a18dcd3cc722d2d84ec0763f78e49653c4708331cbaab5877b82a5a9e06225d5780903826c145dc761cb4d98bbe139945a032ebbdbbbdb3c95e470bbee4d7f8d65537058f9787cceec7497b6d715e555fdf5cc3f9bcf243cd66addc738137f44660df94d37cf21f2ac9bde3cc55b))))
(br 119
(pk 8 36 0x678736c744f62eb98ba5f86e97077f5d2fc9c36537bdb6d9ac744984c3343aa79d07c2ff9d2f32bf2aa264e92e7e59455ec0eaa36e9cbf25bbd141f6950b81d075b1a503a75158bbbe6b8844555f77a2994c3045be208fe985951c270fd9a4fced923ba43213ed2bf2454ab7907ab0ff2077b6958ad678d6be0629755119ada6956c37cdef4507de2477f8e5b55e30b93e9fead5cda5df7b82393ec86432cd424aca937155b30ef95e4b7a30560ed92d9fef7d304e54af19bc4b6df724daa5ddfc1ffa713b6b6413cd73a117466fa0dd5e33c3c1f16f4c669653a6d512edfbe0e16e69136b7c2a457f4bc4a3)
(br 115
(br 171
(pk 7 27 0x1b3258d123b2bed4845ae789dbe1df1f5020dd5f43d2b1befe1397c720da2ef199abbeb46639a70a0f6c67325c6959aab5cf688be0a3203b7d2c281053b439b3faa737cba2d569edcf031395096df738315101502270fead3d0eb9fb4578eea9a26f220a8ed2b8912476af90e1c0a54e22ffc42615e9d336e88d92bde78dcc077e9682dd12216d534e5c7b4702b1cd)
(pk 9 27 0x18132b0e6ea17688bb8bf3c9ef8f92c7b8a3c9743b6050e1b2e41427a6ad1745a0c4d93674c876b3e645aced08a3b7213d9bfe03d51958c1fc88cda7be5645d21d5e0fe5650fbb9165e16a6b44c63a6f85360e6ceff383e6fd64e7d8622f9cf486af1757260ac6e16cd21e6d82e99f339f4768e40ba289fc9e6f0b825ed10c9c1d4f0276440a24760b2b2681f6fb93d92d7f3d1db181fe6ae657b7cde44f13477db534f613259a63222ff075c556088bad37dca28f6320e51d37cd8aabfc090b6a2a18dbbfe32ee95ac2eab2e3cdb2a69ed15bb91f4bd64df7382a6b0ef16337cc6aa712110c5d554bb77215cd4e47eb2d6039fe5790bb0b9b6a074c4163039c90ae6afbbd158139f64565e097a3f3d0c8443da2fa4a7f5692cd55f5cdce46740cf382563a760bc7c96aa865655e69f890768f6c6d1680889a7348ffa4d09c42e1ddf6d43256abced9077bc1bbd8a8310c21fbeb99e5cef12b2f6c3a2b7b9e17cf6a76045d61cf2656e9b6aa4297459d36e88977b3cae73439b7a23c525abee73b086e7ddc79aae1b0e137e443df4bb318ff7db))
(pk 8 32 0x57d0c23c647c6f1fc57c983ee724c1c7233c7655ef9ebbc22d576aa07db6112a9aa79de6fa5bf45f8ea7ea94ef6d9a24088a5d356c4b5db0e131dba43f9aa6916c7733befe04b30ef64f739152739ddf1e13a3dd272e19b6fc9ea56558ecda272a0faec2bde970de24225f96db4d5734221dfa826a5b6d051bee52d54abd297449a3342bde8f0020902f4a3c3b644727fcb472dad97b))))))
(br 165
(br 135
(pk 8 29 0x458ffdf0d5a32f5ff2fc1416df6c365bf5b304347fb0eb89b8f8718fae9a06f99fe9f2709e4dc8be157ea6b445f1aeb8e419bf05193aa9209088d27ae4bf1c65af91c428b61d261d152a41b77dcaaf73517c8dae35bb0d1da7599346a4e552eb4a8b11c13fdba1ac2f99953a260ca0c835f154e9f57f0fe4485ce926c14e934a99b535adc65dd7e95f2f86c7984c24e726b0398eb44372ac1d13eeabe330abe5f34dc7326025f374cd4dd8c416fd4e9c95269951c2a34fdf704c1885da5238bba69d3aa7cfccabc2d9631f0d60ad1f2068b4dc8701c3aaa0b45a6e06cefd6c34791bdc5f5f254c17b)
(br 141
(pk 6 17 0x105d22d759cacf358bab72e92dde419b9fb8c4da3f80da9b5ec9f335d20343b619b4d5df7317cff4946dd)
(br 143
(pk 6 30 0x1b45d13afe5b4fe472accd1b452f57c375c3b05374f87f39b5549926caf6c23410ecbdb45baad12277b5d276792f3b00b828d26f6d2f552ada26b32db8449fef06dd)
(br 101
(pk 6 21 0x394b2dafe6535336c89cd722391a75e38b606c73db64378c8b926f857ccc63b211d2d17587f63eb869ae261d6d31994ab755f)
(br 81
(pk 6 18 0x135524e43c32d13919c5a7c84fb444b3ca8cd9524337234fda04274933af85b9a4b335fcd4ab55c707f63a1d7)
(br 145
(pk 5 17 0xe31174a7cd7c34d4ce25be88956aa0deb495fc841a4fae37f5d98cd0b83fce9af73)
(br 183
(pk 5 13 0x466f07018989604a36a12d1cf8ecc625bc8e48e5e55d93dbe64d33dd)
(br 119
(pk 8 33 0x73be9784e5c52cd74a679e65c2695a76b4ddc38e70f36d7f5b9becc3faecda6899b6b753ea561dd2c5d257f2d1f434c30472377b093076b0e66dd0e994d39dfd0caf6098fe79fc95faa1ce1559ba5b332f93f915cc653e99ec9161a920dc3de4232b65b567a8157c34c2db1f222bb77aa9383ff872f152772b540acf2745bbd5f15f7b95b4c7b4b01e7cc355a8074ad6e9a82e2dda1ce19249be5cf09e3eed7e52d7f4fe5595acc729fc68dae4ab2d8697c4e268def09da6c3b23fcb7db54d9423fc8a312c34444edd09da95)
(pk 9 27 0xd768e4d4123b4f91c55ca72fe839b6aaa5a7c9ec4e77cdc8711490979e4b5c95616d569873a6429798c0e74d1df1cf49529239d95ccdf69b523e55f56a56e3fb49adf4937ae606d337cc6673aaa3b65d482e33074b557e41b248e2fba4c642fde4e8b4c63db4b449965ee917c9def138c685d5639842f56dcf9885d12c15ae62d9792f28c7c351cc0cb9c7c8af9fc9b9962c8f9d334f618c6d86d36c8681e68353faaae6657e95ef6db0d1687105c9d722d09856d4b7b0341aa9555ba563b0c812c6960db99a896d17277bfc5f0bfb23903da3326aa6b49d7e81951fe052adad35ba3981bbfa46a8e62ada4e19cfe2f837bc5d5bab64ce9aa7ca02eba8be55afe073d905a6e9fc3fb44875b9b418699b8d349ab9f792534d52f2be26daff0144d4f0d034dcabda3c2dd)))))))))
(br 166
(br 135
(pk 8 23 0xc24708bfc5d72cb08b773195239c3047a11b5f77d1a82b8904ec2eb1cca5211b92a07516e5ed97e2e8ee4c298f2255a2f9124711eee718991694dde0905e473ba3c84c6821f0e4452d70991e5e25ef30c47b7c61aad225077ccf8baa9572c821323b68ac7c52081d1ecb2a82c8bcb328e91cc3a322bc95e6dcd1e482c2dd0a85df569be6f950d5b8c3479a485efb4470380215c38895242aa6d95e790ef3d7f36be88c4c4766bb43892a8c265291d8b8e4a457b199dc6bfaedae7d7cdfa0d62e44b190e67823fd99ac82636511d35fa468a66bf81b74d2f75d9520a1343029f452d2b8f8188ff90caf3322f7c74674f7b)
(br 143
(br 134
(pk 5 19 0xf7297ba4c37397d73dc61fc4ef9a4994377c143aa75cc5d)
(pk 9 31 0x479a9481da4be615b26a7723ebe39519bbc9721d0531f3628dddeb7f86333d6e8dc971ec799c5d05348fe14852fa0e78b7ccdb22e86e6f81d268f47ee038cd2d56237b86ead6ea3f683745060f747be770eb756a43aacf3d5fd766623af88ae4cdee5594eb97635c1dc875174af6ee433d4782f3c5f8a57a72f74ddf3351addafe7d5f9ac6bbe524d4b4591ecc00c11c9941c7fad8e7647a072a50415269ccdee96c9d8168fda057b94a1fd168a45a589896db2e1f6099a2874f75f4c6ee074c4a972a49cd8f514caf6cf2976963df31cd8dca4d6f72ed16663a3d4334b7505b476064e01cee8f3c917a6e523d4a3932a5e437bbe65d2ad7357c14c534acf27050e4d4a65d310ddb5040c69a51c80e29389a89d7e23d7e82ff208d1c96d7f0547c320d3b1cd3c4b97249bdef6e7902c774ca79afdb35c96ab34f9e5b9c8a7648606db1b77c472e8ab7a735c1d6962a0d511852760d2734b64cd24868a69ee8077a3a98ba56e138769c0cba9ea9d2bda6ba1e4d39b35030a0bb8ed50160aea97a6b7486372b5ba960e1cd0ace8a793337875678a48646bb3d53cd6df8fef))
(br 123
(br 171
(pk 8 27 0x6750e9562fe14c4fa617f8544ee57c9143991f26d8633e9b57cc3bec629fc6ef1652a6e9717cbf6c3695aefd0eb51e834a95e677b05fdf1ab5c44d3150e22de95f6e37cf6546aff1b81d45fd778310d2f3fc432227bc4266a0b37c1c07f1aafef3380d6c92323bc35e957491273171c6f97eaf21c5f6ba491c3f8af2fc637b34b4a976b94a5d7bcceff35f618183fbbc751668d29749bfa056756467d74901cffdf3be3cdde2a5f4c1d82ef9bf4f699b61310d6c44667d974b)
(br 179
(pk 8 23 0x8f6eea7b4af723b7516efc2c3bdb569878f1bdfe37ced57dd9447efc525cdefd457922f280cc3cbf3194af3ca3dfad2a2a8c5bbb025f88eff0a7791f1c7a3d8a846fbd02b0a3bf47bde3dbb2a24ec92fdf60ad1e6efb8e5edfa3a4787515eedd6ee3c8ba8e4d439be0c8b8e2bdec1fff4188c663b75ee8f13e49137434bf11156940c58e8f45130f77c44db1509ad83bef8cc540e9ec057f5d84cf6fd39114b)
(pk 9 27 0x1c3aad49b63ccb8438e81fdb33865a50dd5fc7112d8afdf06e54e5697092cef14bbe8ab7318aabe7b03b0b28baf1979cb7fc6fc93561339ea9fa6057938ebbdcadf6ef2f3396d33de24b1757fd2e6569bfc933d03ab5f335258a91f155f24b489e564dbb5206f6da572afc7b47b4d5af74dd266a2a4bd2e0766abdedb4a7178b0f529edeee2e92d7fd1453f4d7e69bfccbfa0befd47e9bc4e2f6db2670bfd35a97eb4a6d90e4b7fa5e5b72a271718e8a31c7559df6058b8ba63dff97956af80fde6d8978e9b6ff195eda7ae0e71dbf2f32bf57fd1e4bdebdc968a8e25ed4f6f0b4c0c9ac65b116f97e2e83ae29745361839a69625c77962c2b23f9394a15e9a3bde7791f4d44ea99e8ad72c83b8722e945d1e794928ad7395b2ac1d33bdabe5fd507a8abf3781caf0ea58738b6444b6653fc3fcd13)))
(br 119
(pk 8 27 0x66539aa6917ed87f63cb90f0976da31a651865d6ce1b6f79e41ace23421edb72f0ff7b0692cd4fa72396d2ee1b9a5c75b8cd1e5de2420ef78374e08d7674ded97edf379e4358e474590b91f2ce137bb0271499eeff34d2d871ac4719dd4be30dd468357f4b159df191ad9cb7d924e689772b6239ca1463090bdc75de2b77d190f0d978392fdd075a64d42540aa33ba08a7461fd05249c39dfaf9564423a09f436d4b1cf4d5ee66d96d4ac4255a71482217977b0e6dd5)
(br 105
(pk 7 31 0x1be8a026c5f3c91c4747d174a3997c1496c867ab5ec5d45351573c35181a8c88f9c51d3618740e23f05739a22b86e455cfd32290de9b2f98032b24db831efbc5cadd553cbd1127c210dca1638164d1ef75dbbcfa3b0e5183e5731cb1aab752b5d4b6221a191dcf6ad7bb4cfa9669)
(br 146
(pk 7 25 0xa985c1fc166703fb1cd45a25fe3fcce5fa2c5f2ee6a03a392f462b99c82abc0c4e664beaa693703694baabee68b56975d318c371b044599c0e66ff23ae7c36e857852a156999ff44be9868ab87146c8cb4acb842a3a77c7857b29fe43bdc343a8f431be152cb77d)
(br 113
(pk 6 23 0xea38ad36eaa98ce3b729fdec05eabe0d27695f303c20dbb06c9bdc698dcc64b7cdeec7694ab57dcf13b94d947722253a11d2e54ed28f)
(pk 9 34 0x37c867a1fcdb03afee96caed2b490e89c272489da569efa5cd2af81a2be653bcc1bae9b0173de9d4377181c472e0dfe6430ce5d340e0080e97d026fdcca7467a27b94db470024372b9e4e69a110906e661d0d8c32a9d340a3bbeaf97c10ba391eeed8f89eb520317f9bbe99c3d2b0bbf51697a6c51378adf70c5f4d36d6dc8658b541bab43af6cce7a4c7d1697a6b863b98c73cbed39b9a5f307594b6435cc683f8f3bfba3e6e4d206bfa56233e6e52b57cdecc47436e9e9b6aa634bc27d08241df7384db7cc079783b2e7d1c938f44ec6af82eb970d362aed264b6eaab512fdcdfc708f089dba92e95523b64879a90ab5cf34955baa76386e4b3e909a85fd5828b699e88d8123ec38ba434482cf265454bc3a4c7c8555169a34db660edda4fbc21985c8a2262a392fa637fa5988f0bec9a88f5f41771b92134cbf8dc68470ddd2e5726daa9082abe3206eccf57f2719cac47ef1989c370d0377b677445472353ce52f08cab9be66957d04d4961d213bc689d26c6f73bf1cec557cccb85a55ccd43a19699f526bb21ef73953db9bf1e31b7d7f2596cdb4491f2a44053e5732181b73172dd47068bba31bbbe657cd046e63c2458f5d91))))))))
(br 171
(br 140
(pk 7 20 0x38183708758e0d4b34c96e4424b6d986a9276927dc071e2db1de20b6ca566b6d7b9c8647671a12a5bd179b1ff064ec2761689dd2e14c9719f55f39538328429e79a6db773e4295fd2b3eb1c4ef7ad12da48f2d956e30fe92d90d138a72c53e9aed158786e4b6f9c89d2bd7)
(br 63
(pk 7 23 0x13585eda4cc2b6da691ee5834a6d2c29bb17e5b77a9db45abb53ca82d2bbf16f7c12f7da6bf9dbf5054ec2d177876162d308a8b5de4e420e5a3b3eb45055f17d4e934977b69a57f01eed15ef8e6fb444e0d15ef0ee483309de57646aaa195689db27fbbc9a57acf716c52960b03b0e0a5a8b524371db4f70627221514a526a82e901f781412cb4b8f2fe4bd7)
(br 41
(pk 8 25 0x37cd692ebe917526eb23a9eda9a1941493b7b9177e4ac33961ddfc6b950a89a4a0ad9a25ce6bbd5f09eeea80e3386575552d9acfaf50525b5ef8e2efa418d5965694a4cb9961ee38979dcd1577bdc072fc7503459484fae5fcb7846985b52407deeb53d750549b2dbf0c804df5d8a5962f835f4293b6ba58d44bc724834c4e90caec6ec25d848dfe393910181614092a036a274924c18f)
(pk 9 30 0x1145a037a12ced0ed30e876548b0165f52e112b071dba4df0b9a74aec190a1a74e5b7e9c2914b969fd3584321a8b539b6fcf0caca9ddf241763c7697758881d847a4b9a265dbbc96091d8690a295b8455fa93b4065d899ea3f7e377df614b99c1f6fcddc2d818930a80b7e76390b75aaa0ba48ffab54f5da4da28f4adde421d90b6487b08c076b65ca486e0cd201ed1de58772693abed122359be0dc314bc62adfa5614c24b0274469bfcf0084e7ea6b4c876d25b5eb80e0a4d4b45d28170be264e92338d6d25e0f0e0077c43dcc296fbddb4ec294b36b7ea736c8ead4d0d14b4a54724b8a030313391d05255a47c5d53f780f805bb84e241695e295cda556554db4d2fc3b877792c36d49a71c17d2c072ececfaeb116f85f0334b8e09b417280b92f925fba5652034113c780f69d2543bef01b7ccb4b2ac84358ed377d389a9581b8ca99c5d4583edf058ed54fa71910ef2f7e37dc6270ebc5871770d69b9214ac4597ca5c377e1269757243af312ec0144ba432c77b9ae96749168828ed26fe17c9db7282df954ec841a6b8455de1daec0261fae6bf0cdf7a77c95b))))
(br 141
(pk 5 15 0xac92c3af99a40e4bdfebf8477eda05c13ac3af45d37e3429ef1c95)
(pk 9 26 0x61d341621131d99dd2a76d616b8c3858e89fb9f893fbf0eccec0b94dbf21bb022e9fef153ba4bf6bb0eda57b7e1f3ae097307068dff8b7c8e0a7a4746fff33e23874df8fef9fb6da37e5254cb2ec51088d381c238acc57a066fdcca45a7f81c2661ff429aa8b1754fd61b8b6e1b2d594489d4faec722818ee0fb9595b4d1ea386e47d8108c937f0e375e9ab58351dc52ef89c75e27fabf2fc71ea2c581ec53b23f5b1c5f5f94802e553826d64f4749bd62bbe2dcfe3d1a47139be4d0770e527fe3855ad9ff22d5d77cc04935cdba4a4273b3dd56e51755f15061481dc74a5ca2ebe72fc265ed0232f6efbe578ec6144a9e9a8ec72bc02fc97e6db4aaae575aec8609358e2d6d6fbf2c3bc434762a789483b93ad145472d54efd4d0ef09ffa63945b0905eb3bd34ecdb134ec16acbf74c1d94cb9d7a23d2f9d63b0711c761303d531cc565f221dbe60a543b6925e9a1ba0b95edf7ccd65facf7ebadc8df0b4e4516c1427d6ab04d13d2bc55deaf83045377c0e3394aab0e03f134e118e5254a09d7cad31a11fcb1caa96ded8895ebfefd034bc35166ed30a6bfc38d6d960b4e60f9fe97a091dc84d7fd74b))))))))))))))
(br 177
(br 102
(br 135
(br 166
(br 114
(pk 7 21 0x1ea4f33dbb6edba752537d9a905cdeaaf722e32456a7afe43dc616e8df6570bd5486515fc87ab45539cac6730dd22289b44926d71e755ea2af992bbb2c7ccb4c91c563c23ee3ed8130dc63ecfdc5af)
(br 146
(pk 8 29 0x1872cf3b8defb55d77ab740d4e3509ea7339e67debb69515c4c1145b781a739885427f315e7e09b6a9d14ff17d5a153fd794ed7afe6717df31ad5214c087e178c0efaf351b6de5457f985e7fb619aefa590a93fb5d3f9510f1a0e7ee9b8be53ebcfb4f96a798940c26f991c7edd2b3eadad86bfb8ec4aaf46f053d6d0d58c10db5511d79219df324f1b691c570289b0edbd4a9e2298a5682f505e8f7cdb5fa98818abd52b2caaa983f099143)
(br 118
(pk 7 23 0x3e96292823f2391c78334940d388f953fc8f6a9f034d7a96e9e643afe7daf956925ac7b6a9d315511c080ca77a995072cf34c4d22a6a9fcff44dbd48d16396f4821dd1fa79f315718be921921d5a82471f889f6f55571035627ae20723718a9f75cad6eb2c1ffb1e334963eaf9a9e9f6baab3)
(pk 9 31 0xd7eb9c4d722c88d7772a40ef547aa8bf156eae9a1ac053717759e45cad811ff5f26b17dafa76e8a7d717d1c8b131a9c915e8fbaf35e4626b89b76b48a6a6f9135f18455722146b0445c57ba09c769ae8f0d6f88b75b648074dc077bae1d4de927136d551ef56eb6e58998a6d95e7122c16e85e7ef990c575321d49f279c7813784df36a799b48ea70bc87ba22e282be6435747e579b613224f9e7ea7d129522954faaed860ac09bd0524e2da76110a8446dd50384c893f411b73423275c864f9efcc457b96de936e31a91abc15f721a6a65ba3f35a7f12afe8f333d6db115c44e22a82cb71f1a113535c5e111fd730473130e56073d4b69ab017180173b84064db751e74b906964af3eac64c1a7604ea8a0cf9855aa3c28d4fa03b1df08845afa8ae24c56f15396b3c3b5785e6b21a2cabee671ac7828d7d4bb68a0dbb6efb))))
(br 164
(pk 7 21 0x8df6404444ee1ab2dd055763c82218312e1a9e30d591de4df1f7ec279790744767ee1c547d86b84d85a31bcfc4e1a3ec4c3f2203215fd24f4d44e79c79c7cee0d1def93fd3cb3c85ab9f8a61c831fea1251fb81635eb8e452dd52a8af574d5f3169529f6ad96dd051d90e06eb417af545cd1e997558ef54153)
(pk 9 40 0x676b0e690e895d85e204cc4ef78b17dfa95adc6bf904c29096f267c43eb8cdc89e3fe707c068b89f6bbdae60faba1ade0bc1d2f4537e64867ac716e2b8fbf72501f998a7bf3a886af03f962dc950b9960c4ceb90c9cfc167b0fd4db4cadf639aa6aba1b548f10f353e54aeccc261788720585c8fbf20a27adc7642256d3d37a651609040e8c3500e291726b3bf316057a724215470fb46991a952a4877598c66e1fd6799ebb748f0b6dd9453df0b6ba978967d543d3c888a9edaf34bf63b7cdba8f68a27517a6aba6523b7c4a4fd5861d1b569cd4f349e647719c8d617eb82b2df3493186acf5388cfba209ff6badd11bd0a86b0b84cff494492756a608e9ca928c0bd89d1245d737ea9c4a726f456668db90cf8f668ad83e133034e27aa0287d144466a78e01929f8a6971168c15102cb5aab02ad16f3a731a8d20cd3564a69378a90ce532a76d4523f5)))
(br 119
(br 166
(br 171
(br 133
(pk 8 19 0xf715d76546d84f5e6be49afcb4d4a2a5cf36f6bcf6063db594cfb1a04f5fc67b82f35bcd7f1281912b22691699e84d96de157b29a4d82dc72b2685ebb331e8c8df2fde749e999175e7d91dc6cb05b925c0b07145c80ede2042789abb6e7ab0c8ba684eef6f2262a2cd7b91b6f63db45e4d8731230cf61a160d2620e264d2a1e8986bdc5e56498fb4a34eabe5349adb396c37ec9e0daeb8f9401db704f4d8f928188bb4d322f34c45df687264a9de7dcfa69132f14f2a1dfdd4c7b5d1b)
(pk 9 23 0xf44e9f24bdbbca61c8bc0eb76bd25c6cb77c51cb4bfa6ccd22add3eddd7f36d5d0eb26d86da729ccb8a882893be6ec3361c53bd3f2e4be1711716e64d2a4fb927e6e1539438e4555d0ea9bd20d27dbd048fa5692b17b22db831e6498dbd322eca7d377a4bfeabb8c4063cfa53489ea1071d489fd5cd8138c69524b9f74c99ae82784ff426c42728706c180670e136674481ff5bc7d03cd1b622e89074be58f4137d9f1046d89fa36dfadee371f03299a4a9b0d2610da93309b37a240c1b9f2b29771a275032a349ca6e348c88bbd9682bf9ef4a6c526bf42f71f5d426829cccdeeef4903b77d8dae53727ce6ea4f5b1f7192f3525f34f3683866e5ac3a873593efd484e7b4523e0757668ae9b734fb4dcfdd326ebc3ba1d2f45a69b3d4bcc95d3ece5fe23e260ea9f82396bedcd315e5fbcb792d4530ff7d8d8ee6d8ce0e8249ba58771f284c4f09efa605ed6ed78f69765bf606d96f224896f2725))
(br 187
(pk 9 37 0x7dab7bca2e734aba54a085ed94f94c7b06d863f4c4ab264fcd483984fb6d5e9c5729e9eff06a4f5e3eb91c4a9248954719f8a253bc3fd5eab51154e2f05e87e315c71aac562a0d53718ea15eafe857ab9615aaef47b816941643c57bf9971454d2e76c952ae9a895310329b8c1db4353941c6acfde1a38fea7c2f1fbde6b4f151100f962a574f9380c87cc4efe31deae7981a7dec077209dadfc9f251edf4713571b2d4dac716bc712a1ed65b0ddebf9f55c713f1525715e9dfe779af19de93533db8a1e4ce02b2c82c2cb6c5745c360e77db8ae7ac090f694e5af2a4a69f17c0c932bec3289c72c579207dcb5745ccbd862adaf6cb61fd24e354bf9f6a771b5e1b128191b3c8a7a4ad5a38912edc85e1ab101f1adcfafb15c6510fcbaa6b239feba8ae326a6597cbda71ad3c45c69fae2388bd160603f1f78de3ecee677eb2ddf3e35d78e37d877df2a3ea7c2cb902f9ff5298a56fd4533875588d4a8cb55ee73)
(br 113
(pk 4 6 0x538d3d837ea6e0db3cfb)
(br 143
(pk 8 27 0x71df2fa714c940e68ac7a97bf6c395234eb147da6f2e6607338a5c4ae52b14fded35cd15373ed7cc9bf49a97ed52f9d284bce5d5440d29929f46555ef6f8ca3f92fd3739feda3f5ebed34d84b374b9448e7a502c34e266cce35d3917337ec11e9f6e41a253ec1fb60d06f780f9db29b9fe4c608f50e38c687f21d069db445c605e90e67b5279eeeb77e9de4bda969addac2cef83a91517724bf483272cc72276fa2fb8fb5dcae2c349dc69243d62a05cca9cc7eb7749e60631bb72767c54e6575fcfa749fbecbaa1d0172cf6625c64360b5e21ee471bec366e22b065548794e9d3e53f19cb9dd2655b9f7ee29e0b59241a4e7d9f4946515cfb5b90e7d2a49755bf67edb677d5b3dce29929ac398aafb03bdb4e68921ea04db6bdde83fa2bac37ded99)
(pk 9 21 0xd6277499a4c167244d68a77caa9679ff4e6224986b8df661ce39942e14c1d54e5e95d06c4bfc66b713ac46f22d7c935e6f359eef4fd33596b179eb9db5de3fc45d9d5c7b33cf919d33751320e87812b383ba6b47984cf26f4bcfa0d8bcff44911ea64fd073f0fdaf0d9fa8bb4dbe9ba28071be31eb7b93bcde1b9f0cb145662c88e76b8817b7db2efd782ce25792038ff2ff2f32a2d9c264ca2e9f1fedb27dbc6505b7d16e24525f5ae445cacb886d32446c138d3e72d30c9b63f05b0e7f9caf6711a6d66a44a637b770591727d9c7b2277aeaff1a639ca2b4dde3f571e42faaa217c59f5b26b032cf1fd73328ae4e727b6994ccd6e7f88e14f332f47ccf85ee322cb2b715f942ca981b98b95de0d5335713fc6b3f821af1c2f1c9e6b52b99e4733e5dddb2ed1c537b1f973fd3a794ff833722ce3ed8b5263cf9fe34656b29e4ee93319dec7efd2597)))))
(br 164
(br 145
(pk 8 28 0x15e650b087a2d6eb745b1f7a92b77cd11a30c9afb26b494c4f871ca069bd6cbd765db567722f1bf49949bf4d20606a2bd124e623d5590eae9acff9f37e5c7db566b8249c909dab692ff71f73e56c5a49a9af56e76d19b1926a89348806fb4dc68bff3f2e4ccbc2f41145bc262fb1bde73e57b6bdc44c3dc8b2ae9dc26629f73e4bc15742f5585b79b393526a616c3f54c38b2d2bf617aa8189b315791d1417be05a5cc3cf94624aa53fd1b0c569f334ab0bc36a7a6207553e56b5bf52f44a5c57a889fd5aa7bcf713)
(pk 9 30 0xd13acfb2b3fad96d1514f5655a5c58f5a5dc672d5de9b8dbdcca391e66faac8db24dda236f2a4a60d372f947dbebb33944776c9f6929721f564fa9a25b4de36564e5bed40bc1b7fbc7bbb8d59ab9a97bbca236896ee2a45f5b0f2b1e9d6fb9902d810bc8e0587d33d33544702c6f94b4d87b3e9779b356aee369247c3cd2eef4bca26ac1bac6c2d4cb2de859320fb38c09ab0b7e8aa5c5a366744a5ecb2040be3e1f6b52377670c168c74858e667aef94fcb78934d4c9ea556fcb695d965dc49e6e4cf8706cc383ef313a56c2f556c72eb4e6696f869d6f7dc12b7a9a470b4ba486bd49f6aaeeff1489169f9144cd14527d248ab69595dcf45b4dcee4fb6c6c8adebf8f544ce394622b94c533dce79a699b4bdbeef29a7d2b0b0b4cd91dd95a35d93492b7a7d455fd76474f119bfdc6f3fdb2537ea4da9ebb4bbacfc0b289bdd65b7489c1))
(br 156
(br 174
(pk 3 2 0x1142f899f)
(br 161
(pk 5 13 0x2dff45a7f9c7734d0720bdaffb9d4f70d8755)
(br 159
(pk 6 18 0x43a9c53d75d6a673bdcfb1cb645c5baa3f28dab75c522cb8bc8ba5c8f9b6eb2bd1666d873fcae1fc8759ee763f79f933c1)
(br 183
(pk 5 17 0x1f77fd82b9f9a8206d868f94bf9c8bb942f539e83e8aaa07)
(br 171
(pk 9 36 0xb64b8f40c772d0b526df60e05b38e6ffa655d0799683a65ca475ff3a4de162b432f366339581f8b22e04db61e056f1412c5b980307452d1aa79ea4ad4c83d51f634628380eaf5747da2ad9acd2b4af3d1bcee975cd3289336d95514aee34d7e52f22e8961cd55d15eaeb6bec0dde8bfd0b4978bb06f3332b7bc3ccb6290c78c2dd58f35b018d338b68b8b6ff0753d73224af9a8b495bc11eeccfb09505a27a2f83531f92d4acd69af64996838a9972b9bf512975ff1f716d919b5413d02c0cf69cfcdd95dc72db2c7c99e4049ba4c0ba735d796a5af0d3ab3ef3cda1cb724d6cee97826c821e7dfaf7195ba27dcac03129a969e8ee9b8cdb656bec5e30f352dae9a24d069bbbc693710e0cd52b7b06a6a983466f4d4fb1ff5bc905e5f2ef4c95ca69b8d4b91d16fdc394e8a45799a4e39aae94cae994dc7b6a4dd92d834ee4c9a5c6fb2a61702c30f9c3fc96a66294d8726ed630e2f6a3512cb8d4fb438cc874c80ff3160970e3a85a450b45c9b1142e567e6ba2acb7056fab9f)
(pk 7 35 0xeff4585e9b877ed6e0b33a02e4e712acaffaba1791d2416a1d7343d8e0d2bb8f321563cdd2e361cd8b77cf8c762be706b5fb9365e2babff3ed4534dd167fa669cc7571879ab64136f70d9f820302dab6af66ac93532adaf2dbdda6f4074cfe9171ed4e6a4fcd63a64f5bc5b2ba9f541f45))))))
(br 153
(pk 5 16 0x1f9182d2f336130eac096d6e897e995d6070bd5d)
(br 174
(pk 5 14 0x3fe087f96e1bf68b0d0305b955d6acce9a9f)
(pk 9 36 0x1442529ac5b24a9907321361b3881097f227a4a25deda29ac4faeb7d95c168acd58b5267f498b69ac11ec5a6a977ec9741a7a495d12076f097dc0ae570e3fe4daedd653fc84c87459d71f2bfe35fd8fa4f04e256237fbcac2a6883d7f384a2f0966e49a7095eade7c9a7e1fc50af0f8163bff3040bac81ad785c523aba22e1ea6281cb419739589e675754f11733a9efad780c678b01730b81714fb3709583d933c6233154395c9bb580cf53622fbf2d7a56439f5a88e45c6af44f51228b4ce176879c96a57c35b1f90b0385e271ed9c6aa25b83ab12672fda24cee3eef4cb5e0b6d6c9178a3ee0a9dee13b701733dbc61d179b3e13cfdfa8c13f384c54ccaba7f9175bbad16d59ee386f519780e997783edaf6c2f7e87a227f8394c47e2937db1eb36168bc94b71d437a29e9295c0ddeda5b1fc5b578d544ef0b0fc5a4f3f60772a67b026f65a696c168c463413229ff588dec6f09629452f33b2c992d5b86b95e40dcb15e732eba03e530380ed2a64cc4f4953eb52b3ea29299b0feeb11d74f2ef354d2895f563acd19a43bf6a791cf3873fca67dbbd2e1789532077eaba75fbe392b0d63b2d5))))))
(br 125
(br 161
(pk 5 13 0xaedf3a1790c1235aaa33d5b94c14e28f06df)
(br 143
(pk 8 26 0x412b2e50caa61bce7ed59f5415a922e7913e83cfbeb78f039566a9ca21e686edb4f5d3049f28652b5b9bcae46d6fb530399b33a689ce2ad0463543b7d37bd6bc548ae8bca143ee3ca6d21e94e3cde230a996be08930a7989dba3b495d4696e799ca169e49b74052721d154f2ba0b8c76798d4ac878f5bc7b6ed7d385dcdd6f6175538b5e9583428314cf76876cc490a6f3eadc5f70dca3cccd4d805d2b34acf53b6fa8de95dd87a8a836e893cc7ddd4a7976d23e623dad0d1eebd13645e91e6e2330df52577f29a11c4deda067d9f9d)
(br 155
(pk 8 28 0x336460b1b23998756058e01bda690e1b209ada8f62b646b47156541a03495353c8e2add3d9789d6e0d33423a6c5ba9215273e6fe95d603e8b4685156292eb3e819ecd4567dba3b3c99b32a6b7c87572491a0c792f01fdf31e7c170425636f51d262a416a414603f54d71079a1826b0d32a6b7cdff51d90e2a0e339edd6c085e713f335148edd510f4d982eb2b995343d8bc76fa3e7d24f54388d1d6ebfefd8ec15ce8a4f1e80cc77a8e7b6fb9deaad75d5)
(br 174
(pk 0 0 0x0)
(br 141
(pk 4 9 0x2b3870a8b13cf4cc5aaa07)
(br 153
(pk 5 17 0x290829a9fe42988d93749e6533e8365c8e66da2afd9d)
(br 179
(pk 4 11 0x1dd38d467f94c14a77b9d3d46cf5ce65)
(pk 9 40 0x3f591a83b0ead0607eff908edb4ff497e80cae92fd1dab4db214481db5bc6ca6c75a9499a48e9a278d4546c4f4d7eae62fa0ba5e03918a9ee93cc12135b829f945bd89ca6a27db69a48e970ab19b533fd41b42073d9f72a30bba702b6c69ad8e7b7e8e553b6e6835a4cef6c050da2e7b7b692476d29da49ab3cf68bca23985c74c45da2f398bc3b7f833b0ee56e87f93299f4a76e9094c55167f1a0610babddba46bfd3fd6e457b7b72e53a2a62be476970febfa69e653855a8ecd78506051dc914e0db2fd055fcfb1d8dba46af40535075a1ddb97f2706d08d4f76826a66902f28f51d1ce8511446864fb7b09f7b0db9545abf22d13c4fa9dfa8afca8b78473ec6b72fe4e8da1138d783da0d81825f95303847da94cfa79ba42d7b09a6adcde27fa93af4513d3b82144a7b8d05b1f6bdba7a096a9a0cae7f89c7663a16627c9f6a3416573fc07352f6d4998c9a546a4f0afe83999f38073fd67a8ad6ea89f6f5758d729953526db48e43b8893199fe1ac749cd028bc1209a326bda89f60be294fd60f8b40e657a833f545065773a96dd6579fef6ce2e521cca36e73daa99))))))))
(br 124
(pk 5 20 0x6bc5f7b9333b553ed783e51cb1dbd69c5a3ef686d8e452573b4da2d5847ab8f)
(pk 9 47 0xde344f5894f1aeeb7f4fa3990b6a623b8ffe59ca42a29cd7ca08923539ecceaece5574adc65565bad328225d7809e56906beccc13a98c3550bc868ae33595c773ed6221b7fb957f234be962922ba9d53f728b5ebb4f96e82cfb7198db4d2360d9f60c228d8c3554697bac86d7b2ca2e41c97dc697aaa4b5e8dee692d1964a2bce86cfc1b28e88284ef185fe7494bebb164e3fc89e2d3ebec728b05d113a4a7e6caac86eb0281d74d1512ed7f1f9393aa628bdc0cceeb4129a2d4f2ac4e4313cc61f035c6d7cebc81a4e1b454c8b5a2d213147687f96445372ae667551dc4f4fb02726f1c8da649d220aeb11edf508e98a6d313b50691bd8e51a7a9f6c95c0cfa720bbf4e4ec784527561ee340da74efcb1d1e1b6acedce2103710e38a9d5d98c6194dab3513a21e7c98dab069791decacfea36c89dca27f4545324eb4869169bc368df61774f3a26d31142c8a8ed2a65fa134ea5ee2577ac34d3d52750dba396748c512b2512ba34c8fb9d3d89c2bcca29dc9943a76ac941b06e2fa8b13571df01a064a579d38a2eb42bc5ab512077e90f9c265d61b9a4335d3919f95)))))
(br 92
(br 166
(br 115
(br 181
(br 96
(pk 8 21 0x3cdba40ef6d1666d818624311e7a576d1723e7ac4497cc0fb2c0859591b1130482e7e5ef88b0b4272a5edf9f1fb0bf02edff127fd445c27efa5fc3113e273d0b862622e789f91d16460bd1f117cb49058922f0d82997a859f6cf11337826df4107268de9871f97d92253e79fda02e3cd515575fde5956681c27ef9ae466aad3d7cc8fa7f73ce7805f622d171b11f45a7c8fd7bc892bbb029f14f00b0f39fe6c270c479aadf27)
(pk 9 25 0xacadd129f00e4f2f216c8282c2886dbfbb81b655bc64f8280acad226b2f45e70c428c4c7ccfb7aef41030d6cb8c0b43c7cb79223a0910a58c3f5ca2a368bb02e131105c58ce2efbf117f519485eaa5c7945b7c269fd4f214b88becbdb1155319f835247e6758b776ca5c0d3ef531e582704888f9f98c0b46bf95234f8d08c6de13965cadd13c472413fd9048d25e8d3ba9058c321b72cf0ee8ca91672cbc071353faaa8851263378b2e56e89eb13d0a6dcc622927117d324efe59621a7944b2db4ce42631640c98dba02edfdf82627157aaa8e90c9bc8cd36244369f65befdc4f9e457643f2932a2dfa98a68d96eab40ee37b9e9dc00f3d80a672c73d2e920bb2cb8235462891b9e6f80769be823f0d9fa59378a4996ba6d73695f7e0db8684f6c9cdfb65b41b9))
(br 153
(pk 9 28 0x2d31f1e93f95d982cce0ae96cf79df3219bff7700afd40385d684e770cc689cfb5b8ee9b99db40261e2bcce0e6d8ef0c42ee264ddc9eab79204c17c6ac91820580e360506d0917c323ee3e36e9e8b8c0a2eb70080ea8ac542c19d65b0c6c654f70ccf1222e896f2c7c40a44b31302e48f5de33b73f6493d18228d3732b740e694c9fe4729224167222f573a847e0a64f33d00482164ff39b020e2b88b61b021321745a38a9cdfcda029fdc314a25e27f90b94d964dea7b9e205166cb926a2e477b622fbe22e4426278ab027e29c7e9a47178f4a87ede2242dc88eff7b6671151073fabfb5d621a46a20711b48a33f9edd680c4a467bac63e22fcf4588b7d3267971315bdd4b4aac87f605344f3ca6512337badc3a89e996043fa6a262dae21070027e22e0a9261905faff19a4b9d4a2d28fd34867f0013f970a50587b9cb)
(br 125
(pk 9 28 0xca0ef4a492f2ca890fe46548f45ea75d5ea3446548b5ff6a3d3f01bbf8f6398d4c47f040da74d6c374d839b7524d47fae358f4a457f47a0b9584e92df6eab2f98ab2cd435630390c546e7f348ce0990d968285be6ae9348aa4bec411be711f05913ca142bc5236a206738d2e70a3fba795da9ac008f3e6efe73a9f69d413f100d15f0c29b1ab02e29e9fd95cc0bf884dc3387cf3a908b8bd544f47c6b39e010739e6a6efec8973674c9b3a6f9c9364f396a8d73faee4b89e6b2c7d35eaaa92de44da7de26f13c0f7524174bd1aca2bab2cd27a291be9e3211f892245eaa27ef80b0532be632e9497885619cb85d3e0bf7cc3f862561965eae3378d85d46dfc4e7daf9037495c1cdf36bcc4512fe0cfb3d379ba7b4ecb411e826fb73d7c8f5a907e63489b9a268eb546bea0d9892f416bb9d34521307bb604cf44f23b59a8fdce69411ad440b1b6b8d55ff59857666b033499c03b58fc26a053b63ba49abec56dc9d48007f59c91cd8ac339e136989be0cf30fce6edc0b0981839a4e96faabe614657ab740f409e258f9bc1cdf32eda139b73d40b7c0f1366bf28d6bf95dbaf993c0fff57caea577ab9ef9b3210069e448d15d9)
(br 104
(pk 9 31 0xf13d0683f853a44dae472c5bc4387929e4134faa99d73a784aad00833c5921798f5ee22b11dcdb3f69ee91baf433a12536c8bba54fb987e13378595647f4599482b04db620587a7f866ebce170b2b9b930b912f13fcdeac90cac9bcfc0e590fcde57550ea0af1131fb8903ac51708be5e1e53fd4913698fcd98deb98e1ad366dd894dbf6595ff302e53754a76719b472262cf3633d3f0f267cf8ce8b9bac3cdbf13ce046eb394fc3c8bbc4f3cf0cd52d47bdfc66aee009ebcd95de5ed9c9cfd2aa590a6dc34d392c99b2b902fd98c16517aee6573d9c790a1670f0b2d77431c0b9047e8bb4d888f282b19e7c5db36c45e51729e039314befe34255735393d20bcc45fa4691f94b6b78165b7aee263d5bc44dd59c3faa33a2e6048859073ca19909af30c4ad671dcca4315369f117c3c61e77f100ac590708bd8b6cc3e242cb1859210389c9b0820e63391490dba1799b226dabd5cea59df152126e2573a78ee78dfc0ee9b1ae187a340119e5cf011ba936d61437839e326ca422f26c1389510eeae004f7688b98627f2cdead4bcca437ebc805139363f29f3257735dc023b9e80179b10f26f1861a0c5ed9f313218cd1d34667e337cd3f91bf4a27d84f61b7580879890a572c768fe35dfe5)
(br 97
(br 216
(pk 8 29 0xb167fb969f05a0917338b3b4404029fc8dc6f996ed454a02132dd3fc9128263e6d6cfdcd9631983cc3105b3fd4fee78814fa25bee52c5e8a9a4c7d2058d8c0efc328e6d76d4ad3b6f99ab9e9fc191b6c81c2644128043f058023d501718898fa409464ce25c776c8958f886363e6d658fba6dce35ce6b1356d9235d90375b310a3959645d98bed745a7d85cd4f444261b318d15a36f98016b1ae7f4fb2c4a5484a146bb7394682f30265df9b6434ddcf3cd966daaf17b6448d0d8177c55e981d93b83380416434bb5c47cfc0f9ba9354ed88a2b35dc4c0b318dbcd99801d90ca1)
(pk 9 27 0x6f8fe2609b7f40cd2d718167966fcd232c4948b672648b631b152633fa4adc34b7c4ac32515894c463218a8b2e31b0805ce6e24b1f1862a9fd6213a87b05c62a654d604d2d42805df1782f556521a68cffa637a89455cfbf2dc32df788b0d3faa9981954f3a7c36462bee3f512e7996d0fe5623f8782f7e8fe4c9014c5babf9a4421a4a069fc888c70cfdcf05875864623124705ef5542cb290c5473627830881a62b773cdf9b9bd7f6940c587a7c991fc16048dea9afd8b19a24891a13cc33cd3119f3cdb6e4ffba7f15e50a89b58e6cd764895642f224b245dd36c563b91b0f11f0d8f3be6799e6d9c76211cc912279499dfadc892a7291741165946d89819bf6dcb11f0ce08c9a596af27fd9071a85790bc137f590975c7709839a41fb58b1ac91ae4ad6182f9905495bff520cd0bba5d180725cb04b85e7d1bdd32aa27b7e11f1c582a69a4a022539f2c66a9339e63304d0f3c7731a486bf72222cff69626b7a22e3604dad3e8b35017cf0445d369a33a30dd6fe95936c82dfbc4324159f940467ea484f31dd246fc5e67e798cc3c8905ca0e7ba3066d6f12305d699c45bf23b9e49f72119eb8d7ca4a568d82f4906c1de8772b1373))
(pk 8 24 0x8953bf556cea0c3fd14f6dc4987b2836cd9faf985a2e05cd22640b8870245f1836433e32cc6bfc491a9b0ac308a5d5953a4b2d559c6d88bfecc447d96b74f94db9de461e99e7923c498c8689b72bf5bf05f54db7aadd3526c3fcb328388ac6db0f4cf1905a7dd23381d4d88adcef22115004cce40e7929b1ddd20ce1e976590c7e6db0bc4987c9302408166b7cc357f0ca49e4d7947539f16aa82d4f2165e8ca549ff7735a56971a8bc17aab31fe3f59d50c52e45f8605ecc8bbc5c31644fe51e8fd24c30d49ef361b26f1214e5431136a98d4d9e6e30751b0ac370d6289b658c313cce2c83823fcf551d42f4d6589ee199c5972a26d76e62067cc86f73959916ca7cde80f2f2b4f66816d5ae1ef2e5b9b1051719e5eaacb03f520a691df11f05a7cdb22ee529e82b13))))))
(br 123
(br 125
(pk 8 24 0x9788f3e26a121e693e952d74bd5c23c5463d3e99a2b264ccd70d49090f3e95227b51375d2f48c43fbe6d9219a4f315dd0ff63bcc4c4d26abb51195ca994d7c73158ebca31f5c5f2199a69522b3104ec7d706353f4fa5c8d9864d60b6cb7c3643c4f339e61d42fcc4c62a8fe90268fd5b524df4b94f1fc6a362782726334f87f073553589e737ca6f8d6cccf34668c1fd268e44a188e6fcf99d571c071e4d3f0199c26f61424da7ae279a5bae93ebd47b6bd4f985cb)
(br 153
(pk 7 19 0xf70a8734be68b0e42bd08ee5f39b9f32a9732eba22e263d463d273db423cca24493ae7f845c29fe7e6d12fb74735fc5f3290fae5ba881668a25dc3f5715d8cda3f6bd696ff318fd4f7dd09b5)
(br 146
(pk 8 20 0xc3f70bb3853f406daceaaa7e049f49b3c439b8ceff118f2e5bcda0e6174f81d76e7ba4e5149de516576f875219e60b73c0e279bc8fbd30b8984a45bd2a7cc7ae486936e1e42f28ff3f1faf23d8b1b2e5fb6f9f994263cee9be2a274b84cae3b9bc0e27ba4f35bb6f2964514f88e48bb897d648c4f2bb5a079a0b12f9ff98ff99e3d4fb364daa2bb95328add32a5e0b2e4f9aef6e2622ed497ea6795dc8cd9ca7d8c4d79289fb5)
(br 104
(pk 9 28 0x1177d1cc4da7c99f26dd243589026d908c7e236de5540e9b162eec2e062415a9e973fcf2579967993649b9f29b27fc457a2cf29f4724d83933c7f0db3f32336936f5102cb0bd163f88e1fd5e53fa55d3c8878ace74932d868b99c47f99af96ae88bc5c488ba2d0c8b0bd122529b7895e799147f3f225b7810bb6017ddf19a4d1e7cc9aae65457eab53e55d557a437b98c6a9a7e7bed1123f8519ba5b4aeaa54abac57960fe936536675f243828cf12f1251143fb7d9716c7129ca5de279fa964426a45c5b990fe2a7dcf789eefa267b9ae97116c81be62a7d252b90d348c5b7a7bb500eb714dab1f530bf48a6d37332bc4813ab87c7d3e4c4aef25ff2c74a67ebaf96d338a8b626f30cdbcc00ccf117895db4f98d85dea84c0f8b784a9a3dbf19362dc49ae3f9c7e29c3e9262f265b873e35df0b279157984c0396426f149b6fddb13ed7012244a8e4c4f3356fe5)
(pk 9 26 0xc90a5f5c469368e923f1170cf2931da63b954d987ad88bd514d9eab736cae1b8620e7abf54f4fbc86a8b898269269116d31f5cca9a2a492525e9a255a90bc0e97acb384399b6ea7dfb09869f4d745cce4a8b72e5865acb9427255a0b0987797fb9e4f78b349cda69444cf3ba6a482fe5459a4161347cf8774fe3a6e4972cb81673f5c8ee509981b74d0fe8cf722d1fa84cfd705e46870391d1e9a92b387aab95b4ee0b0990a6ef433b57b9093fb7e61ced2163225167e1bbae2fa2c7efdb919bf77cc4f34bd72e28f5621a1fdea9f328fdcaa784d96aa190a062c7c6b9dc4398c595369298b9748ff1b26a39ae4043553dc986352bd34d3ea26b5e512ece544bb9c71ca5e9b3e1a769130bb2cce4bb54485031af964cbd6c8f62c8b5799cdd7f80e36453dda6bb75f49a45e5d9e0322e453e65cdc45dbff51ea1794432a72ab58791703a734ddeec1598da8ffc773635033fdf)))))
(br 119
(br 171
(pk 8 26 0x27c0dcb959ac9f6bb72e97a9b06db29723f4e13fec9a6f61b7e4122564ac49168239cb439e22a474bd168213058bbb7e4212b97a392789922f3e36fc4ce7893ce51321c5e09e9c66e445f68dbf13d4a15b8196c1c22eb71174f9cec37da275198309c944fdcdac54cc9efe92f32c0e8bbf6680772422d95e31173303153737184c870fb2a3da7996a49b4c8fbda07249f117c0a67bc4de27b02e61e45dbf3d1537ee5caa78922e483ba2ee57889fc6339108bcbf0ce1a244c4c89a3e4bb18e5816976583c501d5173f48adc36279b227e5ac8cf24470765d74d860eb594b95a03cb91fa75b959fd20bd719b648a8cc44e4b62a05db9eb50a89e9889667a7d16e690b022780ffafd80e2adc976a53c84c3d4db6adc0e49f194f6a2fef)
(br 143
(pk 8 27 0x2d8ba96dea73139dd5f6e9b09dad3e879e933ed14ae5fd4e7d9e60e8269eeee76fb7fee1c81c26b6f7dd077276d8f36e9ecac4cc5b704edc9a2e17d277572bf8de84d3c3d765709bdde6ca9663ed047d92bf6b703a9e5c251cdb9a0499e324b95dbf4d1f6cc26bfa2c58ce49f4219aa73ed39b4d15efb24d2aec830fb4cbdd8acf49ec439fd1cf3ee69c9e6c621319e083954e70b80f123343a817ed169f1f7bbbdd2fb42738d76efe13bd2cfe9b1f732df2b927cf4f92ef3417b8f32649e6e3ec18874c07b5247db6be8256b4f86794ef5352e3496dba8d)
(pk 9 25 0x89562b8d409a9f617967a9dba8abfa5d8e5652e2a9b327d8fbe336c92394ed60663818d8738322d92113887458bcdf8189e5e2aabeece1515943ee9bb8c0cfa92662dd8bd194f43c8073f895536f029749996ca69287a22b3e4b4c0e6c8f77e2f1ecbc99450bd7355575a697d643384e6524944df4dac45c1270b271a2e0b4936d5668844ef2726a7af6cf75b026e0bf732166681b648913b58b7c639d3026f1897d36db9f819e4dc5c1972aacfeffd04b4e12b7edf5753e554841612cbb8c7bde3ce69c6fa3cf69f6061b6749331a77bdc53dca13273ec6a6e9cdc633b725e64975724cae13b58eee4c0b0f2242d76137788ac6d08db039a926ee970bda845df6ae84d2f4b92f3713bf6f777ed36b6434a934a7d64e4b9954e69b87f0982d25c6a24122ee5df069aef35deb77ea65ca6f4ba262cf85cdaf3d8ad4ed9038ae936f8be69df87e72fb3f55659f8e512cf822507e6b67d0235f739ef4419cdc6852e5fdc63497353d4929372a665736f9c95c999794f9a6629e69f8db7bbd270d5e9f6a74dd3297d31520da7356e96ca79ad94ca49f6dbdeff)))
(br 113
(pk 8 31 0x6abb74fb351ddd29ceb2fd9a9cb9e8a7db7485def47db4d3b8d1eb72d9de3d460db229ca7468b84a0ed973ba51e432de64b7b1131453277894695ee321a567d5b91e8d6796f9438de81d390d1c08dea88f49e9d3243da6ca9c35be8bee19c97e62b944fc6cc7a3995c46b7fa5389cfb7ba6e693e9951ed614ed44a06ae03e315dc9fa1fa6efb6b265a4671fd9e53a11c74e346b549f4e34c869bc144c3ba9f681f48c59ca7f7da18146af7f310d15ea73bfbf)
(br 125
(pk 9 36 0x29c0e9fdc6276b2bb745fc8e6e37cdf6558fb736434bdad40a29ec69570bc368f0a35bd518d7cf4163940b50c766c0f04cb8a654bc2f1ab9b2fe4e9a431d3aa3ead0d95e9af173dc66b7f21d769f13c47cd598149c62bbae58a26aa91ac11adf605692195e9c632ed974ef307f413cd7643d8afd45ff2c2f13cca6a73cd0fef503b1cf68f5da7dcf3cf943521f1cf68d1f866f10996c1607460e6f9b74cefd6d1ba663e23502515397f2ad3d2f6b25e136304d15b322d40c7940a394f04dad4eaae7354ffd241503358ac2382f65388c8ecc26aa6a57503b445deae763a6b2c87a18518cf6827e33bb0613ed4de82e73586c8643cf6a2fd7aba5b5ba06799f6e7a3caf2422e2709d4a3ead17c36970046be61660a26d45ea0e68524b6dd34a3c736fb6d74819edca3fb3c102aa66465b03a26f2c2f13dc6431dc3279b7c36e9497a1050bd4c525b46aaf6e289b49ee56ea64fb497d)
(br 174
(pk 5 15 0x85c4f57532dd350a1fc7e7fbd4f34d47b9e93)
(br 104
(pk 6 28 0x226c96fe7a3f5d4ff33a9e55ab5566a72c79abb647a33c79abbaf92ec89967bcf6e9f624d7511421359e2027dab41504f6f773db267b4d69d62692fe0c5772e93eb94d68f)
(br 124
(pk 6 22 0x71836a5747b9c772acb6996d2a9f6f9bd54e9a66b3d3e5c7cf58813e38a2dce65cd18c315dcdb536c93dcfcfa1f68ab63f23b932d76ab39ed2e703df8fb431cb594e4ad3)
(pk 9 41 0x27ce5b9f4efb71b4a2021964b32e3558fb430bf169fcacc5013bba782be4998e665a285e8b4171bd19bc72fe7374e0cf456fb55574163ee5d35222e35f2e76390d162fa6a66b422bcb978d6e996aef991c7e04af40e82fda5e2021fcbf8d71b6514ae6b4e53c4db1dba55fb9a508fb062b2c731be69add238fd0508281a8a484a773e9ed1e1ee0cb6997cfa4770c9ef044dc0bd5a8de2647be64335b7447c4d1279d3c8ad23d6c46882068a43f72ba3d32694d4711c0c94060360533faad59e8a7e09c988cfb7190c6b0b4e04ea63bb06ba5e21922b5779e3ec7de5aab748e5702d96dda71eccb8cd18f9f9ce8612ce60ce2314fb1f75b4e4339b318d273228d6602defcca739ec6f9b8da8cb7db48a78abb6dd7ccd26b1368421d54ca06826f3df1d1e89b5752f6b4e603dd2ba29e6bfa6a6567ab43648fb491fbeefc10f96dfd3a2b64d45b55a26d1e693d17ca2e439e7bbd09a9dea5010ddf8e5acc6696cacf426fe5e6fe5656e39132e0d6fbcb430b7bf1f9a58f043ece5c7deafdae7968c13f98fb6a15b4e72fd4f8ff9ea27d49031dcccf7b405a7d3)))))))))
(br 156
(br 161
(pk 7 35 0x4568d627fa641f397ea4c11ca2ae653666ddefc90f31b460a5e990703edb01f9e365320fc129b8905364299820e5afd224cdb349c233eb21bf6611cb1a88288384448c0e9362d11eb83749328b69bf48caf01cb415d6430907fc1d7235b478cd95218948b9a2b943fe10bcd45a4719bfd2ed2916652f75a3c55fb14ef897a1778f0d54a77b)
(br 169
(pk 8 27 0x8d3e7ef7cde2afd6d4d7590c0e9373dee72422504909b6b1075d498cf37b5d20c7fa97ed95be6d16c80fb1c961e78b360678850b62c82d372a2e9e22cddf0a6cb4db2bd16e9050370c83bed3378c607d17237c181e7c82275232e5e781a6ba5169f37a9d259e10e7b7f0c121a4bac824a2a44ef45825ee72da06238e8f15eeb219165a45916062062cf9b607fbc9721b08280f15de924bb6d1636e7cccdfca01e68b5f345e98fd8b10e5ac610f2a5c14cebb588750498c5a16cf9cb27c477cbd9b29)
(br 159
(pk 6 16 0xf161ed5a5e4305aa95e7faba465b3c5a231f7b9ece091df76e99f177dfc327cacc5affb948e6311417b)
(pk 9 36 0x112fd37bf23ddd9b4b5a27d9a4e7e3cfb9c4a470b69ca72253f590dde02e689487164def77180d6d15212ae24774ddb24dfca2dfb4bcdf29539bc392d2553e7c324ff1976ce12fbbaeba05a5d87bc7f5575c8bc20267e085a61829ad13dbbd2eeb6ac54860e29c958c1f45184c3d0e14ad8e691529b99e6a6661fb40c537ab2b25211720dda1ef0a65e0b4efae9721933d1cef37b4ccd87f288aefe5e3e0970aec55af62d10ab5d6c1c7d93a92c4fb09102e5e1854e5d755913cf19fbce194d90eb4dbf526ce1968382a6d73ca58425aeef4561c3437693a915ad3602b59d50c4b6661d5fa0f88172ccf024b7e6ce545e3ed119abbf99f18e212d0777d50a6485fe758733cc712a9d622a4febdd8843e3506a7b44aab6c2e3e92db1c9879a84f48dafd4935afe667da69e7c377bd86137c1227bc974c62aa90c4565ae33959c2fa6ad8fbd58adc2124d33c70475d8e52779b629156bd883a49ec1464470f307bb79b148456220fccf39d733b02ebfe8b11e7c07bb643dca92e90b30b9ed11082a1e73d160ada6a167999904cfbd5d0078386680dec0f9484a3ab1a3))))
(br 153
(pk 6 31 0x1d4b444876b969b666309b4b127cdacc3ea4494b86ef150a65e7bdf32a65fa436ac8b34df8f235fd6e0b53aba51)
(br 159
(pk 8 27 0x1aaba31a167845581449bcd51956d15b84fc31abd8f4d51648c7f3336790d585e06137b296881324e45dcf9b187f21ae9a28bae29cca1feb2936c72c4de636773d81711e28bb88f5d6e8213bb15dd7612ba53966b9ed8fcf3e15d496a1fd26d344b3e131dcab65b1d4e820a22d76170dce8a4f1e4fc1a8d45f16a71190ff904ff4bb05be959fd8f77337bc52f387121989a2e70e29ab3309bf20ad7c702b188f09ff3e353f6ef78d464253364cf5dbbc3f8283ff4ab2d5b0f5db13c27feb0314395e62956cb6d1f9b622a709267e88ff9a3b84aebf102aef604262ad9df8e3c938aec761539a824f44e1e49f14cbbb3f5159b1fef6466f7389d5)
(br 145
(pk 6 18 0xd4581fbc32e54919b1a31fee445aee7bb16a0a29e83ef17aa48298c12472504b322613b79577edaa7)
(br 173
(pk 6 24 0x744b860b27c1dc6fda5ef7d7e73d479ab928b01d1c256f0951f2d289e8f0bc86260a51b5095ed32fd6fdbedaa7)
(br 133
(pk 6 19 0xc825aa6a069a660e72ddb0ba426218afd7789d326faa07354504a2d8426894d7970da26341)
(br 171
(pk 7 30 0xcd78b2382c3f83eaca662bf26b96d9d25cbc34bcb1049a7d4096b9292b6302608c7867f56195fc6ccf9acb65fc753560db5044584c64bb383e7e49f2d0593eb64fabd1247c3fb6b97bcd5bd957d5bf65839b6114133e02b63107c253b9171293ab613dbf282e55fc32f53190e0b5bf8bf461ee19cbc5afab23e22fd9b6660b7ea2afe190393d34de13)
(br 161
(br 146
(pk 5 17 0xbfabcff453d479f68b21a684db5de6ade82fd05)
(pk 9 36 0x1e70adde25711077004ae7216efc00b33d3ec119b0eb844c121e596b9e9f5d6e5554cd648629df19b420a49407772d907dae43036f9490bf5cb54cc320eb608c156486c612e8fe13e89e2d695321fe4ac35407294bc86261145827a45dddf92381cdfb1bdb4cb9c526d9165e44916870c81caf1866d9e5817e52ff10460e3116e15fcb61e8cf0efbdb168ee6d81d762907d8c4264fb8ad116a189b666dedaedc81ad9ad7fd7217e932004f206bb5b2522bc6dc5b73c128aeb3e8880f7c4f2c04bc41f1026627e5f0dfb04e456e426b36c5ac62fd83eb9b94873ecf5ae793fccd825793d5cdcefd8b527085be24c89827ed8220e86de1ce22d2c4818995bd74bdc33eb977dba7a29184af45b9e2922a3e7daab977c44b6dd4cb7f597ec856e4337887f7683945296b8775b78bf6fd6d0c83cd4780fa2969b238f54dadc0d76fd72b18838f24f7edbe6ff5d50d725aa269ae32a4d20a24c679a3dc33e825b5d62a5b49aa9adfb21eff787224c166aa43c67c3df4bd26f775a3dde4321153094afefd2dbf6254d6042805f848bc13184c279ddca99551696dc37ef7dee6f75b0275feb5))
(pk 8 35 0x1ca024f2272565955945a6593dc344898f3fa0264dd89cfd590f0a4d7621e3c8447cff2f39ea44aa52556a6ae2c31c586533cf20f81e6924673f146145668fdf39d16cb3ecd28f03364a5bf038ab924a7c26de0ff6899d26c5ac33e4f899f56e3cdfcc24f0273ecd8cbbb60e3b9246443eac09cc82eff929bbfb17f2a83929c89efd06dfbac6597a2c2d9a6adfd735c040b1828251e4a22708990ab2cb2d8f6f08309669845e8b5bf3b7e7c448fdf9cfde8b0421f0859554584dde897e9be5fb49ff102df53599ef81dd63bdacf93f1486257889eaa0fbbf1a26e5395b9a5b452f6473d))))))))))
(br 166
(br 135
(br 192
(pk 9 28 0x358a68bba455a9fe0b0991cb125f985de2c2a848c43ee2be9c53930147b9a9f2463b155db74bb90aa830bba7cb15a9cae932bde8f7f99bdeb846a13378a9b773ce2dd553fd32202e44df84c2ae7a479d986b46ad27a859249d726ed109a843ee7fd3129b6a462bfe11030ad71248e113d8eb3c6f059c51962b731d7f22e2abb3573c8b5c178c06b708a2e0a99216d439848c2f21449ebfeb224c8882f592aaa21d761294265655a132507bf3639ac316be0adb50468f50d37fcd5aa74c932a52644c8c1c5b2297626b73360a85ce217f80ede0d7a536210b31cafaa45c2950a2ca6132bd9413f52691595eb1e08c5bd917be22eb705bc884de4dcab081ca67bbe82c970e2c66e1a7995cb3df4a042927dc2a76da378b2e34fe531d82e12ed0b18557156b0247d08ff528b24fbcc55434e1ec7dbb8c13b116f1e76927d6d1c4deb75ff453eb9e1356fa837741a5d63c280d8c993f5ee1cb)
(br 138
(pk 8 19 0x2a814ee6db0f2b5c50b8965808bb99130be7705387ee5781e1c0cb504cafcc2ab5d0cc88b8f95e06f515c2163ef84e413b761f2417aabfc0a45f5393d2bcffe3454207052bc8741033e905cbd5166d9fedb967e8f743328b2bc4a062a7e6b30984882986627d7aa677c0a2230919b8f50927eada23d649beba2c9f20c55c207ba08e1e330e0e61cb108881a4b6859aae4211790b9c76ed7659f84626b14d1644a72e9612b73)
(br 120
(pk 8 25 0x15d3158b5ab433ccae79e673c66f0502e13c83f0b7f492ffae7cc6871a33fe0a436106157cd763f616b9c8de663e9d4bd4a0b840b867a115fee01c990be63f055dbddc438e03be14b26dbfe261d25c6f730e3a829fe27aa985f0f6f82c460d8130e8526de27145622953921036b86bd497f56bdc0c28ae7253b8d63ee0a21abcff6b8e468170f989c6574936c33ecf10e24358fff524ad43393fc33f0118f164d529fe9923bddc4202e77210ee9233ef878670dee4322ca91d05248c7e5ff5df421b79ac8dc7d2515ea1a93249bc18a538a9852dd8fce2842152e113)
(pk 9 30 0x157d2bc3b8592ad414b77ae1748004b2cde631c92eda62e905793dcc60b7f098c7c944a291cf21781e69b06548d7370c9b4688e7caf90655ef9aed4e7d3d57f6ad7153d526e203c271bd53566c54a11889ec08a85979a9bdcae15e32140a13423db7a2498b89811ff2ba25ee6fbb73c2afa29c9039b8dc87fda8de133b00e61195d4e585e62e1db96e2a0a15f53cce4573b6d2c5854c0b752c64cee127620af5099ddeb0cf242618c666359a4f4aef7b12bd248f7a919fe92c2e20c9d8a72b30cc8d6f66f3edfc03b7b8f5d1f04175fe3d4e6a7a79b0aec3583935324ed73ec5e2192b9992b42aa216f390cf109adb8d6e23bc0429465d8c9a7c2cb88aa9b0840b8eee79cf47f49cff53932deafa0bbe5bb026a421a9ad7414587fc2672667d14cc3b5493910257e1886c37f14d7f21b86840b9aa5117735fd8105a4d90e2470ca6cff0cab4846785348672a55b867e022945282e2c55aee3e1921c3c0bc54e4cacb4590d4a9a7de793e21f195dec1d4267f994169a793d8514cb1c077c79448af13564ff35b2dbe35c5994c7309285926d850c7f90e6815ecb204e0bf53e654d6fe7))))
(br 143
(br 133
(pk 7 26 0x8ad9358679174fa134b7dc60de5067a9845dbcec79b665612ee9cb762988e28fd35bee221e7834a762921381908ed9833cbf7ac539b695e9a690321c7e253d0a4afdc0760fde329f5db41736cd23f4dd2562e781bdccedc3392b5c4e53569995a35a560adb23d6ba495e536fb4a079a4d06da7ba1d51adb21a0adabb73dbe6db16306a6e6ca16d44915b011db9)
(br 125
(pk 8 27 0x41271775bb9e17cc05e80e350835b60603e11e576c6a4432b2ed6c45cfa06c2f54192aaed89d2b7bb40dc56690af51ae2193aa530503459332e211a454637d4c1b2f0442bbe78370bd6b42182536b9148e69ac8a148721bd586ea037aa6bf525c6b7613d9f0364cb6d9dd2693e8a348abae12b52e8f96b218351835cedf891f42fb5a9884fada3b6fbd66459e76433de84c8ad760d0a4aeb505d85c0dc372834be05926511b483e40bce72a9876061a536617713b0bb86bab9ee5496b3f53516437cc9a437b64394ea1d499445c810fe46f41f20fe342ffa8f6283a9328f6cf07ca5e08f5a413e75d50835ca6ccaf7c5d4875429896ecdbe571ddc6927d9f8f)
(pk 9 28 0xbb6cbdd32bfaf9135335505ce464ad554a2c85972846c7dce8555e6218b365b6e31bce48d984f246f7d10a9837d69172989c1c00baa9e6e3e19dab124dce57492099b8d1ac5ed995fa7d6d9700f34e41800b9bc0f74dd1a503e193a2c231233fdcf38684f44304e1df232d52fe8ba7cbbdae31ebe93ee46873839f36b37a16d9360e4ee969b7d3e27a56f425d92a85096c45b0558a736c8ffb6cd2e32fe3cc1c1464193d92dd39e0a6f496cb7db58c7b14b14ace2a602efe8a692a4c7ee1beb4e2b1056d6c8302bdd25ca1abfedf58b6b65140af7e7fa8352b31829d8af301e901a9816fee7b94b9b7a734d36bd1edd45349b054282604a634b16c86629873dd7f1300414b1bfe8a0cafedfe56df501d46a572e3f0ed9e6d93d4e613374ed5af77ce259e1248ec1562977a9a40c8cfa575da4c57736e8f)))
(br 151
(br 133
(pk 8 27 0x721a0603bb61158f1a7cff490a8573c0aad4e62f95dc78e6395c27939b84e06dcc89190d62a05750d8df3292496bbf8d6b3cf37b692135689ce3462c952b98840c1c862a9bfb9ed86d8e95bd3d855cab15f28e6959adeea6173f7139ea16608c890b74e6cff59f313da6e9cc70c8852b9ea4ec8de939b86d7caea19177005311650a69e84f5958aec9360d3edd06dc92ecd247e4ff18ab2a38e644687df5c6b052655da4690d3b)
(pk 9 36 0x4ee7270cac5baba86c1a8dfa4e6cdd2f996ce52a799ce7673c94c833b10719a315217d4f54c925e53e7a892db58958189384f62673ccb692196fc2038a99b757f23ae6fd07a26d61fcaf1520f3b02472d939ce4ddacec7ebb421e6e7e1495d99ab42a85809bd7fd938d0e029501c4e8da4d972208d6820efd6ce11be48af47211faece487227483490b855790d3237b3173ade9112489c57a6c568a50772ac4e6d5e4709836f64d8143444cd7fe78a92b463f9cdc22d27367a8467b3853990eae04f6230c578d8cd0b9d270b8c44d2bb531730cf0522b219a45f49b74e1718ecc2a61b08d8a491d767243830a5225acf5663b29b9426bf88655a32fee72ffd23f427a2b848f69052bfb88fbea4cf6c705b46794faba9a549944339a812b2cc1b533dcfd25c72649833e9c6f75779c9cc8c336224aace9b654f854f3aeab78493397a11a159e03e13ea69e95131427d26e4ebf80d4d24c27b9730d5d927c933d3925e64999f71cdc068c4bdff08b1c261e7664b9596f3b8dd7))
(br 119
(br 171
(pk 8 26 0x138367fa9bef0d83aea6f4fbdcf627f0d04871c62cc56e1ddf5d214cef621dd158da7772038ee666f411c835d487449e9a8843bb92722b58ad9e273f8c88232606420d66bb14b5a11335b2b21955bdc1af423c656446bb7f10b64b622219901e12a5b9ec91c455dda73613511d3991f3549bd02efe5d49c9722edee3019bec46f7d10fb80ebb01a94de713dca9106915b86192991f7b002232419b76700c696cf45585ee47c97229ccefe3273e91c7ca7d533659867111552b0e1137815a111f778beda932d88b89ca8e92b713)
(pk 8 23 0x364f3de97c2281974cadd9c45c5e4bb89de5738b6c77e17f807193f19e7c42679b887dc07e31080f5a7b357b95acc166f3bdb63f2fe775bce677a16761719f5b23fe6d94de26671adbdc7eb15b8986acfa4331a0da0466a6277e8a6dfad0121707c89d375899ce2b3d40aac1af6c56b71fbdc1a48de3f497187efd992679e716c8686c883a9fe971faec32f774a64cd317e9081b92294cce7d0776ddd86dcf334f8750abd0a67f8fcf5c4ccd4fa2f15c77720bc872b9b6fd4e67d2c85927323245d8ee478c7f844190838db07f22e6d838a6e3de2babb67aa1115c691c71113d421117b8c077d2981ae20d26fe1fb9d3e1e41c3765166a65299b21af46567069dc6f2a0d038da4836470cd))
(br 105
(pk 6 24 0xa71ae7a33d5887f04f66673c64bb7ba937a986dc7ad4c67d391ea998488be3011bde339d8cf8e69)
(br 95
(pk 6 27 0xc27a6ae321c8e1372addbee7836b627589f47669fb82ce13d0a2ba1814a9ed76726b49b1d4e8f)
(br 141
(pk 4 10 0x389d8beae91ce4fd0a2292b121)
(br 145
(pk 5 10 0xf26ccc718a0df795de906fd4c05c915bc713b0685)
(br 199
(pk 7 25 0x295e0e534cb15aa87eade18f7431b318a87e1b22431d310c235a991309c26798ec862a2fa4ac5cfc041f8ade36b13c26cca065c435762b3d74d5454c6593db1ef079c3f86c5566aed323a119bbd6c6714333f17f6422b177b61cd1a7eece5bb64e5aa0a6c957a56bdc34c1dac321b21ac48ecc6af47bb26c82951ac8a3c27293)
(pk 9 24 0x3773876f14a536cd63b3bc932245dee7243893bca84327779ed14b61b5883917d5371054a959c54c2271869d35a6f661b17c17c919f2b4db2336504e29248e69a8668d25be13112173cc8e366b1ac9e876228961707f14a0e224345a3210310c4d5c01e285e675919a184c21abbdd147f2980f4ad34ca38df588d2306ec96c15c6004b28620b38fbdce341ab19702c40b962e722bc0b8d4ef1a6f19660c8a6166c46cc43fc1469bc5f2d9dcc2ee20ff2175685fde34a02c15b77388d8421a5ba2e8b7a99225c41697056715a8b8cd2f878a030c401338ee56b8fa8a9588aca2e7f83b9c77f72fe3d748bef777a1056cb8c7712e34ecd98a530a75f5f106e2b133d649a66b602190d6c95d7f102e3059175652e0a7bb891224a6c269f08f38028a970d3fcaec70489065ce9715e44c7046bb273625e0a99b314568398c7692dd551503570d765e9fe1))))))))))
(br 164
(br 145
(pk 7 29 0x2bd078a10ceac441f45d708ed33621ef7e94d37416fb8c8c1476091b35c448da80d27ee5524d82616e19ee3deb416692ad8152a6e1dcf3d4a5f116ec41453babf2da33d51da251b74377e24c34dfaea043eba8b6f46532f57ea0a7c82222d2bd5d35fc5577dce577684df5caf1ff789aabbbe59395a43bddbdc1445ead08841b64d6463b04b9)
(br 169
(pk 7 25 0x126f68a11d82ac5ba9f0347b9c47bf27e095a8f61c6c8f225654cc3b446cb93041428f7e22077673dbf2a012df9a8aa36d5b3eafef98eca6ef4986a3e65d61530e368334c2829f35ad4a287f3bc18ed262aacb7fab39)
(br 175
(pk 7 19 0x2da69f9084c34379f9137ea637e16ac0b5db9e1a728c099ff78cb23b44cd85b9e6b6f81b18bdd76220b4c585d33c3f826c3326c5a204cdb9edf2977e6f398f37cd5f7a9d1efc8b4ce46bfaecde6d8d80cb68f10cd37aed4ef73909b2dbf9f)
(pk 9 28 0xee926adceb80fbca57b8e72d0c4127ce3c2a7bf8efc6ac12f76107dfa36a6130183246bb11b38a516f770b5fc722f0e66f8ebbbc52cb8f5369d5446349a7b85aaa9a3c2da2dcf49aef0e44889c30cada35fcf766ca69a1a7aaa4c9fefc7361f61226ff7744afe6fe5c7ee7a6b74d21a1b3947aabbc25f316c7ed90dbbcf4671add479c9d8121b47cf87a2bbf550353a3dbbb95def9ef9847e3b6ee8b4c8191925b31e7786d3a7cddf717cada65c8336396030db9516195d9a444e56a2a5b10a4eb94c14a1776c38180e3cd33b02c7f08a983ff786d19873378433689358f77b5f7c06d74905564f585bf9f00c7ff99ae6b839a30eb60923e66dbedfa3ea8d30fa189a4d53f81a2484579a212d8d8286b65f373ab3643cd96dd9973d87bc5c7c5a9377ad88fd54ba251ef98ca347e062714528ddd5532ac8ff5dcea3b01bdf7e498f211b21b6882ac4d2068f6b8fd4a43de0efc69c05eac2f565349a7e2dcc9c7e2c5b8137cc3826cb385c52899c05de3befbf2a729d45b124ccfc50b6c046d1e3a8c3a6a959c0b13eb))))
(br 156
(br 141
(pk 5 20 0x3dae8b5266f5fc0eaad2bdc1f23bf4d2068adf4114fbc7ef5)
(br 161
(pk 7 30 0x2cc10ead2bf4d7c5765b0bcf532dd394bbad878b5de3b3d98477bebfa9c8d5415ed742c04d7da61664da7177aec20ca7b77580cff04b910fe845fad4c04ec0fad98e09b2572316eb5faa76e9adc7de0ee18ab0e43)
(br 174
(pk 5 21 0x4d058b242e45da545995ea09610b609abd864d5792f14d79936bfd4ef73dfacae43)
(br 171
(pk 9 31 0x133e1764a5b073d0896f0256c9562069b85c6b73305c3b680ed4c3806a5073339095174c82f9f7e4de0ee93561cf5120fb475c428ac0967112d2287ed525c3c92286ae29feda9ba943ac34491cce0e03feba4fdc38b63a8af680b538c3e7eabcb92e0307cf624679a215b495b8280ed608e52bbf40d54d24705885ee6607041efe2ec2d3083bf7860cbb9a3bafeaaaea4a980ee19bdfa860b60b2bdfa529a5ca9327ca2953ae0e84d6473dae9718295983834961cd016a6895550529f78533537ade2bf4355524e5d23b8657f0ea0fb0eaea6934deb9a2d2587c17b8a8882415ec35cf8191739032ad414d2b90569915d71dc1f6c9accef736434d65d99c1a125efe33ef22b52254db41c06301070ee84ceb722eae9ffae8b496f1050b6a2d5d3fc326a92530900e4a066abfb0f04a4aba53154522058b6ad385b0914a82e78028407da03cd10b51516c2832cd2672220a83b716dabe9248a9879aa630e25c235766adefd461dd23bb8d80d683e9f335d4327a0aaa0b609fe6f557ef78354c42e4072486215b10ed5b9a4d71c45ef1092b0ec741393b)
(pk 9 29 0x2126e70f8eef5ccaebae8a98ca60d090ad5051d917ee09b3fae5a2a0af77ea4d8301dfcf60f81d14860ade56b7b9992b4c345f1dadcd2cd1cba56ceac5b692b41a2f0985c60bde0bdebb44fead34de07728bffeba53590ed97eaab6b52b926e32bd12536199e315e3abb4abfe2a0643a7f3185f34ca7ba6ec75d85ae52406092bae6c0488a50a991d909aea63083a5caee754dca65494c2c70bda56022ca64caf77e9be2c9af615e6fd76a01d8f877ccc62c9ee5a6b550bcca25eb2eca6fd33390d4dcd4deaada0b7cd2414d6091d99794c2d581d343f98cde7b554bb95fadaeb35f514a072da6dfc06d729bf7bc87ce39e68942d07c85c0c01495d9c8edbdfa61b7117da9f00ebb39052d5b0a61f1da2bc5fb1611574b8171c9fd735decf4ff53c1)))))
(br 153
(pk 6 36 0xcc76674174fe0fb9ead8a0b3ea25eda4cc67f9acca073d759cb6e580a3fd996c161b8608a95cd2d591a9d32fd21a6aba8f)
(br 161
(pk 8 32 0x19e4c93b4056c2f3fdfabf908b64a27b86c63ae74857cc0a76226bdb83bdf37d9b15b657f7eadc664b84f999c59d65571f7b9095e8bdf9503e2d8b7324a2d5cc57fb66ff4ac626ca1dcede6baa8ecde415bda038195d99b29ebbc72e68cc83aed4ac8b7356ef113c26e3413fc766f4598c54120bde8f04a22b7aa6a239aaf5895eda0eb8cd6fbf15edeb1a739cd2b6b7e5373e588bdfb2f7cd778b0a6e579e5eee709b7edefd06184c2f423bf252ad6e8f6d73b7eaa18446fc2f17b6d9138fb26cd90f877d62d018ecccf77dc317f138b4956c0fb510cd6d5b8e4aa3dded609a300747046f8b30f15edbac2f1290ca60afd7b)
(br 133
(pk 0 0 0x0)
(br 145
(pk 6 26 0x55588283210bd32e78ecd6d2a321a4a4dbe7221fbb941bae0f9d6266f5744c86f3aba064a417a696d)
(br 173
(pk 6 31 0x11cfa627d5feed376cdcc4f99d7f253569bdd909e96a2c922f0b5a99407f10c9e40ffcf8b257a4d24ce4aa612e593e2665b7ebbdcd63d19db2633d7ce7e3d32fd3db7dd6436d)
(br 105
(pk 0 0 0x0)
(br 186
(pk 7 23 0xaae5e1b083a9dc05256707d25546625dfa30aecdace1aa93c4fbbd14128dbf3e88994164c9f70d168949054129bd27fe607dc8d7410523be6e53d3e889ad65ec163b4d1cef9063c65bf9be59)
(br 165
(pk 9 34 0xbc1b3504936b1e272bcf8f7256e3b14a841a2a7d0396d6e3b210fe264d5793e14824f3fda50d6d10547c9960e5882b18f053fff4357b6f32d37d458980c13da6826c6a055a279f67bf016d18f49268313b648434ff2b82f593e7b729ccd14f80e85d60afdef27e6413aa5884d36a7622a0d5a45ab96c57b7162a56603924203115bfaaa9c9fee5d581cefd26d262d409ec167dbe22535fcff7b69cc4f7aaaa67dc864d0a5c3ec37ea2c5936189afe49b39bc9f8f917f8f961dfb409fe47cdff7bb2d3227eb8df8341728e75cb9ad8c075d98fa4f16426fd5fd962fe5adfb79fe2723c249aae6b81a6edfba5ab426fc2855ae44038179684129b94df3110573aa3e64005c57dcf729b59bf3b250075cd32099765817c482b18fe4c62dfe897fcbf58798d621609b8fb5dfad16ac12098305e1c4080f811cf2b42d8c41206a505aa0267ccd2efd4c4591de4d867124f32c144f7f224596b95ed2a0b866bdfcb43bb0155530297f3389eadaa2c94e4928ed6e31a7d627f84c0c41601ea96bd44f5cd05bc86df4d45e1)
(pk 8 37 0x4f93ed296d6ea573c7669111eda9df5454ce15032982909df6ed93580396cc59aa955040e4f2fed23b4627d1e11a3772447ca2177c983d90831a9090eddd99d3661aea1d67c67823b8884c786e787521d12579f4dcdb4103ad8ce4f07d8432bfeb80768bbd05c6279f5256c35bf3d82998cd4c32bf8ede8a51599f3194d05dc34913d5b8427619f43b20fa6faee338c24d20330d25a25d8b60f2633b116d5c5bbf80e3261eea4127868cd7f0c85884a9f41442aaa615dfa324fcd34f53b35853464401a9865cf3d7291c4f61d2518257f7ccf2654d3e828abdbac9416fc30fe0b3e6b83ad91f7b69fc0ccc32091dbd434d6790243e7b165d6d9416fb92dc2f45589a4541514fbe7c18a64f0192afe3b118f1840eb6ff))))))))))))))
(br 74
(pk 0 0 0x0)
(br 102
(br 182
(br 159
(br 166
(br 141
(pk 8 29 0x467f8e5539ac2e671ed9b4126917481a542956358a037982aa64a03456e9fe993d6db980cec6b3e0ee6557c6758ae9cb13c7e1ba5d679b66b036a558be35d945ae64fed2bcd36e30eb3a9a57329d7d3e0643d4f718a9e69886a10d6be3b8190b888454a7a61164a55124e699e63cc35b10d338ae9a09648e66dce7f9195634e6a640c28aff983ab890c994d8a5d5354c1d4d282fd4553c86d2a693815af3dcf8d24a2690d3ef5b4d206ab6e967495d7f1ce435757c28af691a6287789698e94b45cb0d2164827854f8d1f8476ed321abef9a2515353fb44e265c4a8f365a9ee32ac16a0515245f4fee90d1289dba9f06a4a6e175e6e9c505082a0d17942553ef)
(br 113
(pk 8 23 0x35dc776f335e6ba4271b80d344f3e45354ba995ff995f6bd731e6a6f9aab17338ce5937a7e9c86379e645354f81d3b95d3de0335a6a9dde434e67e3488fbdaf13c97931647e6f1bce32f3bf9c719a5b328ae4bd7ca62995ddee33244af973b5e672e7d2dd77938e2464dc9d340c87b8caf762377a686e9944b7ffa4ccf9294e77929ab7e15a7de0de6994fee7552bd34d48b99b3bc7f15f7ed316437328992caa875670953429cb149bba9f7b11962799c64a12b486ead1fdd5160ea0eadd36d733e99b4582d8b8fddee28ae79a4dfd3bc190c77b17baa681cf8e36bf775536c7e43d2843a2d88511b1da545a7cca9a3bea9b61bfe8ee95987b10fc4b37351bf5c711a433bc29321a23faf6ea690c1628e99ad7d3574b)
(br 120
(pk 6 18 0x29b8a28e24e5595d2db29b98737bd837834b798342835fbba299871a431b8337bb85e1d5eca7bf096dfb7f48978e4ddd20634a5ed12ca627a7)
(br 153
(pk 6 20 0x6bca667451a66c5dc8e9594fdee3e8a6505a24ce823429f48b94e7635299f43a8bba5645f77749e63d337aeda42cb)
(br 176
(pk 9 29 0x2be974f9e60b42b33647cfa4fe1e289699cb06eceb9752ee5d9dc4fb5e657cb1d0adce065fa0a4a5d4ccbe509ff9a5abcb713f5f5b4bdcc32f5f14a74e4f8a68b966b0d388fccc4547d6ed2b5cd618195e96d4de0b36e47db297493495e147665a9d3e2bedcb7df8c321e844b63a1599b164deb73ebf54f1d8eea72bed44b0a6bb330e3cdc67c19d67da47161c59c2e0c39ccbac57395ffd8b2353b93f764ce1729e5caf268bc8ad76173382d2e57b4043f93f2f037e9ae2f6c9a5bb679329a14f9a7c68d56e872c9f6b1c5ca0b3390e5f8fa594fa9985c97bc5360297a9efd1c5969312f7ae6576fccd4e6a32dae005fbf5e5393c66d4f85c5d54e56059e64b9f12caf03416955f73a9d2f356b964005c59b73bcec21fbd7f0a0de3e10f32dedb03ab0eaf5393795b5e8568aa794db4d7eb8e26f53ca6db22ec2e9f05352708f8b21bdec2e6f13b7edad77b)
(pk 9 30 0x1eeb89c5e6f1f665751169dcea856fd3edb90f7cc176774fc51962faf9bcdbd78190f6399b5388ec146926e3e9a5d36e6cbcc9b93be6c76e82ebcb7449b6be5bbaf4fee97ec998d4b63e439af754f92f8e549ada93e696631dadbb95df325da831b6763fef3bcd76aa725c0f2d05cd766c3a7cb77a3b38ed006bb3e95efd4ff7a2977b446cc87af6589cf476ab13faf7b09ea64b2649a657109312dfcbb696a7939de7724c4a9f0d36baa68bebb75f26faf1e6a743c5777bae77be80be515e9a259a55f31725d74fac437695c44b7d09f4ea67792d3e0c975df1932ef41721ea71645f22e6f6e819ea108794cd34e7f9f55abbcb0ae6bd1d3af94fa6e2664d7cab4ffcb2586e7ad48965994d5c7ca724de62f29deac4d79a9f25c509534372bcd49f17bd9de7608b8bdce82060bdecfa2f9fe1c65e6f7995969f29c9617b6cc56769b86e253d0a34b111f6a114d22fd7ba5c6bf9f4d5bba7ccf5cd7712bfb4537b35e845f2b9bc760bbf))))))
(br 164
(br 176
(pk 8 22 0x3d9a5703c74b758a7f33387556a584ef52ed98217ff4276a12d7db57612b5dfac2eeb2a07e3c2541df855ba82fd5cc79a59a43498836d6fcd41484f984b9941a310d493ccf54c4b8f9f0af63bf697bf48e179ad67a59b25d41d55efd7ecd6da4712a59ff346963c985325a7a3cfc899250d49a6a1e42272991a92d9ab0bcff78031513aceac3d3199e61e8c4d4a607c2dfb3365f8172484167e283ce7ccd8754b230bc3727e682b0bb94df964ac4157a7d4f6c9ffae25851d92b3cdf372b4a9fd4f2a20f59f8af2219bc3ddb695f6a7ccf5b77e7e51a5c4b6bb68fc37cb7d)
(pk 9 32 0x1cb9714799f67c47f1c7f90c48d5ae8b36dcac74bbadce221b9e6772248a7e22972723f4c8ace6f12c65fe7f247db43763b5c3b66d897cecdcc9153f2f3f2cec2e4744985fac0d4b3d6b91f44bacced48b2e1ae0be667c1b14ce1b81a5b4a9722d7c87349527cf40d2f44fe8d5ceafa2caed86067a43a263c3ce652e1db2bda51f87c8bbf72857b36de1d7f97ed2f0622c91f25f12d761733bf466cfce385eeb37ffad014cf164ce47cf6652e75b7935fa43c59311fc970fa3c1e7f9164e63e8f21c1f23eb52e3ed299ca81a5e29284a09d2f1c96572a064731f7585c879f353362395f121cf4629689605c8fb8f95fac259fc0632e129f896f425a3eee6726bae5e12e67f444e78f018f2b4c1f1d4156d357d27c7513a0ba26da66f1faff0e17f730db66cc70975d2eddc3f92c750b38173cc1d78f98eced308c507c72bccbf47d13871e6deca061e5f772ada1a7fc49323a9a8898e6f4b9fe259a8c252262a7dbf6d2347c1))
(br 161
(pk 8 27 0x12b1c451eda03df92cd4cd815d62f01d9e7ad720bfcd701bf20fafe7a976b9287f09533fa7fa0cd10bb1cf412c393cef6b81b7e45dfb0bcf56e82d86eb3e82a5e9c13f5c0c0a2f57857256ba6e7b69aff05271fea60597b6532561e5fb0e43147d0ade6282f11f6ecd4cf056171774c9336e0f9e72ea8aa4bce1760ccc96996d3d105df4e9bae77852be7720e88d782b66bc9cc76f29d569b2d188e24ca43)
(br 176
(br 178
(pk 9 29 0x536ba3c370bed143daf35ebf2b0ab57d7cebb6d69eca7271e6cc8a7b5cc4ac75686e27df8f42c7fd04d4d13cdba42793450f4172fc1f10ed10f7f64b8a69cb36b332caeabb70ea7e49e1e8f5ab46de4861d7341fc9aab585e561d587908bba4c9d44315361c13aa290f49659e62f89caff30d15fc3851d24add3342f6d230d2575f53cafd384a4ed715eb5808879ff15baef312b43c2c005c2fe4a95f05989963db4cb2f5c1f49895f3052b54c34a78ee1ad72a658599a9ff27e5b0cd6661791b694c5469d55629c9d587a09a9b54e6a2b5f3db36be696b70d61e93aa09a9770abdbe830c6b676e43c5bb563a3094d44f6e84635f3f3ea434473982527553d05c69422a2700173523527961ec0ba8c4ce1d434161417acf2df5d2752dd0f2329f8e1a2715211db2986bfe5355d96a711836cbe69332dab74b3ccebe7b1281635d2edcbe349511a99f90a1afa6bcbf0bc6bdba34d0583ec38750d518cc7bc2702952ba097e93aa4b02eef0ea43d312163)
(pk 9 30 0xc3857d757cab0d3ca6f8e9cc85ded85e779fa6b0c8715f34bf2afc76175696c1f53d5d27a34acc385519fedba25399f296e12676598e771371de82a3c06d70af32f477688a9ae6a7ad115931a5679ebf2960bd6c4cbd0fa3cc3a8c5f94cf339fe47fdb21590e42e559fe66fcd740fa3f619678ff43b0b95647d5f2bb366bc96347ec45d2cff11cbbe59e69907e6c518f2b2732c6592e2be84f467919ba312689f0ac3ab02ec2e677284f0903f1e92a607c797f99dec4b6b9aabef9a5cb70912fbcccff6f132f9efd8e92d736a32dc28cd848ce9c22c64d26b78ff7a46fc8eef52d78ae343fe15aeb74b0d24696357b2129b9457c797f17c2817b3737084d5f357b312d6eff097373fc42bb9a3d7ef821ff229e6aeb9d7d7c9bc9997738f3ed8baf5cd26be95028af39a59d64b2bffa4e4e6af9d877678f234f5b5935679ad4e3bd915cce8a7d1d94e1469149337fea11f43b4b63a299d4e42f6e37afe273eadf7e12cab7eb67a728aa6ec3cde17915de9784b1dce7b4112d9c18bf9e424e59592c597e54c0f92d144f336d90fe9a7adf96dfe07c6d835ff37d7096b6ef46413381715fb5d25))
(br 96
(pk 6 25 0x6bc89b274ca2ebcd7db8462279ecf33eb0edd3754dbffc9afb12d36afb8fa2b0f22e7b348be574c562558076fdf1e4ad8cde234293a91f728b23b)
(br 145
(pk 5 17 0xd86b71abeae60fa5e8a45d315da4a270ec0ba0bac5af41)
(br 184
(pk 6 13 0x1de7b493fc53e761e5ddb9ce4a82e30ea645dc7d87d3c7b9907c5b96e8fbcef8f3d574141f299ef02e5dc1)
(pk 9 35 0x25c1575af20dd9e68a9a97894a62c3087f394f9d7c98c4e0a2aa72ed7e3dcc84ef48f6a5753e5621ed9ef07fa1ef7af10f147f8a8a7cef3097776e4545c4b83f9045e3c4b5da69521eef1acca4926dff231b392468167b5bebcf3161a0a335e7b9888bb0e0b622ed94f9cd678bea711eec3d95d8639f618d1ff2b9775d09774577bf95b82af67ac639c5462b05959cdb48e3debc6d7b6317ce9b31ab8fffe4b9b3adc3db9ff2634d156172b99f752cd7350507358a6f5822f73e3f05f505e7c8fb94d78242a052ba3d9ff67ae6ddd2cf4ef7585fae3defc7d5ffe48b925aec04860cf84bfa4147d2f013afff245e7d1812f380d2decbf11b7b056435cc8b8ff8247e688e9c473fda021a433185ea316ee4242e9ab161e45c5871415d1f1f161bacff4173db886ef49231ff4f5320f28c7a71212a696412a7cd4452ef68f7eda6535385e97b0e8aca0248dbc7b9aa311b0e5da6cb695d67f9e48e9936c8b99bc2e65218750bdfb4bd8ba3c82790a8a77fe418dbd05ba227aeb29bd876d05c96cb0ea17bf697b1747a29618125972add4e1f2095c124146aec2b))))))))
(br 151
(br 166
(br 195
(pk 8 26 0x11ebb8d817165ed8372cd7e70689d5f49fb8fb920d329fee235b9d084b82978bbbe6653fc7ed7a4a3edd0df2e43c4f1ff32a4bdb4ae9c1a1446767391952389649becd2f73d3ebd619082c5f238ed4ecb21eae39f5c575cccd90e2790cca97958b0ab2e3c422195df8e2d7299f44f6bc96679f0ab7e6bc59a435ecdfa4db8547d976de90e3c92ab1f7ce35dd5ba4b1190b49ce2aae57f1c71470caae2b4e6e9c48f3e55d7ef)
(pk 9 28 0xef0d22c45eb9385eafbbc07066bbd9cb4e56dd48780cf7af6ebd477fa85e181a7d9ed8ea755b75eaabb20af16fdb8cfa0a9fe74bdfa73e9534c74e653b1d5c1b76cd77b176f86273ed353e9cfbc1dddfc347caf8f60cd3809dfc68c5590f4d0d34b75409c3efd90355e8c4a9ae0330baba5aa85e8e03b5e7af555b704ed79fe7aa7bf5967bd74f95d99ba66f7694654b11f3aa90f0d57596a75b9d807f4bb01e1aac55253e5fa08345486922afbe251bdb73a9d462475553018def653df95a9aaa9f3645e4be38e3960b49b29bd40cd791eb88b7177951c51f14ed74643e566c855190fd29ea7ba31a2c86fef1f905630dd20653e71f7bf1c5ea073d554b91c7e270d21ee716596d753dcce723b74202b5e85647cca389521fbd6226f79ffcab755695fb0d16441096151acf35ae7de349386b3a7d76c877b6d91d89fbc657d81d2b58b7496b73586e9a1bce449de1f621f956fde6b6c86e1a67ce4b218ba7f91e6eb99ca0e053bc86549e4d86b4f994769a7fbf7de47fd09cdca5590d679a7bce2618ae4e1ba577f11bd1a7dcef3bf9c8e9f33bdc96a605e472184e8daf45b65751573f7a7c352b7b94c0d0854a7bf8f))
(br 133
(pk 5 15 0x1bd3429e94c2f211bf7e7f81d1297f5b2d15edbf643)
(br 96
(pk 7 25 0xff759ae99ad35d185ec71394eaac45bced79ce967a690aad78ff5f9cde93214ddd603a590b8241b74c6262d7cfb963cd9fd10ab97313d747614e7f7e030ea7d23ed7b94593795509fe278edfaf734acf21fa9aee7b7)
(br 146
(pk 6 18 0xb324b2990ffc89d40b7ef7058144ad4fa4fa82eb11ff2a0ab7dfca63ae25d767d0ac5972855ead76fe7)
(br 173
(pk 5 17 0x1554f0ec0bb1c84ce27a24bbd7cfac4592abe82a15b956e6f)
(br 164
(br 176
(pk 7 24 0x265ff3e063b91c0aae3f49680994bf338eda513f32fcf3b657fc0d258acc91f1ce708e155c99c2e2c34cf0383e2bcf8d37fcce46a45724e640c2dae2bec8aeab63f7875ae650136cacc868be7a3b1fa491f7e3d11f5d088a43c2e3c53464cbbc541f6f395b22982d1b5c15baf719b6f1bc68f3571bc180b43ce299bba30d6e8ffaffaedf306b7b640e628fcb)
(br 216
(pk 9 27 0x29ec744afd874c995f31699c1acda5e3f22489a7f395a3f1d4574ccf95053e64ae3ee9151c2af9fd41e7134feb3ad4f7a39c8dbb8fee3742899eb7a8ed90a5606f7386372c532269e10a9f1313643f7e055afce8b2341a7889b58c4f5bd435c34b018933bef7bb7f1e0b017d6f511f0cf5ba8f13f1e4786cc918f3424ffa8fc89eb2a4547913ce9244ee91dd66b3d570e9e7c73491deaef7583509ea3c9c069ba29dff3154c9e8523d142a1f6e8ee7d89c14f489b43bf82e6b8a94dbf31c8f32fa15758fcff232bfea828a72a65f4d67cc2b2c1d42c178163c6b99638ffbca0669121a4e47a2454ec4ae2a243e1545226689614d6474c91f96259d8543ff923de9f918e36641a8d85c8fae0ad022f8ec9929a5d245d07d045f1d85518eaf56e9adb21a7d3ddfddb)
(pk 9 28 0x3f18f1315ced123bac159f9906e59bfb99312d1c687dc2a2277e8f8be7a92e723bad96ae39cac78e3dfa64f33b0ec4e79b44278f4b2be161ebbe9eb0c8443137bf5f2d124df45a54f321ed927ccaab1f3df81a4bd48be2d691f4f32116fe4d67a264a83e6523358d6593e1ae2c0d2f32933379c2dd94480ece4d33e941f3780d35f96ee0f8566518c72a893f23eb88d163f739945a924775b2d5c4d4cf3bac5a6fe2a733d3586b2f746fc5d1fc0c57363107cde6516bad9645befa9323ce2c8dd67d7a9e8ee43d96764503a25d6589683e43c8e01c1a37e9acf49ff77ac788f890a1523265c382ed73ecfc8d105e819a7e9ce078f8908ca9f5f94483ede21e79a3cfa89a79af760383f2ba2b99f67d07c8d5cbb3b35c9b76cd2fc8ec9d2c73a6b44aa287563b75b2fc8b17395572be576ce588c42de8ad90eac76912ca6fc9e62a4e22ccc7912f404b1c2f7e4ab869f2a4d6476c9e876c19128f049565fb0ba65faaf88cbf57d3305c2933ae3d4feeb10fa7ac5c30bca7bf279a2834c43a8a7abdd55f3b225f44505f5f8f0ee643b7a4c9f9bdaec74dbb7df87)))
(pk 9 30 0x4b35cfb76d8716ba7f29b9ae4e57fbd7fc0aae258fa99d71f6c4d7bfe77cddd254895ff054ac8782e05ffcaedae0d5f13d3c4af5c994b33a0bac54cc62ef5ff49d48d4acc7da0207605eacf8b65942b3bf941873e9536191f5c25e31ab3ff942b5d82432d5674c5cab1c73bccb6e1f6993ff5c5d35d94ae3bcb2a8072aafabefc15396aebb7ebb44a15a6243d05c5977add08357fdbc18f33fa75b7926b67d2a1795f0a05f73fc5b9ccd61fede84436e346dde9de0ca64d238194c4e17acf4b39f5ce77e72cfccb50220ae652e274dc55fb977de572ed08a9dfbd4913d2173b1936537b68b5dbf2972de184de25de0cf35ccfb258b0dee589562e5ae3e05a7bf2152e60d5ae3e0768bdd6227cac6bd7aacf92b0b5d89c5342856bf8ecefe516499b78f2181692d8f26c7992e5615bb71f33829f97d13d54e543ce3b39edc2ade43f5)))))))
(br 135
(br 161
(pk 9 27 0x31c5b3df1d15fb139e483f96fd5168187dd72204fb7aafd853ddd6764263b7c5a892a31dea3dee9cdc344a39058ed655e735cc729d55d84fb770cb65b8389d180e7f9ee235799b3d04c16f6595e273fea90ec399a3c8285fa1d41444a6dd04d8aa9dfb70d13ed95f19bf237a15bb865b16a310c782bafd42aeb825a28957ae66396dee2bc44b6e9aaf9a260898c142dd299bf15fb051da3c457bbeca9051e23c5067e8afc73d449524385ea78ec0d872982b751e3701877b4a66cf5fab89ea3d51b7bd88fdf154301c3eebe8a073533a5957f30f4e6bd99af8f21876a77a47b2edc1423ebe8414af953799b6bcaf9121ebfb5c87ee7bbdcca24af8af3996074bdaefd6b02830156f326f2ab8b695f5799a3d733d814882f8922ce645978b7af831f6d653479d)
(br 165
(pk 8 25 0x6b80e3cb77b9ee2a896387f9f06e9d59ef54d0ffd21a417065bdd962de237111e61eaa74dec04a90eaf3e8877beb8d61ae3031db1dbb262b9564da748becbb344563c450acb4826a2d33697478567c143a8d70b93e5d0bc9daa16fa8d72bcffe5ec4f85b05aedd5fd8e9d7db5e847d5b9bc95c9b04afee971ac40c76dd478b4f6ccf53e6e317e3d8ac1825a2dd1523e0ba48438f237a8ad8cf99db2a786b5cfac75fd3a715324c236bae223389b04bf680b908cefe2bbdb752f7a94c2a6bd55894f1d1e4e2326c789ea7b86f5499054c76d755df)
(br 174
(pk 3 2 0x8c4c7c5)
(br 104
(pk 5 14 0x47dc0e2d8ae3e6f4baabacff06aac149281f99063c8ff5)
(pk 9 32 0xdd2abec31cacd1dc3eeac175a3030508ad1b8693037ec87a6a2912a8e97d958f114aed31cecdaa63efa807156d6a1a2b82f6d17cae27cc8aeb8cf54d7a38f4542bd4c2e763d08f2d1ccca2cbf6d2a65a91dba1ad917d67c78f5c4448b32b2dc6d96e8b2456f5051dadc55f45b88a9dae7b8de64fabfe456930335de8cdc798eaf2ec576854b7233d8f0d3b7ad7c3d569275524df6e5bc135e6265d895ae2e32689ef98b2aaf72a7f8f46b742ca18894644317d7577d0a8af5513c866017b7f76173ea2afe71830a3511f5131b74796f576bec89b1adbb5edd6624e644c6649b5d4162e437edea4ccbc8790e59126e32b3d5351933a54fe4c69e2567bb40daefa354955237ab31f7d48e28ea61f70eaa27a0b5e33965aec5d242ce17028fb228e2aa648b78a7ea05e321bdce861d6a3cd635c04432c96eae473d150d6eba57f2ec65e0200b91d2ef998f26c586f775b88e28f5da0b9108f3b5447dbb3046271f5289b7db8c7ce3d5a437b88fb7b3a96f76dd1130ecc999f53d7f38b8ebe0202fb8f1556b75ea5f37bb8b0f335bc48898f49b0f92b530275d7bf243d5d422314e28890f2d07b34b6c7d7036ebd421fee551e0a53d1)))))
(br 143
(br 166
(br 125
(pk 9 27 0x1265705378799f64c6a9aafb1f01e810a6fb9b9563ef680e87a9e05a72dc8bebc8622b3c1031af01d5d190c6f423ece6920bedde9cecca71263763e21f6835172bbf4d67ad94d37d52091a588cde2b4960e97d8fe98ae70e64abdd14c8c468b829afd40d73b4d04d6dd299f63b990334de9af73b335f646b4b068523984b06d735a6e34d935e9ca7d2a4ab2e887be67d80b99ba4fb17cadc3edbb61f66bdaa32252cda871646ae20dd311f8a432dd266f42379d896a635e4f95ce1adb92cd7e56629ee8deb7351d92fd4538d556cb9c2dd40bf9c8a6a8d462893d2986b75b67c057cdf6427981468e2d23a428be0c33b8bd363e586055b8ec5fba849857d887db9eab9ea33b8feda6ce077e9fec05374d499e666bb6ebe6ad7ed322c3359a4f52c7d81c879cfde50ec97b417d099cfd0baf1eb9c0d128b3e4d23538f)
(br 121
(pk 8 25 0xa62bd5ea762b3532b752e933fd355d534fa5eb3c87324cc510d1eae6d34afe43db0dd21b9aa31f47dda6b21a7c8f7dfa88fb5f5e44d81db8a8c87952ad0dc867d7ec47af554ca5e6b7a85264fb1e9e61dbecaf0734643c5867d4bc3edd2c0bc79866dbf66bebdeaab6e0079923005f6b783ec3fa686e2bd9e595fccd9176e826e643583aac076da24f48c993891a5ece0a664cb5ee918666c3ed1a6428ce5d11664992eba6cd6fd32b8933349ba50bf7bfb8f1e635e0f3505bc35bdcd3b41567a3d2ff5d3)
(pk 8 27 0x29c4ac5ba66d4672c8588ddacc8a7136e730bb7985c46298926e723e5229bdb246f33e8553ee3c67516516fd8c568d5d458b3147dec95d7a57cc3b99f6fd8bafd459952f556ebd55d3d6c9b2afb75a022ee21d95d2aec53eb3932de55e7336b6e6d559a4428f29b9cfa1fcde7d831c3461fc87354bd4efd1c3465d4111b795db9a685e7f9ad40aff8937daab02ee52bbaea79ed175afb4c7d0be8b55f66b2cf23f753d4f3269a7d356ed915d3315eee759e698dcd37a07af1b6b4d3f74953cfae75311915af3ebd539ac53fbcc8f7799f72632f38fa6f069f1a73956659eb8e2988c32ac1ef32bb3d4178f2a446aee70dcde43da95635ddb73b19d327d6e9a554a935b65ce5585)))
(br 164
(pk 9 29 0x9368c2655e091b4ad373bf75a2eddefd7ed2f4cf5d024cc9893707dcf7220a1add15c02fbb7d94e0eb8f3ef2664c5720a691f595e5b2ad2c6bfb17f7a695dbdd2b20a9bf6df43cf73e85aa779d8aa41bbad27c688bf69361d084b417823eda889120ea7b0ee1bf66b8f09689358f378681c7efd4d49aece72af5da57ed872383264d7111db64d23371f877ba0823c399c760e067a5775f2d94121e8f6a25b5c137c7c990f91fde09735ee7a1fcfb1f712e196f0e66dc7cf382e111769e2d9ef12e197e03bb1a3ecae22532adc7f74175fb8f3cc939a1af738d094cf71a65d4b222311d793623e993e995c7cd585d26cbf3edf96fbf68f3399baa05f1e47c483fd2219f8a24d9a219b34d5534b2b41977cee3e2bf76d5f32656c76891f71e21e8f7adf8211d5ef61dbbb430f376828ed142f0657b865b455fd1e9a23da68101f1f054dd679f63b71a4b655a8c4ba791e5349c9b14da8967e0ee3ebe051a25b44ab033ed40abe1a9fbb1bd1fee2ec0e6279a1f5)
(pk 8 38 0x5b895bec3ef189a4126b21033392e4ddb933349a1f2df9415ee1a1975c2cf6088d561c3ff52656ef5b9926cb47e6a8fd4c6ba5239ce359f16a6bf4ff7590cf7f6119bbed3f6f0f9f3a9cbc116f01ebca60ae77cd2f6310d058de4b0534b64d61bea3b4ddf1d6963794fd43f657ecaec3e987e39fd45d0d4c90c2f3d7e9e642825a47d54164fa24cd81dea79bf4441f16fe489e535906fe9a264fedc2214ab688f56ba63b8f17f35a7c66d447ae8565d838b4c3c49556eca359305f2f0e1cffa9f54c5911ffbdfe737dbc8f3b6e8292c5d4d7e9ef79af37c88eca62dc5afca3f53299b3da714cfca36e9a4d643688b4de654d033d6fa9d1e4bae8aa9963116a08ed12b77a9f85eaea2c86677ed1e1aef4f919ac5)))
(br 119
(br 161
(pk 8 30 0x571c5b5bdaf38b6887ade4c84cdedbf606d2d535eff71b647f94f71e715e24f22d9a3d3ae6d388e4f268bd371afdda636d18aea7df275ec6d37a7f695f9631030bd6ed94e6af2db7d34f40753789edb5457bdede62a79b6690bf22d44a315ec62c74d37f38c7df5888931b74d7fb8d3a05bbaab6acc9d7349368c66f0b826c997e667b8fb7c461f26911b21f16b79ce9aeb23073ae9e49b89298586e3fee6d9d7111e99d69885e2be65353af704993cb4cd39d6fc5)
(br 174
(pk 4 11 0xc72ae2da967a22eb3369abaaa7b)
(br 184
(pk 7 29 0x4e7a7af01fbd349a2efca47491a8bb8bcc1595effa4ea4dda4dc0ba5671d89336e8d4f11a4911ca8ca88dc373aba92d3339988e1d5674e72ca5caf7e45a824ebf6d933aabdc35e7416c90ea74ad1bf516179e9ed2f9f)
(br 166
(pk 9 29 0xad45d2bbc85cca933353dc6f74f85e979e8591a0ea74c0bc9f22d2dcb2eb9bbcccf67a9f304c72da1732a4c65e739c893fee1076ebc8facea42e2c9b41ce25dc32b3d380e2c86e98efda227ab74549b8ff6649f37e1c5b15f9ca9153e6536c3aa5d6e66d79174705e075e34faaa6ccd745530e9f388d62ed99a9709dbc0e6723b4dfe4f88781dc4dffb10e15db70e549b41c9ce644e5d3d4c91b5c361d32fa6da3e36bec5e69a9f2e002ed86db85c3a8ba961ac629b90e038a3cdea09a8571ad28be6b3f82ed686abe0e0ebd2da1f6d379911314b12de637057862bd6c49142a9653dadff1b5a58945b4d154f17cd4ff412491d86e234d3227798963aebcd78e34c83a3e17926448340a562a6be269c22e0ecc4bb8d5aab63135fb407fa17a283664a7826bd9f28f70bcf4ba82ef4b86b0b8a7b0ccc87b5ea7423e9c5b668342faacfb35fa6531390d74459173783a685f6e1365f02e93acfa3)
(br 153
(pk 3 5 0x15115381d5d33)
(br 180
(pk 6 19 0xccaf3684d92d6e8b4d3bdc5372ab360fa9e2325d85cdb16b1753d2f4b3373271ffd82fdaba7fa9d87)
(br 146
(pk 5 18 0x990590f3f2ccf325c7506f18cf0bbdd0acff21c2bcd6a6726cc57f328b2e5)
(br 226
(pk 1 0 0x41)
(br 191
(pk 5 12 0x3fc5a8e0a7ccac39cfeeef10e41da997580beb9f61c8e9666a745)
(pk 9 33 0xe7758eb09bd605b1db65dc52b7eaddee962279aa7fb8c5b0512115b2bd8c585c8b9083afe512b99feda22b18209b25f8605dd5c85b455c3719a5dc981ffd20fb8711af7e56bc57db9138716a353830ea63eab90f7b96ff2c7e722e6712c4ca5897d6d97bb68fb3cd76afb6662e24bb9c8addec2ea76cbe9deff12de4ce4d471ec923aa0325ebce7b111bad32c759e9b6e237e4ceb9a9c5d6eefd23bdd052e17968574b8b3e4d0afd6d92fdc7da512f9c460a6e2eec5dc62d26b1f0eca4d1eab899239f4dd4ed6e3e15aa55bf92b15ee2ab8e258978eab1ea17bd3c4d7eb0b9ab5e2d02d19febb2dadc2dcd8a96f72112d1567ed4dc9a8a46f49aca0936a7cc83e69713fd5f5fd1689336b9a4b1777bf4f24775aec866e3a9ff617479955f5169a98ac43ea359ec06dcf7fd94e7d989aaa6b4587f59e1adddeefdcfa0d742ef1dc5156e98b6526cc3a6aaa3538ad5a929cd11974d5736387f12d366585c4ad8ac87a266e1ce2673282efb554a6b999434968938b8ccf054e7f85e8b3e11c59b93205a332bf67fbd18bb8d87459f7efddfa1162747c99d2c27719feb1358761e93a87f2acceb9a2e7d04a75d07))))))))))
(pk 9 30 0xef0bb1f129a1ac4e1c7e9751fea6f12f1c8fbb15ebb4122a0c78391e572a228f2bcfb34a5b69142a9ccdaf0562f2856be29b529dec57431edbc537a953d767d2ac445f3d6bcde668a0b5a351ddba488f91ee90a617e1bf647fa91e54ded781a2fc79e6bb3d4df946737b5e7b6e9786f4b6bcfa7b0bc555bb4559ee385f35eaed4da8f532ddb59827c799b69e6890d6394c5427ebe7fbe7461c1c548e8f2d0ba5db820f97e6f6d03aeff225a2db2ad758d63f7c5fdf94b4947d52be7da7cde2d29a9d089f0a71379c72b5f2bf9ab6aaaeccd3a6f9dadd24f62fabe25867536ee8ff52bfb4a7ebd256ebb12c6ff56a1c7eaa62faecd4141362799d4bb6b772ceafe13cec8fde38cd269aa7489de9f5bb44ab3ec16b484c3913f93e9a826d0ac4f27eab7cde2acbaad6d05ef69d575ca9a42175cadf5503b4a979c63ca84ef7fa99aed6e22be48526dbb22137dc71f9c1bfbc8f555a22d12a953bc1c77d533a8dfd67db64a603c7a245a5684fc7028a7bbc119d3b6476226395df14dce2a476d318c792e68aa96936c390b68aab4d18f713f))))))
(br 156
(br 135
(br 110
(pk 5 12 0x22ed4c4546f821a5b834d4926733338b8d4f)
(br 118
(pk 8 24 0x3d624d67c2efe4937b27e0bf41f0b20e21e8b9f661c68653360db2bf8679cdad23da4b38f5f9d3873839f01fd4ff3e6f4005e623ce483e796f9eb4e692d1b4db1e477e4a99f075f52a08ef68979b21f5d24eb240e2c91707f0202b32675d0d9fd7114f32d53c409b70e674903efcbd855a46b7f4623a4bcdbe6958815693f5d01e080f815fcce3d51bd99baa47497e48770e7c127962e8f95cc594bdab32a25168a4fc1025fe61cf62c994f2c5d161f4ba8845d193a91de7d240f3a0ae39aefb357cd254088b62f8e6a93b5ba61c1bd43383a74fb0d3ce09049487239124e6f30eeda17d8a4bd71)
(pk 9 34 0x68a2a4cff6cc56028f739c43576ad1a5761b8e498dd4f7a8f3f360911781c39eac61469c372509da78aa780e4a6b4786e6dc721c79dd91c1b90edf639ac8e62b5737c2b93b901722a8887bcded0955c18772ec773c9bd553ac759f4ead53c43f7d5255d22f80e480e09ebfa7e9a2738ee74e880aba4c8dd045f348afb268ed31c675c6381f45f3b744838e3b0efda7f1690e0cefaec192bbfc3bdf3ae656d0bf5a8f3915f5e6bb4b74c6f981bd5fcccd463a9d14a91462b80bab86a7f0caec876398fce71b911b33c9cf3bae27f2a0c225b7399a758e2535a812198d1ffa090a8514e8d76d8eb3cd6d590c12e7b735dcf04077f3448dd6a04cd1e726b318bef99a5e84ac2c5a6f11d503331bbd74eadc5f589ebe6829256a9c2824c6d4354981d8fae7a23a24b209502060a38954798f7c053983ea365768cd7c56926944d9136e280ba9c0d408be8b3d21b1debb5f6256e7d761c8734915f672091686e0a61dadf315c1a4a2c8a8e431bed60b748272cc2d454129daa4d744683540cd3bf2693ec0d1e66e33fc66e0fa8c3a33fde87dcfbd7f4937f7b)))
(br 119
(br 87
(br 146
(pk 5 13 0x3d352a6afd3eccd9e4cf150496d589f2732ad52f4f949e72b22daa3f)
(pk 9 28 0xa3ab74d6e1db1f6d21c8eb9a9dfa7fa4dab354389a664873fc5108ee38e1b8968d4fa2673e231a85968afacf357112d1b17140bb95e6b72a7cd88ff0caf9682d6ac7202667b146a0978e8921c8cff169aa0bcfcc94079c4b8245228d7c6d48a9f75aae3b9d5dc4530fa38e82d9538b4fc0958712e56a3503ac4b0da24fa29451282a7b3ebe35c0b0ee30dcf487adeec9f25f05e407354ba7cce92e233fe9de6c3aaa9c5d6b3d871011e78e2d6ac7fc10dc9653bddf04cf79c9b0ea73cb7cb1f07d638e43d7666d92f97b24038e2d122eab1482b95933ce672c7c07739695ade45b71333eeb550396fcec5cdeb623918b43e19f1d398bbc88e469f0ea6f9d38c2b67e02e4745a9cceb983e0f8700e8a8b75b0eaa162d6ac3aef8ccc3cad3af47a3dad922df9c0b8a73c95cc8baa9eb56667fe3914fc56c05cf33963b560fb7c966689b3a5ec17d87223f5b5ee57a3ac54474e2d3fc5b7dec7db225cd49b1fdf101274e243bd2b4579443dd77cc5358fbda1ebec8b99c0e2a43adf566ac6e03e9f03b8b578e12f338fce11f1c3a8a86ea725b9cfc25ee20e4ba5f3e62fbe2d4e90f8277))
(br 164
(pk 8 25 0x7991360e1eb66296c4bda1b9dc22f6c50b1d73529cc7e43e1c079d097b5d6d936cc5c606690ddf265260603c56d0dca9ad9ee74123ba47e92466d1bbad3faed8199298b534837d90d0678c63c537a7576db2822f9316a895115bb5352e36fa0bad76c35ce0c197b5f0f6be69262372bef331ca88081987d11452c7ad4878fd7667a7914ff7e9a5b245063f639ea10640ce3a7d3a8aeb93116be9cc8d076977b24c4684598c9aec79d680e0b2284ad0d8901cfce3927afb27f0f5f6826b1dde645221ffd13450f19b5b2670e1dd324a5a61c190664cad42f319f44959dc2aad1df68ad263b5be1b32964d4bd0427a3f1de65e74f126db5ad586d88324f959d1d27ad16c94f56b5877af9a52f3fd14aef3ea2115b6d6c953)
(br 171
(pk 9 23 0x22bcc989e75f74999a5b229ed14c80869bc3b8c8725880aedb23f49062f898d68dc38ebebb5d45f25bf2aca499cfb512b53f360f3539f3fd763f45a786d8a6a43c348662534944b0e44d3cb4aac3bd144a66f07dd6c3b654e15349e86cc9d632f6352596d3ed94ec119c56abe6a56aba22eb299ee2cc64c7fecbf21ed5f73cc5995a8abaac4f30c88ed2a9ca7f3fd4eeb157e444338acdb040b7e8a94c0e979d0d3d7d80e28a6794e7f4427e62a7881552c31681f8292c391cd1624aeb0e3a9146926e777c16ddb0a928543e3eee6df3d99c1a6d2aa636d683990f0de4c937a03bfc03ed825695afb15759fe15536a1535b669c920b411924c2b805c7d8bc07ad1f60c48e9a91bc0fb203f59d724931b14fd1175357cde936070599cafc59d22b0e62e7771a593eda4b24c544a88fe73)
(pk 8 31 0x1e0817cc945874b8a81dfb0d75abe19e1caee431a7aecc73ba4834fbe31f75a3ef4466d14b1a98753511a35bb79cda15534b81dfb75b454fb98daa661e667456c4b664a68b5ccff398fa4ead97ec8ec5cd61a62b521787553dab75a5e1b26c1f39c6a544ba7ae6fd91cfb0aa1cd2fd6c9ebdcf8ce97058173e471f645a2fd7e5ab758165a0707cf714e70879cd14ff3ed2e9d3dcfb795d493529d4f6536826f23e93645c5929e1f57cb616becc3fe87529ece2885a159d6fd91d5966c0569703d506aba45dbbe453f))))
(br 133
(pk 8 33 0x13e05cfcbafe4babdb43f80e7ca498c8bab28c7dbd1818ad222e73042a1428833c995736a22bed057f4b4580fd7e5e2327d454c14f0e259f113ed040567981c0797493191f0fe65aa2991a15a2ccd82c0e79eb0422a0c1c8bab243ca6825a94b2d1a896dc2d32a2cf2579a5053eff04090ec3bf4d6c75fcce5131fad3ed9460a24a9746633fdc93fb4823a8ae14a67ab734e88062060b4ca322ed41ae9a216edf5144fc2e92f7c8af6d3)
(pk 9 32 0xa2068b0a72c39c5ea0b4ea7d1246395db413da38820c6844d597c1c57c7069dc071483be06c110d45265021eea8e3d2b3d3aa266192c4131e21e09a78f6ce61dfff32246b465f0e304eea61475644a9b500c94ec83a613529f26317d1832b8eda63bed4b05373d8a74f67d8aee36c35ccca4382a2c7b7c25aebd44bd31450e2c8c068f4718e9d51030d7ab4c4a7db4950c712a75a645e2c8edd352a436adbef574a088918bf5f007713796da68b336e7498b486ae9e41f6f819540bd16ea247703357390cde535101e74f655b5ea83caaaf60b450eee207378b43567811f0ea2e1cf95dc5a7903a99f6d31e4d5175d2bbbe24deda2577ecc60db21df1dcada9d31da55f5d9c8a2760346257a15cad7dbd5a62d4e9541420b75544fc8b20eac820d324712908a276bb20d7c7ed3b749))))
(br 166
(br 135
(br 146
(pk 7 25 0x6b91a091c95bd6eafe06de1787547bd44fb79520a9aa99cad4786a0afe8aae97ca99f5ea179ff6229b754efd5fce55444fa95bd504ff039894e5395f98aa8f36d5ca65908cabf4d27d17d04f40df3d79ae53926050c7d6bbe6dd4ace445ea47e3163cea97bd5b2dd34b5ef98af4e7cd5a40afee321a49ea08185)
(pk 9 32 0x7ec45dfe0e9f02f93992e7543a9b611f532be61103ab9eeb8bedd04fd71af9a485eaa51881f2cf9fa751bfa5eae321bec6595cfb7ed4f6fb5a04a7578ae4bd1a7cfb065f4af2a3ed0514fa7a6d86afe926753d5a144a569776ecc21de83feb9fe6b0c14de22a2330622d05a91c347cef91110cabec6baf8f02aaaaef58a7f8be4334a6a5f327f7d25962b9c86e01d1bef5c46cc7dc79eed1960f72c651efb60245ce665a1ef5539a6dd3529897f069fc2bdbdd8f69e59f6237efb8cfa3ec286894ccec3db74c4cdd25bcad765bddb19cded4992cafe841e91eb90eb99fe824734be630c1ccb426f8d2d8855e9f066ba0d6db740c14762bca8af151dea907d44ae223dea7daea3bab432799a4853396be52b539fe4928b74f51f519456795f5a01f2c46c0c7b3ed35110d154fe1b0e2c871e92797aa088a9dafc60323219281915aebe66be5944ff32d18360a488c5516db3f687b8c444af5710a8512adb62577490e3b1c0a571e6d854f54e9592cf9813e81cf33ca7c7df56622e2ad73ce9e413891c34933d066aa78fb49eb90c1db92a7aa5880e3cff7a869ea4a9eaa224f53))
(br 119
(br 159
(pk 8 29 0x7f139c31fe46d9379817945e2894468f2e713033e67229aee7b73ec56062b98b28b9c45e4f93c45c6d7907f45e5c7e7d38894961d5169fef22bbcd5730eabf9e994ff0b25c8e089f35ef42b152dc1e7a22ee445c9cf22c97f139322ad40cf5964fb96f30e474bafe0bb9b6c17853671bb9f280806fa82714b8fe45690d3d30e0f2bb8e545d3ec093fdf5f3d6947b3247d2ebf9de8ba0b8feec9cd0f27edc67712bede4fa39864532cb661b5e7fa5d4626f02b3bd756c8cda9e90f082bef1fddac7c30e48b26581e6be7c9ccb19e7c2c607bc714fe1cbfbfc7e3557cd7938d50566b5fc167b96dbaa2a9879f7125f8d9615460bde92e4f3315faae18ee0a8317bea995f12ae60643cfa05a4c5222309f2e7ec69c9f504798a4b9bd1ce79f11737917193e2f05ece4fd57b)
(br 105
(pk 9 28 0xae9f38a7cb652e4fd7d67a48fc4eb15b865f6af9c4ced7a2d76ae45575184f17939cf80faa3595f4a1193f7cc564efdb5162fb9a6c0cddaeda7c44d6e96bc87cc46bc87bf767bcc234f9e6fb5311a7c3f84e0f27f7c8794c7e3701e59f26ef6fba4f30dda55744e5323cd495d2bae23f3fc8e09de713eca69f2923f3bd0f1106152aead487513cee03f7cde30cf26d8e78b3fc0fbcef9f15ea94cad77b88ae067e23274b06e0653139273526b4e6544f92e0f463f664c4ad9cc9cd2c0c98bec1e6e35f3ee7c84e714fb3ba5cdb3c9141e1fc0cd75911d3990237dc62cad202f3103d35243e69b0fa03f5f32979191c8b1645a593fbee9113ccb3d0f150dd5c7d15e2bf6e715033f720dcaf8002e0e329cd253e8d62fb7eaaa26deb0cab8106e0f7481a97984faf1f58104f810788d5c2316a118c81c2cd91525f03b83c0ee5c08cdf5df5a03ebe6b0bff60392f4a5509dbcfc6b20d7cfb298335e0e6d943c337db020679a2da535e8c87b9cb)
(br 143
(pk 6 23 0x1ccefb21d2f03c8ba5d3e926d90f4d49f5af2289d4f05afebe4fa43d5af40c6fa3e5f82d3e6d80ede70d9c9320249a15712cfb6bc8487aa4038cb5e43caebfec84e6f3905b346a3155)
(br 87
(pk 8 22 0x4fa4c0e6da5d2f3896c03d1c37353ed2f5696ca9598b1141f7fc23cfb2bf48e6ff089b6077e9fe677902d169f1c65c594bd54ffdf22cdbd286db7939e8dbbfc99f44f5b86b275a03cdbc63e72265bc1c1d47524714e45e4c8e0b8a36c0ee20eaaca0bbcde7d5b9feb52ce3553911173fcdb2d8752df0ea675a977afe8f8a707a1461ea36bd5504cc57647ea388f14fc17701eef7fad4b7a091ad360fe13e5e7d6e9925e4d8db0b0ea37a7d9c67071bf946f25a08160f13cce5930e0b470d2bdb7bbc4f3fe7)
(pk 9 27 0x9325994e706c9950a8733fc9325ebc53bf854931a71cb9f628fc92d7bd38dec1a7b1ff0eed6e403eb47fd7f12e2a0b5e3f393dcc4e7223896cd7547aa77b682e71106f755b9a8fcd64b0735fe9e23470102341ae3155de19bd754ac5dc97e77e9b69761d7325a490e2eebe41ea72f9352a15549aca7d93ec70c1dca3fdc526ba8cad6c9fe7237f39ed679f6371b671a78fb456f9ca9e1d490f3e9ec8aa93213c8ba30ea4ca67459e45e6ca28ceaeb5e8c5fd1f2add4f5537a384d4bfd2469bc3f4712effe77e8d92adf3dbbc968a1795d7da5d1dff0efe1affb8d188c809c1e7b574a69326df24c9e7d4637cb26d9bf9cd79cd3c497ed1a9ed61bd6faf9f5566019eec967bbd0664f21577abe9f13af9034645c9f6f24d88c894c4e66fb3640f554f9997e43cf245cdf2b0ff1aaea09f6959647df3a1)))))
(br 143
(br 121
(pk 9 27 0x7d93a5e5481e7d4e65790f186efda3ec6ebf916d5f359e3eeb4405c9da4daf43e9e6b991f790c0f3d391fa2cb1d286edd5706e7d6ebbcfb3549acf2b48d5c57a720a9d6787337d9b30ef47e8b3b8af14827d4bc86167d48cdb5503aed959e54c1381e56a99ead3b40c3223ef11b5119c4d665f31541e46f4e517f60395a8a4397e8bbf66ddf2ba4145d9cf5bb2c70e20445db60a1520ede16664167ab8916e19174515d1cb86f195b8df399eb315d4b80eded782c4099b36f6bd567afe8bba1862ee8a22f04fc7d1fb9d335e82df10fbaa745459c9ecf8ef53adcfa033e9a87723e579bcdb7b6f57e2bc286e3e9f82c3f13a9d55cda6b162e8b5108b2fd31b17189c76439e964878756bcdb3c82d5458b6beb8c678b2c7daf393688c4728736cc44e8bba402d9f6acf5695dfb289b7174ca297e4355c08fa14f03633e016ce2c89cf28ba7e080bda43d7f749e8dc1df5ebb05fa2bd3e704fb6028bacf033b4c86e9f186aa2f9cdb88c6dc13ca2c864cd51e48f868aef05858f)
(br 95
(pk 4 11 0x5bc99f67a42f55d843fbf69986e723b)
(pk 9 36 0x21334ca9e46bb2ba291e4d4d884622c333b51ad5265f649b7b6443cdfa6605c4767d0500b99007f2c78647fc9a9c415ec9267e8b8a28b6c0b30c8f07265bc8fb9aba22efd807c57f95e97aba974647fa84bd9d7e8b23ccf047e6d8776f05f7621aebd74c4159caa29f33a9dba9210f3eaea6451e553bd47ed2c520bb94a917d4e922ee179ec9b265bea9af6606d4d76e0fa0e468b33dfb2e43a2d05c5f71a9ee96a43d7f34c7ddaf449edaa4cc94c47edb40e66c16baa8c5ed95e58fd5379943a818ae6936dfe511a64fb046bdeb3176118b5271e80f04bba7333b1ea091ec80746d635f51eee893458cb94877e94e997288f6839990deadd35bec237a99b56e8324cd40ce556bd21ea62103928d429b1f119d818c316199c7afa19cee495cbf99c282f918c3b77cdfb6ebd55a066b21aa945c36fba7640a4e0bcfd45d088debb4796fb75540f5e5b94e7e3fbc43cf34c40c23e1f9eb76bed3575ea8b415cc591174cc781cf253a0a30588f997edeaaea7d5abe516aa7bf32be618af76d4d3d935932fbb7723c99c41d3af9440e66dd4b8fd55fa3375d4f94d1671378ae8f7dafe699d8fbd92df9443f6b7c4e37)))
(br 151
(pk 8 26 0x8d7f3e7f9c888b27d29c288f678b218474e4f119db6446a755219fefd5fd2622fb265bc53cc9bdb243cf67daffd24f97c0b25047e47388879042a4d62a739ca8ec728c073dab418d297165554ea635e2c82838f015ec0d0c07a09dc530f6169c687169270722aaef60799bf554e2274c94cfd2c7198107d3afe43c8e534229bd5b9b22b905c5fa468e03fec475a72ab79caa878f49c46d26e8510b675e5545b9d2cd92b950a82918327f1553a2c38dff642a96150615796e8fa539f25c54fbaf51194f28b05bf4a67a27ae67f939cf8f50c84547fa38fef)
(br 164
(pk 6 24 0x25d1d2d557fd140ec5cfb411f655ef061177ee9ded516e5491f86d4b29d57a114cb94168b1a60a7c2f0395cfb695bed923ad7a80dcabe12c6dc58aabe8a72a234691921)
(br 159
(pk 9 28 0x5794a6471e0a8a920c6b4f105ca90704dd3b0a9ad1cf98a86edd4c952e549bb0add46aff01b29de928b0323c988be99768f3f14c5fd922887f791e8c596e9aed3bc37271ec57f2b483fef03c374cb4edcef6d4e6d33fcde271db316a55f45db82b5e927b13be6f411f4ae3c0da8b2272b9a455096e3f21b91ec88f9950a83505669ef1adb8f3271d955e885af33adf4c676bf8c6ef78506fef3cd7635d2dd21db40f5b9dc067e0527c1915a86b91bc14884e69662353a71187a47da6778a1515da8d28c3aa73ef0fa1bde694c9deb1f589e93cb11ff81238fcd27af625e432ada3f413fcf5552b36c7d47c454cef3d807d58a532c89c36c7faf1cb484ef69e2398afbc47e0a64237a4e77d3879478a0dd31e4fcaa4f0a2b93e23d5358f0cb5ec5cef8b1dd2f1f9fe434c91876d7b4c068ea71fc534f74372736939b71fe078879a84f9f553fce47fbcc79c2b09fa64146b70fefedb3ebf4a7bd456f4b)
(pk 8 29 0x1174c835d7f7bd4548705494ca37293259110c90aaa7c37df33bf645da699390aa389c57daa787d8301f2ec5d4f13ba45f6bc7dab87da3afe274acfa968cb1923f00d2de9fe395ce0f4c9fedd699f62f8fd24f4280cec1fbe912127fbe3c2b81a33cb7dde01e928dde17bd48eceaa2cbf666530c909dfb5b26bf4c1bca95d39be8672a7e0924926fb67bcf6677a998fd549245a529ffb06258c909fe432386ede3511d7c1476234243b70a669950dce4765fd1939bd030780f2242920ae55ba09f615ef69)))))))
(br 164
(br 121
(br 159
(pk 8 30 0x30e9963858eca6c591dc990f875337552f7ec4abfec5cdd267eb9fb1a2abfec5cd136e5be6e40accbbc0c57fdae6be040f0e0fb86fda3cf9ae23cff598e72226daffb2ccbaa8c8a6b8af2ea242dd6bfec5d9cc39d6a7167f861e7d4d17560afaf8711e2ca6df93367fb6f38fc82fbc3a9fe82e47cca46670158db5b1da2c5944b178227cbe8eeaa6744dd840814988d557e70e5364e07c8efc895f379b5da0b2cc3c59fe97b7817a618186220516f36c5d275c3aed121ddcd3cef3f)
(br 155
(pk 5 19 0x4cb7df303349ea4dcf85e677ed2f455daabd49f22c5f58bed341)
(br 105
(pk 7 29 0x56caf5ccedf47339034bd7fd8ba2c69a04d639e70dc07ab914fc3f821ceba3b4c43caeb9461a41e44399f03c72cd8d6ce299113e2fb5bf5d2c051289b3eda2b15da4cd49c5dc12bcde8b01f871fa3981d6b4f2c43cfa99ee7169f6d3264720f8a82e199d6c7603cfda1d16c5c375747ee741110fd1c8f1c03b64f572cad1d94c1b4de8ce4762fba69955199d32e7f5)
(pk 9 27 0x5b6b1560a4d8bbf657a9ebb7a9c80732eacc9ca3987e190e33adb9c820ca04fd19262987e47c396ccdd03d62b4932a5b7ee658e7d5d8be6af9b75148703d168206693d559f32c29f8723cf9abf67f9bdea8a07b75f334aed54871fa0cc83fd3600e828a43a2b0fe3eeb241eb35da58b9ae4a1b8d779acf564d412b16e9e81e43a29fe1b91bbf1cd72d8b5c77f2c7e7328b035d8d00f474107983c7714473ba09bc618941ccd9fe411874faffcad075cd6060392aaafe3beb22b38077df39a28a5a61c879ae66eaa9edd1d8a8185497bc23afe25413599b99102ef1699d54767f87c565ba991d9b606c5c0feb738be82b6978d7072670efcaffb8633c9b0ed80edb53ce440a301e82e728b59e9fd15692b2a6bd7589fe6b8d2ff81e7f9523b23b75e90e6883739171c724a2349b822397bbc82471023b3388f26d33ccdd50b04aeb5020ef6c072d70c8f9e74bddebfe1db102936a788f5407467eae03d14573e68b138ef0fd6fd8d71d52e8a571d9517cf4448a0e638bc0d2f01c6b9963a33ac99f8f549983be03c6e919c8a86c5739870757d3))))
(br 151
(pk 9 29 0x39c7e03e8c0f9087e8ed2b860e23feda2274f98e158a82a799c82b60ac7e6f1dc4ea21f68fa37ed7fcff2399b1fc9a9e726b32a0a7d8f326c909b2fb3fce58e3f358310933eda2bb17e563fe2c99cff3921289ad057f99e70e1e1c64d65a2393fa33fc2b3e0666c9fc7937ae2891a7d15b3408f985a2a7c4ed9571dbaccb154554da20fb5c873fc760566c838f476eb5720b3649a888e0bb9c55eb412b8b2205f907cce897edcf3f8aede2d70c474e60e67a05d6ac4878fc5a6f491e91eb8eb93336d583e655556cfe299efcc0c63a32707e57f2839aff83e438188e7f6c951324707e739d8e47510071395e8e46f4a022aaabfec5ca2654fe439de1c154f08e84a69956b1770cff37b9ca225c1533c4e8f549966daefd9b2e7072c5b27bba11f568702b9e48acff780ee712ea228c510abe8cfb73818ebbad7338c502efb299f4a20cb37aea79c90f049a41562c561b9ea0b76646b2d156b6fe03aaab817f327e48ec68845444329913828efbf)
(br 161
(pk 7 30 0x6981e221ba09ca25dec70596593222baa0f2a4870720bbec577270fe4cf5a483add9b44fc3778595353c40a4d905d15fa66df9105d5c0dfb553f4893ccd60bb4abbda0e6d1121e79b02f155413611f07035563b365887c4094db8726a78df7fd26cdafcfb6d280ffd964fa238ea499f9074632b5e1c8aeb55d931f9c236f358ba07e0bf6997396eb8da6b4cbbdafa81f51)
(pk 9 29 0x37e4721ec711f02413364396c1fd58f3e5264ca8241d915f7e7f8b7fb11f2dd605a8eb914d71dccf5d824da0e6be3be8e5638ee079304ae67fb75f33e8ec84876d07828d47d21f5d96d321e9360d5b936eb7e581737826d2476229189aaff98743b1772dda087524db0240976db08f143e61d0533be07c4ce5bac2df9aa5d81cb6302e47fd8ae1cd7df07c936aa5b7fae6d321c1e0a839b5ae3a30aa0fa88784cf5b2b6183e2be39fefd81f5db4c3a108af5df4167c13faf54db336bb7a7e4a305ca89b4c417c48ed8105112115a7823472a0a2d116fa29cbab0d031198fb4a2eb0bcfb1f6e34cb6b440daf83ed2a2f1d76cb16847c775b2c2cc72ab3c0f350870b238daf36f602463783f33d6c9366f6fb4afd8752a315ff16bad96a790f7e5c60c0b19bd1518a03c8eea6b00fc391c6a47993ec8a0e2d02f7c1bab4fe57857acda0c6d2ba4c82b3487f0eabae1d960fa89ac7fd75cf3e5685e2051666d5d4cc115f3d4c9bcc79d64d11b9a49fc64197daecdf4cb59bf4f748f330279cc4fa0bef333682fcb5a3ec35a38080e87d5d710e9b9))))
(br 176
(br 135
(pk 6 30 0x6c33fe7353128a62aa74b9a396fad7981a79aeb629cc49f0a29a3e2c8f75dd247c386e6add13ccc4a822ee6d95e42a71d81db8558cde332d9388ed77b517a8b4fb03b7d5d)
(br 173
(pk 7 24 0x817bca233baddaf2b69e29e94ff052d98c7d9f07311dfc66fc98c6192cb42eecd8d7113182b2e6628adcb169e666d2f6b75f30353c15a536956c31112c6e89ecda6dbe42a7fc2bf30af48ec102e5f62b069b2299498f35cf5b47b5debda547a49383d05b247)
(br 174
(pk 7 23 0x24ebb1ce4962749353963ca66bd388bcad73dcacc62ca62332365be6066bd39a9ec54c6fa6b9a296631dd24cdbc664b12cbba3cc65a2585394ec690efb51e7b496b91028bf4b07d57c386fae238feb12c03db316bc15d6d5815e9a868279535e512dec241e47)
(br 159
(br 146
(pk 7 23 0x14d5efd21c4f0dce434d5fb19b0a7f80e090cc647493d1101532673194c1613dd64305abc1454b12dca0f15f5c0a92a09fe090dce4db6bcde6399e6a2bd4c145dc4f0fe8f460fbaf33cefc0b8ee82e98ab4ce77ebd257fd1e7a4329d4a663419f)
(br 104
(pk 6 20 0x8ac9733cd70f826561d48b9a99c663e164966a0905d7a0b91f2fe33d7e05d2926bd7e53b78967653)
(br 178
(br 134
(pk 4 7 0x157d1f52d817333d4921)
(br 118
(pk 4 7 0x2fdede1d4e6a8293f9)
(br 62
(pk 6 18 0x1de7a518e1d7ea763c57cc4abfe821ea3d15a83e72f98966791d73688d5b45f92915b5f308c505ea5b64356dc0b65f312a1150d)
(br 48
(pk 6 16 0x9890e9627b744a605b6258502e3fbc99e6a7a725dc99f6e0f9de0b432ee48879a2db4314caff8ba45cfcb533698b027e5f41f0eb8721)
(pk 9 31 0x66cb7077a59ea9f0245e648665831302d4cdb3a8c4d16db0f33d05c0f9f58795a48cf275344d7cb3d352bc3702e1d400bbbcfa5bb6dfb9929d41f157cc8569b219764099b495f8a72ffbd87133d7fda21f2fff67f90e68a381f82923593ae0ac41d135c3e61cd107edccdafc5fa3896873441f31f0292ce07d4ea3f833b1c87ef33d703e54e484d129d70e2037335e9251890e05cce5ba9d40fa6436c82f776e7790236fd4876ccbd7b644b1fc257fa7310573149d799e1025563e10c4b1fb7a3129d4f34817002ed795dc166717f33c68e05c5fccf267b38862cefb81498a081d109e167a6aa707caee9214d130e439f4a9e8332590e43ee733ccd87f03d0c4e4f75c77a5e590c4d7153bd9643d5d042bf399e6bd3e65243d25aedeb90cccd7b91ca1e57779b3be9e862936e77b0e92d43dd141539b6577490a3e92ccd84bd712ab4ccf4e47dc3ccf2187d4bcb7e89e68bbc8ade6c8795dccd4f431b7187ef6a059b6152469b12dae7acb03e14ef438805c1fb981fbb66a404056388783de7a07d0d9692b1f12bc3be66bf799a3c77eba5963e0f8979632f5d2b1ff21ef997c66734f1f59672d7bd08c7c2887a730ed49d499bb7498bf9)))))
(pk 8 23 0x4134917bc25a7493d6d0d428d7078955d04d7176555c8692933dc71275e7315e9c5395631d9ca84433d6b83e829629c474b63b5d07ad76634cf350952668a5abc605d815783e8ccfbc2c2ee6db1c962737e55e6adbde92a67fa9e03e7b622fae5334ba4aece484142db0c536a30d5f0ba97263fb5fb3fc7e3be587e6677824ce7f9ed7c07ff23bf0f6e0b7a935f95e6f44ef25854e631f0e77a587f46cb35c4b6d497290d966b87dbba261cee0905210784b257299a648742b23f041fc8f99d8135cae82fafa203e515d08f347c36e05e15961a626a5bac7d241272a4b0130cef0a6043e052a356d3ccef8732cff05048aebe28967677bf24f5b))))
(br 175
(pk 6 33 0x29b467d5ba8c527547bd48b83ee516446de435cded839943ee5b189efc88d4ccdbac4aa7828695e47339ec169f)
(br 163
(pk 9 34 0x13e991f9ed825d6868be9f27f8a81f5c86f980e7e63055717e0da57ec4ba04e5058f35c8a4e88d7573d479a4d72c1b4e133f44fafd8259634cad2c7ef99ac376e819e998968c4b7ef1cd72a3383e2d05b5d9b4790888ecd54e207693e0f8fd83fb5246b337301590e7fa319ad9947e6f3699c1f5c1422fae95a10d5a3ae6750274a033795455fccd86aaea7f59ac9fc68f599156d39519b50e0a222fa48fe3c073b119a22bd66bed3dc708cab18d4692a72667a23d73e71420768cd9ba7af816119a85b39056729ff332665632f94811ae8efe6b9642599d424071772d0cf1f1422cd9afd64accdfe2fc8bf93362067c2d6bd3d254c99efd9a9fe1a1192bd799e54ce72d7829ae9623d2de83206fcb1ea67592c8cee3ae18815854d4bb805afe8c40a2bf2d792c43c6ccf336672d2194e995fccc0ca9478bec6923e917b1e63518edfae0e6b3187febb75246828eca60d2a65a59af23339f0fcb7f91bccc1aa6422ad701d32d11131ab82969313e64a04a5909ea4bf20ace5396fad1e26215ec1f85fa3e8ccc1d4f102633dbf29f478590b2b27)
(pk 7 24 0x5b467d2999b1cb960e5f994ae77f59e997142547218eb5b232645d3fd5c3a94ccdb68b4db329ad4fd73f13c7ad723a70570ff589e077e5fb5390c8e75b1b02a79a4af3fc8f1ccb8f0d339ec169f)))))))
(br 178
(br 159
(br 118
(pk 6 24 0x30e61cfbcfae3fef36fd30fb4f54f539ba2a8f6df6c7b66ff27b68c205c1270ec4fd53da84f79067ce77fe67302e2d0c44e3b9a57353cc0cbdd6ad21c4a48f3048f23cb2c59d31)
(pk 9 34 0x357e1d4db60482cfde920fa345894845414816ac46e4867fccf264ee12973133dca2ec70541753d1998c6552faf88c9c0b21a5ff31f08745ccecd89272160f97e6df0c8233ebbd8c64321157ed152f6056e7fc4825fc9ed6263215b92dfb3868afd53b17b989cbf3fc0b66d16d59619fb2df4433a8755f909a89cf67b61697a24148e0fa498c7e645dc38bf61cceb15b8db2ff864327855de10e8d173188e641f30ef67e628c796253368b3fdd6de09e9caf605db0cae06979f4555f0aed2112d96d41ca2e8a2513f0fae258512f27759b6af95e31dcc45f2c61f5cc312b7a487e70e97c5b712d1c9792e2cfc98c4b3570d6e6bb93587148415244b257f8ce22ff930f81330b0ae46d861d58113f0e0b6bc3486f9b751e0d251876f7582d2b6bc14c3dba189871d52f4799c37b96eb5e8f0545a2e0599f61a59aebb3f2de37b586b521d52f6d2320adaf589331e35f0fd612852a61e4e88871a496672198c151717524fdbfd1ef60f3bc17bdbc8f64731e0a4b687f6fc758abda6227a49fea7999cb5efdeb91e12ff2f6dd239ceacef4312c9c841fdbc8fb7e7))
(br 175
(pk 6 25 0x44bdcb81a5b685ae42f073c98d1e21d08288daabadf8ad074b89eae99b3ca66dc7b650d75d0f218274b6ffe7ceb99fe2679daf8e7a2311a0baba931e7b349eab54d2f)
(br 163
(br 121
(pk 8 23 0x26447cb19b73a25495e2d58b49a8d3b4d10673902d58d6355a6d739aac62c69037a0555c34cedbf95bb2ce3d79bc73abbac348cce7b6d93240915b4b75c37b6bf28add653a99b131696ae8130f962307263764e224de4e06d175ef8f4936ddcb7382d937ae3d8945a460731ab8afd20acac1f45039f5c316adcbf65b5647c388e5e5023d8955db55e2b8b7c38b42d461bae0ae730e8e56c9d5166b3db915f7cee50213cf7624745b69b5f54c65916777a65a39a253df08ba9ed1add80cd6e4a3173a25f93d4ac876ebe6eb22ef71e18d1b6b5c4f3ccfa8b6e9c818f40db63dceb72bb3)
(pk 8 28 0x14c94ff33395686eda17f5f06693d835f4aec71ce6b35ecac3daa7c79c86e274c9164a6f04a371dab1b5ca9ed2538940dec6f3e8df81eb2a18c1b1cf65333129e9f51caf94c474e8b23894fa7f9a72ccb922bf96d5a9da27f90e4763999a6dc8a5fb336dd366bd09af25151027a75d3aff86bd0d7ca6d15ff45cb9bad9616115f5bd88d1d16759a4f6ae75eac42662bbdf388ebb2673a1c892ba64f6438a818d39cf6ff39f1c57390936ae40e2a48e72ccc8bbe332704d94cffda2e67ef68aaba539304da2d4e7a253d99d8e7f88c6cbf5c250d3fd5a1b9aa2dab639522fa4819e85))
(pk 8 24 0x3013dc5efd5aafb747bd584b3f4ab7e537e52f164a29d3c47bb13a6429a3b337ee56e29c92495c96279bdf939234caddded46f42151af79af4b29b64e768d580a48d0971c86569de7d95a8d98675a8b6ce1c4cbeb912cc31dc727ded19fec35fb456a3665a674acfa1ce052c4677988ce35674f00d15a563eeed352a7e886a95a59c8cf5f6bc4b204ad6643d8e92ae01dd625c08753cd8e896ad2b2edfe49c33cc84acd4c1681cbf13d876ca36ac3a99d277c4611a1cb44a16c5bf4ff29ffb60add6de6d31d5dd6d78b0d26ce5a206d5998fe10e96b11690f156acd5a624bb7ac460ad5f6b37b65f92d7ed25a82b956b32258d03aabb38cc940c66a6f63f6dbde8b574ff63acf6ace4db3eedc2d37bbdaf12a1d7e7))))
(br 174
(pk 9 31 0x1dc79ae5efd91b0e2d13d3f95e6697a60a25b7a4b95327ffa8a78da16978f3304b0e0c590549a2cff39e712da44b0323a25ec86233323b6524cacb3fc2f39def5c4b2a01f4eba19f9ce71d154e7a2c4dd1e60c271b8f75d06f4f23d0ba2f294f3249a3905f680e5623d7952bcd27b299ada57386f164713be654ba45f2bc8f3864f09ed533d141f03a6279a644e57f2b68b4d21221f9647912b5160961c0daf726f356f48f661945532693e8b5b5cf874bc0eae81bf6417033d2b90e69575731e9022a8a8c9fc688d9f5c1aeb658535f1c95869d8dbba3e833d34b5d4f73bac343ee5ab85a618576bd31ac9ccb53f5e169f44e8a8c58e5a24cdb5ec76ac0e58fb8dce27b4caecc61d5a8b1ff333182f2dceeb4518627b561a69032369b930e38e4cb22d6bd8e72223b35e4e236311d5dab204574489e6714c19a4194c8d2c481198ffa7f0dba9eb1cd7a3857965b461b4da2070ef76df424279ebe6eb34a64d3a71391daef67581dbc5f9c3473389da6e711e658ed5854b0788f574ff61c4f5188ef9c82a6e1a4c8ed763a9d32da8a7bbf)
(pk 6 19 0xfccee1b0efd604ff08c257f8887f4599496a2fd759e75c7387d76e81afedf89ccefd35386126bf798f9c09095198dba43bf41f3cb948e67356fca9049e236bd3897a633f5))))))))
(br 166
(br 135
(br 146
(pk 7 17 0x3d554c6c3ac5bd246f70c8b9e7d35f68e791fc246f50a056bcfa54118855f5cf5fccdd3c7cc2bb4971b9e2339e44869a4747aa851513cff843c90579c2b5db5aee6d7d52833c67e7235314d24c666aae3e46479f)
(br 118
(pk 7 20 0x55bb95861be977c6b4ead92567d5598a3ccd85c6635a119e2975dc46713efa9266c442467147c5fd1a65258baec19ee24222d2847c72b0c294e334d819251f3779b152c66238cac9fc2ad1c50876cc95be88a2b11590a3898d8bc580aeccc4485ea57e1f822a55fccea04b198f0c43ae5d953770b8c66bf0cfe7)
(br 181
(pk 8 38 0xabaf991fdea0731a3d4e6544a09a8872c42547619d57a8ff09af749ae56ed051531d7cafc923cec43859c992ef2c14c6e313cfab11561331a0a05f2c768f42c2662f60acd781d55244f1d9f51f3247cfe6327f7efb6f447cc2f76a3143147cb0f21dc32fcaa14cdb8dc5af22e0b31cc932590e332766172da38b0c219947b6c13093c82ee95386b6e95623d927d132c20a2f1da3db5ea47b7267db11e415b4ada63492389edd3eb3c4dd4d76149998186ec87ab6470286cfa3dea639a27e65128658a3c5956869098cb6938b00f6e6dc26bdf4e2f522ca9af8f364ec65b88cf6e8424b3dbcf85415853f75462ac5fc786aec84ae7121926fa447116cb2dd1f98d756eef562e67186dc54c6228965f1)
(br 209
(pk 8 25 0xf52ec0d16c2deb1f782c38dffa658d0db822f0c7e2f46a694fe8174c87623326ffd34a9ded87f0ff2cd5121a8bd014f8af4cb0b0e9f2170bd62d01502ed93d47d98f8ae427a1af5c71bcaf6c330cca3e41693032674afd4fa3e69e282ff04332bf30adac494178424aff35114cb38639fcca2dd3665cd78a7c34ff33eb962548b1f9ad1c2a427a7b97db457b5135af9b71f30987f37c63b0bf5f0aeb867ad891f42c57c5847f17d7984c24648931e662a420c35a65050a69eab647d24fa5fac5b2ba9b796658875e47c961c176e8c2b7d7098488ca54478e115b833d45db3c067e1a0d93386667d5ff25386b70d338a8882c5e196a537aee0b5ed760ac85d8733b4058e61d19fe4731cd71656db8076b3f05987068432e58942ea38fe7)
(pk 9 24 0x7880e66578ba8566b856e185c2f49d50f6e893e9138170b24a2dbc54a21f5c8f225bb38215ff6d8609f85b59e6b6105719ec147b8f894cab147c8b1d94a7d6b8a9062416c3b747ee2459a5c28e3dbd92389ec3b1d3e6571f5881c2cafc45f0ba18652c9b61fcaf4faa89e47ce2529ac33fc0f34212fa3c439665fa8d6696fb49b75616b9760e2bd0d85c228e719f4e2c2763619d9523d0457cd47c2948b2dfe5bbc4ab2188b690ba414575e8c5295c5914accd799db977ae2b88ba40e1a671e3e951263cec06355b0d7ab5e8f6bb867998ecfa179c46651189443e5995ba32d5670ca9f2536dedbfc259a4730a19bae7d89aecc5f9191f8f17e465465a11532f09f884a5389f486463f5780a61f84555e7b814be428cb3e3cc77f994477fc53a39a1a3f54a86442eee382663b2b82b777b6aa57e587785b4ca052bc961c8f432c51c659a7f884fcc3bb6e550ff5cc388b511e5b4aaf98ec381f68d6680f84da6ac2ff11f743fea929963446556c7f88d087fae9a250d9399)))))
(br 143
(br 165
(pk 8 29 0x4c96427865670adee6f4b985d4a7aa1589e7f99d3297d31af3c6617a5e2708de891675cc21624da95daf6e2ffae42637baa85e4605fa5995bbd47f068d75cc66b6eb68943fa1cd70d66508d58deabb69ba4adcbe430946baef72b882ed59c9b6942f62e5f9ad26e3e0b6026a6302f52b3867aa9af2c9736f30dba12b8eee358a4d838af8fd086f1e03b5ef6d55769321db48c342f5b8290cae8f062136e114ad4ce92066b8cf71a9866f70390eb1d732addb25b4985e636e89415eafa355b94dea760581868856175e0bd2f127cda84bae02b36b95f8c6bda435b9f477491d94c0e0370c465f6c95232eb895751d82eec1653b6ba90c2976ced3e5370d6f1e2379b108bce51a6bf683faa8b3324f97e4c650d2941657867a653e2a5a8be5303e1ef)
(br 171
(pk 8 29 0x210b6bad69df7f0dcaf36b5037291f7b9ad6e0e6d90a2ae66b779575aa716187f219eaed8eec05e2bfecb8c42cd241fc28152cbfd8899af9eb689e66ba9f5ca47d62d32acd61b8281fc29eaecb6f7602b74b029ac19c6064267afaf086ed5c76538f3d937b016d033c5e765f2b60647dcab171b5e0abb67d5d45fd9d76c71379dbc4cc0cb6d716190c45dac8b7539e1407f5ef17f0a771f4d67c371a1a8f42a62e5e307cb011a9ff17dd205e7b5dc17dfc65618ffecdd927866c9619e6d79b2b7664d03ed08ace0eb72bad29f4ac3b68e62c374a76d0814f5560952dbb9e6fd50c0b25b59246b5f59ee9449eafe07349150c5f359e61b62217ab4d76c0560749f710b6838f1e695b6aecdb6206ba80d7ef71da4b8cb166728cf75719c7c4d77d53)
(br 125
(pk 8 23 0xbc341f2f568080f162525acf29bf52c152d1f8f671b50f3dbbae60d6523f866d570ecd51642efd59f265ba2b312cc9cf7a2b9231bfe8b6eefd22c3e5a02f6f8f814977ea2a1d90d98b4510b2c791fba47929995db48f6dbd52fe2c26ca7c4a2ee657acd115b6095d67bf5bac24b4d03ad8168a994300e5dc1db390c5f059bcaf831757519e65bbae64b10bb294c0b9b1ee1a4d5e455d5fe2de3ca6573371a48edcf499eb08297e0b6b)
(pk 9 35 0x13b62c81c4fc54b81c376808bcaed5b465f6c4a6df55747e459a8b3944209b23f076425896f42d88cea67afb857d9b3c8a86663d2991f13ded84f5f82998edc6d91a20b3838f0cfb4a05f4abfb58856cf51fb780fae338fc7f1ae9d844b0d1040ed7b9e710bf6a9dc62cb387d2eb146c989614da27b319ca69325107682d895b34211a2169328be73c16289469ae8d5cf0dc4a92b9abb67c78ae85348ce86dc1dafd0cda4b03a29aad904d2420ae35fd24766573c4a8f5bb5967fb84232b31d8d2c628bb9fe9a4b3590c67d26f7be110c96ae0ba4bb36359772bd1e3bdaba839add67a9d84a689d562bfa29fcc84b6bf6b096cf5666d9719b78ce6d535fd1774c3241a760dba8dfee5730a65c6970a17e7a798299ba6eea35f57ba11af3cd80b8dee777495cde3b1ff4973c14858c33a6429a9c4d233abacf37a4bdc347a84d71e788de84c6f5d9d3))))
(br 151
(br 141
(pk 7 27 0x8923a686e4358932cab9857e855e9122a3415ef21ab814ce0c3b3de971a65e2937a867bbd3173d24a05a59bb74d24dc69b60d3b030b26c44ac446f428ffb9c2b37033cd24e21abb9f39c503371774fbcda620a43ef7b61a0684433d15d2dace50d5311a6e272382b9eba14ca90d340ce2fd0edbc8cd639caf0c5342414f91bd01faaba1bb210e644369f7)
(pk 9 31 0x47ce2f6daf27c57fbdaec29a43405d76d8fba216315df473d0ebd1c4ba3f88660a8f623a5dec5d7ed7818bdb53b5c4e068b4994d2c4311dfe2aa394a9fd5b85ee7ea59edbc35d1e2c47d2aa8c6caf167185feb64b8859414766f2190e054b82aebd442298ff6ca136dc67d1a2af5e3b5d4c214b9f792d62214fcc86bf675dca61a424563b2591f71ac5986b8d8921d734f8291f77a2d248ebf269ff02f1be2366b4619a43763bdd266758b8f92c61c050aea1a3b78fa8f4e3070feb603b0ab8975d462657c96c0dead78ff83708fbb2e90f7a428eca62b71c14b6845b056917343de8cca3f2a74ddfd0170bf3e55f39b2a70aec970fec3a34986785fc9deebb074499ec443b223064ba1d3e0dc735e5d8d2a1678d2433bf853a4e78fd4a0633b16c9ec42141fe19917c77495da4c379b97f333db1702f3d7630dee9cc0d26ae58b5d4c1bca02c6be92e6ee7fbd4550ac27656c96f0b1d35bc42bb5fca66f3e9d8630d1fd348aca67d1d9c32a3fe7b156fe14939919c5aba5b4b2b4630a227582e84161b9f46696613b298cf5d3e35b0a66a9af21f5029517cd95683efe7))
(br 133
(pk 7 26 0x7b66cdda4db5c6ba9b6f12bdc4cc07d78d9d7e573c996f051afafb70681bd9de5da12a8c7e2361d24452fa610b691c46457f3311d189b61157a5cca3323d747e239a0d7519f4c83323f8d5ee27155747e921fd548ef4114634eed0bdc46a960222cc9955d0dc7ec76ec98d3d71fcaacc677a08a3338ff4a119137b4a8e5782b6da91b3b50c4266d669)
(br 119
(pk 9 29 0x22dc6179b6973683aa9ea8c47eed49613cc713f0fc88b27ae325c6adc6f4b993a41adf6225d86653e4f8dd784078f9b434ff662fc7e22d7a4b8ca51ff06cc80e976727f68a55be72a8ab879c3a96986a285ed7ec80be739cde421781f4a1a5302ce1f9c85f09ea08567c47717e93e4fed3be2e293f5d9a4ca5c542ff13648213cba17aade2e1f2b4ce502b21d8baea9913c276f3bcde8f99ce29cc669945915bbd35f4ef70d4c47eba1399e1c1c13e129bd01b94d4a7c6378ab7d2a4774823fc313b94ce0e03beac5d2f100f126778cb9e8aebc1537aba652e0669b89325b71c98bf7b1bc71fc5cde4569f20ed770378ed2222e5d8bd5d4ac17498e1c1c17f7a69b0e5c95d7498a2f5a38ceb0c4c6b4a97ff700af5e9f23a1137d7b9e19ec3b8c7fde2d90333b7364464a3)
(br 145
(pk 4 9 0xcf215888a4b6b95ee4333)
(br 95
(pk 4 10 0x1b51e8c15cf2111bd3530fb963761193)
(br 115
(br 175
(pk 8 21 0x1732beea3dcbb8d251ccdb7a85dddf168c8967264afb110f1f3d4ff82f3188f884e0d17d529930f4b6bcad2266531ea1da0508e76d0b8f8ff9c5cb3e22b4f90d946697728eca6c567a23ba8695d55247e43d90b2e314fe66bfc52467ee11e3e7cd085dc2807993fd315c8414277cdc6cd54672ed96d7a9c7d22292b61f97e10f48ee92070dfd2f6798cfcf0841d4b3725813a8845e2fc695d2b496c98c44f77b1322f0b7f3dcaa156e3b3df5e214495daf0ffdfc88697f4b2733d50ba56e3b30bd517e359a2b1128cf5d33dd5eaa2bc6889a67e2bdb58cced46a44a967c0574999ffbb62becc6712b653e7)
(pk 8 23 0xda474cbd514ca19a48ec44874ab14609d9ab4b6423b09d9956425be91d99c7f3296f2419374ca2842345bf5470174d1b74a571d838e7432bbc435a67f8228db628ae3b6bca93b8e6c1d2c17e572da4daa99de2714ccdf4bcf0ae8cad2b8d73cf62e6068c96035715f34e35b3290f3a3438b2fd46242f12d9b6ef4d21738a64cad603d924e9dfcbfe258ab9e0aae7e2fcb166a60308add195a4366035b5028a675d4b9cc8874c7e7f9948fee1bc15ece2f713d24e32bdbb647b2ad44da041aab15e837b31ad25af2beb4ae4b0ae14f654b13cca69219e5b0bc8ef173c89af2b88a12dc8e929ff72b47acdb56257558cf65182aae549ad3e238a662a45e6991d25564fed6e98d54cb32332d9eb6b6555ba63113da2e69fe3ffd))
(pk 7 23 0x1ace66151526f75d9e68f3d81ce9da06dd99a99e27647951ce861fc0e577b8a8e6c170e7a96b410cf0af1d888e4e6a7b2153fe1ac33e3db4ded7afe9586e55bdd267987fd9d6896d7ad97f050cf2bb6a7c90c8856dcd7c921)))))))))
(br 173
(pk 7 37 0x6b91b2cd524d62789643b8734ca5a259501c9c12f73f31641dddf349319af17aa8421a4b1e169aea7ca0a4d7d4dcd46bd1e589a5b6f3e2692aa9af1da641659fe414b6951e17cc84af6236fe70965313db2ddda6991d8890a6a3d8fce86f135f7cd27aa745)
(br 164
(br 151
(br 141
(pk 7 20 0x57cf40a55c61ef79d856b437032be6fdf814deddccb3203559de3793824761bb7e060fe021d9de0f9432605a4c0fdc46f98182deebfab84f622731bc24a8b0c3aafeb3dcf6ff44779e82da2097ba5679b9ef5422fa0ac5ac729558918d09cafa642a59c62cc9)
(br 99
(pk 8 23 0xefe6a6e3049f44e6f05689c784fc9518661f11e2df3212cde97eb9a0337a6bd5f34ff0c2d7cdbbbd4ca9a29ae7d62a3b57f4a30cc8ad88b9f5b860bcb14e672d44a090a5dea7fb77499ad3e3bc718ecea05d3f8195631d9cc34d1f6ebae4e6eb7a9fe9713af94f973ce9d55f34b5ae33475c0d8764092980d2c6be39399454ab9ae841429c4e1126a61629be796299c60dac1693b78ef9c37f58b5b2e1bf2996895d3757c127a7d71882f62548b269fc7d2f91214eb3b0245a9a55b65a2b107bf)
(pk 9 30 0x2589b75efabd62d44b4a272ad840702eef39bade8b02b0e5ac4576170cfa2705d93671cc3ee06bb0ec75cddda712fd40a8c42f42ec6fabee469a85ea6971a49f4762d6ca2cf77e37b75dec76cb8d76a72349030525e880592e5dc1c07656ea28fcc3ea0684890a73cd0ee076ee9334f78ffa569f02615bcdbf416e939b3d4255f5aec0b249afac73bdd74e2e7bf4523719e692210911e3a4ca70644857aaedfb8d2f7ec9ce975a12bbf89da2a704aed8ef9b9d098fee1db589f476064b1eb0eca99ce4cdfde22c9eb8cbae13c5bdee7381931d92709f1ca67d58eb935ce89602e199d620b2acdebb3e6a7426ceb9b33f937061a515c61b9ea357d2e22eccd4ce38f9dd5ced12eae79a7187c8abd92be7e5dc49f46768a6d895b8442b1f72c5ee5583268539dd6d93bdf95)))
(br 143
(pk 9 41 0xd51974ee65c7c6abf4bae657695edbf516d1231619f3dfa5665788d79c6777bc525ca0cbfd8816d673a67dcdfed6fc785d82d1a1a71088665be65739e67daa6fd6cf768bbdbf23eeabb692e3e7d6f17f7bb38eccab16fbc5cea69a229b5187732b3e3c0b35ee7d2996d4e962263f4c5da319db576d8773d269ad95883995e24bd715bbf78b4db29a1adb849ae3e20a126bc4de936facf7ceb4d6096125b1881d570d121763c474e35be94c767e20c7a2a696c973e0dcef12efe6b1ef706d6b452b588af5b35897f337a686d9749aaf29d51de3555f34ae9c5b1ae6a9c767e23e0ef91fe222c7fe8df82ca9f7a45055fd268f779ac0a344b9a7d035d94dae6f6d53b9f742692e0885bc6bb25b3e86884287f335ac38659a9335d6c96f76f9bea81af7bc7a761d9bc650b25b0f1ed2bc5bbd6458151be63b36e12111e94467e68f588f9db26110b6a4b4476b13583e7d0547bf0377876da82fd75acf7b9a9097604a5bc5bc8aebdfa4b9f1e37fc32982b08df5)
(br 135
(br 187
(pk 7 29 0x548aaadf78b1dceb3f5d3175b6a4dea060a6b6111997b6536ca24de82927d16e62d1718ba6b49b7dceeb38fd5b41eaba3d70515386b470c55f31ff68b8eecabae0a6b49a240db585e285ceb9f30e35ba8b)
(pk 9 34 0x82c20bf141a654091d0c40ebaafee7379add787adc2e52bc5c32382aa541bb0af1a48a56b215cbb0985d73f515e220fb0dfc56e3d3806317148b1c3605d2f76c27887d4ab65da491f0b0c722a5680a4dc31f92f839242c232ef116fd4751ef732e6a503a9eea007bbc72b122482d4b0c40488f18305bea5dc57e40e3b9adc6977a9415fd3292da0a2fb5d8527cf1056c92de8903a4d4ef1eb4614c1de9333e4cbacd7baf99142cc7d0be73fee56c13eb68b7ae2268e394c5483ce0a652abde2daa7c730bb7bad18141937f53ae5ea847d6c42f7739f5eaeb3582953b29dee06df262f75b2ec0c2a238ef54608e3b75b2bf9575c0e4c06da2aa741b3c936b2ab5dba5281c5aa7e78b6f49916c52a82f5905d6dd8910852a3c703e71a0255bc5c32390fbb75eada534482a9d16e63dd15edbd5f30bd3f829150956d41359ebacec6fc27e45411a2ac1759ac8e274910c5110186875449ebdcd4d6997cf863f05e23ce41449d955bc9fda11f0c37d5cf8f))
(pk 9 36 0x18d5db4934a3856116133be6a54c90b1896cde3b6c9a83b46f44b3d4cb64af695d75a37d4cf4d58c47726d76213ed6b443fcd2adc62c9ea488c8c7c8744895cd5371f16e4d8ab2da58a6164d05912b532559e6e3e46de5d92f975c4b0fcbb47aedadf359bdf31d9a69e08bf3085d5cf3fd742da6b05364baa16134badb52316882ad86a7c465dc9a5b4b1d9ae469369253063eb0918234acbf3aa0fc9395e96427b045bd97e9574a68aea3f6cb8fadf31d8ae0cd24735b6814869fbd2610b9e6a0a11c252c11182c7ee3e710c48af4ef9b863b2d91d26d3f70a696db8704ed9eb2a6beebc407cf5b2421a2da685d4d2ada93ae25868300cb6967a3f80e1fc0fbc075a94ac3fc99764b3b12eea8cdfaa6b8765dad8960d1aab4a03d911e31822bee807476fbc4fc6b91056eaafbc514c451516d9051f96c33d24855a11bc489088eab9e0a3f6c86e116dabe66e9d836efd417741990fe5591c553e7fa2bc51611212176eabe4749b6831b66a4cd554232a7d49411dada7cd6ae7bb495a35b245869ad54a56fb77695b27d351d94de22adabaa7d2edd3fdcf34a6d3bbcf71c3b052111158f))))
(br 95
(pk 2 1 0x11e7b)
(br 161
(br 174
(pk 7 30 0x30b90ecea6f6b956578935be67d351d2cd0b88e9dcf35d2c6f6324bd3ad6c5b7f8ee0b755455c30a546d1336d93cb9e093d4c9af052e471d9ab69ff8e1d81854782b858fea618a169f5d6d7893157ee9752bac89fe821396f5cca278450429e89fc1e1387ea0345da639e9d926daa637c7efc1792fce0363298edbaf53d74a46a714facebaa8fcb)
(br 185
(pk 6 29 0x6cefda266db2d781d0412f1779ee391b2ded89e77db9a8b7df9d84ade6391a38b7b4df9bdde17fa847b737e1318f38b716ab868936499da936132b9d127969cd)
(br 80
(pk 0 0 0x0)
(br 151
(pk 7 25 0x613ad1dce6f7883e932ba2b6473d0b01336892e656c57c753bbca609024af8c5ae37e1aae18d7c18912f2c0a3b031036bfbc127d5d498f90b8ab61a258e4b0394d97d68ae76bcd37fea43)
(pk 9 33 0x16e5b6d6ca69d6146ddf9bcbfccacf2594f2cd7222bf96dff3896dfb591e6b2bf188fdf73b824761cb9893b3f7e66e7578a6e5cf9c4f5b94d5f1dbbcd52e474d37fb4222f0ab5b671c6a13549ae77891c196e55dfa817b9afd40882adcf55e3d4256954a5bab3169bf11890af6fda37e5887fc96e2f1be64abe29b05a6b161dfa47c236b64cdbac3997092d6e4747bacfa7aa7430f6de1bb4a7d759abdd96556fc0ede09b631579a8b42ec49eea90ad976fc27ecc837efeab3658b6cb63173d08c5dbc246bea61fcc10500c8b2c152ca641039a80782df94a0fb7828d56c0fe59852d3201e096db904536b82fc27ada6baa2d44a4c8fde3b70c294fa3bdf94f1cf737ac484156e79bbdcec24b14aae2d69b86893d6b95175aa930f75f64442bbdb5f84558f345bab58e4b578a9ac44136f51acd278b7df95cf487698b42f7e8894d35c3448ac79ae9a6f2594c6f27151da24f733c770da23f6dcde04e3b44764263951683a7461fa52efde54e5d72ccad92172666b18c5)))))
(br 91
(pk 0 0 0x0)
(br 181
(pk 3 3 0x16d345d6d)
(br 186
(pk 2 1 0x20efa3)
(br 141
(pk 8 31 0x1c1095019a21a554c943283e5cf80d5d24890a4ffb89cd4590ba0a429a2a65b71118cec1a47a51949a420a4a47c5a2cadc7603c1eb32f6997be415bb796e25037581c4ff7a988a6fa9ea867abd8b1532277d313d8120d733e6532a799f6e90dcf7ba6a488a9453fc9349daf5537c55351f08a6b9e43f5224b20ba2d32ae62aaa9a45bc822fac44e09664f850b9cae7da0274f0c0a4a98bd535cf13b5e6f42053b0167d62422fa690cdf6fbf0163baa06e1a24af217175161790d35ee2253155ed377f7f00e658e886cfb7d4c4ebf888b2b76d1d829ec8697cefd)
(br 165
(br 176
(pk 9 33 0x12e9366dbacbb675ba357d8c4163df7f24cd89e7927d1cff21df33188dbf9637fea0b0bac7059f336279e4ff23b6c998ef5336f998c873ca5cff23b6b0a17118d11f78167f8a5972ec55b6dd8e47016533ecff58bc35b307f4666d8c74a4b8cf7e77cf85ec70713ecdd6072ba48a95eca32def3e659907f2640c557f238b2790fe5d329fe0335164ff63177b2c1665eb37b4bae2b8ba65695bf7b12eeb467d3ac2d2cd79af30ebe889cfa8625730b5dcf1644fd22bcb6eb32b535d09733d85e2737efc21c2126b9112da257fbc1237bd908d1f54c33ef5fdbf3b0196d7f0d55e5c769b824df7615f092cee6105ed47642537b632cc9846828afdebbf980b9737919776e2e8ce6446a796378077652a15a3298174649f32672d7325828eceb32819ed7337db9bf23ee6137b2d8c478f044721761cc6d1109394c376fcfa9f7e42f05fd63194fdcdf951bd2c0b37fc2462b8c4c26f1a1db0b40482b32b0ec62bfe53490615c717f29e13fd248f5c558ec542b8e2781cca9332610581f2c14075fdf35699aecbfc96bc7603aff9649df9d6962ac75b25)
(br 180
(pk 8 29 0x57885c42b5fc677fd85db454b1885c95bbbdc15b8f6d82b82b74921a6bddc336dba66a561df9351de13fcd7eb3db69aa495e1bbddbbc136df9759f5763bd2e0e3ef59b6922b917e5afd735f6e263f3587294864b1da30e1b17165f920832fea532bdaffa3e4464aef0950b856838b252a69e5ed8715e82cd1f225328437b42eef01d2e1599cffc23bf53f2252a12eb9e10d459ee86332e976090d0dc191c8335d61e55eca1d48cf8603fe4ff19fa95a55ecd77d5b8ef7e15c7659099b)
(br 119
(pk 8 31 0x14e68ba99259fe6749d585dd60b7e5cf3e8ee4e6a656a6656cb7b96c1dba212d950cc6f28b6736531fd8e7281acc1c5bd7ac446c24e03950a89d2e47c72739ae30d783b31521067d492ec98b349aeac295bddc6a64a2695df82560d1b2dbf32839af6a9a6c954963b7567db8e6ddec5d26cce2d2956e574919e89f483b4f24394c531a336af615613fd9692c3a4deedd6bf7d7f11)
(br 171
(pk 8 29 0x1aa1595607f9f891afb8350adc1a2b598312a65b0cd7a1c6762da0e03419afb7c20a77e94070b1c39ff527e6bd9f57f19a98ec0d3ecf9513e25c256e952409f734a4e41da56db9f4a612955fc777519f5a4c411b761b85368b8c1a55a6ebc1adc45834d8244858a7be29e94d7f59a2b63b0123576856549f0a7d5fd2c1a4dca82909f4d476921b91deebfab8d41fd99ac4ada071d8180d0cab5fc172c61ad213fc0c0a16fb82c84a90e24d8be5b491689e7cadc2856bb21c0e0816f6bf9f9531d93f35afdf806e92a09032191dc62fac77e5cfac5b9364d1a6ff1584afabaa64bb58b56be7d266647ca635b7491db6e38a6f76391)
(pk 9 28 0x4b841aed26d956c48d925096c4a9845f1a3de3175a6466069633298a92c2c058192ebcc21ad9ef35fb45373d08251997c971206eb4ca6bdc5485a2146658efc2a15af2252c85b5deb60d0502efdb48666fa21ca62942484aee7aedba927dcb02908a8ca34b6339a996d21f28553454ccb8f999328452f28be938e7abdc976edf13e54357f694cdaa158f6459ee7377b012955a210704aec894b3d54d8c4fa4a4ad622d2dbad26cfa0bbf499f05a4bb0c276d4c9877c0ebb29b2c52a1675fc670bda84a53356d2114ddec2d375ab5b5ea47d9cd1d8966b6e1d73ef5318c7ded864b308d72bd94cb6423b5db2d5e331092a4bad6252bd4ae0a2ba5adc77ee15c7b578682625b0c1642e7d13d325b22c78204892f63d83c244fbbbd2629dd912cc52f5a64b14b6d37e250a10f865f89e07329fe9a997e718897ca71f7d37e8915df56c16f29f4bb5313a4c5f49c737ee7bbc120ac282e5b03a16f8cdf36ad28c20f2c7787)))))
(pk 5 21 0x857059bf49785f930a955f17cfade1fdd65315694cb3b11ad86ebb21))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4.result
