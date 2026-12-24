import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3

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

private def cellTable : Nat := 0x400186000bb000e88007ac0005a000210010a800819f47ccfabe47d9f13eef8400398f7bdc7e1ed800471ec7acfcbd47e9e9800344001e6000b2799e53cef21e878e000cf000b43c2f04002e6001b7000e73baee400348edbb4779d9800509d875cefbac789d58003ec0012ce9ba5000663a2e8400106001af0001b800791cc72e0020d0001180089400438e3b8c721c5392e2400404e1b850001980084c00026000046f9bd800889bc6ecdfb74701b9382dc1ca6dce6b6c739b5800439b46ce001506c9b139ed84001620008b000dc35ad6400138d5b546b9a98005d4000f2001be699a58003d9a468cd3b446a1a135ed01d467e001790006933ace4002fe0017a66999336cc40028e0013e659958002e400180c9b246519132ec84003d20005c6398d8000fc003ccc5b14631898001e98861e000e2619858005298460e000bf000528006cc003b2001aa5f97d2febe1805ecc0af46097980056c00168bbaed000c48006a400100b9ae45d1712eab81785bcc7adc6796d80060c0020e0010d0003b2d2b44000f8b3acc5a9652d6b24001560010b000d62c2b016257cb1abd000af80015c0009e0002f000f82b2ac15a55e00031000128008a40003ca9aa4551518007b15053caaa9c5594d2b6a64003aa001c652949296a4400318a3a8d0006228aa215c50caea850008d800441404fe001844f93d8006413c4ee000a100091800249384dc9ca6c4e9358005540027899a6500064800351304bc98a5c4d12d282964003020006b000e2800774003be001fb0000e24a9212648c93a444a121252904003248fa3c4a91d8002a4001948da34471198005bc0033a001c90003222a8a4000dc89a244591122e884002e2001090009b21a8610e42c87a14461098001d4000c2000664190520e8240038081a05000512028040026600071000eb8006f0fc3ee00047000f11f27c40002e000083d8f5800858f43ce0020b001021e2780f23be0002b000131da76400036000023a8e91d6740ee39e001f70001c1ca720e638c7b9c43e8e11fa700fe37c7f9bd0009a800618dc36e000af000771b26c0da35c6e9ac420d52566a16c34e00159000a71a2684002fa000bc338cd800684003860006c328c91966440033c6398c330c519e624002c60007f00044182600c22fe001490004c17a5e0be2ee000b700073800278b82dc5c96c2e8b51865a40006a001f42c8b1800148b02be00029000f9800838ac2ac56955000fc8000f0a829c5494c2b8a580072c00096001d2288a1146500a427e0011e2789d8006589c26e000a70009c1324c09a25e000690003112a4a4001d449925000821224840034e000ac2388d11e4609622e00087000cc112444002ba0003b0010010a424003f8419050002a102404003743f8fd000cd0fa3e0861ec438f5000bb8006d4001e83b8ed000c50ea3a0781cc3c8e4228711663840024a001a3000720da3606e1ae0016c1a86980037c001d20014c198650ce3206818e00041000f70c2304000a02f8bd000f0800884000202d8b5000078000305815c2c8ad001158008785414c2a8a50010d8000005013e002261384d0a22640001600006128498000604811c2588d001088008204410c2288417041800168400fc2e87d00042800134000901d8740f03907a1c4001d81b86d000ca800240340cc1a865000b5800590300bc1885c1882d80035c003620005f0002c0521402a09e0009409825056124001ba0008c088218003182007c1183d000b080026c0011c0d8340701980059c00086000150010c02a0a4003fc09824058118007681003e000440380d8001c80c02e00130028098006380801c0b80c0600503a0202c00c3780434801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x60040210000000000000000000000000000000, 0x40000000000000000000000000000020001a0140010000000000000000000000000000) ∧
    ClosedState 279 (0x60050200000000000000000000000000000000, 0x40000000000000000000000000000020001a0150010000000000000000000000000000) ∧
    ClosedState 279 (0x60041200000000000000000000000000000000, 0x40000000000000000000000000000020001b0150010000000000000000000000000000) ∧
    ClosedState 279 (0x160040200000000000000000000000000000000, 0x40000000000000000000000000000020001b1150010000000000000000000000000000) ∧
    ClosedState 279 (0x1062040200000000000000000000000000000000, 0x40000000000000000000000000000021001b1150010000000000000000000000000000) ∧
    ClosedState 279 (0x1060042200000000000000000000000000000000, 0x40000000000000000000000000000021021b1150010000000000000000000000000000) :=
⟨(br 141
(br 142
(br 81
(pk 3 3 0xdfcbbf69d7)
(br 123
(pk 6 30 0x2cd939478559fbe1e50f5c2fc339ccd766fb3a5526439cc522e7dee39c7599e71a46e8b987eb5108e6053ab1c86ad9a1e60b4c2b06a9c0206ade4a7e8d)
(br 80
(pk 5 19 0x5b6bbd349d51432c33df2f7cdf5f4d79a4c2aebd68eb06432153f41)
(br 187
(pk 6 26 0x32dbe1ebdf5b997dfaeb332eda4d95265572af24349675760d00afeb56fb9439e7ee4d973d12fbeb7410ca0d4273f4be336187c794fc85)
(br 115
(pk 8 32 0x594786b67411e5c93647d71eb43549ae24476f0e75f1cf79beb4df5f0cee774cb871cc997eaa18b7c02b7fbaeb745a3c864dac97d96510e8dd66ff5d9dd7f6383402fb25ca051363719ddc825e12937d2fa1d5a320c97c9b390eb9c7237ed0669c370efb80c464a7aa51e55f36fb7404e71b9bf5b91c37dfa2d26b42b686fcbf4db2d1e0d0ad3942509363204e82509794f3d65ffd8751e1250e5accbf724591c57dc55fc089b8737e4df574a7e569eb7d4390d85169a59c475fb66bb7d667763adc82192f4fd2a18a0b939deeed53da8baad26c0291a3d26ed63ada9ccef77585e17c3)
(pk 9 36 0x3bdce4dbe8cde875bd5b539c8572d5a39ddcbe3c897d74f65fcddf3760cd35f9cec767c0aed1b42a834db55d8cbd769936477b9cab542775b2f8da1541a6ffa490d3f215047792ecf2e876931785c8ea1568543f1377e5690fec78ed89777b596fe842f2e98ea251d49b2fb2def1780586195bbe9f5ce1d21ed3926f137041e92aea7e992cfbb527766f43a85861f21e435bb941b6aa71dcf67e21ff8821da1d23094990a6f1857ba17e9d659bcb5d2a1136e6d8bcbe6b4b9d4adc35a9a63e76ef943fe0bcfdef9a333cef7b7f3ca28372a4e82dd2fc7424d23c975168720f2dfe3910f2ccc2e43a38974dae941a08748e7743bfce53365674199af3eb41726dfe1e6f34cfb659dd1e4ac1675fe71b91b172718e75a9ab7f4ad5f8a96ccf725e238672e5d32fe99621fb0a867047743d7c333ce8344eff493fd0f5f9bc7e2f93623ccc265d5a6f758fb3edb4d8b432cb493ee989f674861d2dfcca28f5b44e8e5b6ee47a09adf77e0be1e4d2f0bd9ebe7d88f9e274e5facb61ffe85d7b20926fd54cbecf9afa6b721e9500bdce55aed0a9dd6ce767a4d3f37))))))
(br 122
(br 83
(pk 7 24 0x1c6f655dd34f51b86506bf198a13af9a5f3bd1e5120937044a53d1eb763af2a1771de48bc93bf26cfec926de15eb83315160bce41a7a14d1516e5d73485641bb84d7f17e19d71ba4d25f53fff0658ce7)
(br 189
(pk 6 30 0x27e6ed02bedb3a90d6e15874d68f67a2a85ef08464196f5f9dcfbd3027765bad0fc3e1e5ef6e6c860d411bdea1fadc3a77d74c8ccf53f)
(br 143
(pk 8 32 0xb63313c90c6da4ceb47bdd96d333aa417977697c8e0bdfdce7fe7a7ec7066ccd2c9ce860d20cc831db9a2f4cdf87fdb197d8a18da5644fb796dfe8a9facbd1656d145e2e6f3d721a5cecb3d5dba932cf23baf674d627c322d3a9456d6633d7cd6cb410e9c9e48b8348c8b2f17fde26c5c1d290befc7263f2c9965357ed22d8f3fe171491d077f3e8bdbc5f14936721f86eb8e74d1f)
(br 81
(pk 2 2 0x3fd3479)
(pk 9 34 0x33ebaf23507d4052ead798bd139d5a6dccf4e5997754c1a542535d36dbed9e3c8f481d3d0b66479d767acc254abec8372265ded87977a86da044eef33076eecb68bda4771726b4ce35b34acd9e756f1ea642e14d9e95095fefb1e4d26611ddcdeb6a847a52619349c936cf198689b6dce0645e5ffb5f9d55a0d67c3eb73d3b8332426d59341356becbf9927ce89e1d215679f4ee82ed43a5d5a8e919f4fa8e8227df1bccc7750348fb9927ed394c0a0ddae7173fdf5233973a43247357cfa827dcf930eebe5e239357c2389d21a6937768f62379b0a643cf3cfabaf16af1a4e4d975b8139f662c7bf2b5f5eedf6cfa5f63b2d529357334b746f1f0e84a826784c67db922f00e998e4dfb2fa4db9add9f24a750e9ad1ed337b967e2ace508665dc0396ae9490e939973e3798b8fa2e323fedb5a0bee63ba690d1e8316a4f233fd357c5f2f3ff0f49853e12db504ea1f41a9d61e1d28aac6d3d2fe79fe2a30f5585d07421fa69349dbf379268206927a64d9d7b48b8efcf2f1db477f78fffb3417396865ca269b783f2dd0a187ccf5f1c6d35b0f90c7772af8b6ac4facdbf47d712311c5c5f2f37afc3aafab1d473f5d766764191e4e75b29)))))
(br 167
(br 143
(pk 8 27 0x11402bbce797378d4d2f32ed3da2b3c5f29990bbcd1e2759673fe14bcc2e7943266fd06750e70fbaefdb1a5666f3929cdce73c63bce7922f0dfe879348c867043cda924320f25dfe43623509d43ee53eefd931c43ad41cd65fc7c6e67a09557f7d724cbacba59cb721714ada14c8e8279c2b7d45acc5eff058dd7f5b938660b1f86ede19a9d7fda8faad51178e6b5e8a291badacf7cb37e6584865a4b307ae0535b833eab42a7fdba73aa2b2d6ab21f865bf3f)
(br 123
(pk 7 26 0x2fe3acbc6f32f949cba188cdfae8466eb68863e3ae2735c4bdf94d7dd013d743c2d835f9997f5dc954897bf3abbe5dd997d4dfd75f8560154b90dd073f00b45cccfe9cfa0b3ceb50ad4e014fd2506aa0587c24beb6ad4e35fd66f77c805254e9fac8c9d4e7)
(br 121
(pk 1 0 0x59)
(br 101
(pk 7 30 0x470997411fb24dbfd6d178a57f3785304cc4706b5fae0fb49bf7eb31c92e653d3295393bd42750fc3e828bca85ccd2c73785377548cb4190c3e14cef5fb7f5ed4aa3b8c8dcb2826f04c299e4dfbb059cea7)
(br 95
(pk 6 22 0x1dca78530bb3d42c77f8073caeedafc3263d96984c3700a276e604ebf9cfa7c2b04efa08df44ebfa84de93a65772bf56a43)
(br 114
(pk 5 24 0x4caf9f3c13d937aed56f904cc0a2e67ac2f6d232887c2b45599c8dc5293ad473ef)
(pk 9 38 0x1160be655615b3ce4d61fbbc192ee579c78ef691a7de01c2523679ddef0baedfeaa16dff0f81399d9e8f34867679ddd5af2e05b6737e39caabf1793d87648644ca5edadad77bc32690f9ca486a0be8bf79cf58efcb969956bdc5ef33731f69eed5b8471e7bf9faa0d785c2b063cf8e0502708ef386933f2526708cd77f575e4f67caede6cba64af54c087b0282d6d1f99fbf6c05ed87ed35e75ffcd70f9361709395dc5ebb23a0b3aa94c826ddf78647289d525d1cd969963815ee92bcbe577f41e3df0f61d23d24735865f505cf644bbfedaedef3599c3e7214f33db7bd76eacf0ca49a5f504a45b0375c47fd5b3d669095f8d3f5ced77db5662f0f8ef672daaef96d23be353ad3c5b32496c4563eadd92add96474b704d717bdce424d6137fcb96dee155af54c3e75be5879543acf5f949329ee5420ed85c97e5169feeef793da087e2db6c4e91c16ebce5e77c8177ea90c8263966505ff77642ba1027d68d424975f99674d67273afcb6f5aed05ba1943095d75684bdcf58bcf39af6df2ffb247a55ce29339564e72826df3fa834878142b7f82ca1696f1776414ceae77fda8ea5f6fc51ef3797c02f7395aaed5ab72e77058559e192a9b8df7f)))))))
(br 172
(br 92
(pk 8 27 0x19e7205d31f3a9d2f87402d89ef4aaccef0091d964ab4bd56a3d648e7fcb54945b75b411f64d1295bef418f7b92fb4d6ddf1cfc65db2671e483991aecc992cb9078abd7ade1eb7621f567f38cca6741874be27d1e9acb69a08f2736f5c950ad4de9ada497cd334d3cb1aecc07db8740282b57395a212eb7c6bde72d4e9caa5eeb55d9cecf9afef495b1e54e6e05d36cb620b1498c8e99451bacd6d76a9497b9cef58e59550bfd7f10b2c9aba835a955796f856bb54bdd2514ce4d73bb80b727aa64f7b6925e2d515ea5935cdc301e72375bf9)
(br 97
(pk 8 28 0x7dd099d729ae3c6ab73d96bb5998c47290683c9bc8e3165adb1b4e5f3c191ac0a4cb22f6c009ed85c625b48635799941c9fb5a540418ebd598f34b2e42f330f3ef29c8dcb4976b0dee2fdf2cad8bf4c331f8b78db534f933ae051bb0c6af95a86402720d55b4d34671423b3eda2ab52627cd6bc8bc42ab02acb0d0719b7c6bccaad645f2a19b97b867961fa692ad35b65a669d6af5)
(pk 9 34 0xa730cb69866f6ba3cfc1fb4cc9dc69c1bed86057bb1d76cfbb6c80f32deb3407acc9c69b534dce3d46f4fc42291bc7f86cb4d49c6e775ac91cfbe11706bfcc9dc83b2a776ad5278d235be6bd68f20b539ce776991b6557ef2651a9bf2591bc3573ad5a6010fd4f348d774c86d372646fae43fb9065f04116170cb0dbf645e2959e155abf974decf82d3f69e0554a2bddf3069a19fe475f8e2791c3d81447ac45f8af737813ada47834134a2e6f7027453d679da78a516627dbbc9ec42b320c5cebd5b760bdbd149bbf88ee7992e8e33d796df8d266ac2b5ce8b06f511d64b29f86e78eed02ab6362d13ab17b98c29aec9ee0c623c9dc1628b9d567a835357d4ef6fd385ff929f5967aed3f3e608f20b3d586ab348bd2a8aa16bc9c831fdb104cdaddbe2adee0539fed13a083c029fa545f1cff31a4fd047e8a5e75c6bab637de4934dce1d33ad907be016ba288f3f7a95a7917b9)))
(br 179
(pk 5 24 0x1af1a4354a0dee7ad1e125b190fcc60b1e52e04fde990e75c32f50f8bc7af6acb79365f)
(br 81
(pk 6 27 0x35def53ada7782ceabf8dae5eabb4fc2aab0e99613f5cf58d41317866d49f8fcff6b9994e42f9458350641cc9a4d7df39c0f)
(br 177
(pk 9 37 0xad3ed7e26e646a8f0ea342f6514ce22ffc1b732edd4ad3717cbd7f01b5a936e6d35fc3f4bbcd862f6f05899ad73db4c9eb7bd56f70e89e171b8349b060bff3791c6af934916b2a7091aa4eb58d2672cad26c3b2a61b9d7e1175b64a7ff3d60b674cbbf33a0dcf28634d214b792e59ff2fb67fb58ff23a5f0d9c2f5f84be4995fdd17f1a0b618f26f5ac515b6e4c19d6a65068a4d96d1d542633808266b6346a73a6955f28fb6cb26d6a8b24698bf8693099555ab700e38e709008d4ce335aa2ef86f439361d5910dca1e6db7a70c719f38bf88c162de1e74d65bbf1983ba7d0635b9c73acba9677eb5ba012b71c25265b2f1f75b96b5457a8dedf17ecb4d4e068e8567980a54f58f81db2fed343e2f41ad87e7fc94a804ad1797c16dfbf3cfe4e719)
(pk 8 34 0x6704e0eda04e15ab56a920109fae77df9dc938c4eeab13e69152fbee50fc77a7598485da667a9ccc77bd4538cc2f670cc33b9b827a285efd6ab367a84a4f3659f1adf5ca7619de1d0a59cd6f52345ca76b998ef7acf265b5cd37aa2a499ceef7a3986336fa4a2afd56d747858677a89f2f936d31bbedba702017b9ad15263305efc1309239dd1e0b63aad54df2dd69de7e19afcf52f1efad6ea3cce12cb6f8346b99bde0d2d41a07e58d3bfe67b8ca4c334bab43f0b418d6ad471a5dd3f59025266b2e8dbae198d3de6765828cf4e0cb4c468df5dcdf8f73dc64eaf3609b2ca9eba3cf3ad0fafe7adf93db95061f82c7906b7d3f59b66b81e8f0f85387321eef0264a5d67d25533ade68f5a9c86629ae6ed3590fd4e53fbdbe970fbd65f853ef2f6f))))))))
(br 155
(br 136
(br 132
(br 118
(pk 4 8 0x47499759e0b37b5dba77)
(br 165
(pk 2 1 0x16eed)
(br 154
(pk 5 23 0xd6de2b976ea1c023a0b3ba6a768ae594c3f548b576ed7f876fb39c66a7)
(pk 9 38 0x4d06f3b17669dd53e227a5fbd90b9d409c52f731b3a4d79dc4f7206f994ff665c59eebfbb32e4ed92545388ec936b16d32f8db2b8556a45809362c1239267271d8b793b1587e45f780752bc54e84acf9afcc6ee49635e590ccbd357312d7e732ddb8e44bb6cb24a25a9e396b5d2ae61d9064c4f49df6472ec389620c994fe23f055161d91d2725d4c2ae08ddc92d74aa645e5a4e4777d715c6efb26c571bb2adde69323ee996cf0e9dd9f028b55354ad945ba2fcbbafc45fdb6e9adf6e4eb7baec8ebe3581b650527da1cbe64cbecea76fb43b752ef75d9dddaa70b05b66f1b69d856bb2ff743f2fd748e6b3ad260b35082cfb6930572aae675956d6390b35cde1a5d76aa54e4ecd5ee57e2218dc3f16a9cbaed54b4d9f3ac6a965bdd127af14eafbc702e378a36f5c3f7da9dc83b76713535c2d9615a2bd0bb3ce49d5343a5e6b74a2e20d1469d61e9675bcd276cf49dc59252f83a53eb2ae6775ab8b94a743cd1cc1a4972c2b0ec2a7eedd3926f9adccb3549b1cbe1db6ed823bb59342dce53acb3cde7a66658ef15429d8a3e20b41ebb7496bb16bb5f66fff))))
(br 167
(pk 9 32 0x4a8f3f11c893c591ea6c2b2c99f72e82c2e75a9ec8de21fb06f32a7c919f332697ba4e8b9dfdb24a1d9adef198990ce1bb4bf86330a6ba5272e85cbc99778c4eb55879f90cdc89ea997b4c6a1959853452f9d67245cb55a8df3060d5aa5c330cf3c5d21e23e69dc56ac30687e2f55a5cdf4230f11d93ec5e8b2a7dfbd7e20c678689d6542ab4abe57e5d1a97c998a160cb4ff842d35a8e61fa277697c1a1295391596df1974f8cba5f23bfdbc5aa9bec32156586e755b1bc5f64e3092ce0e35e1cc8bae50cb2d322ff78be124ab916b2cf797bec56395c8bed437b932c138637993c8be990b34eb824b868ab776a546aa15fb2ce4b7373487547fece7bbcdca011bafd4eb77db9c392570f8aec5a1d99df6b2dd0defc835984b8eb9ce1e3619ce125f28a0c646c41fa9f286cb3d534a8e9cf6c2fedafa2dfefb1acdcfb7f8e683a54d68a3253a4a1d99c27e4152f192a461ba88bc83e245b8baa45e79c73a09ff11d86928de83aa43f0a91cd64f1fe6e8391c3f41d994ee70514779b794fb3d463739dd46fbf998d)
(br 107
(br 187
(pk 8 35 0x25260a5f43aa6afd4e4f2541af0940ae4e2718dee8779a11afa97d4e649868c7fd23b8167627f13a26caf8315e624d828d7c6318e8cf2cbf69afa8c707ae3b946645b54ee4af9e14fcb41f68c2cd108c83372d3bb6390e75e4d6dbc5b35a920ca81d2a3129afbce6499ab19945ef5aa841bcd0decd6fe50717532ee0a9bd463985d16335a9742b7ffb96caf9d8ba0504ea53375b19a77961e4a7f95b659bc31bfa9fd0601393e02874dc27e8dee13f062be764db6c09fe1bcd09ff9069f31613f32f720db2cc7919cec53cec6ecf6b835bfcd8f315c319)
(pk 9 27 0x9332ca9bf9e0b4d9f1b874bf6c3ab1a324944db6251346402cf3ad26976f1ff57aa2be7474663990f35a6430d136d9a98e3b0ad2a0ecbc0efdd8500b7526a99d6975b43b4d46825fe58d67601462025721b3ed349854771d4ecbbfe1bb3bc731c04a200afa8d06430289f2ba2767d2e82d34ab59530c9efcb5e486099522d429b653b32ddccb1733d6cf24ec4feb61554dbc99f8c875d04cb996eb17a4f5c12a54c63ce0581ba65b41a06b1b4cf9871a86ad8a0d7b3f653696f928ada9739c3f54994ee79d2e776c1d49486370cbbfb6b23998c86d31f395e46b1c86f798d6474ef0ac6637823df1dac350eee97ebe2350f04491af7058c534965e46adb799d0bc15a6cf13bfe3789b137b136313c1009252f8bc826ecf89b136ca96d306366a65b0a92e1cd88ca979d20dca8625ff92a936bd772358758e5bab4ed7946bfd4e37d4815ee19c3165ee7ccd091ab3d0ef321f2cbf6c5eb5619ad058effed))
(br 113
(pk 5 15 0x9b658bc6d19932245fa876c73590eced3e438ea0ad4cb0d)
(br 102
(pk 9 36 0x469ac5bb949d2e5d69adbcca3576bdb483f797ce4241dd96d337691cc65f0fefcbe158dcd6fb54feff4113ec34abdd52f8dba7f8498d465741004dc4d77b63254f4d9f76c517e32f75b2fe38198d72b1d2a3c679c6233fc091ad72c57600e258edcd6ed3768759f11ab695e6aa4ee33ff7c6bb6bb387e21993ac4cdb339ad0718995ae2864fde758a4c61fa5c160d19a588d39bf5dacd3b6187b0fc6697b502b995db0c42a15a8143f7fa5ce55e31efd325f61864d7f7d93ece4bc24e35d78b6daa3562bb23b1c42b56b9277ed31cdb06b3e9d95c3206b4c9b06cf95d2748d42930d736fd3b26db3ded4677314af3ac3f4b82cc633151c8ae2f99009d6d75087e457734adac8856a8d3c82a4691a3d98c1a5f058f2c354db9837673dc83f99ac635f638fd21de18c79f19992d9620ccece628cf2e7592696b22fa7)
(pk 8 31 0x34a6d9e774a8c4e4962f2be683553c68579953a29dd7e2d5d84ab259768dd6bd6f1a24eb79a761a909ca7b94c8d6b247fb12593504b48b4ee1da4aae60ed5cea60ee75ee267ed1ab2770ad6b0e7d89412c6099de5879010f28dd72e81772a3168a5665d23b5d16dccef0695ef35aaadf23305ac8674f261e54ef90de657c189a5665d23a2c16ab4bb38cc7919e64ef06ad4af31a9d64029dbccbfba19a670c0afda5cd8d93b8151a38e653b00ad4bc61ed77275a1dbaa32bc62ab3bc526359b3c2e972eb3ed317b2c660b594bff1e62fb24bb619))))))
(br 166
(br 122
(pk 9 33 0x17cad54dbabcadd0682673d02fd9dc2b66e58f2dd45b3db11f27755cd269e57cab6926c989a6ed51defc1f543aac2e6767833878219fd9bd26a31e4d5831dc43d6d9a82c290e09c1a8351f18a7d86f3684e24593950fbcb9a2514ec17fb89f683265e17a2e7c0d2d29f57ea78133a9d02726c7355b752a3e734b2c861babe684acfa090f0a61d39c77833d41f1c03514af3767d88d94c3b0ea46510118c8f0e8339cee836a1e8de021d8a71addbacf26a1c398cd46433cdc732157d81ae26e1c6ee156786f66f49983af9f6ce41bdf0483cfb1c5fae3b8995f01df665f3623349e7ba1298d9695415495cf40ac75dd90ee2f6239972b1c2da36bba1c533215238bdb10bb3c576588588dbc3bffcf2a19a17b5daa50a2aa608423a1bffc4d997cafe2db10ba8d0b9934f2c4682c62dbfe82fbbb13335ce0bb3cffbf3789945dfb63345e6bc1e22c6bf5de6cd7ff3b935bcab3ff3d7e0707ea2e54c15d89be78e67da438e5cf74f32ee097d9b603384fba15aadd7e79c6683433bb16862a9772a51c716f19b3efc9afffb3cc2a3543ab41a825781c55bb8cda4e72695ec73b)
(br 117
(pk 8 33 0x1142af1ad1787e79c3a010dd9e09d56fc0b733ce8c423c71baf22c6d9ad7d4c3d9c2dad7fe259f4141cb6c71d17cf34161cd2ded9e66e13eae284da363db359ee02476182c4f7c6251fe43c05e722c8c5bb6a8cc96d14d3961bc420b9a82919a7f15594596a15a8ac24a0b42aaf8a6751cd7122c1aca0fbc17d92ab2cd2c3738b7074df6d1504676d50b8aca477e28ed9de5f05ad564e7710919afd56cb48ca2a17a22db55ac70941d044fad4697bc66b2b7967fbd0a70cad919e6b6b2cfa08758ec2ab4f56a5ba1288f70f3cb7b132e4c37d0df99f5f97eb906997f89f39c66a73ffcc3ab27abff9142931aa1de614d5a1f8bb06a7e2b71691d16ff3df78ca7bf3d590bf5b9e32efdef6c5b888c043b53addfa6acb5cbce2ad5b59c38d)
(br 168
(pk 4 7 0xf767cc6d72fed84a4c0f)
(br 167
(pk 8 26 0xe335803e6ba5ca7be8409d968a19ddb891382be57d52c735f4fe1729f038bba343b8ffe71d7f35b9e762359a270cc7737bde4cdf8ee1ae35e2d5a91c290b46eb9328b667ffc91b52be22cc809d7cd45f46dd9b91a3735c87afb0abea35c522c4eb31aee96e8a3bc68cfdc44ed3e04ebed735d8e335d817cc48ff6eb8e543337fd8b34ecf7c84b748d593b917960ed68f2b711767edafe63efdd945979dfb74d41d7c91ab6dfaf99e29fcfe42f94c0d56aa84d99596f748cf714b8efc0fd4f6d7f9feee69fdd013cabdc6f014520edfccdd678852a1a1455bc4f36f7f8bcc81a995db94f38ddcf6c05d559e6f33ea5853cdc6798eccb6c00adfbccbec92bde333ce2addba3990d07c3)
(br 107
(pk 9 25 0x58cb14fb879ad19fd853741a5cd0ec34ed7c5fcf9878ed67bc595ade2f892b6d956f728e1c24deae7b8dd8e27c169d9040d0b3187bf9518ee8bad28f5e4c6f4c95d0ea319fedb0d1bee5b3c96cd45c873b9d50f3fe6319aad29fcae09353e6d45743007de26bf0fcf0c29bb5b0ca7c4f90f3b6f495cf982c77badd48c643d5a5f156d78c62adb49b0677db056631d0a50716d717c040edb570dcae01931357c5da9777befc1d8a43d6bc37015f41c4fa1ca30518c5d266bd4c5f432290f0df5c932fa186e249b3b65310c1e05cb4580a4f0159b3b00a35165513fdc8acb651dd0eae54df3ba54a35421298c8b3b0ff1d93fa649b9a419964fe434ef5c8b478e6eb5f3e56aacad6bb7e19325fa641555aafbb3c4dd697cf7a322e58298eac95fa82b5cffcf87937956a602aa655fbafd463dc7594a2cb2fc58de67d382eab867ceedbf3)
(pk 7 26 0x289ba2dbacf81504be89ccb334eccab37b9dd864db603a8ed84a0ecfa0a465f658efee4326fbc8ef39a6b6ebdcbe1bbb8ee3a470ab3ed713efc9af721868ee3bfbc8eaf3cceeff2bad8af1bada2e9c2a3346b2528c5acfa089f5b510dc4fad8cd4ebf1717ecc8d17c76b7873201d7eb60dd88f76b2ddfb4852f79fa5230b95e1656e79ef3df1a0d59934ccc69d82caf93))))))
(br 146
(br 165
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 200
(pk 2 2 0x2ec9f1)
(br 178
(pk 6 19 0x1f6f6d95cea76c38dcb78fe6653ccd4e3152643bee34ed72266db3a571ee5acd072cfdcca8749932c673fe714942bf9bdcef4ee08b74bccaf9960f)
(br 187
(pk 6 25 0x264571de332370e9fd5e6fb1e30a9748e83cb38997fe79348e5268529eec1dca857e23ca2c3a6982b732c3b3b5abde539983b1a7a5f)
(br 192
(pk 7 27 0x3a1ad3814ee4234aadcba974d53d32ed653214bea92a5e80a371a9c7ba01e1c1df73acc79324e09643942cd00adaa928bdc1a932ea8c89b9dc4e2217fc7453e1d8d075dc65f19909bfb59ed571bbc513214f4776c0f)
(br 208
(pk 7 29 0x79ff4282cba754685ce742722329f0f74b89abb4c7e96e82d1a4466e2263a4daa6755e59f955b86c57dc9d644684ea9a54d3e6e1d26ca7e270ba975225a139a9ba5f29f5b9d69193794c2da969da55465de2694689a97644fadcbe3569c99ee25c99d63b0747e1c82ba1762cfa8ceb26898fabf9d6e1d8af2ad3223bf109d531bee9ca55e85ba6a1552be53ecf85c88da6577bcc9f7976c0f)
(pk 9 29 0x8460090a07908d343b41c4234b7fb74d38e2d21a8c0a53e9817056e7f8c71d4598e8781ae74ed46d301a3b13e2820bc691a8e39cdcd2769c908ce75f3765ca99343b8eac8b8041d8b26b9cbe152389f34c985fcf3ab1c6e6939cee0385d4f0747675a15f6109d37da09409d533ab4dc911bec716c45caeff1d7f389b49a9e498ec8da90c414bfee0ba4edc4d97c6e935d7a4dda627c09d5fa8289788d94c3b22323a2c25e791d2e3a53f6bedee03a343f3482ce78703a7327962146eb91ba9b00908d46376997e4c0705e4e711bcabf9c88d2df69715e262552d77dab765df8b2ffd8bd01bec5c4eabfbafe74b989f22316763523db73185d09ca7d2a1da1caf320272f834c6cf85df6933ed8e8d72719ba108aec606bd348e8f57e9c7a5fed2fd4ee731c7a93a71d82e8537526bb8224dbae471930e813b1c4fb751a074eeb36d02718d0abb3abec88dc988e766ea4e9b13bf226e7226ba214f22479fd2e6d3e371ba535319fdc9e97f3b2989fc09dbd203911b0a27d13174b1b12b96e53bb3224f3e1c4db3fe59adb))))))))
(br 156
(br 101
(pk 5 16 0x2264292cae8a3c9a5276e95532cb4133bb4d53d)
(br 175
(br 122
(pk 7 24 0x17d9599dffcbfe273854b22e5105d6434b28e7f932bfb68f2290bacd272891ceea144df19aa3139e2c1d8847ff11691d8cd5e53482f04c777558a6fc09c5b6fec9a4d53bce72fd059d3949c5a1c4f266cc7924c5410df9693241bf472fcae5f39ddaf37512c14eda7791c4fff3fcac6fc423caec4773fd95cd9564b73932d22f343b9c45d2cd247458352b3b)
(br 116
(pk 8 23 0x35fe54d6b1fcd7ce2fb67e9d116f7627fa39a7c09ce7291b93667c6e128139deb753e5f3adc1445d9bb109c58e28d914c54ca204e171b8a4ffb729f108f2de81c53e025b5f6c2b1c2596d2079f35991d056e375ddb4b209ce73ab1c96132a1e8a7f9caf285fff3d29f65c517f158c7683dc14522e7ffc596f5452b77da0cea2faa71ccf470dda669649bfee2cb5d2dcceae53d5e4a726d9b6a467f84b2d796e9ea231482d7ed5)
(pk 8 25 0x36225b92b8bd6bd852cd6b1c169d87eff1160bd91d22696bf1ff5b3b1175aa7d1ad8afc7180a287e3af3005365f22702753e8b0a7e27ad3d721b82e09d8c013b97687d52c6e8b346329f258211d4b901c72c8f24d801152585cdd48eca34744bd3c49ab5345e2753e222eb4b2e5fff6076fc8e771e55317f4e3b43a272ce74374bcb1535592f8bf020b0571c2edcdf61f87514791691d1b0465d93d0e8841612ffc87815c5437e638fcb289c12cbabf02f8db9b54770b874e314a0a6b485789d65067a0d54896e417ed166ec747934935278b0597418c5c17133b66addcb4e068fc4be232e9daa196e668d8cd2fc4e2bc191c89b54d21d8279adc16bb39069751679c3f659a4a7e763d8d73831a27c56e210fcd501d1aa713e2d1ceab614070bad55)))
(pk 6 36 0x12d5a8990a5a83df1aecba2d23b7493259ae26b5e5d388e84a83bcdfce2dc7188ef9edd56b11813df926be63226e701f6e7153c53fd5c73fd9a4792a9c72d04ce7a995946bb4d5)))
(br 116
(br 201
(pk 7 31 0x53c3b90d656eddf31c7a6f41a8d4190697770a953d880f43d7921acbed0e3a9dc77374283b3bfc629ef2538d987742df55f0ddaa1bd7cbc2d7de1b3e8217ca92f5c0a3da919ff689ca7b1d2a7a17ed3dcbe4697dd95ad755)
(br 196
(pk 8 21 0x187f6012f9fe5e824b2b84acb41de642a6b11f176e75effe2d3cc04f3dd09659ce4b021ff4284b2deea945851f31790bc42f64d89fecbceb74bf1442a5dba4b8ba388b6592c7381413d91ba282dfe67a393795b99d5aa10b97461789bed653410ea282d4edd7b8499dcb14b486c66acf153aa30a6039a402dd25abdb2a6756eb62b735a08b49b14252a2f2d90b35c46e9735e57c2e417710a26c775a41016e8bc1d7da0ca994c49362f98e3970703c17ae658fbad1797cd66765a0e0bffd652b87dad78d)
(pk 8 36 0xff29ad5585d2e9517e6f68b21a215dc7be63bdf9347b2fca4de3dfec9b593bdb9a8d56b30b9dffc6e1361aed79aa6ce85341d38047fb737dbd3289f1bc695214bd76bcc6e5e21397ee97d5fed520c2f97328146e04e0edda447f617b79efba5f46e1db3b47af332bdcc66ab0dff6c3aa313edd8a7982f066aaa9da7a2f1596c8781e4942b0959f79987370a839ac5fd310b047fbeeda356615b0d071b89f4d120d46bfc9b0098c7f85de94f83b62239a07925076252d9b86f853ffec86839f63aae6bea0eeeacca37dc522a5d947b2a2f9785ba645cf8bf04bf1217b593554b6cf84b74bf87ae573b485354aa828af76735dfe2f0959f4132ab99bdba55015b1f7008568d41c3ad30340f009aa055f4b)))
(br 115
(pk 5 14 0xe35b7bdebb4254997eb6a76aa1edd8e39b0dfecb)
(br 85
(pk 5 14 0x1dbb6dbddba5744c2e51a581e7fa5c6d09458a9d04af9e6b12e4cb625ef)
(pk 9 35 0x3fccc24d50cf5cf8e0d7e8993b738a344dcf6c4ded3792c73d3868c3ff6bbd0bf7a89eb83caf3fd0e125b97b626367d2a89bdecfff2ea5d16f3239a535da0383aa31710a5e10db99e3d9529af2ddcef705e476e855b9aa6178ba15e6512ea2dee89fd87397e530f25cf043a5ffe7bcd0a2f1d8429752eac635700f965196ee7824125b7804e3a05769d4e70ba8cff2f10b6e6f1cf94d568257950bc974b41378fc4d48c04f16dd12d812b8759613c4070b91d6f4e2b413a8d26f31790b7e2b7ec5ef6d9ef39b1c255c4ef9e178279aa66b5e4168b44ceea33acf37326217fc824b189dd9d4b82fe7961c79e2fcba9e7dd69e6240e4a246bcee5f1d59b51b62936e84b11b29b0b9e75b3e83c41d1d9e63f3482d797d91c82428bdb1cab4d503cd6ff10b9e0724e5e39568f4bc2d5f0bd0487af278175eab0ac99dc778982d163d39bf02e851782fe68b2fe26dcc2a1fdb2265b1797d0a23bdee5bc069987e5bbf458a62d8853e90f77f42ab0fc44f267e929f588bc26683a7a37969136b5b02543a2cc6b5199d66b1cde7824b0fdaa33fecde1f8851ec2a39ab459aa633b92d136e7ff6e4392fe67a17dfaeebd9))))))))
(br 113
(br 115
(br 142
(pk 7 24 0xfb5f85596fc0a094f8a65553a1d26573d2fbe8a35a3253c178f14e2ef582f0be0c55f419cb3491caeadf72b57eee29d7e325faaab669e66b3cc2ee57d9eab6fc6d47a4e7ad3623a685ee92b5d614efb175f936f477571b5c8093d0285c3f24a9a19bf14a8deb659a48e577d3ad5ace0ae185e0f)
(br 123
(pk 2 1 0x17e8b)
(br 107
(pk 9 26 0x1716d663c69a8718a6cf48b8ee4e96eda960b9496e2c4969e8f2f9c683a4c6dcb1defdf2322d937f5eebf990ddf4e4bcfb5a4586a2e1576afd661ec5e5553de448d8f6df815b4588535e5ca0d6fa2d5b461a85d6af75f89b29ee40a51189f6b4aa017506225fc96c656635fa36a46bf3eb5849545eba2d90ff3342b539256f874fa423c6ce06ebf4bb6cb05f1dba121ab38bcb3a924cc975464919432fcaa8f1a7eda8f1c2996cee01cb32dd4a226eb4862f15a9bfabcf9925ba26c41c64b7f295519d5fa2e5b1522dd61bade596efcca5f9dd7c371442992dffabea956b0ee82a73253aa6e8f0a906ffcc7df9720aaa8ce72df8642aa72aa64d45b91890dd05f4eab7a4bc05dacc58e8b06454ba6709391a8da5f32cbeccbfa2ccb145f566726e2e91afdeb7a1aa64923209bf3bf4cbe82fa781b476c195b49d99e8fa9aa7357212dc85cbaa74c9efcab95a10732798a8b916f5bd15b3378c8767264bc993528e68f5b9c3)
(pk 9 41 0x29d17ade4be55ac324a2e39896f58da177e5dc78cfa7cb910fd1a8c50596e532bccf5855ee5f2eb4f3250fc179217c6b2333ab5f6facb79b4119246ae565bdde67acbe52a783127b77f5043772a61e3132579d160d33a0a60d46fe6597d74a3db146a2bf72e118bf7ac499af14a8d7f3fa848f191d4e39baa0d4ba75b2edbe979f2673255f848d4f58f1ef82ef91f2e51894fa0e4ef72f8da72df8bc377bb3a0db1e320c4bb8ba7735bccc94736fa9c8e0bab5446417b3065540b9a9a5749eb0ce1bd0a22756d3b8660df2ae658cb9382f24aa538c82f7e777a7d82dd25f6832293d665fbdf2c3c29671b58734191f485346d068d6d8490d523d411a875524bb713e2744f2dbb9eb2fcbc23bdc31eb0caf8477759aa8522fa70bd862a23ad8daa7069544f13abf0aab831291b41a2754e27dfd6d99))))
(br 133
(br 154
(pk 0 0 0x0)
(br 159
(pk 8 28 0x666bbd790a63361d3a8ef24fd4747aa4d214ab5961f54848652abb02a5cc0da9be76989a608637e4d5d864c0a0fd4792c2aac43a4827a56a62919c6ceafec8853f3c982545f7ddef36b5ea74dfbb1e33b9757fb9907cc0923cd9381db5414dc3c2b51feaa8ef4aa0875bebf632da694f94f4a8644d8949853a7156936392d6bd88c2abf350eb4c87336829534fa0890586b5a29dde5113d66b68a48ebb55835be1d3f4a7d506bf257b6d83a123e4aad78f9dbe4d89bc46c720db5621d419274ec989817b6b23335ad4aa41895b8271d1e411943)
(br 166
(pk 5 16 0xa7337f4790a90a56ca9557efb3ec134db5aa691cc6b7)
(pk 9 35 0x1cae296155f9ac5e5f7998d2665c4d76470912aef3b74f17e5d6d4b79954171ef89a57e8991ce3165d096f355957130747c26c84f295997c8e37a77d81f5953b9615f605094997c6e4775f0405b704dbbc2d132f8dce3e6b334afc8e5d211641fa5f12cc4d665d23adddc3bc5eec89ab71cadcb07d8cb2597cb4d793905d36ed6597c0b24e2ad79ec471b34e6334aec8e8f5bfd07c424d95b65f64721b1c1fcb4175049e5d2f8bcdf6550fdf5266931ab48e7753868a72b59d3d6ddb2434906acc792ef16587e292c85c7959975963e6eb3a7ad134948c07598f24f61f8352cea05aa84efd817b2923c87e695bfd1e7c6fc75bb22d8c8e6a1a84e8d4ef9380e4f69706aecba0bd38bb7cef325e26e53e5d47ac6b965f82caa4dbece24e8854f5a7d4729edcc7061cab58efa1f13ab697db149837e4a2150fc79428017786e7252c3b3ab0f5e57e69ebc9892a3569af27ad7ff2f3e204e7ca1435551252e3cfbf61ebe2472172d4e24f17d90a0b8225955046ea77d2141abb0fcba477d9098d6e29cbfc5e68f2aa098c8e3fbe1a7fd590a974c6a729ebcadd2a435f9c42ed3c52bb2157953adfb52cbed83e223fa2f2384cd))))
(br 103
(br 143
(br 107
(pk 7 19 0x1ee7b9e84abf65c92ffc945cc416ac5169a0bcb8a427aa87cf4e3e76ab96e4cc32f1c8f6db382969e0d0fcbe633aa9a14d5642c9fa0fe7303ac3315f8eae52a399a865c918efcb7460d1a97e2a61bd311902d6c3f864671f17b0c17d3c77bdad)
(pk 9 34 0x186372a9d6bf53a3d6bc32d3e6365ab4170d50a0b17afd2e19b676f28ef1f3ed1876df99b59198fe76b39f55c92fb9711ead13bbd96a98e6f35fa1cfa5267f6580a4d6e570c4d4779791e3e615f47f091e87f41875533ac5fba49128aa310b87c3fdb17c4dad1cc2403dab611e0f0c8f1f0c4d5ba2f8b986a18bd2b91e3e3c63bd3da262f6507c5e7d354296c2afb02d44256a8ef7d6308fda6a9d53c09e83e3f8d55b128759cc33d3b51e3efa7d6b0e83f64b6fb1fcfb72095866632c981f65591226d86292fa4d5a870e8bea644cf554c339f2ba8150b1a96f94324b519aa6e6c7cf4c31d1d53d95e9d0679a7ceb257490eca84d8351a1fea5cf57e419e97aa6399138f2492f64492e6725aa9f4ae67b70fe2ac2b06bf2fcbc643e988643f86b6e593ca2d2f358467a8529d0098c251d03f92d26dd13f34f513874e45e671bf696daa107250ea7fa371cc250aa3d267d2f5b2485954ce1891c65440c92c2aa35f99caa1fde70637354925eed24bd5399c1))
(br 159
(pk 8 22 0xee11e6a488e25b2d0b998e0c1ad414ca57919bfa1f155e7c4928732e5ccb010ca4c2a1f7cd99052afab57a7d5abe4f55b132c82cc6874ab8a5caa1d0fba8f427f359dd96b524bee0d3ea07585a75650e174aa5cd0753c10047a56de22ae559fe87c93ed721d72deeb6aac521d048f93d83fc466823fb3fadafb4db4fa04642329f5953b2ca234f4f8044747f692b4e591fd2f34422a8f957b1227a748f82635183fa0c4a87fed7783fb182a851d06b56bf18bdd0e8f0c464ba47c17249499c675179affe41adf834a2f349a9d663bca22e5d1ecb3059757fa788bf97da33ce5f8db)
(br 167
(br 175
(pk 9 31 0x211995df641f7e761e556eb0a0f85c7baf568176e55908ab24bff9395eb148bc2e5b4cb61ab42f357ddde1f50ffe926f27289b616c9eb0bf682e1f2ea0cdce49543f5de1196d768e4f5809c7579b3beea9c78852156be42163c5c1ded0c6f2c3d7e56aa88528be4eabdd2ead5e45e7ac8fc31522747dd86242956486aaf31e936bdde7b8fca8427983cf6db2c3e5675760b5f9eb5985c3f1d5bfd8dc3aaec35391f5e46eef4fa87e837db411b382b4e44e0064aa624d94dbbd4e3d7e6c4214c926a6a97e971f03bee1db4fad793675008dd062f3ad9c3bd928856264b877fc952f1325d3692bb1d5673e99c5e3fca82ee53cc7c6a194283ea44f1341b2d749363bd8592fb1be11c1064b1e6205c3e513159be8852c483ba5138205f0a1ff297e1659947e41f108e27137069c1f672fd540bb4f92055270aef1bbe4cea7f92924ab790c506491705f954ef99702f26b4755138bd7e27ab5793bd5fa8d504e3ab9af5f53fabb459a6cd5dccaa7ca9cf485ebf4bbebe442172eb4f79cce7c9e72157e6aab4bf279745690d589b7f52dbca672aa9f4fcaf1)
(br 199
(pk 8 27 0x136a3976c4732f84b0f0f85596a9954428228d66cb9741170bdf675a26ab2f8fe03f46240e93dc9d65f349742e3c826cc73f489e58eb6af586e1f0e884d6d8aa6b5289542a0f8fe52595a8f5c18312e59bd62154c3e837561e1653a7d658ea2e7ac4e9862a834114955de478f96677b5921de33a3c7eda5f2a82c2eb5bf0f58f5db48ea9a9cc38f1e71f65afc13046eab7785659b56a831b533a0c7ace35ee5d5139dfe45bfd7dbcd25166714be4fa2e8523d241721413b7956ac231cfc924dc731782ca20e6f5aacd60a724d3eea42e65e49c3217e8f58747cc36706e2e3f83eabc4b51e7c576474a82c2e71ad4856b07d45d7adc7acddf2b341af2336c319)
(pk 8 22 0xb20e9aae239b4d965f1b9c45e096753a393622794d52fbaf757ac73a7cb7513dc9725585598ef377526feda7c779efb30fcf5f17981fdd7acd9abee725ff4972b4ab953e92bf6f5aad09c2e620b72cbbbc0bcbf11d4d5c3c677161ed353a33b0f1891dd4547ac16330ba0c8e150f689e9fc31d462ee5b56616d2fa7481193a1d26c8523913b3920fd5dc42a887f4799e08e3047c97254161f410ff56292f8efad24f981f937e493572aa837778bfc4527ac311f3ee5be57ee5145aa1fc64e21714a08bc8e17d3a1f30ecda78a3762389d774bda81fc1d7ad963517bbc32f9a7)))
(br 111
(pk 9 38 0x410916c0bc1f77d315e4a27debd588cc83f92da1f2c82ee3241721aa42c17d2f089d36ed42906fdf2758d5cb10a3a1050b6ceb5f9cdb96ddc12afe0c3e53cd5864ad68fb216ac5e17174057e150fa583beb6d8489bf43f0b9ad7e1f4b7db2e5c35137f59d6eaa43f355af3ad530ab2d0e7ac09d7ef94bdb28936b5589f61a84b060ccb12bc937b47326808835692e834bb612010edb87f26e18be6b09418d4bf4f9ee7d827cadc6b5a1aa0ca89b6b4790424a787f1f29d76b2c05d4778bfe53b8957628bab6a415f88fb796bc84a191ee336e3ce08f8f3dab0d5b463ea8ed81fed84b0d363d6b71ecfd253eac4830612ad579d30a382b539068491c4e97da7c6a7756c1b0d9af76866fcd8972a21495978f07cfa6abf56ad5d463d369eac6487af2cbfad7d1de2e2585d17ba4193136de98487f2b70d6b13)
(pk 8 20 0x258a69ac7366714f8e6c3e6ae475ae8b1288620564d58f499c756fc5c10f726a4bcb12c3fd18f38ef1f17b0d340d514599caaa79722d4e1f7b9eb51d62154ce2acb162a37d618bf724f28c4ccbbc97ea744c2fbddcd592f85288bc67bc9ef58aa60a62aa30b2fcbff75e46415390ba140bc4c629a970f86a1fbf3382f0e44e9eb422efd8d4e28ae8f2538597fe679cb8ef833aa3bc15511707b05c546297b31e63ecb0ca0c25ebf9)))))
(br 175
(br 91
(br 143
(pk 9 30 0x4590a71b0a6164aa6c3518545e39cb3acc2fb83189a5882337e7b9cca8bf9a80a328772a56b444e27091829a9a4aa92b1af4faa8ccd8dd9275ed4adb82e89c78899a8bdeecb17e6b5a721fcaa15939dba63032e07f3363a8ad0533660626f31cc795af389c75ed1f06302d62bf6142a3be2c191fd7f4fa8c0db4cda04631cb95588c8987f0c8c56f054f8b7bf5d05cd2ed69a5e9ca325dee8744dbbdba7c1ecd2238ddb169a3cbece99c5e4b4ba155aa75fd7f323de657e4b24a155a72a93af18aa4e4bf057f00aa75a66042596e5338b89e7247599542a5f89933a7d2e5d8319d6ed3ea75a6656e8496feec2aa69543b954e8f15b131f413494e2efa4bd5b0cf7a30ca644bfd4b178583e5fcb99c6aa7362e526fa8f05809c640caa85325afe278f25f85a65f54e8b9b0a51ad0b87326f9c1d945f557467993228cb8baa5262f56c3f1)
(br 111
(br 132
(pk 7 22 0x29f632b83e7283215f20700f96ebd1e65314b91feee2c328a9d361de975a6c45b574a4f52313f387fbf152ada4ebc2c1cb563fb179aa6f902a4adc62fb2fd2c257ccb4bb5418a4eab69bccae63bf7d8d43da9c8534e7457932470e32d2d7eba4d20b53ad897c0728b0deb24eabfa5e328b0d5a4b55803d38c5caef7117)
(pk 9 25 0x2f899310c69c165d48c64b8ed52acbe6365a2dc8d58323c7f0d6095cbf1f0550a1724e87539ca3904f5a46ab2b8549746fa3ecc91cba938a25dab22ce54e075f38bb043e1717d0abf0bcf585d0693afcbe356af88e59642baf7cadc8e038bc542edf8bcf58547f4d7896faf969a3c3d854ae193ee59263fa5c3e2f0f2974288e2ebfba421c35e02e141618dbad7a5daa27711a49fd4ee6042fc7af9d2bb9b75e57eb6d026e97de5181fb5d9d414c86fcea702ff51d33da18a5c510b81526bf027ba44b07b729df2e6353b024b85dc97e9747a8cbf571fc6119e92fa4c8e23cc974a5aacc68505cc097f74834c6abe238d5a5cbad52fc54471dfca5d5f39444bdd3b9b18996241a7e72f9e646a6aa9eda499eb24c2c3f9f0461fefd32835e72a15565136906938c0a14be0b768efab10a0713a0cb556d1b477a398c9385e9c311fcab48d74825f3f1bf0ba78d5a0c545302e99fa49c8e855381b2e0b2e8191fefc64a87e23cc8517ce83f90b2648daa258d432bf0fe997aea7f4d91e1a9f6b6acfa91adc0723cc9e6098f970fe4cbd60fea317c3))
(br 107
(pk 9 32 0x24e35774b0289e5d05a5c3b53a4287f798a4779912c7b619f21f53a575982e2626d9cf77ca5323d138b0cdd1866d5a996a97e36247cca4981bf7705fe4777acb329c29e69289b0a177ce1e116be78f1792c9f555b3b2541b18bf7732e8e08ce1751fd19285313229fca080a663850fec34bd181929a93e52f7491f1328d2689b3a8889a463257acd55587b61be99efab62931785e9c1ec8b89a5de6519e42913d2e8b79fc95706bf8c7ab8f178421f5d2606fc5429d1f6537ada68329f26d88cf7d88769251e7405bd696fa44d5c31190a52713c6a4a64b2157497cf2e2e3e5eb7704a518a46a99176703bf3ad1ca9cf989c98be1c55c4cf76c42414de6329931d368f3cd5cf70cb38311f4bbf10cbe85cd85009d6ed0f6dd478dd2329f0dc2cce0fa5936577984b0f3afa09f1393439133555)
(pk 9 29 0x3d82e23a2dd7854ce85312598d042a398b4a87c6d5b6260a7dc72262ec5c7a504151af11341235f9af26ec6bc41a388f135db1c072a855635e8b34d58822e0bc1813b1e4c754a87d0d78c724898581683c3c295508530f8982b1c2a5579c9cf3b0226d850c8f29979b1d6dbf9747e917d4f4aec15dc1744d16932e854ab3ea004846ea3ac98f4ada63235e5d11af3f49f39f6432eaffa7d88cc0a2eb112c726b4e3aa54628f4c9118da0d09549754e8b05becb86725c187d2a0faa9ef06fcad497b95a3249fa2482bde1d1e93638fea312d5a42b7ea9f5479130d6ac47ad2162cba0bbba5c14b2d2cd23c8651e56332bfa9cad1fc8f972e854aa9b014c977afe2f064bb0b465385e4c824b2261fad4c85804e0149c2e7572394b7d897f2ba432c2a5d58a651f7f138751e72f329b07fa723dc6fb1f29b2abec4c3125a1442ab64c5549dd226da7d9d9ded))))
(br 179
(pk 6 18 0x3d71e357a2f1450c961925e8cc6391f1b87e2152f64a2bf1a90a3d45de98c967b648554d0ebe71b884c61fe8c83192e91f7799c48ecf5e05a7b20d4eae3d41a54baa70ff9b)
(br 219
(pk 7 21 0x8423cc9947dba0b258f41f71b63ca65fd0fc77cc9749b09d832668c8e25f945e995175308c9187e8c5c1f25e650c778bc8e43428429764898c43fbe8cda5d16875f3bb59cae1e913b4e41a7b)
(br 227
(pk 8 28 0x63369e94f91e4b9249372ea5402bbc77a89f4f48f55b321893a571794e9457c3bcb16311ff2723e3a85c5e434292a9764f35f85d1c1f1665cbe65532c8fe9344c3e4cbd6354b3130ff5644fe4972907cf593c58b2163f4196bd741f4282a925eab9741a4664a9387f7d25dc90a17ab4ab1f992859323da2649b39f2ba17bb4857d3954d87a5916abc41c6e427664c95f5f31642916d526c3f0d5977a99caa831b8a4b2baf412cc6f5b0d1e4299f88ce9326194c87b34f2f25de9a6cc0a90a0b25a64abc4baae1dfc4ba557702d651c4744efe1a4fa90e9c24664b644f14804e1a2f3395d56c6069b65c2fb3214bb771e5a79a5467102dde8b0f66933955cad3d463f388a6475fc0da70ba7b)
(br 79
(br 107
(pk 9 24 0x4e93d65d1481f7ae5c514b1eb48c7e44f4e673fa88427648b2a3060593c7ca8d1e3e428433267b30f5ab5aa0f5c4dab2e1f9eac907e51831087ae5d9d7caf2633e646153ceadb2418f65f0c754755ebe69c79cba4f0fc0d392deb7d7baf1a263d7164bb190b663559d9f5c46265eb771f3164b2e854aa6722eb4e49306435f4e7f53aa2890897656d3e5de4c899131f519ea27a4c51ab2af98d3e6496b303777944d53182d65ca4cec4ebc460b1b2972e7d5d33884eea72f0da3d2bab7e48518855327bbe8550eb331a665cee1f5ebd6991af98318b32d5b2e5d2f0c72e1fb0f41974c94a43172a5d335602722d2713cc6c3d846ba6c9929f22a3d61ef0c850fde71f2f5ab44f14accba3e30a3eaa65be4840b677512d8e3e93386f5b1d0e3ea8a5897ee3543ebc6dcf6227ab4a746e3cdeb6a97aaccf2e30e5d2726c6ed30592f66dce9c990bfebb46e128646a1f3eb90a6b4971cbd696677f51f4bd56f39560d47e9d5492b2f3611acc4f05b1d9d69ea361e512ab190a355e9852f43ab4e65c2ffa37518ef4cd585331f08caa44ca4975d1749e670ef7569c21646c7b32cfe62c279262d5aa312d764c8b7795)
(pk 8 27 0x7ac3f0e9642f9753a54f5bbd6d6118a414efe53c4d6605a3bccb23d43365aafa63339cbbcb38466387ccead951c99c16c78995655f9c9c3ab564c596199c6ad52f0d5ad2263e72fa191d157e6b35fc6a95764ab89bbc1f292dc6a5ef42645f2eef7ac4ba4d13b21f4c864f5e5877c4c437b4e3d67bf31602c5e7ad27643f5fd4e9ec23c4ddaae16795567798d749ea5c5291c59f65e65bd6931fc6311e650a0fc8e3d65e0c49996f58bdd52a350f954ce4b53ae85db21fd1377))
(pk 9 37 0xe526e3c2ea98bd5a35490f82e4bcca1935ec35e5e88ea08c17428852ee1e1d4428fcba0dea214f5ae6c495fccc5cc21cc82d7941d6231187e64a43a8ef1472d86ebd56121fab9b8fb205495e5b9b0f17c9c116f63ecafc2ee48b07c69fdf2c31a82c9b397559afe79f942ea31ba4c7af28b98f9d58ab62626486f46e92290fa2693b0f5e4e462421e8c5862f1d47ecafe7710a485c7f1e67ade87d488da6ed1f3b0c8e3d922f438e4d4ed5046bcab5f3f44b90b32a7c5fdf275e2e1ff2ab1109e75e55a470f699149f648e5d7acc5e0576a2e6bcab5250c174294fe11877afd7913a4d91d26ab3ea4d56bf2c486c317906f575185397990dd445b74254e87e5d51af36486990cdfaac6f1e6e677884eebf8dc8ea272c5ccb285f36219463eed6701f3577a591617d90bd381d4ba2e6d317f28143e428499d8c1fdf55cfc08faea12a8c751ebf702885de0b8c91c5e6325a9eca2e653a3e5795016179279c0bbbc7cee1d4aa7b))))))
(br 181
(br 91
(pk 9 29 0xf353a7d44e321fc1fa31dc53aab054da8e0c4bc46952a7f599769fd74fd562872ff88e50a4307f85ccf71f07c0544e29a1eb427c774de3ab8e2f7439ca6cc090f055aa7c93be9f5eee29bed13695d30649342a9e2a6f70fee2ed5af0928c7c966324e09c61d5cbecb899f4bc44eb504594dab89b352e92f498d30fbcda5de672b6ad7a0c1f5747c4c9b25ad43d97e24899a91382010ce4ec7552b50cb2336831fc1ed7e052b8c83c1fc0b899ca670c2f2ecbeaa3750a6ebcef1ba27094d303ea4e40ba5a8c047551a1e03edcae3bdee4b1f023e73c0b2c5e3751c10bcbb17428c0cafd0e653eb220fd29f1ccc46aeed5af23c1ab464008a7c4711765f2e5f3a462ff5bf50a4da7dab3ad74ce8bc557e7d25bb5879757ee287930476b6751e7549fe957468995d0e05a26a339293b47cbe6762c255da05ad89c982a24ed3dfa644edc05932b68d6bc02953b55d324aa5df866bf71f33b70c4b1bc1388caa863428ebdd72caec31d55dd68ac58c7c663b6fc194ad6aa8ba778652e0f3b5139023754107c652b167d2d7aa98f88fef5)
(br 79
(pk 7 20 0x10607fdb88eff1a0c1e7242bb556953dbb22e4ce39d1eae8f6d4b2931fc6b4991d662907c1ec3418c9c5861fc3242bb425fd0cbb6c97913dfced1f1afabec07258581e21fa19798e21675b2c3e4bcc90a8985375e638b22c7f308e540b5d7a8e23271b28306575664b5fc16864585375e3c67d5d5aafe13b76f58437a86566570fe428ef9382cba1525b4c7b6a6333)
(pk 9 31 0x2ea822f2f8bf320a7f11dfa43e1944c9614d46d33190f186c4601fbf6c341afab0a77854aa5f25c9d01d130e92386652f906e5216f4829625c98fd2414b09798dd53189c853658556a2755a5e1907831b54cd62319dd0a0be0cee8b0c8853d805a67ea2619d5913ce8e4495b260f0cab141ab8f477baf680791c6af7bbd8463c62127b698f6d504aa4b598bcc62b9e98c96b356955862f05148dc3e19215472a15eb5565d0abed1e5f318dc25962f51b0dda1d2c90f0a6dcd8785f88de86475bf1c8dcaf0445d9619dc07abb4c672a2b8f905eb28c5cab5520d3d8fe0fa0a182797c6e4714bcd7f419cbbd861769af5e927b21e3c6190dc533cdcfa904041fc2a7229359443d917134c96d4c9f6cacc87cb8d60b470fc3d0bbf84bfa932380564ae195d078ad17c187c328628a0c3eb2850fb88c96573d01d861f0b8045e14c55195fbbc78c87d621662ff36570c8023e59a385f862fdf39336d6ebbc2992c8788678fb52af5)))
(pk 8 28 0x3cf0c7b90f655c477bcd45fed177bd9d49a9d16d31995ad2ce1adb1358987ab943bcc02412fcc99b2ca1cd3f134b3b49705729566b2a20c829b573987fac4d65e6f70e536aeed2fc7904ce6e76e1fd20daaf95f90cfa4b7ac189eaf75495c8e33348dd7f04642b9a936191997c3372d37c83f5b23721906b282f91991c86ad14c38557f428852f15c866abe57e7acab8e618b755b3b2c6aa741176c95c477cc4d17f45e196390d7e0f))))))
(br 106
(br 116
(br 117
(pk 8 32 0x7e15e26b0c84b0d2f2e196187d0ec3c2af78b59dd713f16aa5ebde5e637d85a070577e4bca8839fc538c134f51b791c7a999c6563aaf796efca13bca49181c3e0579b05706fbbf8bfcad3fb70abd74af891c2f3aaed4145835ba7b17f19bd57eb7ca41711eb4f31afdcb6c8e1f908778cd6d3f1aa3c2ac231b70ffc7aa56d3df2f79ff16ebc3f0aa848e7197187fe2787e1541b580e3d6ac0a7c5fef78bf5c69e5e7195baf6f11d6c7c23c1be544347a69f2e95be5caf586ab62577f0fc8c3f41b955e11f1d46d77ca56ff12fed052e15cd)
(br 167
(pk 9 24 0x2544a66bbba9c4a786d6510f8ef6c12b65e2dd38a833958fc9701e5f15eef561928cf0ca4a21517cbca74fedc185229e0c5fd893f27f760f29ed92eae4fe2f01e2b4205f3f53aa4aa52b35b41c328f2f9dcb6af2bd4c475e307992d3874428214c954d2b0a435461481caf0a6da0c9591cd6955b7bd461feb852aede0d432928ad70beda8d1e1aeccdd476bd5bd4ee5f1bff9fff253a0def7acb77e24db0c8de1493e7e0feccce8d70c5599be47ca756a0cfeadcceaf54de1fb5cdcfe5ac4589f9d3784fa74b87e150d2b4be331b856c74b93f15091299dfae5e0a49afd7bf05356bf5b17afffe03c952f4fc32c3d7e8b2a96e9c5ba7279663f378e924b956df1b0c839af5cb6a22fbe54f53bd64fd2e178fcf3856a9a9db1459f3421493ca70fcf39ac4f4b9d6fe3587e2a17ff8eadf9669b0a70c976f9596659db288dc3ee557f1)
(br 172
(br 136
(pk 6 18 0x69f73b91c0725b79a7c19ad5d257954a8def17867ae35d6e8f88e3ca1b69d8e835f38dc5ea9ff373f9)
(br 168
(pk 6 18 0x12d8526dbbed3a41e77a9c97ff0ce0f6c5d4a74b9b96c49d3d7f75e5277adc5329ffa5aef7a084bbbc61417deebd29a749feb6b74b18c53458dca227a0dea03da449e2af)
(pk 9 32 0xb701f0671bfc0233a8ed97c8b07453f892f54b1cc451bbd40f354120cb7c7e44df95115b6d06e26525ab9dc7a8eb35fe835b3beb88a03d6f35470653ff48dd6c424bb6bfaf1a8c734fdf255628f76a49d55d28a029ab3eb32bf14e93896ffef50cf0cb77bf5cd76f20c9b7c87546b67a9dc6ec316fe52585e25f6bbde69918ffb77c81c14ab866f56bbde697cf5e7b9152ab6698eb3ea95bafe1f9dfe49a73768526e14ab9367a866a9a301ede14a9c0ed735fde6907cb1a6d0856bf948dc7ae191649bdaeba4efff5b9d2dc3337e752e1957829a15999c79b979ac30a656bb4cffe13f8ccd40c93f99566353bd7ff78330407ce91d50e39eb88e4a6ab0a612f0e53fe5ffde9d227ab8ae4bacdb986f7f492abd4ee4be9e82279ee0f0de7e1f81c9a97578f506552670eb625f328d41e05cc9f81dfe7feba9c57772cd5f0601fd7894e5d66028eaf9b411cdd7d5ab46a57b48ce2ee544e9d3fecaf61cb865bf53813fa832572fa0c0f6f02e637a536b8293783cca4da9caf690cd546f9f98514e4667cdcd7f2fff8aaea14d05ae5790e6fc44d67318e61d29cd99504072f9066ae50e9dc6e9588f3ff96b)))
(pk 8 29 0x6c553cef1f7b6b71cc3e37492a9c70c3d64936324468f33faf1a3c7a8c9a8296b1235c12a5b14d0c9bd7cc3558922fa39a4a429aacc9488dac29f91a83ccfece9acea8212158e69aab26af81e5b278bf230fdf807af9368f0932afce3fe57223d704fb6553d5862fd1b5c5a475f9ddff060d7ae36945663367d868269d1b4fe28f55bfd8ed899c6b071aebef77c987ff2e6b9f6aef58d613e32af2d99d1e82a907d7c330e0695c3d7c52c71b695a9d8569b79eece2bb58658604fe36cd426c6f5709f7ef8c2b2901c6fb70a74d875a4ae083f0707caf9705fb6bcf14115f24bca961acc321f2b4dce2969709049783e570cee9ef5797ed27f9a97e8ef5ed))))
(br 104
(br 117
(pk 7 32 0x399531baf19f2adc095f16bce50e3bdc8fa951815da7a6fb38e6f925ab4726a39932c8ebd05ae2fabd928cc3f108f8f5063999cba1fa17ac6bbd4dc3d7bf140ab892d6527458b43f2bd929eb3ea508c96c2a7ac969719be4d6ad754d71deea9787becd0aa5da053d108486514affb0bced4a906dc3a8a1ab3db1ccf44b2f98deb3ef5df25bb32b12c95bd4565bff)
(br 107
(br 132
(pk 8 23 0x7fc90bbdf5a27acb1d233d23c1f5fc7d3342eaa8b24db0266895936e4c1f5dd705cc67aef96e9c48edcacada31c87dba7ac750bdd4ed7570d6259c754c71ccadbf6cd40d7fcbe7aadb601456fa485fb7234df90da9a35dd2c75085c918abd69212aa6b63bdcf5be46a1d23d2e5248f3e9b5d163507bb504278f83e50afdfcdf2493c6a6e698fc253290fd1e2e2e97ec815d3a6d473b)
(br 167
(pk 7 23 0x29d3bdccaad492a81e67358e68f1a865ca370f8bc41e469396eb5ba129717c0f722fbd62f4af5c5397656557544991abcd7a323c2e8a01358652b2f9eb1df7f4b925492aff8d75b722fed3c7d4f2e3ab561fa0c32addf)
(pk 9 27 0x18edb751397c92a08e620fe6561a99c9f2a6ae12839acea977b9eb496fb5c5f5b192a5e3c4f95bee4bb1deb174b59a9af272fff3340efb96d7c2b6b9237acf93537ef23e56a48734919194d4558f34c2e3a5b823715507aea32be766fa9d1614fe08d16970fc6e5f0a62118f7e683f55d08e52b87d335552f7f6399da62a53c9ca7dcc2acd4bbfd78c4277a4edcc5cdf6bc18f71ad093c93a0c4f33a6a2d4f2307cbe41bd677a9d52df1cdf235491586d0db425f5389f64dabfa0ecea0cbe7799c2e27bdcd6a9ab5231cc25db9215acb5e562560aefa4e69f56dcdfe8b18cda8359b60fc8c4d890add512350eb8d41e1cb7f41a4874c76d052b053c75e52349a289eff6e6af37d265e5689704be079bbae0bbd66b35f1cad9330a14a5aadfce6b6e87cbe6a1a8929cbc2f6b9b8964adb590924eab13d4edd1f5e524aa8aaf9db907c1bd68969d8da446bc954e64c4e95e56cb94eae7fd6460e8fdb07c4b1c5b4b0fbd649b396c645396c7684a15fc24333b4d35257044ba6a76c7396987d2c734199c32825e095c9b706e50ac73410fa857c9da8436cd2bd9ed)))
(pk 9 32 0x105bead0f9de2f277da5397df65751a4d8ead2273b238bc75630f47e09139b6c26d3db9592c492492eb72bcec5bced2b7290d1fee7295ad2496201095f682dd1cb386a6b1234cae12ac90cbb3b41728dc3a671f3d8990695c9c5e0f003d26379b5a673d63b9626bb6f8bd6ddaf50c9656c49c6e6bf6ec9762637179647ec97d5a2f4acf3afa856837d804664a5d16cb80f570bee4730607becba15b1b7c174ba4e150e708d2a9710975ca0f0f86db603eb668f5866ac898fcdf239131f1798fde07eca5cef4116bec828fb6f78a46e22650b191eca769524ef2976ebde7d2e42b6f95c323a0436ed3093bd8e7b13268f926124f97f926e9e81f89afb7323a84ca918da9372195587554b76726bd497ae44dae97614aef76399c2faaa9eb52afb1695b267bf29ae972b7dd57be938b75f958a79db1d34ef5595ccff24ecd41625f569ae3e7b1335f949bbe6bc983fb9a4eab72a10cc50f64e079da29bfa8d3b31a6b480f2aa4c968326a7663095f68a2d5587e93d699c44c89aa975f2cf9c9de15168fa4c6a830fc49eef507ca79daac5bbe3bcbcf5a56ed5d864cc4ad4fda833597d7f198a5be123549319553b49a2abc76bd4afff)))
(br 146
(br 117
(pk 5 19 0x27ff40a0109768d4c6e563a4c6fc50eff6f87d3496b7)
(br 125
(pk 3 4 0xfb13df5699cdf19)
(br 107
(br 136
(pk 8 30 0x16641b691b96dafa89f32856be74a8e6df7ffd4d17d0c29122fd186fee41005e8f8967a41200afa8dbef7274954d83ec625876ff26d0732a094f174c0afb90cbec729e8a1283f681512ae5b25e741c6bd36577ba5db4a9940a3996f4d1348c4ea2d14be1f12caf4e3751bb4261c54aa61289db3913aa34fa87e5f7fa2895b7064c7553a769a87390fbb5ee123d2631eefa4c964db592b43849acb7f5a6ff4d2bd9)
(br 96
(pk 7 19 0x675ca84bbf5e8dc7d7a32d37267ddd895c3e38c64024354c9b37d3b4d24a6ca733b0b2b18db98684dd3d3a3187f165692cc6a9a9cdfdca7124561608ef45894f73129cedfe9b266e865878490d5326d27461b1ddfaf414fbab55326ca7876129749674a2934d898e3162dfab7c4f1736ce84853568a899eab4e4ab4dbfcd6d84ed436cf4d9)
(br 92
(pk 1 0 0xef)
(br 40
(pk 6 17 0x4f0c956df4b9324cb12e9a7d9edacb7315acef41907848ed930924d5a876e6ff92194adca9b3b0325225db33b62959bf35298c6938b1e6d3b29c3c9b23)
(pk 9 26 0x56fd26cb6be10b95195cd3fddcb231464e2eaddfc837793f29ed9d572a48a8cc157ddf7f9a67db73b116b4e5077baa65f1ab7e687215b63e0ab192afa960f86ef5da4b02b3fa7411df665387d5a7557198bb7f7287a2bbe22c8c722b3b2761f31acc1adf1995c2a93a6ff136df9ad653c592b63a095cbc65fb6ed256faf495adbbc4fdbf9d291bf6f7a4723e7d3be8cdf9a1dff45235d6cec5bf71a97dbe6303d2504b73b63bb5928b6956ee740af72195ac64b6983b04d33d078543e5763bb5c6518e58cbe92c70ad3bff2b4297a3237ea07cac3727a8ca1290acb62ae56f96c64bccecb62795e94d09ffe0dd8d59e6c5f1efd5fc3f7fa469a9dbb49dbfa6093f9584eb18f414a755dad649daaf4d466fdb5e34a62080a7783f7283f6d81e2e6d0e5b153590c3b578d29936f544dd589b1f957344a7879f58e63371df531c6a9afdb33a0f4b48d14bf83b562787e12a6bfd0e939245495ed2ac1479d25de0ea196ecd6956ad48e2c6fd5a7e1543a469da4995074590c0a8b461201628c873bef8c2b5fd8e6ea4aff13674661276e9a8cca05569ad140f5793)))))
(pk 8 26 0x7d3d219d51479348a434d26b46b0948d536e8b578cbf2b3d8989b57ef13b7077146c4ceacd3925259de30a64e03804be539a907040387316ad24ea777a48d669da6a5fd0a47c918c83c3d77a2ff9062e28db3badceae59f8f2b20796d2c07b593fad63a09e85c5887d2432ae3fec8f55deb15c5f7a173d63715e267feff68ae2cbd7b9366c52ce6ac58a261f7683e69174901e69df97028863f))))
(br 158
(pk 9 32 0x1783c4f5fc29a4c2eb36f8d53f1480f3367cff5977867ae372bfe87c7ab397c9592f25bc4fffcf58ab1c7aacf683afd57965ffae051f8179731c12487ac0ae4f7d36ea4d9d7f4a3cc7ad1b8afed33857e99797ffca21f0e5541e9d95656c9d7095ffd7338bd3b7b9af2b43411c9358d3b35cda63abcd78224fdad15ed8a0a4d3b2f1273b5f0f86d7dedb22bb5c92d7ff3d56505fd22f3d6578af118e826756815daa914b7c5fc4af3d46e1f095f6ff6a8011cabf135505d79bc57c8c958aa3c723e6700d7adaa59faa991ebe1f495e4935a573d75fde492cd42656980486a98e6dd67d05ea7acaf592c95d7948c033b4797c2af7add8e670fd182fff4fced249bf56e4abbc657b1cc7126c629ab56aa61fa74956be13e7ffe491b5eb07ae4b963e14c72f1ded501a9a8702bd6515e39724e7d3953d5b75532afdc9d3f04687136a79737eac63564c97357e4a1465f0a7d22e9972f25c5fda4ba4d7c722a26c976ad687c0694fd5e76c8f77fef93bf8d2713cff26ccebc66317acd365cfa33ff648d487aa643c734f33a9c861f47bb70a4b9b86e9776d68b83abfea9af592e6edd7b9c7f50e9f87d1ea997c2aced1f148ed8df332d)
(br 164
(br 125
(pk 7 17 0x89a9c5dda6bd99735daa3bac92f86f46a948ee87595724e6ae7493d4c77933e864977a5743f11299780e7ad4c297a9ad8b0ca9eb92723339273e61fd24d299ae5e156a7a66d017e26c69eac1acea6bec977a8e3b9d90aafa9abfb7d87b14a6719301ce2d517b935dbe14c8dc4aa1b54e67872b85f6b1f1a80b98b574c78523244cae6bb7d4c29597259179f75d29b3b85)
(br 143
(pk 8 24 0xa7ab8a72fb4f5786675452a370f8d203cd2adf49d43cc8dae30ca4fb2b5b6bc9c14fff68ffa72f066f41e41bfc7e07c15c348e9d1efa239b9a546de2db9769a4fa43f69945239329df62653ad5113226078ac995689e740efda306429a136386a9bd09e558e61d1a99ca43e8751d3a0fbe86f6f4cff7fd5232887cc355bd6b0da4aeba56a9d901e7fb398d64bc0ebdf3a6703f0bc4b239ff3fffea91945b99c64e836b9298b8e4559a6dc7517fac71c6df769ca564744cdda67d13fbd25537d1f86619cc39d88a22e2394c9284922f6c07a8dc494cff72ed3545b0e493580f9fc171f0a96e16c9592f97)
(pk 9 35 0xde6d1bc10fd61865f18b59d41b7d2e0f1acf2ff0dbae52cfe7f8d20f01faf5603cde3e23f68bcdf30c1e03e846a8f2a7252b0c9dc5e6bec4d3577a4fc5e03e210ab4d0e52df28a0d2ed62d79b39079246f1f4addb9d34e14ab1f80db256e350cb1cda0c02343be32924d87565fe5c3e0f3cde745e95d3a6a953129fe7362562b5d6c29d4c79291c9794e19397a3d3792627a629c0b98a9fdad8df46bffa9484f7a2adfc3f289ce1448da797ce919c1557e268f30f6f53bfa43293c996ea4c657ea6c5ad7d8eed1bad96e9cdfc4664a75542c32d8fb4c6b5730fe08d2320e6c4cb6d7453fab189389b38919bb0ce542677a29e26923a2261969e0f3316ea4bc92de520ab6ca57f2ba4e670a58da69fa3daffe33a4e2c54148ad18523bca28b48d4673256e5c6aa569217c1e8b0ea3c552ea331865f6c8f54e9db0d2b1464adac8b9f45b63ff29cc68f26c761bb0d1e750fa769d2d61e57c631cd275c0ebd0a7e87d24a76b47ca8a1fb64b2b659faed3d26a86e19639aa0516795eb3a929d87e8c61adbd07d5d9c511e8a98dfe7f9ebe93cd76a8f4974fbaa8f48b34fdf291e9594ba9d1e591f0a4dc1f57c407)))
(br 182
(br 92
(pk 9 32 0x4dd3d0eed319aa17abc57ff3d6729fe1495ebc6ff6e6febd3e92f27a417571def8d8ce5591f2f9f812f23deece1ee9eb2de61a295dfe928f4397ccefb1631b4f3dab2ad1e1f079243e9d95629d3c6d3250ab5ca25f55e203e7a61ebb5926d8ef31bd68be2fb05d9c63651eb6f5b863dcec93a6f197c0703e266e669fbe8a93a0cdfbf8f6565b9dac967fcb6ce0f9e4fb0783e5e3db7a70be0f276fad6274af4707bcadfd72cf97e8e6bb7d9dd866f31a4bd6288bbb48f672f91e3e319aafe9ab114732a97de87d7687491085f4f967a66fabc7d274af2f0eabd7d781489beab8510ba49bcc687e2055095caf3bec42f3c8df33a9d7fb54aaa747815e6c1a574961a576e23f898d2b069bed59a728a292f59bca1f8c6bee62e55de33958dda6b97a56052ba9d343f67de33a748ef597fbe37bd4267288f22e4d1e594e25e17b540f20e174705ff42f07a85b14d24e1b5dca676b05c7bcd6aecfadd6dba653381e6ab0fec385792b7439cc595bf7238f90e4ac0ab2676bb5adb62b76e9940703e26f5)
(br 80
(pk 9 33 0x339ea576183993ff7414a954cc47353ba3caf355e8f57c6b1f4ec3d21afeb8f4aa7d4a835343ed729924fc5c6a95e821521a481f2614f06f525277ac355ea6be9e3f0ccd5ed1aa6bcd61a485d76772ba9fde35d4f3f4ecee7ad24af4dff1be9a95aefde9fb1d86837fa4d93fed8fac67fefb751ea9a72bd6c526b67dba49596f9a8e6a9ab834fa4359596e765b7ac3559e53546e1aa18ae0f2fb4c3ec7d949b7d534903f5c1f3c91cd8ed3dca07fb88a6a57b4f03dcacfea9b4d9d3e929deb7be196c7ca7ed1a7af04c3df4cd7879a70fa09f4b4d148bcabe4d9f41e0a42bbe159a923927d01ebf3f12bf8d5e4fec81729ff37daaf4925b7d1cdea69ad3b769a78f94326d7550a5fe7fab96dea5414daa936bb38573197e3de6c923e9ac307d5e6f9a89e9329fb4f3704dfd3e2bb382b05f7f1)
(pk 8 30 0x5b03d4febc4e4dee9585224af7ff10287e399ea82ed01ea77f9459d6e4724ccfef06bd726c7376c4f0cf7af80f69925ea57a9dfd239aa5ee5e358cc5e8a41924941d729d54e36cb695af995e871f73d2fb5caeb66ba4aa87e6f99e748e3d71538841adf35fdea93aabb2bcae44d55acf743bd419814abee5f239eab691be91f479140aed2bd25fd2fb75e6a9ea82127bcbd6cd430aded3d270fd342528834aff7b4dfd241274dfebc0ac7418cc2bdeaec4f45b1d7f4d69e2993586c7ff07cff0ebd63be35da4df633a71b9c1b63d63a0bfa5d78be1f6bdb056bf9118344f76cd1e9a9c4cdf60589914f7eba6b3bd61367a5797c3e6bfbe46df61d903dc36b6ba26092f37deb0299fdeb69f8da07)))
(br 86
(pk 8 22 0x13f0a47d3b4adfe82ed2b8f52b31edbfc7ad5caa67e28f15e4c14e9e47518b5feb6323d63f1e8498612d6b747cb829715b7a9731d6ffc5a6f3c88eff2b8f40f63954ce45a92235e5263ded2476cc757e2ebc07dbd58f6c80e3d0c72433c56caf2f05fc4d6673d1a7f1178b442676f91dbc9355388fdaa5e8205338757922343aad26192db55dab74ba3d52554ac1f3d1289bd4126fc54d49c57c930ec8df7969a4c2f7aa3cb2c6450cb39beae5523e57ef)
(pk 9 26 0xc31f090ba8d8e716719fe85e0f3e81eae1787ea6603caa61c7a49ab560ecce5b1f09048a7bd6ae5917d485e88c0f2dccec3729554e7ac2f1f6b07ea768bc7824f599ccc8213e179238c92f1eace318fb94df2d51ac8d88bc78f504ae091f3b80b9e1bd603c5efb3b28d543d4bd14ae1f2a80eb7b6e4a2b8af6e9563adb7303caaa91cc5a0bc7852d5592d8f9ed5a530245e3ebe1c66fd0e814d63583d8e3d49f509dcfb3b4acb7f786fb4e3c5cd68207914a52b3d6656702ff56ffea1eacf13354731c45c662beccc94ee399eb7a05ceff56c7db6f53bb203c2eb33638e8f2dbd3b89bcfe7acfb3b0d3f7de5527747243d47ae749c795e8f4cc0ededb38e3e197c9fc0af928a61ada294bdfae524ad9bdeb15e66716326a76ae5548feb948689a2a853b3b9a53586a75b8b5648e2e1f64b583c492f0bce2377a829bf46b07b954e551cdea15d6552fb26db1a4cc2f7ab7303cabf4d5872765b7ae8c03dc4cc07bd4c3f7b386f1d99c5e5503d0492d63e495f13b2af16e663539bc0744cd26a90d040f1982ef59743f1f85))))))))
(br 183
(br 92
(br 111
(br 136
(pk 8 32 0x1f4ea75b29c5c50e3a43a6d6e495f6336febb9136d626f7566c6f57ad7bde2192de6f9cb23897fe5b053ef6937dc89c92dd1812b965bedee2d5daa40aed6e9969704f351acdaa40aed44ccb4d892d8eed647439bc4dfd1c8bad7815da7553bdc7f01a92960ecadff8e12d942e0ba8f8911aa53f538be5963ba389e6329e13e87cca36f3de9541638ccfbae12bf7cb2cf9cbf9d9a78f49762626fd71096590ecd9131fd5cdf35d072b7a0e6df149438491d32a72bddaf75af63e18b6af16b4f8490cfbc35aa0a0def6b87f2f)
(br 168
(pk 6 20 0x1e02a656e6befbec7d7aa595ceb53b256adb621e052d10ae35272be43ca9f4bf866b8f85fea5cd717fa84a7af2128b58653bef6bec8656f9842fd7ab724beced04e43eaf)
(br 192
(pk 9 44 0x2dcad8f377e4faaeae69a1f16bb49b3ebd4f98980d56be9e8cdda28abd273489d8fc3075040f5b9adf1b93e67602761b743e4d9740f5e789eb3eb77debaad4ebb0ec39b6b5e05319d50a39f785fd79d9ae8795815d76b17e48e60ab982a31c38904d1826649ab7f45a17c4fc9253d4822d267eab8f79bf5d0c2fdb578f43fda51e394eb50fa2cee5f2d937c4fd25b1d5196d5e07935d45b9bbe06a6cec9da4abb3938e191e8628fedeb5b9e5734edf6822d3921a69256be5835d365f779a752b83b96a30f9362c8e6f3efaa8983ef48f72548a8f5da24216da19afef2652521d6e7b4e26d684b2c2a2d3d3a87ce5ea24bd0fe184dd397c3a07a0bde7a42a8df7e53b3ea1c825a517ca76c303c2bbe0732c4715169af13768eef49b2bcbe7ccac7b248f276b724ea72f9adbf3e8a36c7ae1b89c9f69b35d6b34753edaa6bb85a8f8272a3e767cade59c56c7cc34d4edbc5723add2b61a3c3e7b4e2dfd717f804669d91dbaa7394ac72f58efb2579682af17)
(br 200
(pk 7 28 0x7d8eb253b259f70ce42aca4937e1c3a43eb89f3ac9657a56729d9c70d8ecb29c4f935af8605769ca3f9d4317738ceeb45c3df78f248f8e5f6d7bf0f50487fd787619272d5ae2c73d5f8f47d7e3c3eb713a755da495d342500b750e83a76050feed63a5672cb2584b3d4f549aefaba07d2bae2f8e8045f921724ddaa41ffedba6be18aed7959af0f13)
(pk 9 30 0x10e9dbee0ad7bfd8e63db3d4ea95af27d050ebb596f928deb0caf3aca787c2762e57b0a42fd10b4653d52051d5476d3f50aff56d95dac7215ae2e39add6a4303cdee227c9b3ef6b1d3f544eb4d73d70c43b88cdab9876bc9336ead2eeba09d546c702af847136e75c0add54994be757a21ed96d7c339da0edd413d2eaa4023e35cdd61c38e68283518173d2aa941d1eed63bacfab79617eb44f9d672ae6a92b805ba8399504f7e40bbe7e8933ce56c3364702bfe1cfa251e7d63768bf132bd96c395b8cdf5b6ba3c730fa6a569611c97f4debcb0dba7594f925d9c4af38ee6a334db1683fbe51e1986f4c395866e33b37e0fb8ad3dd1353ed97c39add723cbf0712dae83ae88fb671b1c8e435a81e8283beea45f959aecb25b282ea34785bafba6fbd2f185c73135b8fef91e89bf)))))
(br 116
(pk 9 27 0xae14ef5ed3c9661a27a4d6add1e12cb0fa8e2cbe30d6cbefaed7a91d2546de7c925f28f2597c663761ffe78b69a95d3bfcaa471707937cd2f135bdeb29c84f93d45ecfb954f06137da8615fec114f763741497a18e68dc3e47379ea14494ad0e557a87cf5837de5bd70fc125f2cb5bf6a0d1fe6b3617459eb3790a7a8295a9d6babbb9341d64cd3d54b954e3765805f627cd3f4fae3258bc7af588b368c56b7fbc95b61f57833cd3cccf14f35738c965e4bd525dbb8d669e5ef395893e7f2199df5fe8e30f84be56e8353a48bd52f47a5a0f3fdf2c33fe2d567cbfe29368c2fa9fcb6fa406db512da6a2e49341a2b3fdac7b86a484bd63fcc50627bb8a75ff6d24666b574103c1bdb5786e92f40f4bd7f9dd4f17a4beb3e675e41594643e50e84a59ffb3e675b1ec9951de2eb809f5b35a795d06775b920d67f38d523bbd3392c131e14b3f0c5f1f01a5f6b919e7ee06945fe7af36b8baaf1)
(br 118
(pk 7 18 0x19cde82b37d3e87fde0f99efb3cc647bd433ff1adbe21db3d7da735c16b78f2df4acc68b92a747afc1e7d56a8cf7e44f61f579e63d17095b3395ecf3adaf860bb5cbc7584b9576bf32cf71f59bfd5d6a6ffc8bfa7b651abdeb)
(br 114
(pk 7 30 0x557d975463c6630e8145f24aeff0fd0682f90b41e721fc337a03f5dcab56785d6c9af8c9b6cab332ea463d6b0a9ffef2adef4d1712c171f07e76cf552df2f10579ad7928515f16256e3244a7fe1284b3cab1767ccef7b943fadbd47c87f65bfe285ce37285715fcfe4f5b6b77da562fa7)
(br 101
(pk 7 26 0x6c9390fa7630c3fae44c1b3b430f4cd0f4c384be9262c4d92af15aafff2cc2503c3fbe10f5f3e456bb383da2647bd0bbdc1ee76ee6ffc824f4cf90cefae579cb3b26efa0deb0a3250e77413d64b33b3e6bfd7f97f15d9af7efb26cac8ea7)
(br 123
(pk 5 12 0x155f3f29d8749b5af3184a2b5593ba70fd1e77)
(br 167
(pk 6 34 0x47ef81a4937c352a4deb8f1bcd89fc0a2b07de7568e5ee958f37dd45d2f768c0c190b9e9fef72a2c5f47a187e1bbb8f5ff8aa8f5799f89af6ef92549ba705dea49bb16a56fb)
(br 146
(pk 7 19 0x134c72cc17373fa1abf3b8ad9cda0cc79e494399dba6e6797df62ca3397acab7d20deb4b31ff83af386324ee511dca33467ba4511512d74adbf3e328975ef1626a5a8df5eb60467136f8ad5052b)
(pk 9 31 0x16ad7df728b97c8e6741418bcb5c0a8724ac747f9849aed665bd477575f8de6b6595e5e3e3b657b19f4b7133ba59ae35a5aa8d7bf18c9a2be61590c6f5f2fc84cfb5ae98ab6758492d968380525ee6b0e6ccfa7288f8cbfafef18daf56187e6c672123744e139130935d7de6c3ae631ab4b57bfce1cd735cdcbc67db5f9c8dc5e6b5782a5fabc936c3f1797e763de4f5b2b97e2f5797ceab4fdf2b46ba71cfbcaf45974a20736ad6f5d233fbaac5e0adf948a2670954a9dbe572bc823fadd982b2ae3ca35e36f411b956c65ba9fc89b396c3fd39aeadf796a7bb9551546e2457978b9e64d375e5eea94a804cebeaac54e8f2dae9578835faf143a8257771f113478f3a1c76da0e1583ad6635e5fef7837fdfaee597f4d792419dd15e61d3ce8f45affdc1ded2d9ffbebc8569dbcd15255e2da3dfe631dc330cf7fb4637946d6faa9538920cdf1244d2c0aed7d51aa486f76ec116d252f1c18d364966a48970e7545bde32bb892ee7ce5ba328c7ccb12ae2bc0dfad721945ef5aa097bd7c48f439245cb46bc9b7)))))))))
(br 64
(br 116
(pk 8 34 0x15d649a51acaadef5dffbe35d259510e97c3ba2df1d92da8bdfae45ba954b24f149ff4eb36184ad6c599c96b306a9debf4866bc11fef5591ff65dde8b3ff520787b077e372bc13d66ca7e8b7a8f4b3ea77bca7b30e9341eb7fa771ea6edd2f87c7d078543f53bfcca7dce9c62d5b596ee19f44aa62bace5934a78aaf2cb96563d59c7adf965fe770e8dc86c32faa6a77ac7ad2c4b35d4966085741c57bc3f7f8f5d95beb87183c0787e953aa2834f59dd06a3c32b95eb2ff411dc6faef426abeda29eb4ad067a672bbfd87dade7d67aedee4d21afc256baec0a6b15f243afb0ac535a5b8a31c18ee9aae7bcdd46671dcea8af4a315e6a1ffc55bba59362c4dcfc9f92cf5ea85)
(br 123
(pk 5 14 0x27d3b168dc5f7e17cfd14f73ca1c95fc92c87fa41ef91377)
(br 122
(pk 8 25 0xaf114c5de4af289a8c862e7a82d70bda9f51c47b679db51e514ed048a3ccd5d83eafdf0c4966f3d47a1d060c1f632d4547ddfcf20c777aa1412198cbc1f1f8dfd74188556b51e4c62f67a2c2a56abc178f21ff83f7e6f8ad45df1f6921c5e826725a3d7efa4fedbd40fbe99d9e513aa0a6ef9ea57fbc7a1e66fc8ec3fd95c7324a43ebadcf5532b63d520132b74a999f0e39addf279c79caea57bb44da19ae92995c8eedd35dca1dad8e5696dcfb8ef6a6b91eae18b3ca7e7e39afd6e8763cac3d5fa692554b2dc9bc7ab75ac72bb76263187f1bc7c9b6ea3cf4ee95c91af0f04e5047179aae1bd5e3cf790fd711c9aaf26cf58704ff0e1721ea902bdc9ecaf3d524741ce56082e792dd18ee170e76a92ab1e5059ef4dff9fa7d97d9)
(pk 8 30 0x5fd38fb35aba6d6ec75b4be3197c7d26fdfe32ffd2b7a92b1f926d423eddf8e92b860fe5e65d1d9165ea9ec4acf5ab8483f643f9e443bd7e83d7edbae55acb2fbe84adcf58a795bffe4d2751787c2f92370fc87835e8bb4fd6a8f1cd35f50e95bd5fe7ac3cfca483629f259bf824947a9d053b0b9eb1bbfd15dc414d61b792b7a3c8bdf50ead454907deb25abc3d74eb52faddf51e170a94586ad49179d5069a44ec87e4b4fc3e772bf7c4943d68bc96670695cf4b32b26ffa297ed26f8f9bff255f78176f9536f2491f5a6fdb8b472f6fc16c797ede7a6b6f87e823e5b97a1eca28e50ff450bdeab6fd93d069876a8717be85d15661523bd6ff07f3c92d3fd7))))
(br 71
(br 107
(br 163
(pk 9 29 0x39cfd0cf4994cc4f6e61527e7545637ac8543e3e7a10cfe32cc9d1edb49d8e9248788c6e10e685c7949598556b4e9e6c64fd26f392a3ab465fcf82fbe4d1ca622edf3ce9f8a6832ca3ca189a641dbc91fbefa18d1db19d5187f67ada620a6f3a2627a0ccbb6ba5b23f7d34794103c3d77f9e47fc647fd3ea15263d617b228f3e4356b3d26660569d8bad81e6309fbe18d98ea8a89fcca7a4fa33991fe4f9f889a5aed582e0fa4be3056f4966e37cfc7abe394f4cd2495ed937035e831bd13b693bb24d3c9264e862ab4d13d130ccdaba4d0ba76b2834cdf97e5d0bffbb81d2ecfd32face02f96de0ee7be3439be8537cdf349abe65c998cce65fd09fd2c1d07f7c639325a3df6b479ca7d9f788f1beb5569f9dcc63e5d7993f7a9254d2d66c9b1bccc1f3c8f45c923fa4d324cfd55)
(br 179
(pk 1 0 0x95)
(br 175
(br 211
(pk 7 24 0xf989897ee9f84a642f0e016e9951e47b92b73e39673afd1cd48cf46c33e40979e263e1d43aa99d6e3495494f32bdf1c6f8fdf87f03b25f2579d51ea9519f2972606b7c6f9faf26fc94987f4ed8657849ddeb31cf5aa64367ceb31e4ca98f5f9959d48c257961a35e4d1dcaf1f31bea6457c08ceacf8eb372a93646bccaa30947f990ead3395e5e2af7d0a12ea4f96779daf)
(pk 9 23 0x3c60d514c85d3b079f969fbe23dbcda69e92aa37c8e6efcab28828df50467e99a2fafd6d72a76177713624cf57fd0bd69e39262df0a9323da6a7ed3c4feb47f15cab5326566fc9fb3b133ebd67d8f549245e9a25bd625b3d9f568dfee3843bad687f1f2fd5a5f009d2d0e75fa2acc44fe0acb0f8c68541956ce5733a931e905eb43e5777f920d1e99339953b5943814850f9b427118020b8c61de626f2d8eb5e75af2a98a08c9cdd4d0e3a27375a3f8a7fa873e541193f7f8eb1caf1411a9e7679cd28ec8a08c7f0750fcafce7d33e7d87370aac8873746bc377ad530f5bf38fe78c4b67a763e61c797ec7a93cc48ff7e71f9d1f7e7ad0e3c85dc817f9cfcf597ecb91a767d4feb499ff1ebe51eb8736e9f05cfc08aa6585057e404f0e6721ffc938f3cd93c4b33d183b17a3d964b7c816498ec46af43))
(pk 8 28 0x1bef4dc5cc6b5e154c87c6fd98bc02517ac7aff1fa453f8c1fb23d1dfff4f8ee4f81aea432a55f24a987004f53272cfa1f74df9730bd96724b43ab4cea74c84a9e5395f34872bcce2f7cc9899fa1fc1a670f9c9eaa9be0f133fe0106a9c2e56baa56cd39c310d4e77e51ebfcbae504efbe57e5525a1c122f2bc7d469a4d42821435ff247f2119c99e54fa4b1277eaff418ef4e64a43cab1fc2a437a2593e33c98f448f58f8970e554d3e9f64c243fab9c924f58dea3647a7ace4a7178ae183f9ea142ebe7ebcd86721fc1fdbcbe1d0290acf0f80cfc1f0aa03fce4b0eb43ce38af72a305fe9279667d74033b))))
(br 167
(pk 9 30 0x1d4b50763caf09491e4f58bd072b0fc42ef927fc6f33f7d277facc3f2ba0c867ad86125d2cbd67e61fd956aa151ca691b9c90c85b533956fc4aecb0e64757bc92bcd62d54d1e72b34287c2abf1d5eb248924e1be4ae6741a64867ae9f18677e569f493effcf54f6f793f27e8e579f65e5f0fd383702acca7d861f4187e552bc93fccd0f27e0eccad43e72cb7c856ab5af2e90cf374e770a643c99150544b7c33550febf078f59baee2f3a81e370f87f820e77dca958eabbd97f91f242157cbd6639569b9bee53c8863bcac7317acc3e92375af0a666593bcfcaa179e7598dc5a1fa1af3932e7d55a550abed6e923c91f3f0adbe0f10a2f4fdf6551bcc9fe0d6787e36854aa3d2b5e14c9907e182d42a3cba3c855fe14c92a49eb6189b431defd6d598dc3f6a4fdf64751955669259c383d7)
(br 197
(pk 7 20 0xcb267ecaade03def53cad04ba4cfffd0aafc9a3fa767fa56bc84b0c5e9da490deb44ce4428fbe4a70d6ad16944259f3d6cb72b799cee43999f9354e9f95f6c57fb2b568483a43a5db05d3d80f14d6d3e685130ae430fe89a9e56eabeca79f96c7c9fe9f2fe76a37fa0d9)
(br 104
(pk 7 26 0xb65aeb9bc5e6ba149dc907486b6c75d9d56b2b16d90ac8f4eeca846eb685f5d8ead16aed325aabc5e1f3395c2b53bba69ea6bb4965256a07ef872cb24af7498e6ad4787d245e571e35dad54f648682693d47f10a7a95ea73d63d47f39ff)
(pk 9 40 0x590ba6a4caaa919b0d3b2e81ea705ff604e39af243de6d3f009dc5e95a1af24a6342a765d53d94927b34fe233ecabe55221feba8be1a3bda87f7bd34a124bde690ff356af507f8208e5f3187ed7fa9590f4e43831bad5565d2a9dc2a69079655efd21fa6c9a56a824da8d864b33bde20d0bae57899f65b428f5337d1ea57cd32deb7c85e7afbc33a15dc37fd618bc6e3c9dcfd2a71e3599904742a56773d68f1bf987046f55f6496c966acba1f85e67f4b3131e56af7ebff85a84be57e91787cff4f6852766657a0d94d0cc1ef78a7297cad4830787f3baacf92ba145e172bdef3d61f3c8ff10a8e5bd587d6c2a8f08547174fcff772d8fc4eada4ad8defb20d5a955375dc8e5325b9543b1d46924ae0c3f87da7d769d95ef921d792f8ccb74639adcb5925792bf969f5d9ca3e15a768510b9d94f644c670495bd41bf956c1a2955a15333f1759efb34b3e49bb4c8343e44e76554ac2a1fc1e5b439c9bc962935c5cf58f2a37c8cd8e377bc9ed3b2bffd86672c87d2b61b94af7fad99e9c741bc2e6766bd3ea2f13fa8def61e296787ca2ac50a3dffed2b32e98c964fc7e0ebd621454ff3c9fe67aef93a81e9aa7df)))))
(br 78
(br 107
(br 135
(pk 6 16 0x2d7b4e42549b1df53b47926216d8dcebb6c33582efa43e2f02c92ad685e020b87c31ff4b0939e6b51876b5ba012584af2bf7c7326fafdca555b8a2abd)
(br 153
(pk 7 29 0x2b5e652cf0ba4e91b7526ff21def1ec3d526b598e5c2a8974ab42b7c9b27eafc175f8fe4c8921c3aa941c0a8a6b5fbcd2424aff22b62e763abd10c7c1f35eb4f5f48bb2cf43a7e939470c49a1ed9f3ee838143ead33a0afd2c13ef)
(br 189
(pk 8 28 0xf79ea656a9a3ea944d0e5d7f84a4cc925bebdc7aaa49d3e930c6956f92df6499d4f5af3605226f74943ad43f9752612be83c024949bd4ad9d9f5fe4b1787f5fb3e0554a299d8f6c7a248baad0a126fe796dee968b35ccee47af512cee1d36a6b93a4598c520f11392ba6bcccfc3d1d14bccb75a64a55ffa4cfb342a67a14faf357349cbadd0a99c2b358b8ad27d8549aa65d54fb9277e7ba4d24855f9950735a58f5c96e7612821ff9)
(br 207
(pk 8 27 0x3e45cf915ad5ef2ac554eff17684aa0f82f5786051e7832ac2e921520d2dbe511ea167e5b7d991650e42a2a65f27c8fbfed9f41e5bc72592b4225cfcff7abde827bd9d8c4b31895f921544aa31d3a09ea4ec1e5b8f7bd667733c984cd69bcd642e7aad232e9542b3ecfc02679bc854ca593f57324a153a9543fa4d9cb33b12efcad8a492de7542b55faf2f799c3fab9b75142b358fa091ebc90f24ba9924c98eef496824949339be85db263128f6d7907de67d713ffaf503dac929a4e7e7cf54bd57d59a736b51b5ee7d244dbeb5ab7fa7eba523c3b68ad1f49cf28db7b9acf55381e0fc1638e5e93bf937a59cf7394b24e1d232aa7e49ae9249636b7c629db5ce4c6adfab3214cf1dd26b4ce1f0aa9c97320a966b70c9d)
(pk 8 22 0x35a1eb5422e6f5928a58d786124fdc8857567ccea7248f8852f04b6a4afbc8bc3c6f939bf7e24aacc98790a995f9ac243e57f90bce5167a1f05fcd26f724d682ea9956682e2a4142afc53e9e17bd2a96ea49732496fff8cf37c5d26152157ead27e0a12f3b69da09efc926727ceffbccf0b8e566ad4e28b0f79fc9be8514f6d50ac8bc2e91df8a77cdb990df8b2153353faae6828ebd933b7dfe30b6c7f94bf1aeb5f49645a6b933867fbf2fa41ffde0faa87267b6127aada61e965115e4c0f618bdaeb579cfd8e9d)))))
(br 116
(pk 7 19 0x1ba699cf52aa0b1c2e877bab4eeb6518bcd597adbc3f3d0aa8eee0b9b9655e1be694857d39e325704a73bb3fd07783b3ae1aede26fc436b9dd7e372f17949579eb2aa5612673d2ba1de679a38bfb414f8b9f1e795b7e6f2d9789d26b1a8d79b22b55f14f51de7ef7a149a7d375f89d599dd9e474392cc6b20f)
(pk 9 29 0x5b7b06ecb6c4d26125bcac5fa4c275fde692e85ca102b7e511fd1d8641978e5da95a4d2c1fe1c89fca8ec90668dcb695a2a6b7d5e6fffbe89aee677d5db0f1682eb54125a569372abd270fc6d1deccc63baba857e2bfcb3c2a6ba3cb6d73fe6bde1fcf257da921856e6153bcbd2af4f615f42864bd304fb4adead44723d5cad57a083bae5ba37f9e95a3f0b99ae926bfd37a3d8e7535e0bb4517a1f25a8d6aa7cb55db4f7f93d98ef22855e5e5f9bdfe921789d919eab1defcdea144ecacc2a2f518a60d0a3ebfc865d0a92b2f6387d5a4aefec83e250514aa0d61adbd4b52bcee15835f69dad857479a432263e1d6fa2bde291bd38af156f7ebb1c8e5743a8d8765f20defde8bdf434d3ff9666855eb10a29d1c2e92f710af74ed6d34aff4e57aa3c25865b4545f64965ab5f7c7a43f11d8c4b3715e28f51b8856321b78a4b5a307f5d1e39f8ba694189dd9bf14b7cde37079f218f5cba752bada0c6e1f7ba4cf53b83f769215a7644f7c7bf28a5781f7eff2ccd0b9bd3f8b)))
(br 111
(pk 8 31 0x618bcb539a1773238544dd4848735f9598725fedf5089bfb17bd5195b0e2d7ea58f47e1dd56171bf0ed45ea70fc2500b7df6ff50abc3a87f090aa6c8e6309402df4fd255c8f9d92b17df8ee398fb637ad57eff51b0c5e875b2bdeb15fde17c2aeacb028f1bb552870087e57849eaf7b0c666b179eb7cf7c92dcec7c8f2b8777a4eada215f6d4fb5a12953fb0fa8c8b9fb7cbf9d98dfff24192dcaa33d824ac5687cd2f78f18e6eacb0952afb1783e861fab1768cd0a7ad0637e18def447ff49990c7320be646fbf64aab05ec950a5083fb25f7866cd7272dc18c955c2f23cc96fc2e47723d6b110bf23d6d4fafb824ca4e1fe1c2f214bf6f8fe2a6f84eab8f5b687d87139a20e2cba2ecec0ce0fe9e52b0fe43a2dea4edbccf471062ffb320f)
(pk 9 34 0x2d55ec30ce28da19d59540a1fc933986123e34b7efc3ca1a08f5eb1ebe52586fbb40a7ab31b52b0ff7cf850f2c95b9b3e4b06bfcee72ae0f8a36a4f64759b3e42a6bd42b8f95a2e3caf26321b7ed8663c95e1c41618bd0e4b21ab11b56d4272798307caeed44cf43ca6c52372facce41f57b7d064ba70f590a958bd5666d3dca57538a83e9a82152bc6f7ad0673ef0b7fea3239dd355c8544fe41e9e56d333191c776f79b0ab730fc1ab59f86923a2e26d3c5e836f8a43d5695d531b8748b4253b61999e4a9b7829334b3e58c2a7a87f0785e7a81e5692c8551a8586cf87c2596ed2b9a45a95834af333d619abb0f02bcc2552672fb2c5eed54d1e55833d6d3cd257a56156b0fc7adf90c03d92a56555b5846bf50834f587c6e476e64f6152b87e772bde83c6af177bc8b4e13dadc53b95afa334ac266992b3e3d4322bb4f54f86492f0be0cc309ee4a9fea3c1e339343f1f3dbf2695e1d4967c2aed7adbc9f9866659abafcee7ad27fc3183dcafff90f5ab87cce7a57c199))))))
(br 190
(br 71
(br 122
(br 143
(pk 7 22 0x5b75d9fef9a632da3cbbc634fd2bb533cb48327875cf4d1f85e864c85a9ab7ff2e4fcaf31aed6e4e37a393f2910d76b6971f3fcead51bcae727afab68f5987c4d3c87f3efe0cb4a4d561ccfc3975c7513a54d51f7b9ad26677d2d9aa5e3aadb19affe694ddf37e08ff779d46ebb0ad243f3df349b2b414bad5be1f26b485f643fa2693bf)
(br 135
(pk 7 18 0x492bad52e67189f1b9eaca1cea82bf39357a4d52ff8af27b9cff9fe7521d93fcf193d8979a1a35565c52e0d7ff28d5ebcb73ae7c7306d89334ea82b539439992437b5355c50e72822b16a32b6e27d9a7506609ff1e1f259a57f3b2c9dd3b3979a68f4bf246e82cf96d2cfad647c98530f2b)
(br 111
(pk 9 26 0x27e2561fd7dd5ea4d9f71412189b92fb074be779ade6fb4121a4a4d9f72a32589f1aa5ea12fceef333d2748d6f04f4e3f426dec79b98f41a77ef97f233739921efb256df4b1df4627b6f715f0dfbff97115e7e7cca9bd24e56efb26373bf2ec5d9ef375e9f8c85fe7fd9bdc4d513c6ab25433ec86e52f17cfcebb13fbefa89bbc96bca4c5e60542053b9bcd3e78d3f711df2b38d3b6db612f7d9d3a8345e4344eb74fdc43fa563335c3895bd285c588c5ee57d90eda492eeffe2a76c5b6a6e52a3d8f41c4f9e70ecf85fb6320bb3c621d79bde4dfd1d7242fe6bd9f0e90badd2c67fea4b59be338224ab125a1cc09079460789885c731f2dc96436751e9185c835f13eb63d2e2cf9311cd2fa82dcdca5bb6a8c1b422f9c6cfbccd6faf787d5c506267d3edb1cc88c9f867cce43a5b41925b49f0043a9f92d9f711cd071f1f66f7a84e839d64b13ee2e549d137fb35e830bb3e93ce8fb5f5e59f1cc4f875f68c72936b3e72f1a84b64d9a41a91ad527418b40e2dafae496ce9be72331cd248e54d255f5aa46e39e508b91e83d196e8fbf2fd423250b591e7326f387abe1f67d24d6f3013b92fd7)
(br 191
(pk 6 23 0x8e174d05d34f21f83b6bdef066274fa8320a3bba99ed2a10163ca1331be0c9b7e631eadb0f3192c1ab5f91aef57e83994c64b33a550ef744e571f07daa7d6fc10650cd799)
(br 107
(pk 8 26 0xe51ca8b7c32f7aacef257fe2f166be3e54b7e08f5fe1728b7cc69d8ef3527259347c4d1f720f46eefbf98cce990f2f33d31ffbdcff17111bfdef2b276bf9382eee67d999e862ff2b833fe69beff302434186534cf517b9dd670ff20baaca26f1787d359e1a37dc90ccf6f0a6958353a5589be6348cc52759bdd322f4d3bcfed82e3edb33ffe62e549ad41921bfc5e92fa3cf26cf999e6d641d9c1f1fc1fe683e193e7064be92223b7061985f7cb644c5dbe6b2dc9ada837d33b9074d6b5e4354cea758a5059d2fafc3ef3a30d672ce8bd329ab5511ea26eed3c6fdf0ce4e14c9b56297f9df3fd76e6ff49f9329ffeede967cc0b5d358548d6abc9acce332dcc87f3d1cc9ffd2da5fbedb4fc641fc7e7b6cf478f9f4f719a357)
(pk 8 28 0x35b3e3c69272f944e0c978b99c965f773252f267678f85f777d44d9f041f0cb5d5c4bfc8ded7cf5105daefb518a5878c52e7543a48525e0c8fb4867f97d7ddb417bf1c8fe630f26b8f998470c8e61fc9b1b8f4b3a4b1e4be8f17a4a4ddc92a21f5b1998c3f9f8333b01381933bea4c7319f5ddc7817f998efbe559d7cfd320529571b86e5e41e1cbf3417074f43e7767cfb2bb5ed99d6a79518a48e05f7da4c61f7e48e634ddf824d33219be63bf50a6447ff82a0dde2fad4b5fad5))))))
(br 146
(br 167
(pk 8 33 0x11346dd905432b5b4bb9930bf47715834b2bf2341afbfb61f9ac2b2365617288be959eba71cc83f4832eb6c197e35695fc8d6a91a959e446d39767e0d6dc95a8ccfb3d659b68ddf5981d5e59d1aa9d3f3a7e43b27ac7c6f489572d8ee9fa8ec8e6d3e8399524d689c1a955a8ccaedf5987c64a75aa4ad97d0689dca5087637fc939dcdc1931cdcea0c9ddfff473420ca8c7cc705d9fb98cf6d3fe8d7f17ce6490d9d44c01353cc49bfa8ef9be5f1bc1af3d6509dc34303ff646f8e97c7ed8ee7fa36d892a4b6a3eda5ccc94a79b9ca90c6bb330aef0359ee5726f489179f333ff9139d5366acac615173fa1f0ccd4bed3cb3df093257f96f7a527393bcff88ea614dc87a5c9b3bdf679c7a0b1c1d72ceafd1a92120f)
(br 161
(pk 6 36 0x67f995c7ce950750e53cd59de293b119d6655e47321a3cee9f87683814d64b7b9044ad43f7bc665b21875532e3767c5792670df8263b69a675e4ae3e71cc6e435da4a7e4767dc81eb7)
(pk 9 35 0xce19ccf3714aa6cfe1bc98e74f9ff5fe905fdcea162919ab3a7ac258edff13486e391a81a2fc4d21aa38cf7f1a03a73f42e7aceb2f9f52d9d3aaa692bfe21bc991c7de23ca4add6bd53674d534d356718f26c719d4e7cc8d02e0a1a8343b9eb33d6125f3adeecef10d51d7f32595f8fc2559da7c7ce756fa3d6e47faf32fcb86a7d0b97e6a2fd5663ff85cc0aea58349b28bcc5d1ec679725e1f892e711aae9df7cf39a9391e263387467fa69590caa63e70fde7476c662173cf509de7811f3b3f2b45cc951d0ac02bb4edf6df2398feadc0f492d8ef1a0153aa77d87edf192dd1afcfa667d3ecb8d51b651e258bb3b31a4c6692c28569585fceccaa93d697648f132da6c44dbd29607e39e62444d2b67d850285647d8913718f2bb5b8cd32a9329acf58640f6782439c98e6fc100a82b26a9349c4b7214e7acc72a1593c98c423673ce5cdcc5c170d30225d190e24938fb6410900a5cd2738d13b118f9d3f3aa1cce974df10b677a75972f7afe54d2995a8640f570cf4ff89c65c9fcd388b91d321f80ebf615f669b68d0c913c703d0cb759558057f4ca5c669ad5)))
(br 158
(pk 9 35 0x5b9eb359cb7fe9ee66aeb52f8b26704998d1bb3ea98e67f9acf58b4badf7bcd5263d6fb5b46d190c7aefcd42ebf4bbdea93fd36a37ba4c7309c72ca2bd2516cd6349d998e73e30b6c02b57bcdc7ad0cb7326b36282f72560aff57349ad4d63321b3eaea999e73e24123467c59c671a9dc7ce431f166659d55adc6e2954c5adf5fa6bde438fa4cd667d71aff5531ccce935f8ce6af5478522fedf11e5ef198e63792389b8f227cce9926c3ea0141d6bcde926e090dae5f1cc99b754d1f8e1c6c9673ed9ea8d235bc6ea98e635168cd6af7afcce1f21a4978b7fa339aaa62d47a35320f15dc5655630b6d74a33c8b56a715916eb814faf51be4cfc9599c418d2341afb4187e971ba576dfef596e6a4e4133035ea2cdb3919a35bf0e398935bdb3d50e5f8f2fc7193a36dad5074d6fbe9a9fe792a9eebf1f29c673f6a8bec7390682efbf17ac72d66b9cc6e0eda8d76e5f83cb70e5b9a2defcd47ad6fe9aeb6c79f87e44e666bfbce2ce397a935ab13)
(br 116
(br 167
(pk 9 30 0xfa47865dc6a7ac7193863df0f1cbe4aefde60e8d4f503cbec3371ac35751d55403b8cef3d63d7862ae3924dc1582fc7fc5a3d8fa7538dad045a5f20f1e92c3d702e636c4aad95e651b9aa62fa5f71af4fdfe353d6718b4bcb641deb0c8d51392b6b0b96dde2befcaaf32567d5529e825faf8d524e23201e7eb6ee25ddc2ffe5b5b8deff5d925711afd3d6e35e5e3ebb97c92a0bed256c5fae2db7b3f90c9b38d9d09479af3f51aa0f86e4a0a69538d4eb1d7677a2702b11825eb548a77ad8f6c6e3d6b7c341cbc8dd86ca1733fe747afecfff733a086f2439b59ee3a2faa9866aeb0bde63497a549281e39d4aac775b17f9e39242fc7cfe799af8f2b17e0e17e744acbcee661d52a37c75e4f028395c86197ac571bbbc5bbc8e8be14f6f7741d56cf0bb1edc17bff1cff92b70ea0ea984e0ccbc3a17af9e709d5617bd60cef9e8471db87ae0d8141d945dbb83719c76b1bd25fee17979b66be3ae90649e038f21755b3c2f14e7f3be465b1dd7d547782256df1e5b3506477956d8dc7ac742fd741ecc373fcbc6a1d41cd56b9551f8753)
(pk 8 26 0x104c76ba48921c6e320caf9852f35db11add7a3e29fc0a5b3a874b6d7b744e2cebe7c8d052df12cad979fee21dd8e14b7ee6bbfd6dea3c0abc348cadd2f0444e476f09fff1de1c9b6cf73c8de317fd92d957fe55e2ae6c55647349acd48df7fd33ab657a0a3c6a5b57a98ff35adcf503d74a086e4f288f2f7ac91d9f199d52ff526a4ff6b8cfc2a39ff3a40f59877abcd3fceee4a00ad80aebee638bf65ee5e03da791ea5ef0cf1ed8e9be663df85650aaa0ea97bb4fe30610c65eeb7029de15a084964af17fd4d4fdaa1fe3cdb2acaeeff4056b15d0f67cea17db8cce20f2d8e80fd711dea3d40f71a9219ffef41168f5bf03ceb8563a0e95a549bfe470e8dd9f3dfaece96c5cd78f2bafc24f590d05c5bd9ca975964f5c3))
(br 104
(br 182
(pk 8 30 0x7f49248b69dcd59ce37b908d533d2f9bc2e57b3f6c7338e3bed6e1d6f35bcd6a1faec6eff4ac3f97c52a985caf0c5f6ff09f42121fc3f1485c92ad5bef535271cc7b26353b1e97905efd716cce63490ac73218159fe2b72b8dfe24354ad4ae929dbaf826f4d3b95ebb1f0f6351c4af883c665083a1f712860db1781e0fced8e729bd1a939dd793957d2e1749b8eb87ddb7aafd5052ee2494d6b56fada9d84b3ef59b9adadf4b9119dc070baee2764432f21f218ce495d267e72fa26b755)
(pk 8 27 0xbd8e590dc64aa7ade99c7b047adaa0c8bf3e07d1e719c97cd2b0ce3ef58905f65aef33bb0a3f9ae191a8be69ae833b19e4cb61f41086c2d09be3e922f9c6a783aae639ccb6b29b2dbd5e83f93e5b930659d525b3d4af03d2b0b9791b353bf71acb69d8f6595f15e68ef1ea31b9aa676140f198d6262f1b9ad1ecfbfd2b6a9eab52bc0f3a9675d3b0b8cc1967de66a0cc8cae9a6bbb96a6aadadc663e354ae53c0ab78392a48d76fb378f5b8d2b6cfb15895b704c77d9ad6dd735ccc5f1f16db7be0fb8833aec77da09ad1eba52792389c76cae9503df6ea48fdc0eed87cbcaa0e35fb217509eb95bd19e93aedf35bdd565713c52a31b84f7ac8e6aa68d6260f92764d523a8c3a7ad1e572aa0ad8ff53))
(pk 8 36 0x7f85262376b9273315d064ccefb238baecd54fc4fec9d56fbd49fbb9f5547707964e229e5607aed3f5e4ee3a7a85de8f6d5b980e49f783fae0feaa7912b5724b9619aa758ef497237598bcbaf590dcab50b8c2bdc516f6f4bd6b2ff13cbbc5272a82e79093f662e2fa83748b4e2f7599d4ca6b0983ab982f95490be56551e4beeb389c9cc7d0bfedde555390edc4195b7dca011e5dc82f57a2bc39c47b247ad5caf4119904f23d6690c7ca3619d61f9d82e7d7ad131e5259ef307d05132a9e9eb7dbeb926af8bd6e2db605ed9eb7fa56ce3d0e6caf8eb1fc2e17dcf1799e70e17bd491a1fe964ab13d73890f647a8f9ef74be99c1e8f9702f337afa9da095e7aada3daed28d))))))
(br 85
(br 116
(br 122
(pk 6 20 0x64fb7f0e2e1921e9aebcde2fb7642b5fc47d969f24197aa2c67abccc43ff106873f15e871e47aeef94ac6714b282bc8cc5e9fa2965de5fe69ea3e67)
(pk 9 28 0x117b41fbf3b82f1a337f9950e5bf33a849dad6673d6351dab7144b8d21a3df6353aab886b6b25e5b07dbd141f193b648d4eaaf032befb3bc96b2959eb799550e923509820a4641e1d4b71ade8b0deaf65fe237af7f99b1bdea3d54e193bd651a376b19c1e1d5bc6e8b7bd5e3d73e229eade470dea44dfbb62496085b79a3c8f1adcdfe0d6f05d5e0299b55b3d9f15caf6b15cf23383cf37aa532dbdc734567d046e874588e6257bdeff1bdeb2e5b3dcd6ce5e29e0c6291baf3512b4d03d9f13ecbfc7adbd3f3d46a963ec641a61c4fc57dacab8d4969fa3dfe67f44b94f53a75b26319848e62926c6e8a0799d2497570fafc87f25b0fd25e6d432f642b21eab2d90f79b4190c2b61ea1e54fc9ecaebfa2bde7a81e5fe34b34e15f6efcb28d0bafdac97291d472576bea48dd6f73219c682038bc770c8270cdf023e46978ddac71a9c8d2f3ce546e17fc94af533731ae357921bdd251505d64b83dbc4ad2506ef4fd56662f9c6278f29fbcd1a4dbd50fd4e3723beb0deeab0bafc528b5530cf52fbe46e46ee64bdfd6d2bffbd))
(br 121
(pk 6 20 0xf93ba49560f337a0d5a87d43212016e6057fac8abe5429147c5e3d67caeab2ea4a2dea591f923539bcee57b6398d)
(br 111
(pk 9 29 0x1047afcdda1247723d7ee3d399870e4d97cc63da39747a4c7a6a39079eeae3ecaf568f43bb59ffa43a3d86353ac8657ced53468e534ee57a5d2b1cd9f7692a833b44c0f7f9ea43494b0f5bd618d4022bcf7b43e6367cbd6c3cedd385c03b73ab67cc63d899da89ab8c7531eda94e3f2dff91c0a5b1f7bd47f23d412adeb24a090ca9f9936394fd4bef58bf062be541f1fcf3571c8b8971e2f891e9bd3059f3192fe49723fe68ed88f4b933d4951cd6cbc397cb7ed87cd4e503b3f53ddde43b713bf1acfff903dee3eefc3ef56a322ff7c5e17ddeed4d208cbccf72f3eef23b52df63ce5d7db2844a2a5e6ed02866c64e6dc91bd7ef503b05347c208cdf85c19fa873583ee4dcddc5e57bde335627af289a96922f93135d43233431da4bdfb57f91e9287958863f8ee4ad6abf8f6fbece524bf3ebb945de72a4b7d6a7abee09ca3e491fcd6f70d6ef5a8c96d0cb65eff7a85)
(pk 9 27 0x634dbf690bbe56ce4eff2ee3ebfb3dfe6799a46bf4982e5e637290c199a850f3060cc2e7220ef8f8d6d20f97a3cf7934ac6319fd37faf2d4d7350a0ba6df9bef5578af7ac7a97e3e877f9d63d2f397cfbd862bcd4429ea9307e3c6a839d60ffc9ca0ceece06267f93adee7a9c8d4f585f7c66cfbfc1e77ed4aa437298d7e9b563d56c3f8f77d137d1e9a8f5ab397cd38f7197fa4e0d419eb478d2246a6f824f2f435578ed3ccd065ea1abb8d23f9f326898e7eab8797ca4c5e8f1a9eb44cf55fa5841bd68a4b1a8befcaeb6ff3d7c81fcf535fe67bf5a8bd0e352fde71efc9ef821ac9c9edf6545fbd6821fddafaff1aa1cfff941d397e3f065261fb0c5efa1fce605efce4529387adedb1363fb0d144b355d29a158bd77e627596fe64c6883155ea2666310fe8b3d526c3378bc968f0c9dd1a0f))))
(br 92
(br 136
(br 135
(pk 7 28 0x3fdbe96bff143a3dda6b3e8bfdd15e6923d727da93969c7b8618ac9bfec825af79864db63e1478bb91c1f2796475bd2866a2d243f327dbdeff3d5496d2d5c2f7d1edb0f896ae8af7bcd2574720ff69ea8cae2d41d1e8b7e69)
(pk 9 33 0x4db7d137ca4bd52187dee06aef113d7f4b79a2c1fbf23db09455a8518f86ab5b90e917e94e66ed49df1ccacba37c8df6510c2b969fc58ebfaddf6f75190c6e136c1d3556c51751cdf547640f9cb54731603ad5520ff2876711d497d9be31b2354b4ba6fbf2cb7c3a839bd24d58f2dacccbd5096ddcfa0e78aad2df4c6ebd4e47459beef6d6b3b0f18ef451f6703e73be95a3d062b1e76542b521ae92397532b3ff0cf26da7ed9f7b4c29b9c50d6edf358cc3b4b01dfe679a19c7d66cfa0bea465150a64663743a7695bfd8e9a43691741225ec459e2b6fd29e542e4d6f2692ddd46bfa3ed91353def38998e3f71cb2f913c8ea13bd496cb499fb2dc93eb8ff9352bbf3e8ac7722dbdf16efe762cfd7bd7e9da26d22d9a7e92d7ece22a0856ba43a05289778bb47c3bd67bef55c397ba8cd6bfa9d6aff7a3999c3546639bccf31f3efb5256c6f53f17a53d9ad77cdf5bb724e39f63977dbc569da69dd1e87c3072a728ad9d6993bc31ffe2fb1aa77d97692b433893af4c69a2cccbb52c717a993722ed4d8bb9bed23ac7cf7672f))
(br 146
(pk 9 27 0x5f397bcaa1598dc82f3a9958f7fd252a5f5d2f4a20d55bed24526a98d1542b31b92d75345aa37b8e59d0e1f6f8be13cbfb147a1de63723a2c79a1f8a2dee92b723bec2e362be17b2e4e20d459dd1e5f907ccee055f6e6bfa736471f1057c87577fb8c0bf123ef83a5f8a25afd16f359a315cea23df8dd2ab3149659fe6434515e26a35fc722e8745a14d27992dfce446951b91dff32209c8f97d13122599f738e18ee4ba1271174a7f66bd09dbe5123a3cfd2b74a877b149cd23c90abf67087c57e775b8f22fe3dd5152a4959821dbeccea7349b9cc8b42e0efe3e659a74a80e53b4966262439e295ff7b6cf76f83c953ab7df649466754a7b71c56a8a72b2fb14a09795fd8a4e7528c5cfb4539994e5715b45f32d9b8e41ea159bd25417b207a5fd)
(br 161
(pk 8 27 0x10f040f72759bcce5572f6d87552ed028484a8a927549c720787b392ab9f98d716bcc558702af9e715da67c29a790b7481d8703e13e7839d7495d2beae684e137e21487730721389ae20d3491eda540f29e428cdbeba46913b143fb8a54fe6cf7135de9e63d42bdee376aa4252a8496c9d0f5d7240a6b8ac0284e17e7eb07037de64b6f3c32bd342b7f4ac8dd6bc4e346ebdef2777e7738c1276d23c9060e55049ecc879428b473ae2e1cec47f3dc3f9dcd23caca64af03ced9d82fae39825d33aa5853adac3d41cd7b2850b8e4ad62144a1d02bb402c3492eaa4aa1fd3b8f1ea9da64d50fa99c170d27739b0adbe2157fae83873b141c0b0e1cd24cc726e079ad2cf3214d71fc0bebb944e39925faebb552054ecaf2f)
(br 111
(pk 9 37 0x1ae397d1c6f351af36e1c958716d09ddbe014ac0aa94ec0f23a0ebcae944cf5328749bcf8e4a24820d0952b23a0efb6ba7679b921b3e19c4d56ae0cd2efca37591ed64ed34a7a270eaa5133ac0a7a9c97c86731f63c267ec7eb92d526bc4cf3bf4ed46759ce38b6bc8159ffa4335425567253d13549eafb2fafd8fee0965f02db8763aa4e4bc7bd0a433ad7ef71ccbe2f1fcfa4725f690e67b9c32d8f7b65e039cb1d7e39bcd5e17933d7c83858f0fe2e6d0a096b44cd7bf1797d5d6f7619cbd17e3d7580ef79d5566c50a579ea48fdd7cd8b285c4f8f55c7ad613e3fbcc89b5dc9be79eba0c39af465b39ed3cdef8669f1cdc4f503d3b21af276b5b0dae63799c97c90f5d63d2dba99eee9d2ed49dc627c42c384a0e38c5c7b1305fdc993ad528f6b10a26d37dd5cd717dedf9ae0157c9b21db638eed62fba82fda9620a5b5e760bbe92b16e47ae6bbd492fd0c0f4aec5ff555aa5c8f68cd7c31d5eeed395487f2e94f5f9323f7bc5a4d07ad79ea2fe19d7abc76db4d8bd618b42e57ef8e6765b052fb7)
(pk 9 31 0x1b99e55333195c0f16a6a8d1ed72db1cbe2f4b35d0a17b4827df24ab6a9c6f37d189a4aa3367c4738ca8ce1c9298e730f7f45af7aa4864adaeea7bfb439b928d3047d3167adbd16c73fbee47bcc73126bbac7baa40a9bb16150e574576a3de727ea9d6bc66653acea83bed9f13cfbee51354de82ed639ee7321aa51e2d4b19f6d15073adee1763a9c4f9c67a45abdda7d5709b70aad73dfa4d8739a82c73dedca790a4afec23baa27f31ba4a3ceb54b58555730ab767db32aac17752dd0e852a5aceb1696e96ce35e18671bdb094ade66b2dc91c95e8e63ee14d7ae75a9c0f35cfb0e2de51db6d240f4b1efd96c3395abcbe6425f1095ba9ce333a0e2d2f81e7b8bda4d5bf0790df88bbde79ccacf48c17f305d8c0a9ac31eff3d72db1d2cd77a82e5e07b9)))))
(br 122
(pk 9 29 0x1723fd67add46f79eaed4117bdd243fdf5d24b07d5e635f8b4b617eba2a68eff664f37d4fcf5870eeb59fff85e572664b48990bfd8f27f130aecf148bcf550acd2321a4cfcdeba45a6347a095e69931aa3d77f912cb6d73d4ed0eba5323e4a96caf921fcbc73132f326a935dac7a15a6b4f44dfea372e38cf1e3dfa45b51bef45f8c43f41a4835274b3396dfaf32b858a8809c7dee9a5b5dd661bccdbf92da268a1f439e6f4cea32afeb4f5a957fef7284df929a2e33eac250fbdcdf29fc179d27fc9c518b9beccab49bd42914c7d6fc3c6f2f0be643d293a6bbcff88e231b93b88e77e518ed4ef2dc1573fc74cfb68eee3da5b4307239db5ffe6f716a651eb5490b9321737bba46f4fa7aff23b1daa38cadea4790c5adf412df691f2692af439b11bdc5aa5b5797857b77e1ca385d0e7db6a4c5e3f9c42e9a3e7d38c3a5070e9f4e6574ca489f0f96d6f3cc79c9bf3bfea27cee6f48df5c8939f7e49a19fe6f0fb7ceebf3d1cd25a7cbc824cfd170752cf31cd0e6f0bc4f5c0b17a91a4aa61f675eeb75fdb6bd1d9)
(br 116
(br 117
(pk 6 22 0x4d23b3d6e67455fc52034c55ed3dc62c3d97f6f168f519e6d39aed66b8ac6f5bbf7c88e91de417b7be8497ee39ef923cac473dd174eb725a6be5af3f)
(pk 9 29 0x755b095f650c58eeaf497bcf387e3dbf98c5b45c6a38b5561ad1dca918bc3a7ad6d2befc0d3bf68777a2b11b6e288ef987117f334fb66539d504d60782f2ddf5dccb63a82ed33c69ef348d72541d2b2ceb8f78ab6468e815b16752b6bbcf0a615e71e63269cab7b6cf9ad2b41ac9675cb6f504b20f256af0325767f35bcdaf8531a0e296ef5fa5b758eb728146e631962bccd62bfdbe896f1ebcd56295503da175e7ae2e345e922d3d4b694ea35eb79de16a4be669f58c1ec5c7a6e00ede3bbd078f47f3f0377bf50e570f92b1e70d2baa6d70166a1c5e17b3ecb3ed3c2fbf0eaf5e6d7920090dae651bbcf1c79e147c8a7aaf106b698d64aeab2bc5ff59f6b87dc67c95fdcebb66b8f31db60e9a8bd66c7a5b9a83bdcae2f59b69eb2d7fa469797a5f3cd578c857f341cd69599c6abc8bdf448b7f41046f42e436e612d767c1714c916fe43be679894fb0e7d2f0a7dcf9ac4291b85313ab378e45b19234d59e9e0f614e9e636f9f87a2ecf798a534c679c955e21491b659e7541b7a59fc7347a0e6503c6a57f92bd589ea6737b3a2fe24316bdebf2a85fedfd59afcaf2bab13d45e6f339545af790d52bccac6f92d74b))
(br 118
(pk 6 22 0xef6f6e345e0fe4812f5abc579d87c6bdf0b4d43d6f47a6bf20af6f8ac60ffaf7e5f83d347b647bf4b277ab3dc3e2f4987e7bd0aadae632bdf4a29ab2d535c93b6f53ad13)
(br 104
(pk 9 30 0xcb88e4799a8ce63a5c9995ee2f0cf137db3b4b419b50e6360c5bb795eb6172387ef59e7ae5b106f9b6371cd25ee770d45e347ace449c6567b8d4b5ae19c5cbd6d7a393fc7aeded91c7ab742579de9c92f91a95f3b16e762fdf0ca6b3bbdd271adf6b8b45e3f8736c3fa5691bcd7f5a839bd632a325696ff1ebdf1697993716b8bdaa08460ecacd5e6c72db2432f7179bd2af3785d6f6c2b0bf5c3f9eb3aa9db196cc46bcbd61fce4621fa9f89ac961933974f5b195e91a841d9d8962e5e4bc5a3af67f71eb5d6ee90d64e53b79f29d8adb99aeee3e254ae7ca5b3af3494edd79278e71994f6db5deeb73d71305735e24b37c2dd71f7a863e29d8b4ded7078b72f07f20eb9ec691a2ff31dc8d67a0db192d92c322988ecfe51af26131e50a2df496fe4a11f1cef926d7ba4d7064bdea16c75e9a879d0b118652614e343f9f491b7483fd1a48d4ae777ac2192cdef372db1781ed7958571ccbbae351ab2b898e4635b8e65d7c90d27258d6261134bb63a710ff68645e3cd75bc6f57b7d46479dd9)
(br 146
(pk 9 28 0x106771ba2c3d6c6ac28fed59e79d0e937ca51a173723170c91afb85319f68c5c40d7e1e2928c736e6d64c7235599282ffe43675c67d1bc1cb766651eb7c7d05196b0e64379a4b1c32ed7faf28b4fe4c2c4330e3e9ca359d2552ed0c8e665599afdc0f7ee82e48b9347b0a45f3b6192df69e86a3e77093bc4e9e7466b33b0e13b66ae07a4f9b1c251e675392c2f48b9b67f1eaf192c5cd81eb7f42983953fefd4ffab8cb6f393206bc25963ea9fe7799c293e9fa3bddeac0bd0a77270f53f5b526a74d4ad641767dbfa49faa9249c9caeab1ec1e460a465f7dc4a9e726da6909ecf6aef119d7a07e7f564b4984a5693bfdaa4ac2eff357de3fd8c1636d164fdfea37d0b96d7417b3ab0f67fcd20c983b2318d1624370786afac79df17bc5d7bc7e3d6ac4c1c67b669d0751bdc5b72ae670fad4b503ddc57ab4576895d3b55131628b47)
(pk 9 36 0x11a16cd47af39f929ffeb961509d07639ad748bcde358d60a16ca42e6d8feb1d86d70fad4f524ef33de6ad2723773725b1d27da32bc1a2e54c7a1c33c493bde35df54e82e4d6a986542573acf5061ed466ad5d91ac5b45acd6d519eae9e2fb562f2bd09c5a873d619357dcf787e7538f56cdeac3a4f7aaf732a9c5bdee57a345c0f355162d9d235cb55d5b51e195927efb16876e60d5d3c463bf852f48b832bd2737a34b133cf79fe71575393da6b7cef5a9bf05b9d5863abd71b9e9bc3d31a578b51e2e079aa94c39592bd130fe87069e8b8fc6f357af5b87d4b5e5ae5b8721e8def4954c357a650fe41f33eacc3e93749e79d47f11e83c4b75a34e25e716a9bca9817b607a0efa96039c6344b6a8bfdc3225bd6623620e8ddc83eaf1562f7482fefc4f5a345aee1e65b762c72ccd62351f16e6396ad587b29c7e1d2875d2a99da8b0e901c5ea9fb9299bdef0c8b5ea1f9ec9aa8e1bc3fef5b4fc3f9e8d5c43dd25ef5feacef5a87e87678352737b92bc5cd78d599dc3323)))))))))
(br 197
(br 78
(br 107
(br 175
(br 146
(pk 8 25 0x994b974adcf3d1a99d376749090cb1196dca643d7f2aceabf95c9f0a45cbf813a18e6fc671ac10de4c83e621b11b298487c32f39d8d8985f359b25a3483cea2a4bdcfa4e41f57993e0faa4eef0de4eda3ad5afe1bcec9d8b9169382718ecfd04f6855a89e9d7161918eb4b3ff363ee459cc987c8510afb327d97053468dc5c8b4b93f374b98522e5d0ccec352ea5cc93cedf8c2e7953932e8645782920c89ffe92797f31d)
(pk 9 30 0x55653f13e431baac1ee14c464939d24a655c9733633fa4c39f5ee62ab1b90c5fa9c952c7ae330be60cd4c4b899ee188cdf8ab4b0277fb3e8a89afdee84ebc9c6373390caf520c8f896eb07c32a967b3aa9be8bf0c798f8930a4b3cd9e5dfa71a2aa424d467933545afc1f58119f64684e751086b0445fd9d85534de1ad4d2ecebdc428db0e951252fb47faacf9a34359f866d347c4b43093ee183ed533c1d8b33ffcde972db7e6ab3b93cc653ed276751d926a8978bd89e609c04e324943a46153690e7c092b8324ab8f3b2192355d131f51e725e83af3492ccecf5bc67692cd579a9d29d6f2f3fd262724a18bfff37164746e8b9b3a8718b0c2924df8ec79c5b1935548b15162511c08b8e55e1b50a2ac53ce64d443264d5cab2bf3b4747c5f9a99dff7d1785ddab366a9d6373abdd327a8d67ad))
(br 135
(pk 7 26 0x17b4f39ad0a66b3ec38747afb1a2feab1395a4f99486b33e97c91b86b04828de50d455fb3b09aea433dad2498925551a9da0c03da4bae91aed4b265268c7afa2421d6aff92aa237ec99e9755c24d6b3a71813bde87954b9aa52f8604c91790a7ae5391f)
(pk 9 33 0x918644b0cdb47a5e72f9215fa26f7569cb3eed372a87f3ec995a930c8a9fd41d1bff92aff4ac5c37351d40137493ac99f70b854152f28cfc245b43a4ae7ef50e7252390ca184fcddec503af526cfa4a08cee52ebf3ea5ab41e2cfe9f60d185e8a3e4fdf275a3d4e89d1a92d5a1949c0f09429a84250e933967dda432569fafab3a43d25e6c2984a4b1a89f67d26435187ce476c964cea39a414d3387c5ec63fcba6a39352ecac855fbcdeecfaa61747ec4250d4043facd821c9b9928d3dd5bf29913762321736871d0cf9a1feda4afe42eb255773e9decf9d425a30d4f919b32490fed0eeeaff7a0c9747c0bb47d5c49bce08bcfea634c87c2f9facb540b8d5da2f51c91e8090ceb0f98d34a99f9ce181f1967a26ab5fa4c6a7a2f28cf54e51fa7d4b0bc25c91e726fc32ccb832c3ad2b83e14d2631a2e11825013625ea71f02ff4fc246e49a766803da0d61d9c178b6a9fd8a0c869193fa74ef3eab9f554571d92ed2b70c3512478859fbd3ed99db4218cbf3e53a8f0d762ce226ce6f2b27e190ddebb5aaf52da79ab41e12a75473b)))
(br 104
(pk 8 34 0x9d84b75275251e7ac8784a010cbec754212b72b8ef475a88f3b11c3a9da26ed822f1c83e1917baf56db06676635bdb5476495fbcb21f7a8c63d5a5ef3faa4c3fa49c90b147aa562b2da3f1eb7f2cb541bb4ff9794eddab74187e8a95a9c7aee21ffa3c4eeb6d48f152d8f85e24b2ed7ac95a0a3e64959ff6daaaf0641e5b8e46823fb0feda8d6af596f5a2b5e95c322df91eb751c9cc0e6de724b7691d05fef581fef9c965796bb837777d856475199c5c29106dd2464bc2dbd6f1785f42ed4ac96374a8e732064f5aa6f9b641773a92b492f19c5f5a8f499327ad5e195eb2bc5ee4921bdb4b03d46420f7fb6adb2bd6a8f4911eaf77002ba466da2be4c5b6aa582f6ac1875dcd6a8e10edb903c775751d98d)
(br 111
(pk 8 33 0xb6bb49c3f87e899767d8d67a8dbc0f25ed401ed8d5268987f48d24542669c6a8987f2b03d1aa18725d422eff6a8648e6b12deb7ba3caf21c49a42e7aad52692078d546570c6f5178d496a725c7ab7aba340f2aeda57943dab64728daab50fc8314fe9dbfe4aee929c7f44e69f6fa87157f5daae12a4c25046ae43e97cbae88b5b9a07fc89a1e72f2bb6258092f6ebb67d051aa1419068e7d7ac0f091a95c3332b549ce43fbfddc20fd9cfd21b959f094f4bb13dcd21b3c48fecea2f6c7793dbcdc912c174dadb505c5ef52d90cfa0fedcd496e7fe7fa690d045e8f1fce54d5751a147ac5e392eadb246a75258d57a572bcefef264851a9e849ac5eb50c9740f3d47c319787cd672b53d51ee51350a7cbd258c65e6afd3fc7f0aa8c240f469eb0ccfd3b)
(pk 9 36 0x79db0ac7a5ed3cbba12477f51884a39a091b49b427a614dc936603ab45e1710b4c6a5e6435268b9eaec5a5b6f19bc5aad085eb57875e6468b89d20d1e64b7cf26b90e516886344e85369ef364721667af15e42a0d9f2abcc2edcc3ae523afe7a15cb8218da1266ac8f0bcec5b60e7eee419387f44cc64cb545e665b9b3c2e827d2695fd2ef51f4527aa6a5d9f0f96fb44fedbb43eb74ad2e3b32274c66a935155e179e9dc2a6a8532da198ceb1ac11a4ee1f76a350e935490cf55c1f9382e3f91d134ece69c42bbc9a3d2b91b6d768743e77935ea2749b2b235dc57630f6354eaf1e95e7add97cf067f52dc53156ee97927d472d91e7e2bd18b75a41cfdab32938d23fa26731611b32ee3f2e85792c4eada7a9fbb9abfe49413d5ba5d3f37a8c3f9ea553192c3f092ea0c2a8b46a9c326ada81bde8ca0a5e64378a4d21913a8b9923ad49af31a0fe8d46f4b49d130fe9339079f4b67a4b1a8873dda1fafea35587d66370b92b0790a6349d132e8556a6afc8575184af2b525a5ce4eede37268bd6a959d68749bcd134b9e9cc13fa906a37a91cc63d6996a8d4af7c90bef))))
(br 85
(br 104
(pk 9 32 0x15e46db3d5143f1e875798bc96ad8d2364a5c6abf8f5eb6c57a151e89908f54943390b924864e63d6b52f186f8d7acbe9718afe77a6485da8991b146a4ad6a85770d676235dd3b1eccab88f179ca5d2b00a26428a0c9cc8d57239de7a8d53b1524916d95cb6cb148dd5a2f49518fe0ff7f1bfde14c1534bd48aaf1eb7246bbc195b4296c326a34cba2734990fe371a9d45e17a151339630f5c691aeeb69742eb5085a52b451cc2a474ed7f4bbb513214c7f25a8578b353b7684a1f95e72899de92428f825da1d412862d9d49cf585d3b3195dd4df6c5e1b47c3bcb1411787cf5853011bd0f0d51f263d7c87c02bca549b0a62f29f10aef47bb4730969fb6a8c00bbd3b5795a3210af366d5b424de14e686fed67c254995cb6853d4305f1daeff9753b5eb378f608bc321f90f4ed4e43b6932d89cf027b4853db53edea0bd0a473b90c3a6b3949c7ab1ad51e4d6f0ea7293bbcd69521a58c6ae4d123bc7d04edb681f428f59a325abd6a3923d106ea6f5b4e6da8e345724bb885b62f1dec617bd47b1e725a9d4f47cfb5a9ea2f539bc8f2b07d068c7f076c9269abaaf2f90bbaf37a9ed89b5707534cd83ef5137cda1ad4b57ac9b3b89d9)
(br 116
(br 102
(pk 9 27 0x372a7e95b6cce2483ceb33aa7856187c242fbd17c5237fa494367df63d5341d37a31eb04ad27c8d14892b6567be59159c37ed2b6c87703ab96534e3319255c7c56b2c9f21a093dbede6d1e693babdaca995a49fa27d96635933aa657768ae3295bcdb5953b61fbc85214abd0a5b2dfd6c59f13e0aef59a7b2407cac9a862bc10ddda733ea7eea2b8ee0f46a863c2bacfda31db6c7cb29a5fdea85f30495f1a42377699cae1fa5649b68aa128d7f61857349af50a87d9f31a7e56ff8ef2e2b8567a93d95f4e13ef34792cce15820fadd91714fab424d8bd799041fa0ad9de4bfc7a821561c69d69d0652ba988543339608fb4d3e7b2a413700f7a8d39812a999c6ef563248f978672bc69d7db7fa569235afa8c249659970654f0f8ae4b46abce546bd1ee182b9f8c35fcaf7da8cef1afa46abde5eb)
(pk 8 31 0x8b3bcba8c8e497d7dff87ddeebc435f4aa0beab11095ca36c9b518dd86b316c077567bcd84a77a843283771e9cf94b6b687cee3f0c558acc425bff0a85dd7c691b148d4f645a2a3542470b9a668ffb2c650fbc50bd67e25ddcc6210adfc410fbfd14f4af2e430b8dcaabfacd1a83a70b68735a9cb75a5750d90ba0d66c30f98d342b975194fef5fc9ed3f7f8dc868a79018bac920debb87cc6779b987e21b2e53d5463dfb1de3d6921a2bb5791e59e4f68b468b8ef7f75ef792e1fa709579da46ff9497f3ea8ecacc734ac6e630fa395e1f80e63418b452b30aaac6d67ada3c8c57f27b2562fe57545a282e8afb0accea19a411975e0cbd4863d51cfdef0b6efb23759ffa14594d0fcf51bbe5ca7aebd157f14a853f468f228d3fd0f3860f))
(pk 9 31 0x11c2b5dc79922e630fc2aaf2b95a0e52e4bd43f410fadeea1f520bd486a17dbd5192b5715f26493521d744d5741a710ffec92e24aac310c53f246e67452cab9eb2c653b3d68d2090aad24bd1eabd7f59a354669618af17864921917bd492f4aaff0f3864995b78f59b8f539cf8c3198a49572c82f345e7ac6e57b0d5a8a69872569abf9a4d7de1bd4e3f8f856d9659ca4f959f493bd6aa727b1b99c3f4546cfc25966087d53b773787e63493bbaadabcab4629dacc796787d06373191ddebf964df34ce191d7af219367e7dff9ea8a5746db2569facd86373395b248e8abf83c51baad402434aaa6cf9e95d0542193ac730fa7e8f1c9a8a52659ff0bafe4b90ad20fbb8ee3f3d6cb8b02ef477db5198d96670f90c327ac253b4fd257f2ea2a2cae9a8df9)))
(br 133
(pk 7 32 0x5f7d2af13d76d862f3598df66f2b63c1fcbfa57a566f00a0ead53924bcca6b4397c6e3985fdbe2ad41c022f1b90cbe6b573ed16ad4c69a2bc7df68f4b15f14920f1eba30e6d955f69509178568b16bb4c69b056e570ea33ffd25876ffa9957e7acff4d9bd962f2187f891eda695df60797ee2fb042d12a3b253b48af15eee85)
(br 145
(br 136
(pk 7 31 0x16ddab52eb3e1fda78b51323a2c89d3bfcfb6e6f3acb6d53ec780457fb16d5e496efcf9372196dc8f7b6f4714b5967ddaf34271450eeb7b94f509c6f2fb392f07ce5f1379e91d5e296c485e2eace58dce57e9bef29da4bf67)
(br 146
(pk 7 25 0x12ad8b3d2515423978aba0c7b5239428cf7eb71692df732ff21a8588d14c64b33a68da7d07677ad0975e724bcf34956851e7320ee1d964b548b55ccfbf0b8bf778bf774aa4a28a5235985f8ee68310bf76cfa3734b636a712f8eef596122fc599c8534bec3f82f79aa7d67a2add7e0f)
(pk 9 31 0x18e54b3555b3b91df615e21edaf8e6ed15b0ee3cf0f37f1dd27a9c8af2372d581d87f30af2496018f0933d24d647babd21f2fdd66c626a97c25e675b2dff537854e59f3de1390cb75a3d39b945afb2f0afe517b219fed92d1e03b4f9ac2e2d0095f0e12fb5a8e6b718d5cf69c9a5715c5ceb0a84b0d96497bef29da45525c11c6b43f0090ceb3b84b2c92960f3387dcd8f166d84a56c97df9965a48fae63a968ee75412bb0aaa53d0730aca29eb689dd6a9125f6b39eae671a081efaa92a6ad7c0adeb59c43af3c739a6b290eff59ca12b99cf377013beedd04ea8a399d64f91e92b71279a3f2c15a68b8af19daeccff38b39b82e822d009b12f9d76df66f4b0a415bd318dcd57bcb7fe59579a4b68697353a0b9425f67d078eb2d339787ab6ed451bf138c95f79ff6e6a8e6a733e18ff7a934b7e7648ef7bdd1e5f2d9daeb24e37909427658f5670f39af5b72cbb8ce023b5e69364d247579e6ed718f56b19e2a08cfe27d8b593dfb48eae2aa68562e69eb277079142f05cf0e1e645b2b57c735a9ad9f6581db6f4632f2389b255e16bcce404b6249aaf65ca159241e6a9a4cea1bf)))
(br 146
(pk 7 22 0x1646ef4f59657e28bfd39b77318a467bf0edb4ffab3ebbf88e209fe324dfcb69b48e5fd15e965a45fbfeda5f72a0c6e470b813bf02bf9ea14b2bfee76c2b54657b299356699c8e9549093d45fb1e8ac0f)
(br 97
(pk 8 27 0x134976c72f5181176597c7d4b7d979f63ea2b85cbecfbded6472a8dc4d6bfbe70e5bed319ab2acfacc5bdb772fb2cb65e3723cc8af465b11deace04ffd493acbfaf8de64cecb8a7115ecaccee378f269ea5523aac5efb45b3ea77bcce5b3d4ce37e23f8ce242f5b1545f0c67d242ea73efdd95fd1e7aa8c6e5745619555e61925545e1fc954500bd542fb79b0bfc6d8b4e22a59e53edb99c2ff79f6b6cb2fa2c2a852cd38dde9862f26acdb096599d4e7a57a85ca8f431defcf7aacee47090069d163d99349aabf169cadc579a437d99deb1eb4d38abcf51e4ef1eaaa8b15f7e42a9cd5b5)
(pk 9 31 0xfaf72fa1d2d5a122f2dace3c85b320fbd47ab4db2fe081b4d7c6da2d7d4a90a3c9a4f55715efa73518f5da8f58ac2da57b669ef5a0f11690a3c9aa430ad6aa334bde252295d461212db8577ae3c575b5f90a8f178fe1eb8af31799f0cb50adef168b8f533b2cae2f095ffd84dbb4bef316855054efb07d5b7e1f54270ba66d9ea4a9ad6eae39a3cfa2f43a64ae9cd80ef58ea2412b73a894575b09693de50abd19e6c7f5ad903e7af1358495eed417985d46fb0adf5ef550aff4fb993b87f0787ad6a3c9b15fe96e0bb4be41cb3ed5e3d4ae3036d547d95f33b45f1fd4e95e5bfa5e2b8ac303c45c6b5b69155f6446cb16ad857323589b17ad790cae7da3b21716886aa69f2a5f38abc57fdc82316eca09ac857da8cfaf52dcc954f811541e3d449c56c2f863efe84fbe4cd)))))))
(br 204
(br 92
(br 136
(br 111
(pk 9 36 0xe63d526fe2f7a64735f90d6a82df41df26b7b84a7dfb0be85132842fb6a8dbd28f12774d4ecc64da1d9f13b82218053b3bd0ea30273ab3e27a8574935ebcbed6e2f7d18182b5e3977b6bf6fbfc395149e2654fba58ea2f5ba0aec2fa9095fefb3ba6a76cf98d0efbe6397d1fc2bcb6c79adfebcbed6bdebdd74a6425f50e774ec864d98e491c5b12e20947b7d25e6f7ad7e9eab8fb49df4cb88bc66631cc9b30b46435396f1d6a57bfd3b4d67f0c1eb5a1c4ad93631c7a46627f493d6b8f0ebe90471289c64f6d1d2dbef5b8b6ada535fec471799360db7fb544a683b3ec300e396c48630eaf3e627f5bb6293aac3fa6bc8f72999ef24fca928758f6b071fbedbbe24a86fa354bc4d7871e59515e975e53cd61f9451eab93a6dc8eb47249ae8c3d758a36c4f348f7e304ca9e707248bf0c871d1dd86926ab594f9912a66ba4a78b5f6bc90dfe1f544c31dd40239c7874ae4310c53d814d9ac6ae7cc683e267e64eb4bd7)
(br 146
(pk 5 15 0x3d3913c8e6350a699c6e53b550ef71c44b4f8f92c7ad277)
(pk 9 37 0x927db56a5b62b95d2758e4bdca17d5aa269c72de39877d8749b478eb9a13e8c739f0fe7bfe91d253b59ef8e55e15ef6640f5cefc5518dd9f5084a9da3d2b7da4b1d322f44c3ffb82fab55ea8d8ec2a56435db9536fc5ed7b677069fb35243e9dadbfd1653d6adf44d52870fe6c6fd5c23dcc516a1394fab9af24943a831cc9ed231baa4021fbd45a64255a90c5ecfb541e913c5bef13e8b23ebaed3b5ba4b1d6cef865f933f5134b10c8fc7178d55999e8231e390dfebc90f490917802399aaf47bfd20ff6bc37bf0be675d16543d951f3e9bea4d8e9f3e83e268c959ab4e22bd578c78f69f7b87c5e54fd51a5895bd83027dd5c6bd9a0cef04d1aac6ff7458e44a10d386ed71794ee45418fbdd20fc5f9f07d7fbf07d66ae5792f7c510c736318f1d52989f1c6df1372bca4ea91aa861cc9efcbfc2a2906bdd61569b72439244e1c7adf2e94dfb9beaf35c7c8f1aa6349cfea6fada3e771aba7b91138fc75f95e447e61e9aa57b1deea949c96e43db3e6bf9a1d2574cac44fdcf4dcd722697460f83fee759bd15796387b5fcb6bbb4f53b0c4896d737946648f4cab8eb2674f2f03535ae397bf6df1)))
(br 146
(pk 6 18 0x49e99c3dab3938c072cfd8e51fb133ca89f1ba46cfaedf72b2affc37cb4ec7b47f50e1f26c9)
(br 161
(pk 9 33 0x2cdb2fc44ed767df91cf5b6e45f0af7a4027bc935cf5ace52d2c9cd58f5233c8720a9543bf719b61788cc5aae675c51c87584e782a919bcc693fba68e52ed96d55966bb5a54a93945016a88ad6f7c32d9378b7cbfbc9dd74b0c791fc3dbf54aed567711e7a0df73aed95c12d7eda8ceb573658042b4a97e243fb0c7a956b0e63c9b6cba4497ece575526d491f78c1213edab9c8cb6a94270ecae8ac35e311ebee30087f0933bdd961bc42cdb4ecaa957bd868a5703fdd9e4b0399e5b1315253d2e6cff1e150fe3558d2a0ac5378b5230ac070097e966765a7685025566b41d7cb6e33792d97321d7c49244cf56fb90ed1e84ec2b4f16db049e412ce5b4b61a64858704869ffdc4adc66d761db6336bb0a1871ef4252a3d62694c7578d270f6ebf5d4e43415dbdc24af23b7ed91f7e7bd25728388fe54a88f01c55ee1defb588e0f2fcb7c67628cd5135cc093c7d91d7275ab9856129a578dddc12b65a0b486cfebada3f2c039c9e413dc9d69567f4ed147903cd6a94157365d599682335faa43b57316a29bd0a0b73ce29523a290ac2db99f30f217fd7ef99f043b4a8d6371fd0e16cc83fb19c54f03c5f00e9fd720d4aec133b214af2f)
(br 111
(br 181
(pk 7 17 0x1afe679fc6bb54b9559b1617e9e732cb3acfacba32dfb95e5fada650e57aa4f57d5f1ce18eb7ba6426e26c46992fb58e6acb7046b39fa39d715fe65db7dae8324e57befcd231aed70cfa6fd5a383f83de8c3f703c7a733df4f90dae79b189f055c8f72c852f)
(pk 9 31 0x3b8d8ebf1b6951cd9f0bf6e56bb7d82e6d2d3217a5ef38c4bc2fd75e758b4fa8535e8d530e7d20805f6a93d442c2883f64eb5ebc8b42a43427799d70e5e3cd8567c8e4dc3ab9af862fd59e87f21cd6573d00bfdbe9dad87f38ccf72241a7e0a6a2c92a0ceb53e792d524db3e07b90fe336190b1305efb8744ce33955e58d79b8e4afdd7e1efd072fdcf2531ccaee3094fb525789f7283883aed53f4cf7a27e6483d18757de7bad7e3a9ca5696121dee55ab881ecfa6df92d8fee0bf770ffae0fee6269d9a4af5195c077bb59f412d7860e75e26fb0e44df60ff6d2b43bee5844ca7f13d466355eb1dc8b5f61261abd46997d2149b7e57137ecf4e56f2fce3c0274dfa1fcd65bfb12f1d6a07875e63edb358b45e997bd5cceef4b6862da5c1518f5f487865b1290e12a5586839ac3b7d8fb5f1fd3239fa23bced92bb537e266fa569afb358b5ea17df8667aafce52f5cfa2f44def3bb7))
(pk 9 35 0x5f61a261fa7687095f6a941495e35198c25071ebbcf16a46a730d5e55e58f254b3cbc17bd5da683c72ae35b38ff8f57379a1fe91317b48fbcf348bcaf6e3d47b3e434103c252bb2cce8ab735427dc8af7356fc89a590a3cdb135c795e1ecaa9dafc925ab75d8f22bc381e4753bb92b0f7eeb9d64367c95823d7cc79eb80e24fa2febc91de9cf31de2abc8a097b663da30eb7b6cd71ebdeff539dcd7f6dc4f877cf45b891c3aab3ec1ce3219367d8f3ed0b3eb73d3ed0a09b32aedab8d7ee3ffea5827a59aad70904fd7f38723d0703cd667bd5c59fceb43a092d9c572bd667729e5f5b7148dee8725e58d65f7be19f47ac91d6d51cc95b62755da54d2beae52199d354eb7f735bec2d4acc60f6587aeb9afc7cc337d578f55cdf6333b8e66972a14ff4b2f99)))))
(br 122
(pk 8 25 0x1a87c9fa0def7f8bc99cf5fd26f50643fa761f5bbf0c5dcdf720ffc97ef90aa7f6a333e87f9adf095f76cdf7a7df92dde4df72caa1ce509535dc4b6f394e61bdd73e6fa0be4e59639b3e1fc5e7a3e7d97d0c6f9f8cc43ff18c7a8e419d4f5d7db9217c323eff145ed183369a8721a4beb2d797f979fbb72b0bdf2b6a7ebf1a905dd0e9367c961951da886399249be8fea343bfd2b7ad93ead86a496b823bcbcc68b3effc83df218075f8f25f7bd857bbaf6f9cc517f3c77330a8fb32b73459b6bcbddfe437d8dd966b5a8f2334b22dbf0e0c6d9ed19f4b297261acec9a828745afe49773d198bc7c008d9779156eeb31de76d65ab2dc63bc2733cbc6fbf83e778b498d26f9199e6632af)
(br 116
(pk 8 28 0xcdf927cc3cdacf5b7b3d0edecf5fd4ee5439c6a9239a59db33ecbd1e5991e8cbfe19154742359bef23d4dcce11cde7af0b6c2f41caf163d56ffc82374b395fe6f45cf83d8076f75ea141dca4b2b83fe82465a0ebf7e759ffeeb32d9d654c781755fd075f0b47deef596cd4508ca2a56ff7d9062495df8546ed6427394481e8a37fb8cf0cff0dcfb798ddadbd9d45adfd3fc4198bba852b03d4e4103cccb709d5215cf0c4af1986f866b237e9265607a097877833fccd7915e86573fec8354e07856ade91a41bdf9)
(pk 9 37 0xede5b4ae922f0f8f59d5976517329f4953bdc5f736c5a097b97d0f396da7b978df2b1c8fbe49599afef5353b6f956fcdf3b9bd9ff439008dfeada5927ab19c1961966d8cde9533b5fd46632bb7cef2351c3f2ccd3df4ef9152dbec50477b64eb59b3ceeb67acae491ef1a93b65b27cc65b41509b91b4e59721f5fc1ec839bbe1eb827ace3d1b9784fa4d46e52b9988f2bbf3de28fe3e4bf1a7c9b91d46578e6d87e6311ccd57fe4ac1939334d065fff4b2f5be4ce4165ac80e01df24f14a78d25696cf0feb679209ca6a5628edbec024320e56a77a3cbe43becfd1dffe4f6256f42500be556ff53a76a1b50cd5e8a1f9bc2be0c9ed6a1f8554fbf162ac19b2664b3387f4995c8e03b3d1a0f1e9bd06a7599f87a0fe5a0e7b8bdca560fed623c1a4d9e07c7f17df9f74272ff863f48bab25d95b457a81f07c75373b6fb7796e68af26b5bf17d2b7a83fef618bf7a72633d56ceb1225fd02af7e6c8dd46674523c4c838f5261923e28d47b969d8befd6421ccc7f6188e6a6d24fea267597f56f969))))
(br 136
(br 111
(pk 9 30 0x2ae4bec3eab5e29ef721fbd0477924ceeceb14e0d6a9d76c8ea311c4947fe7b9f6dcc96b7e20fdf91460e5f9d685e872f7db56f7d3b3ba6a1c39363ee439d65ea37c9da86df3637eab0b9274ddb15ea7fb3cd8c73b6f94626839f71d2c13fc9097db3e434ed0574a849b13eb751a69dd0ed60e25e8f35ec6da4350ad93647319dd350e3f8996f7fad54e79b1a0e175492c66f92dc4def0fe7aae17bde0271780513a0e129af891df6a11993db949b218efb731b3ec753ad53b4d2bd0f861dceb1229d0ea2c1a31256c64943ff150bfdbe71333889fd0e28c59de310c58dfedf49c4f24f7f1e26d0c2ee5f482729634fb92f089ce34aeda4e5d5f877e639b1d0483f43d8eb2f01bf1999adf62d50bfdbed530d1746508b53475bccbd2b0a3f56e92a74ae434781389d51874c76d864b45cc8eb03adf82b77d9aa12177c6e49a86571ca6c75d18258d9f4ca5639fa93ef1d643cca38832e627ceb5730ecae3990c4eb3e473556e92df61975f546f8c5a995babd7)
(br 159
(pk 5 18 0x3b92b7734cd0ac1ad749fa19ff85d130fedf3637e19a59ea2d6af9)
(br 105
(pk 5 23 0x12b68733e26c37ca643fa85feed7b8bc4f15ede72da96dc73dff42fa723add15be67)
(pk 9 34 0xb69deb6291bc56d3c243ec32da335b47ae9768bda79deb545aac2bdf2d86bfced47d996c5c824306b0c3a399d5efa37a4d8dc1f633de1fd8612418720d18e6093704e7c6b92c7363f45ab97bd0e8292a3511cdf8bc172cf7d7f6798dde5d083e612e45f6c2db9218bfcd748cdfedf43c581edde7f599d7e2b71c6266ffbdc84abf7c90d6e370ebd713e12a3c86252b31a67cc89b2535d45230efc329f4ca464306fb9e7159f3dfb428c7c428f4cf11ceb8f6560ec3a0889e0a6448b48e3dc4dfdb1bee439d75f567d0e4d90d1e24828e39a9007b55693a5691944bad628cd89cdefd0d61b8eff5084e9c6da0a56158b4bcd7b56a8cf8fa763763a650ef71d65ed21a794f813b73639a8c6e3d2958f9f890f5c66b754a65f6fa2f63bfd42ed7cbdd144db4cd0356da1f09fecf88423a2d25313cbf632262e3566945436c89eac8f839ac738e5494fed3ddbdfe332a6647126ce42f6ca2ff5e542331cdf2b5fa2f5baed2c8738bd21a49cbfe0d4d5d8997a6aa1c6ecfa769a66df12fb48ec30f82f992d1cb8a1d9f6fa0c7a8c63729d4debfafab734ad3b06a49eaed422d23db267de509c47efcd2af0d62a5cbd43be91d66b7bef967))))
(br 146
(pk 8 32 0x572b6693637355464b0f8492bb24c90e76a5f12151679bb9a457b209bf2ca38dcaba338ac87532f4738e3bb39da899e8e39390a03a49a57f1c47517641d49df2385c2dfcd361d0b8a48eb363b1d64d89b03bdd276f4a4bb59fd4f2ca58420ef1bfadb64ac1e00834eb9edf1cdc5e79eba43daa656bb3bd256efb7aed1cb380e2897f14a4e0db6bb5e301d6a3ca46337289d3b9096eb53901dc78f5b8e6cfec6acb74256cd03c33712dbd8a39475987b65c45c54ec5f63324ab30941d9f393abcd6e6e7fb545fceb6d146e9b465b715d217a492a2fbbde04f9c10f70b9b8cdf6df39d8a5fd)
(br 161
(pk 9 28 0x1daa36c504f3d7388fe0ea1aa8bfba2d52cf07762475f8e59ed5412bdb15e5a22f8bb82ed27bc1d5cc17ba48517fb627c3b34a0e429d66b20eb9eb0e0781fd165bbf169e6f529d69f70e65bf372838c6aa079dd66c2d4738c4c227f7df1cdb6a8af0e2db57b46ff9a76b6eb30d14dc4151b35ee569f302a131876899dc791059eef3d43be207f9a1f5c48ed171b9aa713d50735bb586871b8569224b7ae5781f3244dda37411981ecf41ceb6b9ad2ce27ab38e4691fc6e396a9c7cc8525bdceb43aa576a703da7c07cedda579785fc972ed79b3ebb53a76694c83fab886227e6290e981539dcc6939d516bfa76875ff1264dea159b392aafe4734a9fb475b3932ae2bd0b6c71f338d7f4d24aa341cea24f1433ad9f43a64d242ad7add42399277f5c553ad9f61b5dca8733a9dac4338eb83cd70dc7f2fad)
(br 116
(br 168
(pk 7 19 0xd243d9092dd4f1379dd164463734fbbecb3e63996f8e7d5daa54e673d60ab4872d2dc6bd77a2cdbed2b48612ecbb56f6d5e4adae0f38b622ee560d57a0a681ec292ca97135fd1814294eb18966e2d9ef159c31de5a2d9addfda79eb8f44c9)
(br 192
(pk 8 22 0x185fa7a6b269cc8683d92de7c43f74534f8eefb1fc49af77a96d5e3d6481e0e7a7d46605fe838b4f5251eae4fd507ed1242517dcd653d6e4f8a1cfadc0f7c62d20ab855db0e713771922c57938c3a39b3dae7d549badccf42b950e8acf90c45771badd25f7da23fe8d76e97303c4fa1d4ead7b3eea76a2ad78aaaf53a6be7c6e45acbd4edb735c1e43a1256f47710a67f172bb6c9367d71a72b9eef52dcb71dc51d64dbd248edbad)
(br 178
(pk 5 22 0x3ddfe4f9364ff0e7538d6e8f35cdc6b9271772ec1ff5daa929deb3c17fe922e19d62d5b)
(pk 9 28 0x491869b1e8fe2b754a9e290d46577f89f125ad5229ed363f66c4dced71b3e079b1b75a0cff270dea6c6c5c525e911bece303d9f1ba6eb98607b39b147a5a0e3b43a8bb66b5181ec36bc3a09aa4bd20e6d72bcd5fd4eff69f3dc3b5480e42c384ebb8aab71d23dc36b1bad8af78d4736289243cd58f5e334378b3d38db37952ee2bc38a9ab67152556b3781cb71d271136d2f79e96ea4a99218926a5dc5ba91d39fb1027cd1feaf4e199441e55354a17a9f1935578ec40761accdf1e15cab214cfc1c31875489b67d2ef18efee27c39b589b1d3b128bb5876487076516bbfdef34c7ab9978d5ccd21ec27c38a70ac30e6f487614ad39934ee9b38aa9e9f1b3ab98759a3d4dd6dee772bc4dbd2ac7ec49a37289eef49724ff26d34b2d243ff4acceeae6c37928c7f73bdc50483462bb8ced4b5e46e25c94512c4b8727f6196d2515797dbd33e7f10f662bd5c57bb91f348fb71a59fcdca34b8383da299d4e5126fbcd2b24d8a7c7cfe5b8256e193e76946ae777100b3e8226de9075cce555bb58bfd1ac5dbd086f6d8dc4f83a853586f521b9cf6247e1a1cce07a0e6a9c682eb))))
(br 111
(br 186
(pk 9 32 0x3ab65b47c6939b1277cdee4ac0ea79e778c6bff3b29f9bd29e92f75baf1e1aac55db7fea61c8ccf55a4e9b54b967cc3c718faefb83809cd6c65fa2692960783f92e099e79c1259ae1c6b1afcd07b47a79cac49f367f38c85ab6783507095f6017fb3e829ad8b7d3b43abc5b4957a769a8987f6bb1c5c35de627ce300ad7b1c076f4b3eed5dbdddd0e6ab0dac2e247a12c75fd1842a57eeed63ab8578e47a7733de8d4e31288ba7362756d319aa37dc89f43a56bc9d402cfa4ad9c6ff7113a1d5b41700ea25d50ae905c9e7abd15f853798c6b98aa4ae512144f5d39e7bb540bfbd1ec4755e42bdbf767dc7cc72b6f3c3fa1ddbe6199a9d16e3561ee1a4f78cdfb721b3e7de39867dfd5af5e5529a12b1cc392cf842ec4f575cf0f5d724fd3b81c6feb83cae63a4d19862e3aa6cc753ad880e4285c1d432bb3eb75184ad62edea7521add5e7187137da0f592af0e83a8661dbbde781397898d9f3eeb87ad585c85c72dffcfb350e3d4d43adc5afbed03caf2b2266bf19d9133dbfad)
(pk 9 27 0x3dcc712359d6ff55ad7a9caf69f7ba56ed2b81e7ab3e42f98bf4b67ad79c6ff31b1ceb51b0c9bb65fbecf7eb9feaf5af2b81e7ad682e6c50a39f738c6ff337ccc72f50e8f5c3fa2bd6d3b03d04fa8296d75af21bb5865e3ece4f312f4fc12bd6e417dabbdc576b26d199e0d5dbfdeeadb6fd3ce569d9e62b73c4fae925367f8a9d6bd46bca09d657b656af2867db5c4882212bbde12fb4ac3f9ea6b0bb93adef1333fbcc9b35507b4edc31b1b6a924abc8e6df21adcff42a766b16a277d87f1d7ae56f681eb367a8497c385f237b76df69f246b6df57a6bfdda05c7f5b47fa6f02f1fd6dedb44e96c13fb9d89ad5ceac723d2fcf318cf6b8986b9185c5ed3e246ffbaddf9131cda7c86b64291c3bae37adbec5e5b8263147ebcdab99afcc2f2d3ccfbc3759ef460cdbd4af05cde77639d57e2f18bdecf7a432d4afda21ff8dfc53b3cf5ce2fb6c7be9fbe3d0e9ea758bdaff63d3d56dc6d7d69c4aed706b7d348e0f0c733257c42f7aec4bb71bf137da1751a5c9))
(br 86
(pk 7 25 0x6b2a8bc9638c79e0cdcb3c17ad8995a523ac4a2f882ac9090fe67fb6c7e2bb23a2fdc070c48b632f33c53346b9ae4a58f3e2d52da769b7e1e45edfb707ff785e8535e1d4e0799cf357)
(pk 9 32 0x75889b93bdfebc6a93b5132e97affad7d8735a6fd741093fea72ed1cffacfec78e31fee3db7178f3cc66aacceeb7918d8d5974de33c8c36b291cbedf5e6df0c7dcbc3c9e968ad6b1ba8c1aff79c94ecfa5e75788ab6abb1d67f9262fc6cf9d4022f09639d541772b58c26c3f98c6fc7dee5073e6ad7dc91efd148bc8eb516eb8a21448986d69dc3fa8cc6716fabce2aa69e672576e516b79efb738a3daf345c0e9de579dcc693f14ad3b4d1691d7656ff9e6aaa30354677239deffd7b6359aad7671ae75f12be1c6fd6bdc331ba76c7416bc931afe6a95aed9ab6578bda47a8779e5be66ae2769a5733d6add42b343a08cee4245e473b83c3d5a52b0941391a7dcfaf69c0e6dab5048653f896e267780ecf639f4bc89ebbb649aa571eb2303d0ebb2bc5aa74b1253b3b8675a2ea32dab8aa96670962e5e6a81f7e492bc4137e289dfa9db1c3fad8bde6d6d3bc2f9ad772bb8665a676798c3bccdef3c9bef53dc662bdcb3d8e6744cf517df92c57b550e85))))))))))))))),
(br 117
(br 113
(br 103
(pk 9 27 0x997f3cb54aa675b08cda262f03e169632dd7af0bf823ea73a83fa78f26f6144dcaf225dbdb0fe2586b67e902349c6fc6469e3ebcbe9f9d65a7cd6873a8dc8117808311baa3f6c334644c0755896debf51913b4398ab6c7c6e00a5464b6b796e3c39c1106170b990b98edf4b67cfd2f2da7b8f864f196d220fe1196d1585bb6892e8887633619fb7a226f4666b4d2530f60b2d8f5bc16b29a87971e433861063e151b9cbaf479750237531908d6e3bc3e5f5b70e82466215598cbbbac39569f4fa85632c4b4fa3d6e371d85ff48781a459c0feb7e1f4b7d3adb3385375e054ebc4db2272b1816665b552ea9c9ed340c6197e0612bea680b08c2bb506b128b20c3906325f1f7d8325ecb20afcb79619350d64cb6fd0e47d0217e6a3eb6835f4aad3e1da58736f08c0f3df866d835167517db44ab512f1786af)
(br 193
(pk 6 27 0xb69622991e4668b0ad854a33639874f52a0122d0c33a74987f2049a9919099b36cea40b44f57e6f5fc6695ed00cdc349c902f952cd3ae39178621b38c6af)
(pk 9 41 0x24887ac6bc916e45197110a6ac4ba24e0b378f2702f4ba14d96ac4f3bfa8a2963187556919a9132ae1f11087e31c1846dc976912318c3ed3c4f9917be9bcba179ed933cb8ba964ce5b08dca21174ab2702753a5872ec731a4e6fe2c23728842c918f584644e46515563b2c5e1911729ee964cd29c68cba378f6215b99c542e954de215d2939169051b216cb49d234cada0fc5954d25f5be75b8842b1f9177f00be2aadaf4b1d208c4f75ee53bd9693afe5d017c6cc18b24496670fe881fbaa5d8496832e866d0d9645dfd58884deaf0d0844ca7d4ba3e10b7f131d392a9752a461a368f29945af1a26d3dca58d78a9fd4299e7e2ae6d8460fd623ac5cdd78f9c995192c298bc320545cd0c2c90c2c24e33209c0a377a3bd5e2163967457e6722ce69c79edc11397391f63884e2dea35f3868f9c255baa9660c97d3e3d8259695fdd50aab2939d6a9bcc42cb2885372bbc0d5d69f44c795fd7e2206099b682c2987ef3418fb0c1f632947b59e2778b68f90c2987b1bd3b0a2f5ba3cabfa279c416961c9ae3964657f2643244ba4ef13c160d01d26015b84aa547b1df4aac311264668ca50ab0e4e2c87c2d743565b48627933836ac8581cd)))
(br 106
(br 163
(br 225
(br 158
(pk 7 20 0x9b71fa8387438d375239973396e3ccd7e8af76c6572bc6d3c29876bfd296d0d7e127661fde20d0cc84505c5ef377f859be7b6f8cb6cabf2d9b9f495635be1b5f190f13c52b75af54d323981872dfa565367d071f)
(br 103
(pk 6 19 0xc607c65c0c979abf98c22bfa0efc03ceb08c5f154382a03ebcf7e189e410f94a4c972f7201faa0a5cbaf89897f7fd)
(br 116
(pk 7 20 0xebfedb5493d8743e872d87f95052ec77fbecb6874d831ac8f1bafe14e9506a35fb1f88aa72c1c4907863ee94bcc731edadc14fedfe977a478bf0744d2e17fd091e7e306ba52ad7ea50730f294ba1cfb5b2f0bfe303)
(br 119
(pk 6 14 0x3f9c97e5d55b18a4ce1e454e347fbd9dcb1d7eb735b0a5d97396d787ca5550ca5f722f20e5fd11113de85f6333be341cf4ab53)
(pk 9 29 0x1f2acf8fe89e2f746899eacc59566d39453054894ab32b75eff1f1d90a89ebdfbcb26e6ab0a6839f4f113d6ebdc9d7f22cbf1a5ed67ece549b3cc6e2013d2556e3cefb23c9f423687d276d7b5fdff7e2fbdeebd070a6a51b43f3d08fd550c706b70ee49198ee5a12c11893a16554b3a8399d54af9608c7cab0d2237db9142bed6286cf5e59f786b22dcf133c887eff06c4c6b44c5f36cd1a7d7d137f8535941d1eabbd9ef45917c61cbd9796f0c89bdeab531a78693dbaf0fd529cda853594f793a9380e45be3bd8f487b66d2f7f675f7e52aa9c43fdcc652ac1cbe7c31d5ac839c595f492bbf97b2f7fb92ecb99e2f64767afde713c3f0dabfb3f9429d08d70d7a7d483111288ea3c330fec06fbcd25e7150b08d0735bd38cadfe338dac37d5fcb7cf8d394c3df556238a6637120ebe70d11ccfbfe5a17fd910506e5ef614c6e214d2a0d5fc7317f047ca12f18e0eff0118e5fa5738203fb2b7068537259e55ed7fb63949c1c936b2d9b9f4bc674be187c82f40d7c6473588fcabf96e344f2fff4fb1fe7c8cc30fa1d879e99affa112f5b5dd1)))))
(br 218
(pk 9 24 0x418b34291b3a1fefd3a43f07f14b457d2a1f725161a3cdf53f81fa9971c8891c3f0afe8de563c51f7f2a4e6691e755fa58958dd1eca692cdd1c387ba25e61eb2690d1ca7496ea4c6bf009a7c18bddbbfa3c960197bb7f4bf98e0734a90fa0e1e396197fa52277bcdd9f454147f13de1f4144d1683b3ac352ca9fef7978968b2ddfd9e513472072e5f5fef841f96a5a7b1c02266a70f2a6faa46c317dbea141fb3790f2a9a01a898e968f3d4bb5916297f4beb3ce56b478da3c9334a17a6542514dbf8a503bf3959f0ea84a21f67486bf41d2d6e7a971d89abefa54fe96ce9a30e2f378a586510a841d10fcde37b62fdf945c4bdcdbe77bd0735c6869e2a0138d6d8e839ad1eca13fe803f7a8da79ae5c6d239e876393c92d54ca65ba0b4f20d901bdec3d9f218751e9635c4d9d0f942be2f8ab0c5ebf5d)
(br 204
(pk 9 29 0x1046e4ca2e1aad524c9781a3e555f9135b87d8ec3d7bb61bed9ad8ef420ffce4754c3a467cabe72a854f56d8787f49c0c0d2aad89ea27dbe9f626a95b9a5f97f132ad7ec3839aec9072acb97ecf8d20895c133e1c076d0704a8aefc3fb6875f541d860328c78a1a967c0ae3d06dd5965bc4a85331944de9a03b6ce43adc13051f1a3aaac069286751a95fec38b37c99ac26a0f96c85369ea3549ebfd1abe7fa6184f48d869d36d35f4ce512fef71322d545503fa9fc2b61af9f8aad071540c5e6f155134e6d5293afccebdac8bcdec384e37be94d7fcb9165b973d5fdfdc873c5c5a25501def20f0f4acc3f3dcbd54cbec3fa261f38dd499bf9bc99473f489ae2d3dc083404f645887e0e50c68e546a548c758987c5445bdee57f46a886699033f9c069625903baf3ceeabf987b8cc3ea4fd2fb97f8c7aa9008d6cbf0b1ab4a806d3dfeab5f87e5c444f1d7e97e97bfa35c807ea872cf0aacb0d7d0f84689ef9ca4b91dc6dbedeaa0e3733e4ba0db1cc6e75fef7ffd0df2aa98f25d54b6a53acc94bbe67d32063901df934e4de1501c9904e587b3e371f4b)
(pk 8 21 0x31d65321f6e6c1fcfbec6e2edb8555586c984532ce39822a6ead8b298cfe2a10ae261d49ca9d5b1d2e95db0746b0fd4aad3a52741ce32629823421fbf026640c5fdcb3cde21dcb3afd1e3f94a557a4ba680d056e3300cb17aaca61fdf0cf0e8390f04b36d7ecea652cde944c5226a5dd5c91ea2395bbf89733e3b83a956e6449d5c9ca55b31e09ca641db7137a7b3e69f39bfc3767fde97f482727af54066f338f664fffa938e5bf2e692f))))
(br 167
(br 145
(pk 8 28 0x89bea5dee02c1117699cde2be64c66885504c3d9f42494bf04e6b7d9f48cca1672bce2de632fecbfc71b2579adfe67319bc66a99738fbdc841b2876a501d424a72e41f92faac2a6b3efdea247b45748233110698caf4f6412fb7486fb06889bcce617b815a2970abfe6467a0dd51d8a9e2ff7c679294f7fdd92840e19fdda2ba5e29d4b9d5ca65ef5538a0ef8babf41ccaae6de6d1efa7c6557da39e6d9c15938bf15cb8661a7127b11831d6c89effc3c677bed8c7517ce7880e4313d27238efbf11e65566713dffee6a778db4aa4e5d6755302853dcc4f69eebda2ab25da22b16437cd90df63bccc2a22bf04ea3ccbfc139c477bfa8897df2be70ef970abe5fed3cf1afc7331ef81952f717835f48fbfa4e476f99e675fdbe2a6f8d)
(br 115
(pk 7 26 0x2468f05705cdb2d9b8eaa9e2fe109cf14ffb33cd50722b59c7dcdccbfa1672dfd20854bc2f9cda71db6e848bd3eae23f142675b834aaca4e0d115fdf4883825f7d2387ff2678dadd1bbefbc15df167470c61f11e45fcf01df64a6fade1aaa82a6541d1e6f7d51)
(br 179
(pk 6 20 0x4323228fafdd5df35b44733193d82b830fc44660777ce3069968bb4a7c73198dd8465b2f37c8bce39a125c3f6fa0c928e6337bc03f4e2a27157845be33fb59)
(pk 9 31 0x1150eb9b62319b69f068af4a5421fdbe466bf702f365d13dda5f9169f75e5d1e321eff768e606453353a45955af0df2ecf5fbaa1d418f3913de03153b6a67df9109ef4197ef8338aaf22caf510cbeed3df26f2f8e63e3bd6bf8a46a117e5d0abbde6d9e8b28a46a11b5a2994190c426882b0acc8859e68e14034cdf910039577884c72e218fc3380caafa91a0d16ef1b5a2b5e054c90dd51c8aac3c22422b7c94471e334f632a9747579c5f2e61ef815aa82ac6064b92f2a0aaa92fbf85188d9f561e556a6017e877448ac46755fd23689bc7c91df8013babee1fe385edd25323e1af210bce108a6512540c3e0fe8ccf12fe0af149d56553791c065d38cb9d5f6bf0fd5f6cd125c04f1edd76b1d878889c40756df30fdef95f93dd91de3df8d9518843f5fc3cf86030361af7c8aa32825e71f7d8dc5e13fe913c377ef932a35fc0600c3e2f7c99d7f95df6e6d061fbaf0823302057ddf50faef3398d46c77bca212c348c6d4cb45172abf8f8119b6e6d065be9f0fc532ca1822786bfcf69ef9971a97dee632aaac21fb3ea24a5f478dd84e4738a45ff01))))
(br 135
(pk 9 33 0x134f726db1f7d0950728a65f29317b0817fda9097a94711d75264da53dc7e515e4e365a2dfb663c1d7ecf99fc4f2187e031ffab767d8e39af2ce9acb69397ad78cda0e7e9085d4a599056865e54421c21f410ed7fda96768e834f15a587d4e9ef8efb373dfb67d99984bc9aeabf9845493f7b444bf937c4825ba97bf723a8359ad128b09c8a3644b4cb734ba0c86a9b940cd36c9ec34725fedc02e20300cd4d6f905054bdab175ebfbb58ecf3aa6529745ba96bf8d3445b19fbaa6cf46815b9aacfbc4fbcfb74a2838d50e28c138b29da83a26132cc893f1bf4b0900cac9a256b7349a52ccb4466f97bfcd96cb126ae97fe5295a25d1987ed3d652abddb9e6e4cf36257e04b2930ff73137ec2569f69e2b08f2b825bbf2de3926cf593defe34ed63954ba12bec66e5cf9347d2c03233dca31495ff37c3e6fc3)
(br 97
(pk 5 22 0x345f2f797df42782b3e223b08ef8f9677e919efd7f8a7ca8a643f10b0a8d645e4b)
(br 131
(pk 9 27 0x30c8aa3618dab65f47be9bdc57f1a971119afe0ac56a3992fb0c5b6772656729eed52a2e104fc96c2bfa5b95267cd932a3c70f2a5f8cc7930535d1470533cabf8ceb71a6f9a08e9744ceb6d2a4bcd677d5e4d6e2bfa8d0610d9fe59f19f1c85588b623cca5c14e54d6c2d1345a5ef469f1fc96f46ce5b5d2df28686714dda825d5af08ed3c7e5fd56d3e693488fb0fd7f3afbb3fb469f35929d50da4751034741b5caf2c7688b13799634d3fedb3ddf51b06961da969a25b3a2682a9843d34de1fb0abc61b3259bdcc89f5e68f28cee444f35074f5f8535f5b69f5418f84f2651cf3b942b69e23c549ce5a2068a97c9bf52e7d9796e8bf21dece0dc32de0db996d56449a3ebf030a97d0d1e797035d57ddb0da8d4ab95f7263ec7f0406c70fe12cf84ac3b21357f3adb418bc7df6fac701)
(br 175
(br 119
(pk 8 24 0x174cd3ec42961f11c2a49b0d597df42a99dde1514aac77a3a2becb83e79c8ef89387ccf35a2970aaac861480b5cd888f2154bfd98d7e79be2e536814c9a6d4b0da3e6f8ab44479921fc65f8ef0fcbaa62cda5f13ce278cfeef5d50a0c8613e44fbcbb984736427451a854baef12dd487b35e671df063c614c861a1354b09d06df2e9fa429beda7c42223778908d6ea9dfa5a2aac0a2b26a4e1fdbafb4797df4865d39614c9365c719752c4bbfc72692e9ae502b0b4557a79782f9702ace8e8f1a82bbf8625a952c4b2f21b4fa4f2e03afc4f508f9c0aa9a0c8788a6843f6e50958e7dab61d9)
(pk 9 33 0x8e89a2cc623ccab13ce557b9bdbe68b7d928f84abfbe8561b71cd12fe2591f8bf7e2ac9647e28a6910afebf4117f7cd4068fe18b2ac57f4c869a23e1fafdbe442f395951a4e155fcdefb47a0afd8e4b7d91897d785f6e670877dcf5fd6bf4467a99bd270aa8c4250b4f3aa43dba8f094a8968e33d1b0adf63fb8a491c597cb2f70fdf1bd51b41a6923bea4e295fcd4211a94ff11a7a59785f871a1138fe9e898bd8e3c6fa691be898aa779fd4c68f7df763afea323f102a08568aebdd51f18fbecc87e0748e690ad7f638f1a3df4961b233defccea19704bb25ea15fd063e721efb5ba299dbe59232b006d94be24751b0ab1097463e4b9a83f8263f2956444bf9288f1a39919a5d7adccea231c2aa34e6c4e8e47c7912ceabf855474a0ac4c4b991d547e20ac683f533ea268a9d215afe8d39c22668e46592f0bf0df622675bcd))
(pk 8 30 0x68e7c6aadf2a500afcbb64ce15b7d2e99198df8de21f68634cec779b21e016fa6908426e510f9857e9a13f64df36b5e6e6f36ca39c2b757d4f73944c298543b554a974a5e526c7804f7e19b98689772bf41c97c354df2cf558cd2a89ef8065d55aa40a953497e87becd4df7dc9907f8100df3dace04ebf8564cb0d130a69768be57e1d61c701d84fa50a69372b384a5d419e6dbff279b6fe1e33868cff81265ef2b37e4e7bbe7733e73e15b4f0300f457f63b8b0fd8a17822c7030fc5e9510b3afecf87d0c8da3)))))))
(br 176
(br 131
(pk 9 32 0x3edb5199d4e9110902a361fd9d561e932e95eb56398d4f340209f29fde1f8843d8bc31b6b52654627e1a5d9f34fb55a13a8d6adcd0526ce0271d67c8103b6c7dbc19cd14cf7ad99c3a5d61a0902b50fa9547ca34d92cb0c31c0464191fc24f7c513e1298746de872cae9c80c446d2052ffe2d9fa66bcdfe9634bfc96b53ac8abb9601cd8f9119974cecb8986f4792cd6fa2f0d2173672dc50faadab5095da8225fda8f442e865a7db3388546c7769a4564b98e474d44dee4baedb51f1197150612870946d2eb3c07689e46787f6cc9481390fdf8de21238a43f1bf88f2189bf3c9303a8c816582dd1499de0d4d1491c2b518da877b8fb4fef528f212ad43f670b56d5d253da78c42b711b4be4765ac9cdfb0e3465c3818b7c54c9ee32b5438f251e8849173e671f109c8df864b0f9cbc7db39b896b73f4a68bf1c194d17902cb47be80935eebc81d50a046de931b3ebca6a4d1dbc5e33b0f1d1efa7b9950e36b48d2791bdc74f3dd2ce4e313b73f)
(br 135
(pk 8 21 0x96fedbb4bf7fa8968469316834aa8709468f2014522807b62cdb210e8cc0d9592b71ed33e34b79f11d4e335ac11bd57fe17ef8c9fe128717a2a0e597f6ddaa54b12df4a5ce22b2de7d26c7658b5fe014509d126b482540806bbd96038abf5a8849ec2f694171142fb4abe8560d5fed8c7b672bfafaa2f117bfca2c38d22afc5e5127b199bd05c65c3ef3ed904d283857441a27d6a330cbfcaa68819ca3656097b7c73e65e8f7ef8cc6bbf68a1cd2191f)
(br 167
(br 115
(pk 7 18 0x679682a1fb8afef57441ffd0cb7caa475f8e57c0ae848b3f6f804ddee59bbf41a113ebfb4fe279c5bc3fd6fcbe724460d255c5f5043227d0b28ce2457ea6f02afe3c8a41ab719f708469538eff74aa05a4fbf7d67b49a25edfb605adff2cf01ccf3cbdea2c3)
(br 114
(pk 6 20 0x31559bd06158cdf5c56a151057df73c6d00d750d79be8ac31695466d1ff41c2edb53805f6b52ab027fa88021890cc9a53f)
(br 97
(pk 7 21 0x1ef4af442332114f611192ddba22ce3ce86a7506672201fb0b4d1b563031f601d12f3bc238627b75466113bc01fd97f45f6c96515bc6f5fb90dc29cfc0f1da8643afb3aa778defd177c799bd562122954ad06c700ad4baa719b7ce554955969)
(pk 9 30 0x4acbc3ec35b875f423834f38e6ab67cc9552efa72190ff107d4dc2f39b277a099ed1cf63a566569e211b7bde5506898f9cbca57641890f8aa8e39e1f99d4eb2110d3c63445e09c15e3afe1f8870621d3f9b04664531c664aa22a211057c5e70aa44cd82b1109d3e264896822518999592e99ff4596050fc66c7cf3f1339fe0db0489f9beda544b912f1b80667ec823308624846b72b69108c1bc3f065d795b9556da7cef12472dae97df4e56a09c30499a27be19b440c0ceb68472ab5df2d65679dc4b704e486092dd2b6f84db32a673c650050732be47334a64de25da0521a4695df52540742329b92b3df7c64124233921a4695fbbf2845b77815ee477d93db8be819be4f1992b6fdb4e2e439868b72b391991289be95afdbc3e8cb46d8e36c5b2b5a96c3495d0e79466f5b1f03ede83bebeca2899ca85973f27e0e76ddf4ada43af3c623ef5bc313f06db61ecb4ae64f32dbdcef61a854ec77da0c44e4dff7cb9e6063046a534aac5))))
(pk 9 38 0x275e473211afa84a432dc53e93f1a030fa0d6e413e75b52e4d993cee27227a3edaf2a57cad43f7bd069753b3d7e8dbf87d40301a5c737aa79c6e871d3592f047d9e8d5ba3c97554d52be513df1f4d6079f237b42d66f12373d6f8e1b97d322282cfbb7ec41c0b04bc0adbe954114b1d56736c6d76a0e877d5aa95132aa5cba9af94cbdece4ba651338e9e030d0138565d5fbede6b51780dbe01e7d0776adccf2b1b9b3cba8f5b59636856d3ce45fc67e37c7d8e22664fc870faa0eb57cbdea54ca269767d100d3f4699488c66976fb45070fe720ff996f3e3992535a3ce26efb638bddab57bd4b86088d6d67db44ecfa569fb7cb6ba8396fe8663fb0c646d689ca26ed4ba1c0764811ee3a158e6cf92fbe2d2fa1d4ac77cbde22494d68f095f667468ccfb33a3d046d4ba543e5d38ce31389fbf41c81029ca2655a26f78cd2e8759fa67a08e60561a2afd9f5af16beccf32b7a3165131c73e648668917bb7cde7271bf0bc0c99391c60736d8de0c7ea1c82075290c5e9341f463403554b1db33fe0cb6cb5f2b514a6bb54ac71b5f596838bcba8723b455633d1a26334b9021f69))))
(br 99
(br 218
(br 163
(pk 9 27 0x6fb90666e69714087d0e199b51321c875f8b3de898aa34199ba0d642a72e39659b67d79a580aefa55ca4697378b482f34bae94799cde4b65db2860e41b7d025b4737ffc40b49531935df88165be82d69df590a97ce5064b5b44d173437cbe18832eb6a997d165e3df07238180db685a69074c5a5c1a32b3db1176dbc39b7f4b22d8385a957d0a6b52f1bc7c67378b70cb22dff0c4814a81806960e93d2872d04b36c375bb360ad0f20eaf48c9482525e2736b79af672556e8b72a084a495f667b68878bc069545a3c977f19f0c3ebba2418a206b67286cd2d8a4d375626f67d042b4a923b60fbce48c4f288576e394c60e48c351c14a3834ccb6bf8a6ebce506e88a23a4db2144b5fedcdef68baf23afe27cb862b6ff239d7a477f0e941cf5f81d758c952eb76e0fe185f9f1d61d838eace54fd83b79c10208c768117e3cf3cb29507141da2b0c64b77f1611e69357cfa062fdb259ef192dd1b0d547d41829afa3d6db7619bd156d9f3f99)
(br 131
(pk 8 30 0x9a61db15358c5bc67408cf9e4fdc8d4b69636a95962179edcd06acdb742d7a69511b3e2dafb78df86839025bf3478b68a3f964b108d3f2f2db05f4bffbc9b46b3320ebb65b1f2d519879f41268942d79d1e35259ccb84ca3cfc1fcd264326b3acc4817d3925b3d6af914c9f81adef35d0628e8b4188ece72f95a93346032e8ac65cfe2645ac92df59af54fe14d7f23ab12ea3df683a267996d37e45ff)
(pk 9 34 0x1f4fb9585e32552eb881fe36fcd20d178a5f4152acc8cbcc6d4b8d5a25f89e1529f06a5caa6f59723964a5d3aed81fed8560d6da96372c19432641a97348ccba75be4cea206d8db69596d44b6865fdb9961a8996664aa964ba6668966765b887f595f936560639194bef30cdb01ad77c0cdb378dce5134aa1d2e6b7d659753436ccb897c660d67c8f0abe4be8289b3ef365d7d37efbce29f50246ace1964bf8d0c8765b8fecfb0c8d8a5f06d1873a3fe7d9a32b079c1df87e470a9bdf6352b7134574e21a51b64ac0c17ae8ec3dfa314f3fa6f17ff97e40e797edd01b9084037997d6be2a34d675bde40b2d648ef92ea56fa2fdf1756f0c5b6f6197464193325cf795902aa898ca53e89a0e6b6789f3acea469abe902cb24a79d64660d6fbe5fed2f4ac4df6f19a650772be45e03412ff347c05665f4c4d65d75eb539205963303f6ff90cda4478722dbac8de5e0ae1b7d1a9b3f)))
(br 211
(br 131
(pk 7 23 0xeaeacf7f33db498bfcc9796c5311edc2df92ebe83ed23aa049f52dcfd2cb604e252951301b89cbe5272e9a4563507df49669d102a8b5e59e5d189bed8c8dd737e17e253491ceaa7596e6d106413db82b507d4b464ca08325e758d5b992d9f1bb0c99a73937afea101b457eb3f6ff)
(br 163
(pk 8 28 0x318b50a4ef792ee55923d09fd429ad7b8c5862f5230c99e41976748e932563fdb113c58f9befc8bc30e62d54596f512e806cb91cd61d8f1a7eff5ba4d7f6f75881693fd7e5a37e5caa0d7aa51509752c6f9a090487d02b272bf333ec7a12b71e060baeb45cb9781281870346fb2df3d5b2e92de62f44c07f415ad5ca6719c34ab5d71204ff7a4bdb02626d63d179c80de7f504b67a12ff3960904bda43486998f5178672bfc721a9630e5dbc86bc7f44128f4d7d3a8cf97d950966099fbf987f6417250e94a6e0bcf613db5f878c3e18e7a1db98535196e7e5b373746330a734a33d49513373b221e6fbcb21254f737fd7f6e13dca2d0b43556153592c8efba2239e6e692d6c2d79b69f13d2b5bfa5ff3e095517a3cb6ad8a87a49a2b50aff2ebf0399)
(pk 9 34 0x8d5bbdefa1b8c9752e9919ad5e6e09029a14dbecf835c586435180d4854ece688a8bc83eec38d4cafe972fd2e95f16f945344c8c81933f4ebb60b7bf239a4ba2b04e8a36d92b0acb51acf5fdea9df7eab0a6555aa9cd6759092bb2234573ea15256e2ea50fd91a157b979c434d1c3373df3ece556959a57ea1f785972dea24091a73f2379997e0619f4a1206aab445efa45fbdb036cbec6603997a144995968969c89edcd16693dede4aea59e5d00f7cf7550cbd4984a871ba6b3ea346ff97e2d9064605205e77f1a8706a659f7c65d2da6486679590e064c80e2606d19c504252180f440d5502b7e03df0bfedfe9616dcb7d5c5047a4660d86bc7c2f0f6d8bc66e64e5164cfc94e53db1f07ce4ccb633451bb3e670f902f94316cea1dccbe46e5b1f3bc8125dbbfcb6bab522b4a6b7d1b3f)))
(br 204
(br 163
(br 116
(pk 8 27 0x41bce3ccb55268fd2d84a4954e876fb4a89db83fca4d5fc4f0301fb7838c96e7d83aa97d42416dbbaca7ad9565c4301a948b530eac9eb44cc753ec06d15f79a0a0467db095e633410edcaff2d81a596c19cfbf1fa6dcddfe1294f9c689d2e4d9d6f33380c5e41fe8ebe525833fb821241c64191f1540667d4ed9f6b7a2e4a2da7a2f0a6f37d1edbb79f87aeb44d344dc1c8225fe79aab0cbfa0f524fd6d2c557fa7e87408863309c898baf48fdb80c12198a4d8f67cbf9ebcd9f5bfd26c123d3f3714fbf6b)
(pk 8 33 0xdf8f7d90f7c62d54d4a9307f9470479e48d2eb7206097ede3ce1fa143945865bdb2fec8d603e22f4fd342dfa5f8dd9f21834374942bcaf791662162ebf3c9ec832eb5b6a4d861f8bc41bf919174251439523799e47f2dfdb2fff1a4f890462e5712fa465121e53dacce48fe9f50227ea04e1f3717925417d48cc09119441af8edc979a3381a7ee46ffbd5335b0cfeaa344c298c506b69a0352a7eaa458df23471cafc32934fcaa8733106ddbe7aa517adb484d6f7bc82d215bfdbe159730d1c97ab1a6463acfc692d4397c728146ae901bac494825f43a264701d2e2db722cbcde45d93585eb6d241fe9b999f0c93ff1b993d640c0350f28de3e33d124637e5edaf8d272380d66d07509441a6fb7a1d1a9a9fa4c6f5bfa554b))
(br 131
(pk 7 28 0x27ebfb731beda8b5b62dbd3ff76e693db2fed6fa4cfbd9e4d409d67223a58336445722ff90356f131a8be350c92d7d59f358f7b6245e45d280ce505ef1f0839b334679ada7484f9a4b10902f95d2938a6b530d46353ace4ce40847b696f949c567d17864ef1033f5b6916d67bf07ccfa245ff)
(pk 9 37 0x410eaa5218de1fa1f6e82b31a034aefd5697b6f78cd0e514d7116c065167bccce33327b9bcbc67d103acf070df8d4582e20d4d0d406a70fd569b6caa6f724cfd06403676b1c86535f5265b97835c7e4eb2de7c5b0346ac80633864091a67a3373ff087891d98d289eff667068a7e66d96f74d2fa06f8d0fd56fb6cff54c8b4fa1b64d21d90f75408cb668c68dea245d09a5f25e54cfbfa6e087a9fb605b6866ca7c648f46a4e1506ace181a53ffe19b7da5ce08d528119fea1db4f90cea2f7bc6eb6bfc5a99b7064af38ebfb1e714df5c6dbfc73865b37186f3c08c057bbe5fed25b7f54ae282f50467d8dfcd86419c35ba4a30fed7e8bbe7fa288bbf6eb2b60617a651406f7337a2346b6c4f67c86898350e5117bea69bc264357e8db69a4ae9495e7d4764aa2881b45fe9633edb880d3368a93bce89da7cbfa194788ccfe522aac0cb684645825fe68f8bca38126b55874071ba4601d9eff0dc76bea52dd4c13f332fa7cbfcbc99358a84799f70cc87b9205e86b074f9824856a1dbe46640bebd49e2633f8d92d843edba8dce4812587edcaa7cb4a6b7d1b3f)))
(br 163
(pk 0 0 0x0)
(br 190
(pk 9 29 0x186bf21fd835ed92f79afdf4b7f74b9f5c8d5bf6c71b66e3d82256bf7a929f7fe5b8a0ef7b7e064511714d612fa99264354695884b7fb7a6fc16733c01b98ac4633c590c7304d6a73adcae267cc8f92b44c03fff92fccc0cdb178ccd61f5fd6d7ca8d9e823544ce5be8b9a4c99c4a17df2a99d6faf7358cdeb3d9f518f31d76dee333587debeaad351c4c83fe6f53433146a2dedc4d6adf5911756e67e411d76c06bfae9eea77da5682330953f4d691e6737e3701c3f108a4aa697bcb65a6b1aa1ca29ac33adf45f1a0fa0401db19dbc3e2f5bbfdbe1283f7e9607dd6fa193396ed633fbc9fa5897656aa32dc10de335322b93cd749ad21a9f67e812656ceb25ad546725d158bcb8d0735aa62d499c902c351b3e8a5d34c4c69f91ca3efdff7b)
(pk 8 29 0x7d992654e72cb8a898379fbd2f63a7fae8df2e0a7ef0bda5a2e546942b7179c954d2d172a37ecf79ea9c328b7ca270ac3a972ea65ca0bcdf6e693037b821d50ef7390a61d4fd7b25fdd92090d1ef74992c321d451b9ca6cacff7d9eacdf93fcf8f49a68ff975ca15b3e53f140c61a85ea08bc07c4419979b39246bde8a5d270ae3504e526355f50a6ab32525bcddf91a7b208c939eab186bc8b4687442373db68868d89cbf4691ba2353ad964b17b0d32751297b5153a2f76d3029390d0614c421fb2ce52e5534cd2fc97647dd9e50bcba064c92d9e9a7b2b16db25fd79108acabc48d6799c327a51618531080df815fd32e2bdd39325b8568e35168dec0a26c338bd468df64ba72ebcd33fb62dcfc29adcf4b7148bc5cad15fafeb51f))))))
(br 92
(br 211
(br 145
(pk 8 28 0x2da1ef4056bf7d5fedbb4025de2352fdf4aad117b916ecbbc259c9d79fdd53585ff6529be78efa10976ddf1eff84bcf9a5f818fb6cd30e716f894cf33ece887b0ecaa6f2dcd2ea4e3d4d510948fc4a53df799f7f2c9993d9c6d56e17bde33df37ffd7ea12cafc0c2f6f9e9c668f1b4f27b16b4f9be66b55fa860eb8736dee822d27b49d6a554cafd42b744e0334b3eff438dd35db14d767)
(br 103
(pk 8 37 0x38a2db415b87615becf95e56dc4491d16d046be70b47d8780e1533df9f704729eca719fcde18856a158f3715f282fb396f2261a0ec75e8396f20dfa3d6c9b44c06275cf780c4a5b4b037e96a5e3e62c6a6b019021292c5efa15ad5ae06b7904cd74d75b693cdcd1aedebfb245a2abce21a8ef6b79902211694a0909faec3ccee48116db4ed3c65976a58f4f48cc21bf84f0f92e9c71d737bf1cbde038b564ce4b69ede1e3c35a96a219a1aabc03fd17e79ae697be1c09f463e877d8dd1efa1d6df6caf2580c6ab22ff541080efdf4af25a8c9ed64aab5ff)
(br 97
(pk 6 19 0x13d85f7bb2371e90bdeb533f9f1892ce54afb178b33287ae0605f32f69cba3aad2019e9981ad6a4f5290f5c6a4b036edfa6933148a0145abcaa67)
(br 193
(pk 6 23 0x66b26361a2d6bc25b9b21a2bcd84367459a48149de74e1be6a587402009086606551bd5e3568afcf57f)
(br 135
(pk 5 13 0x8b4507bcf2384a93974992d01b3364d36d7e82b5)
(br 167
(pk 7 25 0x142cf19bdce4d6fa6f7ca4e5568afd7f10a093d8128e12d3c6f23d9108561a67a899ff0abfafed875b6edb5e2d8373cb7168667b730ac66bfc2e667f5d063f323b4f4105642a74eabfafdaf6d0f19f1e3b2febf8a036dc9f899fef339c4efa735da4bfb5)
(pk 9 34 0x7d37bdd86f7bcdc5325b4d23e93a8c0259bee75aca285e8787664ba7282c7478ba559766a58514b1591c1d3515296ed43848e4d4714b84e050b47c592f5d4541d10138d59eb24321e71a5619ca3fcc53ccb8dfce22ea69c62141096c8dfee7115a2bcd7f16fd02be26f61d1896c3030364e4d378878fafe258ade62d51aa88e89b459cbdb49477f6c89d04c64235b22dd52184ad3cb6dec4ca2e68b2ea8b16e6d12ee78b304f487486cf9de473aadcd56313e92196df8c725e69f867d51b2f78dc6348c7b0a91c67c5c4c8b9a2ce891cef19f5317321a4126acfc7b9be216adaf76e5bac90c3a477bc5ad12689b6de36db9bfa8b70d4f6679b9b22eccd13db98f193dadaf365d0ae84cf9356d69ea1b2061810ac4aa10f8f7d99a918040689a74da82b5b44e03bf9641f0e8dd05bcce7247019996efd2719f35b1d4a82754cf7b478bda25eedbdebf6904804755292cebb6037d38a3b4f8b546f7ad44f34adc8b3355d7)))))))
(br 204
(br 103
(pk 8 27 0x1aecfb754a8a332fc79c48e4bf8275eb84fa51f1ca04726a29f128a77a1f030828b73ae7af9025e9d46aa51f79b6720a587395827ec3d3f50e35faf7db3ef771169781df13a17382676b80ceb6141a4b1f47a1c5f6c7252eba1df52b22db414593ddb8157279b03711ceb92c7323c4ca75e6df6e22f3bd4a0319ade18def79024b7d01d4a3301be6685e9ab67abfb25f87d5e45a8c8e8741c6edd0900bdde6c1fb65b357bc6f67539ac4f205f49603551f25ef72054657adb481f12fa07f89edb2db7adcb7130cef74f83586b54d2a80dfe8721)
(br 175
(pk 9 35 0x19ef4518f721fa654a1d7afa2295ed73075061c8f2d2a4f4bcf3479cbed070a37cd028e7ed9209edb9e6a51f26848a7dd655b025169e1f1b90ef616dfc0d4d5963bee9c7172122f5731691eeb59c330ae28e3d0fa2b75f462514391c268c1ec5a2b1d46c3721f1347b2b13e2cd7bd887f9c737f223144346e471d74edd22ceb02afe2d06897da66267145a56bfb1d468addbf0a7c8fd73ac0b161f88532c37d9139a2f7d1691d0e4da30411db9bc56226b2bdc5bed8e2f3622b5bafc254afdc6f44c899be9c8ebf6703b16b241f73ce71b0a1f23bec8ba74d338b52b17be9a8828fcf455ec15e18d57efa9aaf2c92b0ad56dcdc5bec3f6e6c3cce5fd3834a2c317bea1caf5fe4e3e33ab9e03bdd7f51afc6e37ee92b939a22b38a89c626870b152a8cdf32474b38b5c6a3779a5615a3c99c77d2583bf8b4f1f5fc9651211a9de61ec4f10bea3e94d3e4eb733a8c5aaa0f955b9b5d2b032f6f769)
(pk 9 31 0x33671787ef61785f0767a69d61f7f9028fd70acaf05fae57cad7e374104ac8c6f8c778cc8e710db2671cd5f12c835bc664b20427ae9991b97b1fcf07562d7bb2bfd08c36fb533cc3b2e2f36671991e0c72fa4e22b30c5eb5204b4bdb3c8be3131678cac07d705fae728a3510b3e3325a26674ad6bfe3d1a92d9f3387cdef8d05c69c37a66c8a76f35c2a018b55dec42337fcd49c1d77b2075c2b7fb49155e17b1f595aeb856a134a9caf6ebfefea444f5d86693adbaf72046a4b33a2848ceff1a94bae4092cd7fa6baddf46b142f4da1bd85e23ebe88b7d77a1a89633d7f8ca70024b6bdee69b8d2af1a3049667348dc9baf2b20caf257a22b5ffd82fe0ebdbaa7d2d63aaceb259ae811096bee9bfe008e6fca2dd17a954f346566b9997f18c0eba5ea854a227857324ad9f199d4ef5aa4ebf5ecf6cbe30fb8818e28f21a95ef19a0da7dd7a8f5cce0696bed6e2149d4e57bfc6a6955)))
(pk 9 39 0x116659c45e4b7d69f34bde88b48f6c2d1f93d936dc4589fd99f7f19d6d32fb4e215a867121f52e8dcd653adc55a91c3a016f0d6ca4e3387d7f47a946acb5ab45a40601ff97bbf38885062d27b53ac804d1b57d9a5e9c53516aa2647df5fe8ad15aafd9f413d5796ccb4b528bbf4b624b6de2d073e27df335a3de96fb5a7df618edacc19053dadc57c505686b55080c7ab24b17977fc359a67958711ce297ece376143a409d6551f04fcbff7dda919442b47bd4d2ea649b4aa13887f0c1f89d8e1288ae3be6f8f94f7c615b1caa758cd0e51069754abdb0c250307d5e2f37d33f4f70737b142b7990d9f33a27068cd32c71cded1e40be8bc255fb780235b24b0bd86769a9e8f77c96bf41fb0dfbc9c95a7f395bacb1fdd0422effbbd264f5865184e6fb394a16b3cd573438e7cdf47b134797e45a3df585e257acb0c1a9a51351beeb4b02b2f61bee5117bcd0eba1c47d6efbeec29ca3d86353392d549ab25504ef8181a9a7ad36c9925a0e6b7ba26726fdf9544b4cfd1eb3967fd0e3d69006f694673516d2c6b3657bad7)))
(br 163
(pk 0 0 0x0)
(br 190
(br 119
(pk 6 27 0xf1d3afe4098c2518ef90745ff7296d2c8a3e1fc9ef54be991adf835ffbd944aa2587e697fc41a292f67959)
(pk 9 34 0xf7c3c8141def05ab2d5e78f2f741856bfbfdef0cb9ebdbde4671472dfabf50e350dcb4204025f6f007de3555cd0f5bd55f28993f13579614eb43db69e12f9e2a520cbd6d5fc5a158f29580d19578dfda5efed6eb227edffe1ba1c5e66408de9c30e9546e63db1e43f5fcef01c5a8215bec5fedabc43ff7a67990fa5f0a6cf9dfc43fa1d6eff5aa26e5ef23be48159df2f6e31a0f95ebdb481ae798c7c9595bec66435a87e8333ecb94af50942435a90f4717dbc918acd2bd8f35087b357aa40be4d6839e707e5ab2df4992dee61f0631eda3a56b58d284760f8feffbf0f54f3237de95f7e5b4ae84a1f92048726d94b33c1a996f1456ef25f9024bff1eada946ea1094d2c72ccadff131c8bd9d3f26ad9adee1d9c8af50dfaac6f675abde5151bcd0f14728f52a4d4679e2c79d9c963c62116987c8efd071bb7c1aff5fcc3c7eb52abd528a6a1df45ef7c6816d3afe5d67bcd565f99a94d62f5a902207de9fa6a1f7cde557aa1f92d323e7b8b5461f17ad94a408645ef78b44d56b5349741fccce5f2bf1163117a1df59c331a0cd97f88ecf55a5ded864f))
(pk 9 33 0xcf142f21f4e21ff6dbe5ef51ad586bfc682a8d958bfb7ca870c6f5864b5b455785a5fdb1f944ff0fd2721ad98c565b4710efb1a72ab7bc813a90f3c17bd14fee1fbcc5eab23b3cc6877db6d25fd3d86933a8c32513da78219507a751b0ce50f3f1ef8d0bcfb6ca34eb52dc1559439e7f8aca79f98c3f6f063cb033394542693ab0c5e4b7d414fd0e36aea26552d91a46e8b94337cec329e7e18aff2c837f531902ab27b28c58af993df34f77d84b628f7989f3cea64c97a0ea32a7dab520fc86ed68996bf59f659d50e03396891a4cb45ee7bdba7508fd34a14d06cf43a2693856539cb2cea36b4546a17288b325b31399a7bc6907f316b52d8fc8d1d9168e7c66f5b692e8fba731a0efc06ce4fd025fc8db69fa594e45c6a1c42f749d6a470fd3406578057f2e8670cbf25ffdec13dbd39417aa630a7a2e50fe9355ad4251ecadda4728865349b32f92e85f7b24e2d45a086486bd9756b7e4af3e25ff99fa311a969fbb51695c380c81b20c5a2e522c057949cd66910974af1a546de68c198cb77fbd8b68af709bdbaadd6a86bcf57e031f))))))))
(br 116
(br 132
(br 163
(br 155
(pk 9 33 0x37ff8a018dcb30ef3fb00f1c512d1cafb9a821d55c7887aadf9c0acb98e6e2bf7db440c2a6f0cbffa61d5bb89b8a2fce13f85a075254a1e75e03be718d7f1b908c2b0eadd65d511cca97335afde6d15dc9a086687d5965a471b20ca2973752691e1d7c54b3a431d544f357c5f87599c61a2a609119f9cea0d638dcfa59d67d2c0aaf8a9de93928a55cd8e8e8f01c4f189f9ca21cc8786ee23b5fbf9d66da6719ad4f59e79e65f16752b3697f1816b2d7c6581911f2ac81b52e21cdddf1cd0f81b759b1c9653ecfb4ce3bea6380dcb2a25aa4d6ce3e39aae64dacd7e8f674e3258be3a06d4db17f1e0e996360c60ec2819dccb03b3c1dd4c89d0f17f07d316259875f2233eda6ce8050e7517f2fcca9ab9db2cdfc665a5883a27cbb317ed695698e6811a3ce332acd0754ea4ff4a8e61cf4d642559e7c6b67bb2a41db0aa9639f764cef138de4bb77408cc70e6cc2a118ee732ec6c1dc2767c06c1edc9b1ebe35c3a556c65a99c667c307619e3b5fcdc3f211add657e678dbe35f7159a55f6c75b61a2bd1ea0d6c3782aa115b478b49b5f522a3da603ada9ed200ed35fafa874fa4ee69bef0d6e7a1b5f714ab3e71acdf19556ccec70b)
(br 183
(br 111
(pk 6 16 0x1d7bb888440c225126f0cee439554fe7d25f5484a83e24bbee68973ff33f0cb41d278452f6c1881df825f535bc1161be95b1b)
(br 131
(pk 7 21 0x8534ff6f529c6b30acc3bb01c36b7418b3ff5b8586fd799f1f2eed8df7e5bd16597eed748b51ea57d28a2a5c52f8d6d3f34a856606278deb682d76d1f7842382bc82c03cfd76a1452f266d5367d96296fa894d6d95135f529d2ebca7a7e5de5aa61e9156b10f760623c0ffc03a5c17a2b777)
(br 119
(pk 8 24 0x86c01370351c12f51447e211efc2543a2aadc6461b91e5c47dfd99fe0ed2ec352bbacd7e7a69274475585488d530d9eb0ccea54525acd1efab749418df81c23c19cbffa211ddd7e8f61a95a25f7024d1dd1cf4906525f93c9f86d26c7c12a7d5383bea3d56c352a1c87c569fd6ecf8f4ad9e93f24a1f47b3e12a1d7ce9b767290907a13af09ef347dd9dc2515fee57dbec18a21511fff891)
(pk 9 32 0x1429a4d430959f27eeebc92ff18ee1a4be7958e74cff6ce55b0b2daa87b07ab328760a9bc7c6f12fad65ddf81f318218cd107318738e7c5d8fa1e8467f31a999f04b5a046b43d993f7189f8c4f5ac24e367f0c40935e15619c6ab413928f4b0b2e414b3ec5aa559a7f9661aa6cfc7810a4a624b97d853d24b30bf46ca17f9f5edb9caee09d1d2230248157322372554de97f96a50b7e81dbb494a57183e71d84acb1b30b8672a5615c528f8a3cac668bbb6a2b8834428f77388761c6b659567998954257d8857e92be414b04f1204497e9f5c68f439170f3fc8c45cc3f58a7e4fd79b5efa4b67ce310add768287ebc12977db6443584a2117e4acc7a87be8d70e8f2270463948baf2d93c17a7f11ce3838cd8b69b38d4a7a0b13e5c237e0583bcaee7dc1208d83f6e6f1ccc3155569f9bd047c73095846b6fa7ce10dd78fa0bec735b9bcce92bfe0c214b92eee6f302cea0caa020dcd21f22c3d7483e3d252058347329e3152c3a0c4f37bec0bb650ff8163601d113f9aff57))))
(br 106
(pk 7 22 0xdd5576c75f0922d9852364afd7fa1cee439421f0d6386ed78a2b3011421b6e3dfb0a5550fb5afaafeff08d4aee0c237f6e6eb333a4a5c7367d8eaa1bdd9763e076ee94e58700bef0a246ebdd436ac46e870f95202977daee69665ff8c872fdb086f4ee3dbb67c02b77d97d6c73c316f8ab8e57752a292abbff4d712a6d7afa8530bfcb065715fecffb77c6b77b)
(br 99
(br 218
(pk 9 28 0x5a6eb3654c1227b703bb71138ee2e65bacc916f347c9a2ac326894ac47443ea5f63bc15f2cdb3fb3af30196e87b299ac3a2ffd8ab24f2513c1dc154c50c54a45150540c4f2049a360de1ace7e1b9660accff0eacdb62fb0959db74b01abe29018363a53f56292b3697689a48e3759a6c2ff28dcd62c586b306a48bf58ade1c411b4b9a54a03840c13159929b463c4d4fdb9a8aa42520e29c435ea85bfe2792cd2b36f2dd2afb54911a2b3a2d13cca87478bedf9f268b50542e283438d39ee50ebfc9b3f1ff6e9667934b694834fd58de41bb5dd8b7371f3a28693fcf8825a03b2154a7bed4a71a29369fdbc7fd13f7737c57150b95523bc18de3a129e7760d11c6d57367f674255499474848edc6cca4a6aaff06e73624a52189621b6c8eba27fdfaf9a566872589f0704ffb3ce12ada1f24a1bcfc8793f1a558cd0dd4f5b492c50d7a51e86cfa490621b4b3e92ff5b5762995890853c3689c85763a14fac51ef3452d7ab1690d0366e12a29254902769f2185a3753a04efabcb3e434929efb24aff0fd4f8cf8190b8c35e111a6fdd941cb)
(pk 9 28 0xb724aff4916b4f8071ecfe41718eb65790e84a00dad0c1289c06434d854ffa9907ec3606bfd2d9f12b13ad6fe967d468f0dfd1c41a961d20a04dc4b06b3e431baf252dba56b5e030954d3f872dc3a524270c7facdb9073e0e6d9fc4f3d7d874864b83bc940eac03b73d0554558a8566a91e4a24b7437d9119eb584aa5156697c30d812067afb548343a2d674366e59b1f4392427cc6b8f09b6b297ea5d1e121b9a01e7c3aaaa5d64a9ca87d0e1b548b5a3045ba7f4a82e317612a13a087d795f79a7ec309548b5bdf18be22afcfc6e8f5f8beaaff4aaec13c4e7c5fb25bfd9795ba19e9a48be60d9a60c1c478ecff567f38d9d00e9b0c52ebf0a86e2b3e875e488d522fe880de627a04b77fa0d65535296eea71a1df659b0329d84e06daf5db44fb9f21a0e8f4b653ea1cfaa51652edd944b5ba273d54b3ebf675e66927f21d7d86598f3ee7f09b6cb))
(pk 8 36 0x3b890da1394f3589d1d99c589c60ebfd7f1bd294abf86cde674b1e63b13b07034076638f1d6c92c720e2585c317f06ba4ee9a04ac8c6da159ea0ada8cc72ef8c91dfcc320cc7881fbb55b3cb7c554ff6918c1af88eafe39cbd2855bfa99fe631533c67f1a57f9c0afd2c5f81b8d9841c49eada4ddbcc3f0aa2a1df19445a6906b3c967029fb8bfd868e4b83a834d18af8d97f3e4719b1b94f223548348121e9fad787506fb219a45f9a8af31a5e99caee21f5ba092d6d8ede018b10e8c56506fb0947a956cae7bf4037facae92eddc5eeec56258c4a9d2d58b2deff2d055de01ac936a3830fcfa8e0ec6ce05c74468a0efe9f8077e9a7aa3640aa631d2a8c9ecacb)))))
(br 145
(pk 8 30 0xbe165532a5cd6512cf096e7e53ca7ce313e9502fe9815e6a65fdb41d05f612f709d7192fa65b27cd606d5708ea1d7e51e2585052f6606f98cf5f69accd68f7dbdd844fefd4b6125f971984c5a2a9bdc0e5dd08251e83bdd09d25e6a168b3c661d35b4da42fde4d61203adb45f1b0858be2a440569acd8761bcb17c44b61275cf4ab887765ebfd0e9a19b1813848cb345503d3bf02dcc3361bf9074463bf29d44a76f13fa789c5ba0ca90d7e426153b46da921d787b42db35869da6ed1090cef414fd9c633b61cef0dd9985e84f109a5779614f142d1394f7bb2c66d76e550b44344dc210893bc62cb5f834876c330976ba97f3e4d8cbdb7faccc096fe816a7809e7e72bd13f04e43ceb97c41b01421e2ed69db7dd938b2d6c755cee37)
(br 121
(br 131
(pk 8 30 0x114021292572f881122d01dbc8b661bc2769fd9e9a152b9e14bef719b22b392c7d0e1d513a28848bcd1e12fa5733a6a86d8de1f47b0a9d21da2b099c6192a236b73a448364f3ce5143a1392d66c7c2a7521efb6eaad4e885f481598196cae4099d9f027452f837a6136e2dd2e948a1da1d24eb69fd66d8534e0e9f507e0c871243df640bee581f67c361538d662101dba676174df41206a51430e12b2c24decf4db6093ad843b1ad253080b95baa57d8a33bedb902ee30db17c2a1a128acbc71bd966b0274797d9f21a2a9427fc6f490889478849637a2fd009255c918763618ffadcbe2be3a1e8c34c15d3914d06b3cbcdb1f009255ccb216e96f1d1ea525997f78976a53383363f6d6ec7c3)
(br 119
(pk 8 35 0x3028a5dbdb32f98c42a75b259358e4371289d44221ffbec02b709d4b15dde21db2faec12e2f46069d1c4b218d83e0a7145770870c07086d334fedf5eaab16ebd5584a8e8e5a27944ca20d7a3bd4786dc2f54f38ebf8c0734dd7d998cd39a0ef747b6cae61dd594ff443fb67e296e1cd31504e1877ab10ab943b1f04e6192a05455b02726c6e24254390d9f43c513cdca8f3189e2486d375e77a68dd0ecfbea2ba8833abdb71876da50756dc42a96259099631c54d40bfc8934d8c55dad854ef01d84c60567)
(pk 9 31 0x14acb2cd0e3cd0716c489d4955a0f740dc29bc484470c448f8a29a4f1858e75a32d08f84544dc23653e787ea5573081c04d1cdb7028288d8d61bd5be32ce0e62373510dfc8436e10fb36f30b2c55589161e6e66e6c22aa1a2d0c45644ec096bf95a6713769e5b630a89eac51d5647289d6d92500bdc4f9d563b0981698decf7c8db4f562e58306ea55b13ec230e9fd373cebdc8bca72bcfecb67a4f93780e510aacd8cf9ac4f7120ab5913eade3d3847b74222b4d859614d5679c132a3d2a55b53a53b24936e495b7522d3d42011f066ed790c134ec20d638fcc2aef47c9bccac227ed8cd89e91af21b75eb701d2c8ace4d562e2fb52a4be58ffe28e9d2a51acc9e4a6220fe792d1e5f33f8bcd845d457a167c572154867615725ee8ae3609a529cef0fa81399c2567b8a8496b767d139d7eb1ca70dfd88b4e6e2b836499812d334e3c2af5ba1b75e3316b1d4a1297d0eff3bd34cf860ce6ad82f99b10f67f59a9d79815f6d37565bdc86953ce4236152892051f52ad9544824dcf3d4a1dfd06d6c66f0c8bd2d84a4f5eff3beec4b1177)))
(br 175
(br 85
(pk 9 33 0xbf8922facb617b9c65105bd1085a096f0da255591c2a1b289a3659e0bbd997667bdf923a30897c0acfbdd0ed32587c8e1b05acfe73d791eb7bdde643c25438548eae6c9ed58afe7c8f99e3659cb059f68c42ea1e6dd0597df6e522496508d3bdd8423a7da2be75fdec187a3692c7b7e442a2108dec36c2cb69e837784b59d1ebccb0a2f548b09de110d37377f3e73c4221f7e7f38dbd69988decf1b91c441adcd93d88566bf08de5da83772c8dc24624f64741a8d967b2e37b9c091f9a2597967d7fae68b98cbca2c59d28996dd7bc38ca0a317697ecbc27f3f997f64c2f453e1631afd7c26115ec66cbe129dcf7a9e189661fb8266afc0dd118b394e6351beaf6ed1118eada096f1f0253ca934a4bf869de31ba91d5ca13d4a9665887c2591e518e0c79ca43d87e7473ac520ac7c4279d0ef8c58faaba47cf9b2f45866195d06edbf97eb3a709e1364695fc2694120947dbad3c429adcd64b409488a98756613e5d42aa25914cb906778683e473aabf5fc2506fa092133b0c1ab2ee28a1d86834d08895a2bf1b03)
(br 91
(pk 9 31 0x19788f29dfc0ceb21eb69d5a655412a52c02ed10b741bd998c62d8a9d2f8535591d7fe212f8a94c6ce97d7f7b99647e48aa1189544201769446d4e7125c8b79c40669e6f973192e3a54a1b00efdf65f81d5c035995d154bf42581a94039711f2d02300b4f53aa72b93c9734c0d9c71f952858e2254a4b55884cefa0d75e36afe5f23bb97ebf8447cbe6f3ee11082edc5726cee6f3cd915b57e5f01ec92e4ba598db13bd5691afe6913c630b5f8c5e65f75efab70d888da67738e2eb417b9d4bea9a3ce296fa1b33adc468c2ba3e1d13ab994f6c4cb1bb29a3c9b54d5cc4ef98e06fc45fe775675dab77b9c6553dd0e12a59960a32afea59e450b0350e375f82df2d3223457baa5e68f76ee97c26093782dda53eae6fb47a8c8e372236ea2b62ce97c4466d535904c05b7c3)
(pk 9 34 0x14454d2a45e995a61f7bf113c2a4759b74f9faebcca21cba3ca5a99c7099fdef8e4b908598e1f5525c45d67d1b02d7f11bd82a970da0c4f4b2a69555be5dafe721e05329548f43a5bdca7de6bd8c4267d3d2d1eb8b7813495983eeb41813e25552afc42eecb018036138c7c1da51ba4403a74b99450230fa482deb1cc2131df563af3c7ade0fbbb48125f7aa53bbe9d61b6592c7a45ce349f185b39ee1f379cece8c413018b4aa8f2f9d78610f097c45d12964651598dcbef938e7baf5bb1e9d1e3484d961a44f02738d95ee372fa483a16156107c17c4a2b304c7b964567dec1febcf3a12201ca7573e69462b341af6ebd97f4a513c13033dd84ef1e85b380f910b1b084f9e29604ddc121f10cc23e164b33b9c33fb87cbe033dc89d78628788c553117b9c44acc228aeb15c6d1e5f52b0c4bbace367b3afa5f10f086d15530c4cd846f2319ce310d8eb472119f1e13026165e60d66f404c89e333866ce741acd14be0389eebd79058f809b9d436e0fdfc3bd8d060601bbaa868cf971137b0f689ceebd96633bd9)))
(br 155
(pk 8 47 0x7dfb90e031a40a4bee05ee8ef913e3b289892f66ba4b32786757f6153f9f44f711688e6c2b31b5380db8168fd94f8dc02a759baa01845ca3b28a9c5601bf3b89dc119ae4a59bfd47d988dca794f9a5fce27d84b41a4cfec7fadec59b3153ca7cc67aa14fb3690c456bc6bf846ac2a1b719b9fc589f67f9444f1d81c21c9d1b5d7afea755a3cbe7de8b62e23b3b9e4a53eb983813155b4f2badaa70173470ad74857ecfceb313cff5bf0a789ef55230abdc8b897d5cfe30a7cd0dcb15ccb59432a388f7eaa2cf971c8776addee8f6ea8c2b29f71113b8dd2b04550b066bffb6767aa58715767a4b)
(br 179
(pk 5 21 0xcea51b86d7e1594e518590d7ff68f0faa4ee5f612955496011088b2d64e771)
(br 181
(pk 8 28 0xf8eb59afc89c7cff2d29e755287c7482db144eb5eff10a1d6e44e5e2b268a943eee52d48ea57ed3e95fed1e69af9d7834faaf9e1fa74cbeaae243b8fbebfc560147da4009dc7c817dbff2ef6c704e18cfc35f513ece89e728fac8dc36831d46e729f021f07e9d396febe73ec530083f2a9729d19bc339402d3e43c7e3ce11d3fa5c3f4a8688459e7b0cf3616be73bcc3122110f830687ccc6f73b11dd8ab1f0dafe1d48afe359b815661b4bdd8176e5506c7e5db9fde23c0d3734c7c1697bb5bb1c1fbfb44e719b11b480dca8531b9172b4f8acaef414f7a3d9522c765b88cc2b5497b6952be9dd46572ac5)
(pk 9 35 0x577d6e6875fc63bdaca3c9a65995ca2979bdd5ceb26d5cc6f739d7961659de010af34a469cd5ee9c9bfa018e80666c57433ed9fb06734d1bda59dc5ecc7fe6e5ef3e2680398571abfd9cff4867713e37b72f86e7d630aada7d9a5f65d28cbfb40965d4b2772fbec814bb2f1c3e0f86cf3beca7834a2b332d361d2ab440737419a554abfffcb9549b849af37ca4b8f83e57039449a1a0601d4b9e23bfdbcbf0eca2ed09136075987c4ea273abe352859dc1f1a6b79a259653c9b0e97d4afb7b0819a5f52d4b1e280b33b0c5158671269935855d7943fd3a97b29e3e7d85b4e53c42bb3367ca78f30a597ce763d183cde990cf36a7b08533aadb14a7d7734aa0b6790f108759f6ebebfd4eb20d5ba8c89f58e12e3eae53d1ea92fbe929b1d9623140f94f4797d8efacb118a0625d9e200d4a2221719affc33d))))))))
(br 152
(br 163
(br 183
(pk 9 29 0xff2cf895d7b596b07c6bbb1bf99cb2f48a4e25991f8cb31a353c56711886bb59494221f7996a2875762d22bc8047945afdf18cd905dcf391adda249332ed42cfb2688378af82f9179a0def08cd34aec87af63eb37d41d7109442bb19b419c6aa1ccf7b3f0ff65d95542bf7fa2c02b2364b339fe50bfd52e53fe686dd79557677008f20dd9213fd5c5721ecc190e573368a4b9dc44aa83e3f47c704de8b7995552121b218b57e931e1cad645ef41adc3a3999487a294f2a8dc88df643115071f1cd6f52ff0daa6fa8f597a34a5cc25cabd9f1d4de60d1cf2c22293fd7c570d88b0f759fe66d4209e28a4bbd7c6108692f4b48aa7be6118f17fec2ba35e3368af7b89efd0059c574b17666ca2695097ffe12f8cfb8a7a5fc78a7efa8eecead7a3df7cae243cb03)
(br 170
(pk 5 15 0x59fbdfea2d10da2cfe74726df80766c1daa6d2478e8a786f761a0eab1927dc124d9)
(br 99
(br 165
(pk 5 15 0x8ab7479523a874a914a506a74fbff5af2a6fc86cfaa64b)
(br 158
(pk 5 21 0x1fe829faec06e5710faa63de6eea1bfd83a1a8329eb5e7583b92bf47acb3e43)
(br 218
(pk 8 25 0x59828d4fd248794f89c09d9d4aaa4ef6eff23e1d7614c93060d22e6754329f28dc61a287138183ea082333bc849b7358ef3f549d504aae208231d0b429a6a85c5fe1abe4d91f0ecea54dca15ba2d76f334b3d34e08ca7c6e1d497ffd8eab70e86f52fb29f438073f20c19d627c50845f21cdc0dc4211d235bcf7aed0e957153a1d43d5234e9f0a65bc117c6c3e70d1be3d06a307ee5ff00ceabbb3f44db769f0182d1da1d52b36208d0482bba31f)
(pk 9 30 0x16e37adc318396e66b7839363b09fe54b7fb2de4b2ad7843d96f2ce9f43b1bd7c06470ab585880ea75a7cd6bc88ebe276b989a3b678f872c7b286ff51a8afb0fc123c651dc39f43c97ecab8c1bdc0b289eae692f8d16470a8b138ecd9f415372fa1cea1f35a2935e93520a652094d05367257c6549c96e92889e0dc79bc62ceb29e9e4a15b3076d3ea344616e3b439d57ea61960e1db4fe8b21f9f2dc6eb2033d14892dc3f4589eb283674eaa9936ebcb78f7d9f6b2063d8a5be7efc35ac875f6b75fcac7fc53c351a152aaf80d1504e334b3aa91063d6f2acfbac414380e3c6e3e71368f2f93f457522782a3593fd664b2988d1ebea24936bc035b8f9138dd53674d67929bce369fd043e12f4033c95243ad3fad7a0aa7f64507f6f9f8b990e02e69a1dafaa68abcb3e514bb44b7030da3c6575a192449b5e50836ddfe9a43c061d29e435920baca8261c3637457db3e5ff3))))
(pk 8 28 0x4143a8c03897f806f5c5240ee3d09ce4a624d01d983b4d88fb27aeb38a599ca79467a71a93b937fd9f3583b01c491ee4a0ed366c473b3f46c667bd5d7e51af875522ec6ba18fb22f9bef2593b80e0cb38e47f14fc01ddaa58e1aa98878dedcbca3d2c019b95d6bd06e21b43aa6b763a6ff8d6975af63f986b8243d7f47835538d06eea874300c7c0d17f679513be337a7eff41c96b75af2cabb8b1f3e7d955c4a7aa59f79b1e2806ff4d6390d6ea9a13a3496cfa0afd9c0197d09eed531090f13d6e434579b1dc43eb2f41b3d47a29456bd6e5713c5f21f7b10f8729f1bbccfea1f7163c91eaa43e53e71b3a874a95535f62f9b8575ed06e27afb54f29fd60adc7b14839f7992cd2702eb65))))
(br 181
(pk 9 34 0x72af91e4fd766e1b22111227e6fc43d91a370db3dc55e0345fbb377d849993fb70eb00814257cef3aadca7635f6a9674a41de89772e4fc64a362205699fea189b5c4c6d18327e8f1d5fce366529e3753e0efcc675f66f840ec8bed7677a3da7a5425068dff2bbd15f0e713af8d7706e8c8d4b21ef62ec878d4fd5da7c1a3b93df5b3eb72354784ff3b8365515a62bf1689d4e719836f4a757b3b9b8b76539c1dc79ac25521bd9b710f81821ba6d14eed343a8c88ee8d3bd156e3151b4dc4e768856223d0d3aabc71573cfd25cae8da5066a5bb2f94f5f554b943377e8ad11ec587e0be66de876d3e2ee9467ddafb0a4dbaa8ce5435ba2906d344e698ea2ad78eadf7b2273ac11e93d87ebdadd2e6f5f8b45673910cc86aa20abcdec2bcbaf688cc8244f02336553bd6e8aee296f6bfaf2c2d319b97362344e0106dd9de79ceabe304fbd7d4bfa1b4f9ea297b952aab8254a1590c1315a2b719cfc0969adc1a45a457aec67da110acaf2a9ce9727f7be25ed4a22963e2ccaf8d2a936128b3ba09a546a5c705dbdfadd5847939dd7b0ac70dccda21bf14b8a31611ff218eae28bd33b9677b439a72c54af6ea22c2c739c1e61f4caf1d5ebe351d9)
(br 187
(br 121
(pk 7 31 0xc7dfe6f1f3849fa5f4c6830fa83596bc856fb036af1a69528a7a37a01afe100c141993cdcea09eaeee0de335713c1a2bb480e7752e1658151a5f0ae6a2c6f6145dec4689f3abd21b087de17be627a2c6e8cc7c4a94a92cdeb385b963dff0ff8d7a06cf9128c3ea12956ea3cfd21da34befa1590f35a46013a843220346bd45b3ebdb2f89871cc700d9feb)
(br 141
(pk 5 18 0x72aa4def7a275fd7d52a83770d88e44d227854c697199bd9e8b4ab3b4c2b7c6821f)
(br 115
(pk 6 19 0x5b9ae549fc248c5601a9fe35fc95612dc14cff6219e733ee8ebca39bd0097f0faab8466a2c82ee7db0a0c38f4e5c3463d23dd6a5dac7)
(pk 9 33 0x114941ad55522d6e93ee579b5e52ed3d8ec628809ba66a75ba55067d6585b2e47e533a7d47959b8bea685b7e23fecc26796875fffc33919ca023024f0f8862d25f94e53dbf5fd2313d0ef8df5962b26bec4f754471e55368b0a6529f3aa1dba8f529ed48bfc25f288bfe689c02690943876757d48c3ebf83e4f07c0eaa3ff4d2ec3da1a66ed893612faf35fd061b76ffb2c4fc725566fa755fc4f0fb2cff330d030890fcf045462c3729fa32bd044b94a4f3301db98549a792db7ed1135852e4f9e8dbde2cdff9f68e779a679030752e27c4e413096bd533bb5e6c7c5fe1553a936fe7fa46a7019c0a844f7725cde13f09d4971f6880ed23491d47f18a52782551e109f972fdd4c34e1f8313709365c3e1493df1b473c551dd672fc452cb9ff8497e57c64d693624f16bce0ce686cf50ecb0fc59061993d85ca7ff131874af0d5717e47a948a09ad6e7d52b2a55bac3c2d1f14a12ea7745bcc36e21dbfe5e692fca7d54c9b438f26f35aa4eaa0a9ceb7fafc02e21dafef32f84b968c00aff37094acb2f84bb409d795fcd6c20367dc5ca1b7b))))
(pk 9 32 0x18e9fb89ba86618d57592bc21e127d9f0089fabba97c1fa3117d673814152a632fb1c73768f2b233068ca72a8646a391a02798fb4f8f31f2791b88dc442738cf95229ff740a9fb4564b3e28b13d2e1f7508fd61bbf6456d31bf9c795963b3a75b88450c43012bc8eb36a338ab91a73c2088185506738f21f98d7f53ac8cda28b13d2efac3eef7a1e88b0a96360821bdfbd33fd9f35a8d1e7502aa4af4176bee1c3d112bc9b7167f090f76beb0957b41698f5d4ed9ac739f2c6e31c4dcfd5ddc3fccd661b63af2279fa4f43a89da26f570366f5968ab9eb1c060269b1d5e7d9ee594eaf657add7f259115dd59f001def4c6f572f6a50feedda33689c6e117508e7874b70106735de550afecf59c5733ca7cce085f1ae0baa1c8f671afb422e37915cf6dc47c709dd107b76227f969558568b2e3c964da1c5d9563c7a44eb7452b75712d1c7ad182155e913a9efb43af92b64b3daebc4726f1c6c671684a013fc6d4a3d47659767325bb534d157b1dc442bdbeb038d3ec46bd33c8c78eb6e110d50b0a04e6b26cbecb0940312331471bfec71d788f6a4d2874d2cd8e693d3a91f46ae1d5eb89b92d4acfcfc82ed18f3f572f8dd9f69bbfd))))
(br 167
(br 107
(br 121
(pk 8 25 0x539094619953866e6e84840db6ffabd5470cc43c85bd4acfb61d90f6bb4d15fd227f6751eba5e70cc43a78558ab78ac378ac1fcf018cc1b0611d0611f73a70a8c5f2d3c84071a4aca17b9d51d4e0a4ad6cd63680df2d3453ce1b69d8cc328cc730e8d1d42a76e8545eab67e131adbfe1f81d511998d2b5587ef54510d3ceba479c7a54e9581b6c6ef72da3f0db861e94accd1c178cd4592966dccf3a9735e2cdf1b734714cf961ff8b3e57f818b7b99f2faf761834759653ce9146e96ba94fea03158d6cf01aac6615aa85e2a44477f99f06a57d018bcc695e886238117a94c63689d5b5b9a8b3c3f23855fef761c58a128d3a2713e2247358c52483d70c6cd6bc865990dd51443c0feb)
(br 115
(pk 8 25 0x1ce2b836b892a569c298da59fc679c41b786a84b3bf2cf3ccf29144836f604738fcef45bfc1bb0ce54adb51814846d1ccfea8e06fb706e723fc9666fbf9cba20302a1b8876ea6f7377e96e74a478e1d89f2dfc82ab624f9a510743a22bc27566a5a95b2f2cd6c2a6b5113a42a29689a32794c379c331d5477818591e3fc84de6ebeabf952a7c4940ca323ca88e0d3fa9cc3751c77942393aaa1ee422b59afe1f9ced3cfea5f66bed966951cd6cbcae13)
(br 97
(pk 9 31 0x1df2e0909a3c168a17d09149f00a13674eb7be1917e48af9dd35c3709bea9c232b2a6f93ac241204f2a18fba95da5e20e270826fa869fc795ee9138dcef53c50133bf5d152b69ef9678c57f8f1954a10e9bb70c3bcdd86beaeda121adabf04c37b38ad3fa5cce35f544e5991f5c2ac3c2b45afed130e18a2b361a1e7d95362630af4f3ed383777d090795809c87b1fe54fe509d16756f713f90f370f3c737dd20eca21ec3ce888d7921e65d3e11f3605047b68f1ac95c3a1369f077cdbb40105032cd9ae7cf2a04cd3f8f4e0ae5645a1190a74dc0aa235844642297a9c3144d61968afea9ce8ef4bdf384777afe3cbe95f86ea745e05e757f666195c90c4971149d028568f630a85303047769d2aed7806865b42acf3c8c7a783a69cef11e0269fba9dc31ef87240300d861d69f8f42aa7c86588d2e43d5253e18a2c32118efa842c389c77fd009b19baa49f69e7cb11afa90f38c4fa270a766b21295a3)
(br 119
(pk 6 22 0x5b09a3c94de6d748a542ab1b48e0d14acd9d1ba3da6c63bdcab33311d810b2ce9e2abce0351d208cf38abeb1b9aac19ae441ec162b35c6404f5eda4191efd7f)
(br 145
(pk 7 19 0x14f17968e17d7b9f4be5576b441475ee8dd7186851cf61651e4237e11b3b63312e110565f3edbdc31dd2a692be8a23b2cd49799ec295688c5ee1da2a2ca7d66399ae8417e784a85ba0d5f5610c94f45479558122cb7f2bf27c6fb677fc8899e4eafe5e3751de66154b84ea394f0ecf8cedb61d2a52509674a9d70ad99f212f7614793e61552cefda26b0b)
(br 163
(pk 8 23 0x659d6159a7f21888647cc729ed30c8570d5301b4a1549410922d7df553550dc8314e84830a8c57928a5c44a914cbc04bcea125d8d9d49652118c72abf2ab2df6d8857f59a9d29ff5b1d1e129569a273ab4fe4aa1827e31f5d0d4c43971cad6295f39570c55b58e6825f79daf25466d12f09fd861323c1319208bc59972186424ff5655fdb34fee7942918a5556b7d32ad7a5ca2b34aad82996d0cbc699784c7569891ad07c30b)
(pk 9 25 0x1114f88acd748a426dd08a11afc318b33e4a08631412e7688f7a931f09efba2ad4cf9bf0b31d0c2c5edd7c9d643d94c0a73a291644d182f37d3e8e8c74e05ffd41d7c826b3bf026aa1d7160b51951f388d94d042a557b817a23e450abdf2c226f0aafe5fc2cf945af9d0c7f521493447b189a787b0ea95f587fea7cd999e0b5565cb85e75a54cf33e3dee0b7c6f3786288779d03f633747f54755aa92f25208dff567447d3c8649224b91df556210fec84684970f6ba43f10be52318cef153aaab7385e6e66312de1df2e953ac514f986c66f211a485db054441992c2d339cb616a52a8cd14737d6a183166cc63337c921b0f5d23e6da891d4e1ec33660576cb6ea5b227b8272de13025bf365b0122cb7f2e769864aa8afac7c343970c5e4eb411a468f4186404b9d05ee37a1b94f9dd8b23822cf97550a7c8c5154840ad1552a7cf71f490b02caa06cbe102cf54c216cba207b53ebc908c06aae198616755ca133e889ce210f6ab528499e8e6f50d902d426fbf22d879bc452596a36de7)))))))
(br 97
(br 119
(br 155
(pk 8 34 0x14e8bf10f57d8bcda631a1ed169925b68a4d28306b11b735fd7d58ebcd3ad3e3ed9566c5e27c0b2a4bd929f1220fe6b35595c87b7474dd43167ece331acd1c53a4d7fd815ee53e4e8fb4389c79e347e91fa43ac6008f3f29fa52e653c8643c8e555f50c9f6c73cd3a89c78d7f29f5946e1815d33958c2990d6488b3784dc23e1f68c71b8f9da6c292ac8cc87af8a7c878652e577cb4f55a0d86331e4a9477b88379ae96f4b752e92b1187d44f99596bcabf565321e65af3a6577b815520123f0ccec654b2f623cd964faa4a7cce572197935b0d97b15f50cd1c471915775f22405951e71189c432f3a6bf142a63cd48a57c252ecb29efb7990f25cc54d812f6184e9825e6e31ae3c434b99c689c6b371497e0b59af95ccbe0e0995d7)
(pk 9 25 0x929ba7b29478a0ad4fb0d656ebfa1886bd0e5c0b43c297be273957f41fd1c0b9564e543c8a070e062e11a275bd39148e9569e14cc6b680a9dcab7611c518fde9744e29f955b57f76ac804cd81b91d0db9874bf84c6b6cfc53bdf155cd856a75658ebfe9f3de5ff366c4f18471b97d7f431908fca25f9628f1acc47b21979b9584474a2f4b80424befa19f991656759ca5abfb2c6323d90872e7d2a79ef7553f0ceb80521816e054eb0a56554fd3d92579b5fbb402ce0dd1fae218965be9e6c368fd37b8c77f616e8741491f5c8f7d6321190f091b867ecce14f6816ec9f9667f529f5b95c78c5e831f380edcd8f8542155f97cbbbf89d8d1f67e7d47149a2630ad964f6df02dccd25d9891d667489d33ff70da167bc658e9e5235e679701752f718996315b97e0f7e29f4e93770a7e292fbeaa9764f615afd4279cf364953f5db737bff3b748d7b45af1a2d0a82d6315cda53977b9ca8e9f88e2988ea221e2a0748968b757e79d2b6bdd97767cc18e2a356e46bc8f5cd9efe6d7bf81d247f544736accbe038b4f56ac36837904767f4ae752558a8c91))
(br 154
(pk 9 30 0x346a4e56b0870a0e2db76299caa7985546bd28c843ba013e55dfd8a5071231df50ea891963fedba1590ce53046d36b86b1ddd91f5272806fa9ae6789cc3d5443197684e0c19611119869d61a7f6a9a0e195b9f6ddc71d846fa9d544eed6167f3944f90c49fea1168e860364fb02720c8604ee51112a91d521864ab8e2186813ed027a7c234ad3f7088261b97c2716e446b095f3b1198fed84d880b1ddb7f0533ec26f7a1e6b83b0cb18da35ec4ff56536eb4f6390f34c4bb5530897bde48a502619197954b7f54b4c379249553391199b175587c50320ecd3217e969f0bf11afa81487a273ec4917dc451d86586da309b90c04c78f23c6b1245f7d88de1d8e98ec463721e1f8156e8f0b74d13afaacd3a63c2709a969c9d23365ddb4d76f0682a6d3180d236618c19ef163caf2c719b4578c373f0bf545495d2a57684aed09c9f97aa5530146f4a231489fc243d1edd42737bfd42fd4c2ff5bc8523251ed526f9d2598530046da22f45aecc3db072fe23ee088a66f5dacbddba216b1b9d626e602dd30dfd9ee314244d11b59855528b30979b45199564871cc723f5c25da138d)
(br 168
(pk 9 38 0x9522cb5d9685be642335c124fe67079f55de049109bb5ee3acdd8ff67aba7c11099d675588c1436549a7075e48782c4fe71a4af933acc4e9d62253ea519b2411d4cc3edd85eeed63fd9ded3f0620fec11838dc0b76f7fa7d804fed6bda7c09c663717eab7d73ed2529dc4643c496541a67d32fb0bb40b9d255a6d7958f70a6c467558ea5fab73ec4988e0cbe7e96741b7d4d308bad52a997da7c6e0ddd0e5fb05b3abc97cfb0559beb069de6721ebf8f9c49d604ec776bddbafa1d23be544e8dc04189b9457d40adccef5bbb5ee8300b1d88c36755bbb9b2da16fbd76be71e495755a7cb2a2b39211490d9d50896b7360fd810277ce11e50a3248477604c4654155d9de4211599f636d776c1846cc68a235d2ba67d8920eb7c2dd611aa5ee0ed7c88beea8eab2f621b089ba196d2efe4de67218f2c7688ce7e053f6b710f16ec429d3e318a59d953acfb7797da615813892cc6a7ea50165637a7)
(br 163
(pk 7 32 0x1f6cc8e155e5a7f2259d3af31af2c658b1e45fd128c2cb6c952b1c6665cb99d5b43422867bf4c2fc1c88d8e0d4b84c11ac486099d6bfadade5b844132fd99961ac700bbc1119212cdd51e6839e7968f2dfea5cfbf647b29f46488befaab3adbc79199f616a25d8d9ba550632d9)
(pk 9 37 0x3ef44f728e2a3d966e8c89d8d699a7f2ed19b1c22719c2133e9464fb455321ef904ffd77b1da72e64522db9150f02705beb19a7ebe3748a1327c345f2398113b248d51a3d3f7b892fd71a5c04d55855265f2af9d16c71699c223314eab1833714cc3c7138199e6c714feabe709db4562c642329f43c7db2d7ebfe16987e6753abb21e24abedcdbce00ec6b30169f7d6b707402420c955846dee06708154eb4ccebb6ebeb10d0976274b2df2975d99b68b958c42b769ffa1e30ef1188ff7b3d7f0ac31fb4bb45f20fd4da77bde49256d459f8f91b0ad167ce7854ef1868ce049fb746c224ea38c09f39eba5879de2964a45754ac526cc15db829b74070f6dcceab3c2a8b37be4bbdcddfc43d6f8e7dd10846f9fade848a63a3ccaf776fd84e34221901d76331e53f30fd87d646280e6fb362376b1c42a9009d506466b74fe9c6f1b3edf5eebdce343093b9915b442b75d8b5a2c46430d8cd3f3aaf7508048b8e1a0d643c8b63f6c7454fd88c1a4353d29b8ef0b63656617d4ac0a92cb026a38d63b4c19432fd909)))))
(br 102
(br 115
(br 163
(pk 6 18 0x54d92bcd241a3c0acbad525ba1452ee09771ec706d6c648f0b0913f6517b1d7ffa6b2a68f0a91e36c72a66e2fb58656cebb304976ebc3)
(br 207
(pk 8 22 0x1ba674d61b13e83814dd4e9ba8f53b1398fee6384c73a3ecd9d0d9b82d7e7f517ea5733a4fe106ff6f703f5fb1ecebb4bebeac7a129c362ab2107ebdd849f63c1832fdfd7c9f67e89d537b9f7420985552beaea13ed12decc8e1504d8f2a75844133a90f63a8cff53c085f0385c6290cdaa6d1427639c69557838e0fefc984cabef7284e704e21b735d826a97d19406bd1c31150bf538d8e09bed98e7189e0552bc90f7cbaed83653fd9588623e12491518dc3738ed99d116ebac29ed3dd8eff5c3)
(br 229
(pk 9 26 0x1c65fabedd6526db0cd647065ba89c5dacbe9c37e041bd17696e245d85786a7151cfca0ab730ae8429c70a42604db4786d7ce61c1ceb674b7e66b9180715ea33121e04e098a56e470c77eac7510342aa7b39502b66099541d530dbdd46ea0b7f7b683650ec527beebb4a9d089f04ec5527529e7bf994413077fa81dbefccbfbaab3573608cab6271945661ab2832f0bc3b3acaf5186cb6324741d528ac70582610cbd94d68ff9075db058360754867e5666b0ed7c5f13ef9066498826b212a33ac0289c0a92f93e40205197682b431d6a9af96e92197690d53fb33db2d9f22566ea5b6130826bf8e13ec783824b702a561913e015fde675a84a385c62fb59ef20c45667382d4e91d18178e3d2ed490e9c3036a10ed525f33911d61daa6153cec2a953e011c7f613d3dacd8609754bd928cadd57)
(pk 9 25 0xde84b7eec214e194244b709f53b319284fc4b59d7865626ef31adc64fe749438e30dc6fbc21b94fa097825fea63ace54a371af54f4433f1af38d7dba4bccb7fb1b8bcbe612bd46718dd92aa6836c8330dce6e6c322a730eecc70b3cc14a179e8c08cfb7b98637c2132b8a86ec33eb8cc306b351186bf7684cbe9d25713f9c60fa5f81195e43cfbf96514f0234adf97fc6bcea71d7323f0c0e838035efbee7dada7e4462961a88bceb1b6e8c313e13e870819b62a412f59b6c4bb4748da230f0bcca346007ae697368807c32b9b2528e16c59d6fd48e918645e758d844f3b62f42738d233aaa5bad8bb4268ab68f79b3a5159b25548645cda13b741a27f178bf57d7c94eb5f0be2f237e60bfa95a4911a857e5fd4d53f2838be639857cbffb14bd533b636ca2013dbf941ceb20e53bed5275be82727c2fdbce8be758e3f3750765f3acbc01c3b5f23de6fbfaa93acbfc20de38568c610c57df236399c6195082b7e8e4791d0719d970f7319d66518c91c4f6bde9))))
(br 135
(pk 7 23 0xbb0eaef735bb452e2d10db41408dbd2dfa854880d2247adddada754f3a9da42ddf36c88f275466a70b1f2b763b444a196d0466d2ec2c76898e86f788f654fca248342b05856d876a719977053d8ea82811aff425b0dd44eaada50dfdef19c5044176c6675542be75b5ca1da2a2c2abfb7353cac1d90c6c13)
(br 181
(pk 8 22 0x7816b54deef920c27731ad7917be65479dae666159dfdd81ffbc2c4227b159ef289e70af08c330d0eb35827ddf5be9fea4230eaa7764f61bb27c8667ec36154c5ef735bd522114230286c1683b5e2cc5e1b0abeb7d297623610ac16215af39e0858b5c3e75afc8fb359b0e8dcea976377c6c2bf87de73cd8ac5d8cc88682da4639b0b1e443cb10fafd84ebb61add5533adb985432c212820954d7ce3cbe4be560cdadd07ef8a57)
(br 111
(pk 7 29 0x6e646fabed04c76cc942f086eb5591d53410cc5b1cbe8f027866b7dd701d4e07395c304d79518950bebed05e6a997c132bd70c587566b97c29fc4f883898f0295cd09dda0528db00a02db1f36e9d12088909acd909dca8e04e8cbe72eedf50265f47ef496febbb17d5f2475f805f50741618908b125efb0cb3ad347beeb97ebe039af537b9ad08cd72b9db61bfd4361d)
(pk 9 30 0x11f0db3a94e1679c6e53e19863b29e28a9db1e62c36f784c54cc3760696d48c8f765bbd523b482bfad86a130c139f7ca5b8f82545f6fa9e6057db7433bd229cdce2d862b5980ebf8a2137c093a474a8d86160fb4566975b97d0514eb458a89d2fb0b5f82b211db60565a27f2f69afea741ff30fc92890bedca79e7f66984c839b9e6bb5f1ef04e8cea0d79b0ad06d641191ad47863ad871e09b617bdefb41219ad1eb75322d8675bdf142f076beb6c30b2dcb36b68fd0d291a1af23afeb721892fa2dfeb8befac3028d91619b4d1e1bbea826bca8341b0387495b654f742fc245efd45d89151a6292319be42c332b374320aa74b5c75f99676ea71454e425dfd610db29de7f22461f35b8a288a3e6f747be9d4dc5f6b88ea70ac507e429d2b31b1d465f338df40e04b29aca21d0ccbc0754b743210e11ba3d6c66f0c89c3e0cf35e3afccc39d37d5bd2dd0e82b6e6be958641a0cc54788abe6e23b0c32f91b07c0e01d4e0dfa7dfac773f22090369d160b5d9d53ce4341738254689d8e821d7d82df41357)))))
(br 87
(br 121
(pk 8 28 0x160ff7f42903aecd1a33ad862f658d9a22a0daf807c728da3847ddde6be341fa7b31b9405b6827aec0dbf5154842a2754a1f4700f4f83a47d30be4703330dd7bb2c071ac3068bf6c03bb451b63b459af2ee8c6d2bada3cb4c47e531ba96d76d314c586647468530fd159e21d77d65e43cf588b576453355bea386d0318a346badbeb470193c1a2accdf73cac4b6f398c5427a460a6c3152f19e5e1518a28da0d6ed992316b0c5e2b066fbbf52a90c14fe8d41df5855ea88e51316ba280c1a64a3634c07e643cbe79db027cf3a01b59f4fa07728b41a12ca3ac065e7dab20f16a9048eab692a2a7b311d1447538b42993d968d45d2fc91)
(br 115
(br 98
(pk 8 27 0x8fa32bc8e6e989d776ed5f554cfb96f75b85bfd89f08dd925e17efd493a2151d62fd70a4afc723c260f7d8fd874ca5f116bfd0305fd73f329e6d3c09537199d04fe738d07e42f290bcf03ba51b75f31e38fdcf35f186b9b747b2fc2c7394eee82d852505eef548ecb59994bff6d839fd238af4afa9d67022bcbc83af907bf13a291d851e139814456c92af9c3b5bb74af492fc51c6446149785341f0cf37d07796675c6c71176fee3f9edaff086e7eab3a63860e63acb69e309cda793e13195fce1d9c61ed8e09b25029315e323b3dba71afd8e5b277cfe44584c1a5102681af150265788be5a791c0c657d5f0173d71909af67f5f617d7b85ffb07062e71d76d4f8ebdfa9f74fe7bb8c69e57fd81843465734549756b83213027866ec155)
(pk 9 30 0x3eb74160504d8ebc61ec0b04daecf598c5cac22129fbeaa57caa416f76e8556e0aee6e541339110d7ccffa29fbb2f20bde9288f125fbf05e457ebb3aa1973850b5cbcbe53d7616937f088eadbd391c09e0bf90ab3af76104d4e758bc01d4bf244ca509d6f2059490827eeb08263132513a73afe38c2ceb1e6ea55fa9cecf21bd52279a855415a72884416528f2a452f947b39e6bf6e610bf5f91b5ce70ab0afe8bf31782e48a99889e781519c62c48ec2151b4131ec79dee52bdc2d84ca55639ce1ed2463f42278138da787b5fd960f77f676c2facc2c1eefc4f91c059794f168657657dfce6509f36e294f3d08543150baac7009f75cfabe5e02d6e4623d0815d4929f64e885ea309d23df9966245a8d90a46b41d246515b0910562d661b7dc5b295d977070b08846ecbca7b2591ec22e7c308393d52f3578c40ac736cd7b5c2b0a82c27856515982db9ad816aadd72827f9b5dcafa323ce2a443ce457c228e0ad3ea36acc799103854a2e505d3815adbce131e7d3c30384177ce0f3df93c3dadae9188564753dd86d7f509f7f03))
(br 163
(pk 8 28 0x1d79e31bb0f6618888e6f45b9866fea289e42a17976462ccb973bd46a117c676475a385f274ef178d8c78461957979b2c5efb23c26448236fb6c22b77e41de68ab735b957e3e029cf56376d046152384f8b05544bbb35b4d332e1912b1bf088db1d42398a6411582f09ad86c7e7d6b6ab69aa95308c1c368f7f4911bed4a39844bc3f7aa977d0b02444675897766152ee5cbbe52af4aac8783dc52ae9d0acac708da21b176336b5e30b3efe9765f7d2d07369acddd864bea979adcbb43689764479cb47193ea1306957a56e4363c1d14879d61b6502ed9ea8361697798897819165f7d689d2432b615a9d518bf777f)
(pk 9 33 0x64bc8c4bcdb41d58be4660d7d776a333637376dd80ebea53e06db42afad7f0fdcab76396ee70980a04fecf19f58936c887da7def594f67d659bb7781f228667a487d5e61a8c3b7dafcb633d26dbdf762d2ed4f83bfb5191035de1789ec35d519f77425db9c5b4b8130d67876431e3bb33cb49edef5787e0f9e4dfc5d83765de66113e45e297d8f2f77987b4bddbeb04cea87e3ce2ec9ce7299bea0e14feea2944a9c16d339c3b358ce080a7fd37d83f043f539e61355023793ac053e719d0c3a5e4f305f929f94bcdfc09fd81758a8cbb738e717e2319afa7d3c058848abc550d33d4ed1823ec278e53bbed876f78ac2fde646d9d5ef0355e755f655638ce2823db5e6eb10c9816780f76d30dac6bd46158822b7b82df81a70beb9b1162b550ac476ed6bfe4a44feae520909047e35fbc2a914f649c31e6cb7d76def199d629ce1f5fd0f24ab8597521a9c443ec75ba29f587d15f675110bb633030360581ba9ce5569f1081a86b75fc3e92069e30fc29bde5634e82574501))))
(br 145
(pk 8 28 0x16916eb0b4c488548e1ec221ad3c18910daa46b5133ccc58d912a623b19e58c8c2ff783644eb6eb5522c225e4e83655038d897baa0917854070ff448b034ce8466dd4aa843f7780ea7556c3db98255477fbd1422c661472de587495d7689d569058b4407b3767bcc2f7876dd694aa29431675422661b5ddfc5b35cbd2a8a096b690daed7fb322d5c2c56d66475d95eb25501c3ba70865e163ee2bb56ceaa90090f6bbe9542a45d1166d22d5730fd45880e758e6dcda7be30f6ba46327855a2b7539768e32ec448f38cec8aa8ac2f556c86d768868550d1b2464700bdc3b01dae16452cd9179b21eb60d7aa017d0db5db1cb03)
(br 163
(pk 8 23 0x8ef30be864d62b644c38f0444d294b7669ace58a2a15b5962f4abed3d8a23f0bcccb617d9098cb162ca5557d2edac3d8454a12d15ffded349798ff290d6e8a6b1b9976665a9e1b8eb2ffb10de6cefb669aa85ff196e3c652dcbc376b7dfd2275576d22da633e718cfbca456cbbbf8669569869a21318c33bbcb035a2365dec4bb06ad86ec818d3f90f414922b5e0fbbc236cb25e45dfc21eab222f0d509d5165d67558e55330f608978d8ebbb30c26d17dcf08a4616c79ad8e45c1c36099165efacb0f6bb7bc567bc33470b)
(pk 9 26 0x4aa2c229197accb38a8f618454428e1d95f38fd2fa5760fb3d1586b3a21cf76365985976e5754b29ec1b82058ac77aa87e57920884a9d245fc8e169289d50a9e70d9874f0c376160661aef44a5a3308f68625cec461d47a4b3f83a8efb3aa79c06a369e11a70346d05d60968bd56f4874f3a94360bf91468226c8b69121e579d53ce1ec2a1b2a8c586cfe0980c8a63d108fc968f72bcea86d7643c3f0d2893da08433ac35f186ca2279bbe764121327d6282c09d3be62c7d274442aa113c42bb1b9bbba72a82f3c4598aec2225679619ed1c248dd6d21113fe475aaab9b07d159692ab08e89558e57f284f2ae7f768c2c952a057c84c6945f71a4a2557b8fc22f729ceb12098bd96cf0fd8ed3df20d8b14f842c7e922eff7615488d996691e6d2553ce4486755043db9c576c1b874589d521e1b67af9d1617d9598495504168a5732561c933)))))))
(br 172
(br 107
(br 159
(pk 7 22 0x19e10ffcfd948506cf4d21e4fe486513b5cead8936da39fe7916c868c24a3cfdae3cd290fa24d6f3fc1a771df737c62c566cf1d68e5c92318d14a52a39b43b5fca56537a48b11e49366cf26b968c2c18cd067fc42ab37d9)
(pk 9 28 0x51d1db67c92af21947b1f5c025b959ae5b233f11f094a35d1c6947f19a60d6b148158578d4eab46be35fef21588e163caa94606aaa0a6a34971edba05618383200cdd6c2c790f641a502b74a3d308cfea421d3c1df9ed1558cc8e36be30c9bd07d711b21a66e03d735e3d1389f439a7154eb26bd182f5c4fe8a12b4f8743f13ea343acda782c039f6e815da8d61ff11c4dacc79b63741923584ef2acc27f5969d4b1d1e5552fd64d63bfcde4d83f237a6bfc6d3751fdc8d7ca9d7fbeb68b4f2c5b0caa51a3c82cdeb363a569fe14d7ff497bb4f7c978a359a68ca1d4a2f594b9d52ad32ab9c5b4d4389f44e75094666e39b4c0a1db3e19635669a0581b3e057d6220d21f4d2e8e21c0aaf46805cd71806bdfce1d0bd2ed46bd5b7f2bd89b6ec88d1dfb91ab724cf2d85ae94b87b46845475c6b89ff940bbda8ffc92b62d85a37e5ea89d6bac80cb12ac1d9d5cf3e91480c6d7c6718ca58b0e89a66c49d5b7ba4af6d19f858bfd5402bdc5605cd018cde69f812c11569d4ff5ccf05e7cf7ff3eb418da54b))
(br 97
(br 131
(pk 8 24 0x27ed7b7698964f93f718334a02aba1c375ff942206618d308523a373193622308e0cd7465621b17b761c631f3b3f94365da2901864a755d07308d9ae1972aca94c41d9ac45072741bcb17a7d505e6516a945e9115e35d2cb6c49b059bc965f7759865da2f3706a0d4eb2d5882db10a55cbea312998a28de0bd702c0cc6a54b946466832bb3582c0b69eb85a4225acb2c5a19274d322a304e85ab84e9bc7610e78250d8291b6c55c215db2d43650e2f2531131106534a3ec748a5672f66ef2d713ec71ba5c5e2127eeee50fc77b2f7a354ebb0c817eea324a7e8d53aec320a6894419bf8889f3ba4b59af9669f69af1525)
(br 159
(pk 8 23 0x2ed814709f6f38c4eab152944d6c700f4e4385b94ab5dbb8c61ad34b8c7b368db22a9086ec68d98dca291082d8ea7832cb4f5c31acaff66c59b8aed59470c8f1a7e4d91e4269dd9771a2ca6c0e02fec32215db1d3f1d29554d13c818060bb31bd4a09d03d929e8c605469596dfb33167cd81964372e0daaaa369859a65b65ddc294acde72bbdfcd3e38c0f1c5bcb946d6d365eb8b303c6cd)
(pk 9 35 0x77ee5993ecfa13bcd7669ace7ec70c9d513f224fc5b3496755763cb3e8d0c876c7cb228088e98cd3f2a9256eaad8e3046d167d2ab73aa0b4274baec3b79857a7c0cc7659ac0aa567c623cf28965e0d0fd657f3bccfab119f03798bc6f2a836c51ebf806bc650bc5e9528a4ef5fc79599c67028337acddb8ca10e9afea75669296e7717fd62decb3ee54b1568381a0d66f1c03a51d06bbfac6d667701b3da26f17c692e2381cd0a7d91f9f5e58648320da7c79b5081d9e14423812d06366876510fcf00eac6b97125d1107689def3b79508e32cb7713f4974c69f37358fc0300c673e11c0d2e9acf59bb230b6e6b6f25419373d5cf87616d2b4da7d067189d2f0b565761fb9534eecb67d2c886b5d81b3ea559af21b5bafe17ae698b49675576e5799de372f8bd6433da599a6cfc3d184bd3a749)))
(br 87
(br 163
(pk 8 28 0x239601b597673bc8cbb126c525e6ace309d829aa969a29c6b605cda28f0ea1c8aec79c4f043d8e6ab1e645ca8f4387b5587e39bb8d6033b843c887f6e35cb8458d944693d0e4943f1cd57f599e792defe468d68e1617de694311c0b2807a69a2938d060e38f1cfac1a6b11ccceec709f2e69bebcf1ad0747add1ab6ea1626b47a340741dc669e59cad35b276c86bd32272267095e56d7f2084b151f463299e45796886c160106f4cdec765a0e5da958cb28e2394882f3a50cedc9280564128ecc2bab1d07a911d36b34b)
(br 159
(pk 8 28 0x25ecada57a945191c5aeacf5e54a825911e6bb806176c0b295fced331f6c23129f34072965ca5191e5a26f7996f3d46bcc5115dc05665e5547792087bba943776bf9c679cea274060b69e6306a8ef645f7a9c473789fc526567beda2d896d330cd660692491b6583b858e23de437b0a1ef67e75591dca1237c5199df46678cc8aee87a79f9a2c7562314d13c83d78c708155887d4319a7e76792d8e126ba307b0e67dad93f46de51abc925a033af77363ee7bee84f31c06628e29d47774a0c94f6cef64921b0faafe4e8278d91c0382948c73af55a352a840af7296dca5d1019aca747053ee4e84fb3d4f0b8d)
(br 158
(pk 7 18 0x1a713db169556e111e7bdcfc7ce9cd3ec473c030d0bdde7d9992467da5e68c03c732cb6b33020d00876a332cd79b1c2519abcd12bc16550fc6673c127f4e018caa5b76461d120ade786c3ea4464db1cbff69bc773cc6c1b0b378b40e378454726cc13e95f582cdeed599789b471bb8eb244647658d)
(br 179
(pk 6 23 0x23414bd6e6b63832e344ed35906c5e6bfb0669d1427f2c8d578328e6e995fceb273beb614565db0a58d39d664d8bc365501c9b7b1969bcd96452ed1269984a1cea0b)
(pk 9 35 0x16cb6ca770ec8da511637b556cf598b7213df0abcdd779db7b185be8c2be2b1d6c06cf5281c7be1453c84686c628e0afe446fbd1db5ec3b6598135834888ea57695e652de12f3466bbb31cc2c78a6651946af15feeed7bd4aab738c8a5d8b1c4f8c40d1d67e973e66aecc605b5b4f14aca8e46de5858e0646d4af64d8d8d2fb9ee111d6c4a7873194fdb68aa52efae941b75402c76139c0ec6a2ff394b7b2957bb363326c792916f62608cf710f44e330fa9cf4ad3e8389f2dc0ddac73584a017f3acd849363cc2704ebe54a296d858e7221d53a2713e5b8700c6d3a7b832bdb746663a532a0e3cacdbb424bc0d82c75381472948e622d13a1f500e6d302126b8d6230a48e238598c6622b6819093443665991d2ec23c9cebcaef2c1948ba9362d69ebd8567e9538039a4d84b96a7579d31f621bd91634ee15834e7f7865b65e71ce72dbaa5cb3226b09029174c0543c0233a36716c02b0a3c66d8e61fe765be5ef6c3b1ce349ecb7bd9ac2f21ef93026b112bc9f23ca7d56cf44e2f2bdde2be28cc6416873ab4e481b4683746a72fa272dbb9ce320317cbc667569d9)))))
(br 102
(br 159
(pk 8 22 0x7b8eef70d2ef1aaf1a4a43c8d985039efa783779079c17bb4c66c08db1d3f4d358157f19a349f55a5caf8a4fdd48d0b0fe8d2b185ef76770d776af9228c0e6534accaf5fc6695a49d58c28eed7f4b8db4d2b2bc1621729d7de7bc75a3d7178e8de76492b2bb3ab5c8b34dcdc657a39843a920542738d2e755e43f53871e1a32582971fb83f3c9d7b1d797702c1ac646d94ac8d6e68e47ebdb)
(br 163
(pk 8 21 0x2cc0436cfa556e971998dca1fa6a7e090b4ddca9a799accb1391a361b886081dacddbd4b3ea32232934ca5f47aac88b167ec859cfb2bde9f9a56e37454682ddcf7aeccefb594105a2b1cb70dfac01002ca2221f6f0730b667bfccbc7710adc21b23de44751fa63df6602def3769b2b3e9637a5e6ae6b29567f11ea5fce79f2b4d9f142ca251a42c072caf98e0b8fc2a8ed8ca9a79)
(br 141
(pk 5 19 0x8f6d8ecfbb4ee39a3c6e59950536c05caf349455fc3b1e4c6d3)
(br 135
(pk 8 22 0x893857b8043b3148d09c9a6162db8cd0726b5987b4614dd25dabeb8e1e04e74502754b1d56330fc3b7bc8e6f04b30fc8eb2a7288cc74bb24e13de077726825b6b308b9ceeed63fc8f9a91cea5e6da21282a6ac91d46c702cae695a9d31853929bdbb08658df326faa4d46887d95b23bdea223ee80730db0d2a7dd2c79ce74537544f21b92c1932adc8fc70597ed916ccc7753dc148bda11d32368c248d1d8f3b98b6979f)
(pk 9 37 0xde9d768f18911a54ac668a5b1798cffcf8506afe2234a83509d6f2419f71c6070dd2c7bb8c0a1979aa7e4be3f4a38b73794fe0d6c43f514915ad7f10865b78f1cc0247c97984b48b5dac741cc708a4a9c64920bfb04a02138467a923ccfa797f038cfef0a9b3929634f67f7bd8ca349857bcd2e3bda481abe470bdb2a55f36d252b370678d259f2e323db4b82cd7fce5b92ecd8655fedba86932db2591c896f661a6348e755ef7ba5d66d2b31acd3f3aafe01498a12eddccc71d8b667c2838e6a93ab1c8780424d69705916cd87608c50511b6697462ec7cf9b8deefe734a3dda75b7648d23444e8d7b91cdf0a45bd246afb94d2011cdda0c8d2fe7223a491cddb6449258a5baf78d76bcf08a74d5d80ef729c7d462c78d29fccea32acc8446b2d9a1088ecbda4a5d64efa21220ed2f9497bc53e5ee162f6075b50d1c10b2b75f5069d52b6500e15da674fcc296465f25f79db13f5b2c5c6f70c4765e2535939d52f92f74695856120b339e471bb5a2670097625328768a95adc67690905a8f3e18102a8425da0b0e91c67bb750fd3f642b365f32bcd245bbb3ce60542ed1991d3f4b04f2a0a56158760dd3)))))
(br 163
(pk 8 34 0x1a44b4d16e1596b335894c629d282aa1fb4894eb9b07fb99f48a3f1aac27acd6d1c88ce3d8694d54b7375e86bdf634bce2db49859b5885ac0935252203475fd43f0f67a49aeaa564d06606b6ebd343f3aad21ef945badc4efb3aa9587b45bf8563945a4bc2e789b6d168c69d18d935dc063966b26fd87ed20ffe300e56dcc0335f291268d8566173d7ff7804a3598748e4d77570dc8f035b00936a743d91da67787403633aaa30fc072b8561b3be88c6bf88eeea30edd8cfb4c0c5d376a12383a4f1d49d75e5da6ddc0326d9ef3879c0d6c89d7b3c3431614bc955ba847300b1df64db4c66e6851604398e8dd912c669af789d06621528dcc606d6a30fcef0eafe160eea1d1bb13a29397de2118acc72fbc2c3f3de2b3ce5fc34d12d3186c45779a036ca58d7477b)
(pk 8 31 0x11a57b91cef4b349a56c887b2396eec5e6cc5e664d2ce56af3de070cc7e111b688af7711f9434c55b0d804c477719ceea11a74220590c109b757542169a9da7089df3cc2a95eec769acc3f0ad4e11a7442d3c96cf0592acf25bb96df7806f6115ed66c02b3bf87f3db59b76b0936a96ee7a080495ddd9058cafcccf7c9d51d8059a0b29d3aad10fc3acf460dddc774aeca8c62652a9ad14af922291695ee779e7332a8298aa706f28048a163bd986c3f5fc7bbbacd461bb6477bc53cdb252a2e88605ca9cdacd65b991ddd7f2a9a416633ce8a77bde3392289dda20dacc2cbffbc63b2cf15f2656ae0765734cd413455eb2b692f3cb))))))
(br 177
(br 107
(pk 8 26 0x1fe9261185dc43cb370f2426f093ea1ff05ab97cd33d2751ce3e0ca185661578161950afeb5eff032560996b341af24329f238dd8e950983352492f3fc13c3295cebfee0167b4c623ed167ceb01a3b2e1372eaace8abe60290aa602e58cb7ba6c2669996138f23cdcf919179f74582f0cc32fb62a936da0b1c029505984641219a53a84257a0a196dce39ea41939e49ee5797b0df5c6837b617e7beb5f9ee04efc2c2f513cd8ed84811ff8ff958d03b2f010036f74b71ec741d2cc229f2e430a7e14b2d9790ec08339643c108634cf7520e39858e2f0d4585e16498b2b)
(br 102
(pk 7 26 0x8d594504efb06a0c8b6d5d9ce1dc655c878bdb08ce3917dda663a59d419b6076937b412f01b7b23668cce721ebb69ad9e92d8bc260c8bc48a79840437959ce925ee29d416c7066daf85f7d97e198534d695b7a59c2fadcd418f91a46b9c09c5fb61d91a25074ad0535f6f73a9f714c2ae7bc796cbe3c858329b8e0fcb89a3e0a09d32daa5baf34b2579f31c26af)
(br 92
(pk 8 22 0xef340a0139d368b9a8a45038176ceb15c04877bc7c48d20189f71f7671e04f09356cdc3aed8e8b67703451bd284757095480486c732f4d6e560dadd911d6d2c09ade18b6132f0de0a483e6763a0d844b15a2df62597f5763ff89b9a614904e2dec571e74a475990c36cb17db0bc5a666b12b36292bc225bcd2ae715da47785ee73bb0b2d1e95a2af7247ce584cbbf783b38c5a038c54a6945a1dca0db2af)
(pk 8 26 0x591b85f588576e5799de018a42e28149a321f3b8cc266c216127cc70102f4f8161a4d833080df68319b0388f1a23708ea492b76ae06596bb5bbcc0d0c030c7276551abb4db7369b4fbeb5490d6d0ed921c494a7c34fc1fee1c1a2dcb1f387b54bcc55c20d266fae0e6b5b95552dd1d106521ecaadd0961ef31fa8265564fb22ca5796787b79b7552b713624e38d21c571d4a87b38e3c53f8e133091b252c21efb67f0e9d68f10aed1a877d695a48140396be6991a7e90684c0275a4b097d670ca961a34bc8a7746a951e1d0fb0981e592cef21e95a4b0c02b73722915851e372faac0c1ab2215bb4f00a540aa56e81213c70bf5293a31214559b01be66e2dc7b1d6741be15f23515160144629192fefb9213e93a6490b2952c19a90641921254265f7b))))
(br 85
(pk 0 0 0x0)
(br 107
(br 192
(br 121
(pk 7 19 0xae32a55b4a934cfc71d76c6e4b19e12db4c14cf8a10e59a65e1896dbf5ca39b002a7c7a432a5211510d4e8fa2c537c84b09fd4f543ed728a3906d631de477adb7351992856a5bd94ab6f9cb106a26641bb86bac454d74b179affe443be998eb68ad325b5cca41faa050f9ea8a5b9914726b2511c7b0ac0c6f1dffc86d317fd64924fd6a30f8560500c8fa68b5bd1)
(br 130
(pk 8 28 0x5b2da1b62a95e54a220ccad165b0d24e7c6b12752fe2beb69a5d04a5412a6faddc32838262381b0a3b835074b2dc697f34b7a7ae2fc7b04e3cfac03229add39c0aa563af8328a09ada0b4f0850836d88a5632929abc632c58f2a53a89f3254169a5fdc451914a275b47814be5ba54945beb67d05a697d3c6e1d148ca690ce367d138489f02beb1147a2d2ecf0ad2b509dcbea54969ffa1c193fc775b47c28f259869409c694bb1363ae25ffd1ac718c957)
(br 166
(pk 8 25 0x3761212fec792a30f8538ea55370db1957e918f20adbd79069ac3ef8dce63c58973b64943b1ba3d4277358cc0644772bb2d9f48c9a3ef96380ccfb7146b41d9f659bd9fae11a067728af2836b808568f11ad7032fdc6cf478952a57bf1b8da657b8a5aea967911af253d186eee8f06c52fc128e510d66f9e656e89a6f84af138bf80828bfcd28a18790eff56fce30ec0a8f27c776b82a6ede1b874c58be8b6ea542563e7c450eb2be40a7767c4eb091b7e13b962928b3cdcdc665c78f36c1db0b2990d9f595b4595e5e13)
(pk 9 28 0xbda36a40adf1beb52b3eff1069675af9d1ebf529be6a85a69352592f11d71af534628f5c8ebf029cea57b80c45ba3e0907fe38a3eba5454ad4f1e70ac3ec706a95fe9580ceb5f00f095d96146479a57b623af2c9a794932986abafc573e6560d495128d35e4d1f07c5604cf7658c5657e8f12c2b762c958e9f215a280d8554d96f7a515ccabf8d2f82459cb09a49bd532f94b2bae2f95f4c1f1be2dce6bb2c8813413e3f92f0aff252e89bc2a2268c5aa6bf35f0a4b81b1c23964d73a34658943b3ec29c69554d521eccbf90981339e8c1d115f146b3343f848253af9cf2f1972e22c32bbe7b64551b1c69891dec967eb0e92e02098f3eb5f0ac42030bd07ff33c3f7d4ff97312f2b358e45e7c2f51a3c24a96b09eb99e0fc153804865780ca59a6be3b09bc5e9645dd12a972b0be35965715d7f3a8dd1a73815a60fd1a558e63a58af2b5097c8f110369596b265cd2b997a7ae18d34796887b04ffd2e778343e1585447f8c0a8d0353e6b2c4243479d5ba0567d7d5254a9525e56a742b268f8dc12cbd704e9825a2a9b0a02e5813c75fb75a71652b3c13611d0262ca5d72ce59102b1f4d04d7c9704dce8d0351ad3c8657a497dbe5))))
(br 166
(pk 8 24 0x22f543dfaa87db6b95c3d95e82399ada78051e5b0515e23ba1183a6988cf41a0faabf5b5fcaf2facca5299182b0f695a342e63e74155b75ee0d21ed64fc44c5aeb618c5afede4fcaf1bb5ccc33a97c8440c035ef1c471e5660182b4f2bbe35fde6cee8313eb62fe29475b5527c6796115d962a1b47734bea13eb6fa59fd6d02b3511b735e5af4605544563bc581d3344fa9d52ab0a9dea9fcbe8b7f48da188ad677e13fa0cffbfe184e986b3a9612b8a5f25bbfe797e6155da7aac8e1567c3b6baf25fbbb735fcd70d61b78826e0e9b6a341c7320e4d81393ecb0ff9b4637c20ec9d09f2911f0cc32dcd51fb8061d61afaff1a13)
(pk 9 34 0x10f54c735ed79329b9d428b587b554b953851add6cf8eac92a60904becf9d6cec4e5fd4f24e58aaa9a5d7028d749cb09fcd675d4c38655f65fc63bfb9ee4f86f6dba21e1016dd65b090d7f02db6980cc213599dc665be502413b66b2271f3e12955668161ed1e5b132b1cb8416cb3aa94b72bbf2564dc259bd3604779232d13a843a79d9f01f29cb241da51994f84ff8aa03d7570928ee02098ab7d513944a79d6f8cd344e240dcbd77bb080feb0ef067f81b3e418f60121d5d344fbdc0a027dd69ebdbe56e7e5b0269f813b7340ba11caaf1ecf9360a487634f4fcd6ae244487a91b8135fa34a8830183402c3d7f0a60b3abae1eda7bdd7ea725e6824cbf194f35d54121165b604dbf92dc394e69db4ff2c3adbdd32c136d5c5faf9552b0402b2f4734b7ee7bde40bbf29c8b2cbdb2c36abb3cca1eca3b6adcfc333bdba0d9384129dceffac7c4b8acf7120ab07614bdffa8d3416bea5d747895bfe1c332caaa941be34fd4e57b4fa55a6dd7bb0a8c4ddbc7)))
(br 166
(pk 9 29 0xc77b87427c3e695f93efb3c0afe39bcc63341a4fd8d86cf98724ee13cdc1dc7c2234dc3b6ca746a6a386e1d1585b160faaf637189cb8ffe0e9fe2bbafa30d9478e1586e1a2bdb2fe6384359b82be40e1a477b785f2f763a3cd65b3484f8d3fd5f2926e32c4ecfa2d5e0ac62b709235adf2c74591c4923bde358119c128caf0fa0ad8cd1abed72d99d042a7997deec31691cd6158d2db7e1d186c9456e51b91b3f2fd8cf3f93730d12b6c1a637cd38bef3068ecb79f2f724a30776e5f1b9f705664d6b4967c8f0d5783b5fccc83ff30c5f67d1e83851beb93f0eadd4e3e4430f0b6fd674e9f5189fd5a79e71a5e7d7987a891c0d15157a6ff349b160ef0c23cd59af259856fcd2eedcc3acf8690dd717f00f7ec761cd0ea9daec3e0ca35fd856c3a834584a79deeae3093e8f7bbccbe1b638af37618759f332fe1555afca7cc679c3613f06825161fbc0ccc68fa70170c379a3b29f13ec22de686efc9a53f7f14488bf9bab10493e228ff30868f1dbccc24fafef9832fe770dabff94614fd3be4dc8fb67812dc75ae538249fff17e0c79db41d85197e4b76b3e42a6b5f64a28f08755c158dddcf73ef0d9b2fec7091d906a97bbdf871a13)
(pk 9 39 0x11cc476e9dbacf84a833cef7a2ceeb361d2556ebf81dc36e351ad35b29f1cd6e8ba369ea14a9941a63238666b0270dad8c5f2b779b3e303994b6c7340271ddd21e0ebbcfc1f75570af2a1288e7ce1d3cf0552d88dc45865f185f34d396d93f43c038ed7e09753084e996c2cd35b3365b8261d1bd9e7f602ab6cd3aa3aa3ab6d6b3e67e32e882af90d19b3a04feb12cf94f3dedb384696b0cc653d9c3ad306b3a755cabf9d6f34fd6cbec22b14e1d579582279a9fb4c0a5b8275e45385bad893e4767c16fac44eec31baf65fff033a32b9b298d84fc1c1b3495ce6cfd49aa7b74a305af39d0920e05d3c21d9941afb3b9059cea5b22c31b97e3cd321ea329e8f61c90be3e010c645ac09deca79b9fd86cbf774796bc737da3c6e1d7524641cfe488312fbb72dd4f8441a837589f8eec957c171390612fb3acd6378d16e7298c26be75db43ee0cbf505952c67506a3524ff53af0c00a0ea6085f239f1a6259cafae2dcc65a09a9d138cc53a543eabf9df0cd3abed5e1bb3e47b5a556e1d51b29a9de653c3604fe5a6c2adaa6f72bceb61c7)))))))))
(br 118
(br 152
(br 163
(br 204
(pk 8 36 0xb2939bcccc59ea90ec424d98c6b030cd1d4ea7e1bbaafe69ff964064dad4c6bf87eb75d8741aff23ef88f268d33ddfe9c083337dd9e4a32398d6a4d8dd7bcf803377a0ddbe6043aba5a798cef54b3eff49dec064da1d1a27fbc16dda5d42fb3199ce059e8d3d43e893bbf01c0e90ce672e624719c0c312d13f84fb8d524da4ce05a203afc8a26239378e066448f07cd5308a8c88dbef7aa6bdbfd0f24eb)
(pk 9 28 0xb2030e9252dcde9a9748d52fb67aea0a9d591bedc886c59e653689bd9eb78b85416f48b4898fd54c20ca9ad8785feaa6a959bcfe117a45f312e37194e0f9863073811da2721a1c486e067061c86fb1f49d3a9b9ecaaa64d8bb9653d0767f44dc67d10c8e7c658b4a79361d3b91922cbdeff973595406368b4627de5974a781c790abe62c492aa49b1cc8636b3e1d3389b8afb54d87a4df8733cc868a92ca653c8bac37c7344b72d3ac86a9a490627260d627e4da30406fb7fb2c27bd24d3515fe7a030955c4c3ae0b78679e095500d9c8737fbc75c922697490fa76f327eb64793bb3caa6f43a9e65af6cf2e9bd8526c178705ddc93910ced46ba92f7ef0a49de1e17d103a37bd9dcf2df30a7fa13a4afb7bd0ea1149276ea91cc0ca3116f9dc496f2871e4af145db5bdfa093d59b494b9b4417cb67907fb04c2720e3a41e7eacfe41eb9aa6c2aa4ce9cd9c6bc6c3c9bbfd3))
(br 159
(br 133
(pk 8 31 0x1f4ef18126d15589a64da69817da2f290709665c82cb5287ea9737f4b7367e710bef62a74937d21d1998ef13897fa0a6ecfcfa43ff20baf53abca7e12804c085ceafb4502b184fbf87ebf5dc11a84a556bd0726dee0121aa675b4c9744ea99d6b74d4a8b89544e9faec4b747c63c72941402b1e592e668fd26f0984a33377866cb68b0816fe394ccf8dcb2e8e4d19bb8669a42218669383669cd321868527d81f338a8e27b688158cea09b51365dde6889f7f01475fa9a2e52977f774ed11dd58f640552dfb08194e8a7821dbed18141a92fb6391ddade3edde8241433e8b866de45b5029dd6e1f10f1cfbda498687e923a5191d7f0b976ee038d)
(pk 9 38 0x21ed30e93cca27c1afc0936633bc09d6aa333028cdadd791e40729c3f85a314e312ecf54dee75b2d8e4d8f221169c6dd33fb0fc08238b7f25c42510962707c04ea611052a1d30e8c51f69954de07e2a959df64be5a4c975daafe825754efbe0cd2e63539dc799ac261015a954ba9f9bcfb7541ad15db7ffc33ddd478634e51de2a35ffef346c9f4fbba6569a5cfbf6769998d26470ce1cea1d59bd8978a89c2b79b1e425f9628fbfa4e89fd261fd7bff2a847008d0e970632e4fa4e11d2fbad3f3613c8e94cff63362cb0383ecb7d4d992c5229ebb4cff63191d9af659e05e6dd79369f576cddf2f6df5ab2cce9b4e89709e4bf2fd8aed01d26cb1d22a6b020e9097e65fd92510955f43ab2771e41472efa1cf3944254ea2721af64d99d3709f6cb3d3c08cd8e61d7681586ec30c50f6bae5597f8522e3ca4f3f0f2148b9dc9a8f1a061ef852e6ed3d52b4f7cc677a460d37b3d1332bfda2b2fa04efa4c1abd90e1d1a517dc9))
(br 167
(pk 9 35 0x61f3bfe18aa94a825d5218036a338ad9e34f7dda1aa11f04e9fce329f4b9a2706f8b070b9d561e84e9565329e4f9a6ea36a2691867233f07e94cafb468666fc5338c26e0553b4e73ad46700afe05329cf66c8625d9d3f157090d4e3339da6159114e557d8469d4fc03be6739f749f97e46ec9723a0eceaa42b068056a431cd8eed69aec6d1d093fd9557f222933c68186f1e67ea2689a9be4ff08140322972384a85761d37c7f4146e58372fc8c54fc02653bd6a71b08063f8a788bdd3f3bd6bba1ba95dad37db3a63df2d44685070dca2dff5436c6a5cc7b895187f55b0f7693ecb1a9bffc3eb5b9ba9d3f509bec6b537c747327f2a604fbbb1ba655e52ab729f1ce2999be791c09a7cab5ff46819f68d73a09bc4719f44f2559b6e9742e31c9dd7ad52a0d53a68c68843f25e9c8d91a846d4139d9e7fb78cd3f23f41add834ead139c79dd78377ca7d1328b4f83fa608fb83566da7c49deed1cdfe8d32b2df64802470684d9)
(br 111
(pk 4 8 0x1cb05966f615280da6a1)
(br 181
(pk 6 35 0xdf453bc2b5fcea4db3df68d7bc3b7b1cc860fe537f9be1aab5a827b41fbf07f4ca7a4d4a0fc4ccab77d1a9ced1638cd3b)
(br 133
(pk 5 22 0x122d1db1d85f1a7e5d7f8de9df4ef154a9367ddacf37bed46cb41)
(br 153
(pk 6 20 0x6b0770c532bec6fc5fa34e699adc9b267d7519cf245843b3ac25e6215fc3f0aceab5e1d49d080a1dafd9f67834ea821fbb24f1a3ad2ded8eff)
(pk 9 32 0xa132c2534fef84835fac3e113fd3ce930b72d9d136793eb19f7af67094a8aa3e6ed39173fbdf17f358126828fa6375fbe1faa35236ebcc66bf0941c2b5391fa3121a9d6bd075e55cd52c2aa6fb029d6dd0ada2bf22624eacbd30faf2d7f43c5fefa9d966ac2a555605328e607157087d5d49814cace938f212f3619fc500acf76060480cba4d875a7c44798a399be6a0522fd2099917ecc2db8274c3ccfc86930379aed6f0c0db834cc097ea6efa2714edf85318cc8e3281ad7adc9ac946fbe119f93f055089d2a96b3ae9aa6cf9f44f32a4fdc071e6290c3f4c549c13dc7d9cdf33a4cf57eefc9f9caed453de3a6182d332ef93f918f2bb49beca202616fc698423a6171083469cdbb4fc028d0286b7f977b27e06a5c8e5b999f4dc0391c5289dad60524d0d4206e88f2c2739148e1f9cf1abb0f86f9f6788acf04128965b4e941984f3a98d3eaa7677d8569fb0c541237471c3507d66ecff94ba0bd62bf3ebab50a26ce129f555a7a0e39856121f76b0b4e2aec0d9e9a6f77069afc6b1444929956ef76e80b4aed32c93e9b74ab9f92e4fe6334c9d4d4271e7e915db9d675ec8b2a215d81847087f3e8967c02c58dff))))))))
(br 132
(br 88
(pk 1 0 0x1f)
(br 163
(pk 8 29 0x93508cffdbccc404c09c9b0bca3159c780622ee6888b9606ce552cc5ac669e832a478472f456cabff4d1887b2232e9dde6a910a3d6e87614dfb3d34afd09e6b13fa13b0a229741ce3416508f057b4bb7c2c3e29d3b97b3701b0ab362247b4f2c1b91dccff5da5c2c6b1fd1a5143a29da7e770f6ab04ca2b34d3ea6d91f93b2085b4c8eb51ac7c3d95c1361e675ec8f0307e553f00d05dc820bdec07f52707d075d59803a54135b87b5b339740683e8cb88411cba83e880f4ead343f36996699e916fad8447c6b27f20ee61ec426f8fd34cb035980765126f)
(br 110
(br 119
(pk 7 16 0x8af48ace5af12fa5eeec6a7383dca88ef8260524cc4f399f2cb5fa04e3ca76940504ccb66c971fc57122ad9c24c6a57dc231124c930535ff4235ed65b14384a4c15bed9d3d098f654c287fa1efdbeefadca71e4b1e6a016f612cf6ca73bbcd7f115d8f84babb2e2beaec1f43195de738af84448ad66584d1f3b)
(pk 9 36 0x105f6c2ae291193302cf8c43e92a376a940fa958e293020d00cec44c6a35bb4dda05128f35997f47db2ea4bf2a38755c5201d8d25da17529ad1ec77d05af9cfa5f194ebb3b07efeab3a9e78a176ae1f097d3598176a49cf3b158d57b097822da2bbda8d4a175bacd38bbbd9759d17b1dc23eab2dace995465d61fb056126a412cced56ef29c8ebd826fb6e629638d42c630d34fbf9063c189ab3ac25d32a4d1ea551911974ea50bafe2235fa53b9ed861f05f68fbd9a79abeaacc633a104f3ef2c62c21d9810e9374e79c2b05aac2d1f9746692ed699ad1ebb0690ceabfb1d42232b32c3eb26504c1fa100849250ec1f82fa6b1d61f92575abd16c17937684c3f0967c8b4a92013cbb66a3da36387d56959b8cb5aaad5c52a31b8d4c6bdff8b6ae293bd1e5ec5783842e31d08dd853ab2d56b5359e8261f9ceff6727695a487d5611b6477707d47782b5e976e671b0a839ac6a871ee58f6c8dc456a33dec3fdf))
(br 170
(pk 8 38 0xb6e729d5c1f2b8d62839c8cb8477d6afa37dd6ac8619c57a5b8206bbefa3103319cea19a2b93c9b1b87c2b5d874314f7a6dcc42c29dea10693fb5229f77ca2a17a4baae9cd3702bfacc074930db30913187e82171aa3a4c19910bad9b47de9b7c0749c8b66176151e92931b46a23fe0fbff8a6653c5a210fd6a1691d1f3b2763d85b56a1288561986acd760105ed84c41b67dcd05114261f09497d0276c6adf77144f487099c09e70941a3131a7e9dbfc171fd2b2dc900d5c5b973d28a85feab2b9b5f52677b20ce6675fb06bfd268a01a4c26fa871a889440a01490fadaccabb37b)
(pk 9 35 0x16c065b0b1328931889d65d4118af609332db7a85fe95a4a76d3f7518249d8190d6a8267008156d7b026db9c7c03876163eedd9135e1f71875998937b3eab8ab53bc8687768750444cadd13f8040afb1eb9c16bd87f597fa570713b123dc4819ce75c7026d9fecf1e5b6384c7b8510cdf00d1dd57d13a52f4ed99beba6ff9afe39c1a3322212dc9276b63e0f848f47b248843be1eca7ab19d1c1fcfe5bfa11128cd6a3259a9db7845364d4fd7f4ec8622b6921173d18037abdacd6c03df8a4ac15a6db8253a334ed7f519ceb3c7213ff83e9a1600e769f8a504251be6a1c2c77dba2746d01c9b7d0663aa75464d87eba71a2759a560149006f62a7bea7b65385ab9dc1d111e81a0a76774d058069b5eec8b69d80d7f339549b00abac9cefb2dbd09e10b2af2e55bacdf1763afe00d855d85359d621414ed7f0bb4ccc639382cee738889703176ca569fa287e5599935ec2b3a6b49c2ea12882debe96d0534bac29ad3b4fceebd8faa74a93)))))
(br 142
(br 110
(pk 9 31 0x5b10c7d2452335fdfe8d7aac717927878cfbe53c0675ac904cb87455a9ad1abdc101834a787b7fbecda189783b8f1499cfaf0f05eba8c9190e0b188cdeab0f9d80e030f87ebf9dd5cd7bf5583e75afd56c71799f081db097bd678bb3bb94c09688b0a614735e8c030961546dcc16775fde61ed9e2f039857b6fa1398424c43db3d856b9dd9ce04c32649ab9d6718ee589cabf3811627382c070f6bf95fd57f9ad94c21ad6ddaa12387794de8a52f4b7a52337c13af0e2c41f1ba5e99cd8c37b670b9176238c1eceb43e165074b5d0e178390718781b5b0bb5f6cf63cec7a6b61a32a4ab1d80e9cdb3ccac25e41d96af2e3cd2ed639cd6f36c42e2269cb92543e59c638e0e2c42d41da627d24ea336f4b5cd6ff5fde6719ce0b61e976534feb6ce69bb8e51d995c08cf2613a770fce316205cef3b7fad8299416ae3297fd)
(br 104
(br 188
(pk 8 32 0xca529167c971cdbec6a39b1c671d2aa6398e3650348c4fb3e8a3a413e465e91ea4e4a64d7cfd4a59d915acde09824e6e84ee9ad34902695ba8a92398f863da11e0e7232bf606928a1f2dc137a851a6537f3a4a29bd42cecfd5237a9d9dd35a6427bde104a74e1c63a58cea234a4347a4ec42d5b931e89283a73a72dc783ac635deda7964ba767383a52cbb18c7fe7794b1a129abfa84df8799612fb329ced3494145117aaa176b08da8df3329b75151ad89952776a3d360ca06f4dc1d3d45c7)
(pk 9 31 0xa154c41f3c20a78be5cba8ccb675b03e7916d29efbbc0dd7a4a56bb2db7f3aaf4eaa14ed343be687ef66f9719f621730f997b3da98f56e430ea2a4beca78638526d6c16a9ebe535e302668b6b7cbfa5c0c88d6a120f7ea96e4784eaf53b3baa525ae4daf1b75e6ca07ecb844f2d1ed1a2aa56a4dbfd35eabb525ba93af185db1799ad8ed765c68df0194f6b79e1ece803f23f69500e35043dad49701c54ac25ea4a6a76018f872916e63be9c3dbd00b7c6f29e3f08b1afe772a606d3d35561fb611bf6f5fecfbb5a6ac556774ed2b69e1284a0a4ada699f2c5ba9ad59f1cd6e8f56212b3a03768051596ff490056f7507bd8971ec25254627f4d8a77b8f85af662dc1eef76633af77919b1d0735c985acb05b75524db3aa37986ee3c9d98c44fe12c2ab83de3a729af1b3eed63a2aac5a061f51b2d529d9dc6e00c6e8a53f5c3a51bb11231bb5e1eb657675e693a5))
(br 170
(pk 8 35 0x1ee8f611ef7a0c75d84736e6ccddabb9748d57ae8f559adee9189bae6b99bdc739779b3ec776a4fd60180994c23ae864d3d820a7ebcbd930b5c7b0ccfadae06c621c67aecea4de727072fd67d34c66b0359df79e9813f5e66b7baca1f0f1a6faf7ed8f33d4d218188767fc97052ca292e4566834e6b92f043b6c4bc0cc0c86234e3e6b96647a1e5d561f674d6c2a731efa4c0ace33b5d577b34c3e515959a6af6b605538b9f587deeff3ed66851730de9d00a9c7ab3853b4d55a4e935b6981566f79b40fae0fae05674ce7253aecde66b1b40761315ed642ef748e341d7ec02b53590c2e0d1b4979251077f51af5ce01bb8b32ebc6cea4d0eca6f314afe1f8751a36acc2e3357)
(br 184
(pk 0 0 0x0)
(br 200
(pk 6 23 0x5cdf01b5f298eba7319bc6fc3c47ebb280503fb1e85892f5cf2eab32890e936d89bd046e874d67da612af69dbb402a947a4fb907c725ccace1ba767751aca3406d779fd)
(br 206
(pk 6 24 0x3392547bfcea98afe83665efdc6695bed158e2fe6611df25305b3c3f0f6f41f92f348c7a6d07f1ab241a37bce7)
(br 163
(pk 5 16 0x6375fd9e290faadef0b90e9bbe1fb1d23a51256f41c9b)
(pk 9 43 0x6f87d6c52a741ab567f54aecf0289c0aed7f90d37dc6eb33181ac936a1491141cca7859e1f9bd04df3b453937be00b78e8dabfa4e16751424f74942e5767995feb252fd8768fbd8a54382d8529e6537a6a4a0a0e9dbb49b67ab9994fe65ecbc12e707e8c4ed5f1c37c629dbfc7ceb6a749b5715e6af626bcb113647b2163fcec3c2e6f973dc9fc6c55c3b38169b7a4ee47058af4af185e0eb363c9956622f79cff51a1686356cf0b406ff13c075b39d9403f542253d2e644683ada84a2b360ee941d8e722c203077073fd52e6446b363046ae661253126e64f88418e19d2e4a00f52508ed796794f41c3a01457d0c4493f96c52b9d2995c4f9d4f703c2cb80b6625f080ee5466cebbe4bd3fd9ce37e5c042ffbeb328cbc523e492f23f791e59b3cde6292b2169959ecea3ccd35e031e559d3aa367a2cb8bfef9d4866e93acd85c791ecb32dbfcb66523c0c37f7df1c601e15e44fa84b7ee33b23ef0a9e1d806af2ece85a7967a0e17758754a77f818843f7bcf70b1996cdc031f97558f2bc60c52e2237c3075985cda1137a9cef518f21ed6bd043f8d7a0092b332d8eaa7f4e8cc1f9d513edc33368493ffb6990ef625dd57397b8d67))))))))
(br 167
(br 92
(br 119
(pk 9 34 0x20f96c3c3ea010f6ab19bdde75bad5b98e6c47143a4753a052ef79c73fb0de9c8a237f04b9cf56547bbcea70097f12befd12ab1d4e01635a996132df7cf7826fea0904c8657b0f558bba278cf704ccc09d9ff0d5f544df167140a2c4ea43e57c623bbc2c436f9f68eea86eb3c57bd4e95e23ba82645433eb9d643409fa2f71e35fb7ffc1369f2296874866f9139c8a0a0d1582b008f8f36b5df04eec3bead853acbabfb446743d14f7688ac0b0522df8ef1bef87c2a8ad4e636887ca2b246d837f791e11f3cb0b4bcd123fdef5466b74aac89ff4f7aaad87f5cb36478441439fb893de8e02e587ce47e8916ff08452a5e1994f2911dffbe15489fa466c86c76234ab735b21eab0ed6adf11c34cbd708adcf390d9aff78c77e51a741d94fa2ff3eecadabc1d9ad6c74630ea9dae172b)
(br 161
(pk 7 24 0x529e727c57bcf7f282d9af5fc2e1e36f006cc4e88e82351bb388e2929e3505836d90474b7ae6ba2a7bdf2188f6acf318dfebc64ad75ffbc83a237a8924340a6b8e9af9e45b604e88ac67eba18cb8ace3390d7d43b4e44d12ce4adb5eecb65490f53ad5ceaf)
(pk 9 40 0x22cb1588b0f2a8c4ceb75098c87b740a0154994eb219e70880e17319cf7f5d87e57806b9ca799df60102e5b75d4dff923d76ca69736e9e08c87aa4ea804a782cdf059bdf914d6cc828ba2046fceb132b37d5c128a1367ac848dae0d0351eaa24af23985f2c2b2cba64ba253cc2cbb37d220b02eed143c68af93fa85d967594f7d32f45241a0bdf02bc39e6882dd5034d4df1bee7225d0b94f0e8d5f4f90b02d4adf068c59e5d1ab2c2f7764e508be4a78d744c695aac4257974eabeaed9e0ba1b60ddce6f16f0858765b12573084ca30133b3d428a95b5d4411128a014159aec1d951aa0e6b6596c27e5f495d108cac3b0b82c928e66328ec809db517bc37597386e2273b44369c83894efc878358791d76ab0282c2e6310be5a250abca2a77bff877eb9946ac2f77fb7c13330e7dfb5083a3070dd07dcf7ee633b7a556675af23aec9454253b859e59f937ed48609a9ca532f5d2acf256eb7b834ce2ddd6de0906bcda57081a2b2a41bf204e8db5987bfd0d738a1f7ff8a754ab312faf72da1a677cbfd27df22069a3fe68db5394f2b59a85baaf2f)))
(br 97
(pk 9 31 0x2ccaf185ef37b756e19638c74e758ab57fcaa4536653fd528bcdd6a1b483979d6b5ea987ecbd10e32f332ac5fee5580ce1bf069d6c77cb44af371b594cf7fbacad7d537d8eed7d05a3413688cdee7d2f350c4c6170f229fcb30a9e446aafb0c87d4e329e613cf9641ea661092ab943a198fbf7fd6cc8397bfa6298d762791c9ec8bbe8f7f4ae94fd646695d597e096598ecc5e3d956096983cb0b07c3665d23a942e2fdd033675218b0f9985960708db3c2520fd40f609e7f7ab964705a4e2917e1e3d5c2eb2532fde67b831128f49cd6c2aa4337f0724f66c94dff50498c7b1e6250f30d58a7bacda27e7dabd4f66170c7d5253558a59d17bcd1ac3fe4cb17ebb442913ad3234bb3c82bde2ee89f2e369f3447b30fb802f76586657c559ab0f7f2bed277bc50b0891f97aff445cb5919b7c059fa352a65058bc6d3df1ddadd350329ccb2dd64666565fcb3a067cbaa728c564672a59cfd6a1f997ef3e4bc6a5551)
(br 110
(pk 0 0 0x0)
(br 82
(pk 9 30 0x1073112b6a94782464161ac68445c8f1ecb63beea32bc4798d76958760e920f8c95ecf46d98e4ab6ceb5d52839b8634a47a94b371bdc5a27c16a787b84d4edf8ccc6fada673a94a20d3dc736982624b34943b37c7c35823de2bed1ece5f909f4c2e36b4f9671ea10d4dc00d7d984cb3ca646a569fac828110ba7f9fecfd501d87bcc1f1cc2feed796035bfb7ee37efcde8a470685d9e570f6a54fc234e754af50b5c7ca2034a67993f8f71932ecc44561d2bd4e805f60991d7f595aa7ebb0fdef029ce6a598d48ebfac8cd3f4ad25eef397e3b14fcf0b1a50682ea623f7c3d876f35a86d330daba01db23807642ff473974bc1737beb450fd4e1986996136534a815ef32dce5fd4ca2cf05d58378946864073bc3a674120f2b47a4ad96806092dd9876e700ec9be2f3329c22e719b25255dff48b53166c49cefaf5488d1e8d249b8daf36536b1f55606bf54c661617992e7413f92cce705a5bdb1621d99d07dc231e0c8ea8caf0d4dd2e6b32cdc60dc64ea1272519807a7cde4464a6a9a8de6f76b0050fecc4fc95301d2df9442cc4d3979662f1dee7fa39f0f0eb661d26f54ada635a8cde64a6a56be785f564765)
(pk 8 33 0xf7ca03856faa7aedbf66c3c1a1d82d2328b3c3f14bccea24a3d537980ebf677e5048f0c4dde697a44fb2987e7197c080e3c9757f31ada0d5fe17392b2ce9cb43732315f48794435adab663bf1262e14fdbe6e16dfcb30d044df3cea1f91c161db28bf6539eac7d3edce6f075a88d2abeb6ba7e27c4fe2db5d944fe445213fea8c8f66ca6241939d7ed71f02b0b634ba47b6290ed653f6f8343f05fb85f96911443ff209a56d7333dc8db30f95efa45dff797d4c6b36fb0f148b3228d410edcefadef6bbdcbc2da359e1eecc3f7ebf85c3f7c8340fc2eb517b9cebf58797feeb247f543ece7dcecd25ba82337b967857d6ab0ed1ec3d9e556bbdeeb)))))
(br 172
(br 97
(pk 8 25 0x18e450349698165d32954def54791be0766f7ab8639e037bab8843f028cdb4fa7659cd5922abcb37b5a8dc465c6f33a488b4cbd98b0a26bec87b6b468d5ae4d22a6b3e987b6c4420645fe9228de3d763ed5ef621fae25cce06bd9130a9d7b369a7ddc57050b3c26205593bc6844aeaf014d431fac6b819e72c5e2acd7b7033b73e0559538b20aae922b8dd4fa638daf3b00f1c3f15da6373be580a1ac174d42a73c9416a74ef4a9a6aece2baee3436b4c0ab734f2d257b1a9107193d8532b7365d7aacb5757806bda1d251afe732889c08c56d0fc928dd429d97709521ae7cbf44053455d8e676bd18220588987a9e9fc56122cd4ab39977645331087ebd86e579866a76771b54e176e888ee063c984cc6419b297f9)
(br 163
(pk 6 21 0xa7cd25d3439bd2730cd67ebcb37f0f63adcf36b1c6037bf627bcba9adfa745e31dec1bfbe542e7becc1fa80e942f50a942cb603318dc8e22ca6f97)
(pk 9 32 0x8a268dfe4c35655894b6af7b5a9844676594d1bb0f289c66b6785d56661993f81f53ef7c661384b72acf9ada6014529c156ace134a7b37aabfbdd2671b3f08a6f71a417cbb84442df5b8cf1aab492b9dfde5b13cd3333bba88d5fd64252e9f37679c1a3cfbeb53b8cb4c2ec3ceae7034176f9858a39815f60169822178a9bee0cb2798c6ececfb1d4a658a222133228cfbed60b22a940ab7a24515a540cb704830708e14ed46f9015ee3163b0a1d4a128cc06ce7cd58c6eb342b5fc443a2c411f908aae697606339b83ae319b3de273e68cfbeddf19c7e6fe89eedf67d4a7780c2e630fc159168bcd7fb621415900dec5bcb4eda2cf0943b41d151ea963add2add329ada6ed3782d4af76157839cd66a97a53b0ecde0b69a54caa5578cd7b617bc9176a50940df609d035fcca16b68764d05c52e85c13a06652ee88ca45f37071ef15e726b79f609d75feecb8a665bcf32c0465db0d135ba7bd3ac99b0bf9cca1fad40dd10bcec1d98482cab2b75ecea955299a894edfb3117088e1731a9d7f7681815235eca26ff796e4abcb8de058b7bb7b4fddbee7bdefa63c08084f8caca0ed11aa3504af2f)))
(br 177
(pk 9 30 0x1beae0cbdc4ed5ed34bab8afbd8aef7473a979127c865f594f2ba4c3b66c12f7376f25ed8af4a297dc0a83aa6f949867eca51bc7c3247939f2c213126ae20edf678e5f87e849b96595edbabc87cd4129b688131ab449b3adf2a9aa5073580695a4996aed1310269538ceeb7594695d52f7c76ea94cb5786a24aacebcc8a6fc25b930cc79843e9d8269a8d689ceb2c72fc66083a1f2bd1ac75997e3235cf0df6d3b46a5692c21f0c978c266bb2b856820987e025ce33979a4bfbd6a770038a8f4d17a56832e955b32d2a82b69b07d6e3559b3a934ab455c97f939d5361df076359c0315e29f23aa63cb584c09e757b1ca070f15f58172de6930135ecaf26fecaacf3b9bd7f79b758f85643d509e5c6adcd3df34c052a0774e569d92e616719f2d56172390e5231309f392766c09a4f0f2bde645f71ddbd9e61552dd0ff6658924def8eae3efdcce2be5df58ae0adf5946b1c8fbdb2c86d31bd29850f2433e10189ebb190dc8a9a197d6d3f82dbad3e3cdf470cca4cb7de88f9c65819dd357ece45552f79e6a0d43509a4ccff66f2fff)
(pk 8 28 0x10703a775b1e30aca35b6306bfd3fa72a68335be7bfcbd5c229d1a637fdfabcb6f9b362930a3ab8a31f2bfde226b0a9c6b744fe6b650dc12d6ab54c26c294f6713ef759b0ee5c1d75b0f5fbec4dc2b72d3ddd4dfab28897c2b755db19a7eb349a35f28f32826ff29f7b05989b6dfbdedf29eabd73ddae4984f1c5729d34f72246c1cee37bf3583d869eeaf19b7dae3636ca70f66e1fbd8f96127da966bdd58babff797e20f66d88a48f3b54caf0693b1cfe49bef5ed6c6e1330a531ef4ebf0381f31ca63e56d94c278786eab3ccae8d0dfdff2cf3b8d7b7bf156bf412bcaeb7c36cc266c3c7cafdb98169d6bc66cf5bb625720abcf702a3eac2d7baa6ee54ed91fef2384c6bdd65237eb19)))))))
(br 114
(br 142
(br 152
(pk 8 30 0x1480cc29be13a9ee4f8766b3ac4341713a8146da519feb30f6bd67d16129c986f65f54877bd6152a9d06e26040acfaf672ed51c51c80df74cbdcd2ccd35f13ed1120e99d4a0976a9577ee823e3084da8ddfed8bed46b25f7d873ddf6a3338da15a1c2521a0b8acb9c0dc6c9187fd1b8e11bf6ed675534590d5275b3ef3bb37c486b8731be337aad7e33710fc93eb7c053f2fe2ab83cfc4baa10fb3a430932a1ca210ffa468b3bb4407d3495fc2fa1f4dc46d45d90f4c680ee98debf6aab34e4beef6598fc61ee6fc6669bedb1455490cd372175be9ae27732e9b0ad6bf0ed8e061b8fb761b6c9ddc74d7e2fc5add158ea7829ebe6bd341f3d7)
(br 110
(pk 9 30 0x4fc5a18cb55f7a2d6368d068ad32e85677234bac3d7ebf81a778483dec72a9eb93b31f106da988785468399c838d3bcd3c3c3f71ff6f9ae2f493b8480c366500d07e9c66bd5adafc1b32bed855faadf4b594cb277a9de612b3e175f84c1c656bb38be2f319c99c145f178da83be9c8a42f1a338bf36824b5eafeab01e12ac6e2d1b4363d2bf21b29b0a9502b0a0e12fb7bbb3e836f56ad46c75a8bd4e03a485d3b1b486653e81b9c5f0ea0e8ac3df54f03a5a5ecde5ef554e6b396b85e72be32b39cf865ed76df1f06dfe0d98f4c5edf30f5d2f976525dfaafa6539e1c41bb72d8bd5b26f508a46e5f5af38d0741b0c3f5597616bd14ad57e27b83df3edaf461afa7656d075fd4e1b21dec73a0d0eb75ed9c6541ce712c70bde6bf21a4a2a850ebd8f9760a4161a1d07094028a9da56a37fb1cce1f6051b161bee4eec3cf3ac7b6c93da3dc738b7f090449c5bf0e5945aafecde1f1ea0d399c675fe347a0633d7ddaa7985051ac2aa52e627d86672d19e0ff595602a09c61f43adddaa6d88a4eb57)
(br 104
(br 84
(pk 8 18 0x69b399e8dbb0869c027024dfac016fc10efe203274c687485b90c9f9c72ef97fb653d3b41a6ca848cf6d8ea728d4f450ce6e331ab68b67a3bc413247e703c21ba8c25858d7f87d76cfc20dd370decc6a96bb781fd1c691a0649bdaac31dd39536302bb19d39c97b53f0907c77d6d7fb615536513e4daf641cee12b7456705beb76b1cb6a9ece80d52d7ca65729dbefb46beb8b)
(pk 9 29 0xca677ddbfd6a83594d26a18b7868c9b6554b625bf33bb1dba06eec1f97fc3f7c8335fe8d49c7b467aa589040dc15a89f3a98f73067eb4d236d969048dfbc722de4ee20c68b58d7aab6f0e705bd3bf1f7678437b4e195ce985bc126b796b3e83b1d4ecf35bb6f632bdd4f0dcbdb0a0e431cd5682ed63bfda61d2721297a416a316b29fbb3cda3dc6eff5aa35eb3e774d495192a19b684e431974d7b1ea7704f772176794fa5104fb72a15390dfe8af51ac75ecb7e716062836c36494f43b157878c68a3d865276176a0c37bfee18d79bdc596e496b3b37f3c332d38b78f8fb10f0594e750f9af753473a55e379a086cde2741b1926fdda6cf54d5c391cb28b55716fe725301c4246858da1d936ca66f3584a6ca6f674675c1ee13bce71998c83df5097b7728e948d4db289d16f094f509dd6e8acea97298e69c6d6b85cae6b67))
(br 98
(br 88
(pk 7 19 0x876586d30f99ce67e2d1cefbaf6536755348ceb59876757a593696b765b566f6599f6cad43b55947b1196a6cebcd258619638b523d705a323737f5c36ff8e68cd7958eb613bdbadf7d610fd3afbb417a0cf98bba31df645a9aa7638bc918ed7ba9af9bf1657)
(br 176
(pk 8 22 0xbf885ee43457abda7692e23816e71a0fcc66d0ef27f315911b67fe0ccd0b38d7ab52ea6a0af7760acbad3d468a8d5900d1ac367cce1918ffa6aed7fa719c3201af19487b2187cca2f5131cda1cde51918ce7bace9cff8726cbd9b82b65235bc29314d5903841f70eacbf9cde92a3191bbfda6c72d515fe9f9be831a719272bfbd2f786be3d24602989b9bbf936dc378a02c1276299476d19ed40236f9053b84f1a336198c378c87466ed7d69b0c437b643ddf5b509d55fc7c303f431bb4d0f8191abb5fcee6334c0cef4dff2d)
(pk 9 35 0x67ec01815eb4fe9365d9b5140337defd61680d8ce71cebb8b3ecd26a3788f56da62fb2bd83623996baf3d592aed409d1774ba5dde3008c589774ef30b429a7d334cdbf516ae5b46ad59f4963adc868a829cd8dc13fbad37a36a2cca5db9e8c8a3dfb7d7865e56e330195c7fdd660cc643a5aa0bd20bdf751465bdb0cfaf5ca33d4961e9b1df57ccedd4fd7653e0ecab6239aa67580486c37abd84a928a7bdb1a6f77a60542ff67d8eed495b21aca2af7f684ecebcca78150e1c6f4ef45414d67486056700c7c7a1e90af67f3c698d27e8fa535e53ecc1ebe90eeaf956bbd71ea9885e95aafe84e434926bc588bb3126bd254e0390b28ea434d7da08f40dae92e2b3f594ebdc58f36e2f4ef338da434901aca769ae7721e87a52ed2fa8caea7dd008fdc1d8c99fa991a589f49ba5f1481cb531b28a32f96995fe7d7a7d283538ccb5bdb5eec631b8c40753b7a42d293ed194f54d0735d7f4c69eba88588b53deee3564b4ce193dfeb288a356a98285c5debd99bee76f)))
(br 68
(pk 6 26 0x2fdb2572afb39d7756921ed3b5aa0d7f338a7033385d067399926f626d74eb169c73c3133cfd0e8d38ff95ca7b28b)
(br 194
(pk 6 23 0x59d599477fda139254d67a097cd784e38ef542e01969c63564abbd94f2ce0e876b9771657)
(br 200
(pk 7 28 0x3eb88be43d76beffd69fbed159f0f52bc5efa605363baed614937cbee71af4b866be39060ee437192d6f61efb17a6f26d7b61866f1866e2d7638668cbdb3b29d594ea51f29c5d0e57)
(pk 9 36 0x162f5b87ff59f4176ef856a967a769fbec41bd71032cd0ca7b5493ed1a68f6ec01bdd303a51a942d9d21a4a57880f5c0a1f3eb38320e806e366bfa2a4bd38db3fdc594e2031f02c0e3dcf062065a9a3edec100d4f2cd25349262d3dbea5bd8b6ca41dcb7452ae653d7b79937f410fd84ad34100bfd6d4ace199c73ec8fa06fb410fcce038a429bdc6e106f80b62d77d874ea05453fa94cef7e9bc3b21b29994ea6ce936572d6f6a9718033948ddfe2f4075ecbdb3e14a333c38621bd9e62fb0f6189999cd3c3db0d4eb533acdef0a1e46497f8a75fdf766f54aa333acaec0700b7acfe2ae61965354d9d549859d21911aa594d78d3f5aa8c4faec743b37fecba176187cce2fb795d7b16d5bcd0f87871df72a09360567fd2fafe9fb733bb3afb3380e1faefd501770f5abd1d4d3aa28bcd8a4ebf9743a44faed6aed4d26c27cbceff4fba61d96dbc1eb919a6f182019683282facedece25d49d06bb4d5a9eafe9f9dc3b5b8ccc2063e3bfab5657f7458b62df13aa2d7f419bc86b52eaec3b37e096fd57a37de80c3b0c8fa49873b07734cf56b2e7))))))))
(br 152
(br 141
(pk 7 27 0x52b3bd7175ecf9de2a8401efc9cd312944e39e7d198dc2567d8ed3128b16b1668ce3e06e2bd528a2d9e011d19dbc097b4e3e8db8a2d58a7eb53784a9ffcdf0edf9c41b77c93fec8f50c01bd597fdd916098e6f20fd5384b0a963467fb)
(br 156
(pk 4 11 0x1420563a69e8cf7b2bb8bfd1ab745)
(br 100
(pk 6 26 0x248eb7a872890ef612ad542b239438e95e50cd20d5c866baa9bef5da35c7e499f4aa7d37fa7e2fa97ec3d73fb9243e9fa682b1c577d9e9450eff02e59a2ce8d45)
(br 113
(pk 5 19 0x37a0c0224eaf5558bb4367bbe433ce0304f294aba49fab26fe5827ed8e674d)
(br 176
(pk 8 20 0xf47c756659cd3df7c36ddbfc94cbf2167905148a41a3572ceec13feb30e2e86e1f4943aab6780e53caade27e3eca32bdce354fec67f825526d9d28b3ce4df153cf1d2aafeb30e43b2bfcf5f7247a0186ef62aed1a0151a0bed7c1237c73ecaf4a208762e599d1aba36ae69fab80d9f7d82bd9b4dffa28577fa4b7d0587ae9bd57ee6500de8dd96509e8904bdcce6565aae696d5953ad3450932acc6e57b2ddc2bfb9ebfccabb7ebd2381b31c08dac8a3964f9cfd)
(br 85
(pk 8 27 0x3abde3406777f8cc05953eef9d64dbb42567de6413463449c91a9265a543924f54a8212bef4c8d674d3dd0ce5048fded6433439560baacda5d4db227cb37e4ddf0a83e02b30cd818e50359ff2fd47a239018d965eb3a5f83b2fdc9aca20f944ccfb0313faf99cbfff235e807d10ef7b596f87d063d2a31b9379e67c3b3a5fab98d8836fd1acb4d9f5ab95270ddbccfff074acccca3c3feb28cf7daf8ba92874aa1b1b45f821da548225d6493ee1d5317ea6513fb452a9fab3a1b3d13e3d21ff9eb9ae09fd712d8b3e00f5d459d09594ddaa9a487653cce87cb06c02675490437a63367507019a6a35921e4b29b59f7b4a79d55367ceb0f90cd3cb3ebd24d2906fde6016f6921b21a09d57e1f09f757)
(pk 8 23 0x21c481ddf7fb8a9527eb2cbe6fbd19fdf13e9233219dd96a1419f44825e80ccf1b7fccf918e346494ce1d0a86d52d3df6576f80d261cabb3ae43fb937e95f7cbdfb87cff69efb53a065aa2de403c721917b467bf529666d412bd65e61dfe896597cf70d80de85f1f7bbe94565661b63b2e4956548df24f4ba431095f3d2701af19bed1f300ca42e5eecc778305cffcf0a87d66bde1e1bf9e777fbed7efc8a770186ca7a1dff343d035105fe5bf48cdeabae07)))))))
(br 107
(br 141
(pk 8 29 0x83e390f4a8e6433b91a25f534eadf30ffb0a6e61fa357b9d612d10c4fb14fa240ae437773cc1b397a2aaacdefabcc5236cce5771ee9e75c72cc19359a02087fda784a34def381b19ed67c8a9b044572773abea0a6da8e694df7dcb4391ab5eff1ed9a460daf556755167c8687065de48faf40c06ffef48715274c04c65244a0d3c04662b7f0c4559875e814dea521a09e71f24d92086b5f9349fc3ba949c3d8c4a7a0944ba918d67aa6773dcaa99d162523975893efd5af9bf666f0e7cd954eb55b290e245f1b1e77ec3c6479a09757d64a7e599ee53687f8cac8dfdd7)
(br 155
(pk 9 31 0x8a1d093ce939142fced679e6323476289a8f7d52fd969dc9c6419d7228583ba28ec6a7679cc62f61833ae0cb5d2755a76124ac68e62f6522b0e0e3b873a73ce76a331e53257dc67ca00a3436c3773ce050058d8e7189f018cb3b32e4e7584a5705b4ce4a97febbb45fc33fe0e3ff2cd4752506b9734fa41b9a8cbaed32f8be074a9bd8ae4fa556d344ecf8495cabfae2f8934f84fbd491bda7fe586595c246a8cbe2c5ea80dae62129af3b2a55c8a63802be6edd7ba542406128cb5fcd2f9e8dacf55b1b0d9f17d27d73ce7659aa7f4ef08cb587a8a956b84bfe9d8bdda355d0e75ca719f8cb30159a2fe7c53d67d27191791a516159f698bceb28dcb475cd11d9349d9df9436ab39769e8bfdcd161ff182af90b167f2bade1ec687baebef376a28333b1a8e6c974aecbb663a2739064e402b36c5b733b2a4da399565832a20cc1c191ad53a94abde4e5b41c145f2f2daa4cbe616ea75c2cd896cf393eb2b1a5faf82a0a632de9eb24335276418cb5c6a435d76c11fe213bd4e1fa0d6a939c664a019e715da13b1af48dc348c0b352ea6aafdcaed755)
(br 113
(pk 8 27 0x2e8298e555057e53d94c6aac4838e2f0b31fcc73f5961b144fa17f22ac38c44192d31f4c57e4ab9b679bb52dd1967867d351f2829d2167d557bbeb249d566f598c43237b08da77a1d4bda392f659076431fa49dd58e41e98366a0fe1cedbeb35ab0b95da41c3c0a93b0d5e5bfac72e9f5e9dc134e5b553e5f5061c7ddf37edaf9528637e0877897a5e2a83b6cbee5417dd3209b564a2025394492a95843b09402d30f864aa6b61cd)
(br 106
(br 146
(pk 8 27 0x1db6c37b21d7d38ed97e3ece8b2be06953e8ea447ba77b3aa30a8ddc96d0c8d33b6f0bb5a66facca200caff9cb31b8e5f656a30fb4d9d84e53944bae5ff7a3ebfde9de8d51afd4f076533b54f2a4fadf72945847a54677af76653d94959c9f6dbb58594ca7a4d295c5b72c28afa5f870e6d95c223c3c3e9541ce4d6fb17dc34f75e8e6a354c866f1ba296f093653d94ca9650ed353b52a0bdf1c17c05e9bd94ca7995070948695854fb2584b3919a7e9dee872f)
(pk 9 30 0x1f1d7261faef54c6fe94937c325a32f8adbc7b07166f70c6f572097a9482d73aa37d9e9e412f9b40a6bf9e37e530298e9a8761bdcb74c653e9e4319649bbee352bb58beba0f6d9458edd726f41d14529a576b89d36c529a576be1eaa1be460f57d47045f1d4ac24e317f3a9522aa8bf84551560c38658325861becef194f72379d52e86682f4e54da7653076f23d55f7077bd418a6d3cd3eccc6d614853030522bdbd4ea35fd9ef71c7ab0578cbc7aae2f8c7a79a8a863616b14b5dbe3d2baaff8ae54eb8d6c8c72fb7d4ad6c21f2d9ed3d3a65a90577335cbf87afa9058e7a57a0f2a0fded462cdaf3a0fb5d7b1aff39aef7133a4b79edd615292b6b8bf9e3529e4329eda8caf5efe4a1057eda13bdc929ad0791b91cb8e3b07d520a1ad7d05bfda1a7075d4663dbac4c75715e7a3502bb524dfa9fdae839f483e7a79c2b76b3dacae1dde48309ddf03054bc994369eaaf8f8b9b6e61d2c7720fafe17325c3d58a4653c154463d83a68cb74aa7f08391a6b0afe7827fa4aeab7e007be2f979357bdb4ed342fdbd72f1b79aea743b465bc2d31bf065e0572572efd))
(br 71
(br 176
(pk 8 27 0x11a79f7c5fa9e345661eaa59cd11b7ee05f19462bb663359558e77afedf00ad4b72a873e89189bef3b0f3ca33195e778a50e599e761e67f9b69fbe15e2b833b8ce4815b3e343d8cc6c8d11a2b7dcf3e948c5a79e73b9f48ccfce67fc65bc30098ccfdf11adeaa3a49adfab2feab0d9b41b634f95b48cfeab2b539189e726f28073ccff8ccf5555a886d679e9e75d06415679760a8c3f3b1759e29eae2ec1c316b1c8a99436fb8f5557e1b57d3bff)
(pk 8 33 0x37c5aef8f6da76c717b91ca9e4adbc82e341c373bf54bd6f8c41d1901a945f1a5bc465bca62adea8d651a83fd1bcf56fd7f31be3f733c496e1cab510dfeea52bbb55734723dfbfe04df8ecb32a4d4838d546c30fb9091efd52b0a876b2cc2fdb1b7594eba197aed52b1d4679c7a73f5565159198f65566014ec435d491eefb3a53c6fc139496b3b60e249d5cf598dd2a4300a0e5d358f99441018ccd0d3ff5eff8cf538ec39f5dbee61eae3d1dfc9ae0a657b587aaffa4ec29d5829a7704d79a2af5d0c5d09de577255f3f199e15b79566f7d318158ef717bb586c469a12cb06d5ed99e1bcef7ccf37ed9ed3e987bba03f7eedcf1b5fe65002e75d7c52ab26a560a0abacf7c33b4641f83a1caefa3555))
(pk 8 25 0xae4d49411915c19f31befdff521feb3a7d9a136cc3df7b4573ec90faca8c06929a6166331406f352cd43be8dad618e6a08db964ed6f0cc3d9e577d552d93555c96cbcfa8af4654645576893612f767d242e8d854af26f2b44a4c94771ede659b9033144a1e75dd30640c18f2df82abf5506ef4ae1b06c0cda678caf70cfb3b17ff86f1920ae9c8effa573d31a9cd655092c45eed8cff95f907a7bfd421f97b04e79c4ee4da80c64197d59cd3d3e8a3b36541df180d4e9a4df752a1e542937aa833862f8d))))))
(br 102
(br 172
(pk 9 33 0x29e6e99fecf06376672546ee56f1a4d823dc86ceeab991aa28a0dc7692cf32946f65d8c8bb570fa9a6f566ab679450514b5bdbaf4ac146cd6ced332bcddaa735914cc3f00acb3e009badd13a484828d811b7bab8cca3371906dc6558dc7b06e8dfb815fedf0fd76af3b06c2d0768c66d58adf75e6650664db032ab605659f7d98dbe7e75d8dcd6591f954665d2f6070f619b4f59a7076b984c12f6e43744fd9aac6cc6b52ad77be46b97285a8ad3319acbb048dcf0fc2565ee118c378dfac165a8f60a76e723556ff38c4fa769a771cee59eaf0c2fba0d6d31b4ca21ec24161fa9c66ff7a192f1a73b16e09c6ffa99e36670f629223c2f54039625db4dc860708fcbb2eded5924af772ed07559c65e3d73e8829c20b17acd56b53287e2db3e0a41a9dbee35e5d13e12aec0277289ce11785216750068ef62bcccc2054d5382c198d39615a304df419d42b494ad3b5b19e686e3ab5769060a33999ddfe83a60c8ab1bc364611b3440dc6962b25f456fd7cce43b54aacd646b7e9cab2ee3595661babcc23f058a28a0b337a33b9fe439d101b73a3762d7fbebd7)
(br 167
(pk 9 28 0x6185738adf10b0dff840de1839043edcc425154b76138c950712097f81cc2dfab3fd142587ee0df441f5786c54dffacb495725daac25f5c5916578fcdf3dd5e2f21b29a0e655a944f7b21d86d85ce7f9cd392b30c9395b22c1fe492d61686c1b86d5e939d4e6356a95b5d4e1fbf2fc8b8509d13849c6c306d1ab633f730b0df2bf2536384827072fc1b8d679442509fd5228f8c7f587e739ad4e322ecaf5b37592eafea73a9151a15b95a9443e53e1aacbf1f9238b05787fdeed65ce09df049ca8cd7a3878e62df9d65f8c9d594c3eb61f916343f3180e93854e61fb5b1b1965651234548dcf559748aaed71954f3f1ca9d9e03ada9d3be29ffd2b494fc2b5b65367b7fe48a8dc3058256d25ce6f8498cbcf98bb30cc6ba4b74eb397818d7b94489e29773f6105b4dfe01f7c78173813b61b34409c53088576a72da4a28b9b24e10c8dc6b4c660ec4944164973bfc8d7bb5c8db6df4fc5e0b39dfeac9446b0fc956dfe1bb235dc81bd709a9c6e190f966d9af056a7fe10ad7f4fc1bdf0581373b1809c51c866348ddf1448b5cf08ea6bca646909a63a0cc1591070db34e5619ad859cff27ca29177c3b67826d75d5f)
(br 177
(pk 8 28 0xa5b190660b7c2a02b5af6beff450c08ca080e73aec57fd800abf3b270848bee49dadfb82df583ba6087840a0b3aadabce72d5c96bbe8ad372e18e78b689043e5b4dcbcbf1f73b43952885c52a11d38d14646caa4dff5b0f6157b80efaceb05a2ce5a31a23464d6bf7fbdcbe6edef1c2bd245fa9ebce75658f85eaa2d2b05adb45a612ae090bed9cb0b1d2abf5a9ac3a566c3a57a284cc367)
(br 182
(pk 8 28 0xa9467d94ad57ebb092284c8bfe5ee0b3ada6fabc65929597ef941aace35fd86c3d25b121a8da2a739c1329e95db2d87f0812defcc04d9e2cb6be7fa49785bf96735a0efacca3384cbf125bc29583786d15b524af2fc688253ded86ce1284a0df6d892b6b5b61492ce8de634ef6c3c1355fb8056d2f95f8e0137814ed9fbf31a7e54ccc15430498862cfd1027fe4ec7e3b8f8a2f556a3633d7eac7fa2afef91aff8b23648ca5eefdfe6b7994f6c4872a6ffd61985eb818ca3a661f7e517ab5776b7d745af9aff649d4f63a540afac1673b75242401c09e78bd2baeb66be386c0afaf45f2172bd85077bd9)
(pk 8 30 0x7c8cc839d8de340731aff7e5d1dc662fc19a7bffb3e5f892f6ffdcc834e35d984f8dd6c2a552bcbaa75996232076378641d59d6d1036ab0287c64fb2ec129e04d05f2ab4fe9c5d4689ff706f7da2066fdbe6fdfde653c3bcfc672427e3413bd93b0e95534c657aacba9fb7df253da36c9a13f1adf1ef7eeea744e1ec27e08ef6c331f2fff9d7f559ee27fe4051b68ab836f700e3f878409610e8f95fa67cb7586df5ed1af55fe12166886519c1ab16157b2a7442667e181353cebd72dfd60af5384c6ef95b6e97e335ed578465460b69e38b7f763bf9d856fad8dd9d29e59e9beb027537cb459c8210409c9f5767caa6544e9a067dd0426ab2eafe3bd3e113f52af0b0212be2bf1c09decf92bfaa51e999ceac31b97b1f6f9f216fae0e2af44ae198b)))))
(br 97
(br 167
(br 119
(pk 8 22 0x5dfd450af06feacd766bc2cb0149d2fc699695a9d1b874cfa669aef4f85fee7f6372bc2b5fc78d6a352fa186b654ad1a4365eb8b318eed2ad6b266bb3fa8a5424a6bc6f3661e6d18f731eec6366586d44513c661b3927b3f63297cfeab2010eb0c2abfb5f440cb19a92b1a1306d22adefc2b6fad587dc3038773149275d308c5c36b8d66357d55013bf28929a56fb19a85f5f2d70b09854ba3701c5e196e6f9659f207b6b098bd6e950ed98338a6a2a766ca959778646827ba1b4323541c6cbb45fa0f6150dacca4fa5d06c13976661d3a1b455a2bf329961d5fc27286d5f878dcb67f65f0150c36c237d4ac09c2b5aabce50ba7)
(pk 9 30 0xfb5f81ec0a137d715f5be31e8967253f6b9f478cb7b34913a77b44af8d7b96602e2fdbb46ed324a1d33b3d2a0fe9c277e3290be5f52b30c9228074f92b433dd2b097d41a8e34a9d13ec632bcbe1d09e59a33f08514161fef976d145a84fb8dd722c161733f46c976f946b08552a65854843ea9f95545c857a0d4e334912b54fdbe5af9519f08ccb8d25301db982c42cf7c83ffa21cacfbd77bb74bc3ddbeca62941c7b3359af2446ba5bacf01cd13505b7310a2f0c7d219f0da9bf7605218dc921485fba14968dcef5fd67f52b2ed7d860e90db766efd9958e5f30944652b5f8d5174e0fd764e9f22fe110f7275afd2b13b9f1a2f8079f95d6a954919ad790e296aa7d337d8cc233168f19179ed33ed8d5e451ef87ed8eed17886ba1896832be1e37de7916ce45354a802e4260069d143a7eb30987e8be5a2f4ada60ca1b0cc38bb27d61dd71b))
(pk 9 32 0x3ac28a8d0486c267bc58cf2761e87698624569b3b0c241b19293dfcc12419ab5803551542635b683a1b43e783a19b2610c9b8bc01a2adc26874ed2b4900b7d86555f09a5fc546819142d2a69a1beb5dbb5461fa2d9d15cafb54ce33e968a545e55235959ece1f88446fbe186c65bb76a760109b091694beb21f6be83a4a0146a1394facaedbefac5ea9a5687cb49166068d0e8be4259b4583dd99be3fbf33f4fe0f62f8ff44bf9a2facd0f96318d9165e798da87234541b5f34fe5fbf2c8fc870bfbd70f78a3387794261b2f843c4fdacadc5e95b0dda92df35722dc135fa54c59f3ad1620e32cf0f6bf2be102b4c8394f38d1605699d6cb092f43bdc24b96e4cfa50bfdaaa33c27a2009e880c66839cbdfb7ef0ccb63114274e0b51abc698d87b359c6921fa8d760a75e30a31a19291b58122319e179b625a90a4acc6c6343cd6ac4f57455cd37268abc69f4567f90b5d3c2c74380a4d06ecde15724a57b6293965192ba2332ea4e177c9caeccb57d9179766a10887e587fae064e46feb05fd))
(br 167
(br 115
(pk 8 23 0xb57617fcd7b740e0ddd9816f85b9e8b5f116135da89761b2124672066ec36df8261b7dcfa2e368ba306c83994311ba32fc7e7e73ab3c838bafecb6fa2ecc0adb156cc21cf0bbe9442cb30c4b5e95380ef354a845b7e3505a2c2e7dd89b15527c83be97855275870cbb058260617f3cc2dd3746cb79f7e5f8a8bbbf0eb2cfea06678b97e16d17d45abc33d6d7c91d18540b031cee63117c7b3955e5197c07762fe5df8bd86519388ab6d75d84d056e9203b7cb30b13a172bd16c3c2afa77afe6e04c87ebd51b1b5f19b98ad525572a4e2d8306c7e1d284e0bdda0e6886dee3133c59813e42d2adf29)
(br 82
(pk 8 27 0x33cb01a9d6cbff75fc2e576b91764a71501d155300df6d7590abddf515c967eb2e8aafa7d19d9467a32ddeee7126597ada0a8078af55074d87be5e5168a57b8100745bdcfac7495c2b01a0ebf89368dffadee952b81546604af1960d4f562a9af761327481509031de3e374904d07dc36e1accdf27f07d530a826b22facdb981a46c36b00cbc6726bc4fe37410be83ee8ba9a84d627d233dfed86922fab2a7070be660372b0c5e6bdf69e578aafe171aa2c3f5981d539ee6e5ba74277cdf5f5195e95df82b429186db209b9059c1bf7db1eb807f42c43c7dd90c87e057d6b60333a2afe09e58554e0acb6e70b2aa886310ef9a7d787e9595e09a856c35a70af3cab32ccc2b3f)
(pk 9 27 0xa11ae37d78f8959bf19946ed7f728543f2dd3a7e59430121bd7bb2a8f1975ba1d0300c836414f967b454eb29ec33d6dbf0193da7e09172eb2c6639517c9da365769ddba99e12ef24b5ed41b8a01bfb9e5582bfa7e431b4df1caf955a23359b8a16d928886b60784d75db74ca357aab687e290aacc5a1585cb37e41575fc87909046d01da2055a87ee50acba02d3bd5455b5797605e09a214f9b61efafe035389218d5ce5d8cfd75f16908c6a8a672aa0ef7099654e9f9b98da2c566cb073625235a87e5dd59be360da7eb21dbdd6a1f8cf74fb8a702518b114ccae753bca22f8a9677e27483465f8ac15ac58e8b256af256060ad0c33729677ea127b01dd8c3ab67a2c8764b6b2290ac8c01c5219f6daccae18efce7dff93ec26018bf036fafefa918542c4cd7c4ea2c8b29d70b)))
(pk 9 34 0x2f605496e683b3d66d3c6c3f3597632652bc5edbeae9215eeccd6a14977dc5741cbc24fdbeac56ec7572d8c89f5fcaf509dd354e1385ee9385c5a6b8d15d841b635be958cc6d36c8172d2f7640d8cdaacc0c36366ed47a22f26b2dce725d8cc8a4521e331b148851a0ddbdecd3d134ef20fdee034531db2d55ce7671c85813b565d0580f64511b168c234972c3fd703a5963b63aab8c616b73bcddb55e51abd9641633275156d3528c6bd139d24ae191a8b5ef526b80ceeb74d1cd240ab6a71675f448ace5795dbaf70c8b69437d66731442ed4909f013bdec76dedd56d19d1b6e2359c174ed897c33ddbcd4a7e71682edb4469decbc9fa372c4569a563abb5286367b66516acde639bb56d2f8bc0c0b7683376af34fb9ca3b22342e32b2453353b2da2d305c1f9)))))))
(br 119
(br 110
(br 172
(br 152
(pk 8 25 0x21e0517687b2c8b4fe13fa613b232eb0f7c641f09e4a613991da78ef13d641fd1c6cc227a9564ee3d22779d48eaf0fea963006dd141b2d7c6604657e748c733ce9d8f38748447fbb15df19dec97f0d2d67e69ae8ca32e1f86ac7a49b4ffd562b98a945885aba5dc18d7bb41fc63d9f86c27dfd878b89b3fc8f1088445c8f1a3d6fb9cbf825e976bf86dda03ef9776a0139cf7c6814059d9be8d4714a579149aac05a93f38aecbd32eb0f1aff85abc8c4bb84a9076f67e52339ddb99fef25094df4b05f0f1dd74ab778bb654e9d8ef2cebdd803d5976cafb4ed4a3509069c74fec61b9ae8e0d09587875c56ad8bdea752a28d4e66fb9c1da768aaf97)
(br 107
(pk 8 28 0x66bd75066348d56e55fceacb67c494027e90976a3d159f658929dea57b2e528c7d509d4a67aa1a72651c0b1d2369e77b730959f76b4dca01335e41e748d7879cae75c361647b4c638a0a2bc04e1db1c6f2b329cb963d2f22e984acfbb5811e95e654adda6a5905616ae32bfd1e1fc0b2624ffc6e4d8cbe600a588afe0d65e101764c61aee605698baa523a0cdaf5462227c8ad7fb663b5da6b73b047c3eac4eb09298c5eabcdef8470b3945cf3c6915a67b3f)
(br 125
(pk 8 21 0xaed7595a98cf397f15a563685c652d18a4c8a66bc88563cec6cb06a0d740ba108c691ad72bdd9766e7be9592feabafd3235760a6f9f244b2dfbb2477f35d08d1e5d8b9da368330205899e9b97c22bfb9168f6ec43e14bd06b535d2b41c50e8e61105db8141b16c68cb84d761cb22b0f3aa74856773aadf4184a017db088fe6cbd349bb47f1b9b1b8143a2f27cae79b7f533bb51e355b84634b701af01fac51af5d608c5e929f67c254ab19ca8ad35b82dc9ae972e8da0b168c457a4ceed7280834dac76c61d7dadc0ac2774191ab7699119ed446b39e4a53df69539076f5862847cc61f35791bda31dfd25ff)
(br 170
(pk 8 29 0x772f1e22b25f79afa829cb7df6fe77acfb1ddabdad822578ecba43d7bd31eb4e5e9363262297414050eef231b7c25f69fbd7f3ab9c64b175569338c71cbe1175ea80ec27fb8d27f25937deb9c69fc20eab83726cea074b498ce0a223539cdf7b130485ac3c5dc2c29ce977d8a5e977137f9077202c9a1ce31fc0e7765d116fe99fa5139138710fff42e6118b99a79fc5d78130b2e1bbdd7)
(pk 9 30 0x7d8e579f7c2e471f1cb9651c2c0b5ed6489ae1f59d8b40fe44e305ae844b707f29f9a64d95efb5bbb53a47182d5d141ac7d55d4aca6be7ce41f5222f20e84ef4571de5efe38e046677cff8e3175eb9c65c246bfc7d99634bb9f97f2963517fde88d7abb2227eca7251fc456746bffc1612872ac887f41cea2f095e68d1d9b19327f7b3fdc66997f7b849fe7d3b7684fa9526a9799361fed976ff8997609e3c7fe471ce343fa5cb55d0c64f52c50f9f4c5dd5e15b1fe638b3b2ac2b0b2f713254baeaae13e67478dd26b212cfbb5135b352951ab57fb9052583b0b1930355677a0c52ba2ba374f2359cb3ea89629853850a47b20c2c42cf551a77b3e22171dfc9fe5a0b1934bacaac6d0f67d22ddcd8baffb51b9b4b03915fe65c22d52caed74ed1adf01c5a670a42ea7f3fd53fa385dff1a86d0b1634e0b52ebf8da355d46994077a127ff0726c16ffa5b087b2eb811c08075d174a4ca173104fff0530ec79d76edbe61290b9cf1310e3a4be3d3e90fd43d8bd9458bcc4f86d64a7180e9344c523f87a3f9c60b32b91b)))))
(br 158
(pk 8 31 0x34cdf3288dd89d2ed8cea5d67f89a348f6cd36b0e536431774f096ce46a6eb7152b689e1cd6c2577cc788ece2d88f1b5e328e78e69ffe54fe5d148760b01c6cb673f67fad9964c44da7fd71afbc352f03a31b9da7db59b29ed89766a3990f3810ecd69dbff2cbb117d6739ae136992697cb1a8bd87ccd322639d3468059df5a54e71a95e1f5295d858e812cd994ba4094be6934fcd78d2263b0af6544ffcb75246fbccb3517969130b9c82cca1d16b09ae65b0e9a04898b6a4cb6104d5c5e358388e0e9026a9d95e4da5d5289f68d76f94a430b61e2672bbb4edb5eb7698ba362d3cf2df72b)
(br 165
(pk 9 33 0x12b0e4ca1db0a56702312ec1d87a3594c2a707d73ed0f4adf2a51bb3e46dbb08bc256bd965d87168d40a01ff2b86d01dd9b8765318d965df186d8d674ba3516be629a6c33f5b1ac9fbfc5b58d09c8e43f7835be2497a50f86c52b2d4c6e37e5c83fde592ea554f0f115943eb761a5cd09c5e9fbedc84fc4ffe119634a90bb53071be744ff2cca7d6e52e6bb768bcd4393522cb8dc46d92b094271bb0f52ad94bd0e57ea9876cb05a0f153f00b5d9d4795da62d933fc65977d68724ccae4cb8d24cd4a99f85a4593549756e0a4bb4d5c2926fb47d66a1acbb3a0d549958e8d7a22b3f9c11b2d28ea49e5dd843d3c273a045fbce1b23a29255af44ebc8746abeacf84c3949aec261be5bce04e21d8ce5f26b67fed6a0e943063cb9347aa4048757125d3768c74bfe3cf7b3fd14a7cee1a69db82ff19fe24935d004d8e4c24baed6990ffd6e0a02db0a7c26433bd7bc229f04b2ef6b75b14a94bdc99561d49e11deecc2c631bbf7cdf739763f13)
(br 95
(pk 9 32 0x25e29360569e132a859f226d61d913df5b8dd5272659a8898fa5c051d8930b4c3e1da042062a271e5b20596698fe6550981419cefac025b9f88834e64ccbfb2d87fc72d85916340287f0f6651abe52e408481d8b855c6e5782ce7fc1f3e6d82c3b7da4c3faf85f97b2d0a8f1a5caebb5f3a55646bfe2c4f376c3daa4575d89a341612133fc444318d74e04bb9d9ce5b223789b7d3f08fc6cb2261a49e3a3416734a2355e560f887870c5f90315ca5ab50a8f1acffa462c4d67f84f6e5ff8a1621b2ef8c0d84d745f1fc16225f3888b17c6e51b80478e34b3761703506bb0bbfc3f9ac6b3f1748b4a0387f290ba75829c8bf534ab08166aa50ed2e451f368814554c361f898740b5da3c1a0990f5fd8e0fe362ee5b7d3f17e351426d849594c954a729501c2e9f87f149ac0db93507e5c35b61ac6824778608cb8d6242e4be1e950da348e290ec839b656451020f7074690c3f9de220afcdb9576469cc295de197409d92d16238146cac838b13692f6cbb04e2672a377c162956d319680f3ffb7a07b65adb0f20f2ef47b8e34d2e39fdb0a958eb6b7f367d26372fa1ce46a1f2f)
(br 186
(br 67
(pk 9 34 0x1159f79b2c2eb243ffd735a54165482cbe578e6f8dc92e3f9c4144f7d6739fed7d334d0244ed8d3f1d6d9d6150e2790289c737d60567d6a7539d2a6a25cd7fe27beb39d3b04de640bedf27502ad891c86b972b02e34d79f8256cc6d8be43ae277ef913c27ff68ba0b103fe7fd93cfb46d1a9e048631a7ed78319440cb8fe218bbe4c731d03b15702eff8987487f2e9af2e2fe148116f5f4cef34fcd1a5b958811205196815732f08afdb7615f2e6b6990d6d9653d9f769c8dcd72be1c6389b1e94bb18c3a4732ad3169e70fe838c624815b20fe61be5826c99785d71a9dec28d7d644c717bab451cce75f0eb4d6caf6c54ac20576e1804cb478d2a31ff5920f2b3feac45f18bef79b5f58bf763539cbbb60e7071a46cfc5d1748ef8f7afbfd853fcd42cdf115dbbc0b618b97e172e848b41af7a2b7e261a9146d6ba56ab61ffadaedf182dbe4f1a6ba175aa7efad2b46b7f88ba5f82ccaa90ec5dc307204d720597a7f12bd3f809afa79154acbd88144b9ff80ea53625a057c60b121169fc16df45c3102f7b1c1a37394561ad42b6f89e730e61fd2b1d39c2e82c17c31b83513c53bc735941ad4e763abc8a6a39d760b2bedcbbd)
(br 81
(pk 8 34 0x5f2e8b4e08d152af787f79ffbe313c16874b8bb26398e5e60d63af2cfbe30fe935b1ccd6faf2cbbd3fa5624ffdef1cd9f2f815420b4ad066a04dce25f5dffc4af1c72f4c5f65ef8167bc7f02ad89254bb6569beb029ce57a0489fc91339a51033f34dae1fcd712c75b7104c16ae168dc02fb4ac1ab6df0587f2fa27845daf83fe3beb1179af21d69fc7339caf6c5a6a502b0e19f600b4c7a75c1bb632a5c6e5f3a8d4464608ae8f4a2691c5102f78906e7ea127fc4970dbaedf5f859ae7bc6d00cbff825fe1b0ea85bfd3f5fb2af19aebe69db45db51aa26739df64bb012f78de0e929e79614c1a1e3010eb3a0f6be953edc86e6bfe2ec4c5d2a61b6c5f162350b0d7884c653ec4bf99025abb3287429ad4c231157a560155be587ffbe3058d56cd7df4fc97a127bd)
(pk 8 30 0x5da270722be73ae1d4ade6b6f8cd31fcd7c74a8bb5b89b2815f589e7396cb61335226245f5d33c0805153f5392faf2d3c73029958efac4f0ea04639af69c43f88e181357b62c22fbcc2e05de65bae73be3046ec5addafc4cd77fb28be3a6bcfcfe744ccab6bb2c455aea2673e1e04d6cd42d1ae185a3501ce713ce5f197d5e110bb0f9586bbe1b634bf2546d0ba0dbe5a27897a65b5cba40d2906650fe09350bab91341c6a5787)))
(br 193
(pk 9 28 0x11094b8c3146e30c37160ec70ec8b4a2f3a852ff96b2ca53cf2e14d8fae2bdae810838289f0a7fe0e9179f196997de7fa04589d4492ebb959deb641cfdbe41c6d2b9bf785bd20e39af817bcc372fef619c6a995336814fce934acea22ffe1edf2056d969fb91fecb67de6579ce3990f4a8143a754ad84256dcc388165cec0b3909798f72d84d7973bd9f32ed996bb57499af8e2fe19b9b3737ae0167c9772bd9dec75b2f1aebf9d1fcbfcb5af54b3e6b6394f87f52889ff2bae1d3bc9365ab8450249829d4c71b88cec32dd8153bb611df07f7a3d7396cf5be9552b3e40b1f08cb0980e973f3be3395487f4a9958409af8e6a52e9ead9ffa7a469dc51e898985fbd6b82537a22472d6144f67dafe69d85b1a178b8a60e4ec8e5f0fe8ab7da6b17c7a73799adf594fe583fe1ea51a6c23fc394acb5730cc21fd06f54a22f54bfbb4ecae5fe1edf5fd566b43b28870febf3dd772659caa6b718cbaf5858e9dbb4ae8734f0f13df5a041c08dacfadc075f7c669e58e69508ae9534384d6f5cd35717e76392e82bb41b4bbae8a72f47b84c224e763c4cc30b4ba8d5dbd2ed5cef6f85c4f7d73f31)
(pk 8 28 0x6e39bd8a9fb1d9f33eae1febb977adf67d8f2b15d844a1a97caeaf37d96a901ce4813aaece71100beb1b97da657c992f4a618715ef61ec5c322902971f22888223fe9bfd2b2bc6f3b25c17cb44d0e226cac287492991cbf039a6bae2be2fee70c7fa26f694050e575af0272042b5fc457d5e6399d4fd2e289b3e8a241707e5c3489b0a4f295a72644c0713f7c5ef4cbb00bdef52687674ba69d2ca9425fcba54e52627e1e32cfcffc7192883c3d7e3f9bfc59fd26a561425fd2950ba5d94c97650bd7)))))))
(br 104
(br 132
(br 97
(pk 8 30 0x31cfbed8e9702874669569b0bb56eb56e6a752b88c5157fb6867565b47f09e24cb37dcac3c8fbb3ba575cba49813cbfb79bdce52e91f278e45dd0c47f35c4893c7352852abdadd35674e65f68a733c9e134e957f3735cb6d3b2d361c84d6ae2a54d26c832755472c531cfbab6124f2def5fc26212db2e2b8911e7db384eecab5399e948fe2638fe329b1cb19d0f0275af5e509d9f573799251ce3b3f97624c7952055352eb8c7675fdbebb0f1aad2e40b7db994faa6dd2b84afe9552fdaab18d635fec725de590f456309b3ed32ac74d7c3cb6d382a6632a04eeed09528156e55616eaf9140c596a9a95f4fda4ca514fe5dd84fe52ac575c6b123524f0b74ee5522125d3d4a119a39b36cfa556ec74b)
(br 103
(pk 8 31 0x188c45543818bae1d1a83a13e2b5d2e73b0b39a67788b5c022ec42ce3acbb60eb5d854a5f22bd3810769d0fd4d38fc3d75845d1d89d5a9ce214d4bb0f01c3dae969eb35b23a3c210f6aa938541501e51d54d3da70f39d799bdf362b112a592fc427f6863c24b87bdd23a54ea45d349dea987cd9e6fb5c5ae215dab8d6119387b24f6631b91af5ca74ba4ca7df28f4d5d9cef7b2d85a6b36713eb66f368eed2e907b1ad1ecc2eaa4b9acd6eed479c9a88fc448e52dc5571d52d76e2ed9d88ab6011cd4ef56e11d70ed26213639665cb9ced30ef93afeb38f18f8bb47f)
(br 91
(pk 9 31 0x1ee79d2d879f785e60544e738cdad79d40a95395b8e71f12a3d56d8366a2bf68af4a6b18cae6ce7127da385436ce0fdfcbe2b9a3ed92c3eed5fdca6b33e5ad446bc1587d9fcbe939d791dad7f12c292dea8979625db0896d7d6ea9a95958799612a9b196c261bb38cbf7ae615d32c3184da7f6d732c89ae027de1e3530fa9bcd97e4c32bd50aabfa669a2713ae930d9f77b35d02098f39c137b8149354deeb704c3f5671a9f6c29ca130f814d7f572dda3b0daa13ec169c7db3ee9ae7298e3c0a5d7bb0b7526ed2b8fe6583eaad88d6be53d270d797264daa5ea862c21554974aa40fd9c87f0071f1204c88a7c0999644e7ec79d54275c47dd14e3e7de165cb81f55ed2a6698f8c396a9fddb29cd424f9726f954ccaa92e8cd2ad35bbb56c811a9c9543f84b75863c11d7a534cd31c9afedee3509b3f995bab50a837ea86d1fab3c50dd2649f94e74b8d62574b4c4984fec09d3adccbc21523d75ba11a5229abb46b6b8f94a973b)
(br 85
(pk 8 26 0x5628363218890f69afedcde6c6c42662a9b94427a09616730a947f049a8972a5f0563e3588fef55154737a67e4e27890d85431a98bb856597ffb61e04476cfbcec6b61bb917c264b165945b6565bcea16988897138b55f554a99624f02251ac8fd348d6c87b4f1cd9f61e971cb291c9b091fc195cb2da6f38491d5367d70760ef2ceaf7394a95c8104df61d769ce3502b087f0964c7ae50bac95c6e5f1aafed3c9609fb33826f9a72f633a3ee8965297ce63c4b1b55bdd84ae2bd38143a7b8ae130daada6cfa4de672cb6b97c0b6c0995899622a179de6052bdb79b67c665f69a57ec46bc36725f798154a93dd197ae3f88fd740996244bed04b221b23974af6c1310a271b8144b0129f198e643769250ecd693351ef6cd7cf8469dda5769848f91f6b3b)
(pk 8 26 0x7bb08ae296d77dc44ca495da8f2f9cb0a95d78f771659c84c44caebd2c4b1f12f5e762f80fe18aa576bdce596351972709a3e764b6b0d35d25ebb2c7603b3b7d9edb63ee8577d9ad1ef96b876bb2675fea879c135b2952f5ce40aed39d8402dd5508fb6d70989ea522e14985483b0e14930ac1debe98939dee81efdcd61f63bcd1e39a958402d34b277f235c4f76a952a572ab1e29e6cb4b3d3def38339dad8daceaa49293b4b769e9752a1322809ce0ae4e4ef5794a769b5d1ec7659caaeb624a514f27113aab61d0acc6d7619d9ca4ca57a2ec79cedd1fc5d67)))))
(br 142
(br 95
(pk 8 36 0x37cc74a2c436056c48ddd454d13ecea0e015492e25e63d8f30a5cb45db75d92f7b67c8aa747a8fa626bc251ea921bcdb138c3683c9889fdea67fb93dcbd82a358e01617d7963d18d8e8f9daecf48c68a31bd1765c3b408cbbda769769b3e012767ac78b6d1f61d18debeb5bfbaa67bc9bccf7cb6146a6db075362f687916ad9d009276b549250b52fba318593b369be2463bb11e68df8a3b1f1e8f427a0eec365a9705a4c89f58887c27ef8c76c631ecc236c72d881fbcb07d362ba3a68cb2e93b32ec44733dd87b2923ceacc5783865f71202c991f9f0fb1c43115b5ef091ffce84e5da3d4f3ecba8dfacf341cf2569fd6e4db1cf3b67ba3acdb3a9361e453996d67f58f7b6c2f37f9eadd1e9365558e80a65116b19)
(br 81
(pk 9 27 0x7fbd0f92bc732c74032eb6a98bb9700ad84aa56eb3ec76f9378578d9d49bcc3262367d4a8f6e84b1d2645095fe9a4db1d5c6bbb15e763d2d17536d9a68a935b23ee45408812ade8053bb31943e35c5bd840a9e658ca4c7643eec4aa594d1e9ac767d66c736b0e637a56f9745a4ba056c32cb55aa6bc6cebcc65bdb3d705b1e53dbe0169b7a553549aecbb367c8a40b28ca12cb26c735ec6b8a0129edf72207747b9d04f98761d23f1c8adf16a778526478c8afef073942b15eecc469765bcd1e443bd5c59bbc4436650f639bddf176f5020e95e76615f047fe6e610f05b677b749b359023367239a2a0e5d61bd8b6c2c4672f753aff7bde9b94a57798e64d8568302a76ff5af1b847deb678c194af3e5ef1cbd808ca1247204255ed4acb7bde6cfade99a6a926d4a6c5cbccca1959bd7fb)
(pk 9 27 0xf46ea52d32faa9d849c8f70f4530fc730fcb1cde65d3ccdbee19587bd54c259d41edc8b9f768cba6bdb5c08e1658733708a9e124719b75275daf9deaf6cfadb1daf6632bdd85969db3f2e30a8d23af9d4a19cb8f1bd3774cba9d8da1b6a67bf6b1c25e67241f2d02192a7ea3aad6b363d36d2acd0714fd4d9d0777473254a7c4af60ec50771d6d965d79a7794c124b94aeff73dd4f59b2cf2d5cf70b6db7425073967de6c75ecae397bc5a9d93bbb9725f5f621fef49e1bc539da683115d846353b1277b6c1dc74d12765fbda7b0f419dc23761ef5cb68dd65741032e4f65814029dadad51a8369ebc653d76ab39d37620b62ada768d5988a687b3d249def7ba6c2efb8c9ee3bd768a8d65316bd195969722bdb3e7de98a7b29a6e38cb78de6235146e832e8652ef4e5235ec86c734c7578de6cfb2e0e5b55c24a7d53729e05ef21bf9cea72d367d8ecb0953b8386e6553c023db6866cc650f78965b4d6506f33c090ca7935f4eb1e0eab69e39a9587eb89713a0233902e6575e3d89892eb332a4c7a4ae171e1f)))
(br 152
(br 163
(pk 7 22 0x19d1fa6c3c93d7334c844f5487d6e1f9cb38f61ecaf5509d9653df6e45f368a7a5cd87bcd5cc8e39cb996ba34e3cca7faa5c846f5487bd4ec7a7e78d4a8b7838920c22dfe52eaed2e09010cd9469808941326118d13e06d94b3e5675507d1e1557cf416e140238f4aa4c8b0f09338265c7632add5326d1e47798e62d4ab29a58ce77c7)
(br 187
(pk 8 32 0x57b2a684acd91c6e53c1baab29a691d4a15e126d2602e586fbd18a4c9f073930d98c0fb937b49a18c9f57b2c6e72c2bd9de4d955dbf644e53e37658ec32e129e495ef3b1de44fcae23a5b4af8d00ebe6fa4e7a831a60726cbaa9ee4f1f3de552fe5ac6b55b4b36fdd22be5457db862865d3561b23baf3bc3ef47031a3dffe4e3d2931e76f98d27396591d7ce7f5e51e7158754e9d8cd3488251e6a1abff1c632fa4ce54a15bdda6ed0ea343ff5844779be44fae364e16eeb0f5a91c9adfb3015066a0ed260fd72d66356e8d9f596211550f3efcb86aba0aac6446e3952a4a5d0d805dae55a8cc6a9bfe24fa622b33f9ffc8e4f67)
(pk 8 26 0x1c95ee614d7ef96c6ab98b18f3fc7b363a7cf7a52190739bd1b91bda9a12a76651268df77f380ec742721e2124fb513825839eef4c77db743a5d49d1abb76cecd8cbab91a04aaf7b2189e371100876ce05c029da0e3684c99c907ed12fed2f4b7a5e600e3a5cf74ca51f7ee5d33ab8ce6e0176b1ce57bc3c4695c4bb5bab726da646e123e76128dc861d1a696a95dbdedf21b2825013088b38cf7b4b9cd98019334cb462f553b19c12d99844bb53bfb25b0fcb3cd8e9d8dcfceca6bc6173923b0f7697b6395fdcaacb53c4d7b4ce4acb5f19cd4833d1f)))
(br 167
(br 97
(pk 9 32 0x74ada6eb71255baa55e2be0c3a1e757cacb73c6395557c83a7308dc78c241372fd96e79d4e2bcabf6356599c3a8f0c4648d04e7d5c6cc0274e0baaabc6a1953a310eca87bc563b621d0c8f197c2634e290f834adbe17332da4fa87ea3c69569c7eb862150f186d13c9295e3c68379c2bef1a8fa65c7d9e3ab1f678d57ca0fd56ece2bc62d712779d74cfabe5ba1faaec938c99f7316b15ba35598555695e20663f2c88bb22b6847de715dabefe3737ba0d748dbb992997c0722191a9745a1550764a1eeada78369effb57f286c2bf96da33e1e15b1e29cb88d76a73086d250faaf283653329a684633092b892a9f5399c6af70d69297c6aa75fca7caae62979c753a57334e299ca7c674946a5f43cc29d51994fa9cbf88c3a026da7ce53ec795099146a575b5ca952f87436a7df19c5b58e8a32fb09308e0c2604e0206402955586d7f1b8d4be53e133c653da804f142faabcc1455dd0087ce3a29f2f8c995bebb2d59d4f2b0e5f70765363af2c461d9c11a942401cb59b21e4792b9d69e20c897909ae94949af38d9633109f3bea9074236b0b57f00aed87b7320e78d6ae2bcb1d4ad3e5c04f2bd763)
(br 107
(pk 7 24 0x939be471b4178f4188f1a151546c41b7d8c56162aa34ef23adabf84c3a6b98c8e320b5550b942e7ba3b29816a781455c2f302cd4cab31882b31cbbcdafe8db62d955ae55c1a342d6a31d98543d91c5514da61904c62c0ac8c32b2ffae475d015aa9afb98da1619590f911158feb)
(br 87
(pk 8 24 0x11554e71e316b4f026f38ab271f6623214f91158f38eb94739e739846560f191a72d9ce53ece1aa3c6a5c5b79d756d0b622cb398b2b6334f04d1a22ab2349e97d723479d97aef3672b3168b15b53eabf95e354b91d6eec0b5f2726b38cbf6e39d556661399e73391e341cd5e335feec0988fbc63f54b653c696246b0888ccc615c52dcbb5c69ed68a671f1217eecb6395f156cd074b9760b8515338f5dacb66a23d384a4e0daedde6ba9f1982b31baa7d6ce0db731623517e9cced723c6878d1a27856973192faf2b0b)
(pk 9 27 0x1bed6f7b98d0e8d71e1937fe4bb3332f299bebb53c65a99147c37665d7995469efa34baed2ab1cb46546b2c763e77e94235ca9425ea87596d9be04c496ad436dcc1365836326b3ce9d1ed3236294a72aa1e78d368aa6372b7dceab2245b683ce32447436a3996b66fee3ed94088954b586ca78138db3d707aa47dd9c4e91caf1b8754a158246d5b7caa6ce9c8cfeca7b5dbd2e5479aedf7c9f9d531b9b96535c7c661bb35385812330d877ae31c55391c0a4595bd511656aa229123956345bc7815f21f7d76c6bddd901f6fbeba747db1d5f1c9143cfef221d9a7961d61e19a39ee956bbccd63e09a7df0487dae2c6eca71899d9fd87ab99beaa092d31a5784163760a5d817df5dc9c49d7f12b295a84c6158145abb3137c7ea27ee63ced7595d0c6ef394c2bbfdd2b34ffbc47f36098f2db7dd4e5052d84c7255d70b9704793e4e468645ab7666e46af95e7d68d47595fc556308f1b42dd24f2b0df63b337d7653ebccb9bebe3ce8649e28f18c6134691aaf2cc3ef7325395fcaa6d24eb3008cb4bb2be84492b5d1ec5b8a6b638743b35))))
(br 107
(pk 9 29 0x5fe2a3aa42a5b64e0b0acb3ab2acfff7ff49cb9d37c0c982b49c16e40851c9ddf075de65abccfcac9a5823ff6fa4d4ad763ab88a8ef7c188a24bf9886232395b15862fce18d5f7c0ca4dbfefd725d745d4bbcc5d5797d74a4cfcea939c3cdf4d0295ebe73aa1635b1c3172cfa55baf776b08d4c76bdb02847ccb7be4dcb26b7cee0204c64f317e2aef281618e5cec06426620b52994ef61549c96d5dae353bc6c78599de57db20e76774ac3e3989d0876c3e128e677dd0d73e499bada05917fb92e8174a32eb841bbdccbbeb2b98e29f6f0b4cd7cb3dc7b8591bbe1b8aceebfdb35bcceac246ab8764bff836570ed7f65b1c26d37d7da964186d7b8fa4e15a4edf727723afeca605afb5c6f6cb6422fcad1e48c88f737708eda59a726058ec4b2f995ae1d975ba91d2895d7f31e74525c2cbad349bdcbf8e2d856a59a0a37e2a4e935fd42c70afb40beb845aef347db61099276b9950712ed7155349ab82bfab2ea563b5ce040231624a66042b04c721622057692fee115f120c72e775776ff98ed730db00ee3fffb856fe70ec2509ca79ac0a2c5ae13768c8192df69e78fee12d741cbe578d55)
(pk 9 28 0x10c9ecb0daed270291e16274459f4ac62df5bb4df632d536b2a6ca43f5cd7125505555b1adb1486bb108b365d71f71e1f3ec444aa1307514b682b4c86b76bb7c4463ab0d46d6a9a2a41c9fafb8d44f1993a7bd357967c86702cb6740ad3026cb0d7ddaeb515126bcacfb13d87a35346d21adcaa1b4981425ee499ac26353c67d8651ac9813c3d0745cd9fd85699eeaa7dcb8477e28133289ec3f5c7eace04ccbf27db4d5e059962ad367deea9b7c6d63815f2350d8973bb7d98adc3a72c79af2b2aaf86d4bb2cbf4a0c6335a8269ae5015562a56ce3c6957da4d7b2bd7f7997f7412df4ad6f845ee29159c8f04d5e9594a2454cd464578e90cfeef3090cbedac57d3c9b235caee617baa8af7f0b91e6726caa0b5dd988f099b8d612a50176c8e12954df71b8b7e6c8f962399c8a3acbfb0c7cc72aa45578471ba577cbddb0de68f88f8a57c232d5d843eb73b97032556efd8138f63aff685b973fd5c431369ddb549d59df77d626caf4cd31d8056bda09889e70951a3eeda376fb1d6bd4e82d352a63b18056a432bd85a6f35bb2d4b265b59465d74b))))))
(br 106
(br 142
(pk 9 26 0x114ef69b08df1f1b452d8b3aa9b1c4710d7b053b68a3bee26e0e23c6d38431552c391400a2cba13bd10a34ea6fdedac7affa8edda31bdc3a83814a5ab25f09763c6308b627532bd7aa1d8dcbd2629f0c3b498d91e6b0ec2529fed9f76af83f4b28bcfba7509c42c6ca6872fa4c8f662941efbd9578dbec73fd7d8cee22278be2a2f8d8a5c8bc8eca61deb8a51621f4d11455c58d78ca7d88764d94e3603fbb751e6513ad776acd5cb7c5bea77fa0ca5ab5d888a46d469d584baf40a83a462f1b12fbd328d91c421d527ab39281732e8764d791cb2ae14e1594d231c978da01c053aabaf542798ceeb6b2ae971b0773a4724ea4d87dc9713a657161e918757201f4d07ab239775c1d7de4a925439364fe27935c08cc75bc655a6bc1be21c0bd19de4c3cda06e13ff8f7b1aac53a7b0b9108151a5723d9fd)
(br 107
(br 130
(pk 7 32 0x7baa4265d85bacea4cd6214d0951aa9d2b29b5d070d8765d13a319af2ec73bd941b8718d7c7a131be1b8a8d06e56b6d754d52ae13a933525c35291506c89f4ca331a87cba9ac224c5c2b7f8546c533ea5d1cd3c36a3b4fbde1b0acc6ff67497830ecca22154b)
(pk 9 27 0x6c6fe74a527695562fbd2acda57888e63335c2b0563dfae95fc636cb9377d8ce55b938c757aac6d1b1e937247828c6ae4784417eacaf1e5b97637a5d498851b85230ec59bdf9148bd6ecc6a9cd85c97c3c6d55be33e5c08f9956fd29f2ca06fdcbc01656ff1b5eabc97c72d9be834b92a7524f66d953ef1bbfc63017a2bcbc428d727fe7c75d31f1aac2b3e3c3d069391e6d6fad9be36e51a471cf5c1b2375df5c99f186d5cb672909caef495b72e2b8dbdcc3fe4b7b9a34b6425b70293c23737fd43661f85e8d5aebbf4df1f09d5e31b40a83150afeef92f2050090d9f3ab4d6d8e94cf553391ee1a0c131787c2a1bed254ea1d52a1c6e1f0c6b33dd1c4ff2a228318c6cf9dd67f61584ba3997b639c714f295ce98952e87da6af838aed315294dda977baca96d96c9fc95a360e25359b934fa5f3e595bc724def362ae37f47c91ed8021bb34b94aed63cac548749a0e1db1dfe3524cbd3b4b974261cdb0ed53219ac83b32e8864fecea3c2aca7ae52965f58c6e22470da4c57f9654b))
(br 167
(br 206
(pk 7 20 0x434542754a568f41c45ae5f0ecd6650da61e13452b9babeb2221db252945ff2598becab672518dc62fd38761acb7ee47aba52db0fc32d97cef329ad562a17ebc9d15fe158370f3aa5cd6d5253d1a22d741c39ab59876be1b3dc2a275b129e22839ce1b670bbe60cb355)
(br 92
(pk 8 25 0x6bbdd8dda01ff0e8dce76f8af5385dee73b7cd7371d26fbbc6345c31effa8a48e7fd494d668ff367b8a75cb0c790cd7170fabfa70a1537c77fb9ef8a59f2b5c667393a69f1f04395fbc18eaa731be304c83d739ec95221fb965de31d58a91f46bc6e470a83eb23beadbe8a156be6bc1f529efd242730a27ff72cd542a55bf4b5dc60ac9c2ae139fa51db10274e956ea5d754677d955f514130c6bc4e8dcea58db0558507caf14ea098281a15b0d9af3fabdc2ef7804e71e341a565bbb3ab7dae28b0fd34f6131bbc636bd91b)
(pk 9 25 0xf36427b67522bd51b04c45ca0a8ac0d32814d40d5c665618dbe354b94458791d431a55dd837662afdd85ac95d918cce8a0ee3466296356dc60aa37954ff25d8f8630504e8ec589946c33a937f946fac89f41febdeac4afe41fa95297c1ae53e77c4fa533e5676c5f8f0db866ffd4acfcf66f7674d6a97287d42c3c6d528e4b6c538da28fd6f495e5f54d2a0f561261f865b199f46c1b630b145a722fb95787b0c2594a77ba95866559c6b90da33559de2fc1be45f6b328ac9c235e1bbed6dbe6b50b1a35878e304df190ccc19c9cc7ca152ab91ac7c1bc291f5c45c2a96ebb564026513cabe5186ac633280e2a17f715cdc5158721d9ad862ee61a8c469386d1b23857ec03ef862b93def824f19bb2b2ad270ed8522194bf17e4f730f286d8e370eaa5277d8eab942700fd0521b18e4efb21b9d7ff)))
(br 161
(pk 5 9 0x17b2a90c2b17a94e4966191d665d1a9c76d3b)
(br 172
(pk 9 25 0x1d2bd7b69a34c6225763a58c28855c372e0be5ea408fcaf6c783dccf73689a2c40b2f64631debda5acb8106cafb31a7ecd5852b3162632faaef1896274fbbcdcba4e8d117ca39567252c2717367cb5a0ec71970a5cae3ed6fe5bed3cf9bd82f1a571364713c9fd853a45d1b16c6e4fdc23663e6348395de42ae2ee6213aaf693729ad1a9a3593ce76fc9c14d59f3ee9752d4807239b59c299f647efadd2376b118049bee472b84ac2951d656b2bb19b1795fef06e7bcf9da69396627536d3e8d72918dab365f115e32381b972f88d92952f5c1c65d69eb32b8dedcb9ac72af6fa3444528af79a827f125ab47eb909c14d3fee338e8f7236e34fb39823174ae7be3602baa0d9ae960576a9ef65ed5e33b4d8ebca5405f737d56e52534997d2a3b618a35174631b3dd79c27bdec4d1b4b397ded757ff)
(pk 8 27 0x61f5683a5526654ba3c874baac45be4993e54d94e05878559cf78919d2f4a674ab67094b8cf1e7579436d3acd0e83b394f53b74d7c34aadc0233c99af8e1d3aa5f84e455534f08b31b5285caf6ea5d2cdf63a6af6950944e9d804be8bee4535057670d51c479585c369abd9759d1e4dcbfbac8cf4a23895ffb3e102acf2706d7a7ed9ffdc8aaaf3fcdcb34b8ddbe01728f492eaf3bceabda352cbfda095280e650da9d84ba5f4acd393f93fc0c6bc31c51aa138f1a6b9612195d2bff3a804e746b397c14499492e214719cdce5f0f15ecc97c319cd4be30ffd2643d13b084a7fced4a49a5804ea8d19e297dae7fd9b918ec8ce58c19ee03b0d66619a81431af38ed8af1c90e96d7126e45fd718236192fec72ea87617b2fadfb7efdffc57db2f))))))
(br 130
(br 96
(br 155
(pk 6 20 0x1dc746b4cc747ff8f7d39abff11106dd4cef51365354d1e9392c588e63adad563680e194997567ae0dfd8377633)
(pk 9 29 0xce33c55288130b2e2781a8e75881f78575cc7350c88eed573fd5e0da5ed8ce4bb99596cd329581d74adfe96048ff31fa459779a0422ddf70bbba3510a9d096767d866ec98811f3b6a6758654a3d1e91297e84be376902215db91cad43247396575c1cd9cb92f56f8c128e5d25c9e3154ed87a464e12af488a861c531aedebb5f6010950759a56b623ebbd517502932b893f54f3b95d78a53f57f8bb1e0dc4d6fe99d01d2e8f49ad9d6247a97a510245ed6747f4cd31cc4c89cbb5d4a5bed0edfe97be8323cd7228a7d397a151fe81126be189bf1db16f4e1cf72077d7f35cdaed3ee38f443ba43e1e44dee3e25ab82a0a191f43429a6b1c3b76864f425454ac839f814210c9e8b1095153f4ddd1b06c44ae12c7204d475afe5720535be451b02a3c75b93e89495d2b0c123e52a5889fb91c0a8a12f363a3c6ac334f7a44dee351f3bafe95db31d4a47bd7d49c75db1141ebcbf11ebcdeaec9b3595ff5263720f5cae19095b63977da10de30f4fc6b50877c23ca7d4b3b833c54a5dff93f36844547a4f8d))
(br 115
(pk 8 36 0x328872927ffc87bdef7fa653102e64461eecdb1cbe939368f0da070ec275c62c45f112b936875b90c8eb516d984f57aa6617f38765fed3b64c017f8dc8627995536384629a8f5d61ce22f47b2763855350e432bcca75a4dda40b9179577bc8672674b108f73ad8445edb2dbb5870c0e9c27a2743b48ce73de0d8635162656e88acc642d5a8da27bdfae3d1eb948c5880e4b0cb5d6d84caf31684c213bc3684dae2c4eebff1)
(br 113
(pk 7 25 0x1da9aed0ad8e4b04cf626229381d12bb7dc778f66118dd6f339110ac61c4e5d56b31de07cfe12aef7a89d6e1f10a6a11927799e93d9d442bf8869a755af7d9dfb50f18c143bc38ef0df36036698118c2622ed2bc4d898f8860c0d49cbece936f3328a50e971947b614130c92ceb5109ee4fa7db3b4f77cdf1d8135d37eec9a81)
(br 107
(pk 8 25 0x3ffd53fcbaae93a6b0c3e1135229c84c2104c3410fdd315c212be104cc2f44422bb13088eb1149c74846ad865b357687c7369e9a11c35277f909feaf2267f909de832eafe938b11aab86a2be11cc6ecf815e6bc90d8e53dfe44deb0d270994813034848983586c70ca4d53239d757ae4d15c1325327e09908af2bff3ce3d158a27b6c1d04e282aee7781305643064510868133bd2b0e93d7fae9ee09c9c7a191d9d57f08189eb9b41e98e161936f32058ce4255a9dffd1e9cd8564b2e88a837a1292d7f2b94478c436c477fc387a2b1f0350748c735590247d71e8f574c2aeb569e408966a718e75fe8c6f7bfd6a9cdcd35cb11fe3a5860e9d74d768f6daff27970856c2987c32d77aa632531b84a779e73d45df)
(pk 8 34 0x1d5ae1a2206cb92e250ec5187144cc77876f380db60cbd19a56204b4a23a3afd390087639a55e65f0cf11bd67c3ea99d63dc2c715cdf9749ed8641a9137e5d8432bffb85f89eb9445a5ab0295c50b3771087626f75a89f918a778cc232e8e24f152b110c8284aef92e5ca22be15fcdfbb699027a1eef99817b436ace0c30a062ad52f340aa5c73660397d271e3df288f456ed48cc62d5d92f34c08652b02a0fde2d4dd7f50b47497ddcc6151e32d5e96a15d3e2b908ef76d3caf19a6ff82643)))))
(br 95
(pk 6 17 0x49ff84c4b9f89e574d4387f06a7623bff7d860ec7cbd87d34c6ce59dd915840abb2890c44ef5b04de89dc9c13302778ea90e050ff6e6834f5bee7)
(pk 9 31 0x25c653aed8a5d57b43a5c5f39d775e9f85655da85d7f0d496d7223707c96d79af79343bbb1e9996ca9eb8fe639eaec3b0fe196ecc4b2926b398967747d1ddf1c0a3a284fc1591ab5fc29af1a761086bd548c09cd0b934a56647087fc5d146da5935ff2e6bfbc9dbbcc5bedde27f9769fa89c0bba4cb2ff1cd8efb028746a5749d76276d7215d8e6f788be44ffa37deb9c7384c3e24edf23db169757f37eecb70643fd92eb6b5ec81359ff4b1ef15edfd5ec31d73ac3e3f8b36bfd658d5ea826cea1c3f87c2749651b693771eb5f0cdf1a87526fb1cd865769e8306826972e9457f169dc3eff1dd818a1c8e77f5c137cb7586008e90e525eed85c1a7790c47b53cefb06ed3f7e289e1e38339d9f730ca93bd591a822f774737fb1cd7212d828bb2e3ebd739bed7cf8d73bf7d67ec66595ed14b7c4928efc7084759f0ecf5ae97570f43b55b3e93df2049edae9a6050605bb16cb7663c2b39cbadd3d0e96eed3b2b84c65eb84f611b56609b7eda5cd7bb026e719a59ae2d6f91ef43bc30f9febdb5cb6053bc1abdad4aed77fa2cd6763))))))
(br 121
(br 110
(br 107
(pk 8 28 0xcb2f848472983a4ada4ceb7cb942ac3cfb9eb3614b7a76a52c8053b518c54aca3dcbc2c0b0c24bf5978523e35ad43f23854ef7fab169e83b0f2e987163bd8cde2f25eb847318c7f5afa2d86faa314af632ab8be3e2f35cbede7d6962f8efb6935ecae36b5f0fab0de5ec369f1718cd7a5658bd4ecfaf61f5b0daae7d63f9662c817d871e8558da83a587c527d7a0faf9f30ec30da5ec0e167c7d6be1f3ba76750ed0e8b5b8a0a4535)
(br 141
(pk 6 26 0x22adac9250ed9f22c919f4d8e290e9ad2350a4df6c31790cde379c8e77d1643ca1cf4533eb8f575dde3da70e75e348d5b87259be81)
(br 176
(pk 9 38 0x16a32c69274eaeb5e05238dceb18bd50ab956a833fd424eea563b2cbac3c3f148da11ee78f4a46fb6ab3bc1946c36db678a63466df7c6973013e9cdcae68e92a38d6fbe314a4d561fb7b94e30919ede0d6987ecb9d9748377ad4eff48b0e196350ee41edb0fd971abe1942b995dbc0ff54ac30fe350e1f3eb92dafaada677ad6ec0caf5065a29499d6b69c6729d97e350ec3729be5e41dab3d5677319de1f698fe06e87d3638d8aeeecf946ce12b647495af54d962f6199fd0c873023e0fc522af86d19feb952decf37d2ea9524456313d946543235c6f549b1b9c87cdf77234e60c4dc39bebeb54082f85a5f1b8d5aa85ea4c25094ecba7761b954a4697c4e98d6d55ffb3e5ae9a1cfb2f2da5836872e8f1aac9ec4e98cfb46ae778c6a33d5b4beb563b3e773940d9)
(br 152
(pk 6 24 0x24d3bd13c1af3529654eae2fbb99d6a831b87c0a469a8b2a31a92c0afb1b87cce43653d4186fd5bb0bb0f14a2c25beb745)
(br 183
(pk 9 31 0x15ef65efffe83f9b46f7250bd07f33f95d4361622e296b974ca1d1491dcaa9bda959af5b5244b753395c571fc5fc30fad85ef543063eb3ef672172f6ea1f8707f596ba1906cf3eb79998641b92185c6ea3028a56c661b0f99caf16219f60ce56db9b3d59a710c34a3228f5d42ab5eb7396b10d81b2d3c65bffa9f7c6f0f61b6e6050b976ac7fd4f6479fd638bcf54e6d22db3fd4f4259431946e64e906e56fbe3ab05b0658906627fab8d7248b4a49cbfa799955716c323dec0286ffdf22c4870e4f084e2c5ea9adeaec1a1d24f3ab0f0f929a1c5acf1b5846175b4ee605422ad964b16a29dcbac345ffdecfb649b23946368fe5fb50bdb7a77ae1df7c629d9c9748ebb1c765967aebfe97b7505e1f75e5dd7c3c2b2cdb218bdd598ce4f4ea9d87d6c58bcd238a169c67aa7872df42590d3e8bce3b52f74e3ed918b0cce7a6d2c8b964b3f47f0d671b7b2c9b5ec3fab857719caa6523e7e9c6a56f9cad8e60feaf0e07)
(pk 8 31 0x1fe1b3390c6ab52a6f410f7ade4b5b1a9ace5ca7187e67c1c6802b77b11af55ca997cf43f7d438fe492cbd2bc583fa9c7c41e9cbddb53b3e5dc7753a58dc3a48e32a4db52a84297a3726c8e172e9dfe84a7643bb2dd261ca5720daf906c67d1f8f7fc3d0da2a7693498d259c936632397ed48b5ecbf8646a46434ed0e3f96f3e5b31ad4863d4726cbe873967ec8f56cd4097a20ef7e92d6e5f0fe9350aca4d18de3e0adf))))))
(br 130
(br 107
(pk 9 41 0x31a1c6ef3899e8cd6aa77f8498c8121bdc6d49a49e71b7f876128735a9466a14d227867f8c87d74ad461ab83213bcee2dab87c0a9287095a8321be26871b70a956ac3308faa41b05213d5f335a38def710bfc333696e1c2454ab7d5b4f4669a9352bdd6ac71b97d2629578783e7b271bc1b699de312386584854b9e2b9e8c2de42315a9de475d0a59e6a22637ae8b0b96cbed343957f41bc285cd6c33ac0add7b83ad7c6dee7bada2b3c335649539450259bfaf4f73dc651c7597d16ba391cd5be86452de67d28ab44dee6f7a93841b493ac32126b67cd4898526c30a4d5154a8720d5dee6549d8785c2ad78d3e8643b3ac1ba12ea94d672126f3283716751aa4d250e9a7767d862fa2f5feb08787612a0ece9021f1cd0e39c23724af3004336af25b13eeb866ffd6a331b1abdcc31aa90c695f5b0f4b)
(pk 8 40 0x6a83a2bd49ce4eb17d6d2527438bfee474d22197d693002377d8ea0af749dea546a4708c91b9918a39937d619fa13ffc673dc73eb2c687cae4d4b198d9ee759cda87a75a3c4f798044fc938d09cca838bfeea999d0e1172378d61a56331b5a864866b25a4d9f095287eeda61f4e595152a360811bdec6aecc6834d198da948e1525ad42e956983a626444f1b44bfac223f35eb809f310cbf9dee71a7365f4392607328ca5a2be39f59c29408ae96c3398d3d5b51dcb1198d8cf2fb7b7c3f72a9496b57f9144da78403588d2ab77e05b9a3dc6bf0a15bd19b8d5e50eafd509c863db643cdd72b51f5ea2a0f0a56933dcd59f1e9ce396f0c7d7a6f598c8ae617bbe31d5d2c27cd44c6c3ed3a735d7516ab))
(br 103
(pk 8 31 0x69b96127b5f39d452475ed34cfda89e2d215b9dcce8375e8a149f5be6cc2e2d13c0ab3d6e2d212f9ecdea48f62b8bfc2d472cc55bf511fe4a16fca4e833afcf2f9c5c13da7a0d9fba65598dcbe588d9eff5c6a68d673ae1b991c8788f19c7e5130bb940716a283fae27e989a1598e1e7d6613d5b24df7e425e26981d4eebc4fab3e4a477caada6611ebbeb5629ae577083b7671de29d402097fe989724be33d1897c58675e3e339fe8bf56d46c317acc36f9ab3fdc4c4ebc07178a81fdc546ff35e15baa514ab27854644b09e37af7b6f1de2ca71f9562347bd789eab1b358c416bd1621f7bfc8373ea6e62b2ad8cebe269a10d9b79b9bb9ea8b82d3ba680e14d5636cf3bcc6470bacc9c89c18de3f5a97558b95fe8b2233)
(br 159
(pk 9 38 0x1667fa3fd218a2b236bfc87d369f0fc298334ecc5bc286d74d375270ab70c4cd2a426ea4e3359b5d945a259c7ee789eebccefb1dc06d2feb3ac3dd790d35ea80eb33587c2a2d4a88ee2ee4230bc7e4294086e76cdd4361432fa157f8cd7b7d805345ac236b90a542575f460d93c39adde68f5af490caa67a12c735c6847235c0a8c93dd0c9455655c1c94cee278848646902f3f71b3e45478dcac3cfaab24d187ef62399827e35e88d47236d91b248df360d988849ed569d8f1b942a330fa69ebe6cc3f1940868cc42afc09f494666c722ad9dfe43fb301f8ac0b3ecfab30ff779f1234ce49b8974a246cd1d22d1cceb3747bee070ebd818d0ca46f95b18aadcafe742729e15b30fc6611c748f913d8233e902cf9094f3b1e32906046c6054e3ecff10938db7fa7603c4f0914a2752380aeaf8acc3f13edbaf169c48e757fcd4ec07636f164817f8543f1e9318cc524f3b8b91b161d7db7d87693f52675a26b6b7a9d9f21985e92a3121a9c7f49d4259ffbcd8478d651e36b8d9d44267ccc3e9a8b699ad56cb2ebe43f59bb)
(br 101
(pk 7 33 0x12c8311e2418652349c8ec2295ed421fb4f25a89e772857886c7a55a8ca2588ee7a1bb369e2adec4dd79f810fd7b41e1f9eff169af76de0fbbabe76987eff7a2212b08d9f3bab1e28aebc5abb6b8535d33cda0537d6e96d6f7a3692ca2773386846dc836b876c369eb35593cef38da9f34e5b89ea75187df68a430a60d1110cd38a9c5c778b)
(br 89
(pk 6 20 0xb56b85c6dea85356c29b0f559defac8fae72623b611475ed9f21b1d060161e0ecf90ae4f4e0d21edff21da3dee6172c6d2058eff7abdadc59aeb7656a5de20d81d768d)
(br 187
(br 78
(pk 6 31 0xec59b7a17fabdb098aa6c3c5aca6f34587236b6b2a84d6127f38c8361688b2fc9f476938d6f6997bd7204f71f3191cba53d58d596b5)
(pk 9 34 0x1c4315730c47df23816efd0fe9a4527036af26567db9f1a731b754633693a68a5f2fa2d75e931dadcfb8efb338e4362f9c78b73162657c834c47d59bda7396f69a3da12cd027dbadeec78d44c0396854eeab1ec96987701ef6b63e123e2f9558b4b3cf236680e157fb0387861eabe2f301d815bb4ce34e75a6902cfbfc94fcda4f08510decd4e03bd5ec0ea3d2619e2cf80ef549f3ce678ab733e3f70b5ef7e5eecfa4d46ea9da6adc7cbd55bec3acf902899d5c8b33af1b638dbfaebc5a6707f50d4d67cc527289023df9390f9949313146f644f3cc2eb499b981c24ca7eb3956a7b31948ea7b723c32f7037e42bd78ebe9c9ecea934ed6d2d1b7f916f16cf70c98892f5e66b41dee3f48e8db850ebdf1498de077d98d4a379d56cef75ff46ab50a99d96ba0c96bc327be3f1562fffac7118d020106e0e26779d616c6af6ac48ecb2e8e7ebd71f422e50e5d4984af63cdee59ba6ad3cd6ff51ab1e2a15aa94321533837ae03a345c1062069c657295adbeb7a4a8e96d1c8fa51e8c8d469e59decfbeb32eb9966fbdbfc88f6d58e1144c73aecb151b7886ccefb8b))
(br 191
(pk 9 36 0x92fb7db2dd2ca5a4d86292239b4f50bfca7833edec4f2cfb96d0c7a43c2c74d51a2c6cb29a8110eb69345a8c6fe42a7799c3e0382dfda7f97fa261fd86a34930bd088e6da4bea846791190eb1dfe1730a73f5ba4350a9c0219613dcf9df639bd1f644bc3dc22fc3052f5f639a4d1e5f3dd0f4ece4146e6449e0cdb43dc8bd7d3729df643c09ceabea9f53ce8369e02db5359dfe1496d7f8b70dec5bfa639b7a2c42f2d0be3c68075ed2c3d23131b67c372f96d3fe9d077b4d109d5dc3bded84d63df90b92d131519c5a4bfac0d33a6848bc87a61fe93baa70ad3b7d8db1d6d28a842a2789f49a68dce49613dddf5b3ea3094082d1eaf8431327b5ec6df4b29627a8447facfa834693dbb8c0a04248d9a6b5afd70fb7822d7b2c30952b0f5391cd61502b09ae96a33380e1fb5)
(br 102
(br 131
(pk 8 24 0x1576d615f36cea7caf84210e102be46c49e9dc8c38f061cb38a8491d19bb6b1c1de516acdd78072da3b06d3cc334faf7a110f0fec2fa12832101fc23a7a412beff33c3f85d16b37f80e5fa66103542606261904a4a8f2dad661f3659e3853f205585e7130b8a5267296abcf72a6a4e31397b9e70ec1a1212fd08e7c5f5987b493944df7730844513c30a3f25e14aaf4f34c25a3e209679443fa2dfed3c9e44ce432b9bb518489effd73fc8681309f7dcbeff23802db67f919c7f5af79a4804055b0042ab7663223d08cf7dc2755f5390af13dcddc7493391dc52ca7408817dd78d)
(br 107
(br 100
(pk 6 24 0x21dbf95941cb3ae016e8be81062beb7e6c46ca6cf865f96e9d625465bc31cc99f25e128408949b4c5e3b0812dfcbd49b0e3d8e19156408bc8877ee8d)
(br 96
(pk 3 5 0x7b9c902ac4968d)
(br 163
(pk 6 27 0x44d6645ca87b3e8f72f30ec5f40975342448dce78a47378c73f5a787b3bbeb0a8f51d87887a58878e7d8d)
(br 141
(pk 5 15 0x14e2f5586ce43dbd5358ea86932ac64fb9e23d967d864b)
(pk 9 32 0x970fd396534ab4f67a3ceb03b565bcf7d0ec87bd6167bd0ed2af34784afa39b1d7cedcd52cf981098982b4a8e4147a053acd7859f1cecc5987f08c4cf51e43d8f6c151292cfa182133f8e9b6bea398151e43cd6952dfd0ec222530a05a910d6c4832c2c9a32ac22f6c86efa810c535067185410bd5f50ad99031a3e70afa40a8c251b8f50d9f3ceea930b37f464512ac812f31a0db37b83af775840d5c4cb3cf187988ecab5d7bba3dccff131d24fd24646e13abe815ee1d84979bea0ac558505f89a1e1d84912356f1deab12cdf425b9b1deaa3587fc96c397b9e899adf3659f65373075ea34814ecc20746f8e12d3c811f390f3a814c6f409cdd1f33c5419cf96e4908080afb94ee4243b0d82b1a7b94bd7980259aaeda4c24d6074871d24b31967d0c1f5fc330a30d859ef72ea4ab6f51a1db3e5e0ebd2e5863df73587b562a55d62c3c1c90a48e61da8c74ee434a84a83994928051e6bf91252f4984846bc1579d6bcc63981b58a76f9095263a128f35e130ec87522937d4497add49e38b321aa5ba2f3953bd7ba26013bee63dfa0fe7f4c022cf6ed58ec4c52c28bd276cd32db2b3e67ec97481fa6b4b)))))
(pk 9 35 0x1878b4b5ea9bd8d0f66567da68b5983bab19ea729e2642c708f5e110d69e75f4221ff9f60c611d5a4e75ed750b1cb54ec63d7c9d61fd1c475b0cbe59f7fb1c97ee6b86669345c4302bdd87093e4367524ca029bb7ea4780486654940d991c7dc2751b9ca4ac91032e3a999fe61d9f4f38b149fdca2f4b3c32cdd6933fc44bc310eccaf7f928c7ae432bcc6e27c4f7a51ab98dc448effb30ecf57e409c292c7e8b37a43cca95808e50c73867abee7d3115cd85ee3a4c0e1cee81586a9a4c7aeb2045c0ea3c4fa56f92a7784329d5b9bec40baf8f5906bd077e661ddfa10d080d31f72cffc2fc749969ee3dfedc84a017f8f71d533efc87bf566ea246f73c5dbd170c5ee862383445f2010feca1887d262297c953a70a467c8ec5eb363a4cb4c2c740b3840c97bbec757ca8c66c14eb014fb76023ad0d8e28dea3f0a13a56722f49b0d7c1d32814ce8f3ad2cd3d645a1eaf99d029d8cbf48e18ff8f68473533ea58449e39fad8faf1a3631c5e49dcbaf027499eecef91e8c8db5c8125b3c2ec3d162a1aecf619d6ff33c69cacccf8353a26f91b5588fa640b9535dcd61f)))
(br 64
(pk 0 0 0x0)
(br 85
(pk 5 25 0x16c6fe429b118e601dcd421d3e60cba5f9d58dedb9b06a6acb95dc8b5d35c5cd6ebc62433d)
(br 105
(pk 7 24 0x720e91d77d6e667ccfe2c31ad5a0ec71cc4bdd4e91b75e6bd9613bd345b1b17096a724e446d8455a593af8c211eca7ba4b3470a96f3cd317bd84b5edae40b0d850f8dae9ac2d886f62c59f0fad52ce4ca5f593ad66930952929b2fe4362c0a2c2567b5c6d9ce2fcee5)
(pk 9 33 0x6bd58816599ef4c58691af7c4e2ba93baf13c89ae2ac70fa85f66b9298159f149d5271ab7318e3c1a14fc8817c9087cb24ae482bb631a3f5f8b730fe9384aa36191042faf7746329509b988d7afa9af2b2215618d42560473fe108a2c7066ee38447eac0fe437a8767c8161957aeb53cec708faaa141a4fd79060f91bd83e197ebdc211fb3e8a3ae4f388f9b242fb0a236bef10e921edd7d98c887c5315667fca139578e36ae969e2944f6c5aff6b846f26b82365eec2bddb0a9d6e4e22e2adbad306af6dcd84bc60cab4a60148c8cd7ebc4f308ed52c318b1b165176c3ed710cd0e20a77a69816e995a76c713112a320574a4ec30aa4df6c707f0682e9f39e511885664af78855fecf902870da96635ed2671350f908b5271c5e86331595e41d7ab30adb2dfd9025b43499c70cb74671cf9f23eebc5a444f2dcd146d4b716361817acb6992d461f419c58c21ff2dcd5ab94ef0104e918f125be8d89e938548ab1009ad8eb517a71f4239e4b1ea8b2cfa497090f3421ff458d9bac34a6ac4cfb52f3ae25beaad588b9acba8e67)))))))))))))
(br 115
(br 130
(br 104
(br 180
(pk 8 29 0x60502de40b2ebbed263ac911c818ab70a62077c6e120b769cedd02bdd4e3b466d8f3e384af083859fd27b6615d41b5d2c2df2387e3c091dd3099b5a9ac6141217271371c8da6ea1e928e6496bdd97911611babf53906d8311b6e561eb509738055d32552dd41c0512a16ba296e64a39dacbf522b90da781b614ecc14edbbb43a43539ae0dfce1d2398b172a9238da3709490b7a2d46ffc728a2240bb4e76eb084bfcaf5bb68753918140aef5c0af3623091bbfd4ec2ed38db2be68f5069a19a522a4bcc32ebc0739c0ab77fbb56dba1222f7615295e40bb96ad75b0ead75d24313a398dcef7bc5f59dd46654d49bb5fe0bc7)
(pk 8 30 0x6704cfb137148f6e75b37684a49dad62d1dd5de61cad58ed8bcdf692130502ca641c2d8b85baa10b8891d139dd8e718b13a804f55bd85be8f168dc2432cef349f730a2abd4a11ce4a78dc0a378c9c766398f5e36c594de6c2598da948a0a636a4ec723902c2ff37a0e2c4e31b5d213ee09c3de84786648264dada12933bfbf10b763b0903fe7719e0a490ceaf352c995dc52c6110ce26e4d782ae5f35e46458aa422e51e33fa2338d1ea989f675532724a6d3413da39c16963b82d864cbcd297496fb8f587e530721723b09bde8c57963b7d6d3bbeb4d26fdd9cae563676c204379172b76046e4d91d94c65126b026a78e5e8f464934b049b437fac4092c27cd4a0b71d7))
(br 76
(pk 8 33 0xf57d15eeed6eb095c131ab1cce192cdfd3b8b11b06df64e278f4ae31151d76c7ac73389f091abead855840e2743384093eae192fb5ceab60d63826051b06df58e75b0adbe349d1c9389e0d1fb95944123d7ad42a450506c0324ae67768491dcaac502c718afe777fa6adbeb0fc4f04eccd706c8864136117edb1dcaff5fcff771028e0dda89d1b4621fe786f1bed502d728ad9dc3f0c84b946d7f8b87bdbd942e1d89d599d6d73701bfaaed733b1c6e57b956d2c014cd7d9ad5febc89ff46d6cca75a695d8efac1306c6424ff3af04c0756291acd8eb7adee5c20da5d3a943183)
(br 98
(br 84
(pk 8 29 0x336bc9d46eb6b72199dae09b1c831aff68caf638616dd8e3992524f2a31fa1538d78f617dc9488caf163ba37ebb3a37c561bd1f5b7dabb5fe7bc268707b7bd8e96e46506d7d62c52d14ca2937fd920c60d0f78cd7329c6c349936ed02a1c6f1bd946291b29b3a8f26c6d1cc3b38d4aeb619a991c53c9af42722341d2a719caedf5b3a0981514ae4b4386b26eb5d8884a831e27df6446414db3a8715d94eb5b8f4be27c88cee753ad9d38c9b32a1f74bcfc9496672f3da50a3a4c5f57924f71c4933a560b9246864188ede0150add8e39eb94e7aa18a2bed5fe81)
(br 204
(pk 4 13 0x102c75b23a682cd76f7995ce343814ce4b)
(pk 9 31 0xf704c73f40982cae51493d2f7b5df45d6d1882b37192dfcf48edd1aff4a78b3a3ac09fb80eb718853f49383baf39f30f433c57c6fd48e6d1ec1b51cf785aecee038889f42009e1a3ca22965341fd50c9c62e7d0c95daf26ce9f7ccbe7591d536f12e1c37a4c6d18949eadabdf08de6137af87b6533b8d44f7b92c07919840b17adeeb1a82c4e80e1d9c64b43e78f5402314fbad2701cf573d1ef44fa1ce4ddc70ec86089d65314e324c992c4b368f5ce05de9235a9aa1d5e1b4075717f5c49e4d0e22c25f2387b3ac4ea46d7188db768102b05885c0854a21d9d62049d20e728717fe9f584a4fa4f1c09ce57a4bcfd66d0da2e75e759a813c149d3d5246e707368b981442279481733745c165e4e5eafd60233af0c426fe9e76bb0f5e6d1eaf926523548c0e1b46b8617df5c085c7af70ba1c3df54f1884c45e33685d9c29718f4767abae61193df0f0a1f252148cf3faa27bebb53744546131f588ef578cda3d350bbe4a14da86afaf74167b84d267ba595c57872da3123beb13ab5fbc4053351b4c2e17a5704c9667438673c099d6c36f830dd7bd9b43afec37f3ada37c24a6f92a4df5aec6c7dc2643b924e74bcd6acf1f491390af90e36abc31cda13103bacf35ff)))
(pk 7 29 0x5e4af1151855d6cd8eb749a299542d753a6bded7b37d21826a151a4bb58eff2bd6d4e61bd41dc881e2192b8f4af85bc3a8544fb8fbc5c15871a8ce09fb85293902c26d2cdf4c44d18855fd227458bd550b756de22780ecf3250c64e91bcdae770f64191204e74b))))
(br 110
(br 142
(pk 9 30 0x26c738292bd829d4657bf57e2954aa675bcc37cb76a3c24e4bfb60da8f0e3d5ecbd863d1b5f546c35f3e97d1e726b13ebfeb847b60d83b2d3e992b29d6ceafcd6f44957c836d0db250e0becaf5021e77ab20dcad1a760bcb726d1e14d7c24e5942e296e6195be2df66b06cda7fb3818dbad8bcde5bf41b68452ff8722cca9dc920d25d70cbaf8645878b7f42751c57932d9c89d67619e90f1e17c58076ba4d86bebf0897ce343ac936575fd077d8bd76f8cd69347be80e1b23b28585e13a1b4c4918771622038362ef53b29c65675b9af0d7e87738f791dfe8f87459d649e5bed8e372fa48be67188a5fe123fcc48846ec291707bbf9363730c82be8e54862be176b1d6dfae3940fd60cb6c05fa838cb7b2f7ef675a97b7238cbd42ff59493acbe8a0d7a402056fd5f2572b2a4636bd561ecb2230947837fce32978a4d6ce9d65b495f0eb5f32b97a5bbf4ec811ee1e1)
(br 152
(pk 8 30 0x3b4277f48e96727e77c639aa486c70e4d54ae26b9304e3466728437f597ecb508916efb44e051da2d66d9d79bd06c2e9d8311b2dd7276fe97a475b496a326d52f3218de508debbfc3db95065a2edec93fe1d7ea533cce4b72339a95ec3d8eface76508f2f9e4c14e64eec80b24cb2c5f18d4255c29d9e5a36113385dc8deaf4ecaf141648efa5ac3d950692ba494ce7117023108fc6128724ca4e3078cfce16b81577da4965feaf8c240235fd8e22578de96cb195e8ae6e04fce7184a1c9f03a9465bf0381cf4eeb99f9d5d96f8d8e673d52affd51eaf9ce1)
(br 107
(pk 8 27 0xfb6cbe93fa177caa66b41d8e778a45f3fd67eb896aeed45395e9f40a7d2f2ba9e1ed3a935f14af45e4b6ba3d0743e14572fe11f52d3b5089d0aca926927185cd4cf17a9f0c2c1ce1c9291d2a5e4d447b66789d287cd91c2ab5188a6fe130e653854ef479539ef941c2c0be50e91e7318b1231811709855bc61e7aa8e3561bfd161d2f36b692987eb5068279e48cb10263d839e7c186ccf3169e48ee93e64c0a84dbd940da9ca43f479ac961d2c3d3b23ef8a1d71790dda376197f0991c366f0ba9feb)
(br 97
(pk 8 26 0x8a7d79cae7f563952872fa95763df791487b1cde1ec2665b69eb7f5cb6a5cf2c278fca11257b90def608b9b22a5c9ac8e124d90de6a32fa94de372bc5a7a52dec152433b1fe87ddbb3aed4afa57b95af113d49952dc937237ed0267216bd2fa4af649abe10a902acb92f85c26430def665abd858e95a4b5c8b657d0b47e1b42e950fcaf21a482644bcc2651a9b9c9a2c2233684cdeba5be0653ad6d181cfc2c0d79dee041f89f39b5aaeeb98bdfd28b1b48e5a76814a4099958613926fae3391b08b418bc26ce6b7295ec753b0916f4dedf1ae185f41c4f43b0f0bb90d90f1684b72d72f4585ade1b6490feb)
(br 102
(pk 8 26 0xa74ed6c49b6378b16db5029068dc8b2e524072f35953391b813f306b1d6bd25f26b09302ed02af92c5f311c17a33e18bf38c262fc1c7b1aebeed3df7817c11bbfea168f6f49657499c664ab699f3b24f69cb0f0813e0e4729eed2f96d73493ce75b1e288b5c962f027d94bf5cdae918bde84f29619c85c6c17af97e64a9da875cd64afd9eac1c17afaa51e75a8cd672b72526c32db392c2e57bb0be225eed14a7645e1b1def0f61b2580ebf7395249d733f384865dce0e093119497313e46b684f850e060ef37aa3b0b171845c853878e341c5c25a0e2e91b9cc942ddfa8aed624c7ae05064714968ca570f6bfa4cec0dd739730b4c4e4fce71e12eca3b27bc7b6cb647571256730a5e00ee046d943c652597251ac779e5aa3c73679c9ac2faff409a2d17eb)
(pk 8 25 0x516af91ec8bc78d2b3089452dbce39b70ec929ac2265fb146cace1104cd66539cd483241797cd695911c8caf0ed4a471cc9252a924a8bca0b8531786187cb16351685ff7072eca7b68389d0ecfa5be366fad96dc904bd24ce6b7d85ecf39656198822521b3aa919c6cfe3561ecf0a49d0a64c919680b71bd529eb686d761da0e1f891dd9b44b9309d529106c5c48f3c278d836167a7e72c40b13a4713d6ae04920bdb2d0d70e72fb5b310520e05239c6870f6f55426b390db2861ef3b6cb390913e22e0452931f9cb4e3c24983b498d46ca3b60bd282eb69e332b9febeb))))))
(br 104
(br 142
(br 188
(pk 8 25 0x309f632af23aa9b6029b86f88cb6e313bfbd886d53a2331fcc374765b637c271addda75f4a122e6cfbc70b9b8f35ad5e9046f34051bb4f41cef59bd9d44f9dc549b8fe7798eadd1e836c9513d6aebef6ed44ef929d44f9c6de38e4c29c6c733a8ddebb58eb55e379af7960db1cd68f09f6e83b6eec9d93a13ee32944e8594734194d915dd5c284748dde879c886d464f5b49b5e4eebd8daf313ae481)
(br 200
(pk 0 0 0x0)
(br 100
(pk 7 26 0x32169a016c47341c86a96e84acbeb13de6a5518b48efb4965674cb113932aa4eab7d6a39b763b3a1909d70e72d026eaa77b022a172a35a953b77d91d954ebe7590286ce70cb2de84f57)
(br 166
(pk 7 22 0x83267aa9676a6b7638c58782237435294f5e676368ca24b56ac72dd1a4d9d26d78c8e718ce437dbb4730c46cabdaf2b7c2814dcfb419d8cb26b56396d0448f5f79d26d07b3c28f2dc9f0259525d7ad4e329ea30eddac74795fcce7)
(pk 9 29 0x31c83e598e3291f7926f085d52b541cb627edc83a4dba04ec74789f5a85dfce860d89f4096ec728d4f010dd6f1482ea5efb41710fb3cb102ae611dccb668389f3a93709c41c22414f90cdf95655aa2887ca5bbd8dc392b28e9bd2812ddb89b0ea9d8e7823a90b625babca4e433baf6cab74fd436fe771d9843f756e1d453c1182dfd2a983987ed261772136fb47bdea338d2b5ae109f9331f2c5b38f0ee84e53197623902d3637115184e759c40d2827e106d94e8c6e275b10b844692bec3a04eed47de56e39805248e3702b31e51072397855213665989e8353e3ad44f96a20ef2b0466fbcd856fe72233ff8f487ea729c6d6a01652f3f684e27596e492950084ad43add6232236e6fb3791dd54a374cb66813ec06367f6b729f38d2b84e49af83876755289f096535b4954a1385cdaf4df09062fad09c162746f87eca4465a9196f677b3639b0bb62fe96e6de6fb6e6e4f3cb52eb853fed2a928adf5ba0a4c4fe1222332966fb3bcac51c65a33ee46b6e10954db3a89f4ec1bb290d793d590ba4c0e6caf42a27815068c0b84e275b9b916d51e1ca6a52ccf50219416e75ca9f996d5f0f)))))
(br 152
(pk 9 26 0xecef260e3af2b76eb3c61e9545825ed0df64145b724e6805b123927139d59c82bb6ebb7af22d28c4653f39369215277ee13f664727776c738df6ae1cec3d16f769fe0a2af2b776b3c626f5282ab3c2245db3a74adc62a55e584252489057c2d55d246d3f38548efbc2bc8ddf70384a9427eecc2e4e74597d8e7511a331dee95b70952e653c2a6700b1d13aed5d2493da93a7367e71b465face7112a6959619df59d64d9622ebd855e56eed6eaa4ae6a9609738219df9dc95de6cb764d8e68a32fd8bf24726d08c990796df2386d49db979393f3b7c02b55b9085b16c709d7176be8f02d5f92bc8289d17fdc8f27d165d9a976008b1920dc50abed9d08e5bb5163508ce9b31946a8a1513ea7038c946dac405124924ddda816c56f97c4f91e275aaef09668aeab1ce533bedce0971bd)
(br 167
(br 98
(pk 9 30 0x5de78db06df5b824a7fcf0fd42a2f9627abfd2f36e6c226a29e6d2563539c4fee6e4ae3995124d7ec323971877805cc72c2ee63c6ba73e0c3f50aa0ebff23904c2b493ce156148e1fad4327389e8399ff3164acb47d8660c4fff24e0c9150907bbee0b73c762cce70fd6abb7b8d43d96f7542e40d5cdb2746e2d7fa5647670f79391d660663d7cce3cffe6235cb0659e1088ae6cc176c8e79c2fc4a33ecdd0416c7396e9667cc9c4401f2cc95d7a1e39dd69e9524f436c5f9591c5b0982f8842b7ffa71160e59ffbdcf5464afd73c95b90dbe60eaf9661ecb4837b85e1078cc32565daf3098d78eaf996dad43b056b96c9299c3b239b2b9a5cca7c3b79c7815855b9e15a9ce43df64ad19863dae4f8952d0119856647192afcaca9aed790ed1eea32b8c0879b95eff650aa565f41ecdb9b91c96c64a78762e6caee25ff76f)
(br 84
(pk 9 27 0x1bc1363adca9c90a8be32cf22b2a9c93052b20fae446952d4358fa929f107cb27c8f6732fec8f6156e72b7e2a84151922a4f1208dc326fd74ac64bf645054ab5849355e5d59af2234ac3214d2a778bcb797f889fdd053dadda8b67507371ab8c29f4ad4b3fadc88dea8bede6767413b6086a97da0e57b5add2a32b8c8e4468b751207d2a7a2db713284b1d4e15ad5bd961bd4f457aa3697d260c16839de1b9c4845fa8e6b513d4279cae7189f4ae7fc25628399cdec720f1ee2dd2bc5aa3ff03f49505c5be4504ce6119517d57caf45cc023738d53b7108e3454466fde516bb1c67ddb94fa551693db08505f66f41ca7d1679d6fae4ab0890ceb59b8af835b411cd1f246fd1a294f824856e2df7c88e3b645370dd1f247d253e211ceec6f96d9d4e4511873c12ec9eaf23ce3bc8236e5594d75b54d24736172c29eb63aff2d911e7817ba50abcbe13c168314822a1bd39ab9)
(pk 9 22 0xa9fc8bee489c6f7055de79c3f66bc05cb0d6e903bef9f9ea7cce4233509108c731ef75f086af7be129f2d9af0f02a7e8c720ef9fcc18cef55878cb9eca61ec6e5fb71e7127352288c738e3d04679df2be71ce9edd04d4f161899d9e3c6f9538422b950153149d6f06a724ece1fa39f2476e8b4dd3545987dc09ccf220fd5ed3ec8623c68f3cecfe23e4bcd4dc59af3e9090c8f1b3a6512e753928f455bafa54e37b994d11b783245eb8456f1473ba5bafb4f1c86e3a5bcfb1be6bc1bfdb5c9f0426e7a46f951cabcce8920df66714fc115f87b959e5bd396fba2be55f2d3ccf7bb7905f2578fc820adbc163167af843c6d92b04c8a6e95096b9cc05084be8b0a8c56e8241a2d9ed9bc79ce68e0298ebe95379f28e225b579b993efc086f5fd75ad9a12297d2b3ec8873bb35cb437dd10ac9151c243307)))
(br 107
(br 177
(pk 7 18 0x35adf284d9e778d7ba04e2ce44109b74366ac3ce52b859072f9ce17b8e704d26721292b62a0673ffd4a498e4d48ea5799ad6ac72558e6b65abc92ae8239c2960271433f598e82b6098135715d92843076f)
(pk 9 32 0x1dc09e59ad2aa941b7c36dcdf5a8d4a57124d4ca9625eb8643545a558502aa692a56fad9de157ce78fae0e9c54c658e8b39c24d6a5dd19e8e4b049b709ea8da8f2b92df5a55be0cadfb85d16625b4a74af411cd799365a9dbe3151b3d7b02b740999e67bce0a8d52dcd26f753e3815ba312cc2c1ee4ef559e9b3bdb98aff71f9e0c21302ee4a828f753b3cf4a18c40bc3c7727457ee99e9b462b10b36a5831ee9e567a9cd507176c4bfac53e3a49b83abe9586a956eb7c62a71217f7c8790de6599666db632c9883071645bb85d07d722d46fae94dd2db2e172612dfb8bf7b49a0e752da186ee4af1cc1026ae3dd6a32e71ceb99ff5b78bda6a3ed91ea772b0f410f198b62832847472fea728a9e70748b862c0815b6b78199a659cd7cb54d470996b24570e9817c95ca1d29515ffd7b4930828135f45b1ce68c5741c4fb3a9d89dad8f66f2233250983be623c5aa425138d4ea73ba4aa497c1353b0a8c2c0ba50ded3c041639b2d7b4954f5c368339e5b4c52acbfacff2befc5))
(br 102
(pk 9 34 0x6120e323a9a219176979b6c73a8ca6efae2a8db14272585c5dc1f2989b84d67e749cca192c9b09ddcad3dcadc42c2011cdb169626163caece95a49049da847464c29e30924cc2c575e12b737238e48a676515093b951804736d2b2bb3ab9a3d2507095f50dc648e0a1ba0846da3d242ac2a34b3dea72bff86e2f63a32b2524d4f0ab38052b093b8e69309c0eb922e141cfce398546eff4909578115ba0e7f9bbed2b6721a3d531cd242225c864afa920ea34954beca7bdf94c246cee7eb16d0c8e8af84dfaa3907facc26fdb66007c2ae04fe442bb7d64b02b1d4eb6222751bf9914f0257075c6578b4b6378233891cd1e15ef2675abfc8fda0dd9d14137ab8e76cec67223919d25478e695a306f6e4bcc0adb0963a4947261682844b12f9f7415c3dfe27beb1924c4fd475ba039f9c25a7f5b9dbfc090fabcc88d5c9f02a271b99ce3c3ee2dadcbe76b077e4a1314ed37228aa5cc8bfebe54c8f1275fbb2ecbbb69ba8cb6aed656c8a562fb5bedc88a3584d76bf3b088fce5fbb47ab9876a9fd8e1965341df647065af0a328dd2c099768abea9e1e1badfd61c84fcc5a57d7)
(pk 8 25 0x1dc2426cf41c6210b736b51b5ecbec708beb23d7c0ac2ed7290746c3d16f76e84254db97d9eed00448cf2ae5093fb67258497dae1b67b960c93bb09906fb0771c02cb4ac24be4349351a7a0e4b5ba57afbee451dd2bda6b2c9b49cbedf086ec86a5a708473340253e2d5af1a85c26776e707111ce7a490f52a8c0ac210b5c8643d9c67dd24fe43206d9df2c205799ad254e19b70046a3116ad790f7ca5692df21add2cdc25ab8d54aaf))))))
(br 170
(pk 0 0 0x0)
(br 102
(br 98
(br 84
(br 152
(pk 7 23 0x1951e7d93e758763d84be650beea085adf49cc5ebfd7b2bc0f1ddfd3adf61fdfeae4575efaed482964145931973a7ded19dc926fbc719d75ea323ae13e24c9f7de11eafa4e458f22753e7192cb59dbb4e58e865da4e1fddacea8ceb2bc9)
(pk 9 27 0x2be56f253e7388b5d04ebddbef3768dc4137d6b7496751e109951e7d2cebd04c86926576b1c923d8f6d99c7aeaa5ccaf5ac8c3d938e075d6a1ecd7936e9119dc1a49ef65784656dfac1cd75399d8eb57fa8dbeff517dba5e7d6b62fbd1495e222f84c09eb9f5da9268c657f3cb9854b17219fdee243496b9e9c6054b991c5a3ded47aa7f6532fd4c1d258bdd60dd2d4600bd61471d4eb98099e8f77dcbb56d94c84ebe9d8bf0c0ca4fdf7222b60997c83fd846b98b4af143258ab992d260576874af5ed7ce6e84c2567f4ec10d196f056a1c7ba27de94629bd91d27e82d7a737d493f5946573d23a5cd7d48672c2985958be0e04a4b17805269d90eb9b285baba765bdb1bd73638e609af692fae2914fa53c445ee4e2b2520adf035e13f31af4bd231e2b4f71657d6098a7db23837657a2f3eb718c9ef7d85a436140e7befa9023bc65eeda2930a3d8332566df595cbeaaf69e78c9f50f184c7a098c4b55ccaf1ba536bfe33bfce6549a8cf541454a98b7159566ceb1ea2ee9ca13826157faf96d46098a7bd7f9ca3f0f08314ec7d2321d23e101cc3d79c6f92b1d6a5b9196eda10b7c1a92c7008c8789f3730d192505f64c650759d3d51bfc64eb7d5f30e1b7ea5deb95c7f))
(br 88
(pk 8 26 0xbd2e4452e67c95d7a461751253325008d27478f553f9ef755276f888c323bb655a8e51eae7f23812d9c962fa53d2735fed2b6fbe57cfa2c6139d7a464a6b506a4e721fa8a5022058e09aa62f3adf63b0b1c30b138fdfa3db2bebae6938549af2231736fe96c59d14b75bf57680468f4bd27250ece354c6539b08163af8302464608b5fe9029df5e30fdbb0ab291673611489dd42bb7fb28bc2bf251029dda802302a284cfbbe3afb42ef92d)
(br 76
(br 204
(pk 9 35 0x8a48c1bfd302773390cbe9d97b1dc284e83bdc64fa073ded96cc28eae7d6f963a580e8ce104cae4749a0e84fe623bcf5cb6bac6724eb6a2eb88eaeff2093e15408965e205f21bb39170bfc5e4b9cd862670750de6dd49b7ea9d202f5eb5276be75014bc40d083108e1467dc67d72f7fe7fbacae3f904bb25a0565f2926e93c42af1bfd85e93392500835f4878550749c371fc3b30c78468e6c5fa9077fa8077813cea6b530afe0560722b59563b7ead89f58474f330fd4720ec2b2b6be09ffa618a23828eb6e4379b1d02493af89f749395fee1b876010e9d45e8f6bb756dee130dfaf5ea122dd06586ed65fe616e89fa70849e13e24e1f9371f5021993ad42a617d3ec8b7eab549dba588c246a6110686e4f1d1f784bc111941c03d730edba93abd92830384a2446e40b74beeb027e4abd66df43ac73adee09abbd)
(pk 9 28 0x204f3450b11bd2813101d530ce157c54c3fa3df45ffcef31ebac4fe11d63d05157b392bb7ebe4ac716284e5dab865533acc26eb62f04f745d8ed9d29f5a89fd8529e754ec6eb62c4322f05e9f954c7aeb04c14ff27beb3cd5cd2c49e1067310f64b074e1fa61373aee8bff22f9112feb6bb3aa99d766c18a4f0b7ea27f25855531ebaf29a7363eadb39ba5e33e3bcc4fea995e8a9d926aefe724d14261fca987f192d8646ef32043f8bf0a166c7d7eb7ea9d2ebd6a290a97c0bb52713c0a22b74a826f51e450fe5b61572f8dd3b75833f249831faebd8ef4955719c2649888c833f58efdc3d0811dddbefe94fa7627de6a9a567dc251bdc42c79330fc8bc76c98bced7dc296029f81937252ecaf0fe57329e17c8c45e7b39b2ec57e11930a19fe726a77145dbd17bac17a4e179f48ede99d7ce4b1f4c120c99d64445077ebb4b5822f111bc993c7759fac3acf4cea98b10c8bd26824497af07))
(pk 9 31 0x7b49c4461928e4f26618ed1403b743b1786504ae7a339883b15bd241f0a84e782315e928c01d649eb506b8d66c038e86e79cc4b1fa15c671d9c60707662c328bfa404649b0c55ae2ec0e73a046bfbfeb04fc984c2f25bac79d861896dfd43bf7008d074ece4a057689f1948dba0756c19f30fd5d79f487f7689fd3bf7179ce183bdf0bd3ea80df76fd9b38c825f178762c4a2eb0b117c272b853e191088af2c3799cfab2624aa782c78a4d0701c43ae76b390231d5c317a7b9eee536d94e5e3e9339840b6cc2af0231847464f54076e69d24e971be56b8516a3ac2c8c30abc9984c7fcf34995c760c877f59f5eb9ae57409ba538467492773863f5fb9f3841740927ebd6bbff4a41af3553390b9022c4a45f7aaa992c8193bfc2b28989eeeb38c7abee75a3c5eff0adbe67c31f5420995dae2f5fc023290ec1dfaa830ab0d1ea992c5cd9029181f7ea65))))
(br 146
(pk 8 32 0xb171bde6b47acdb0a055eeda0826b521b1c7347b0a4bdfee7d53d94c6783862fb15c4be1b11df7614be6b41cb654e76178a0293e7738d52320cf98ce0c7e94213712961112f9786e49fdd2c27613293e979f576ce79b9c4594ca78ec29edc55729c5f5098b2994f3253d53894a8855e812c22ff775994f700e25c9e10ec57f78b6e13142712d267b763d1095f070633b01c1a57639ea6884ea1d5b17aa426450514f1407289160ad7aa4ea0511534dfde5d97dec3d0388aec429d8bc548a10db496395d264b02bddef758fb7b5b2c4ee5a17d070648b7b653ecbc26ff1c62a162162da5e19931c9eac9100a5eb6937bb9e2c3d5f5ec3bcf)
(br 100
(pk 7 33 0x16defbb4f0924afb4ec7a6e82e72bb5cb5bd8e7098e7a986e5e3d17bedaebdaf9a7ad64c1d41758b5fe47598aa0e38a8d86d72040afb150e881672d6f6702ff47acb954fedd0e979b3020afd63d3391)
(br 152
(pk 7 29 0x2fb9c738f6e2b68556aebdd47bdb6653d9e931eb3bdc5a10d9ef6c233d3979a11edb9f5c9c5dc2fb9cef8e33c517c7bf55e2693484bb7213ef3bad5c75c4d5d90c9f51927c5ef571cf3b)
(br 96
(pk 6 19 0x6204cf70d2730d3b038c5ce5730ef62a718af7874a69dc3bde7e8a3fb07107fa2f3f4c586ca61fd14f553b31ef8614978655353c258bd86cf15057d535a0ed7397586efd312d)
(br 158
(pk 7 23 0xde84af209c608978652d41372bfbcaf5b3ebf7fa7596c54a1725af139fde2f339ac1a11d75e56ec70bc26a72bad86e928657b4f07bff239f639c2b6a9a54868f7fa4d19ae0ec15af2b8356cafa103dc95185fef058f1f10edb6888bcd6a78a99e76f17bcd60990cae41d9c09eb8e7a324c542c6d8cb1e2fa9b3)
(br 88
(pk 4 12 0xa14fabff5cd61971769c657338bef464b39b)
(br 76
(pk 5 11 0x53864627be4fdcbdcd19ddd668a2a8380bf53b)
(pk 9 29 0x2f9c02b2113cfeb067ab3592af9d4222bb335e835148dbe3daa7f0af92e056d1ea1856a75a8a3bf51fd74f11149764a90d1b9c15fc647b338fb8bdda9ceb6b7c45420d3fa8f1ee65a8891de711cfeabd94306229afa4e22f49fad647d29ff3f9c0e1bb88bce70bd7c5f1930fbdb5c71b6ae186f046e304df5b0864628a0b674a7f066761c5c8bd4e0fe05373094857897191de91586a7427768a48e1fd9c09c985e475b52794c7a0523db29aa4450425a7bd73db0dcd7ae71573954215baf5b5a7a291d0442fac3f89eff111951805f17a7e753889842661fbc073fd5ae12be3d186f4a7b9df58887ae7dea345092f1d74ec82e37687f2bbac27946177bb317c622e6d09d3b3d93801fdd86a9b8cf7f7b89eeeb188b1359eebeca661b285309d78c046129fb9e8f4bdf6d73395d3b1da390a4058eff238dd8627dee12bb5cc2ce5adeecc957bd869db8efd4c261650ca4c8e328fe61ed79b29cb98d75f0062af6d625587eebdab175e574ec7ea7ba77277f4faa1e987c4e759949c661ece39dd633b28cef761966c37a71571c6cc6427f7d259adafe11eff54be5733dd9270eacceb18996f67b9c6bd99dae5732fd83267396b1e97cae47ca60f67dfbd26bda8c0f2315)))))))))
(br 142
(pk 7 23 0x3688773ef52b2994f45b1d248e5f3e99c5dda3714b1db172b719ef6652facd246dc558baf7b81b8b33be91cb67be189d61ea57bc8ef8d526d0825ee761f294fc465838671529ec741dbafb667d177a0a46d5cf7b88ca36fb38d07d717cced68f)
(pk 9 30 0x2599d14aed726cbe2227542c251d9b3c05d2e8c0d292f89d6b96626db4113a6700be68c29b7f3cd3e56360bd91159c974a149a91c39127a767992db3e924fbebb22e84be45fc8d883bddbef92fafe36ebfd517f08cf831b1aaa4aeb68f27b3f3a846f8dd38dc1d25e91b0b8cba597e8e7e5007a7c3c1d9ef864754aecda02917434a5fc362f8a71b8b29cd60d42471503681c838b1b5285587b9507296ec27aedce01ea5f1b7c2ec23f029b6bc6df1b50aa48e838db66017e5ade8963392349c6def682ea9b0f50acd6e6b48d9fef1476677beb2fe171f39dfbf51aa1dee79c1af7a9d421fb3ca928a39a79f68d853bca343db7d659ca8a2b3479d2615463b28c261ef51d9b915e1bfbc132db6346bc69654a3897ee23bd0f491e9c7283728bcae446fe949d4f16679be8e522a15ea709613a315fde91bb4bf267a498841a4ea2c9d3be6559804e8c4edb3fa853cf1b0c26b21855bf9f4a3de955d076390e5e2dabc597f61e5fe942e6b53b3a83b0bd22d7c8354b2fcf1)))))))
(br 113
(br 135
(br 133
(pk 8 37 0xfa0c23dfe36cc6fbbf4997c241a510ac322d5ee23be59fc864c3f47ded5b4b07c140881ca50761329eed10db0945073297cb1f32ac562f9c44ead35a80ff2ba17466c9044bb72e0949dfb78334a3df7d0e41bf0d94f288565d7da4cdffa8134f8de3e5d0d83e63109d6d864efbb174338e3ea5e59f40ffb8dcd6a71ccd3fe8efb28f1b7897cb74ab73e43e53e5f01d790ab788776a046278dd669682b749ac8da3353b1d0da61292750bb61f0ad6bc7341d537b86c3b6752a758156a6b65835765d2df99d4c612a1dba12a731e4df6fa195b9a83abf10dbc6fed24a9749a3df716064e40212c2de22778dda6e531a3df6d3c6aa505e18962cd2df2a9a0e872f8da1233617db0fb5a205acc1abb41fd3b62c3dbcd6a225e2e82cde13)
(br 103
(pk 8 37 0x378be256c13e637a1e59ee81b2e06f6985daaa091d881870822bc43f096e9d56e337c96e5c2c6f5d034ed5b551b538f8b7c4aa6afb4988368a5d64c67519aee0c92e8dd6e8f549aad4452a1ad986bc41fb8db7cbdd843a0169bb4aa6ffa612ca8fe9d55b96f4cd15d388ec1a71ed3bad44418edd19a7f2b2b5769ddbc972dc1d2853e61bddac2350b1f0d1b6e46c72711f55025fa095bcaa1b40a58836659a59f68c5e8f31a9dee5bbaf754e2366f3e449f5d56a0fa05e6222e17fb45e37db52a9dc46a8f7da4e2cb338a0c10225c8cdb460824882e16d33aadc13e60952c7c3912d68f0163e359720c97dafb2ce4cb60b1bbf0e4d56d2759b8804bf7112091f768bf2ce2ed2aa94456c6a8f7de1859b7895da5d0ec1a22cb19)
(br 175
(pk 8 25 0x28aea0849c83e7a82c325ddac824a2f98b388b9cb7e5dbbc6ffad11c7e8dddab7728da6f51848c6fa3e744e435baee558e92227d3d6e7e9157b576c23e25be9a8832f64d3dda0abf1464d7a465182e79584625eedf6ef20b0f130aaab108377cbd782bbc9f71c6520ddb78c636b71f78fc8bba2f47de2634113ceebfadd86b26f41a7b0b18df44dc137ba88bf9220f8bda28b29463f95daf2b719b02a5bb56596a38704f6de967af33bafe4b9a21b1aa1d0c32cb41c798c27afec24b109dd066f550550eba2aa547ade44f7fa4bbe9d6f95d9dcba0d9107fb40b2f2cb3f82c2563bb51edecb750d)
(pk 8 26 0x25f94c23565864bf11f7f661db0cbcdf86e5c77aabe42c8b5e596c31205be9d5bc3be3c3487bd32cde02d3bb048e6fc2e6f21e12a1cbaa57d63b4fa058460f8f55584a2b36198c521911e1dbd1d546723e163663dbc97ca3d3e00e1416f52b1c83965dfd17a1ed44140bb5f596350cadd3d81748e5558b1dd7aadf21edebbc424f65d302ed3b9bc6f61a958e3565beae969e77438bcef31aced5a6b7158de754b82f441be083582398ebd2f40a617f47ba7c2f8721e0dbb1bd3dbb56eb568c186fed68afc625da2f9504baf31569432a30947b1c6acb17a19663561b119c84a4d854a43659dc362f0c9171))))
(br 155
(br 166
(pk 5 16 0x5bbd1bc4aaa0eb33585df2cb04a7b7e5d3eeec369e809e6a21d94f3b)
(pk 9 33 0x4b9ac2872fa2de63514fa68272fec86b4e826d2dcc4e390d1b817f24da337975f637ced795db445fc1a9c41dfb0f53cd20dbc0eaeda27295639d8223b1629f5941e397fca277969aa20d8f78f6e9bd3b8be20441d638b06897372d7618e2c2e03d9076549a66ce3ca0da23870963a728f72afd84def3550c0c4f6e23dc8597e261790dc7508d06bda7ccabe7077eb1594e5fbea37c4e2f21b06754835ef38518d554ca89da21a44cb53e29e3edc7cc7890fac34c63a75034df94cfe0bb22cc7bcccfe6f7621e12b2831ab954efdbdb60aa7abfaa66a6f41115386f6e53ebb08954de75afea705a5847eb2eec86aee389c5e76e9d6bfb3a0d4b9b6c7aba3d09d143d48de7a5e4ec44c89cecd4038e89c864ef2c3b35adda602f1e3ca7bb13bcbfb26af91707089e39a9136ba92e8cb8b7114a0c02955dbecb6250ecba4bf332c481d89e12760b5de8913551785eb6df261760d4a8054e0ecb85cebee759473fb0b450653e18d771f645e657dadcdef40bd3c8b7105890350f1ea54aad1397d6a7e5096dbdeb54dc304964b3eeb77d945269a4d9ee4d0b5bafebf33f9ba591387090c5ca43d7c5f6c1dc34163ad7b4418de26f967))
(br 175
(br 111
(br 132
(pk 7 24 0xcb302c230950efa778868236368484435a221c18878e51059d5c5167c822df7121a46515fc7beca58245c9e5c510b0ef110d1b37c8683066ffd0bbd27374e65afc1734e51dd16cb2fe4e4ec6d571e06f1d96d15fa0df6621737ccb939102e9ccb82029ccd06c17f43105e76bf4b3537c16be2ad27098f18b0c424d8ae7964d814866a7705907f47b4e4b18dbc2e51bb)
(pk 9 33 0xc6fc37dd86f97529cc12188b7a4ea99d672f90fd06632e83409f7dc4b688ae949ca2a98b17ca46ceb3fc597c8ffaf58e1ebdedb962fc650f3d59d8ed28b7a58e57a5e12dbc86ed71519de5f45b2c327b560fea34ec3f4997c45c4da378b8233b3bcba36185f71fd47349da0cd432d062cbe3fbea5ce46a25438721b351954ab754df243458d5ee2f22ce57d495b815c65d537cb3a1b1790cdf2323d761b5f10e9dbefb0358de8e34d9c5f6df54a7605bf294e346715d16206dc7ec123dbc86bf4b0970d37aa625e3c6aa7ab7ab726cbeca69afbc309741a32197d6e177abf53a7661a8cbe0554f949ec9b4d1fcfbda160917fea09caf5516b76382c249ed854ab0c4e9560d85b0f18c4bd20be979f77353cb8e57ade65a6c4afd4b1049d25a18977a3525a9c0a4406bece5f4c0a4af204e47c8c3637af815daf465bf2193d85c7f0ef45aac16f54e116f1eb024f7467d4382cbb3bd1))
(br 107
(br 130
(pk 8 25 0x16d319d5040a1ec86c2d88e8bf506aacf3a0b94de378362c83290749b6310ebf518d4bbebfb922d4a82dd029757f37a4afccd9be0dc28faf2c70cdf98798da943ece97c42bc8c6e5a783652ab61419da5f6f2e868228f1b4bf1624f71d5c85891858866f028fdfbd113633bb0c1a511497416435f7f1bbcd8563cd10f05aa513094caa53943a6fd37c163918c2efc0b9d24398944732776817ca5fae913c70882c35854b22619fde8c78ebc88432ab49974243416928725affeedf4d35)
(br 132
(pk 8 21 0x1810681b86370951b7e2c1f17213df8cdaf2c747887b7c47c58fe8218c7f9725c48245d840a86cde2bbf22fe5e9960fb919b04e38ef7a77559a8a51f9a558e055cc6ddae52adbd8e774b0e51ecb4d8b3784a9343b09041a9a3e4b5129cdeb329c3436c2bf72a0c6f4b10a3d973b1c86337e821a75f98c15b7c541abfa69671618d7e91b0f1b5ec794ec7ca64bb791e6f33632a8806bd8f5184b7929c7b057f49e105d27f23d7cfd0b)
(pk 9 34 0x82240adcaf24112c5815da4b9238b1fc8b14cba5161fafe0ad58a5d8d8e3548cf3b970f106ce683f83fc1ab23e760cb3b614bb94b2ad7419091ca586d79095dc07f7a0fc59dc8b511d22c4a93090cb4f34f9d92e75b1c254ed533903dbd64b1e0c98c44e547f45d49c1a75978badf4b176fdbc59a5d16bf3ad269d9eee419ed6f035ea95962f479275f97eba967782e2537e50e3eaa6c30fe1bc7518353a5be9a0576a092c4b1543bdcbe7022749ec631bdf2ac843f5fcab8303f7e29967263683fc74ec7c952e68f70c9d2de2cd2cdea2410dc58861f0d28d1e5f918f79323f0d7fa728c637a5f69a6a736f7fae42ea58977f588f5232f94f1ba8d851c8aafec3a51e978fea39616c46a8713a0bc97ba945e297d61f28a372bbc4ee9e30e9ea2be73cebf97ec669ede5fc597f3b2774e5fcd97087b37aad8b3ad31b8b12ea59a6b364464d7b62a93976fd0a612f70a69c4ea942e177ebd1eaf9db94c7d292f978e6fc938bf90b)))
(pk 9 26 0x95975e4f7b71d6e0444e54f3addc8e070beb2548790aaa4865f1869131fc3ce6f49d7f49610d0feba0535186e88ba0ae279621ff232d2a1f49df443132e9c083ff251417d853e5089fb884861afb410a636b448396c224f7170495556171f3884de830d90efc9383aa3109a2c6ef2267c082a66cb33e722d74365fbce44d0f0b8721ade3aa9d3787fa7c5b42eef2fab18bcde3f814b38cf4649d136369f2cfe9554eef37858f90d7d390270dafd1ecfe0b095f07f25448843ad998c2c951bf360f99df5f68f79b411adcbffac2e63831b9d7848778f875250b9cb827cbe8b08c8782f1306c4b86ace16d11f7dadb061bb45cacb613aa970c4e52fe6c2fc9e6f651f0dfee427b948cbf4635f1de5ed3e172276899df7063f81651a3df5caa65f1bb2d8476704124badf45d797c7f4180e21b68a4c6c231abe83edec31462b1334574832f0b82989afd748d91361868971b10fb6fc842bf7d6637da4bcda5d7485c5e1fab1278b0d90f0bd992eebc628349c6e8f615847b896155aa61b0de2693db8379fdf5a4aa91df)))
(br 195
(pk 6 30 0x7a3aa75282da29744d8e409252ce326b93aa1c2508978be9b598d608a46ea30f9074cce554a8560d)
(br 130
(pk 7 20 0xf9bda7eda00b18d766a32f8eaed40891c6fafb0b2e8821636729b83eed5e46e5d5af125464971d877a0a2c7cc63bde734ed40bf78897e0d88fbecc97149061689a4f76598298f98d2771117bfcd8f7d9876b50fb784437d7c912e0d715a9742af3946e566c387be51)
(br 111
(pk 9 34 0x2ef9744d18b559bf277100fa2fb35847de1fa0d864b8a4f8647ae94af701c765f0b8be923618dde82123c6e21635a8a9dea4d0e7723f1d3419e3cec9a898839744c2eac77c9bcabb289dd8e49cefe802689a26386b5e1b35b8a090f059450e9d9dd265f12feb1d34fa9bed044c392e52882c54f0dd54ef481009f735c4bec74ef4cbf459f6013e8db956bbe24b987259ddc41f59d945269b96438fbbebf69f48c0a51439d56e9ad36380d1825d074507b1394ef5a9441ac6f54e4b25c8a4e9db8a685cbc2da8224ea94f4a87f2e847ed6a309c874c932551876ecf703f9722c272d592588ed70cc2a25585bd1ea55f52305944036e08a4bd1b4ec81539dc604fa669625e39469ec9df16f3ea26010fe6f714931c744a06c83858eb76f4d0cb047f7c834bf8b19)
(br 70
(pk 4 9 0x16fa8b75e190bbed6a82116f)
(br 102
(pk 8 21 0xb5e2cd076d6743a291b9ee971b0bc764119308581fc9e2153aed88d9d5586c66cf382f0c67b701cc4edbef12371d42c2fbb04b9556b5ec237c98c528b79bb30dc90bd86190d97f88f7c186c163e22644377cbbb5078f969e08fe3e04447a7c1fe5ca7c4671f360afbd248247364b8e905c4c6c463c6f383fde4ebed4a70d07d6d61dd946bb0f19787c2cb35da8e0cdd76bdd1ec35ba8c363767df01)
(pk 9 25 0x18c8b22111b1cbc4eabbc1ac2c3626711f12a1a2b0c85d6abf7da081641fb97d1e3ab2eb6902123ac4c3635a27f440a5c372a4ba264444c4c58c4b683fb970c3db1bbda78a5a6339df065b4cd8ea9e318cdcba418d84f79c1cb1d3a13a16193ce391239688c4254e93cd141a26eac125cfba24919e56da5d23f675e01c6d4e87444c675974620d88e19571619090fa8c5c82637d18f116d3abbc452e0dfd813a161b344398911732588e083f2a1a8c99c61310736b2261bf7725d0b8ff7e7bc13ac6efe5bf0d854be0487c92494b0df25fb3849269d2fa8c2c77912fe2c32a7b32cce2c61b06c5ff506bc1b22be70b18b1887c3453a3e290bbeaecd3f676a0cb7ee433b0867b6e88f9472ad3e4b97906525f1209e23716d121a53856265d105c87b01c52b72fa0d4e8f0edf297688d8a7472124f8237479278906d449633169f17bce3440e3947f31712ead527fa19d138b41a5d4e290e8bc6efa5d0dd983f848d7662f7d458b9660fe363213cc6419d745c4f3acc2f8631987b44d1bb7bcedc4704fa6e497d1d1d5f58247d9c44ddf864798c298be8f7d72c31df07c4a331d38ef1791f861b5398c63d1950b01df)))))))))
(br 130
(pk 0 0 0x0)
(br 84
(pk 0 0 0x0)
(br 110
(br 103
(br 105
(pk 8 25 0x1ca16b7c576ad42b492dad65b474ce678a8ef408811288edf2e5aadffd5c6efac27beb0fe4726c59e527363aa541094fad6f14f313d569cd93a39cf3af4e6d363297b4e5f5c571c967ea4a0855a6c21f769f55e5c961655be35ab4d6e7e7528bd04965bfd222c9de4d88e2b39975b4ed278f192f06226b8a9f9c9669e815e3870faf9553d74952b2dda1f7d37b4d8506be02c47e902ed3507d038592a412d228a53eb7699cace6fd725ab1658e68376b08d62602e261e9238572ecf0a9072d0b70ced3719cdefb8441cb979fec2be44f2c7fc4d2c70244373b5bd96224b01c9e33e5cd6f63eb0a3c1724be72129365925d402059ab4c5e7d4b3948b0cfa4ac18aaf)
(br 98
(pk 7 26 0x2c8c965cfa4e95f648e8714baf6983fafaef3c97671107f08b3dd2339e319f2e6a33e5cb4b31320c529617feb169888eed17beaf6bb612b95e975a8f1ff9f5834ef1e90adfe4b5d3c48993c0ecc28f2e937f92e3f976be899c08017a599f5611bb44f5a9681fd6dd727b5ec072bdc4dc12cac1ed2e64a4a6702b559cf1779e618a54fffe148fe702232a076f7eb6f2e90fc966713c52ff0b)
(br 154
(pk 7 25 0x79875bfd5c4c952ae5e8f4dece595b51c7e9cfb28a4cf47a554622398a708dea788ace8f2cd1b3d52cf8e6750ee531eacdd28261cc2cfed088f4dcce5f2e3107b72bfdc57cc237c900a4cbe2f41b735b99d9f7f96987892f5f596bb708c1947d2ade0b25e3d0e2d18bec39976719c8826dcd72f5282dd7ffbd86b0e88b933bec5a05d90edfecfa1c25265f179a83ec2af)
(pk 9 32 0x1a61e31fea4f7a6bded7ce9501d7613dbd1e9e32583f1eddebbfce05bc03bf397b72dd23fabbdc43bdea9d1b94fb3ea300adcbe355ece05964b76dfc9765abc33dec2778e104852d3c2b0f3962d376db4256f439ae1a027ff2ec7f0a6d4ef1af6dbf97f61e214c187dcac25008b6dbb134d5e5e12cdc55b5b4c6e1287f7d92d2687b68b56bf591d14ae04a1d95c43bcdf02d64f715a8a5762d02461b693de84a1e38a7287713aad5766183825ede6d563c6ba49b51baf0ada78a46e956e6c27c564a67ee63080b3afe7289e2d2043b76b08f381dbc79d4f9730af90e41cbfd64bada1d148c42520eb8cade53d763f840c3a592504d47c5f0f3bd72fb67d0e4d95eca3beed588c48137bb5464b7d60974f5b93d92f7b0fd9625c75d79bd46312f8b41d2fbeb16902873f392d13bbd70bc1ba6c247b6a0ec9243d338be5caf43baa2797fff6b97d13590b2092e79c2aebd764713d6edcc9631698b4f545a1d84ade37a5c7c6f5f1a9af0e3d4abec66d0272df92a4b698f75e260684a55f587c66cdc0fef38523f0c6c9af0ed3168c2372670d1d09e1dbd8922f7dbd0960eda1eb5ff86f5f8a5791))))
(br 97
(pk 9 29 0xdb0708adc39223a5776d20f7ce4317628b6bdc232ef4cc3754376e6b766bd0ec3455ab883684e21abd0c6f4bf862d5aadeac619114c89beb7839b772cbbe8d45a5d4925f0de85371224300ec387388f1da8cea11ab2df4961a754d301ac5f250836bd0fe6bfd37b958464ad8666dc4880472ea8d4963dd3e35c8a19784b2213f95dc17a855694fe6f61bd1f88fda3ef0e0c3eedaed2f20f0ccb5f975136720c348300bb9962f128c37a7daedc9dc1a632235cd77a6725b94884a4d86f36b683429d0a542612c266f5b8d4cb673d01d2e2d1b25dcaa941c4f4a82c78d762d37a856eae7692c6e6d2fe92ad3d715eb12a5a6311b834c60be214b787f06dc9f4dee55f35e94222d34f5cbc773782c6f57120d8af26131de281a6be9b3cde69abb08bdf5ca0576d0844ef0be0fecfb769a88fd75be1dec931746d2a927a6172220b698cb8a727a13249b893f4d40ffe89409873150ecf1b49fd8ef4a04cf443925e7695c495c74d2c713952ff6f5142fa92eb3e872fa9526129bc0386af)
(br 145
(pk 7 37 0x25c2a0eebafea5724f6f59f76a0afcbb9e17388590c9b2389e3da14517488fa41d26c62ba369308969645ea1870352a6e0edb99e6f72a85047e2ec187599efa5e72f5529350856b6e99c446d401c6de61ec169309528a52e16b7b3dca246295fde847e9796d7550e17d0bb46eb5bb30905072f34f5c6e72b6a1f2c0b4b10636b55dadaae35)
(br 89
(pk 7 20 0x79c29ae913c1678161a85f5dd9230bbf8c1b422d0bf3c367d689be304d775d2542055d2cb06bb4f50f776d1ae5d17cba95850e3576e1817d72b82c3609bb453b25082f94411d0085376b94af6a06bbafe830acaf)
(br 163
(br 111
(pk 8 27 0x1b63562b572bce113f3849ac961713a47319cb97891e1d3592ce587bd5728688e7abf13cbeb5178885c3742390d848364ca1bb284b4974abaf29e03bed421b4989e3161e222d5d8f5770c61ee58647ae8fad7cbd7e1b42e972e9110f1d035f6cf391b1fc0fe8779b97d5bb3e4d849d6a37dcbaecabc31b45a5f1791f3c36236d2850e4b7d59b498c56a18912f8da096acea926362d2ec4c839765fb8db5ca0404abee45a4b1c89498be81048c47f2ecbc4413130be8fbbfa17eee8cbb470b86dbc0752655deab16a9d3286c2e475a99e1fc8ff592f13204966f2411d09245313c255bb4c1377)
(pk 9 34 0x1ca4addbe8dbcaf4a1470377322970b8facef05bd23e78166f1eb19e91bc1b6ecde44cefa172f0088fb2547f2bedea4a058dfcae0437360d89aa51eca683be317902cb18bd278f8d8c8e02239c513a109816f31791cde3d22c3f0c0b0be118f4b45b5f5e98db98da82b5e8ae2977d6105e9167b73619c41b2ed3e54bb09817f6019181fdc4de44bb634faa2b4f3bd6bce326011b00413435ebb06da827dc54233e1a1c3e2f67ad42ed3c34077d6494024704d74034defb61a5d2a8a92446fb6b3c0bbe77a4823a1498040d5d5adfc2faa09bd2a439748dea8da872f9773ccf4769e2e8b86c97bfa4dd506343d08346f559131fc168729e175fd6a975af34c96ba25868f9241f7b6d0f5cc7910cebb8672fd60680813756b1246bfb0f5f9ded3cc6068c47f08e7f18c9e17618b56a07e2609ddb08ceaada07eed020bd08059e298950d2fe16829279c452f868e826fb5d89e14c5a6f5ab4ef645711e34fa94f87db9b79b0a640b4ceaad44f04df59bd2ebd8b5dc33c63e5972eab10a61b498f45f896dd325dbc8e717733ed45afb01df589ebb15827c8a46bf902b524a754298056d04cdf6e5fc15f157))
(pk 8 27 0x8344cd643dd48153a1ab5e1d21af61f25adc06bd44c831f25d5e408f5bc834b15e29adefe21e4bfc08c09ef103f86da81ac37e05b990d6e4b5a84b2f65a26975bdeec823863d2f20486594b52fd855b5bd6147be90229528bc5a475b89ebf8247a3e0576b2cc6fa2f43a5cfa6367c1902c3089aa96ed6a5792eda1f6ca8f653238a5061d1b90f79b5d2f596875a87c6b048f0f47c36fb4793da1c89a58dc1a0176a5eed9e79a04868ab52bf4c0d05b732398c964944f25d5efb37b956eb5411581ad32263e6e7c4c61d0a618f88ace36d2bd5c57bbc9))))))
(br 106
(pk 8 31 0x6f88e1c98e5e48e48a9dc4be6f8dbd67c861dec39767b886c5eaf06cda378957b1c64e9986934a2965d5d4212ff5c4d668f68c135f953136ac65bbdcc3a51339536dcdbcdb8b0c77e7987a79763f394342e54994cfc335e1e396858c275dca3719a72a6efcb8bccf55af8f46cfb262ecc63d2a3114a94403fdab0ba4d25135f389ef8dbdc86b318752e27c24f6fcdbae17fc8d72ba4fd61528346d43b7d7e3576a58a22b9c8d99e861211d330dfaf2b767dda4d9c57d5318d234beb9ad0ef9259c6691c6b2b)
(br 104
(pk 8 31 0x27b7e26a953aaeda13e5c53e4e5b4d4bee4861da852b1debae2f425204134d498d612358fe78106ccbe513c9b23f9a4cbe72b1981712275235b7874e54092f9e7a3bcc6217de7f2aa4e52780e063cb9ea975f7ce2c431c3d565f0b87e10f278b690f89b794f17cf54a5885d36ece5702678c4bfbe3d5490f48df61fc97a1559f9c4aa4a6b2c86a98e97df29be4e3965d74b8aa7f5e3008c2eab18a844f37e26dce0e37e68e544edb9fea9be369372204d6ba0d8496eb876cd3d89d9e099c66b1a8c9046add14bae1bcf4ad2cc227853570e535f595ef7168d5972edd02b0826b776b4c2577)
(pk 9 38 0x4bd7509d6c31bf9ea731b4df5ee6b83b921af472299aebe17d7656934d37c9e6172ccb057692e9b8431e15733c5f25b3d3ea3990d6e5d02a0c6add61bb5841b34260f7df3597cc6ab48c89441b95a846786cbfbe754bbf36e57cec460100e1fd863123a8cbe678edbe2d53a87949ec9217cad88c9edca72a75087b00aaf085e86e2f40bd25ea8d2b00a54eeed69e83df5adb8448e5f5d49d7b0941d1792ecf0ea3d2e67b2e28fd4e6cbb5f6fb29c0a467e733f0ca7586243281e4e1957ecd8df9749cc48f0897b4cbba74a2a3f8d26e489d4cdf7716b9e3639171e8bcb41b39fac2f5dd70eb0fe015a90da627b8b3ca3038270d39b0db0f0b8b75d260faf4b0c2f9af4a7f3aa89af19c0a4dc825862f4add6918b52783a0d530297c8ef776b0cd2d45a8de1193ece55e0c9dad3dff90827a1db89dc41bbcf16eb974138647977c9aebe930db758432f77684c3b9e7189d6125dd09a734867bae09936ea495eed614089b04bc9cb7df232cad25479e8f0b85f9f3acaf04c932624fe902df7fa85fdac2f74b1dcf3a4b5d7663576f)))))))))))))),
(br 142
(br 161
(br 121
(pk 9 36 0x1e4acfe04f7919b3941ca7873a70e61ad548aae31ce7413c5dac6f570e6df98f56acaa94c1bb7b28b6de44616f5b8fe22d1bd6db22901d760dad85916d4497a3f154498416662ab5422d20d82be228c6f84244f0b1cb3cc7656e1aa5eede112ad86576f61ea91be7f025438ed98092d2f18ae153b0ce50e93c78aa16b7ae96dc66109ceaecc2b2c1cd813adc9b7b9c6ad0ed2aa9055eec32383b46a90ecd8d6acc9bb6615530e74ef5a9855d5d96e6f77439c81c7f3b3fb3b56575bb3e21549ca9424babb43b58a40c575b0859687c22901d766967249c6d9aa22b73b96ec95b4a7a01479a4273c13da600e8ece83b2709526e7be1984abb64416de5e333ae86e2e4d9ca1c5b6f013e1338d9f1949874a61113636d868779816ba1726d4ab5398f0a5aa0d6de735a67cf3cc71a3c3fc2ad54876496b07ece296785c0bc33550e1ed6aa56905ade67137b)
(br 133
(pk 8 29 0x15aaaa119b41b4466bfb943a431cf4e0eb2ef0ab6c954b36d23aac5259f30cdb1addce075ceae24f5a3b1cae72e84afe1dab4134eab2be8db6183bae0cd5e297f144744bf279de2955915ac2a4589c02c3089a4022113d2f7f2fe4791d708c196dce59511ae15bb5b5620ab9df1aac5abfc9c72128e0d17e631962a5c2b769523bd5618050e69b9d6ef8c5b34478976b0be367f25cb56e8706b0d64e73315c1d118aab59529576c66c30ed74bfe223dd7db61e65674126b8a3afcce5bf0a91da21a70e58d61a16bde4e0ef6adc12ae4ab475d52c36f1750ebb65b3a37e1b0b298de92b5c6c0a9ceddab4a7a4f16fcae431a77e15d77697f6c4f04b9c4dc2de8716aa8186939b6bf0ad6a3349d34255255358b4616969b8bb744ba8ad782cf)
(br 163
(pk 7 26 0x9ba6279aa0bbf3bb62e24d7b11876495854a91d2e02daa823a3925c02775fcc6728e62eb1d9679fa4ada9bf48c5282951042daa59c2b58f48f5d16b2d56f3d13461c72cb171746cad5f996add33b9977695714b8273d56176882dbcb643bce2d0db2cc67562ccf32dbd1e35e884a0b49a69749d9e5d1689ea52b42d161755)
(br 175
(br 88
(pk 3 5 0x3ce9da4e51ebf)
(br 118
(pk 7 21 0xa7738142b1bda22e9aa5ad1d6ce6c65c1622328e9a2ca7a3c539a71fe796123472c132f0e61953f3f71481d7583a771159fe7799ce26cf347d7371a6a5cdee122f1935bc52d1fe7311d68f6719e1c591d37a2d6e11e687bdc1)
(pk 9 31 0x14e9fcf4e3ce6c1095db4c0a678b7229c6edd7919eb4ad5522e5c154ce7d2a71b73e126aac8916177722ca4c2f4512a927ab4588bdde68f7a96ec2de15504bc654fb9c62aa2c532ecb528625523b900755631b1f7798ec444199b8241579ae72b4aee22e1d1370b38f5593a8cd88adde9bd4f7e39bd8c2c262cb38db11d69af074e2315729984552a057aa1b23ab66b0dbc52015561c9a7d3c4d3939aa77590ad6f26d4a872a9c62965a5e68ed7623d4e612278f72a2aa5da45ad5b8148fbf85cdf98aa3b1863f2c1598e9c0e09617204c9d4f9a4df54fa43b7e0613625ce3d564da55a644662ba42af543d9d62d1546d270ec0ca7b0d4a8b30c385d741cf64aee2bd8b4243b41f314923174b80d5a01d4eb2d3d25070e88739e4a27b3e8a1d41c24bc3b3faf2bd8e7d15b88906c876a9378cabf415af3d4589f548766aaa68a755e56e53d7b118f61855ada51c6cfe53caebd88a9d0e1da083452c337af2b7f70b)))
(pk 9 37 0x12f4fa2152a8f705403cd6c4bb84bb8f136f596bdbccad1d94f5dc289cc3fce95549952e47be9bb00929b59364f7e53b489e396ec88d30e0634868c3a23a612d30869b681954cc9a5534ab8332ba0da77622938c4ba555f8b833b85235bdfaf60114a5de615876cb16834660622362fd5789a2ce0934f2dc4ca08e6042a06f7b11b29b2c2e31aa807bf32e5d7734662ad38077b00e3c6bb692e3aa3c25fab4eb1986c2ab7538761d35bfa4fa5560d7165913cd5c22f5a2de344de9abf8f2fd554ee2f799ddc97cf26c595a68e10b176d2088d544946c830b6231e99a22ebd9f02d0c691d0531566a4ef30b88835de05e88f7739cb2e3c6b7985ca25db79358ec91f14f32d269578bd42afbbce2c036168b79afda2a9435f51698c3f5fdeae28a9a2b03473afdeef3318aad613bc5db345a8ae568acab8f36fbd89747acdd79e1d52ad30b2afbc69d95d925ed5a032f7ef39f0c1239d5c36552ec100d16d5)))))
(br 159
(br 121
(pk 8 27 0x1a63d1706f3c934937c39aa7148661e4df124c938a4371f724f747acfa31b29c377b0b02d74ad05b7946dd1ecddf30dae23f016631b6e9d6f737976c9ac0a46d3b48c3f2468e03d7bf75185926ba75816d6f30b8376454148d8e2a13681636278b59f267582ad62766da73dd75343dbcc2e66661b5b52ab141ac8362a550e633a741cbdb582a9da382abad36e9bde675a687bbb009f898946dd5d8a5b139359740c5193d779634fcc168714b75be1ed65a4f779b62ae62d54cba6b5685cd2cb5daf756539264763adcf5f514c60671b3a1d26d0ed887e720db2616cf2e85dba07)
(br 131
(pk 7 28 0x25c62ab7d56bb44227bdd2ad328db12f77656a1f9d4398dcefccb7b828e6d3bb4b8d25db2212ec9e10ffcbade065b4b8687e7bf0685f74b29737c596697012ce79661634d6df4d6065685cd26c903601eefd99b88729773343add7d48d4a148d85837f60398d6a1fa9c9a6675a2d96f355836b3d118ec9bcd1693a9a2060f)
(pk 9 36 0x12668e5916e509d2e177d674eb7b9ac36afc63cf4380e6b689bd167b883fa67638b64c936b0fcf747296fc7381c9b678639373b079ea830fc7d07fd84abfad33dbf6472cf9595a8ab30950e019725603fee8858e749965bea1958cd3b6886850d9ad6febbfc9d8ccb3a2d249beb5c0d56276e73e93fcc9dab486f3358177e47090952b068cd6a8ad77f9d653e88bdbada1067d0569f097697f0668d6fab5e1243639ea38c5f66f19b8835ceb69c5456613f5ad326c72cab30b6ea0b5c33c73d26c4e4bc8c627584a950e5d0cf447299a686c0ad343a27934580eab1a7cc2b66a942dce328fcde59a57c41eff2b4fa9b269ee0f715f90d0513a1ddaa59318cded14bb58127afaad4d078cd76bfcf0bd931d2e20b1a5c1ad8b938d69649b54a5ceb1db9449cd5502b36feff2cb7b3c43fbb72449867f56eff35b442515aec793460b16897516ae6fa6952a566f39d6d6e8141b7a1583c1a8a436b85383c433b0952b0a64345069de92ab02e5c3f0cda4f55b6dd6a6fc180f755fbfc930bf1176167189399efb3f9eab541bfd4ebf4bd99456d96031d)))
(br 163
(br 131
(pk 8 30 0x3fc6e27b7d6d16be9a4ceceacc3f378b77d1fa4e4d7f6ceff8df344f0e8de2e1f54a4dd5b491c5272bf68ef8df1e68b387e83a65faec6cdfbf9075699d04bed106eae5c16b485dbf64b39e52b457473ba1cd93b8e65cbadd0d9437f18c9e8a604429bef34557161ce7acd3504ad69674c3528a99e36675f9bc2cb3c4c39a52c2a3c254a03acdf4bfa6b7da267cb82a4fad38b2ac87e0333ddd272688befdf0187b0feec6185b7bcc6237b4974cf8b016be5d63a95f52ebb1b2960e34fcf2cc3348df762faeacd3516798d869adcf38db1ab3cf741e7dada6be36ea54fa5a27545a93acbfd161ec365d348c5e6ab2b6fd96d5)
(pk 9 29 0x2b4e506cbfacd868792c29c60f33a0b754a619acbf3b48c9b529bee36e6cfee513d526bad6ee7823a2070fccf0dce436c289f45dbacd0ed1970d5cebd4355f1bfa5231b43fcf8f08ada4df9860a9aae53566df5fa5cbab6d143f11ae0e49171c9ac1bcf34646bc635c3b3f87e358b8e6e3f47dad690b018a9df9c6d12ea1d051647be8ba62d50fdc59e48c237e365f80c9e68c90d55f9743f16baf3ba0ec2db9ac5d92d368a1c070b06f7439cf18c0c4516d143cb85ca17295a4d286fcbedf6eadcee27be3721672c1c3dbfa98ee6256b780ee79bd077c6c0354cbe1b3695abf038b45bdf97f352301df7e679e88445c7768b4d740db9fa088bc3fbc01f45233d51edd67b4d934c53c8f5b6545a0e3e759b24ad8b0a6c7eb7d5a1b195f70e438b97ec97e7335452abcb))
(br 164
(br 131
(br 106
(pk 7 29 0x1af0e9ce5bd292751b8e74d3f7db3e0f0fa99d8ea5768a915ea7f8fc6b456927e157193f6a8ceed49ce80ae9cfe84df356d84d47cfe24913dcfca9b4b3a296fd98078ad9085ef2e1987e9f92f356cb74f84c34d76a9c3f095426afbc934976b95061d7fb7ce310b087e12ac917defab66b7725d3f08e7be9bd65ef148b833b32cfeb1cd6ff5b33a9dc4efa2bf)
(pk 9 35 0x7dd11a254c2b5aa2e9afc3d9440c0e4a689d86573938929867f7619607a7343f1befe61332fda7be1f6d9fa74cceceaa484c24f30f882a27db5fb09adf5b99f4b7c52c728db69b733e97c614ca2c2fa15a68b577567787b3de9c5fe9d736063331f44ee1f8c5c48914bb9f8844f23a276106807341e6fafe5c7f8159fbee9945bd7f110ac1a1f89fe1e227a4e290ebed2ebf92094d15dbff4fde1eaf101e113c2b0685444315fbe81ea961a481d76296fa5defc28e59fe79f6b6faed49b23eefd2667188556d50b3c8ec349d85454d6a9a6e22e7f862de129aa751ba49a623a2b505d665cff595abe92cb46f1924cc68d389e939ac6697035bc0c32dd9be46111372f3401ed8ac03199aab6bb9f8b5171168a5cd7be454bb3c66a1619a7fe2134ed86ff4ce81cc64be89ab56157ffca8a79f6b7c58a462796c7b07b934d3edea84e44e4213c887e7fa688c935492ed330842d6f5b68fd0df6ece169))
(br 121
(br 64
(pk 6 22 0x95a99a74d9fc9b38db16146923a6a270539658a2553bc84369cdf55cc52cfb3a145bde8c2fd954429a932235733926df708456fab775d87b)
(pk 9 28 0xcf0b3ea7d4232b618533d7c6cf54b942b430da2b9558b0c2b069dc1b1531923a76e6168307ada681f3a4be8de130b5ae91f4d4cf54aa6b23bdd74aa653cda0aaa944ef5391ce30ecd615914d7d48d74e7891e113ef74e90d8542c67858b75359a6e98eb26f09862c993b0a9f9d74a4d533ec8d85329242f63c419a283c42e5562b53bd528329ccf7a16b69b760d87a0d111b3bd76f8c1b69908154e0f6e6b65267b0ceefb16a28a494d6e2234f8be985a6f409c251efd81706cf985c59dfe37be1dc886b0ed27885817769a2e4d02cb785c40bcf1b3bc939bd9e9b4e0d8b94e6f223db55dd9017c4d67129d9ee2a55af54856ebc4d97d8f2649c94accf770b0ee3629bb079c57756f30dc623fa0f44e71adc92acbec250162843260cce379a0d2a935907dde11277ac734e4a19c45d34e63d05b085c669a3f017c5aa1bddd869da4eab06b7d342ed222e1111ddc4c248d09f4d8ede2b19d2327548fbd35b3e95e3c33cd96d89c11b4feb365be1e71cfb1c22f566ce9c4443b25359b3af713ecb6f13a7e77c69387bfa11ceaa9d669b85eecb0f69398485a42d0d36fa770b3f260ddd9c4e6112903))
(br 176
(br 143
(pk 8 27 0x3a095a6faaa6737b9d4eb369f38ceed20544e92b76fb299de5f799bc9b7db695847ec334304b6a2fd554ac2bcc9b359e90cee1d7d37f11de28aae2774507bfc2a86f140a6b7fe9a276536159d4bbb466a526cb7be430e81e21fdb1c0c89dda6f7d3b85c9b10a9ce331becf4ce95bffde3bd906c26dd20d3b9f4a9cf466b2d30ebed76ed218db9d6607a5dc9fed510eed349ac6b3198541ec466b02701f6e3ec1f2e1bdf80fe27112926949b50915dc0db976a289fcee6b26fe9dad538c9bbeff015a7dc44f1ce86b71ce9b457d9bed89b2e19d4d4ad23ba6d90b)
(pk 9 35 0x2562fd64eb4bb2985d8e4d80e693bc45ce6fbd4ecdf1d1cff62caadbe4773868b434d9bb1a5bc5969d1b6ff4508adea774d2e0dd4e9c89fd4aaba6f552e03cd21ab9a27bf689a594c9b7f89ba7f455210e98c54c09d540a4338ccad8b299362e6d74ac911aed2ed1390e80ad36cb7f6cfb1cf40c34a76e7457f9564869beaddce1cff5365f219bce2cf6c43fb07fa2a561452228a160bf8ba697729361d68834f5f606a731a567da2b93b9c64d89d9f346485cce2ab9dffef22a56435da699da212a48d365fe6622a9d2f8156bdf445933b22ef813926dc9b3914ea48d80ff626e4c5fe779f3bc92867196f13859140c1d7d8fb4d89ff4866f38d6db205add8cd10d9cee2b6a84e30180ef40369017242f4bea5dc4e30faa13afef367d6bc09d2a934d5b9177c9b3306f6f2b1255334859bcf48641caf1c95b383c2a9a6d9c42cced5))
(br 117
(pk 4 13 0x13526a77dd9358ccdf671ba2e6035ab3ec7)
(pk 9 34 0xd23deef95852635934aad9f49ef8b7673cdf552cff8162a05d3a093738582f4e5555b3cdf6dff341b2f936d176b3a6b4bb3e7abf0300f4c7b6a04afa45878c42e55678dd9f63bb56b3b2763ea4e7627c1a6b3d5ef0b54c2a955299cdf9593bc73d26b7a5d52031eb4a2739c1e05fa4c2e68357f28bd42b69f1557fc48631379a5ce5fbd4b9dc1bbe8c4864737bd586776b26f9817a20866833734c61d029c948dd8616bf8c48e51739dde6bc61f9bcd2e27a970784b81ec81e2922ab135ce4d08b4a5ce5642a1d0dacda2437a834622e1485ce755afe1f8c43693afc07aaa6cec1195a6b944f0f6310acd6511465cde696e64775ebf9c5dcf576f355adafc2e1fe780788baf239bc42970fd7f72afc07db856a5219ad34ee161700f72858dc5a76c4e03c890c2b01e1a4755935bca259176880fb37a844f70c7bc7de71ff9233c1e970a9bc9ad69dadc177731e9c07efaad26bf34bcc3586c6d0bb443a4da4ceebf6fa9dc42deab6038a0ef348b46ebb616689183c69558a495738d72e5f37cd7a9e869bbc3598f5dc690d688173b277647a2e49dfc92df3e01e7ac9c72772b7f99cbf39f7c1be20333)))))
(br 165
(br 131
(pk 8 28 0x1be3ae9d84fbf84d6a1755863719a2817df75239a23b3470f49cdf69e596d09d87a4e756582d866d00e333126b0c7e6a854cb1b16f35c96c4f61e26fb4c1d8ddb17d49d9714dfc26f9f39c44d1285835a34e83cdf771dc7707ed2beafb44f84a75746f93679c9c556d3610fc4f1b08e4f5a9a77cdf29185dc0e09f85266b23835272e885aa14858d6bb559742e7732f4c542782ceb355ca293589f6580e6967f879f88a8e372cf443f3022101d5667f10b98cd5f78d5bf)
(pk 9 40 0x6e0102b4c6def12ee10b6a69a27ceacf479ac6215548378612698736e364349c3b47c98df1bfb13f7aeb18429b75b54a36bb479c603b62759ae1cfbf781b9fc50def5172c932dc758c42a12f4bb84d6cf479c40878e17ab54567b789d4d7bc0777374e4f54a75b2c251556cf971f469efe101c1eabd13ec589f83cc63ada315a44d07807efadc4f9d51ecf3937e4c2e08cb34e1175f837fb615ab890d268709505ceff3541ccfd1ee53086b7dfe1b54f38c9fb7b625d375d6cf558e45c27e693fac49fb3f854c53a43b3aa2f8baf0dd1bc3f43aa2dc9761cdf9768adcc2d36c06f7c0169c2bf7d97473fe8b6881e32876e28f2ea942acf498ef1ccadca8f6a9ac9b7e36887f6d17f942d21609559ad4a5d0ed533a9d63149bec2a721b7149d7e5f85b445c1ce1290d5ccd532beccdb743376ec72231cee7094f05ce436e26ab8d9e1ce8f54f0a9c8693ab175e1dbfd8ee2bc9ab2605da58e43109aa24eaa500b33734ea6ab8fd02f6eeb2df46d80042c42ac5ceb375eb568efbffdef5))
(br 131
(pk 0 0 0x0)
(br 101
(pk 8 41 0x30cfcaa8b6f82dba971a469c31586cf30b901efa4fd543a970275b97c86dcd9942aa53be274a8c5da8abfe1195bc52633ea4f9e8b27f86360a99e367ab2fec772283f44dd03ec8ef6173afdebcd262ace76168a2cbb0a816759957ce368162a9739f0b898744d129175de0f2dad639f0cc32b0373fcf1545d642255e1692cdfbd22e8d3b1cf3486ff52c9022157091cbfc42d0b06f3c22e262a79fa2de8ab7ad2975fb44e74edff8e6a85d0d8b7228a0defe11144fdfbf7a0b5279f83442738da975faec0f4d7fa185f8a229a7521adce763b0ca5dab2f3499ea0645c3b3e30bd711105b3d52936384a875baca4a569a6ac1)
(br 196
(pk 4 9 0xd9ce93c4028f1745bde6a8159f)
(br 167
(br 121
(pk 9 43 0x1563e90b8b596c2a95a67be746cca0b249bb2c6d5382ff251ee636c3106b0a4218e1e0bb929572e634c5ddc4e9954a1ddbecc53fd1d6175518f0a494a3230558509e2f09cfa8e63f298ee3e207979bb06c2c03dde74844cd976312d5624505db8775503d4e6febc51155dc25baa56b0ee376a0aad54a128a8f7d98dca5535b0f5385c4f06c2f7f0811fa61311b09b1ce55158c2aa98031efb329841e05f289f1c40f13c621554d1efb72e14273ad9b2cfabe2ab082d09d7621a71c7ee1b5aca7b91bd867239ab0587b1f84415677dc557d2139c5f4472d4e95cdb75f4cafcede7114c2dc28da44e37f1757081b0b7099566de369ad6b4e1bdbf85dc0a785c986ec0c47fb853bc46d9d03c2515f609e18bb8dc93eb1c06de2f80c256a2d84e1f8361785746121b022227b7d78da41b14525a6e55a81e53b937e10b40c2d773956a63c3d76f7359a6c8ab37f093c0f2f89f00876274eb37dc081766470882d58ae8ab6a1ec7a5231b42ee55d8c4d61f9a4a4ce8d215b3afa014523b74fe7c3d7677c2755a954ba1ec52720717ceb69a54ba0501d8513cd648c2cd26fcf)
(pk 9 30 0x7ac9453948a9ddea15f380fa2939bdef189c86d7ecf08c595439c2227d59b41d04e735e897c2c2ef0b9e0d6a6125c6c939e0f0bbf786ce761a843f0b21a54d2a75fa0804e60bdb8f7295f872a9f452e16dd02ff6e71084846d9a273fd5a83f69175456d02c45df0b3c6173b59a2975fdf1863183c2cb7237b97cd6ab2ae2c5d5567f1308fb72dd3ab3d7e6b61bdd4a5f5b9dc2e5624653e89754a53e93a2cde158db0c4f9d4c2ee0d4ad6c65693081e7554cbef530e58c55675968be05b45f62237c2f9473c92a9660f2ecb407c25b0d679ac06b5e1a562a6f81637a0a9ce70802d66ff2fbc4e8377e396301c6b0a9d683aa62d01def86308d83c973bdd82764c8c5bdf85d89ce54e310a9bc6dc295a4603db41b33fea8849f76897e3e2cd13464b4a8443539bd167514b177e1cebfc2a15382d7644c305c4be5d67dbb203))
(pk 7 28 0x31b785859aa700f7c439d92ff600d421daed4fa61d7d9d4e60952454ca01638715b2356120784ea9326bec5471c293539cef8e692b532804ade06fbc27139ad4e3be363780b0a37b584f175dcfd9f0e6dc11ac9fe14b82bde27fc5aa0e78f35e10e9bc2b3e949d76ff53a7653c02f7becd5bf458f5d1))))))))))
(br 145
(br 159
(br 90
(pk 9 39 0x59fbb0a5d25ca7552368b3fb5c1abb7c6cb15448abf556f3498b407078179e938df4d0fceb7ba4e12fa3107b5c3ad8a4d96f387458d42e5d7f86c1b45a14e26603c7a003ba36e59f7bab596120de13f3bd57c631859866bfea4d67c2526b38b549778cfc49bea4bce7e335b8546a95614d7f815a6bb4b80e2d49cba0379fc5fed354a546a9701d6e93a14f9f7db4cf639059864c3b6ba4bb4250596cf68b7d549740a977bf8bfcdf07a894e071b9dd9f975f5fe350905b080172aa215160b67b9a7ca46cf724c2fa624905e2ebc0bad68afd76bfa5eda765b1deb335289ea1aceda433df12dab425f6179ee533dff8139ea297689bd7643b3da2b32d0b4ddfa02eddca85cd760d5e56c66db9b0afe94bb461cd1a738f09f6accf67b170adc25bdd0365cc082f885d76b355154f9e37e615f8d8130e71945aead659d5f41e68b493436e2f599)
(br 81
(br 234
(pk 9 36 0x6a5b3937b0a45b2a4d2b3f6127eaa9716a4ebb2e9f24c91652bf94f2aaa5bfc4667ab3d2e164ce887216bfb7d274990a5d2a817160f3e8eb3f4cd5885559179e7d25d4cd95f932ffaa953a596f9597f9c87b18966fcd71767b49aacea4ccfc996f02e4e2d2cae93f8b3e94a4f42885df1167f6c42a85040aff2eaed7e9705b7e0e694216b942a5d25313e9321556bb5b43f595f9d41fef1942dba718174af71a91183d3f33ab4c3076f874f596726f0290b711b70b7d9fdb1379c631569cfd49cea598b24caacf6bbbf7f97e852c96bc4f55abf5dbfc85169743b2a9d4bb93cf229f499fd2a497c8c41ed73d6ead59eca429a527f167dcf499bd7e752173a7dab0d4cc391d5d975d78c55655617d7d9c6283baebf414b9df6c0b6f9c5545c7f8aa4fe141c3a3770fd509d661f730e7c07cfca77a176ba0b2cde3359991c68b7f8d556174ce88d8a529c0a8385276bb2c0b1214fd2de2d9e935aaac52828bb8558bed4f6485078b25d0f6938a59e4283d35056d3bd3ea0d3fabaf9221346edca1a8e87edf419bdfe1719cec0b346c9453f4c9eadf69)
(br 216
(pk 9 35 0x7fcca5ca700727c1e7d8741bfc2f35ef16aac0b499fb2c07d9016da1549b440b8b02cccbadf188c9f45b3db7526ba596bbbf1852e83925e99c02fb3a93e30b893e338a654592587dcfabf353ec8c991755b3cc39f38cbf82d127e5d68bfd9e8b3299e4c998720eb93f45e58d9beff494ba2d0a6906ccfa4a5deea949d6933652302f449f8b9748520adad205c5986fcc3064ff7c7ba4f7424ead11fe0b4e9758517f36c6fecfd76cb5a8550ebf94f35be52ea909ddd79aaceb095919f662cdf428adcf9341c14cfe9ce32327ecfbecd6bfa9c8b0b611b44ff3f7d5682054be7b02c42efdf8939f81c1bf7967fc13e36d687e9502a1cd6f3729d69348d560deeaedfe8b7bc9b7e03a5d54cf653d344f01c8543b08481716bb02a5dfe557bd26f9171980f29c2f45c9a25524c6c1abb3efd87ecf34836d1569d416fabb454d605ca1a3f42e843a61825f893462c0bd72ce594e66b6688bbfd06df3450b3b)
(br 225
(pk 8 31 0x3ecc9278a857e83bded17d8ea0a6f93f7caddd5e82d998268a4e8b4288571b529da427ff299e231491f3bed2a6fc1729865da26920ebdb0e79d54b5c92a1c0221e09f8bfc66b2fb02cd4cfb74d33b24fa7ce4fe4c8b055da5d8442ca966d5ef68885827f956fdc9af3b0ba0a0280aba55c205cd0162d3f186de9cb33ea49398d29b04c282fb32af1a4603b3aab67a4d7f420533414f9fb3ad695a6b5f8e917ca1249aff2c0bdf00bc2cf45c94b9275a0550b2f88e40b83ae0f)
(pk 9 36 0x3aadafe72877ca4ecf713ee7f537db3f9c67ad741418b5ee38e1d27308a853ef2ead87e03f3c07d906cda039ac4fc6f3d98425067ad771455bd101e9fba85984c20f41c3b48de69318ad4d65d093ad54556f9753f16acc079a67b5caa05bbdcab54d7da0a55140710815762e01f8565bacb5b3adf8cdfe1d40a16c22af15b3dfe412f413ef70bad65905f2cb5bc38b4a1332de8936ccc8ef4503cf56a3330bd565a403c2d256556dd5f8b2a749bdc1e335dada870885fe836fcec39cf6851f5259714ea9f99f21edbdd8545bea487add9f816d6f3f95fbfd52cb18ab52fc4108dd6d828172a82f7a4cbad13fc425154a55040745a4ed14ba140b33071aadcb3ef765a4caa155f8d47c948599eccf8ab5aebb68ef805b665bd5a53b00bc42ad15f9066405f92675c074b8166953d693f750d676cb34533760f1d))))
(br 72
(br 225
(pk 8 37 0x3733022eb6a0c93d73ebd06ecc252167e43a4a2a90b346637e7e730273a938b37584f593c57e05caa0ad5a6054baedfef788505e88bba70ab9e13c2f8831551702efc0b33169c745ef02dc4e2abff323d5a53b48c24feabe769bdd524dfa725bd68ab7e50baa53aa57ed3d7ce29bde4f6139b9716c1056dda6ad2149085e74fa98424ea877dac4bfd73ecfc1b336411d598587ee521516d10434ee565834855dcec99b6ad40bdf37da4928230216b5508e605e20f)
(pk 9 36 0x12a991be739d0bf15d816f538cddbf7bd16d115acb55a487e5d45b47e83c9299973750a4eda45d83c93c4ba2ee8a2c853482816212153b8327e27e72167d8b029478bfd6ebf215327ab2f3d9be557f9a53b43a2c074aafe4ccf3ee7b6154a540769aec5af78666bf1162f78eaf50ac274da538a8eb9ec77a9c6ca7720ed542d6a67c1a4ca7d149c1b5d33dc443be156686d2765ab4e56a8354a4dbe5dbf4ec99429bed22dd2a933484a99c29fb890782df72b3faa5f68ad30e81443b99202fb9c416997bacd87693977e98515aecfaa526cfad2ff2c1e9b3e8aa2e9f55baa57f4b8159ed2abb1053424e69c514ff89de1726e7b0b2681c9f8ccb4e2ba71ff06c2fbe53fbc5bcdbf3ec585dbfe8ad45fc97c8daa46772f77bc39d383b54c11c8926dd8e78805232b544d61d0b38c4d6775498adce9d43db75eebb38d9e03a4d6a6b55977e87e71df00b734e9adf9f83613a27d499c5c84c395a9febb2c9fafe2c67a85f18580e54e6944eae55d84b2ceb0fdc57f320f09fb3d17e6c42dcc0bc52ebf5dc1809d04243aa97ba4d0efb6780bf52516d706b7d6abb0fd973b375268519d32d3b1))
(br 91
(pk 7 22 0x4c9c42c26c8513756c3c2eb3c47785e7932cf2d09e5fe655442c9c0bccacdf836ba34f0b181b2e566bd4eacc09d52a789d85a6217c62d72a4d567fd6fcbabb2893abc69f90adf13c1e6f27f1697)
(br 63
(pk 7 23 0x1849be2aa28b7be35fc2b06d7576ff1980e2d0497745164ca1527bcb3da5c8bf95ab7c0f1685576d302933fe5d37a5487330a57d71cfcba6f4ad0addefcf3e837ba12335b8d52a9327e9303ca7c92a556e8502854e32e67ffbde5526da6bb6101dc9326f29edb48673b)
(pk 9 27 0x162fc1ee2bb67b3ddfc51df4fda7af19c6cd6a59e8966ebd74598b59f32661de3699b22eb7c376c9fa14d25f86d071cd563172b4f06ad4851a80fb33b02caadf33da15769934a762e037656ebf56985d2a434c99ece2373f7690ad15d9a53b60401c7e05d3aed5639bf0cf7ccf834bbfd2605e8975163aa140b22d9ee7ea15ddb2b5f26e9ab459edee97439ba053bd060d2642a646ccf65bdd6fa5c075da5416a249b4807a9d642d26b501fbebb19ad97603d642cab3f02d6ffcf7ae80bb32ee89320b5137d4e4feac6d7f8b466d101d04babf8324e8521c42db694d8d134ae945a5c1615a84ef2143f13c1e339d93a592c85a9d5416038b478cbae5415a977bf06ff19b0f4b89bd145afca72ea7d558b941e35dd27149d9e2d19b7c2f7f1c83deecd798161ed3c3f0b2ead874a7e975d2bb45bfc66a741d084e837650a3448aa10b0285d761fbfc66a74dcec59d119a9dfe8b4bb7da57f5575e1fb4d9ec62d155aec66bc6d3d2e60587ae966bc3a53f3494565fea79937e39b))))))
(br 163
(br 121
(pk 9 35 0x6799edd568da3997789a4cf39b267bb94aad092ea2cd23f0f66b06eac1bb50439fa66ec98c4075dbcc21cb19f5356a1d071b6990b35e368a46e8dfd2cdad76038b53a42e0d9d78b85a2849749d3166923cead521c36ee0b98a4e23c6d071d8b70e2db7d684be975bbe64390e3796442788cd08b4c87cb67c2463f169a547359bebd3bc6f71012ceb40bb71bc4668a99105add1eddb7323d7114adaa4d2b5559c42956994ee16e40b1f8d3f3cdee2dd49cd28b13d5753045cc98472de66b01c277c939661b529c6685da6df0874f0fcb5038df76396ab1dd78c55b9e774c90ed28a8b4287338c878f05cbadf6b1acc43b2cd9cb79635fd914d672de20c88167ac7675588c4b53d8b33d74de6be211d3fa20cf5be152ef175e938b444d6b56a8ba8b378dc6aefbeda73422210591d355337b2e6439a2d320b292f2c7149ad7c5a82f3edc598581c39cf0dbcda2b2cbe79c8785d525d45d5824e56d0e03855ca311cbee748521e17059aece7b)
(br 116
(pk 8 26 0x732479ec36b6170e73504cf6bebf639fe6bb733d0a0e7bb855596e0705ec8c2afe75535673cb4058948d7e17838b767fd5b594b8897eb4ddf371be35bb3f9d51cd04854b97d9d3599f145bcf7a67d95499eeacf8c5cc2f9a0e0588d69c41f1e3742d5254c38e7531f61f2c6155323813e72324a83acd9e5db5ab5952a597a964e665e982dba3d5ba95b71ea2239b8da435893cc398e9eaf90754f74e252c75585d7e05c88c59f6157f662f8da548ffa3b8928589f6ed35b55)
(br 111
(pk 8 32 0x69271ce98df9ed0e85319b16a8360f33dcd2da8752b2d5a4f33c55c57616cb88a4611172ef44ddbf2dadd76d38b3e9170ead33d16e7ec3907892dcdd49a946d7612cfb2ce6cf7da5df445fe3689e938352a2d1b109ea0387e9a56a5d2aa543be84aa5f1fbdc59ed76d10f48b9bca21606fe9bd8579afc0f4d5d097879a6f5f85d56d6689277e976ea55cabb65b8cec9dadda407a1d9ed8aa61bd0bba128b32aec16e26977144690738b6526d9dd10fc2acf7d1ee9a69a2de93884971b2e9ac6abd43d4b93669b48ea69aad897d0a71120d99e1b97dd06d2e2148c27de213fd6158e97092ad4451429acb64fa1ce42a91a2f3d92e1b54d9af4e937ab175e1d8843f06fde3684aa5ba839a59eda2160d27a536f79ca76cf62166a5c626f178f)
(pk 8 36 0xd65fe76370e944e4d517c0e6b13c6edf17efef8d525d4aa3cca6707ab73ab316dbaedfe1cab4c6fbb717cd70635e9b3f875f18b57742569c86d1e6d17eab2300ef52b7e9172e5be7b439ddc4369c9aa3578b7425277d38e7b09b5acf6e33e96c45ad3c1abb2e95a423624aad454589ea13d4257fbf2fecc5d03d76fa72b36b2febf9d9df3ccf1adcb3da84887e6f9acf55fa76777111d13485b227a8e683d17d17))))
(br 167
(br 111
(pk 8 26 0xeb756ccf1a77ddec26884911dcd5fa34da8de42cfc514ca186ffbc57e1a57f6ce2cf73f5d0df3f79c79d3f3cc4afe2c126b22fe8adcf7bd530b90d842ab56f68afceee40b9aa4bfbcea6b5138e7b44ee695f858ef2ad75e7289561aa98e6b726c02fb32fc854cf2d0587785a7e7d2227af1d6bdcfa5e30bc21082cef4b9f544a52d918de0b4325cad11cf39b53764e05847e8b8fb5385df88716991b0de754cc9355b12a73f0e686b506f88257439a4c593f1cc2c678d9bc9fab4766a925a5ba37b58d3cf0bcc932246f69edd41d9edee160b81e3c0b35a656a690379ee7e17b7c3)
(br 143
(pk 8 29 0x451a6cc36bf0a9f584398d877c3ba5f0ebc6bc73408c4cc933ca0c70ab4ea367d772f87643c2224c2638a0dd38eed2e5991d4e6b54187eaa2af11328a5691069e771c279ab5f576bf9d5da5f41c90c653d9d0bbf04e8db3af05beaa6bf5ab8854368f19ef8170b9389725d7c24d63aee9bd6a830fc66d36154eaa0b23dc64cc4ea5377e8ebef6fe78d619b4ae84bade101ca7876508930fd678e647baa94d616b69a5aa3552a2253c42150921e6f495db8aade67767984cdc90a8b)
(br 107
(pk 9 29 0x17e4f836df72a129e161d9f4ab9e6f8944e47bbb9477926124a54a99bbf2ad28b085817066443fcc27836ac04e3661dfb606d8567542a7c2ba42a0d5e335bcd56cf3a8f1a94257435a4c782f0cceb7932c3a2059bff2b71661170f9cf0bb3defa141509e1089f85240a43d540db32d837baa25b127bc584955b653c4f9d4d6b30902a5309e1759e144ce1771baa32a3e913df476651b98741d5f6742e92653584bcd533beea2f3c5545884857213d534c854242f8604a48a36ceab52faa8262d6645725b493585cba8b7cbe84a94e5679e2b545e7860695a8f4594bf73d86516165b8c7d56b0f1c29f3e74566bc565f5aa9d1cd2b0b19141a43cde8b318de88d962a4438f1de6604f9bc8c56b9ebe752fd247ea90f311c50b8e37237371aebdd960be194446bc1cd85cbadf4c89175928babe1561cf6458df8b9a2a973dee52e130a89be2e0d9b5323933a36935a638e45d326ee7aa81572d6397cb08905d1647c3055f229fde96f8742e13f5a13e945543cddf7b6173f1cb4402dd768851385424ba92e521587ef)
(br 125
(pk 6 17 0x99c39961aaa841725badf1b01d56f31ce137974a547a65f19742a1d84adae5d102d9e2e689ccfb6e4cd390a83)
(br 110
(pk 5 18 0x991234d9854896c5dea9acf3be891e10bafc2c175d5a90a8b0d9aa7283)
(br 104
(pk 5 21 0x1bed5495d8ccabcf5084b9492eea7390b81b5b7d85fc8e6b530aea4e8b41adc85)
(br 106
(pk 8 27 0x778893d9946d4aad0921a85141a1995b8664f975599ac1b72c33b87e569ad258edcdd7accee150fd85181f950a5c735b905ca0f3c222956b48333a9ad2ed567de30899d996c5141a919dd069741cf60a4894384d561baf5b9ca0d2e0714a550e8ab32ce89f3af6b33c54c2fb99f1e8b33c7e6f3081c8a867e6104244239f3f3bc6675491bb84342824cb4852d635e18e6b7a73dd53493abe8e6b7611b486dccd62150a09de9717)
(pk 8 27 0x5a986554911ea22397dd64b0d2a69fcd71e828391f56f700b6d05f6a16ef9aa8be47aafd65cc86b147759733f23bc9c63df2234e7e85047e9aa1fa5dee79cc6152a8ce2c75b2d66b6b539354735bb3d80ef91222d5b78239ecdff967bdc735ba49ad7401d9e133233dbd537ba9d9d4fcef59b7c683e1acc992952ad4b79639adc8555b48478d35af3416781cd89658abf46904f32df22726fb0d04ef11f32dd692648402fa126fc9771325150afea769395da4e2d3bcb8ef6a39adcba3ba159ed16f9378b81b3ce288588c3f219bf13a5542aa37555be71b11a543ffa77a08ab6a21cb84722b671ad5a4696f036eeba0934b54e70845be3322cf6a75f3b09740779b9fbcd88c3f4b88478dca630a9acef0b90a7c90b04866f83))))))))
(br 156
(br 143
(pk 9 32 0x4435cc82da24cc11ca0c58178ff455a4ffe3d2e75926d23b90bee05ee9ba63859a7b40bbf2d9686d31c36b7328754cd2154bafcebcf016fb59907debb31c88cdc4e42e07fd3ed9348fb326b5d8e6829a07becc4b3df6e9d606c98552ebfc221442fd938bf0b499fed2055b5d9d50edf76b744819e13cc0ed2157bc0f4d214b236d8986aca787643b58a482c22ebf49f2d9d9976af1a461f8cce4398d9dc4f23aad2ebf0ed8e1768ad5645adf728c59e02c5d9edf68ac9dd6a9324e119b483793ef2656c731b9cb2dda8adf16a4f3449696741f5a349840b5b6afd5d0490534c70780f753e36a87e4c998a99a1b16b3d5cca7a0e1d81ec747d680772163564e25dab1605e88530e1741e3345dd88eb6bb84d4a85db439dd16d139ff0b8ffc3262ee2d0a38b752e368b5f80e1713d76b34d689df7c05f7e5d16310a744857f90d3207926bb7702dfd43779ce5336967)
(br 123
(pk 8 26 0x4b82c0d82e4bdedc92ea8f0d6178e2778e9b0ce870b0a5adc8fae4eb7ba3d9f79ab586c7ab18e6b30fcd0eca0522639cb8eae2b5b0d0ef341d532dfdceb67b3fa2e6c2a3d9f53b9d1f715ca7549cba215093603bcc44ef7e119311f8ea7473798904beb3a726c6299d139dc054d9a453e470aec5485b44d28f5953a4da0e4561e3bed26870967c73432298c32c5b6a3c3a3990d4e814432901072fbb1328e68f615bd2cea4c24ef6e693aac98c9b110eb3ee3ba1478827fd0b055c62ce38e362ceaa058937fcc058da2e119e69c5bb7e4294f323bb4c10cb16695f55d904153fcb)
(pk 8 31 0x5519f5a67417d43acf109f90b3929d0bc595be6156b5f5f2871f3c42d042414139630deea9bea2c8b54b9e203b29172605ae9321f6678cd59b7dbe369ed3f9c7e5045a93c221cce8590f9e654521ead2ccd21f2d333f7f9c5dda79de82360e7ef10edf6ff0f63154cc2aaf77988ecf9941658462c21676a9859d67855fbf1610dbcc5afb4eeb48e7293a2c2e932ea1df2cb1502fc55af8c077c86cadcf65a4e2d2eb0e5c6a9070a5c27449932d33f1b4f6906d84ad5599d2ef349aa6a76ab951682cb0b89e03b4444d3be1d666ec67611c7ebdc2eab54df6e5d7b3a7d610ba4d656bd05534bfcadde669dd012ad0b9979a768b6e89e03a4d7693b4467df65df8d27149feb1cce828b42db)))
(br 164
(br 143
(pk 9 29 0x3e3134141d373aafe3be29c689d42799ef3772afed3e8bf4d55380b539b9d4d5ed1457e649a4cf699d762dff1247333e74d6f35f80ea933b67a24aa2bff1cc24d8a22eff708590d143b59b69e11ab156dd0653c220b67fa925c165a11a70aaf257717efb323679dd9e6de4930ff9da166aacdb4f3fdbcc2ee72d3e7499d1b647bfcbe8af7afde61da2738d4a4ded63837925fce9c9fee5b611771dce66fcf095c2b627a5d9e53c3b54b4fe43c4b8f9d7ef713e8ac2335fceaaaff0a36d9ab392548eeaa73993786da3c499713b9d46e1b4d678e6fb1749c755ca77679d58e2db24ab4fa272aacc6e116aef8d5930cf8f25dcb09363589e702f748df6b744efa05371e7e27dd0a9c2c9754bb97fa22abec7d85e121b3837642939169c66f3baac0b6747bcd659ea247a94be71a271da4c1e08644926e4dccaa4ce8aed538e314f0ede7f71eb71cc97df3556a05e8985dd26335969)
(br 103
(pk 5 18 0xb2f71d3bc934bdeb51167f4a8cc2e428e2950b9faedda39a3d85)
(pk 9 34 0xc702edc4fa49c87e1421665b745cdca2d9a21e8631c2ccf6bc0b21fc41d567a79519c84831d05f9ae45a89c6eb687ea767c14b5e63aabddcacfa272267adcfa4203aade61fafda2e521ba98414fe77e4a291b0b3c3b329366f0b79db0b8cc710bf789a16d52145b23a9c92bdcd6170b01cf70ec4fb3e5130c9b77290a1fad53435f14505929ad4ee83338873fa48f9c92b9425c21f80eb75519833cdeaaf961b6b3390865f49cfe8f67c6ca23e7e21713e2899e92aacfad54e4973ae50fc6644fac2437287e8344e5a115ba90e69fee7e5498c0ac29a016fedc3f5b455a70adf1b94832d3eba835a2428cc2f3b02c0767834362d72beca2f94c8aa67fc2f73794f5fa76f9b6330bb45ef2165c5109f550ed52a986cc082cbff913da3fe2a4232513a8665a44296d9e4333a49d43f01c859fadc66d134c9a4e06c2d4e216f4b3f9c68f67473379dd56f349955270b8ef9fbfce29fa4de61767d34896ed26a87ef78cd2f860de9eec1d1f242db08cfcd61763b0fd1ab2679d492727cfb3b3a8deb74fd8526c73b8cd6ad249932d283a6b3e8608617f6be0d96edf0c9ac73590f4c8757693110959f7ca6c1d8f1cec92e553e42cd54ecd20ded)))
(br 165
(br 143
(pk 8 29 0xdf3eb54c6ff5da9d365d530c7846df41b36b3d87e41332978905bebb1998cea1fa9dc50e9b1e33dd78d8cf3a355fe6319b88da2787ed64db310c0f690b8582a72b6176f1aa72b6550a81e17ab0c2f70786cef0fd9ec2cd6ab5b5c466ee6762c05b4e88f8d4e633baec0a336edc284e0691ccc3a43355c4038b9ee1093e430b9ac5a017176ff84721f881e6aa9cde1b86c2c37cf603e138b8d09d23c3c6b1985dd4fb56614e39ed056ce33ad537fe7905840f6999013add5344eed0098c2a1b5b3b85dfe0cdfeaafb35ccaec3a53c3b52b7d2767a2d96d154df8e4d2b361d59ad8ddc4869a93a2d7e07a1e4c85)
(pk 9 34 0x1853212f73eff8a2993a9f39d54d794b9868534051da74a466a859c47ca842e9c878302d44e56d3dd84e54abb59b89c6471b5587e0f02bc532bea1d7fb785d54d4a16071759f260a6dda6bb5b43a634791d26ab4529f3c3f38b7bfcd54b9770c292ea94eb559d486930fd15348e5a4fc162e93ad42670a0d8563b3cde4d17499c816c2876167fc5fe438e90f265fec749b09aa024db70fd76d35aaa985a4997127f6d9ec99d334da4cf49c2c0b34b4f090e3a1741bb8aa5d3a854a2b754d4a75b2ce33906e0ef74501f321d9f2d6a95598c3a6aa4c2e939a608f9f716283a4615e26f3bb3c3f5ab1d96659faac0e4d8fb9946e31b6c75acff8b2c2ff4cf7260d478536e03aeda69741349ab160747bdbf9768dd269a6abff880ec2af26b1ef6da7bb5fe9a31b55855e4074e93585ab10ba2cee1fbaf5bb4d76b534ef837b714f6e12b30fcee995ab957785fe71df0e98d1693356fc034f18d2775a855561fdb8d332124cbcedf4583d7e930be88faff6fa4cea804d5cf45bdd7e03adcd682975db4cd22d49d0a33))
(pk 0 0 0x0)))))))
(br 133
(br 123
(br 163
(br 122
(pk 1 0 0x2d)
(br 121
(pk 7 32 0xa70634f150a73aab3aa87205e706311b48eb31b097d33f9e6f146b10ac290532215acd791e9435ecf18c59bb6de201636cf168c5f1ab13aa15aacdf0784621b3eb718994de13c1742e55b6c816c630f49cae210bebcb6bbc10f10acef37bb80e3b88dd82aba9a13c7e69)
(pk 9 36 0xe21d8f215d2c3ca243c52114379d2a938b46d046fd06f8c5a938acba69e8e7797f421ccf3809258dd7aec7d45d39a10a6cb97e43efe4185f392ff0b0612a1af0e969e363c60d8a3ba441bd333d3d99f2a2c4bf82dcc21977c623ae8b6dc3afbf9324c9d245d7adc4f20dfd554293a5d35f18b4bb58904257d4b9c936b4ef5dab8a5b7873b8c3f895cef3186d76772ec4453d1083a98ab0426fcfa5f1a1c5a972ebe9dc0e4b82c07037440605baf688545aa149c1a7175e06e8a6c063aa5d3e91b2740b7c6ab24eeb94ba778bb88da28250ca82981b1926a906d7e1616c580e25c2da60dd12e80c4b54d0fbabe176fceed1b6aeec97ee227aa60b16a4be92d96150fda2bb0d91c6ede0aa4367c52b35d2955489f7e2d26cb8198cef5085556d143965071601dfc5d1f84484871b678378625e2c8b552ef126906143a6beb7529fd5608d74a5cd32149419b7e69a290d794b8850424253bc836be2108e88e4477caa1c5aac5642dd17c6562ba163e2298c8826dd05afe77109bd34b396cf69)))
(br 158
(pk 6 23 0xafa3270afa9a2e52393d3f5385aeea949c22854a9441bdd2a96e062ef120b7427ab87dbcd137a181bc2d1419455acb2152771972cdfaec13)
(br 154
(pk 7 27 0x31cfb6ecebccd675aedba5f6989f868cdbe7796e24c5b5eebcea67aa637263322f5e9ba645496154eec44dbbc8a3e0f85566fe9ce8583f78c8fbb0dbe65e305bb8a9e9b3cef7da68b5761d5bd580f5a030165b8eaa5256d31d6b743e0371189ac075d976c81603d29e6c7432dda61f02acda41b013796e1309)
(br 172
(pk 9 39 0xb1a6d12ba48585769a0c211d47a49de8a1f56148c5a1666067230b773440e1c7a692f8cea212bb941abbdcc93be7bd9ad28a4e555a926778a10ba74923816a2dd377fa57f59934aef33315eec512256aa985f4816576e8759f3f1a7b02ee4fdeeb779b735aa9e28492bd68859af16264af7610bdf689cb0a4afef763a0d667575e373bcbecf95a39add67a62ba1e41b4f9f9877467fafcf1cc385ac3f253a4d95c761653b3e44a5271b077cf59a689e7191c0714be3ad6e9ad277b9547b1445a93954ef563977c7e1c943db4556056159d6b481b332380edd38ca2938149a5fb20667872925539b09d4a7f95485856678686df8c3d9f2a267d955b4789a7b45270f6cf4955ac8853ea1f9a57f358093ea30c985a6955565179a4e69fdad9e4734987dda70433c2c6cb71d4979995a6b691dbe695a87e6c7462c77117caec0768a1468e12b74c472cc22cedd15241abb142ae054d4fd768a12aad9f497205fc889177c93bb9bfc46c3f38a14d661cb15c0c42b49a93f6f)
(br 184
(pk 9 36 0xfe702e4bf9e2b622d53a15a4b1d3f2889a36bacf5b4de5dd907fa28b04da6396381394552f721efb44ed1454d9428e42ab81345cf925a40db470a049d2926922372f83981735653f19b4a9a51fa689c33d55bfc4331dedc2c51b21f90a19b4817a3242f92e79d4dd34ad39a62914f93e7db3b072233193689f085f2118ebec879368f54a27029b81d5b9d51ebe3744e27f5e2a9bd39d2052af7029a513c5075c9243ad1074144de10169d14b7d326f5e34cfcc2e5beae6149799c97ceeef0b5852a89ce59f76492569dcf871adf0a54a28f21ecf3484eb4bf25301666f1c879d5f6cf8dda68f41815c5f24297f746b16a29fe213328b4850fcd2d1379dcc0a7eb279dba2e38af25baa74b70530e9a3c8e372f80869a05ee017db3a8aae248ad363a4984279607508d3f5679bd1614b4986c986482505238af96225f4790acf9ddf2e3040270e9decb29e835e9a076dd277407108f7b709986ec1d9fabb4c6e227767cbf4a43)
(br 155
(pk 0 0 0x0)
(br 170
(pk 3 5 0xd5947d569f902ad)
(br 85
(pk 3 5 0x1148e0b7db449b)
(br 195
(pk 5 15 0xc2c74a9c80b5243c020d2a74d0e823289238ddf6dd)
(br 174
(pk 7 28 0x141a833aac90f6759e39b0ab6874221dad2b882161e92b82a2ab5d7b18beb3717338c5f894ef9fc1282572124c38399de4985b702702d5d9423560eee857cee13743b8e450efd8dc920b0d8552713d065d4584a5717e9d9f54a1df6ddd3116bf2281)
(br 88
(pk 6 22 0x5c55b8c48f5a779c4548b56050fc2136216970f9de0d595b8d99df9008aaae042b70b3926c25799dc3f19aadf9bcba42a2dba8741)
(br 179
(pk 6 25 0x21dee3f9d0e165744e166fc2939e71630d0b48c32a81103524ddf1b887a72205fcb3e7702f8ac89698141bdd63804befb)
(br 180
(pk 7 24 0x54b443f28e9adc36095521448efc0c8783440bde2c130e5fa2d6e43d139d437640591da2251643f8874133f33a6f8569a2d19aa99fb70fc62f30361677cfc1b5ba89c5dd5661d106ac90b5abf29d112939a2bf03ab99368f1a2bf596b79d496e2528954d36f459de1b6143a75aad7455fb34f1c02dd)
(br 186
(pk 6 22 0x5b2ed100eba118b108f9c6c2a54add8a1c3a49c73480fa4d3a248ad2cfa1fcdf62b469894fd4bace8747efdf68738db10b3907f08dc02dd)
(br 199
(pk 5 20 0x8a66c29bdceab76982c4212bec855aa9d5c8144ee2dd238ae3a37)
(pk 9 32 0xa986f8dd6aa9df9d3ac9b1555cdf85e6ab7c60d0ecab44e651db3a811a5cc9b3599a7ef70282c6a29215a4a26159f1baeaa448f0aaf1cad038698a79d67c9b2e84a1db1d52cfe42aad65a277798d6fc5faab44ae7784a5116994ba4dbcd4f0aa973639a53fc3ba27e9732a815eeaedf45111b9ddc5a70e67f9389b1376e350ad2716835b1204eb2dcba758813369439a3e605cfc398342e82df80ade21199940c53e693ad3f3788e1057c43989b0579d916f6be48ca0bc76e9139a7cbf176cde13ac9aca9397fbe69f4dc5227a748e01d08853f2dec9bc0fadefda2d8ad7b3a1620774a16ee3ab914b77b902c2b23edd6f813a9dcf94e89a03fc866811aefdca4d8321cd79f17efd3e63473bc58415e6b442b34a74d3ca829c915cd37140b22dfb47af1fd31b8916e05c51f59b439d6317c6511ab3e9fb746ec70e6122a814a2ad572fcd50ef392ab06b91cafcd12fc47f397674b70b0a74c07e2cbec4d122081d31fe2246edd8b0aa7784c90a55ca25d5596e14d4ea10190ad289d1435938af164972876e98e81fb3dcf7bf349d6b20d49cba8b26d0e2d7e9bdc814953a37591232ab99f799ddd7ab5a68745616dc8bf6dd75))))))))))))))))
(br 119
(br 163
(pk 8 25 0x1a62d12ad3952b442d650464d4a725f5f83e24ff19b5fe9aaec83f850d953dd31d26a55b453907dbaff136e37e1916a7a6ba52aa52e9a6425f8daad7f6159f13cd2b62d550ba4baa8ff117f1e654b07c54690f965ac2a72c36e8523642a6c380fe99031e31619c8e4815549ab56cd36f1b98c238563b745cc323da566204497436e21bc6c2aad5514855222e2170f24cbac3214cb1272875291c9e2a91c4f599096c37ff910b91d8ce2874b5dcfc0de999645fe872146f6906f453577f413)
(br 175
(pk 9 29 0x618a4fcd14232211b2e508b7fd4a90cae3ad96f7569e68ad3e3754bdc236e6f2bfd54c762cb088fd69f54afc86b7fb32d163cc293c3804fbba6883649dce778ba58451b11fa6a098847c4610f3eeca97d023594fc3eed3765c0399b114b10f0adba9f8366a22dfa75593f6f1efbb525f9be4e0ed7e2965368b7584482236055b84fdb1c6157935d15b4e1ed52ed0d475563944f1685645a78a57f318f849c75daff69eab47d39df2a0f90839c88a47e941fc3c350d5ced1c72555cc28f2b9898eea61fb308d7e91e1d7dbeaddbc0ee156be9deba487beccadd8a23dbd5b3f27e0e8fd198426d238a0cd48766cbfbc94be8a229569ff0b4c074bb754a084d4c20beecfc860ac552301cca1f4b51803caaba4e51b78976e044752cae4f6e551b1d1e054b87d8cab00e2e1302677885be22e707d9f3ab1ce5266547bdcbea51151adc1f4b49efc1aef82be20ac35667e723987e9ce9380e97ad15ae70bb492e572d55)
(br 155
(pk 6 19 0x7103d38c51e739bdbb8e0569b459f7d89a1726d66e3262d23a5d52d1ad3461cbecb25a4ef9)
(br 159
(pk 8 35 0x5d25dcd4b8842b28aef0a7edf3bc86ed1261a563aad5a1bc7c5baa9ac3e33618e6c56fbdddb85baab02b1cef5d014548512526b78d821a2a5c9b329de810f62155aa6a95d8155aa50da4a5a319347cef73b446f33089edda6337852edd54bfd8e8aed5590aad52b2cef68b48de2e96c65cca73b3adf6e89568ec8aed5af02b1d3f2dd0c746f75074ab557b81552dd7691d2e428c4d21d8d35ac739659a85573b7d9d6e80ecb0ec1b9fc392c12c7fb308f481f1d9bc48cd90c12d64bb24d309b1cb8a4fdd46fdd09e3ea61f702985ced118c2effb3f41f32c3eb78a10dfad52e739a7ec8148a66d8e5bba9de098721ae90aaa727)
(br 158
(pk 0 0 0x0)
(br 190
(pk 0 0 0x0)
(br 174
(pk 5 26 0x6c451ee3f4228534aa6b7d34a85462a943954ba435f87ce225e64098d8ec293)
(br 193
(pk 7 33 0x184f90ccb335bf4ebcfd3961b3ad3e66c25308eaa43b5f9874e9876bc9fa5c5a150e9a466aa2fe9fb4df7d6186ce40abf6137c526b0be654fb9fd30a6778c3238e5bba8d2812e848048687)
(br 102
(pk 7 26 0x14ec2a74cd804252fb11b4fb89c8752e95674ba55549028ba6c334d14b57ef725f6202c79145d642dc349d39846d3129369d08acb03e9f5e26e98096a9511b722e7c6b47a8db118c054eadf0be845a7c4c26e75121a63e7ce409d566d646ec2fbda0fa19cec7)
(pk 9 31 0x32b0c789ec46cf84f550768e1b30f1185a489e0475c74983bad6f9fce6233ce29170b8893a8d38ec311e81a91be9863a3eb64f0f3cc26f4c48dd8502ac9d55247c99278ec235ed136a908e9f6236190f3a84a61e38dd77b197288f8cc85614cad13ce154fcd3c2cfb0f619878edf8a5f9ab589b6c566d4e9ac6e2242b446a7563b0b92cb0a270ad2754be4ce9a974ce8f8e869df88844b47c36df711b874eaed6163986c79facaf8d18ad88f1b09de9519b1a627894f6edcc3ac3d8eb2752f808e22acb9dad273acb444823857ed1cf9c4139dabf5939c6a013284b6e2fc4a2b45c80549e2a7e2d5586d857d8e750e9898634bcd84d65f71ed68c39c466e8cc759430d3e8ac46157ce9a3e9c13a2428d43612a1f2c085354e094894f4fcdf55d35185521ed1d32153fb75a9de3474f3ec759ad04f5523a1d65f277b9462a3215a2b3e21ef1ec3a62959a1da4026f9afd30afd961cc150ef72f90f79936c2a5506ebc6bd209b5e721b56b1cf021d0271b9fe0fe13c08138dcbef932b0a054d12be97e6adf63))))))))))
(br 154
(pk 6 28 0x33e5f56a1c028f59e27701cf35590aecd272859658e7efb67a9d2ef702dce350976b7ceb7d45)
(br 122
(pk 8 30 0x3eb9dbac75b6babad57ed135dbed3549ce9a51e26365836076d8c4009cd5ab692f7fa118f2dd28456f1c436c92a3d87b95be0d218c515472a1140f15d92751e580e65028fb9e9667cd16996d2579f82bfd358dd0ec721a3d064b72b9c5abb1ce44d42b9ee962ed35ab2e086a9365a0c260ad49a54f3afd46011dfbaabcf04d17c4ee7d35319bcdddfb6973eb9d76b54d01c5a93b47e4cf38e9aed7485c0a1fa0cc6bfa5d357e4ab48b527199ce571f)
(br 121
(br 89
(pk 5 27 0x562930b13c5361192cc6cf2e9bc278095cd3aeebd76753bc0710ad56e0d02b08cdbe34cd)
(br 103
(pk 6 32 0x1aad8544f4e6d66934fac51b858d8e51cd6b73bd5887b204adf91552cbab23337a6a2d967772ad40711)
(br 105
(pk 7 26 0x12d176cbe40848056576ad205566e6e0d5369ebb1cd2a11d3d7028041a1548d699f4e6bd91b05d57848bcb0554b7d16a4e368b3bc8eb6aecd4c2de6901c8335b0b94ef451a8542c60565852a1d02a2b4cd637090680f6e9a33)
(br 83
(pk 5 18 0x3eb3cc6e57f8b44f49cbac2375e9a150b9ac215501d7669)
(br 91
(pk 6 17 0x116ecfb85c41a19db8dc3e21556785cd6a92eadcd210ab9c5cb0e988b761f69a85e6c434e71157c8140711)
(br 101
(pk 4 9 0x161745a0556153927b11be92d6e05a7b)
(br 118
(pk 0 0 0x0)
(br 85
(pk 2 2 0x246ae75)
(br 159
(pk 4 11 0x13615c56bbe858da31b02a30e91c1a6f)
(br 187
(pk 6 23 0x75faa72b70f63a5405b6b0add47b094e83f32b5af6bd24fb962b7e96c7f4c436b155aede5b7c9fa4eb20585189ace51733aa4b4d4a3a0580f101d6e63)
(br 191
(pk 5 20 0x7d4b111d6b0a1dd782c810f8db4ec8dc2e6b23a2c241a35c6dbcd743)
(pk 9 26 0x4fa91b79e4086048aa42b5603b0843a785d6d37baf2182c4b4f650bbec80558b94b5e4906c1bad212b45612cbd31971d8465d34eb13bc150dd90e61d2062ccfb78cbd359b694e9b88bb26f090ad66472e9550cd3010843e4b02b63a5b5c3e470892cef1a8db9e0fb7aa8bcaa8624bc75d1ba961ff92aea4242948462173bdaf9e5e70b4da7a8df1bdd67f41bcc0d5a1cbe8f0fa4c8ed3d421b6e6e5ee63844c08fb4ff98b054d8d5e5839149e722a15969e1733feacc6eb4f90d4379e471b487b4f11d5558b742ec24993d460f8a95afbae6ec79bc2edf109f553981095f631638cd96dbd463722a11b63284439ca58bff4eaf312d954a7dad218aba65afa304f551f548493a5bd97c4341b1081a441b81182ef3328dc424f088a8f9c23a7d4a43698e2e75c27a04d7a31571640e580e0da9c2cd671058ab842e03d6836dffe35c2c4f658d5f6551892cdea702b0849de1b489f216356230ea6bf558db0abae2a2ebac24fb84f9754d73169e0fb5d81358be8129c220b1bad2d8e774c26b8e13ca39611375859e5d639beda58361d6f97c65d3579e67a8836ba36db092109e8b1084e85d9e2e583))))))))))))
(br 113
(br 158
(pk 6 21 0x184a79d54a8cd6cef5ab94450eb251044c0a0c2bfa311a0ad7c9119ae22b86936fc9a8636a924edef8c550f81c57975d826d1)
(br 155
(pk 7 31 0xa82eb73b6d070ed2e45d7329dcafcd51380457dd5d944d6d30b7a724d8d2edd5985bcc026b5f92e69aaaee0d6a2384bf18c2e4e3ee4fe4625ab798e53c5bcc7324fec2e430ed07395bb4d9d00b763c498bb4913cd1996d7d0e20edc6ef947d2a08e32669cb)
(pk 9 29 0x688550eab2882c551de16c2f96e83655fa71028485d5a7782d2a43b27710c0dafec914a956946949fec0b9bc4f5595566470680e93888f95ac6b738fd34d38aafafb1149d6e69c722d64937da722c56038c0b197ce443b559c4c4fa40bf8c8b05c9cf96176fd9e61b5538a5c8f5a59bf25d4e8b18b49a99afbb0cd8175953c5f15b9a6095a6943acd560d5da94ce95ad2b354aac1a3e76e88c4c605c15f9bcce896e9eee3f40b55e517e352fab9f10b7ca4b73093a80ee51f7d18bec975faca9ceb79beeb57613b275b98cb6b788c18f71ba9df6235a6f3ad6e83be79b0a4c35fa1f4172bb72ed82669f493768869d3ea03f0b0a8568b49e9e08ef12ac4c096adf83208f976c62275991d5527458cd962aa6cd3e350d937f4c36d09bed1f07e09f46a20d55bebbc21fd886a76890f9860cc493639a0811af34fdaac4fd2336ef69f58d79bdf6fa9f501609813aa0ed8c46435af17e87063bedaa74497af551992a435affb0e8cd93423c4ec0c10b9f61adcd6cc66f9245a5c9edd7b4f289d41ab5359a4b6823e735afc2e4f649cd53ab569f05176c69ad3f4e53f694e24f027dc4e7da194eb58337d957)))
(pk 9 33 0x31a0b2c8fb6ce8c68118bedf4ba411f25d76fb5a9456c5d9e5ba734763640a6f6ea2a8d7f4d03f6f0985f4de5dd187424c5a824f2ee893784cc42ab5b61e03a6d3a4ecf1491d6653c58b6b3a2161f58ec828c6c2615d599bc42cf1491daf6a2dc2efe37b0ee88a29c12c707470bdd5a5118edc63b555b5d2452477fa68b85b870ee10ed96ad55b3c83a655028f996116556c9b45c153a6569becc0bb4a39a24c3fe20890ecc4121661fba4dad308e954728923b7b3daf2eae31a687c7e1b99cb04c7aea356afe33d121e05b08edc8f0d108338243d8eb5ea356adc16051087ed3922cc1b64175bdcb784d7498845205615bcb2de2907ebecaa074dba767b7534de441ec54f096e08760d5aaa4ca8747e88a516f76391f969a6f4bb3c62ab6eb5c2605eb48eb3459456e0b2b6d84aa900954de876e8c424b5d72cfd4955b3c82817722b2df661fa375963b3e1f491135)))))))
(br 130
(br 163
(br 121
(br 119
(pk 7 16 0x1151e03add5679c40ae8d6dedf3925eebd52887c4b3b974d693388bb7cad692b4f5f55cd1e176f22b905c4e99ba56babcf0a7314d337a2a8985265efaa453989c3d245e56514654a99024b2791553df1e737e7f1e73262321975278adf3483b6f265161af22f9b2b49f398f063326f12133163f891)
(pk 9 47 0x3c03e0cd53d61e719459d495323627c02c74e9168d5155b48c3e369dd5885bcc8e31509be3f0b80e5d13c9640b9534d612779a55605fd52b513beb0256e78c0a4a3bef9ba52831dc1730f5028314acd90f25e7f13c3f02c5ad54d0cfdd59a0e8f355d5b9b2558589c7bf18d59a1733f8a619db7838c0fc6e57d094567f4aa692774dcb7157a4779ab77529f086270fe0c7a13e6d621e9ba3d5afa129a3d928acfe98a22fb585f0c4da992d526514b3a177d478495b9fedcc93292ac4f58e4db750723a4e4b6995a8f63a48a87eb36195bf4317d1739204bb5644296fc580f6f37d23b52655cad4792ce4befa9348c52110b9e713d2313f9c6b519b3c959f41ce74c14fe10f69af1a46a2d3d35f4ca27e14239fc8f6f21184f9cc6bdd11ead1b13c7aee011bad8443f725bd306ce79e1ce999f832eb4f5a9de012bb7d34738a0563672990fc2a47134c75a3cc7ce42011b2531cdba67204ef5092cad990fc4f5d2508b9df3cd3dfa98dd40c582ead1f249acbe83a74ab161e1d8a21b246e427eda3c1f8f8ae9227d8e77a3dadfd21b5f4d68918ab7507674ca298b06ef184664cf33c6e941bfa5d3e8b85862dd11562c72044f1))
(br 116
(br 107
(pk 8 28 0x815489fd06fe95b48e5dba92204132ea787ebf99fc554a8f34efc011f9852bf4161ad84cadab0841b9d0b161a944bf3008dbab62e05c27ea8682317638680466556a5d6d569215278dda5095493665408c2a012f8d78640a3c77ad5f068a44f2535595ad348c4f924d9de49951ae94ce8200c186ba527f0c4499fed94bbb2e52b4dba9613dbab7533757f0bafde6274ee25dbc731d4af35b09e78471e95fc4fad3bd070bf23a556252cb8266709fe0b1cce953cf922fee94a2c46e24155117ed859863d30d4a1af0eb4f649c6bfafc637579887a049656d4d041a139e67944ad310fc8e15770e4b5a5113f92c26da841603220a51fa6651155adfd)
(br 159
(pk 5 16 0x1957f12778f48359f0089e9733b1d05f43f5b49)
(br 117
(pk 6 19 0x1f1cbdb6dde6c2b3aa14c3a7a1d66a0c2bcf16d67406a1206685605c18d907cac32dde76c0205a693c2886f348851b705db08cab9586bf8043f0d318e61f)
(br 89
(pk 7 28 0xc3181371e71ba0acc89e3debcd8377e9cd9863715e7ab123be96ef8d048141d58b75a42542026d379eec375af02750a27615f55acfb1c251e35b82ddd0644830efcadd205e6fabe77ab6bcd86c02b77524aedde2f8260b5990d24424dbe8a627091b44f3ab0ccadd69bdf6eac466c03357f1cc3e0d)
(br 181
(pk 8 23 0x22b4d852084853218f4dce0ddde6d9f63f291eadb3024dd4f82fd4d4ad33e75e59f4147b76d87a9af56148159b741612c72781d5bcf4b0f73c16834125a94ca2690227c8d1cc0a3c6ca99acad7ad32b46d064b67eec72b0a6b7254a902ea2fab41feb5a37f250926b591ec9437631d65489de88f6b56d988153ed33969d0771d2535a6be354ab129e1b16aed06475f5b3d54d568f2b654d8ef4b754a6e8be191)
(pk 9 30 0x11439e994dd906f3a549b6677bf06ae93d5ab04d6d7c6150541a311734c133e914a68d976a223968252b2e3d75fa6a92536190c965f0a8b436ab1de94bf176151e7552f763e329e607690041316a543e97508347a6fe109e744e8a69a4b6e06cf059de034dcbe7502d76ee1de3c0c8f0082cf398e5c1f3bb9e92fe918f8ef0691f944ddd831d4063714875159f4100e5cc6a524ae5399762ef513c9a12558d79e3c945d7e9a4d92d52127ce14c3713d0244e95699858a1d22745097ac733fd54945f67aad86ad69a9594cb4121dc1c459a096953c24b359ead06e74495945faf8f44b3d56a514a5fe99157c7b34855ac21b5e142fe9fce4ad355a2d68d2459a1bd2aada76ecf81d4ae7f3d4dd4abd3b885560be182e06b7c75b254929e70d856b667f2dd02b5eb6d39aa534c18f19f4a087db9ea0f4a0eeebed15ac294541dbb524d8078ecfa0b624b0988b4a4aa2767c3a8a83b0a4ae9a0913a284f950e8b124707a51c68b984abe0276f3a8f3e31225a9f6e52f2bec2b2b73faefccebc719e8747b6cf9d141b454940d1e9f39253d28f06c5305856bb2af959ffe91))))))
(br 118
(pk 2 1 0x3ead)
(br 161
(pk 8 33 0x124039a4713e6f6c56c07948318e42c62c36741e6f568c74bc5669386512a5018072e7beb6693575ac69fc52f564b8b8e32f6a4d0392e16ae6c62a11251b1f398d6bcf405f1e55b80d271683d6a01c1835859c80c1f236c4ba1e7d3246151de4d3afa759f8326a9dad5b8583c9b6b7ebe714ba58e56982512065fc9d9e7a9282678a88f122e810b7bf1e97bd2e15b885834077f01a0605c9771bdea2fb6289d53102f52e3d291ae905c54d32d04ca8d3bf4aab45b4a2fe16ec726534e3dea94f01c5a77615530a92c36b6020b78327b67cef5af0eaf27a3bf88342d58a5d85379dc5acfed8902315f8b0fccf0a804f43de214c6d16125d259022d01daa568d5124f)
(pk 9 37 0x6fd68ad2f806273d6049a1a20f6f3ea5bc52dd5b06bb24d5aca49fd1c8de3cddbf8d9ac1346eb426de8456b924d5a36fa83f1044f263671b0a6554a95f51e0de7a6a84d75a7337c42f3a946d9e604be8b052f382183009e0466d16de6974ebd1c29368f3dd275ef555889f30247779376e6b6ea3cbecfe605748540236a2cbbb98be93a785f491b1e7f7b189a35c7b92f8acdcc1d23dea468a44dc472eb3c7326c195e844db7497bc6e14ef90642a104efe47836e4731bae92e91c02dfe2167ef725f26bd6bc736e66fb4cddc796fc9d267a74afe36ee4d0541a6e0709cdc9ab45a6046d255e8d8347306398568de7f11c6b5aca103b54220af11f85c2c00fcf39ad22efd426333c3576398306ce6571aa130fc5de2170b33fa2c5a1b8399eee232e313d5e6ab2049603)))))
(br 154
(br 155
(pk 5 16 0x14aceb6228b378e66b8a017d80b9cee21a839ae65e8d6e452f32b64cffc7)
(br 123
(pk 6 22 0x9228d5916f2f8cc8e5d438b41f293ce2c25d39f80ebb1aaddf69a69834a2bb37804f5ce6f818fa4f4901e28f52444a2c7068143eb369)
(br 119
(pk 8 27 0x3ea38f0f936b74397c4df6842ff725d19df77c01e7eefa60dee8ccdfbb24da47101f4e641f73803c9910f7dd1b09373dbad5b4d526c52bb113adf4d41f4fda74a0cd9c73454c8d71c7b95644e71a81da2d5ee8421a9cf5b276c7bb38b93639a1df4b71e14afaef6203b4386929aec9b029c6c2bff3f80ea5168cea79443372232e2dd5635b69719a8c7323d9fd272891ce313c0725326bcba6918b0bf4be870ba97ccd334d7cba01390ba94a51f6b08ffb513cd27dd1985467fdd0d3efe9ba0272266dcb8077381adfbb1e71f0dd3317558a44f71113792fbeb366ab62c28162bd)
(pk 8 27 0x156dd06df73a9708829dce70349f8def9339e31d5b3f2b524ab9f86da79efbb321a93cdd9a47b91e66b16028f8ad35036651ec73949c8b9753945ce67bb86bbf6c4cbcceb76be90cd59e33490fb0a0500a7eb53bdbf9a2ce71b5748a45ab74c8adab1497d6e331549d669723b3c7327f250e77d319d79b7edb4d0e39a687c4f49391e89ed3558dc5248878773f52b595a1b4d4f773b3d151f26459eb0a333b9ad9e03ae844f8ca215cc8cc5a8b49ce4ee8abb1ae4ad46bcf22f47bbd27bfc8f6738ef8357a677fcb87d345c1d64916ffbc4fc73895be4ff3f95a3be239add2e337fb3d15ef6f00e0343bf77d6f8b8da315e314b3c33ab69))))
(br 175
(br 119
(br 121
(pk 8 29 0x4d06e8631ab6688415a318d5c5f1f6f06ca4568541aff258c557851cba992b42a6f0daff6f9c954215a284d1bab1b42b75494c4f8de0ad5d8f09177c0a0c6ff726856250c6375cd842ba4d3aa2e30bab320d8a98e8b8541aab91d320ee392c2467376986b1709847c99617a33fb9859412b4c14c27f3b1b793c4b0d8f609edd1d3953a5f302634ab7302ab495d3f3e256a6b48278b945beef10c9b1506453695a0a13d0f2a68e1d9c8e774ba457785c624b4c81c8a4c90b74ef772a679d23ad7aa51396ef9825c22784a95fe6ebbacc52c725893f98b9e67a398bf415f13dc263c1ede6e041b6fc98963dc2ba0bbdd84e61cad4cb482b53a217d639dd2623f10ecf75d2598e43dbe2e6a145ed191)
(br 116
(pk 8 31 0x15bdd6ef37d10fced687ea5fc0e5f3ec8c25468747a942e18e38fa2e96dd3d228118621aa70f887259f4cd269aa3cd3d3f8ee9a0226b3a43fe55f9b029350f0972a94c3561dd26afe2163027e19b2e33a7d3850e2b05c8e67f0ae5c7cce9106387ef106a290ad0230f8279d7fd987d335230b87deab4f068d96e45c2210ac61212b8892d4bfe111d83e251f7e0070eeb4f489852cb4c29721e7faccd56e27a9ce30687d0ebc6ab14b3a3d1769)
(br 156
(pk 8 24 0x2a77f21e75157877dbbc69d9a14d2e6ae6cfef5429095ea829aadf11328427fb1b3f957be22128cfe1ae7134a4540a435ce2111919f63c9a754ef39cdb84e27fc9ee9e6df008c2567f39fdcdfb32553423beb317438d82edd5b84a738dd1b39d5236cd0ecca0b915980e9610f2273bb88b85ca6501c9b563e2681ccad89cead2eb765c779695abf89eb354d74bfd230f8a494c5a17056627769)
(br 186
(pk 6 30 0x7af10d623211bcdb4faa43ea3e227bf12ed1ef35c866e8ce2f46538d66a20770e99531dbcd268730c5227ff52b1c3566fd3aa546a9eef8f77444cfe13)
(br 196
(pk 7 30 0x2b1f6e8c4eae10cdbb5ce750a6fe1d9944ea9e68eaf2a8ccea2bb4e55c1b5fcef6e6a110ae8029ccdc2d52cd8aeeb32977fc0d8befa4e259847cca2a25817e2433939f09d5c6390b84db119ce5143b26097840a27dda368affb712c8985dcc2d22bf9acc952d)
(pk 9 31 0x6e0d4b80a866238a06f992af52295faf995f4cf3ca65f9bfec12db83d5a65f18e7f117d2930a73aeb39425727fa6ce22ef79a257fd9ddd008408cdc6c8e017bbec9b6e8622ff4ee14514aefb06feadc2f3402f7108377c26e6ae9c71c8ae222c77a2fde9ea055af12390c66d3e9bff93454727c09aa739dc9bbe0b945f4e5ba8e754ef3d109e69d6bcb119959d3d02891cdb913b88696e86b046ce3f9c138dd88dba0126dee89df621111bc34e72eb1c3a67f7a133fcb36430e9c9c622b73b807bf69fc5c4d25f0f53abf3b8344a6a9f7fc9a4267454423dd7aa221d1b1cebf110ead7aa6dccf50a9ddc442dd77a5809b79e889365c627739da40685f0a29158c63450a8c62f86b780727497e23d48566f3604e14719ff09488a6fc39d0c6361d9754a0d23a5d4f5661698b8dff197e13461de07bf9a612616f27cd3dd7f273540d0342b560db34e70bcd93d8c72326df9662483e50051c79c0e2fb7b9c8ae26a9cfea935a40d71771f08302a2be8744f31becaedcc86c76f0bafe0dcbefb099be621bd3bc9615934266ae1112d))))))
(br 121
(br 91
(pk 6 23 0xdd4985d326055bc469d68e49f0fa8846c2a302722be2698b849c5bc7cefbc2f72e8d5df75e694580eb711)
(br 75
(pk 6 22 0x69f32cea4c45b9a8855d7a854e2e058280e2d38e7a4eb334f59b6a98446ac75830a591cc9928b52759baf5badbba562ba38d62ad7ba4ed3d56b3419abfe7715e2dbe69)
(br 183
(pk 6 16 0x67569ee169943a3c3e10e742e0f93c43cc427d599e44ad394b17c9b0ba1d1e1d2b69fcc152db56472ebfcee224b188627c9429d5a7d42b2b4da6f7b8d8f25990c45f0f1)
(pk 9 29 0xa995c2cca1f2b7081a23566387c5c75b3849b36873c94ce1f56e111313dc0b99d3f8c799dd1baad5282e673c992b73f814a13143bdd2c29cda1622e4279ba51c76787b3acbeb690f0faef119e2cd22541d6af7945dd2288bddc923213770f7f82e621f5682edd0531d74caf303467fc229a486aad3ce5e44a2b076390edc0ee9847598a3d741282845d6acd3c4f3695663ee9ce7a2f8833e9e576e8455a09c67753771c739e9d235e216ebd3236b72642487a943b1d79e7987661e25b90f7b81b8f2a129209515991388582e0b7223af2cfe377dacc1a59a19ab5a9399e61222a7d899dde20b0a932c39fd5aa3835b59e93c5589411b35e4f6831f3bcd9aa938042efb2182c0ba3a7472758d5f5ee1195188555aea377cd2ac3cea93c50c4c24574dd3adee2101c3d8da3156211f8cf7b3615568a7434241785a7bb8be79aaeb4eb617bbaf5b80414cf6eab1690541716f40adf46115d69e87c0b920af3ccf55ee956fa44f78b2b131fdc9e5de2ebd6e696f02c058a52252cf61e0159a2de95a21e26f1b18488d4075993d9bc2e6938d6d5ab1df))))
(br 96
(pk 7 25 0x21c35dc0772956a2719a926ea58e33aedc8f09cf518b37acf38c384cc23ba6b8b8dfe6a09e5100b3a7aa6baf43b4c35fe18cb8ec2df758462d3338d4130ac35357f1b187fefc06cb929baf41afea73d0dadd7ecf1f2940dc2357d5186d5c153dd02826458524a2f57f4d3387caed33293394582cdedf)
(br 116
(br 91
(pk 9 33 0x15a2fcca66c7599fc0b8488c3b54bb5ee0f77e28a3847939f5a67d299d67f9849d8d6b0ab8cf1f918499e1f84edd33af3877de26757e36a9a4e144e446d89943b769d5526757d78d232b73c02fb30fd26dba128256fba1c2c0a85bed15ba4d84b3de6315b40e3ae3c456e5bb3abf3ac62cfed3fa13b751e0c7099e2707c491199da548c25afe7aa5144705fd7990f0ede6c5acfe0b22f776a2bfdc44f5986c5f7698514dd4afa521de45e739b30de33fcb3f375606fce461171cf17c0a372234548ddaa967f67df984160d67bb8c26efb0eddaa9453ad6bceaf7255fe456e494478463be9e0689da7362d32a57c7c8af330db82ceb7bbea3d6bd43367282c0abf86cebad7ba0468a8257769d4ad7733e1cce059ca12f3689f0bcd78cee918a35656d3b9c638f29c7d7fd78f52599e8c9733fbcd521b059c73af77d80f5afab7113512ee2115b83587ceb5ba67aa5da9613a9b30fb95b6656bccaf7e354a28aa9acd9ea369b949b4abb4aea76e81c0d25969532baa42c57873cc6ef725afdba2d676951e13)
(br 97
(pk 7 20 0xad1ae7b0b4f769ee43c630d73f896f7e7c758db43169fc04b749755422895a8f099de4741d595ad211fa3e3236621ead5fbb9a7d1800e9e42697d21e8a8367284e21321acd2a97572dc71f125d86e95fee8dd09a5cae367131f7487a1ca7ce32566ac56e83375ea59fc6970b)
(pk 9 34 0x97a6b488c4eaa0b7a4520153b1ce31eab54a295d283413ab533550e6731d2e6a3ccd55a1338dfd42411f05b4fcf2082c62a70f969054ebf8a5a6ab418b5422a416e99708a703b9c0bb333ca21f6139d1c0b4b9d6d3deefac75fce7798175ac2361131f8ab43e7388585dc5388adeb41cf848e350572e71b3a0b0aaccc2132231c194f02305330eea290f7c66a91c73d58552f6e5380bd29c8a1de470b0f057cc243b7a05e3a95f40e59dfc73bb8ab47acc89aa1aeebe369e6ea5c6d427557f3acee01cf338b7229611871ea540aeb58edd59a46cf2faa54a44f6e56fd227708b0a592a9ec8f3bdcace90ddad305ba8ef150e21b3bd40101c77bb8563e026ad29f0f85ab82573c572edf0250460b375f9d4e14cc23ece83d36d3cde72221509dc67eeaad5b230528eabfbc43479bdeb42584e74103616131797abea33392efc470b4075e3f3674c68715a87adc250e7186bbad3f3ccebf87d565769)))
(br 97
(pk 1 0 0x69)
(br 159
(pk 7 27 0xa9f16fb3b347d9fceb5aa775e336315e4cec3835ba56bac1bfac74b92c250d6bc7ce5106a544f53b3fbeb1d7919b0a8740a0db4e00936ebdba12fa879a9767f38a5d24299c6690da7c51831b1cab77c2c0b6f0c609a70843c0acfe82757d8049b6eaa5dafabf9b56568f9fcc31a6f1098ad63c9a69d5da8292a90949df6f355aa64b0ecd287459ab9c5ae5)
(br 181
(pk 7 36 0x9745952b6bce7ab4cea051ba4654c6e16b32a6070cdfdd69572e7bc5817d799d5fa5cc4bff37d07ede69ef04a57d717795a79cd4adc710616f40b6f2564e690f7092b5a7a9c5abd3340bf70de94ebdf51b9cc30e6995cf0a0d66bf807977d07e1d277aa354b04a877767887739e91)
(br 118
(pk 4 6 0xc55a8b841d9aa4c13)
(br 103
(pk 7 24 0x5fbd256b52ecfecf1cb5a6a8361bd6add04cff2ebf88858361a128b841b09f49c8e1daa5675af33e901d2697679a985dce30e25dcf4a4985e10692991d157f79a4eba5663543a3dee0387bfa56bac7b462ff0a59d7957c575166f)
(br 191
(pk 7 30 0xa25f438d55cf0cd4790cea2159a5c3b0901cee7d20cc0b39e726dda8209a954635638597fa70a46a2101c0a4422f44b93917e60a95a7acdab015563e256274199c88de6ce40a2202892fbcddb7ee767974de2d)
(br 102
(pk 4 11 0x72cf2616dd6743661ab7d79afc4527)
(br 95
(pk 7 23 0x21d1689df8172855b9afec7e2122d49df62205afe16827175709ba130ac1f93a3c35b379aacac40e1d87a6a1f8b026440d8d442529345c380d03cb8162155b3af31104f94c225ce07e6ae9179ebf)
(pk 9 34 0x9a1f49a3ceb396ebe8f502e10ebb429afe2553a098dab33aabfa53fbd521e433aa4c9325b1cd43a4230d0c645e87625c136eb3abc97d4a677df7398b07ee927d4ed7a9ca4c847af280987e6df8444b9c2087c1373876351b0d64e06dfc1f7d118f21e3c6ba4427ae53ce12bf8345678b47a1c817090672b352876657b9de614731aa6b5465fbd459340a94b927b45e74721bd6f5e5fba9860af20997c2b5ea43c326e7269ab3c15910b0397ae149dcef352b62fa9367a3c6b0e08e169779afc967af50fbb82b5d00d93ad02fddf412826ad25c37086acf8706d5aea1e8dc795bca1aaac52cf398b33c16c2ab7e0406cbc596d79c04e29b947c0597462259acd67dfc0dafecf0b79975178e0362c0c4e4a40d69ab9a94cf56368552e011b7488c0aed1b289864612048f3b956bb4863f7e67f5ff98372619bfa618f9abcb1cf404e13049e3a55b16e84b3a1a55bd0fab7dc70296c26a458365d37e5fe98046e4d9d61ac8c0b35ba12f328a3d7904d263b20cad29088da652ba66ab9805ba0fbd057941bbc8e63c1afa06a689e6d1370a3afe67526d30983f160a6b4d41b11c371d2e160681302e17aabcb620b49a2d1ef38773f1)))))))))))))
(br 155
(pk 0 0 0x0)
(br 181
(br 97
(pk 6 24 0x17e16c2b6875a75a7593e470952829578711f89358425f50e53ea544f06332b52e13664d3599639c5c8efdf37935a46e77)
(br 123
(br 118
(pk 5 17 0x69b095b6f6d5d9367b2e4d5d638a57f117d458566328b7caeb3)
(br 158
(pk 5 23 0x4b7e22477102a0c3a010acae8215738d5f566514fd0e43bb8a32e0c67ebac7)
(br 121
(pk 7 24 0x3cde9ea2745ad49858f4744f3ac93f73de2c6354b92f18f6058da8b54a1cd66a9a3dc675bbe57558ef1bd44eec20f94a1c6a8b15a298473e1287cee8b1be26389f036cae5a66b1ba6808e35a860d836176e0585526fa3502a0c24025715f1d166f5d22c108de7a1caec2c70935854c43f)
(pk 9 37 0x1c86d6d1988a0da65f3a8dc56b0dba556bc6a129d41f19a54ea47095ea5113785537bbec14cfd3e872235495aca56a196ef023368f3aa0d4a37015eebe160a6bb219102c041f8b19d6147a4c2529f439360aa52b89f11459118dc67a63ce51f39a15c746a0161df07c37076514990f3926d4a12ca9355cad1d2530fc5af55b4c3be832f90c73e98d5e601e500b857405a138dd0e446a94fd4bf73359e2d3de2ca2a51abcc44ba75b7c4849e985a2dbef300b3d7eee0d8511b9adf19a1c8e6b7b9dc070f6f349d161faac251a84977e836dbb7ca212816ae12f37d0f61faac36bf6f19f094eb55b75a66b4babf100e7537ab4f6997f8371113730d9477c2c1f6f13cbe04f2502b7e9b9dad1a9d6871c42cf7cd2f813c95ef85160f8938fd16935dc6207aa9e16cfad5d86d232e8b4ee938d50e8b097d330d6ac35f38a4502a0c35faf33b90c6e1d7152a3c5b0430b3c6c8e6b0a9bcee0153adddf39c3f7b9d693853667b9d6ba0581c62ab7999e5d189d63d212b335b94de777155998bb0599c5824bead69b0bde568dad79d433150fefc5fd9aac0a1f816e75b4561f7ac7))))
(br 179
(pk 7 23 0xb7391b0ec240bbf45a4e30dbd2ab84ae70cf951435e152bea5c25e217378041b15c36b5e370b5b546c23458d457b3094dfbe1a9e8af87de528cc3e7ad252acd272eb3cf52672e244eec7)
(br 143
(pk 9 31 0x5fcb3bf7bcea944ba170da2c35b9c16935284bdef8c9919bde2b54a1b73bde1640a4d9eea87015cb4f0a7e8e52c2e394383625169742e3309c2dd7783e1702b4ca3146e953092bca494ea41b18f83eef0144a4ae2375ee71cfb10dfcd2652e780b460dfd7bc810ef0b394751cc7505396548fd37d0b18cbe336471ba4e1f8d8950b3bd81016ebdae75af2fd2a6676e7d6866d36eb3d857f13df407528dc370b13e8731c52ae2cba179a05b7869e313be68668e630fc42f56b49b4a37fd13e5d439024f64328acc2b0ba2cf5a42b130fc6f7ad02a0da6f368f992b6cd568745afdba6f1846047a5ca91b3c0b371deea13fcd80b588eb075a7dd39910f7d1b9d516b5e5bc4e95738c3330e2665503342437615533ade6f70ecbedd34c6d85166f1984bd3922073bbc423c6164f62b665794b9811b3dbb49c5acf4580abb952e9bcd21772ab804b6be656dad2b95a7a54a39e9d0fd7f3785c6639cc4d32b8f9c84f9731f10bf7a1d984b73eba9e935c6542eb42481519c55c1b8711739662fbec7)
(br 118
(pk 3 6 0x3a919919a1c3e43)
(br 125
(pk 6 24 0x2fc36150fc3b02c88dcd38a6ee781b99b69330615817c45a6f49cba11c2dc55cee174d5292c3e43)
(pk 9 34 0x3d37814a7e4dab93f1fe2375e42122772ff105b74451e12a57d499d6870e6c4da7b1dfaf5493f4bd36e62cc9f0a236ae43c715ba6f389923f6a301b1e92a50c4237e210fc46f366314c9edca873959846540e6ce3ca1577308e6cfc77ebc56713d3bc59a77e1dca743f43c254543a8c961f55a2cde439fdb8e3ca2169e2787e636235b82dd44bbf9de0a4e41bad0b3acd6f720516e53af2780e2b9095b569a12a52587e77ab1df016b76fcfc5b90f6fcfe2bcd93f14c5f391259e230ee4442ebda7f79b5989e950736ab6236fba8163ebf3ce779996d97017c42df0ab46c3b562b5e0fc21c4ec47852e446a975efa0d816542c779ace49bed2ddf4eb1234ffa7f7d16a53197f33b84243f4ba2d4bc668ef289ac87b946e12726f45ada076ef3353af40b7709445ce2b122c36bfed17ea60669f6442266e501416ea4ba1843933a7c3e129e71ce266875ca7aaefa3365d37a2c2e7519c18a97390ca9ac52a6319b4bb96fe29d22ee10c8b9b7c3f06953d19b572ea2cde17199dc6e75d3265852c9a7551aff141b9b1b23321772ada834984b09c9750e75375dcc2666e60b0e6c77fac468b37aa4024b0f90c4277cfc4345a5bb)))))))
(br 178
(br 121
(pk 7 24 0x1113e13e66655398929935e75acd9f6387a77719932815d48fa500bc2ae6f5a8cd16b71f34d861d463d671b9e634c9e515b9dcb7222e5d32a4c44ef43e44e27bab842e93d5c9919d986d07f0a4c4fede378891c7b0deae42061e97c6fb70359884a9bb49807468b05fb87d57032d47c44d42b914c70b90661f4082c1e3ddf)
(pk 9 37 0x3d419a9cbe171f0d607a2c7d1e9718dfad57906bb4ee7a13ec2751c94eece8b42e35e19a2530b3f380e26da5799937a2c6907ad47c05b776bd4c26e2fc7dc8aff4fa6aa58a3973b1c34fff64cbd42eb54279ace4cafea73b95c3e738d7de7b9c9ac561ef7ac75bb0c52215d4e3fc4c222335b8817980417bf9948fdd6119d188f9e72e98c66dd33df8bbf439d284e85d5c617abf220c65fa3a7d45b84de690faa655d2add02b4cea1ec663726cbe8f768de01da697bf13cbf9992e9953cb55fc6bd212bdea70bdd9a4bf8ccb47c67faa5119a1983e12cd63976ceb706b75f4ea22e6285606616a8ae6e8ae4dbf0a6936767d6eed4a85608667e81a9457c77d9a5668b00ccc1728bdebf2ea2cde18b4b1c9f15e84bf0b08ef569bb81d9a9874cdc0babb923e8c69226aff966598064f89b859c0b737ecf00784f566ba7700c17c403b79861c2ee1173acd545984eb6915d144f9cbed1ecf9d46eb33b9aa8111e17da3dc2e948fa31660397357ddf))
(br 121
(pk 9 28 0x177148f610589f0fc7535452c771798dd68cf321d00c56bce3c735389e9389f8a1cc2c3b9fd139321b01188ab6e8d8e2a1cfec3c0784ad6f01d668b1a794a46161173f9c6acbbee2e14ec8c2e15aed16a50f6ab238db9210693db956d01cea9385d76b54187ea705e8406b3368ad8ad63180788cbe1cedcc4c271a3cbeb708858446e65e8d51d6b5b105b0f7153a29d6e9dc3a9967c284ef3188e6250e46e1c03df12e819c40f3bb746c17df55bef4d2c798daacd2a52eacdb149a4e69db85d1ffe4a9862911a3d26fb3288b4fe7526774ce04ea90db853ef7d9f095fe874d25933566a3d05a640b3984a8725d18dd0784a29c2c7d4ea1cc5094e3df26bc3d8c496e521e69de09ea70059cf48b346fd3509c8e55aa1a7708a772ad3a84f368d50e5d23858ab013792c841777f1025e272a754e876b02c7e6908f34e34e957dade64071321776718b57)
(pk 9 32 0xa9ad7b9acf42e690e66b1bb3ef7639de827aab0b889a76f326f71354718a06159a6166d3335ee83850af3595265d0b9a4f40335177740b726ac526f0899619a5d7985cd28b3bb89aa037bc39168c569e78629aa73a2c99e505ead6e3d010ac22e3713943bde3c21c87a29d4aff645b913e3743fdb9407d09d44216ebc8a02613130c7cd558d56a5d3480c9ade6a9dc27f12645cf59c3d532bf95dce9615c0de67743bfa43f11258a556e2f7a2c6752d061f88a3d145c0de163bcc06370045c177725842466546388af3284e4d7884e3030586d857bdf64b459a9abfe4d03cc61d3b85ce4c2062139cd52dcf38a4d23e2e99ab5a7fe7c8b8e05bd05d34e64d30c55ba74afe21a703576617a449987116668d0443bd4e74b0e667e25db1d04966a6661057450b0950e016e61f948ae7aedebdfd2214e95abcd1eab19a2dee77114bb341af549b3d47888840c2117518d83a85bd49a2c070950ed51ebb5fedd41717bdf63d6a9ce33176acca039dcd4d64d1a8f611f085c6ab36910e364d078a2e701cd54bdf))))))))
(br 104
(pk 0 0 0x0)
(br 154
(br 121
(br 134
(pk 9 33 0xeafa53abdbab3f84a43cd43b7da3d09d3231b612d88e659b24f771d6a2f6ce170a80f3405d38cedcb607484fb8ba9df5dd0e1a8490c66d61a653f4c627ceb328e64da3ceee234fe90f930e90cd3c72644a1c1e5b2dcc9d486759aeac4cdb22f331e497c5ec488aad07549c8756e43266d96c6d16d896fcca76a8f80d0dc1e03c4a1f6769f01654bdf28767d752daa367d7663674e405348605db090dbc4120d5b49b35e2e39a497cb7e622ff6f1e756cfed89c69187eb505a1df5077bb1cd765be0c5790d0d4cd9798f0d544bcdb1eefa8b2245bce0ec1f6e28923478b85843f4ed471f761e938856a8303ccafab38e059eee2a7173bbeaac075972389bcc70bdcd32516fa0e6512f4720a7af4d7fb883b5897462676389ebc66aaa5ba6f479cb5b7c17b2099180f1b5aa2cca00785dbaf80b72ce1cf1c0797d0f1bb8fca48dc5bc6738e3b58b66f0b1c71689c3683e7f20e26dc8924f6b2603f6f5a9fceff1b4c9d53fe8cef5f7aa1733d588b5f873dd7)
(br 116
(pk 9 32 0x10f728daf734d1c8be8a36612bb2df62110d3e8ec22bda94ce0a7d2d20c6c0208a8a942af408e76748569c472dc6f74eab0f166d22d0daec842215b348b75accea70286ffc9192794ea96e69d69537a675d9a642754ea01078ce7a8653bbc6bebcb769805f5063995b58dec1159ab5ad6e918f48075cd7ff0d8595a63bce7aff06998d6778857639b4f6ebe301d4e2d1986c0c3d36ca4ee6f16c89c896c14f6b4ce3af4d5317d36838445b3706dec0f38cad02af96ef422d30300f74844c46369f7025ad28e387f8ab2eb9ef4a351eb6265fa088680d0956df185644f3d6aec0dfa35528772a7f84a6a212add9d7f9f9c6d2f915382b40f4d1e1f3df54bb7d232eb8457dbdac5134f3aff34fe9a6f391e0b6635ee8066615b7b1abea7d5c4ad07b3e5f7fb75ae44f4f8de738c7d3a66347ab335e7a3aa49e70943834667ae203d311e6ea55d5eb0acf80b5a1eab735e05d32dd5b246e75a6a56b4ef63d3ab3fe3825359d7c6dd077fc3bd735e1c4dad2cdbdfa2895bf198807544255b5ec9edb146be4a1c24f38ac9a1596d446c89d517)
(br 164
(pk 9 32 0x17c6c6ebd85ff3032e9e24d81df9a3d8e7a4d92980ea939ab05b56e56743f1afd81ea2bd80636ff8ccd53bcee44518dc9b3d3ce0390af61f957c6f18e2de8e6b2f190f54dc471919119b0f67f93598ee6323b732af95878dfeaa9c62ca637c78e59c0f195ac94c116f5bcfec29e74a9ea462a2d9bbfc95037d97c9b1c5bc8821113beac763dc6d1cd3fe92adf484646c2956d6335ec3400fcdf51e4335807b111e06a1598cdc64d87af19ddbd85253128079101948de6e66f48dca1f9e731856ad666b498a47a0f59bb29c030ed561b3bb78c73dd343cc659df2530fc6655f11700e7d5dad9ea4607c881b79e78504aab17354a700c5d340f18bb8ff6f0508d9846cb480db8a9c1e52673906e95926b9cd9fc0ad3538d3a759c9b2fa3e4d64e21b02a4eb22ec706df6cfeceadbfa4fa5230a94e52f4723936885c436660d96f7b5b3d29f89de22df59677e92673070b)
(pk 9 27 0x37bfc0afa67e269be8e60638c5895764700e638fc1c85b3927a6ff492f81a44ebf5d856f3dc038589eae64daa68e1dfae69ece5214d29a649dedc4beb25116a1d4a234e3df4c5c1112f98255b43b29bfa5850bad4d7c7478de6769bcc2e27aaef7160f88a1c221aeb0c40b6f03d4eb3761105b8ae94ad36390c2ea9497fbcc44cc3efdc73379951e16f4545b81ee9a47bf9a9c8c7fbbec0f3189e538b8b4348f1280fbb0291f073d54781ebe00c37e89ef1c6ed385945fe874985be2b53621702819bee2f4ffbb295260f357dd9c27bf74582df63d5ef7c3773ac7f75583c45f116816a67d7148c3f094a29a87499133b0719daa5f2902c4781db63a0efa6ad71bdae177f9e4a53df6a7338738741c67369c6b348c512919e4c279a852f349dd088d71cb3f4771dd46ecb6bb69a47160d545e94e6b9d64d94c2e9231d90f8ddf77a1ce3df47a10b398d768b4e92fa95aec7427490785b91b))))
(br 118
(br 116
(pk 9 27 0x2280d65fe1b8ba0e870985ff3b156eb3f5b122d28482ed367fc70082ebd9a9a633c552826c73783cce8062e3e0bafe0b3b9bc0f67bd69d6826ed67d532fe5fc276e4a95bb154eecb70383eee7d7382c75b3a5c01d6e384d8349af0943f6ed30ed8e27d2a673adc65580df6a421d6bd4796417470eff8c3d84a44620fd42ede6508a3ecc22e710e5c17ee26be942417029e9ce120305be9a82ea9b4f558260fbaca6d8222e0e79e17173603a5da67a8fad52c922710f7aa963a2b0a1cc2cc7cfe6f4d33a48a5070952eb84bcd7d059262706bfce7fb294263e97a8f09450d43e839ea5578c02399d781af6a732b3c954db2d3c97ab04cbea49d37707b274d7f19804d3b2a77f92f78cd7c2b4f5ec29099954f35c42de08a537fd53a54e1673f28ab0041e1284a690d52c2c92b74d4a1f1e8bb3ea74380c43ff338b22e297f88a69858383bab37eb94a8f0084c036ba48de0f04c173788a9debec6f113bdfd0e670a70f54c5bb6b)
(pk 9 32 0x23f7c066fddbb4e3328b46af57b43a6bfd6c4a612050bd7307f4d09dee79cef19b3eed2cef86377c9758d4759886ab29af1ee15f6517fa1fcced8391694177d9c6cfa9515daff5b672f79e3d099eeab5ed4a6567a0f8ed706797378921a6603675ea9d6a430d526284a25ec81a2f6c03ff82d1adb9a074b7151ecfe129ac0c7c451ce6acfe060d7fc9866229a9cedf229981a387b6426b300e930b0268a239e0d3cf37c938c8e033300e6856bc6b301dbe0d6383cab0feb88af75731691d6bd530ff4d2e210f8170f6de8f0f91f9fd531bc1e2da679e0b9bec86d93188fb77b1927fa5c661b66b7c2c0ff7c6c42f25bc164d965c6933575c69c55bb382611e9cdf9738c4534257f99cc632bcdbc3149fa37c8c6f53e7964476233c6d959313693099aa54c2eddeeb45bbd8d4c63585a0e2d6ba2d244462cf29))
(br 106
(br 96
(pk 5 12 0x1666d630e95fd076c8e33cbf15923c265b716f81524c734dfa3)
(br 184
(pk 8 26 0xab38fb734e8c11a95c442bf9d4bea367c8ad563805da45098b20763d7b07a0e09a2a56b4d67356289cc74d89f22369fdba9a47c1f3da943be390ceaad597267b3dc38ad07b7837b713e4300ad78743f711736d8a1c428f52b395ba603c6a8fc52275ccf60863eb5ee33a9d3a80473726bd1b3ed3004d55b9df1cd712ed36967fcb769b3d80425c58ee71ae0a87369d4ce31e9a0ec19ce3310edca9b907d69efa51cebe34c1fee44663e7b02805db245ed9ccf478edb01b0793612ab9d69263c8b9ecb701597f88fe36fe8e74967baf5b9ac66cfaecb7677f96f7c25da35d93e92c81c33dbf71aa07d690def35)
(br 113
(pk 0 0 0x0)
(br 88
(pk 9 31 0xd6152fa975dda0510ad9ebe936b43dad3517bb61d3d1cd647c1b8b0c3f4fb243dba290db3d9dd7f73ae671abb5f472bf99ddafb5a4f60d914517b456ab96697bebc7db972a284cd736fbc5d8856e9acf6dfd72eb4c7e33538212e86cef4596c09cd6e9add533ddfdaa6fe2036f55ae649c461ebeb738d6b1cf46a87153e93aa5d828434e331e976df24a099767338eb47ac77d00a139a8d8fd1aef48ef32be90fd49539ce873871e8e38f52b1ea6dd1b1c8f8f445face35baf353fa73a718cc130fb1f3d909dae5f439bc258e92a9b7a54add1b42531b152d0d78eba0f1ca5edbb7fd74d0e80dbf9edbb897f83698469cbf97c88c3b0dbe84a951e3567bb63edc669dcb74e26dbaa66b67c3a128050ec75284cf46bdd0ceec9a7329c1eea80997fbbd3dae5a19889139e81fae06a1e03f4f396685f86bcb40de256db925b1cd7b04d4ace9f669d5338b46b0112bbbae5b1cdf5c62f76f4f2199)
(pk 8 29 0x1afedf4adbb1f7ae15a4675525d7884d7bb35c2324bb1d63bb74cd32d1374d6efb3f9cda95638362cc9ae3603c6d1086d8eed7b916b426568bffd728554a09c576add8e1ba72b15d036ed06a9d4a36856686dbb3315aac75d3413e23598eadd7318263510b54bb2ec11bb1985402d6515094ebaa2d25426a79924f1265aacf61b7a2e80376dd1b5a67a330d9d5538d5b163bebb5eee334dae3584cc62236b3d99c09d3b89746bfe2deb4f40292cfbb4254a35df29c77dec0aebc88c25baa567b0ebe845e87c6a0af12659dbf6c0de7494d6ecf6a73180ffa010976b1d6ecea367c026353b4ce33f484bb57f7d63fd8e6352f6135280f7a0ac8d6c53cda21f5a03c7d25c932ff199169cf5c46d008cbadf9729)))))
(pk 9 38 0x5582a4783b22118b3921e4f6353bc6f1b06de7b2e722ed53406ff09450d64c418da4d5a6f111b91c25141e8733fd288b564701d2e07b387bd688a1c1a6c6da548b7612a51a81a5c0292f7dec67cbdd6d94509439ef438a9166acc8e47cb965c99f5c36356363db2ba2f60f0186a73d5f124df4673d4d7d2d606a1a9f57ac2327b03df25f7d952acd06ff31a6a9d9f0abeb4d7b3baec56a5cf42a492fb7425f59ff31cd4637f79dc36634d76b7a291ccecf65d5aa2dd7ade796d4aed092fb3a5d7bbeb759ec12e3675b3da29756be60d0ece3675ebebdc24d4e772a9cce87019ac019aab64daa037c44212b77d83d2eb2cf673915aa6b331da937d354d54acf6bbde13e4ab4075da5cd6520e4e23b0938c756b54d9d1cd6af50d7b9c23648fa53ee7f53835157b228769212e5597d354384fa8dab42b7b199dd2a128b7100b3bfdaecf17))))
(br 121
(br 172
(br 106
(br 98
(pk 9 27 0x15a72b367b69fc6675e0e6e439fbc583c03ccf88348bbd889ae2b8759f09466736e6235e128cf4f2df0f1a6d70fd4ae73ad05316a7fe90e346bf3d94f465b81ece03e4a3c8a45399a83f52d93109c0dde9d425ceaddc6163ee368b7f7ad293ba46bb34f82b7a93ab566368b56efb3a84abdb76dac97d47f20574e3027a66414a0d770ac0a2aec5a05228ea85067569cb78737f4f2b73e0f3e514ae3541ff49dc456ebd2215f7d421f9dd5a2504b463af29671dcd3d5ef6455eed85b64c29a7cf7e41afe74556b3eae6ceaf1c203cd3c42ebc8307c8c67ce75a75e3f35dbe210fc04399b4a1b2e2149bae4cea311a737491e7b03e2c3755dc8e37a356b87e05cc6609d71a471636ff48440f538d7dd69ee399123dd674a7b28b5ecbdc3917c4d393f9cf052ab8e9a76f9bae566c21fa0c0b9a1af0a67529ef648eed64f92916b95a52abacacdafd79b99df4f17)
(br 96
(pk 5 14 0x71a123baf3bd141a4f65eed88ac81494ceeb7)
(br 134
(pk 7 21 0x38b083f0af85f235be56f3c6fc46f45912f776617ace87a3febe1cead306bfdc5e6c578a22c767c6e6627b19efd9966076c54e1ad5dc472d367c9ef3ccf7a43db29fe51e7c627bbdb7303f0867fb7c4d42db34267f08fc75d664c13a8b03c6d3d7fad8f498c7523ada3d16cef101ecdb149a9d9c371159dcabb3bda7a4e783447c2df2469b5b1e9115088e6ab25f77)
(pk 9 26 0x3367d46d71bf89de0d29f0e95d26b7592f9b46a562c247870e4ade26d41b7c723f30a0767f43af1b3a7143e1b3265dc471766143fb3539b59fcb7d88b336ab9bdc9b49a2813add4a6e53b5d6932eebc65f918293bc1e8ae5069b4ccbba749c33471abfdae6b8fc6b831dc5245be1bf10daae2bc38a71a8a4c66a8cc3f41a1dc4457b37484ae02e686bc7253526bd5b673210fc66f49e7807cfa986f6e5298a533be330a6e527700fd3f81cea253cf15dbc9fcb724d68f759ab4dd6f52cca5338c986d91db2460d48adccb8b0f23b3a8b19ce90e2477a6ea3459d5a6ebc2567cef088f5a63bccc1e03edd46f722b387e27b5bdeecca73d038671983e1c1dd897b0d54e6c73cbbc6d87ab6bb99ce8e3034cd4293804ef10adaf6a77bbb833d299aa47c56ebdb4ce23b0fd46dd52c98cf4a6330fc5bbe1b5879de75458150e351621fd9f9))))
(br 118
(br 122
(pk 7 19 0x1705de87e112247336b98d3462061121269ee79aa6bb78ef6a0b95b9f64b2ff2c8bd582f1648c37d6ace643f65815ba13d9d56a30096fae33b5e2cd5bd9a6037facab8ab658bef817df3549a660bd93bcdd8f1bddd146a9945de3)
(pk 9 27 0x630276f89d43b0ab35e32f7e665def4d5dbcf7b75b0cd471542b51aa1cee2281bd3548a5d109dcbdffef9560f32ece107ade3d3349c8e8b02769b7d6ad7cb22478c49b6173a0ceaca4bd95e4d9e1be1de9884ee8a18bdcb38d652a3d22ba4cb355bb5d0e3df76b2846f19b7d6668fcb307319e9af64737a9eec5e3bb932af08de6599bfc8985fe8a17df1c764ab166c88bfb97b310cf3ca1111fd687bd33aad4ef6c59f10ad8a46d1df6e675dacd8df647343986f6189a8d60f67a2c3f3541467c7bdd115ca17035083472d394eb3278842b3a81be15ed815b18a4627cd02ee041aab0919aa4f3dd915351dbc0379b7795a752b874ad330798e6a0df14dd4a71915d56de8250906a1c7e4d26af63081aba1d810ceecef1aff95a7a1baee28ef175b772d9dc69deeecef0dc1e71a1f5c528b948662b93c62b6176baf6ffcf21cddb7453faf6c292166e4a290ec5bba477a4d789fc625bcd6580ac27b6dee5ba31e842062d59b3d4eb75a5ed96675eb79199))
(br 100
(pk 9 30 0x514988e4b65d24cd37a9fe5beb5598ceaca74db23e6ac6bbad779a4c9e1fa46772143dab6ba4d0e719748edd32dae3563d6e559a8c50a65d3b0a2ad9f49f16f33c8ab6d5acc589c64cd56f87ff21edbf72290a315a87e632fa49bdbeb769bdef61a997af348915bad357367f13f9c61dbfd85591682535375cb5d0e1ae5bcc6c0dd58d534ee91914883c214cbab0d84b3d25f25b4d48eee633d2accedec8956b2d749a0c0714b0a9193dbaf078856f5187ea7bb3886d6e936c4de950fd2321576ae00646673bd3506b631374cff33967c730a5fd39d49077b109094f38a7f4c78ff71c99e70fc4918fc8b563d5b5110943a6bcedc9ae51c7c50689df76dcf4538895fe5f0916a1cb7d89c405e6937b1cd38ab7cbd16a1c24075ed27be33cab8a89df614d9c5279dfe8779a4a9ccc48d278add6d42f9116f8b54e936f06212f5c4b11dcce7a128769a4f2c48f8ad4ead30943b6207d92d9c8e612870df234a7f5e33f389e9d2cea3dfd25d188b1e229d71f239a48484a07b2cfcfc50edf59f703638dca296f2f88b1674f452f737b7d6e03825ab16abe7b)
(br 122
(br 76
(pk 7 18 0x735ec9eaf68a59dd3bdcadecb009f2e4d34bb174389d06d1ddcbb3334d96ae5d93cab19dd32143a13ef87e5de780ad5093d58d8cd279ec4d41bfd8eb713c361fb3ddec667791d0eb33d99)
(pk 9 38 0xd9bffe33db3e991cc6fae11f3d8919c92c7bf24223d9b6af48e64a4e442334abdfb64c8dcc61fb4fe8ab2399ae9a7a4d8f1f3a2f1519e901535c514f5bf88c71b6716ab7c9edca9a1fad4b3ff4e8b68fa6c3c5aa8d1cb3ff4223de9c56bae363bc39f1ad2b44a6b9aa0384bb732cfb0f51a4d5b7b0e6bdac8855c67be2ff67cf1be8e7c914380eb277a0d342525b941a31770b25bbd6b9138ffa4e4d5723e780b9c988fbe0b732b2452723e784acb1a99d26575abfc0e597546d0a6c3ce2a31aaf6d31b40755d086c064f04d21e2577fd46a930fd1da7be367436830a603559decc776b8346a7a8a87008dba9180dca9301d5a2c4f391599ea8f64767c9d9626e846d0da8cc63be643f71264dde23687e1b5593c47c28b88e0dbb999be0f3b7aebea89ce53514254956be488cc39bd5199d439e4d56b3ad34985ccef7658d59ec8e7a6fbba840e05017772faf7a679d3466278195c17b3d78f959baf61e67cf418dc9ed8535ab5ca778b36cc43f3923ab110af6b501a85348aee595ed66a3454c99ffc67762b956e247b68adf47af6d74d0bbaf6f))
(br 64
(pk 8 43 0x7c6ff990f6dd3fc14cb933948542bb092ffd580727196060791de70b5fe47499dc7d499798dd9f5199cb5ae079e76d3cef62c43ea3df9599f48f4aecbe4a6c3e29e7238f3615732faa5baf364759bfc0ead2649dddc08cbabdf23dc6018f8ffe652c369e757ea801d6f991cae07a54f576ddf724e2e3d04bf201a59fee30ba4c3b5d13385465f0b6cc45ee7523aed6d03c9975e22c3def34997730ee9355c7771868ba59cce7b35d4e7a5767bb272de1fa1cd50c4096de4a61ec446a015d35631bdaf9c7a5dc42173541ab33d7c9f20f591be84ae72df2ea9c8f9eb5)
(br 116
(br 88
(pk 8 25 0x16d9c94d42509e95b0fcef1cd5dd78aebcd39c4dcb6ebe8c75e77adab989f20a33db1c6257e26a4d21d5d07fe358b83aa505edbd2295eec718f41eb6a95b8eab397c96ee13d6c35338dd760d50a6b4d0e94fe5731bcf3d87e2112ffc2f7b19cf4eef91b11c0791d6d7bbbad11d9ec77313d5b25b1c3f1dddead0baec36ebd6e07eb8dccf31b52bd29649deebc1b1f3eba8c960d9ed6967c47ad7e535d6fe31eadb5eacf547e3d2476cf95f008cb3a34386cb66a6225adab46b34c75ba2b3eb3692a318decbc94af5ae25e98f592a684bb63b2aef65ee49341e3da31ed9b2791)
(pk 8 30 0x32f992d52ae6dd658c48e1fa953432d684534d303508044e95c5727a9546b66e97de9bb7b1887e7477719447ad5d97dba32a5b784407b78dfea9dd4a0dabf391923fe9375f49373dacc471baf2dd7d8152a316043307b79aa096668f06b65191115f4bd20c46f63951ffcef0869c4b5e33e3ad772cc6559be93951c45ba1ee7365d9dd7b0121c456e4954e7b9ec3f039b0dc0f6f27845ba27f6154e7255687e1edf189ffd232513e1ec3f3b89d26d35f18c6af089195715bcef2ad0e8eff67b0959eb88f13663844f0f684ec2be4c2961fbcdfd2ba49a36d7ce98445f2ba41bad29))
(br 102
(pk 9 33 0xff674481d5b5dcaff069c9118e4cae078ebc0e69d7b5870206134e06bbb0f0ae48eb992c1a1206b3841632753ef84d2d036fa9ecc94c29d276c5857b876318a15c8c9e13cc34eb22e10842656108c8c0d2675e2525361edf0b94e4f246f3836f608b37af2d3b97dbe06bfd1ef95ecc2e1092118448765f06bfe9c0d89ef7030b69d645cd34a778c7c915e3392a842e593f387d5425957c255c9c27e1e770b52cd67247fb929be912ce457c3ba08897840dee1b8b87b0b6ace30dafce2b90844c092caf7b03ccc1b1f8ee55b385baed892caec3c1bc2b3cf60c442ad033925361ecf61ffc6e201553f26051edd2f91c4222f3509dc0f4d51956ff4b12d5c12956034de271470b145ebd9ece225fe078ff4b01a2bb9857a0190ac9c4064708ef26d75d16dbd8b7ae1d24a012ad9cb6f4719ac1aa177e26ba599ed5c3f34c46c9c49e2d0be7867aebe318b942b10835dc9ed062db7b1b84835159ecb4c647519e81a015ec3a27baf3923a0c1e3259ac3c2eb3110fd4e57bb)
(br 94
(pk 8 27 0x38cabce87ac098dd7804edfa73bc5108d67fc9225c24524e131a6ac84a79c6d49c89fe4261bb0ef4ffd2712dc5a3074a2fb8ae6458789e79dfd2c2af1aed1eba4765a81a8a45c40f61ebb7d2870bee35671813af1addbebda8c3f1b73c59375841294a1d4bc431cfb66113d674ccfbc94be6594db72f7be3b957a60f38da97b43dd8cdd7978c52065edaa967ca4b3e4c71c2df1c70f030ed9af49c1db0a1dd7909560f5d9bac2ee9367b38932af0f15b8535975ecf5dab9ba87d771b1cf9ab110272fbdc77b322db8efbe2d61e11ebc3f13cc69a716a86a4bb2675d79aa00d5b394f6a3bacbdd6eebe4c63d5eb867bddd89287ef75d998c6c2335db3d5c2ffc94e7b)
(pk 9 28 0x977617f4e4c45dc1733247ba09776dd77017f87e2786e9e95091c62017fbbe109e529a616a8ae7ad73ce6b93c2e22dd7f9ff4f64bb5911303565b30ab8d58ebdad514ce7ad729f1b9d59d14a4f3d8e2623d3dea6985350d5569a8a87427dd2ad5a71389bb9fd66c8a1e4693149c5251aa6fc96ef67cd19c59f5b9aa7a07ab59c6a9eb92ed6a0d24a9aa73552c225692c92e7fd71252557052d5df1c6cfaf1ad47107adbb97c77bdadd46576b8d3775b4b29daa23cd1abbe42743a8c96354785d259d72022b983da733e7b1aee8b9b35e1392d4a3133dbe5c08026d2475611ad2cf0f29d252479fe2bb75e421f806db6b8b4e50e35223811165498c55adf029a129dece78604daf57b0959ecae7f9a80f6738cb34edd2530c6ecbb033ff7ccf7b9d5807de3931231abbb2def14b575ef395635c3c5591332ad1479de956457b6a978ecc1dc385ed9f3d8f48351e5b3551867145b4afc93d8046af535be1f8f6c83f5ad2ceb99ed29b0f1dfaf2b9f2439e6f9487ab5645ba2e75e29115d8cc2e06981598da3348c0c9f27)))))))))
(br 134
(br 106
(pk 7 21 0x991bcb3e3c529fc129b723749d878b14cb588ba1a5167c46e525626f1f3d0bbc57cebd2363b7d946d33d9d15133c4ce6f63db0dd71e7b3fb627a9d2c3d8e670ec6c5f038b748c6c24ce06f4f72b6a163871b9dd17ba16f00f1b3950c1ce251396b93)
(pk 9 38 0x1ba49a1d029d2ebd45f64b7aa83b62b7188532f8b449a3cbe8716add4574de36639c9c6cfef55f1a29453a558a0e7a316597d1c24d0364ce6f658ec6e8de740d96ef8cf6ab301c20f3dbf26877f87ecb0a6038b4ba2e77aec389c46e1d6eebc1ea98b42a1fb7d6abecf409671da6bc6b6839959667528370d8b5341e5f5b4799cdd5b21f8e06c1f6f26529c64f3a4981c933929164c58eebd233f3add6a2c4816f89e9736e9748e938bbec729253d8567f67509d07205668f33f1c3eb775e317fb7c58758bab027b969adc3eb65993329be2d78c8bfe922f7cb78724e948783881b31bcb46d17eac1ca8a05566fdd103271491ea40dada6c9a1c8b6c5c90e29a0e2073a292f8a28ec3c9363b3b7d76ebd6e312580eab7d8b50a5b4ba5b7555885318ad5beebd3a4b7879e97dfe2d65a4eb2039deab6a86f599e4a4d79d5428f4d33b6ab61df15735d2939165a3699c5214716de67438dabb17354492622b34d698a49692ce876875285d64bacb2f84aac3ed622a1c73562dd121d21ffcf5077c6ab0ab2c965f2380e6f99))
(br 106
(pk 8 31 0x38a4b3a14d6ea4c95775aa57fd4cf4a68775e7d2bc6ac4589441ad7e4adceaa1639e9298756d0ea57d99d9e529d2919a4a91d851e25b1c6844a6a2b710bec3f728acfe6fb8d996e731569c999eee478ba0e01fa78a5c523593d38acb7c44879be6e7a71368a25210f438e91d1a7c9339eb1d3a41e67afb901e49e79cc6c933389fba07f421b0f99fc53227ad5985122072ccd71e6733ed9c524be1b23a0cde38e7eea0e8f7a9d2568859d009bdfe1fa3d6eb133c0ff3ea71ccf579912990752a84eed893f89)
(br 99
(br 122
(pk 7 20 0x638b352cc82f1ed2598856bcb37a836fac895f3b61b55aab38c811b24f4c69126deab3d45b3aa99589ca5568fe78dd33dbe4dc94a5b9372902dcd856ec38a58b702a541d15ca9a033d7c687558b13b9ca67757c52b4da4d66f1a63cc4b61b01836d523b73598c5167793917964b)
(pk 9 32 0x1b39479aa8a656ea2f3c3b266786ea6fb6143b41d8e8b8f6fadd65344fb3e722dc6d65355a732627b3a41d4df68107236fbcf171de4e2040d5223f1d4a7ad22cb8e7da926690bb595637a07fc690da4aac3ec2e5803c6f3d27595a8bf1efb41d662785d6c8e6b6580cd30e34988621badea2938533bd767703d0eb50b91f16811219e3a8356b7cd57f91c2ee5936999f1e6f7d836066b615522a1ec59ba15d3568856e93b7cd209b23f0f5850bb48494ad3108dc377a699ea382f5a5b6b105c0c4d13666ed4855aca533dadc66f0c7e3185f30385307558cf5989194d66913c3b4d0eaf2c280f755a813cd660389fd5aa533f0ad314aacb4c70c6959f0d9368fa98139e34f3cc4de175580e1bce8b752e78b61c51b601c2e0f890ecbe041cd9f4b1183a8155e583aa946e21dd37595f2544eceb3e1f5b6384eb8cd6f8d5a311ee9e7aa40755854debf3217dbe6ef149a4854eea913d02171bc4825a56c0f52b4d7413db3e294e9830f62785d8edf5624cb55cac2a4eb55937b89c8775b54a4b4c2edf2e9bd656b9e5a1f9af742a1b40dea83799ff4b))
(pk 9 28 0x9a0ecef96ff4392312153bd4a5f2640c96933901e36b5025dd5706b211fc502b62d2c8d6e4de8761e8f75e29168df762c42e85146ccee38c997c3f1685cee8e2040c01dbd2c7fbb8e240aad87aec85a7b7d6a55d2acc4e9ddd7e78520627a29aa360864c42e3a95a471a52f92c5a1b37cc86f348f67227747219ef7bab74e96fab11cb55c58eb50a9a4243f18c58851bd166b6f4793685599354b3eb73d558d662cea1dba18d2996be0ec1e32d166f3ce03e2c9a1c6c6b5bcf19f7b22c6dc8854b04b2ad0a428bcf3bf123c1a51e07031a50aab6f1892cff6b15eec0f0fcf442d922e74cf1b3971ad156de292b45d52dd43a959ece89e1b71991e6d64c8b87e936fb3dc516b53913a636ff3ba1d42b5086f66713e1fa280e0daad9d79a8466c88d9f45032ede8b15b31c9ed3549ac2e691b462155283f128b5d)))))
(br 131
(pk 9 29 0x2d8ed528767eaeac0e31d916a4a1cce8201c1e1fa691ea5df2cc8e5cf3cb00f5b4ccbec4df3289049bed6520e732b3fa32e796d3458a0eb348c55b7cdd348e9779a08f3bbb627cc70333c4b295a2ede4925f7d650247ae9a240ad85d537d3cf2e2c0de65528f6b13e719756d0e9752a0e8b0f600daf7d531c9503ba10b766f5b4587b37d165149d343f679bd946d56c98ff00e214d09036f2e95b2e7fa3f4468ef953034bad7c567a08ab6f0941409fe5de8d091f161097621df0786e6f65aa6675b48e7d8a8b50b3d1f6a5d9077d3651bf496c55e58a285799028f2cf477d0474b33783a0f1f9ca2047515a30e1ad344206b671a1c8103c4f0fd9f32458bade3e103766f0b94b6a121287e0913b4279c33606df67ece98b74add56beb2d26d507fa1542df2668cc8a4626703c13ede3f24ec95b9e33b54215664c52dd4b9754a876b3456eac26247268b75e753bdb110b3c3ea1354a236a68139f324dff2a764931f92ed1170b)
(br 116
(br 152
(pk 6 20 0x9a83804ae0780d2e6a1798e632c10e78ecf86fa669df5cb21c4889c4a1e54650edfe0ee54d6c2bed0f6e03b01c88954acafe0ef0a3edd)
(br 200
(pk 8 30 0x5d8fa635b52e776be73aaa98886e1dd2b1cd3b714f1fad6e9a2ada943893761f04c3f4badc2e423292b5a6fb1cc9fc3285cde0169888dfe99cf505537fe9f3ce8c29e678bdd9371e37936c8887ceeff7aafa5dc3a3f2c3182dba928f678766579aa443a5bb34e8c4a1c3acfb754243639ea29107f45fefab2f31cccf7714fa99e646be49e67dffbc63af5294d489b8f379f6ac1f1cd1e6f593ba4687cb0534a5947e5be8762e21c8fd81f12a1593b80ce31889d3ef5ef354d1e09995564fe049e9138cd3fa098e6cf0e8051e655fcef55d18a7b3cc6fb6f489273ae68aff3793629e2396f3137232943b26de4a07e48df3fb3ec733ea475fa0bade5)
(pk 9 31 0x2091e5934ddce6cfe44f6d9f11d6ff41db1fe3410e6fb52528f9f56d1e1cf3c4fec2c3b8cfa076fa9b096dd24178f33e1d0553d89b17d24d90f89e42acda217ab10e132cdab70ad116a94cb962adf762de058fd13ab371875140737b3f99774652dafe079dc9769aac6e392adcb9a3dbd348e67f9183b21e97cf2a70a54b4fe95cf1eb4372a7fe42b0b4a568df2e2e039dda35e1ce5c873711ddd3595b154c3e17cb1c76bd6e89c3eabc89fce30fa2aed7d4f5f67c71e371db1d04a980f4a0fb3e825bfd63bef0a52c390ec29bdb16987d5b9643b0ab738df48553c6f43b4d06a4e54137a50f2dfd479dd762dcf22614934bbbe624bbada3d3454d6d4c2c43b4443c78baad3f5a537acc16a93e967f83832c1d78dfe6f29eb61726bc83e989fd9ea96ef9890b7a53e97c62d239118aada2b329)))
(pk 9 32 0x1524aef8459f41b205db965940d0fc38cbb2812dc483e54fccca3942d6df4ca2596ad0a5429572b4c3f35546ad93032c9d9adab596315b5e67722f51ca455a07bbc97ab023a62502c6954541c814e9799ea79df639adc3f4b84a91b3923be1402deb1e27a5c0bb6b791b4df4ea99d7f1703f0bff2b814d980ea3933d4bbebaf6154aaddf03a3f3965cb7fe5d1432301d56c641409ac11e508dd8f9fed507e160459afa1e51709787a15b4995b3a26585a411f359957485df4cfa26f5fcee9a576fbfed4226312e456a3104b1887b28e6b728847620bc9cbac3ec92a520bcd32ccaee65d5997f407d364abea27229332a8c6e27acc8fca5963ad167441e6715be62dd68f94f0b84a4dbc372ce9a4d02df033731ac0393b29acf09827749a6fbb92e034d5d9441367c87faab23f6241771cc47c9a6c9ad16a92f8e7d7a41923af9347a1c6284eabb76423665905e3eb48f19f2253d535a876f49e92b6c4fe79d4c9b14aac7c2215bca46c9dd7f6ebfc52ab6c5f44db591efb2628c5ce61df9ed5269a6efbe5bb71aadfc3c220f33a2dc607eb553614ce10eea044396d93206c87c53fcc23f4cf9685)))))))))),
(br 142
(br 104
(br 131
(pk 9 33 0x32bddf5f6efd6b3e1b1363e22d9d5e5ef15c83fef32d0a3df144aa94100d52cb410ac7945b3a1f499cd2a1382dfb76aa59e835cc1fd891774dd019c9364333a4d978441c2021220bb7ec795d889ddbbf4e6f2f02e6998c6e4d81fdb3ffe0b40cfba9ab9765dfd9cacc954141805febea93529cb2c859a1d2b86e485421c58f0ce853937a9d85962f094b80c5bc58b2b91e3aee4783b2d5d10aad6ff122c01dfb26eb543bbecdd72ce2f3eb293eeb42f9217ab5e639bdd24834a8f21354ad4d893ad528bfb4827239a3cc46ae8b76a4b7cd5cb19c12dbe124bb4042472a532b74de8f26cb78203498b1a08acf536513cbbf365349416c42e6c65c0b5651a726aaa4bd97747203c59a62a329ab1e458933e5db785b043a6a8cb1e4783869b4a34d52ee3d94ba8bcb1c8e2031a72ea7a65b47684ecf89e156c4fb17548e65c9badd7)
(br 141
(pk 6 27 0xde5dbb7a6fb394f45806857bbb59e1d711e62b1d646992722f53966084a1cc565a4c68f7fc9b26ad1ee8b82d3fb)
(br 161
(pk 9 30 0x29d5e2806aa7782b12bde42a2cea82459dee769e10954ee28b548bd5aa518711911b4dc5ef45893aadd42019e59eb205373b0c111e12e3155acf10a845ede39ddc374169248ec696721668f7aa4ca0601307035b9cc537bdc3b33a09dc8571109ce84e496545cddd1ee83afe53c0c7976b3c3b39d048522300da4422f33808dd01041e3c4bdce40c3b8a213a824f269339a6dd4bb4608068500f89aa2b80306c847c5b743b0eb3a023729ef7b88f554f7575da0e6533b9cd3addf184c2d3df21a9e3cee723334bdd9ead0b90a6f0ed24bb8215354e75933b8911e6479a68b66d88da241d3ba5e594c2a7917dc8622e1720673b3e47b77b54a3751ea53f38156e72210081854eaa9591d22f117b3c3b3096e26085db32403ad21676085df82bead11b44d89bdf38ceee24d7aa504d2bc85c4a54590bb89ab076f1a6765d0ec8f0ac5b3d2e92ca60b60892b2a2d2e5e47b925d047409d332aa8250753c111dadd7)
(pk 9 30 0x4957393d5be6a8dd3290f5ccb57499c8fa72992e6d675da0665b9ca791f160e90abb152997be292d674a7a2de803573d526ddf70f4b4bc52c11255c0612cf00a153b01b3e77659cb29af1b3d2482ca97d77692516c3dbe657b1e4149f712608e932e9c6546a4bb5ee1b4ed9653dbcd71dded4c0b51b2587b3ddad36f3543a4b7825e2de3c495721b3e770d94f7b84bb56e5b27644a946f7b3e72a565a4c8eca57b246fb89e6367b4d1655457d9647a97997342b3b86cde119d9551a9373926a7b89aa2a2cc7b299c9af3497f54b3e6ed24d2a4c97cb0d93b5d955fe71aa6fb4576a4d8ecb3d1b9cb29a49b5878bc5c10c657a4dc77681a4deeff4bb45259e2f45854cecc8d3ed1a772f23684df7a80139de8d85fda06c5e5aa1094ba038ad9f164bdc57f67955f6158dc7a99ace4837461146a9ddacfb886ffc4723e2b3a19893f3a8cba03856128051a7a819c8b25f3b2cd64ee92729732bdd3b01e982eacc97fadc5a692f4694f6f955dadd01a2cd2343383260ba69eb8f8437178cc7a1b46ef9c9dc00c6a68f242d9b4d15ae8b2bb39ae2762f3965eb9ea0bfbc8539dc4116f8d0cde965feb33aa9a2d151ceab254e67ad))))
(br 130
(pk 8 35 0x2cc7101890e7935a3e1707f3cbe9301f031ec99710a0e5f4d6799708678e3d01a76a343b7d66adfa1ee16704ab5e6fa5f599340f5c4ef0ab4befafb7f889683e2a228fb2faebb0bb7bde0fe100f7cd72baa429a2bde93aa6cfe24d4a61ece5fe670aa4c7812ed69e7a09df47a0dc55d8e670945afaff7da2adc44f56b8f5aee2671627637ebb7ccc1e01fe121e758dbd38c244f9d52672f72fa1d1e155181e7d571e54ed705fde6501ab4e78d19c0deefd26d6ae50089f3ad52ce8375a1fae90abdd09ecc1b5d17f3d5313c6f46e14799fbe12f403de815ea3b9eab4c61fa3c258e152eb7c4f5707ac27afd172e9bde6c94c425f54bdd5a65e2568f8117a363dc72e90e4f3f387d74819844f2b8881e2d5d816ac7a799f83ed5)
(br 122
(br 96
(pk 8 27 0x1ef7fb74ae475911cb5254622e08a48eca645b2c8907c7d71c63cc27208f83fda3ac36014d35b5d4f14f7a33a0becd27ab25e1695c23be73b886cf517ac9e9ae947a7d6a7e78bcdecae691b5f59ce92b2cf93023c43a69d319a76d77d8b4f53f0f78befeb01da272bb8790535ec9cf5a0bec802ae8b0efdd9f93fdf7d9c6291e6649bb0c48b7513ef8da66e94f348856ef8da66edf17bec369ab293509124a6b9c9b04bea6756bed15bf0e0ce3c87d359a2cd253df63ceb9c67ebb417a6776b3eb724adc8846284a01698cce71e566a11eb4bed26874dfac49498df2f451d26e4926c0ab722dd3192ae544ecf5e46ecefb3ed267e82572277fbed1603aec661d1e75c371988a1c9b45beb0e815236913766f69dfd)
(pk 9 31 0x27e22573d5ae2e9fa1b7fdec313327eff3d0317b875d2dd0e6c47a9807f64d4fc543e72c11dc1e8f0ccd7297fc2f9f9f58d83644588ddbe374c4befaceb4995da71fc5761795c3617af97b6bd68cd2350a7f644d6bbec6dba53f2e9fac6e7917c3697d4c0ed68f91e9afa5e1d5bb4c1a754d0bef6ebee949ab5052303cae8a56a13add13afa9d75ce23efb5d86ecf3c72e7aedbe07cec3680fdd999aa057faf1bceb458bd51bafec3da4df17eca1d87aac453f2cfebd13455add37cf2b3292289efad25f69f8cad29d8ee065effcbdb55565a7382d6ecce69d29a68f7b1681eee0d5af7dadc8a75916b5961f2f79f5bb3df683478cdcaeddf2180415117a15a1fd74faa762212b3c860d31beeed810cdf5260822eed37a9a66703d6e7a0a6fa95b17f9e41de2bb5048616c9239ea3bdb9f7fc1a017d9a6f67a0705ef7441f6ab89ce3d2b6ed0e75218045e1287c95178f39e4d670f64924bccffeb719cb50459bd0797bfbfac9d8e71f578b))
(br 118
(br 96
(pk 9 28 0x6b9af04bde120bd51aa704bd4fcaefb639bace4d04fbd57b2bb5da30e91b0f135061ecde5b0b3a7617a53f57f3a35643a827e759b55b458798cb4ee4b9ce771d90e43ebb3fb7d6e7253d09616eb4c2f48f253deaacdbf9ce04bc3cc270659b5d6d7799c6c22f870ee0e0b5672d7b4695c2be5e1edf0f6d1769d4ee9db1e4c2d53bfcdd53d1a129da7e3d7ed234901d274a01d84eb29e41d965ade46916ec92f508dec33d70eba5671dd6fbe54cc65e178dc454213a3165eda39e529cebd99c5ec939ace6e8d0cf349f16eaeee59a1438979a21494139d1ab2a33c9ef69eb8eec2f47252cb5a94bc4fed1fa3eeb8464a69362895377a925e9769a1f29e6753b9c1bc9933eef8c2a89ce754ae9dfd8ef1a044de93678a12b3e37f695d4eb5d962f08c903743cddf0fbb5421fa46a7592851c5e23a68dbd87adf59233fad)
(br 92
(br 176
(pk 6 16 0x29edf7a953398c0207af644f35a2b229edf09596c4dff729774bc7aaf74265beb8a17cec7a8a0311593c94c6cf491befa9167697329e671f)
(br 76
(pk 8 38 0x227d7019e90ccdeea563bb40a576987504eacf1b9252aad7d29ecf3b6ed5603e2c0ad39d8a4a20cca24177ebb4c0f01d16456a1fafe15906683b2b8747c33df00e6503d9fa26719fde01808faed63b2d045e792aad533b6eb7a69c221f8a10de8dc258ecb094012f01d65a2091f49fac4a7f52929aec02a745b7d56bc734826e8ade91494406f50f4bc4f9d42b452bbde07a8406d14ec2fdffb01bae1beb44ea940aed0893c94cef55cd0bfec9bef318676bcda135de75a88266f7bb089d7a66b8fc75908749a330335efe1b809369c29e22a1d880ec95cf7568f85604578e6c50f8de225eed2da2f26c443def494a524d528bd94750f8e8528fec45e588bbd71787dda07bf7b)
(pk 8 28 0x14451faed2b4330d7ca6669d2c3c748796525313f9ff576effd2b5d6237b39cb74102b3eed492533ac3a07a9ec89a6675945be52769af5253c132a297dcec33a124a08f8119affa8ef3cfd1498dfe739d682ce37d9feb044662010ad27fdf4a77b0c7eb29c7ce72f1d930f9d2632f19497823fd1d23cbeb3d7a4bd81c3181cb35ba25929e7d9114b440700a2afabeb6fe585debbb40ef615ef7cacb17a85167a01fb17a99d5cc1ab77d61f6799856f79f5e89ce0fcec3c90e674e1797d61c94d4a7afac728775ce7529e9ea03950fa69f69d960129f46c86bfa7584977ee9d87984eb765856fad9edf23)))
(pk 9 37 0x2f5ec2b4b4f3650c7d792bd98999299bc885a22773abd55659057aa16fbca77dd12f787895d7768f95a221f3b8b42f0fd953a77a607c45bc2266512b67654c39b1e42da52774e05097d3689d9e80713ba6c2b2d1403f4eb7444f1cc3f55a68ea9eaab54cde6753a35ce4926bd553539985233df2c823a3a76e276e5b2a10ad6e7abfd141f22ab0fc0f4682beca137c886e1f6f9beec87119a1f9cd53127994cb11429a47621ab34447495338c023ba49adf13d441e6694542b75689f5603d65be27ab98b1539aad89648979241febc8c677b8b05b7b4edfe3bd902e6f554ef79bd5cd879d6c287c254a7aed14a0ab9a138261c2f5591d3452c08639e4efebcccda641d09d0efa66c2db57f48fa622f2c443def0a1881c311f85abd87e5155bec5e019d2c70628727db976332ec7d3b46ade4669d4ca7227383a8793163e969d73f0b5298725fa3da4fba1372e2d9f413ab1c453f7da4a350732b45e6a50949bdd641fa6bfd7f5aa088a4a853f346342364e73d37cccbcfbef1ef7aee458bc7c07f583aaf57f771dd25569dbfd7f377bde6592f5ec07cd0fe1)))
(br 78
(pk 0 0 0x0)
(br 190
(pk 0 0 0x0)
(br 114
(br 92
(pk 8 30 0x95fb74b3c6672430be0a8caf64771b37acc5ed741bc3d94cba1db0b0e6b17ab46210576e9fa17ec4f4862ea0edc5d1f37d91adb119b29ab4e648e491d73cfd73287a67d7653fed92cbd46bcf0190d6a3da733ff801e9eb8ac415ee4e106727ecb22e3ebd0181ebdfd6175ae937b19b3d6ec2653dff585e2914a9414d98c525f518e713765c542cf37a9d5d8e6c4bcf7b38b6c9373debdb1ceea724b799dea417d26cf7f1453eab8f5175194f6399c04062f83cfacf2e9ef31be87b4585df1dec867dbb05c7c950bb78ef821bb39641fae2564b5d1672b2998ef53bde8b19beff9fe091ffac2564c103df70cd)
(br 100
(pk 7 32 0x72977a30e9194566370faa452636b9a305533786ed473bd5061fafe67246d70dbb97714738acd52d41e0f9f54ba74e54db9cabbff3ffec9a668d1af76a57d5ec62337dadf7c3dfaa52ee4a9cfacefb7f81d678d6384a08247feb)
(pk 9 30 0x6cbdb7c93f5d4c25f48a1efd0149c27d61b36becbdacdd8bde15d2b49b74b08f87b6a72a350909dd9f17b1d34f5090be4a2b0f7987d4b84faee92e9ad2bcfc10aecd19fbeb613bd4d5cc6d0917fc3f4c34afce0daefd52f6bb2b64873fcff4b34a5d2e99f9247c4d896184e7d617f0cfe461ebecfcdf2e9a7937dedfbb0bd0cdfb52ed9c9aaf7b0bcf5da925d1f21c480343cfcbdbbb3d535fd343e5db7bfc144acd918436e5edbe5f51b1c3a9f99cbb8afa1c7f46e633bd04860fc5497bcf55fc63df5d2e2f41b17bdcba77b3ebd93f631c692988fe97c6e8a3ddf43b1c5737a2f67393d57f7bfec9a03e7e55efa8d8e1f00df493f7f5455fc02327e12b39988d21cfc5e372fa1d9f76a4a69e75d2636999dbee2bfffe11862aa65f549d695392e91291b1d7b095350e827d6721eb5f600ffa48cf1bf5d9b62739f5aa693885767929d68a1eb25ef7fb7c4319deba67fabac813ae6719d19fff5c3a959e15dc88d7d6b2b551b1dda9a729b412ba946c7ba6015eb4c9f27e7ac65934e4a7ec2fae1cd32f22b0a699cdcf7ebfd10c67c2fac36a55951853ae451f53c3ec9573d0fb9cb246fd66b86e7bbe92ff59d32ccfcfae7ad17)))
(br 96
(pk 6 17 0x9f899ffd0275b8b5e95c1a82d37d6229d92444f5590ffbcbd466739d1467b356a3c44e9b43a8e49867e7239d5c579dbeb8d29dca2d9711a475c8d598b)
(br 100
(pk 7 26 0x7202ec4865e721b2b8dc5215c95383e133b5fc0507925f5423714acc3f41b883fbfa639a31f414b4d3b707c880f59fac0a7f5c518f25daad7d2b9ea2c692ed35b974071b86d66a14551ad5243faeff1ae443ed53ebfb)
(br 101
(pk 5 17 0x67467bd2dfa0f14b3e1f33ddb7e7eb759411bc0f57355f5b5c44e7)
(br 92
(pk 8 34 0xbcb76567d0e473d091b877becf5689d01c7a6f1681e8372e9a462b7df2a1b50acc0641208fc785a73d7029138cffd414ac3aa4bbd7519e75b8059f3b15c5634d1eab56accca1b339bc3a1fa0f5df57f714103d8c43fd0fb9c3d1fc20a974af148a5daeaf27390cc6a7714aaca0fd6256ec3ed3e43452ba087e158b5ae775fdc4456665569bdf5c90eefbca6353b3cce1585527fc6745fb)
(pk 9 35 0x3a9bbeb41baf31add52bb004bcf53083dbea15fcb3625e8f5cfbb5464369927de03e4c9f9efd8f5f5a4c509fb0afb4d42fb7abb6fae8cafada67abdece3ecfd5cc29fced05ae30b28f9aa29de8ae921f70818bd521292e246b88aca927c6e5a8fc92ae7504ee1777a3dfac8bbf3f16bf5a8c2b0280ed3f3c22efbd1504d9fcff48b8425ecfc2a158dc1acf91b52e25ba29d59f06bbafe45018bcea4dbedf77c2d1eb39ca389ffd78e47ab83cc2face33a8dd9f5bb3caeed49179f59dca0d00d8c01c5df0aa1d74d3d0e1b0fd2a9d277974eef50871b0484e07e9986763b62ab4ce82923e0bf1596cfbb50e670e91bf672ae87cd3adfad9e37c53bb0064c8d0383524c6fa7afbc03d7b30becb33b1d5a9db4e2a091a0f17df625260fc91bf5df41a44e7))))))))))))
(br 133
(br 163
(br 121
(pk 8 33 0x2ecdd0797644299980766038063619da80602152ec7e8306c2fc48f7292c06cf00e54fad25716a1401a842ab5b38d33f44d1b23fd34056e45c196a47c97d8d0b8c4367e76e627a6aecc090f6c48622ff3ef1498555249dc41e6c506de172d486171cccf8904ea3179b7638b22cdeba2a62cbf24cb64cf2f0e207d90c6d517324e3ea38b0ba49640f6372944d64b14c41c58a3fe851643b8b49a4b3a222f6e92cca3367d5e7b088fb9eab330dadc06498d3b8b42acf6bb5921)
(br 115
(pk 7 29 0x508c409c8607adcba922244ea16f419c8496e938c50ff4a1d1cf6cf8b0baec521f8856665348be2f8901f16bb18acd5acf32893908561f9959e226f50a6aec66d67ba2933d8aa29a6fc06e255)
(br 161
(pk 8 29 0x881e2514061d8ad37e5faa87e152e845bd05baab67acc8ba28b19b0ee986c4baaf121b0a1777f174d1e7812ee5c427e944e4de26b030eaad16cf1520fb22209d122e1d7c45afa1400efda2be42a589a67d7633643db15fd356bdfa5a402b27814197d6a35b45b13ac865f032fcd7ba03f8916694280fc29782403a5d2306b0a7586d1ebe718b67916d149ceb0b86d853788d972179a6b41784aebc9b0fd7e435fda42413bab50d9c97c968f2aa0cde7c7c648b722712563a2596f67964bc8e82952141f9ec1c7768f5af109d59f5bb3d543a82cf62f68ac88b3a928765)
(pk 9 29 0xb48769568f4b4da4034309587b08c29baf3bccf7722abad436ff0ad69928510b66ab1ba0669bf00e0d162b51dfe12217e8a50eab2ea2d2fc4cc3af55bf0797e128b03cdf767f8c29193a21a4756a77a683436a17fbeacd06577101b7576ab6510abf151a71e5f3917bea0c0257090cefd765d5be7b33c6e848bf260fbf7c645aea2722c16affaf67c0689d076e3d20ebb854ef9704f28bf7617f4d76c7a9916824dad431fa6b20e14fb9e1d499dc94d5365c380f06a843499e7a7d57e6981e8861ec716150b64c5e124bdb491afd76be302624dae9127bf9a5fa3a7d43d8efd150b973d86b5bb4b2ce58e932eaad2a5f218b4968f0aaa7fe0947a4df486cf1e951a2cbf7723854974dcf645e8906edbc2b73d266682dd45c90a182dd69b498cd192ff1de3aba526a985429aed5679c5a3d7e4454b462d7e49dbc429aff112eaad2789bad1458d8fa5a21e4c5ead7d615a42d4b33e2d0634b78559edc4362edf8bd9))))
(br 172
(br 159
(pk 8 27 0x24adec995a619c120d3a4df68ad28f16e128fd114a09bd15f60f05339d16680a4565356facdd6482afe0d0da9d72bfc73cd455bb0a22c9d33782ed22bf44ca49cf03c06854684dd34103df6df3946c3a28e78f37aad661bbb14f10b265133ea452fb5580eb34691ee70d8d3166f6fee817215beb21b27acd1a2d2cf4516933f27e25c1e82ab7f39a3264ba8ec9345ceeff696f9ce455181ede329361b51ac9cedf4d032285d04e76c424620759b146df7284a1c9b00b1d6f3fb302e2ec5e8d6744af2cc9fdb17ba0d42354d289cf1b84a54d5906b64deff498b24ac9d4e53a81eb2b3d1053333b8eeb3279f85ad93faae95db954f1a6f470cd0452c2fb41a6a35ce27eee07a14635db465c078d5473d893c2477f9dda607aa54e8b11dce6955)
(pk 8 28 0x439a2b38f495599e2e59054b965ce5b90a5e592cc5c111d448f5ba0af2f76ec9c33a305da2a3031ceb3964947b790e17819367553a1d7fe9df576a4b74e725cda6c2dd9a6fd20b41ea7a4d9641a37da2b49ba57c68d384c3660b4f876755480e922171111cdf1aacc6970181edd39ca293a6a580f2ecbf3d88f39ccd84ea6f349860aa87124b9d0a337fadd5e8d67ccad880576dd614bbb465695e4365baa41ecf592a73d9a807a0d1abc86d64857147bfd978e9203eb42f3f))
(br 178
(br 159
(pk 9 30 0x135156e77afe755950a0dbea747c1be5dba3e0643491dbec2d8f22f3d80fc58c64dd9cf60310bee7e31c39672c16e89a708c32a73936dd3ba3cc0b4d4257b3db7d6609845a8f4fd659ec176f8d1ced60663e9a93469dda565f6cb63a84476f52a7e0f17f8b1a45c310343b2d1f2730a85064fe8c86ed65b1ca77dd2e0328bfd27b30e7972278b0aa7e77553740f1570b2d66ed3522769a3d4eacc0345dd5a9e0486a131ec9160c89c865bc52bdbec74184dae9e62d5513c4d7b79cb3a69031b107bc08876785248aee0b5a74403c9b68e18259cf61a85c0781dbace9a546826f5990d658e927293c69041f55738061a52550acb1d2486828f3c0e16e9cfee45689cecf6d3468cd42838b176d18f39459dd2403a7ff3759efec1f491af68061683d9ec1f6939e94d341cbbf)
(br 161
(pk 9 32 0x34476877a2715505deebb6b28a4e4133579cb2e8334b9d9f16add14c220e9cd637eea3d6bce6a302753a0516e7cf88cef229a50644e51de5f91054fa8cc428300a9dd3eb2df15788d22dd12dd2fda73844a3697f3af2952f31552ed715291588dc63f4c0c0ce84de0380d172e3cda629d42a1fafe00f160a68807d3b245e534f7ccf9086f97dd52a0c69698b768d3caaf21296a2d65d797d1e16e99d5065c7815fc9b75506539091dba68ef9a6aa4b9a6698165e9cc08c0f5e14cdfd125f948e214181df802b4b4c7a44f3780c2a7572ad791cb5f185306b7431e8c5866a222e9dee8f2fbe31a745bb1506df223ac06b36b2d300f7d4e88b0f0a9de4be8837091603944bf55b30d3158b374cf892a2dc1431e98d2444f14a0e9d049713c52232b7edd4e97c601ef94587a2ce572698ab883da39d78b6ccef2fdbe4e0f0154a2f2b70541068b7413a9de0f9a45b74ea77c19be82de236525dae54522eccd6172e9452abb00e7b0cf7a36e5149cba693a8057622c292e33f)
(pk 8 30 0x68952d253c7353a290edf6045a65df6510aa9d078d2de8d41c01ebce9aa5b18380f870edf60bc6968066e2dc1f9f236ccb75f1a5b153a372fc92f2b9d2803edec88397afc2e079fa526df82ff717db3dc58b321c07a2c2dd2f979d473e9a6a9cd66f52b3eaf15fda493501e95c715f1e2bd553f30b495e15239771d13b3a0149d16cfb7dc5253f3591aaa39bb505766f68b3db75a6a502c5)))
(br 92
(pk 7 37 0x3ac282c672abc6db2ab148562787e335991c579115c871ff8c57831774cde0d0b917273bc4ae13097afc6aad06b4da42bd74d21753c69fb5fdfe75e8bdf395446165d9768d55abf968af3bd6a22df770d822af06c2a2384334d1172ab994f5fb4eb5fea33781bad6f97c6682bf8f92c422d0baa8c75561658bd04967785f89645ed35fdd7e7966dc77c567b)
(br 181
(pk 9 32 0x7392c6a22cb5686602c1591a90a22d29fb3d81752f0abbfd3f30b790a22c73fd954a2f2fee83e578710eb3c29f89e29214661f7f82ed2cb21cbd9ec455a5fd119ee3564de87689a5463511fb4852fab445962f8b027708b4524713cc68f7ddf9955249b0e3a955a9fa1d170604b8dbf4381d5782cebfca2fbc2429ba73b097d267525d291a5ecb5688ef9645fc47db79ce63d309287d0e3541aa51e8b13c8534e94d3ad5763b2dc629be7716a2b9486dd2e9bd9e1741137da5b9860d6d5192cbe93afe47599be35fe5fe381fbf0bb495ba63311715517e3e350f683108565721804a2aa52c12b4aa82a5937395a2e5287f741aff4d728c419b95cfda2b4cf3c7398cbd845a0a59e0121a2becbecfe1dad5c59d0aa1c93c2a9356e8e724cd55aaeed35a08bd4a8b8d1543e172fa8c4516de2d4058316657103488b462e537a358745962fc7d8e278dab371438c627b4dba5e2d18b3d96354d0d55574412f1b45ac2335186d5a3531b2c626fb2af)
(pk 8 26 0x450a6921e171555a0714e72dc059edbb8edf37b45a631c1f648aba33db0a2cc2d273acb771c2ad137c68b707e7d4643412fd17965f8d4855e5fe436151b3eed03dee874b16e0f9f8cf4ba514203b28d348d48373996de45b4dbacf4298ecb9f98eaa10f1b04364d41d2c4b65268a88a538eb4b74cc82e71de8d4526d367e67c7829f7078918b82df76530aacdfbe34b983aca51aeb74af68b789b9e9fa1dee03faa03bef7edf3bacdbfd651e4d95e6a4fcde03a6d9907510866a73aae157))))))
(br 130
(br 163
(br 161
(pk 9 35 0xdc360780f1cc4bafbba7e4daa52a04e43992f2de495bebf10ed7979ce8736b54c8b075b8864227c020621adc0233358742e84ee407c59bed5dd17c79822fe7d241bd77ca7021b4fcee0d7ca75ad7819c08573fb3c793547c08756ebedf0fc4f805941e7035bbd50fd3f3557c3cefb0a77264359f67a55242e96246ba42e9997e27bd0754a4b7cdd7aa341614d6ca61d219949e4b8ca5d54aff8b29acc2e992292e12a985f740c219f8ca99920db904583035f5d2f7a7ea16785cde8b0ea4a0ddc78728f2f7b3c0f495f0e9c4856bcd567d6e4bef89f4fc4f4cb2d68ebc499e0f3538a155f6742fc52d0f3161cabe75b89bc0c43070f304829601a2c7826487037ee27e90e80e5d2fc0b8908d16f552429c19162b04a8a08b49623e7cc8573032a6e43f3ad7dfcecfe8f4ab3a4234cd688b5f3d0d22c8b7a3361d4154cbf9969d3)
(br 121
(pk 8 31 0x2dd32d8aa45a92e52b8759913e4cc7ae96c55314dd89e727a8dcef106754cb627a89f549c849766677b953775dc7b2a066456f2d6c5527711b66f7740cc64c8dcf5548fc8d151e9dc6e1f8240d755646a4aac3f4d4c8cc5c7bbe6a8f246b7ed4996780e3c9456a07b7d5ad28d0e81e83198d89e510967aa43e8dc68cd25e866bc6fb78d1bab4e526cc4fc284f8a632bba55cad8ae90a45aac458b95be2e6780cc433a9866d500ed446b28a85a6f1f877ad6925489e494631af81be8741ec430185f942a37054a546f41283148a61ba276a825f5a66403ab2213ca11f5a66ccbd51b55679d66725d8d84fd3c17b5088fc2b16376659e3ea4ee9e7679cc58da5aaf9335a2132f1)
(br 182
(pk 4 11 0x176127a90f5b8359ed308b54cd1add)
(br 116
(br 181
(pk 7 25 0x74348e910fd7f19b7bc3280238f7a936dd2a131385325eec9a0de2743c66c338a171e516a757f6e87eb5fca06c8bd177360c9bc4e54a875cf17cdca7f8a9d614cabb0dedd3506ee0258fca8f0f6776b2f856038b4c0ab15bbcebb4b92c5fad220975e175bdf84629858308dfc792271b09467660ef2ecaae6ea28363a7a8b9a2753aa39b1f38f49c96345f713adba45124bd3)
(br 201
(pk 7 22 0x3ae55467d372fad7b3dd7a0c361fb3e23f19753a3c92eee8b396fc778d1ea29dc42e257085eaa74252ec439ecf825c71ec58423e805c6f6353404e7a75a3ea44b3aa2d0c214b984801afddba81392d177e1bafcea8d3bb4ee91ae304030b51e9a1fa2d04e3096fc8be2cf2ec34971bd3)
(pk 9 25 0xbe0ec0c27894567d0483d3144ea27a594f8dd5a89c9b58baf41a0bae16290da7355cda1af4948d159857198f9e0193c7a3a0d1b80615a08541a955f9e70d9d4cb420ac4f7d9e90490f3d698fc9a83458b06ec6c8c5a90467ce0693d1686bd35dcb36ae6446a91bb3d533d3ac86f31363b0967d5a27c4e444597ccb357f28c6cf5a6019d542ebd58bee9fc22fa7bba1bc12cca78b95c7bcca6e034556bd44944f227ad0da0b7516b32391746662b647064d1f8047933ddc434b970ea1b56b3ea31257bd7c1ac722dd008f21bc5a0a0cf5aa4d00c3d37331dc1ec0d1aba6fc0335fbc7797dd3de27b3ec7653757704bba326b5516168eeb32d83a5db1087deba479d1b7e1545af99c259d549a7f00e0f2acf9d7a8c1d89e084fe1ec4f41b1d9f4b86fe9760d67bd00cfa13ef21b1cf51bf18b7f7966f4f7bce0ec51ec58f4068635a2e734bf8d04119e85cbfba43f13c4950d16ea38f1cd97fea97e27cb998f53ba447a032118b4364351874257dd38f20afc863701f1)))
(pk 7 30 0x28ca31babecea4c257e86677d03458d5df355138533bd067fa848859fd0dbebf67baf5af45bd00f880675f7e5fb8128b3cca8b078f74c16bd21a4df6eccf2e976368b13d067a8899535dcd3069444f67975ba650a9aaa3a95aa4c78933756221639e936dd0dc4b48f53c99916ea8d)))))
(br 172
(br 116
(br 115
(pk 8 25 0x729e99c6d0fda7a8c5aed02ba80d426900d1dfe8a3d314380657d6804ae3d6e835478f682b6911688e62ed20a59db5a672db1403c239d5c73dfc9257cd284e7d3c57ff00dd7afeff1711cf44fe1ed5ad2ee01d38497b88cea719ce6515c92e7ad63baf00e23dd8187b666538d7c577f82711ddb420a5baf542447aa382497fa5806718f9d350402754392caeed169955a936e227dd417da139119ff8ec2b3a59a6c838f1ed0baf5691ec7a31ec93292dda0343908d8ca3398b3a8f56f1)
(pk 9 33 0x73ba88542829547b089f7a822ca8f92dd2fa0b1d66335bbd487ed26d8542170ce2849ab34198880e39a0ec2c753cd3a9c627c795985d07946984a69c5348dcbf352aa77aabcbdea1117726a2c330c7979a32a3d9d35919273a9c9a8f8b25511adeb48a9b6e89f26d484a85f6af2496eaf538ac3d4af343423e68a52322f28ef66ce72b85c2b926945a9c7938cfb27c36bcbde6a1a75b34ae063a8738371ef5453aa7d998f28b22c4a352bb09de6b38214913ece9c949b6eaa48eb7610decd9957f53bd4a35795dea834ee9626945ce021262845d4e706dd9138ac93f6015380de8311a68f5a35478ea4e9262d4e568a683b1e6b3e82170ace31e4ce4b5080d793de243a8d06d30e32e7938c608d7f0325ddd1e712743bc39f19bc91ddea0ef2f251f5a4d2fe07f64b96806a7437926649136a33bd5eccc24d45331b1ca791b9dc423c61f8054f764d711eb1429ad8b1359c8fad2749ba280d66bf91ff15cea3d19815ea4501e68af1621248848a368b4d220bf100cf33f))
(br 96
(pk 9 28 0x34cfe901b21e2578b18d2ba3836f44f89fd1e83df5d80e28b78072bda6825719a1dc5fe2c5c65fd766e23b9509bf347b240393c238baf470698407eea10fd4e27a5dfe05168dc73199ead34b00ecc09f6c7fd05561fa5d346e33c259a5896d3f72340af43300f7faf00d169cf2a304b41e13c8560d6fb75c51e49d5a5ce27323189be6e752366acfde44e1292d7f037f9dea141492378e14d339ead313cffdf0fd2ea719bde37770061b59a85ead546ab2bd2e7a8dda68b7119911d7806ae1e6ec94f089e22a76ea4cce9724828b546d23d0c44b455d59a4c420646d38ee2538b183d1b53c69106e0bed3493926ffbcd28b1e4031e5160a094cc7aaf350de77571a8dd9f0c4ba18912342237662bff84f2dd6b1ac0aad428b175bc291f81b27a0c4788ee22248d01a8eede88d49a1f0c912628899822f427f57691812b986ecf2494b1e9a49692b351a3deb3f)
(pk 9 31 0x877c69114977a0683be1e4e50e7a9a64893c50d5a998d3420d4bfef8865d24ea739cbdea747f28062b2cc8869c951ad4e73d504cd231133844d51e6f8d9bfef1a46a738886c1e479a3d41b3301bb8061e5166bde07f1036e70f366070ab92b747b954e7a80cd2b5330ac971acd71369bed509a6a5739259eacc0a91aec1aa3478079a8dae997010cc1a7d5c9784f22b9aab4f4f56fbde27f21e8e5c23f10a6a71b0d5dd1e388ccfce9381d59aa23fe4b91437928303d1e6a95eff337bc025a4900c8722079ea5754a4bbcfc29caef79f8f3149fe7f0cef6dca21989491c2722d580602d889a0657417b81e477bdb1349aa73fd879924d33e127fbe4d43c8a3311ff6f0065787e9227cd3d41a7388afea77148d27239bd3f0d52e362d290f78a3d66bb49ab4e45afb01d2504af2edea49ab5660f1a524f5009eb9cff1a9e44d738294277221ec9d31eb562c1a8e71387ece89f62308dbb7c8bf645010073f95568c42f91c7412ec6b241f887c8dceb50277bbd4271cf0e4b23d5c6c2d474d5d2439e5ef8d)))
(br 165
(pk 0 0 0x0)
(br 178
(br 161
(pk 9 39 0x3c082e2d41584e5ba01d39ae689b7fee89d464d53944d6b7bf85b9d0a9352e21ebce9cca8403177baeea35ac1937de5d93d26286b998244ee73a9a6665fbdcbe8f2bb3aa959b4d071a89e152383c4dc99944e75508c11a046fe753a7813bd6a2931af2a97bd46078844f0087e5d0b97c679e4500e5cbe2d6f264d392055e46716418a5ca82af1ce2b9db2f34563b868633b8f23329c1e35678662e76dbaf293141a45828b01ef745b7a842b39da42ba9c8e512e9bcd279cc6155b9a6663cb3c7c0ad7a2def8ad3e5e5d42b03de9aa11dacbf3c9751614d52e50adee0310af21e7de7a6a81e73f1097bf691ebaf2baecbe2f85e281806eecf1aa0c6f6a80f8b1aa2a5f9e4e51a5eecfbb4be77acd1e95970bb3caf7135442660d6022a4bf68d504733509c6eac4420319b9c8b0eae7bf4143a5c53f1ec28a350b879330cda55fa8e7f78d37f67c9df085148b27a3cbeb35d8060b3f)
(br 101
(pk 6 24 0x27f14170327ff6c3cb7b32657cc32ed330a7ffedf0cebec0d3f379c63d8563de84fc584a738e792cfa0873a300e6bb46e8739)
(br 153
(pk 5 18 0x11af5e85d138f2cf9fa2d2e1567d051576739ca48dd0ed3)
(br 182
(pk 5 15 0x113a54068d7bc09c4faf25791d1709668317675da8b)
(br 189
(pk 3 5 0x4d037da0a5ce7)
(br 181
(pk 6 17 0x21ce73d599d57f699a706ee11290ad163dff0576eebcff973fe1e6443c39ba94fbaf218056e877d87e7ab7e7e17deda8451b8e38a64868f41ad516ed5735)
(pk 9 33 0x27e3519e9927e5c6a3af3fec4b73e70692e9903806af3fc9f14e363ab803c744e6ab3c0415c5ffd9f3f09f46c100fdcdf842bc0c889fb1cc735379060e8b4babd3a01fd8975e6fc7303cde71a7e84f760f3fe27f8718eef9f31dce0518f4c0b62767f0f3ea8795f8da4f805a62e038a5878ef2e00a8b3a0bc79ee2a97338d9e5f2348a06b70fc7939dc4d0462dff2357ff65df9b237fa5a7c39c185b9e3b8680667db8f33f2276ec2e6419dff9c26c8784a7c3f13ce769a465fc461dc5a9fbf9dc4e789d44bb13f814be27a5c7301003ff1cc3f5e6fd9e13fb148c029fae747250ab3d2e0d4fc4ff1e0ba7e5b8a91d9e27a5c1a14ffbbb39da682e3990633f1ce2de801bd1e8efba053f3a0afe9b1a3c84a0145b89eb3227b3e57014bb1110819ea9acf95c3f9f9332ed3439ceea5f86a2ef74fcbe82739d59ecfb4d17be039a7f3247dd0fda64fdf9c2a5da7e29873f7907fb03c63ccb3a7c60703d6a158d2dc8e8f7d98d6af789eff0fc2ad315bdcdd011de5cba5d9e4036f45bd31dce7fcd6fa1ecc15c95755b90df71a0101a2c4f4d4bccb4d0edf45ed)))))))
(br 173
(pk 6 24 0x7b04e7715fa2e71a7293751d6542ea746bdd13ca7c029725856ff2b88d57c271d3108dea33)
(br 158
(pk 5 19 0x9a713ca355d66d05beab1dd6e6a739ff3239c3f7e33c2b33a8ddee225f)
(br 167
(pk 9 34 0xee02b75ca2bf738d7fcc85af78acf555933c54eb0ab50886ea7490a466a950a416356d7b979939762b035011bdc8e3175f1a7f52d5aa2cf537b8aac4f1b1d45aeab702ad43b3ba0c2939ab5148ba7c6c46fdd3a577f933c46f27aacd23c877ff8b3d67e4fd8c8d255e6f78754e91151d41bff970ee1b17e0c2b7134ccb0af775eb5558a32e6345b9c75715b94594cde8b6c48df7afc75f74bbfcd23cbcc5cf7549aca793fad458f26908a3e6422f5711c66516e705e5dfef353e1108c5d300d9f3c6bde2b5f82b995badafb3d517083508cfc2ab5568d8043f13d09d76c2e555a2cf530f1318f2697bd2e73b4f7c69887947fc8856821117614366f0567e4fc87f1265c58515ea1de7f6a1ddefdd4bb4f7c28e13c8a2e7371ea1bcfda6b54a9ce210d93fdf0ef3f11e230b3f53e832bc773c84257aeffccc82df07e87bdc66159bb2ad3e8a6fe122b48e7e2f78cfe33f1f)
(br 143
(pk 7 27 0xff12aa21be162795999a7282aac2a3be0c2b21ffc9b664cdf8677f0fc336e75a8d26b41bfc73d9afd6a862279aed0adffef097999bc4696f1a77c3bf0a73acc97950dc56265e7a990ceb25302ad5be213cd69345c8a4bbfeb4de93b3c8615bb5bebb6e88a8dc879181e2b32fcfc0d8c952a69f10d815db349b7f1cf664bc54fe64e4dedf7541)
(pk 9 35 0x4cb89c44ba1d7e89e6add2b323bc69351a69b56f8efef1c66b917f35cf84d3f6605f0a1c8d9931a5d6aff30ef876364d8f3cddb0e03ade652eff5d9defb0ad7f6facc6a1b37ad4873c83b10f74cd73913cabde0a664bb1b8d11b321f5f874c66f7bc140750f739bdcd68c236df22335a542a1f90f7dacd16999f8d334bdeca61776c3a8c9b4135985cc9ab8ccea372f888be69f34f8afe1b21e34bb73adc66fb2577f08be87a273a9363c43028ec451526a311a7ab1615af2e222517388322113acd22dce0d8a4c963441a3911a35948b14c3acd79c0da18ac979517efcd321e6999a6950292ae71f0a57f3718d2e73889df8cc8860cf4c8bc50e835a9940acf9a02b3cee42711596ae72cd451a792687dbc43837d3770f886e767dc664775749d1a0fb1ad4de73ca0ec6672872b86d6e7769f456788a35377eb43c8f02991f8223a5d16cf04f119a8b04ae70a635caceccad5c41bdf19933845a1707e0974d43b50f5a796994566934797dba222786c6bfeaf)))))))))
(br 163
(br 121
(br 114
(pk 6 29 0xb55910db18d318cc3a07af6df0f67ac3c7485e7ff3ee904c917e8c59c599d2703d9f5245be9f73ca4fbff5378130f2301ed1b221d4f17cf654d4ccf7561508664d25d)
(br 134
(pk 9 34 0x6c7d2d3187c6e72121ec2affcf1987ea328daa04a291aea37713e9146c6e2fcf7a4337c7d24e4b520e3524d5718724c9907a307491a5bfe1ff53f4f48790d469253cba07152079694aa7a206fe974d55ed35246d41cbf5667c9cfa7a7db3429072145c8392ec8d1574188adcb7398f5b88ad52612bb518561d8ea9824e60dc90b8b7a7668eaae09d5f43b24d715195c09f7cc727c7172de1d4e4491ff45a79d6e236647826c8f9561b2d7a195c734d638a445660f16f1e755af639d6631cc86a1110d81b8fe20f83cebfe90f7a1eb7e3c6643d0ea3115b8b40f37389811b8a345cf8a195c457714434903c69fd0d26c90f37a8d8e7a3a716fa48dcae7a39a35b80fd3f3c47bdfb047db78ff90f378b546ce43a3cff6f2876227ca13995c8f4310fecb3064d1818307b3cb6bfcdece3aa4a0d6a527d2cda7babd2687e46362c17dc63c8dd8af2918bf0e172355c5f9233518be22174187d795bbed9fdf38bd1691a5707c58be17099391eba65559aa2f51)
(br 110
(pk 5 12 0x87fa9349659c9f4bcfb663d3751ad43e03)
(br 204
(pk 8 36 0xa1457d318a309cef46b3a1f9fd5066ea5a1c6f51d98fb15feb328bd551b3a87e5993556aa9712da21067caf7745e39baf67d0eb72fbea8c08c797de924bd0e398b60e64ef07783999a01509355c777aad42fbd887a139aa366e8043ab72b87ea93d8d0f5ba7543732834d5095d6abd8cc028d3544fff3eab9b79529613c443e8d178cd355a4be39e5dbed59c97b499308c9dbeb215)
(br 94
(pk 4 8 0x63458c4446d168855611cf)
(br 190
(br 182
(pk 0 0 0x0)
(br 122
(pk 8 28 0x28c9337173b8c7ea2c5890f2ee643e75a48072f1ff16be38e79decccf5119e4f05da49332b2432f8f58b871dc777a976d2df37c0cfbc59f639d714997d1b87d567579a4a0e83314c80e8738e3cde1b0dcf73c589273547b0b14b1ab2622ed77ce203d180dbbc9c0cfad233ecd6a677d2481cd2f32f2dc5f2c6c913eaccc3ca26f6f858a678aecd22fc98f4bf6638fd6720fafcf21)
(pk 9 35 0x35add530fb3e927a758bc8b198774d7aa2f3d7b17b2b9810ebccf43e2f3bc5b497b171dffe64331f837179349e15da6f679dfe1f25cc82790e6ace2d9ede188faae097a435499c5f3219e38f57c1e1ead22d6a8de298d6fac8d21a5bcee4f0304ffacfb519ff6ac927afaff0192c4e8d98efb2618f122c33062430faee0c3363bdcf0b5d51adcccf1f9de14d58862b5ec2c58332d1d0b7af3cc3d8cdbcb3032dcf7e9e63d2f3ebfc0c3ad216be99fc3f923732b533f8a4dbeb2ab2205dd788375f9e75ed24401911ecfa18ddb78867b420133cb6b495c7e50bfc965f7185ab37f8dccad556936fb8aca534d1cc09df66b5e552ba43a670a6cfb1c3da84226e773799ff416a0c3f757a3cc4b48eb4b10d6614d87aa50ebb3b818a2e3142faea4b4b99c69cda1c063732df593ff88b33acd6cf8a325852846e6406776fad565fe9cd94f06feb89789d49aac84392fd438c64e1e90ca21ec878639e1d7eb1c09ff9d525b8dd8ffe63bfc4f719a6644f8b3fa0667a5ad55693a4c5e07)))
(pk 8 29 0x31fb326f1a7af26869fa5f99df59419e97eb59641ed4992f2d5328310e859531a462d13f3fc58d35ccb54d18fc62562f3a2fbaf17ad6a445efc9c34cc85331ad5d790817ccab5967547a343adf8b5a9eac9a47e2df0a18592cbad69259855b97932be93a8946be8a776755adf0eaed9e27e159f47a4e6f595a9a47c615a59f5629ab5e770ea4e778530531741999e62f67c5410e7c99c843e59d52a213ade693b4a4c5ea746fc7469c97c0cc29446c0efed58f495fadf46b3ecc47a1e54420322e6507c46a8536e6e2373790d9f31966ef19f32b3212656677031edda4eb50c45433936fac89)))))))
(br 118
(br 183
(br 131
(pk 8 24 0x1d1bbccce85ef0184fdf22d969385c793ad5a4743d9ea2df0e99b0a3f64d7e615969745af2ae6a99d6dd5faa4fb26b5ef38a07516b5332403490383756299a10b91af21ebf6fb2e091406453312208e80ec82413becf8254283763e2da5b56b9e12ac4cc074ba9d01bdeb2df2f19f35656bd9f5a80d7edf211ef53ad653bf637def87ad3ec0c8a92250d6b365f9f4990e092decd98974caad26c9a66c4f80d17e9322f13d6afa03cbff)
(pk 9 23 0x1743cf0760a2c3becce6f01324f4cc886ec6ab05c3d228b1b9997916fa4f96669643a5111658de5cdff78ee92ae1e7331783c170940c8b2b73cb25e0b912865dbe3701a2e88225f7e10e822e13cafb3794f89f03cca7a67db94442cd148bc6ebf453982564ca7997b0f2b866d52274241e03afc8709718ff135cc3362292985ad15c446b2f9208c9098a614eb033e8e94e89fd073ac43cdce326c6d29e3ce06faad7a0f59edd26cca772d0941aff7d97eac2a1c9d28783b52a303f2d36db8735bab4250ea294f1e60bce92f87338db533e82ef4028aa100c4ab21d7f86e448a12ee4b9a4acfe01d7379873a9873fbcb991041ce0bd08b9d2f41e032ec8ad7bde7727483d3f57a1761e9a3db3324c80fa146bcdd92242143c6b0d19b24e17ea3f5d8997ad60fccd9747aebc7955a74afc0c239e03ddc211d0cd175770433765be4150bde9a035699e66ed4bc0b6faaec4825777e099397992973192d4975be090e6d5343c51e641ce603806fa9ac95cfe04bd5aa09feacff76174b99748bbe4ca1e336cf54dbc871d1f))
(br 190
(pk 9 28 0x179879ccb6262759aa731e63f641f67c6e753aef63ccf02731ab7b1103d665445afcae43799ac2ede1ed74f326c6f041f29e37922635e1da7eab365d4c969d76e2fce4a5a1bc58a7c9799af7cfe70ddd66b6fc390e6c4b73a96ee4ab32e5b8189e91decee37fbd879b10b65d0e75591621db0f2f73f5c28a463ec59e8b7f95d6e4d8761d17b7fb4f989b98e6d944469f4b9d56ecfa2b3cc61c319d200cc5bd222e4a9fa9c73205bec65ef6753b96ae967d59b1750fd1aca4c99aca8c4e87371bfd3f561e296f89f558a3bd8a4c6ab6f87e335913cb4447256c6dd271d5747b062775daa431954fd45b3222cf0c61d0713e718731ec224e933fe11b755b7d2985d8f64a77b17fa4d166cdc9b21c77328503de7966e95e453bcb24b2851124b3e079b884cf8dc87a3567fc8a7fa1114ff2e063187c7334f9985c068d4aac9aaf42d43bfc42fb4688aa4ba128bf5211db87251f1b12d991e061d257b09dff2139c95f4ba8738f4f9f50ed5123d0d5bd88afae7c86377d99552eb2f06f2a39ac80d5cceb5fb1d2472565933fd26112395de63da74929ad7b219a7cdc3e879283875468b53)
(br 161
(pk 6 22 0x1bfef03c663e70538225846372faa2779e7c253b9be259fc9284acf90f438dc429abdc1bb1cccf808495e81ab654228616e7a4dca9a7cbc8ab119b599210e54746f6fc5)
(br 99
(pk 8 28 0x5e1b9ecc9e72a4ad485f7e8b26cba7585e4a8534f55bb7c69f13f9dcb72f21eff0bdecc81ddb9f49ad08d2741c2e2749b465d6f891a7c43ca80e5d319aa5a7ab718faf0cdbc87cfe4297a9d26c53f2c3b644accacaa56f532dc9af32d7bd35908c879fa6651a79bff67cbccb752de1cff781395dc7a2edf1ed90ec92de849bad1bd3628f32b5ea65b7e69e76bcf4df775954c95099d6f850cb6e27f1c09fcde1cf499756596f9f6f86ed61bd186e7a89d7d576cb46a4edf0e9d53627c5be7cbc392db892dd2345876c29375a1b8b85eba0770bf643c52fabbfd2dd0ed141c52a17d53a8b1dc5e4c7d8ad875f58aae653cfb525bca90cde75bccbb123297997530b5f6cba7664b2faf57e9303)
(pk 9 28 0x3d4dd6ef795dbe7be4bfc9b655afb0e80def6f58239ad41a572083dbebc86ea1b7569d5a25b8e764dff7fd2dd650cc289f26d9c37c717b35544d69221d9cf81ddb9d594c3afb3590c4fb3fe67a2cdec35579b2ef3fed4732cdd9044a1e9b5e430341e7a16af7be6c6480fa74bddf96744334959172f734b73ad059cbc372f7f4d67ab76381892ee65af6454d8b7b13fabf526c4787faa3169ff7f0df25feeb12797cccfb272e881cecf2e7ccf84f32267e8e67a8a03bcc5b4227c8ad1033fd9ebd9785f564d17df868af684f0ebfcc8b4cf2f5fb7e094203593bc99967701c9c591e6089f5f9bcd653d8526d1413fc389b21cc4372c41cda649aeb7b6889f590dd6e5e593cfd105d57f384a0d2bbfca7a2baca748756e7fcc5ecf537597998c37a3238749b4192497a7dc73de5ed9c5ebb358dff67a433ade6060ddea2f03c06cfbeb1d7e4cd9cb16e5e513aa6af2b51b85e9b7b21e8a7d015af265e9672d8e9245571e45af33239aaf53afbf1aa575adfc128181ba2739765)))))
(br 114
(pk 5 16 0x19f16b2cfcf6a3354530ebf6c429ba4f7fdbfea91854ba17)
(br 134
(pk 7 26 0xea311cd06bace9ad532a6f6654381e45b3a4641fd288367e70b57b118b57326d4e4e59925ff122f3c918b5259e31292fcbefa4bb333ccece9e967e9657c49c5b90ab789ade1cb7d9439aa4db3d6624594270ac5849ad791099d76b367bed1472de9a5ed5cbab5e7ac7a100fb7339aceb21bed5343a48df9e5e06c443f239743d9aaff2dd1)
(pk 9 34 0x1467abcc5410fc92bed52b24b0e57c472290d4523009cdfe920cff65ce1eed7ea99779e7d8f17852137d4cf71cc8076e2ec5efffa4d87475bf39fb284990bcde5b76c7412efe942367189f39b20b576beaff28cccd1bfe3710ee2f2fa3d533ad7f3353ba043bb9fbe392b56a034dbb932c8257bbb5d2ad938543ce8a39fdd133d260a666ec5c4b98b6c8b150925018bd751622d5a1743be3b2653e901945f4077ece07ea9d5b9362c8b433d1796f058e06d876749b67f6796a9e16df50b56e24569697d1f52614a7cf9c8f0b48f0367fd9076e019f39f54f5f554bfd944d8b24ac7a999e6f1ec5fc620dd5f67a53e2de0f0a3d21d0d9dc8b89e492300c3acf54fd94f7fbe9107ea270a6770db3d769a14b3c8e4216891f8d12d3785d9e5497afab1c376664b3be6fc9cb2726703c252356be945667701a1e4c175d0a91)))))
(br 116
(br 118
(pk 6 16 0x16ea72f8b226f7a5bd08c50e2de2dec9a49bd808a57a2e01f423a508eede498b7a863bb61d113667cd4953a1cc78b0b9cba2ae32814ff7a95cf5435a38109f4a3105f4442ff03)
(pk 9 25 0x1160b364875a7dfee202c51092ceec25beebd54e2267296342f3b9589680c42a10b5ca85ccfce16fc621330fc1d8259af234e4944e757a8efa78f537b3ffcdd171e42f508f21b69f1621436298facea5f77117aaf8cce21019bc7714f8806a75b87ec28b0a601dde886213e291b6e6c2e16c1852de53e2741ec5a27c1cd9c6a90b83db79145c6bd22b8e7c3b88aec1a39c95380c0121248a68f091b96f9f3effd84a78addbd81b0046de332131a9c45c73c1b2794e22e2bc66e37bb844666fe533c56598a60b745f9ce506f4f37b744f98d748ea4f038666ff8c468dc5916797a3d02b752a0d4684b52874d0eb162d179dcde27c6e0d0950ececf83c2274dbd63a289fdf6d899e429a7198d4a53ef8c7aea0138dc58f5840cbcc3978d1645b18f5c63c92c1e5ea6c75009e9bb21e4ab80237ab94f9c61d85cef439d4f4ca03176a74db34197c6f0109f53e00909de7196d7506c5c1dc3c6aa41bf09e96fc615dbc9e2b9e445493dc2660ddbd5a8338c4f9d50e1bb285cef29f4406f571059c7bd2d43a4a691014f58ba3))
(br 100
(pk 9 34 0xd73d86fcb6a27c5e295087e6f7b8517bec730e98ca7c3f1986d66cf42af69acb1ec19de12a9c1aef81e791ed6802b496f9eef63481ecf6f4bd9e5fece349144f7f9a6f79f088377b9ef1cbd9baf40416916a8428f2a77a1b7f8efbe87fac338621bdae7b5e454dabfddd427f979a7d69bc66f50e12b3ebda9f88352f7b116a49750f9ec62a1717f8be1d497d87e011d5c62717e84d513ea77a6f65ab45efae340dd1e1bf12ccbeeb9ed2a69223236a54abb13e13c4bd01f9663b956a1c5fa204956be79d13bfd4e27d9e69688bde84f6365ab5769a728767cd511b23d13cd346493d01c5a9a777dadd0e72f7528cdbe6f3aac9645ea7409da7d42dd7d6775b81e9abd8dd4e0a6a807bd6951885cb56bd4024318d1e5bbb14fd566c02e566ae67f9a874f47fdb5eeb31a84aee397ec0f59b0270eade1c1b559683764771ddeac8a5d73da4c4fa8c316957)
(br 88
(pk 9 35 0x5b9a46a19ee35be2d49c6a36e5355f1879ab5913e271cc023734fb548cc6050fcd54199ee848d2846d56e50f6a931adab53bdd943fe1ce9c8fb23a8dc9fa233de1b3654b4906b3331c637e2f4699a72872586fcf6870f62d479dcdf1cb7be33baad4e0789b8ba268d48ef4a2955271bfd4639e88e4deb371a7fbbc3f43a6b286f771e5d41b2109d14a8cc6b36874d7f93c1ed0e8a8d66cde213aa6d901e7aa95986c42ff495193da6999fe2154a943aa3e2689d515a55cd167b5b9aa27acb89a4cecf839b7d6872f1ea35c407b4ee8690db8bd22439d442a72f98c6eab3477c0a5ab54ef3b8cdc45edd37dbccf7f589e2bb74df64b2d234915d3447a43d1b756adf3be134beb1b98c4535c45c016c9aa3c8dc66577aebc1e5a2f77d142567cef59a1dc44dcd4296ec239bec4f6ea8c5a51b790eae2bb48d3fe33914515cd49257ad06f9ec44bc011abff3f7b1a40a726135015dcef1dffcd51dec975be170d69dc417428d19296cf9a23d2010fc6607a9dbe6aacb89752759b4d6e8d99f1a90868ddc92f0bc3b8e1ea1496c7fac3adda8c435af5)
(br 143
(pk 7 19 0x5d650abd8cca1a710bbe2f354cae213dbc2cc06598d82968bd0ef8d6e5763e885afac3369c3c05ddd650ac2a71997c5e6ab8994dae20353bfdbe1b379a2b277094144f068bb095cca03d5836c2526f8ccdef360392c62a7710d9ebeb5d0aedfba21)
(pk 9 30 0x9ebdab54a31509be7722ff7a9224bbdeceaa6a85066f9998c52a300c9cba6eb79275718100ccf087ea72f6df113d0899877a28cc9e1d97b053d26cdfa53b94e61770cedc88f6b4573dbb0f3b02ff3c81946c2c7a104fe0a428ccbda406a1444e04f38d8067a019143add9f0dd91ee01bd77318f25d3917a85348adecfa4bfd061faca9feb0f7eb3188f1373611e065db50ade9decfb1d25c434c53bb8abe8844d137a4ef4ae9a72776ebeb5ee34570eb76064f6b572a6b7c624a61f862ebda39eccf6ca67b2137ef65b4aedf67b332d4c31acf62eef93d9077b109946c1e3074c6b95e91b063bde4cf65e0f68317ef8f6a4b453e7b33dabf12a49e45fadba2209d11728c5dd0e015bb45523c8cd0a3d01b94eae21751ad5845a056e89ebd88fc60bfa2751086c661f89efad76702dd7aff117b8f4f29a01dec21429a7f110b5a3b8f7442da3570b7e30365b276fb311a6f836a78d54e7b7aa2119b089e37345ddf5b7445e83493fb84a877c667b3caf6e20f))))))))),
(br 122
(pk 9 41 0x38cae82bca49c9509d5cdf3e6cfb0a27d66cc298a2a0e211b93fcf291a3da227f0d9165a7bf3ffd2a6b53b2db49d639bf3ee383562ead9c4c8c49618db3381eee79def6fa76511de7e45ff8cc3693b449da2df8ce06b203d04df188b5ee4b4ecd272cb2f3274548cb2774c80def5fd2354af2a1452c466d13ac4583cf2549a596833547901acb45bf5a26fddff99f6ce007fa6a98d648ed14c8f356cb67f0ed5a91a1cd2f7d8cbb28d252254835934ef8c695bf97498653f14855ac03d041ae2d14d4cb28a53f4393227776a9bf49b493c57a64774cbd479590189f9d1153b48d0e337d49b44069a038f58b03eec529f95d9d71b30077edf0076fad46e0359ff9afe8b96caf3fdaa43418f275410f26a89e935fcd0fc4b92f35231e56617fabf35927936741eb0f163c7762d55ed2eef782dfa8a757b9decf9c97d5acb1d6d8e66a855063c86d340c3c69a320af57774192f34d51e4ea824222ddc3ccd5f8844f0183c078fb52ee53d2ace97ed249932f90c6ecfaedda2b81ad866764c8b44976b47fe5d26fb0caec3607afec8ee031e564421928a2e7e31bea7ecb6750452ab4cf105)
(br 117
(br 175
(pk 9 29 0xff7101a4e7245df97c898d0235b8f57d4106af29ae38479154440749d52ebce45a3ccfcc2af145fe0d3902716a4e9ac29fd90bce7e14565bb5277d548f2ba5fc5790ac8f2d2710bb160545619a48e88e4b23b7740dbab2cf49f3fdf9445ec2d3dfecea58645b8bdea03672ffec54bbcb51e1ea360ef18b38e895472d182716101c50d1b39ff53401e74ddc2752842903bf41269797f3a4148191f4f67807d7b46642c00c5e670b4102dcb9526f3bf00c4bd543834a28b4d7f88954d3be2fd32b6b2df5589741a03578ef83538ff0354a1de68f18816aa6745b3df6a79a4d0bb9eea5b69cddbf54bf022c57921f64512aa4ebf86cba442bc6c2f6179be81b2d4effdf2ce89ef04d2284a216578840653e9549cd20d2fc83174e1b3e91254e5f55277adf7c56b4e7805828acb5d3cdffbd40b33d86fa5e5148c319918f4406e155a39647b1e4dcd5404e757ba46ba46229559ea3c87b2a888563668836da17aade6bf1e43dada159088f7f2fd161b06ada51df2666f197)
(pk 8 28 0x33872ce161742c8e19f76fcfa94cca872c8ca4d3fe22b42ed79c53da9d017c5811d4880bed318e6b5e0708926e654bf3ae7c70476e37d9cc6e29567c669fda869953b5261272f37d9a59f6580e12a4d3cbdaa97ba6b8995f6556c4757232d6afe5f79a4d859f49d3f679a52a8b0172e28f36ce0a7f02af9dfe9521e4f614c790681732e51cc02b502f3ec2b734a7e428d2bc5bbb4e5850ea5493221d9bfba33c502c16fc058b5b55602a54172e22e34bbf40b3c81732550bd1aa25f8c9baf71b8480b2ff786ed249f9944f3cb4508a87e9ef67b97aa6c1))
(br 107
(br 106
(pk 9 32 0x1054e33a55fbfcb38078527087856ccd8ccc3792de7ca9553dcab0733ba27cb5847c232aabe71c61e1922ff1d1a0329ecf416e95e87675a26b952663cbe549d40f0d97d1a53d07339551e8732b3c2ec36130d375a2bc67f18c63cfe213cdfb6253e92871492b8e43b8d568fb601979be0f458cf1a236fd1cb6014aa2e16891659e7cfc5bbf2fe48bd842f5a3599f0dc864df7be7f33be52556cf67dbd27500cbd86870947888f3a736c39a4adbd44c9bb3c1d29191c654cca3b086e3752d8606ba4a97495b71499d119c064b4c86634f956b0ac28d67af8ffb6aa0ea35a307b49f92e0fefed9449f8bb3a12c27d22f2e866c9daa90cfbcb60f4cc88e33792e9865d1776b3c47924b0bcf28d2655e0786c01d595e1b16cf2c32e4fc1eed0cd913f5e708affe972bd1a079d6cc9759974ae9f81e8d391e566a4c273ef3de974cc102fb2e5ff1676a48be37639d505159e726c774ab0343db6117635a28b329a203df7bc3cd900d6671b0ac9acca8d13defcfc8adf07fcfd)
(br 99
(pk 9 46 0x1168a2dbe6cb3399f8e7190d8460548df279890c9fef909a95f8bcc76c57b74f5a11176ecacc07325bd11f20ee2c991722dc64b65db22d9c45874ce7554cc85dea286655e45be60ad7ea1cab019acff7aa0e196e8bcce172da1bdc8bb257ad5e7862ac98158b078770ac6ff5855acb4e913d58db79b1a7eddb42991c245bf3dd10a0eb5ea71ca21f7cf6c863a1b9ad538679abd53f985f4964b7fe371e3108530516d45dbf93cd9f795d4cb8a23adbfc96a77d552ac17b60667b38324be7c1995fc0f5aa4d443605c4f0ac3606ba1945ecf5e4aa79c91f3a273119bcc9f22f1b94fa843da4d52ea2122a1b0b756a497a86cba6719868b62e0d599d9172705c19fd1c966356e789fb6a90a621e327d92f7728da15b0d17320baead5643607cfc4ec87a5c1a7a83c06e5ef)
(br 92
(pk 8 27 0xed3735a8bafc630d22999f456df2283c559a17e78ba2e81e882affb7d6a2e078bd25f2c387549e7272d5f62c9502bfd2535da5149caf64b212fac3727d1799e246e8759000ec73f74ab097bb9ed113ef761eba0eccffbe69184db05fff861733c4edf8107673dff6d27745f3133d0cb6df52db2a54d61207a69767655b3d54b20179ec5878e79e5bc301acd359af6fd5ee939345d521edf2755235faad058cf228af9d15f2ed679f49ac2e1ed84b65bf35e4ca6b3af749526965fce650ed9f6ceaa88b10bcf2a9fc27e9fe0dc14024367d14251e71aac3a5f6ebdd9ec36c8e7d27552a03c30ee47ad0eefa578cc447433aa919fea20bcd2dc5879d6b76dc90524ffd16f3cf25496201b742f866156abc5782ab3230f7cabef)
(br 43
(pk 8 25 0x6fe11370c6a7e2ff76d96e2e7865522393dbae5289d5cf2bcae82ed54bde030cb0d34794ec14f903e2caa0aac28ef57cd9d35aac79688bd7eb32d96f7464aee79e1302f9595fa27287fc9fd99e7167997e78792aa23156a43111f3c31dd27ff28b5499f6479fa33e552393d0776bdde62affaa5657e94c67807e68e43548bd5645fc8f2b2b35133c2f4ff7634ffc399079bf4595e13c1f2733c2ac54d01b7dfef7a34bfed558c0faa4a6c34eca38493279278b41c6c2cb76fc39e884305864fe29eb9e04cfd7ea94ec15166fa8b9)
(pk 9 34 0x3ed3e74790d2a751f279479d4d8b3faa52cf3995e4cf6c999fbde0cc69e6af2dbb4e4bc0f0191b7bc5e0501dfada9f99564cf7aacccfd1345662c066ff74dc67974151e825149cab6c55064dd14aa9959697338d1cfcef73754516096efcacafd1b32459336d655e4f0d6cf95f33328b0965a295d42b30a61583493f92a9c86d865149caf266680d3b6f9756aa927a09664ff456ac7078431a0b9673cf200d26b32e95e7aa2a3775a23cffbdff44c87b8a13c2fe6451b4103def2098e9f9b8aabca4b759d6fbfdf29348d65a36c291b15d07b48d446670a7f9ad9797f3bcf41c01e24cf7e1d2ed6e8cfff57aa20e88b857f341d2dbe45ceaacbe23aad043a555742d84b7555be9515577cd13a0e2b82aca76937bc0f4691b059d0d908b376cae23b29eab22740f6fb452671a345e45d56ba46abc99829d9ba362bb3ed4ff4cb7d344fa76035a954e310ec49ffc99feffa4cb3c5e6b3fdea07806aa212355f86234255d6c39fd1b4527bc5d3442e48afabc975f2f77bc4f17592932f7bb5fe88c63451b26bc57e19277e13fd541cbf73667d1eac72f2062f2bcbc93d04cf2fa1a34fbba7fe18d8f9db15ec9f7b6643601c9b7def2e9ca8e1)))))
(br 172
(br 97
(pk 8 30 0xda6d93582c665b17c59b76d9715c84a7a8566a9178886c32bbb61972a0e4ae13591ece4db2ed2555c3602c592b768a3368bd463915386c746e35805c2b3f6d170c4a966dcbb08dedc3caa87180e4fbb5161f9a7c64c72f7c85cca0c7282c1de1aaca949462bccc996ce05aba761913c5a72ae99668948b55627b0f108dadc01e5d521b3cbb4ab2d85fc8bcc5b32d99caab7768cdca631e578cae5e7731708f3231ed91068f3640c3448a68bc6f25dbef00f7cd8af2775d2a967be5da926c5ea214d19a2d676a03699c203a2c7913aaf1a452af443f18be4aab349458062eaf)
(pk 9 33 0x1b31a7ecb0285e3d9dc62214d18746c8896e13a2955c14fc0ab3f205abc0bb632b7d6416f502c7e2bc445cd17c9e49f998451a06689840db13baca6aacca1b15f9e8e01a2ed4412bfe4f91e45caeb53d48fba3d6a483ef0f2aa3d4f39a2fb259a9c292d07419c9ad842ebf8ccedf784b4db2060becf287b167de773b40d5c176165a0d270d9dd1c25d967ae8f52be88c28bd79199dc96c21ec5be66b0b86d2767bde4475165d4f33b0eff78f523be6f9ef4a87b27b5b43a2172a5cd6c44ef330401a3c51ef31f081a2c236c669a92aa4ab2da2991128fc9be068d95d7f5e4ee039ea5f01bde5b95cbf6535529394532617d9f60a5d5e51e19b18c146b1d47c923d335257361d5906afaaa73e00d8d1f6e613d5438e1e95b90477e4b2be160597f93141b1e5be8ae55daa4073b1cbcc8a792eaa4925f1605b39a206ae9ea441b01aa83c1964bf9c1649b30ed52274073279a387a76200c2c5e1ec0ea768807b2938639e0ec5d862d4edbe5d57895d101afe93a769a175d8a5ef6f91c6eb36772f95ea9b597))
(pk 9 30 0x4ab7cea34a3b7596f309570ef210847526d8cf060ea18031d218cfcd853e076478d6a25a29b97f3467822be100c96be29da58623a7b67a0b085e67dd1d6d9bac24f6c3df036d4c3146e85cd1a56596055d3dc497dea2490d6def798cd1c794d229b97d9e6b41556ea18bd2617148877e279dda21485a04601477119374f9ba02b0469faacdada17c2cbf1e41686b6a544f6778eb4477b4db10cc75fc205b756d3bb44796147b3cbe3081aff1d971411ddf2a01b95522119a0c79068153da49ea499af792b6478d5c1b7bf7d6a1088e57c31a61e9abf65a9d6c0279d25bab71786496bb67b7cdc2d98e2e45f8c0d4e92bf936fc2cef10f952730c1dbf35bcd762f3c8259ea3132aa6cfeca68a670beebcc6db62f56b1c4f615ae780b03123bf7c8abf2267c98bfcf8d720bb09ac5ecb5384a4abffc0eafc5ecb478282caf67b4c6bf8cd4229538377ff695c4f9a33bb6281ded5dc9c7a8682750e0d6a2ac153a456546b7d3f2bc0f118b))))),
(br 122
(br 100
(pk 7 30 0x11e23c8b9c36ab4987ea17fabd157f4d3aa3316a7eb563418f2776fbb596e23283f73a7e8338d85798e3171cfbe0be1e2d19a5c2d03a69c629576e017680aae1b6585790f69e47491b8357963af9dce3e76233aa2d0db2d42ff41a7e8adf633fcf3f416fd4998f3d8770ea545f2526bf1488845a486e20f15aafbb002b72badafcef2669451e59613)
(pk 9 35 0x1856135bdfbedee2f2f8ccbf2d39d9f44eed00d5df40297066a41a9f813773ee741931c902e0609afed817fb0e3e5e76df6fe7069c6c289d328cd761de4aedfe323bd486c06bf5789516e2e45dafa322d4baa4028a15e57fa1f6524e7bdf17d8eed008895c52ab6745e7db6f8c19fb065ce924b0270e49d524bfc9f4659d0d8cd5f66007bf632bbe30d8cd3f3b90c57fb2603f77baadd426518834cbb6fa935a9caef3cff1b955a6b65bdcf38a67d3157a84778ac1abb222d4fd7f16d5ffe0124ada191f9f16ee71f7696a77ab806bb0fd3f5ffaf126fdf577341701a3857f2bb91eb6a167d26c73bd6a5b030cbb43efb14bf330cbe58f23ed8bc26d20ccee22b6b4915521bfa6f8183576151e43e0f1345ef33ce778cd235a9ac360b5dc1e2759ec2103fd01a541314a88029cbfc5d2af74391c976c024345614cacf649c262901aa52607f1))
(br 107
(br 135
(pk 7 23 0x2ddfb7c3e7394402eddfeea271cb763d9d4384897e679aa8658663ade78e7ab00d7ea9658bc96720b972fecc468887fcc245e05395905c591662258e7e445ba7ce10a65bb21ed6a017fb3e2cdb0318a2b2fe813a7)
(br 155
(pk 8 29 0x152017bc9e3a4e04e5135a1c45c7170c84bf35f12d268b5aab17b2c86cf814bf0ba6bdd84022f6592cf2611254be4024b110903b171dfef721b3e058f18eb6ba50e9b1acbcf6419178e0f079ad7b9548dc719bfc2c05e78f2310919b3dd991ef725974795f81e06092d9e42b2581edd17cb8015b9356a276e8bd9f28aad1605218c45e3c756944960f22f3da1d274b913b9c79014499f15966b47b9)
(br 175
(br 130
(pk 5 14 0x1fff708f2ad54884060bf98379e01a5fb4ed738638ab9e2cfacf1ec7d1b329cead8d)
(pk 9 37 0x1f3843b39c6167b72a938dee9187673ac82d87e48ecfa74ab169e7399eca72971917feba5143d83b91816a3f487261949c038f3d82fd8bf90f8b1612587b0ae747d8b69e6d07e70fb2c24a2939c6a79ffcd99f35a679785e5df9e4b0caceac0631e49c649d949deecf69184712df5368b0fc6d7bb3d89f110fb0a16e4735a2e7d01aace7e5096ad54c3e2ea722ec97c24325148c1ee359e0197f688ad3dfeb3930bb3ac2a98643ecb25855daf70f60349ce63c0b6382e96ba311252d1a01eea9d9ecf602c8e27afeb2bcd4b3d889ddfce5f07d59e446ff5e4eecfeea9d968f7239d270533e2c8f1923c48e739312554e030a88b1197c6316fc739264fc2f179ed5603f311c061753816e4a2ff2ea28c5e6cf1cf7f2e0c4974bdd439c63759d69fd8ecf9ce7ab139d273e6ac3db4f21e05b8febdc49fa5e9199e6d127ed98179af1f325ee938b85f4b0f6e35e446f367fbf2b4cffaa9bdce738c5f5212c2d7f0edfd21eda7bfc5e01674fcef32c82ce365fd3b9441bfd3f3854bf21675a78bf08ef73ec44b0cf97337f5a7a842b0fd06b35fdbe25ca83b151a39bf39c2b6d097cf769ceceb943dbfc2ef71d63b2d275d2a6321279))
(pk 7 20 0x5585a5d88d5aaa1f07e3c0f54be40cc33f1f58f061ef3c63e792e5f033c9f41dff2160f23d98b5eff97b6833b58b127ea2f3d80f67a2d277e5f95596197d67b0f691ae94fe9cbf497705c798d))))
(br 155
(pk 5 17 0x6374b7daac5e3309289ad138c59ed967704c9d9e8f)
(br 135
(pk 6 30 0x223a96d8416c35db4b9d572ecfad5357f4522d38e75500e85fe7f85caadcc3da84629387ecb5aa4ab9ddbe00c2cccc78dfa34c5854a7bf2eb3c361f)
(br 130
(pk 6 14 0x7d0d81e8ab6f721a7f2e4b22fd3ad5a4b8d845ed5fe5f7c17b303c0c739125e4e5e63516cf)
(pk 9 33 0x4aad91e1982e3ab621592ff6925359da964bd596ecc2da562aca27ed0c92efcedb72fcf1915fe0121aad663141866d40c8ac62be792e36770db3f06cd2338b32f3d9f65f12d9eb30bafc6ffe8a633c8d20b35b945ec2c35fb9c72b3edba9ba8a120dc0fb668e48f12b2eb5a7258f2069396dcf6775939cea9a9fa2f7c451a0788eff1d7e5967776a68c47959a4b3c229a1ed1adf18c510785564b53a655da4edd67b0291d3438dca2835be1f2f376b1e35ff063990f6c5245a3131aac833ca6e7b65c58ae2e2214818d85700ffd64f29f88da817f36c3d92526d6d1cdfe47108b5cacfbb40aab3185c06459127eef3ba6ad5beb3a72db4801b4ffb7d6444cc1d017f36e6b5487d4e30299ea7c3d8b48792d96df19ee2ec87ea70183c6326a3b9c2bb92f92d9f6585d84c236bb16e0562369fb24d97c3a89c66d9ffb17f3ce2df79ed96c2179237768071403472c86c1a1fafecf4534b0db268ab0b1e40ffc05db8abb6b691dcb6466bb76a2dfe17f919ec1e5f41ad85dfe4753a2bb979166d85b0d6ee719ea701d4a2976d36a00ed9cec2377d87e6b559dc3617452200f574575f242e1f538d963776ad91dfeb51101efcbfd))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3.result
