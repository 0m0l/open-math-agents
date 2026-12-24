import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2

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

private def cellTable : Nat := 0x1000ae8005f1f87de001f30000a800009f47ce0000a7c9f13eaf84003fcf7bdd000273daf6400088f5bd50002d3d2f44003d600062799e58007dc000660002d0000f3c2f0400084efbbc789dd3c6ee1e476cf3bb5000b13b2ec40013a0006b000e7800259d474ceaba4759d13aee81f673e0010d0004639ae64002b4e5b95000a5800681c871e00180719c5392e21ce70e000c7000d2800764003ce000410010137ade1be6ecdfb74701b9800689b86dce0b6d000b2800539b46ccdab650006e80046c00374d7b5d000e280011c003be0002b0010a352d440040cd3b4c6a9a5356d21ac68e001aa689a135ad01b067e0018d0008e33ace400298cdb3467999362cc1c265e000e9000918006499464ccab25000758002199063e000570001b80083c003f4c5b14631898007718861cc6b0d0009230ac2400134c1b0463981322c04002c2001865f97d8002140035cbdaf5000842f2bc40028e000825d9752eeba17c5ccbfae50006b8002d9705be00173000cd2dab64002dcb5ad45b9698001fc0009600209001118000216458cb2ac5000172c2b04003d8afabc5995d800784003b4adab4571592ceac400214abaad000e08006b15454caaaa5000558003795053ca8a9c5a14d2e2a619652e000e7000458004394851ca4a8d0006428aa24001760006d0008f800181404fe00053000138000713c4ee000504e9398007c1384dc9ea6c4f9352829a1424ce000b44c9312869840027a001b70003a8001a12c4ac96a550005e2529412e49e00183000c524a9212648c97a45000a88003ec003a08fa3d0004423a8e12046e00199000582328c11a45e000a3000c222a8a4003aa0003d000fa22288400052002004390d21e8611242e0005e429098006c10841e000d2419052268211640c90a05000b88001c4000e6001e23f8fd800730fc3ec7f9f4400f98005a0f83de0019f000bd1ea7a4002b0799e43d8f1800204001c8779dd00070800290ec3ac769d50009f8007e4004360000700110800048e438c729c5001151c2700e637e002290010c1ba6e40003600004368d91b66c0de35c739ad0001f1aa6a4003d0699a5000561a2680e833e000c0338cd1d2664001a2000cd0004c192640ca31c6598c3c0c52026214a30e0019d000571826040032a001422f8bd17e5e400266001e5000321725c400092002130001116a5a4000420001100007162584000185795d0011315a560b22ae000162a8a9166540b629e0005c298a516e520ba28e00134288a180029c0019c4f93c2809d1764e4002d6000a90007c1324c09a25e0016d000508006e4000f449925000df1224809423c4a91c2588d1364640018a00105000338007bc00422000302188510e4208820e0013620881800254003ac3f8fc2007d1123e08a1ee000f5000d30f23c4002ea001781d8758003bc00364398e41d0710ee3807a1be000b90005f80041c003a4358d5000e40d23406c19e001c3000fe80083400414318c50001a0c23006417e001bc1785d8001605c16c328b4198590da2c4003220017e158550ae2a06e14c458a50006a8003cc001c42789c1404d80057c0036a00077000e58000ec00072002250010f08a2240004a0001810841086200460fe002170010207a1e03e0ec23874120390921c4000dc1b86c128350961a04c0ce0016700061062184001ee000900b82d8002382c0ae0018f000650521402a09c1784c0c8258001f40038e0004d0002a0421002207c1183d000d403a0e4002ec0d835000768004e01805e00188058150320a40013e001300481180024c000f00781d0008801a0601002e000b3000cb012044002a80380c028050260202400c2880430801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x2060040200100000000000000000000000000000, 0x40000000000000000000000000010001001b1140000000000000000000000000000000) ∧
    ClosedState 279 (0x2060040200000000000000000000000000000000, 0x40000000000000000000000000000000001a0140100000000000000000000000000000) ∧
    ClosedState 279 (0x60040200010000000000000000000000000000, 0x40000000000000000000000000000020001a0140000000000000000000000000000000) :=
⟨(br 156
(br 167
(br 130
(pk 8 21 0x709740f11cc57afd2592adaa63d0decc394932a66be2e92ec622dcd944cc5fc230f8ac9f32563133313ea387313b9d91044f9bc95054522ed36cd914997d955ac9cd3c5632588eda4f87c410fd922e907d88b593550f656c527c4f851a3888f63696d689c83e45dabc414415336eb62fa5b4988acbc5adb306f795ab1a8e2b6575f22c7cee16555aea0a5fd1914be2b258bd3ef7ed1c6c66d62657f45f4a9a6393f81a530a2543f640b298e7480afecc8aad02d8fcfecda59caf279450b58db732f386da522b8853277899599b4de332a92a8bfa4d9984f312092a962557cfb)
(br 97
(pk 8 29 0x1643ef1c9f118ac1e595d2cf381b660363751adf797dbb17d8bc70b09b99f792afe19e52c7641d6305b055a8d2b8099b2899745183edf7926e2f79de0680a6e50f8ce72ade6c9372caabd464e64f82d957546bc26b7e5630f92d54f1e4a62d789a8dcdd121bdfcb38c9e3f083514d896e8acf32aaf721473450f2a0364cca65ca548d5fcdb37de0d5d4161901a8d5365d06ad33c7d6caecf58dd492cb0e064efb25b8bf72778580ddbf43b76ea0d5f4d1dac86d0bc7a515d63d1857b94950cf24c0faf995257c73fb4213eca1c63a568c07be7903968ad0afbeb182c23259daf8bf14a6193df3bc6e9b84e6cdda6e1dd44dc4dfc754dc08bb9e67fb)
(br 207
(pk 9 32 0x5927c14fe4a95191d5a8a3d15478c1adf0f92cfe4fd8c3b8621af8adc6fae84fe8a191f9f666069581915c6b3c648041ab1bd8cc0d6d27f845f1955f333f92b66e4b1c384f6b147de2fa2b2b6f2e94c5f23a1c952734dba84f0359e718e50f4a2f91637ac68a06b6e8767b293709ed6c73e402da662dd657c9cc5ff1c951c839565a08e2c764aca4ff22541a86653b6788697c376543db27d96387147de1a3b4e29280f797437b59b59c8b504ef035a10650c467d438e5b77501ba53d80db1af167a241e13c5ba5a31f5e4cbb297267a53c8afab54093c6e3ec39df6334a7b439c81c44e94b792593461aadb6f77c518d11bf9168b2fa565c94f4a15a7c7234456069c4aa570792d4727ca6b3deba779fc1c7f13f1b958be3ece60a5d1cbd83ea38f70c965dea6d66f828d646159f73c4f9b4726a35c9250e1cd4c4dcff64397d3cf52e6ba75551f4aabe0f99851573c4dc14fead2550e5d6780f7d9259332fb6b4b3ec7fb)
(br 179
(pk 5 13 0x163339c70478a5a26ffabc5a2ca8c5fc95078a30b451c6acf)
(br 86
(pk 6 16 0x793ebdb6c5f37a4b1f41f5f050dcb48b12054f80e316119cbcfecf6ba79051b016b2caaff7c04d0c6a6551ac385a0f18d4acbdcacf)
(br 64
(pk 8 25 0x1546e0fd59f4d1d29a2d592b848b09f90325520a8ef3631680fef4319a8f63132e8ac024ab6f2ebc73da2c0bf23d96f24d289e12de05652511988e4fe1c715f7936efc1baf96e13ff607ecb68297d72c1694fa6663966532e586c149b97ddf20954ee7274618f906ffb1587c0bdf04fd16a827adc2b5f3bf2ba9de7a6531b19f63e3724dd940e2d79db9cbbedba1ca6f22b22c0aa7c0b78ae51a8b44a87873193b4cc36b1b285baa77dfb260277998081bfed4c3d6f9555aea9bcdf85d4a8ef5dda4972a68812b754024a9e84ddeccfd8471b9f48b331c9fb07791316d93bda12dcf67d709179477fed1a83cdf016d67d039eccdc2bd1345797569455209e8b4fb017f4ccca6206c679dbd19)
(pk 8 29 0x1647aea686c6ce63d9cb6b0f74a58d743ef45726d2efecf3df0fb072e4cf6e3c82b6486b1b92b2eabc4b773ed1881158dae4b7e23ab7a24b1850dd5a65574cabdb9a96ee4af132ba26dcb406afec4020b66e6592c63bda13fdef23bb46072cfec2a2c8c8379fee61c8566313f6144f04d0427b2a7108e04cf28cb93e0dc3ecba2458b427b6e5966ea33f29b81f0a5d1772a66b973b5594052a5955bbe8a7d7083cba0ffec964abaac62ee51699af8cc77b30ada68a5471cab92e6297327c08c1d1568add6352cb2a8a3bae8567f054509e15e8b924c390e79dfb312d1b577be6504fb19920e65d8a2bf21df6745e2d5a2d6dccce4f519f94dc15e5482b2ea86459647cb25a7ed8ccd7e8cc7e53)))))))
(br 159
(pk 9 26 0x391c6ac3e4dcd19977cb54b2bc2a4fbf515124c8582d8ced96af26451df8b07d36772beb48ac932f549bbbe4bda697f14ab8bf9504ff7a63f60a16ef9c54720963d10dd0c6f7e92cfeaf2b9f669abd0c263ea393efd65496bf1636589f931f039633b2fcaf32649fc7da19377e92fa98837ede951a64c1ce8d7a2a249f21e55722d116521616b134d7eef812182a8e3f98b8b2a1f2c75ed524bfa6deb181452bc2c0a7d9d47655d8fc92a1e0ac365f6d79d3168d1d377cbe539fc6f266969d8c52827a60d17f2a2b94a243637ac74706d3e04e5bced047b3453ef29500d78e334aa4f6dbdfb27cd14aa8e14a6f5e2d6bed50128e4f935584e357255968954cf917c476a93e62daaf3fd8d16112a54325b7a2c2b3261bf8524687950ac7888d4595b0b754ca9312a69a25655aa269f3455ed2ef8132cff6392804f6a3a1c16caabcbe4a963f27ef44e7d4a05aabbe7dd9)
(br 135
(br 173
(pk 8 22 0x1648b02afde71313325b2a4a964b1b11df7933e31bc0acaaed4afdd592c7d56b271ef46a62fd654955692e7e7ee288c5df28cec7471eda94b36365b528f91637f7b4a23058ee8a4b4d9979287eeaccb630fb2a4d5e929deae824c9cbd8e18b40c9b24778b6dea3947b9973ab04af1ab46756c306e16231a1059931b180363afefd11476716ed8c4ad783d9518c52c7b7876df0ec2c23e7864cce8f907779bd37c46d31596505fa570f70d734ca1fb6f698de6f88c372572a4b01ef8b51df7bcf5)
(pk 9 37 0x1f5e96303e1301a537eec614a7ef44b9cda45ab84c1c2bbd2a59946804ae6f07f2a65eac06a9a8cbbf46adad886e7b6f26bd695251bc46e7449deaef167ec0afb03b2a2d8a15aa715636567afb591bd95f26888ab1bc6a6abef6568e1decfa28a0b7516ed6795e963894d93ebec1e231bc0e570fb889b07594566135e95c6f25bf684d9bf81461a3e8aca9332e379c4aeaa55b2ae6ebd5dc6ae8ed03e0b11e8d91564cdfb18b4b1f914c530b14db3651d98de209982bb585aae7f1b06e2d7ee183e6613c47034560a7b5a94ebd2a9fd37fa26fc5196e2b33904f6f2a38dad40a1f5e3f61457af3f7652a4fd952c0a0da9ac95cabd3654872d45225950525af49599342518ca91f29325658d980a954538f923557baac666714525bf93265e7299c496874505695b7b53d196282bcac9059e553fb123f590f178c0bf10657d93edbdfa3795c049662ca92bdf))
(br 131
(pk 8 30 0xf61741cbb159e64b4a1aca651a4c8f8ec3b432d60d525294699d2bde891df7a6fbc72d63b2eb6f22c46af7b259a61e66be7f2fc68e940e34b3cac47646485de3469568d11a24e36578cbaf6dac98a50ff62fbbd43159bb27df09bbc0e4b57949761c6993595c96e874688cc4cba24e3678ed7da1b9cfae12fc87fd92a8201acf1bc3e29851561fd1b2bec98ec8b7a9b258839557883b592a667d38dce07432b988d81b4cd9694927d7399db5a181dc23443ec109e4ad95243fd8a75eef811fd0eef43ea0eec9a23e8aab28f7a4b6d62640a547f5f9f5c278ebc2b57ae9a586667a21f7ca3)
(br 123
(pk 7 27 0x2ba1d8c263e6228f499d8693ee119e2af4963133e54b18dc953fabcd10dbcaf47daf3fb2e0df4a58c1cfd8ab99da379474dd724abc95c51a1f5218ff630fb4a076d46a4fa2879e3779fc4c0e0f3bf78b14616455e24a916cf651bd7a4b26e5f6d63957b680b334de5df5d3446279667f1cbbcef41af3d)
(br 107
(pk 8 33 0xae7f00da93d934316a7e3932e412257ecbf2b9fda53703e928d2aaa9aac1a83f6326fdb5b1de0e4cb5dadb8f94ccdfb795f63bd265c1b6de556b6893f9bc1fd371f11db71bc279fbf0e393e825f97aae87321e26511a7e4f9a47ddedbb5476a3a1aacf41f2ff7c46a22c7c988e892af289fef97e04392ac0fed92f43e2329e4128c7f8a3fa58da3e0abca1b49de6f09e7d0f62486cdfb3bd3e4b0da28ee118b408af0fcbf2ca98bdb3b7ca8047ac42f47c4664af9fc5fb9432fc87e514ef4f80a54f2168ab7ba32ef2ebf6f22b5cac6b5b24327c3e1b527f13af21fb6f0f)
(br 187
(pk 5 15 0x2abbe0b65d56320a1f97e5d29bc8143d0e7f33)
(br 161
(pk 5 15 0x3499d1496ab3373770a24af02da28c58c3c451aaec852c96932ba47ebf)
(br 115
(pk 9 31 0x82034271524cba6cce555e213c0edd823f7a29355a8eca9991643fdae650c0e77f8c3714a4a95c3c5a613c297e698764abeb2be40b9632c64c287de32fcb732e7d391dff128cdbebc3e215a6c1da396ed7d86ef2d14336a08fa760524dd06e1677b2a65cbf78b1da4b33509e6d2b335f36f13d28be3bd4cc9fd6648265c779993d303b44767b08e461922b263c401fa829128ec467f261282c96862d57a6e78ccc9b9b413c9e9b4a6702ecb9149b83abc518115c0e4b655a2eaaf01cf0036387ebd494ccda575f158072ae6a675c81c37a1fb972e912af5b795dfa862365429559e1b948c935b654aa53a4ad32bb278c95300d054472ad1d7a134105bc67690a3f3213230b8e044de19564129b27ae8bd58d47493c1527d8c94c14bb3255fdef2fb0564766dbd95f2011572adbc9f29aac1563af05fd15699fc6ab1d94c8b171c15332d60f8e4cde5324dc56ded6a11c283e279750e4fa54997fb20d3324d7c7756bf4bf01452c9da8ca3f146f18de4ccd84d492d47254ae597f28f0c9f32ad26953146f1bc5b4c8b3fa2b6f2592a8614bbdf)
(pk 7 24 0x3bda6c828ca66bd579ec9524d913c13d5cba5f95d8ab1bb39325769d129c7d14ba5546a189ccb846f7e95cb2ccba4b2ad8cb35e2b91f79f45d693df517624670b5f01b0e2c6be1e2bbf85f750db286f633f8b37579a8c51b3c573617ec9681fd139))))))))))
(br 172
(br 112
(br 181
(br 158
(pk 6 17 0x78dffa5c252f23b8b4046f59569049289ccc1499d23b8fde91f56917f99c6c822252dbcbf2aa25ce074d8ee1f4f9fb0ff7c275f)
(br 134
(pk 7 20 0xef3e27ef4652b2531a3fd978534d7e3b9672c6fff904ef29e501133770586f65b25f7ec83ce2b7f7ac93996ef2ad4d5d86a2b56b2acab7b2c169c7450a1f1107efb2bbff0281ae7b28d88a197c79cd6d321b0b932ef4d967f633722556f11c1aa2406be2f9780604fb)
(pk 9 25 0x1a3bb817a14381ddf94ce653ec19708163ed78bbda5775f27c170326f7ec43f034a6034fb1bc9f1cd365f81cbe273472debc55a5d0a17eac151dc6f6986d987d84e15042720a248b68db7b4b3cbe1a85e26c356dd11c9d124ce934db7429c9dfdfb760664ba40a168906a6607877aec0e89332e97816331cde399c149cdd81cffe4d59253934605bf4b2c39fed35e376153ec2f0355df9205e8c92c49959c0d7f617b309cfb2f1690b893c6c9913af805dd464e8201f48d215d19367d8bf05413ffbc2f273289f92053f62745dcfd95e4ba539e1f6cdf42734f4b285c13de22397e37bfd1292794c1749436d18fb4fc51253373b84a4bcce1dc8bbc72104bd4c2fd25f812e6caff2e9042d1cc4167897794a61f56976bb6b603104ba1516f752f82701d76396b6ea532f91d5eab554fff6cedbcaa8973837a307f49fbd339c9cfd8fbad1bca8cba5f9043edcecf1bc0bfeffcd2a607d7c150e378380cc814bae77795487e9bf1f02f2539f6fd7265cf14ef11bc0abe0bb35b494aa8906f9de5a31399389fbc41b3794c5e13a0873dba0f8299d6f1de413edce5513ead9)))
(br 166
(pk 8 30 0xa49f6911c6e2b55c29bf112ae2e0314cc837c9739551267530698af3de033e82d327b0f8e58b0e42979f406991169038add5066e2fca1c872d2efed12672b792e71564527c6f0fa255bcf3ce365e5d114da66e6cc8a0a546d24944f7f014a6031dd5a64ce55449f6050b81f4c95a247d81f4455c5d186f03afcd306cde1d94e23bf64f94a2e23110f87886eabb073b5689be9fb6e80aa1fe9990473f978ee52b905ccee74c93317530c14e7a4e47f5508e8c34ceca662517f98a13e5e7d9157ffe6de8ba240d695f)
(br 191
(pk 8 23 0xfb22d9f44036acaa4f86c86a991756938f7e47d13378cfe5def1c83efa09c3fde19f7845a64e1f6363345cc957e2cb7e45f465f88baf116fe3fbbd642509d326f969741cd1ac9bc1f07cfb3f9fbf22e151dca65d20b85b7e0d40eb2bbb465e59104b2476edb722cbad194d5e5e3b97fdf2b43627db07d151755888cf3233d57172eb30bd7caa77ec8473ec668b912aacaab23b839df1171f74717aad9bf8ffa32c84707db346bffd878b27075dc17597ec38eddb6e03e5791c9fc17ff68bccabcfed56db4c1a94ef160b82ce22729b77de09fbeb5df67e9)
(pk 9 25 0x354c07e4871cbe13f3668bfba9c7463fb314f8b9abc9493caa68ef12fc567bbe27cfb56f08dc4170fb414df80dd49c3eda377ce29bf22ccc5ad6da65557bf6dbcfe1f1b346248bed8368b81147d19bc21d981c27b6f578d95eff1f01ca714651be6e29f0917c9fbbc429d5c5d12757fcd917552f88bea93edbabc5d4e7cf14cfb77d772734cca7edf7be3ec8bf12d47deb60702f92d5019146dd5b7bf97827f17693fb4c23bf79f148a3677e5346bf34f56aff9ab648b32ade36f532087cbf378458df64d24d9be2e89db24a273daacff1b4cb6f44f241c933f467660864ff1406ea77f7c7b1b1bcefd9392b3b7fefda6513733465311765a4083b8a1f4df937a33ecd18399de3b25d918d67f014c998ae29a31f347d556db1fec9327122c6f2788fa2e7f2ced80abcd1afc43748e5f497e9b1394f2911c39de7de50706f5e2d26af27fd7d99d82fd84ef6dbcbf06fef1f7640532890b91))))
(br 96
(br 183
(pk 7 15 0x19ee5a25cc5c0aa62fd92ee9bba856dac89d5f468d9071c67d84fd371781c73ce03e914e2e0ab92d0ee298168237f9cbdd4e722d28bb6c4ad9b51725e36a558a451f1072a4945e9bba85a0eff39f4611dbda32b94360a0b94e6b6418a054f99c77115d)
(br 113
(pk 6 21 0x299747be778cc9609259528fa7655ad2b9a975472550e92a2ab4bdcd5f4a782f530a69582ea53d952eab416dd89e3eeb61dafccaf386f226dd19659c8a3e8edffde0f68a0f4fecd107)
(pk 9 29 0x13f2999d1ad524a0d5a1bb6b5c8ec16cb1fe8fff6b55c9ef9c2b06fcb3a139d49fb29e731fb6499c376d60b5c9492597e30c9fde98567b69a355a1bb42cb5cb6b29d4a7d039a237ff6b50ac1bf0fa6cf67d86facfecffd13acd82c2fad339a3a10565fce455e3725dc1c2ce8ffea5ef1fb4114dfead33a253745169480df8356a37816fd99f7668e861c0f1dc7d914bc0e0a7fe540b14c17fb6f95bb7836d2441dc2c1eef1103b46d4a9501ea6caa0f45641d878adb5281c1495ea7fbd8ce53ba888ac3b0768cef7b708fb7380f77d53f659413892a0f29ecb1dd14d302cee5207684e28a759b6557b2cbd5a0a56e8a25372b43e09477db38dfc16e5694ce33851bc59e75f7539e2e37f528a6299bd7897ff6655a8f9ce0a16dcf6ccb46a53346153e0af52c52e594a423ed82dc2eb9e07f9ffec5ad1b2d2d34dc0e23f68d1733b43fe8d4ca5a76346d4d12f0533fc6b96d1f65c91cff1f03e958d42f7fbe3d45978cbd3719c1c2f5cc448ffa8fb254cead6d97c17fb345ffa94d4b17bd548aa3a6c82257fc45647efbc29775c94ca716b768ae70388bf6cf55329dcbf5d)))
(br 88
(br 200
(br 44
(pk 7 20 0x54dff63eda95f12f8fae71782e4deb4f2d4b7211d284e8907b05743b5cf8e6ee350bac9d119b449b9a954fbcdd96847299402a9fefbdbe16838fe5cbf68753cf2bf2bcb4da4de24ba519bd076157cb9bb9cf82678bbf1ca46bb58fa5f13975cecabbb3c1c43bcfec9be8858bbb7)
(pk 9 28 0xff68916d4ad281ad18de3ec77dc97b76f2cadb9e3e583205df633ddccb0dd4817b58d1a920b7c0e117e5a2ba29664ed2d1b9237b52b76bb972ced2bcb44a60599db79d96bedb590e0f171d9533511ca76d6ff5dcefabd53cedcd5667ed0ed28fa16a466adcf3441cef39c9ccd7726e80b07725ce3edfb0dd5a5bc4a139e768bd772fbfd72dacb9f8b54274dcbdcf3717de02ced9e3e0719e45484eca53a26a88b7c13ed347920aba059fb5205e8816adf2bf265fb6e2c0ef882c9f6dca577339bed55cb304e0b8fb6dc3a8cfad5652255e84e1f07f39be05d74b42f2e4ed7d877fe0ab6b5cda51117276ad4dce7cf075197db19dd9df77039cfe4fd888f11a63b116d65ba66165a05e53f6caa4efd517f6e65d1195ce4ed4adbaee4dd9c70fdc6a13a6e45a2f88473ccfd180c9378d79cf89f1675f3bf940689dcfe384e5e6a57ed48cfa53bcfd916f9e5ce5c82aefa3079d291cf2fa3577dcffb6a51f679d129178dc5a46a305fedbdfa2dbb3da50fb1b84fcef1d725ca262e33da50bbf6793ececa4697c89c9f2978eef2f33ccfa94ef29ca34bde435be652d5302bbdce055336979a2223b93bfc5abac9))
(br 224
(br 146
(pk 8 26 0x16fde3b9382daae70b5939109d5427d338d9ec1753d94b4a072fdb624827a3f412254b7871dad8c11bfd882be87ed28fdb87bc29fbd32fcd30503aee4f99ab4472acb29d900db2f222530d81cf3ced2b6dfe3b97e874dadf9fb0dc1be72cb3a6cbf1df7632c6cb2cdb6f16d365477299ecb7e9b2fda20b123fc36bec825bb760b593efed9e7b3f7e47ecfaff225f57bcb93ce8924ad3661f6c8cfc82bf9121b073bde4fee4e897e3302c1de49f4964459988a24379502a9ab5feaf1dd365f87cde3dbbce4b285b49c6f260d68d30bf163f7d54f3c82d5bce20d1902dfb02fbd49c920955777ec4179e77df8273f85948391afdb05a50dd94e33d82dd4ffe75f620a2511cd5523253e3efd98d30faf83d92f)
(pk 8 28 0xead2b97f332cacb104cc45b63eefb08d936f765336b0b0fbfbef19ffff11339ecb773abd9b5edc272d73815b61902d9e22db7799dd4f60ed50b4bc178ddc83386e14efca5b8a677aec1eca93e77fc4cb566941cf6d526595ff30bb33dab5a2995185816b996994bf4436f9665fead168bdb60f5cbf6a4b2f27249d74fdb445d653240b85b9c5bf15c8ee77a09ece36797a4edb0b7593e40b0f01fa8bd7c5ddec1453fc9cd47d0a1605938bfdde81596dbb4a5dbec5fb933859c1ef059f4b7657397e274da25b6d294c36ff68d48a43f9e3f6a60b055f6d2ae5b72e99d9e771775299ebb829109c2fdf))
(br 216
(pk 9 29 0xade04fca94af155af46c9f034cac4b6abd367f45c7db52816530a0b889a9748c96dcfad4aca9043705b557adf0bb1a88b39fef882c0b5dcbf280de1a94e83953f87d7d6483a278bfd9fb6885bc67f2a30efbe71876d1f26de25a52c9bc37f397368c5cef73e50442ed67ed3637bc7695ce8938cdf3bf1752156cff86636d31ddfeda8b838ff1b739997771e7b92592ced7fe8c45dfbef72594fa71b4a6085b9cda5a3fea56dd9e2dd77fca5bccf6624a443fa33bdcecfbbe91b58568b9c67640ebd67bfd744155bbe3b29448eebd01a3b955df5e9fc287cbabf323fc176d6cf221f6776d06f9ce7d4a05838b40a379fc3eef33b52e50b5175245cb3fe73ed29b901ca43ebfb60287c5a06bfdde7d699fb6f8fa164134bce890b41cd3d1d237c1b1b8eef2d27effc1a99883250eeaa9b579fcbc1b08ea652f29c77240e67dba038b76c2f695f0cffb3f78260af1b907d05953f6f2146f1a79d0d19e8c9fe0e5f3cddda20f88af5519e50ee31946d0e5b6537)
(br 106
(pk 0 0 0x0)
(br 154
(pk 4 8 0x5da954c1eff578732fbca97e23fb)
(br 192
(pk 9 29 0x7ed9e0bb9c895fe178dce33f99f7ab997a2909e16e4533797367073ca69af9940b32bcf1a9b8b527f34deb6b3bf44d4a65d15ea980a5a442d6885cdbd41f71aa1d1701af4dfef1d95d85dc96945a4714f39d76b7c59277b9d7a822352d65719945adb94cfad28fb73b9255347bcbbdcceffd9a21738c827f5ebd9a9436fdb9cfe4138d7b7202dc8c9d17ec839e053f6a59eb99c613d77653f90437ef8fdaf76ae59595ff1df172fdce8906fa94de5e853df20856ddce2d02e52fc4e6d890dccbd53613cb3953329e7f1bc775f99028eed2dad4a072f9c6ca2fa9138fbdb0b4e71b29073b273b924ff2af49fe959eff3fbbeef68cc9decf4115b154e741b90b42e68b3b6cb2662f5f393d47797a9e169bc413bf6428d34de9208cc0bec9046c4f78ed29f5c29b29f2debb83677105519d4de304bcd247bd105dfe49657db58fbb6690bd925386e66149fb496fed37)
(pk 8 24 0x154a9422a60f3937a9b36b357829fd8fbdadac6486c0d519ab4488e5532635d102f466d71738da53f7d40e1472745df87265a345d3673ea8271b0705482cab6bbb8efbab24cc39e79a24ced1dd172a99e44cce7bb9b43c27dad9556f5784ee7ffb988d7f652568599ec96dd55978aa0a8b88b9c92ca96839e7ea6f169b0569592d306d99c6e49ce16ea05b4b0e17838ff29d91382daa7ecbc0ee719bfd4aee7248b2ad1ef4dcfd9494f4d904dba94157773a24771f6739697e33cfdb)))))))
(br 80
(br 216
(pk 8 27 0x778287d9e7bda95bb3d9b75aa939da52d1d917670b4ce193bda529bb9370bf3c1be88e54c67297f8b45f7272eef2f832f1cf6d13eae59e298dd77e49a94922d7381bf688b7338dd17449f5b7ad4159fa40e795ce8c78da4b7e4ddb4e3f2ca7d3ce8c6f95b29c06f97925a7b3c9f6873483973ce3cb4f24fa3edce07ff2e59c011be89de8ba90b20cf7951c9129fddedbda4be7bff2bc423857c4a8ce355816ee7396995027916aaf6804162e14ea4677fea516ed9a22546cfeab8d45ef9cf08eff46a7194ed129338f3ffce2d4dcca8de0a8bdad93c82b4a37a241702ed1dcce654f2a6d1d4a6a577af85267532f955df8a17839c9662f82d922da8ef53ce79ff5d)
(pk 8 24 0x5c9bcbda25392a2e8d86f68b7c66b90b2eece7396b6cdbb53681caa6f9a377a95a8a41a4ff44722d0a1777bef688a79cd1e48b5373399b9ca6ff36f7c675507f92914ed41477bca9b9cfb171b5bbfe4fb0fb29f4617dd6bffc99f5280ca9b923ecceddabb7fe88ce17a99c9c92b79cb40e78c1df7b9eb73c45fc9dcaad143b76cbc929e43ed07829f4d20ee71f6179bebb80b9d947db6bef339de8bb46a468f922b67d70e7859fee76ed82ca64b4a53cab077a8c27ef5a9499ca72f10f052e41752844f9d4acd76284dc3c5478373aeee1137f194972f60df29173c6dea4f7de290db281156160d22e07659c687325b73eb46411bc191f652e72d0a7b96a5db1c82ad8e7854e6fb4ace527bb513720b49be0dcb44dc2b52ae4c9e059f646a57b1f7df1f))
(br 72
(br 200
(br 154
(pk 6 17 0x1ced2bbd3236df645f1368bd82f8e79dfa24eb539c3db59483653fd8aa14f2331b299dffd95453d1d4a6a53313e539da94a68d4ce41332922c4532dacfff)
(pk 9 26 0x7781b13c1b28776aa61e2b9abb1ce372d02e3b045b597d7df240bfec227727e14aecbcff17c5c99d4a52370bf897c906cb065172f904fa0b8f25a76b5b9029247d833a2653ff44832d3f95572b5f1c228316b471a88bf97efbe0539346dac5e870568a0c7652e2514d7ec177d1ae785e7943fec0a927249d1277f8c6fe94fd96b840be79e5fb3ec99e706d48fdf8b67a8e6ed37609e6eeca02d299f72792d346a51a913c82e0cb05a57794f0172e8368a355cbbfa9468fec5aefb69de8d54a7c77fed123924afb1bc5eb970b6b68cfacad294da9bb3c7de55448bcdf14f924f9c9391f6e5df3f6a79bb2d1f79cf3c216ebe3fbb539b82e3ecfae116b04770fb8373939ce3ef46835a725b5f95a9e42871df14fc5b9f7de13ede24f8c779f6873eb928beece4e9499d4a8930dd18764df9cf2a4ef6a545d3f44a1da50168dcf94f2725371bb0a8968c4f1ac19ded0f7c78c9cdaf4a4bb5f6d1b0d738fb7c4a51aa2eb5bb9de8377ee46d6dab9276b6d28bb7611298508217f65cea5449e3a91dcbf68da573d6856e8f79bedbda308cfc32053967))
(br 106
(pk 0 0 0x0)
(br 208
(pk 9 29 0x5c855916949ec7ec2a496b68d0e62db7eade928ef11c29763538c0fbddf79fe1b05fd9bb1b53376a94434ddea537d91dc54ba62789f7a1029529be1f7fd2797e2ae8c4fc2b439cc0b366887c531b41017f63ef8664b9298904a9f6a6ff2fdc4d4bb67c49544afbe706fd1f242bb996d858b87edbb5368db5fe66af1ddb796ee772564824fcde871b5e25e708147d60abd9cc92609f7a8d92a6959cbdcf28f0e17c6bfb0beee0df8b2bf9211f4512718b5370776d62f6de48ea67b96094a5bd0ebb8b53746a06b64993eceaa7b5b09ba55544ae8c1b4cde214e2397573ded2852662e4e778eed197eea0dcfc095ae1053a815be17d68df7d14c3ff67ec895b0e893ae8cb2ce3df24e32b4b4ef273905e525ed903746aa6674dc0b9cd5d837cf7b7c42f5d72e45cce7eda319bd914d65741b936bba94535904bb60c2bc0ff67d97252e302efdb3de32946b5a14d37138c1fda7e14ba71a1dbe7ec337b2876ed1722ece0db8c3da6eda7181a6fa1d05b7ffdf)
(pk 9 34 0x894534dfad1c44be0a1cc5f0f2a31d46cc16fb845e5f239a53b3bd33720186dbb2dd47491e34fff6546a39052a751da9137277389be78cff1c3aada3538c6fddc832d20c399f5a959eef0192aeb940bbf65283d11471b37da345dc91f60dcb41bf7ae43bbfa1c4e71aeef616811a48bbf1a35fd9ec4e027192a2d391a5b97fed81bfed73df1de1b8306f29def6249373fe89b7e1a7ef3c87739552a0deeed4a3ddc8449c7b04a724fcdf021fb0adfefb6e77a1c6f80ff6dbcfe22cabb80dcc5c850ee65a95a2ca7edce5a6a5352a568e29220277b2b9d06d14dfc7023b3ca8d1a89bd1e7ffb684f6271cb76ca37df5b7016594a2ed4bd6c87605d1ad920a2edbc4556d3f6d6d110689991dcfea3bbedb69472e76de22470442ddce4a6e2543ca8c3b2cb471aff8df3f76512e4b4ad1924725227ea0e6e8b91db5f55e83d5e1ba872dd55b316f8f8d5d9edb602bb8ec0c5cf7ca5c622e298526ee4bbfdf959c78fa9c67b1db445e546ffb5))))
(br 64
(br 200
(pk 9 22 0x1b58dcb4f8a984ebacb6dda3833f6a4413ecda5def028bd373f65d6de414489da31f60cb38bba940dddc9f43b7f7ee16a53e82e3926e1e37c884dc83fdb76a63ecd2a91485afb6d61bc37224cb6e82dde4dcef11d7a2d7f9f5b757d88b7d98b74a7cb912bbe40583177f6aeda95aa8d41920c2c5a05e8d171172f72339b5f7b6f6a2fbddbbc9b9c95d306350fe799e116667e595daa9fb0af1cba672d40447bc521e0cfcae4df65ce3ea506e012d07b3cfb149725e2d694ef77ff629025f9a7a314ea535489a945efdb477d9fb33b468bda9fb77b3cfbc9ba016ab4b92ca3ede445a945acf4fd6a0c82ea66d831f6aeda943765025469e2334f1f20f5c8067eefb54bef3c037e5aaed960cb2ae4ceef296ed9ff139229fd82ebeda95b5ae84134edf894dbb6572ef36b93c796d603dedd82b4a876933948b537ad)
(pk 9 33 0x1df4180d57fb1bc0302bd8882cce5baaec6e5b9720a05b2da5462380b4adbdde2703aacfebef88c9e07a853df51c150e0bcf36816471f50e9f8172f82a3529803ea8d48eb922ea60cab5b92a419fdd5eff634f5ff3aaad0e5ac957f9066f91c4acfc6e51d0f9e0da2e4e419c8d4a1bb49fbbedefbf322adff33b7346efb52b8d941b6d0511c53b59045e5466dfd5b20ccecbdf06453378296fa1ddf99f892a1f6033386ee31df839f8f667b9264f79f7712a37a2e1e5c8146facb7c9f63251cbd1a8bece13db58d2ce14437fbbef832c83abb20c756f99c16adb12951bfd1aabd5d96f3f01d3f6735f6095bb3ebfbbe3eb04ce9f9c9e394c6b46a9f80a2c0ad27d221fc77291bc5eaf7faf51ab7d9fed12083720783273bf3cb971b6e0f654dcd2b4252e16dd5c8de8d51702fec7d8db66bc902c2e0dc0b275f1c9372d22e03052955b6dd959e718fbdb385177f938e5e2d1f6255ece306fa3b5))
(pk 8 27 0x9905117b20efbef8de0bc957b1b8f75d973c4a7d7372dd248e4472350ddcd57db8943b7b1befa11cd626e836d2545e05e9878b6c37df7df1eebbfd97237b6c9b81dbb695cdcb7447709247befab61cbbe8ffe255bbe37bbdc4b3f0df26e0ae250e64afed72aec3c8310d37d56cdadad3c4822f1bcf6024deacfd9ec8f796ea7e5cd760620ca6676dd5bbeab6cb33873be77cef281bdedbeb9a384919fbceffcef3d977efe787786f06df6ec0e41d956f254398d6ab6027b1c80d3f04f0df7ee0d3f29d14472c81ef08fb5c6aca654cff8f7472bd5de791a809ed9e390bd114e19c6f46adbab62324fc5945ccebeda303d5a7e3b83064cc8b7d76ade26f472355765e02dffdb3cf6dbbfd97a8cb15d445fb3f7b699b5)))))))
(br 180
(br 112
(br 155
(br 166
(pk 9 24 0x1751a9829bcf66756948cdc8aae114f87d8343370709f5ae6fc0e2daaa6f2831d83519767035cdc0e4705ea63262b9b81aaf6dd3fa71da4c7fc11c2804be186f7fa195c4f97c948a05231213ea664f23a24536f95cce073d8c9ffbfe7f1f389170e3b6ed099d5ae48c93426fe760814e416037ef61c8d62390f4291915d9cff339efd5a3371e2e71a8c0e034db84cef88ecd3ce8689cc0f25ef1c41bef0fa6d123b94c08923b4495da4ef67348380e14f1dd40c0be2c06bd8470e4bd140fe32aeb45a1586c5a8d38abe18642a32e3f8adaa15ff978b44bbad14f93895b1217a2537e53c14e22d56bcedd0288eaf3f8ee890bf92877eceafa530fc339cd3ffd232ece9b15df799c35f5433e8ac3983887f183ea0a1b16aac3ead22e45255e27b794189f0aabcd57f06d16248d4481cfa873dba8e5fb41c304f3be2e397fe732e73611d36524f9fd2501bfaff1de647b7c450c302ea90fbdc4df470731c423f12852d638b116ebeab78c46db75470d73245890ed4c7bea7f7922ff80c9f5d)
(pk 9 28 0x1c9e177e59f51546415737494531b57af16b606917173ef64f3de5a66c87d37cd9656251f629c49a6a78c9270923b8bab84722e4e3f7feab7aad15323e8151dce62fda274801c5cded2c14d89cd299ef1accbe31ef0d117ab6d8f7fef1a1d14f1e516b7cab645e71d5eff2b070ed5abf1c2cbb4cc1f1c8bc31d9b7121cdfa5327c238128e0d0d86f223eb10b50cbfce3f9f6298584f83a19886ca67f27117530a8cb95c1153021b03a4a0368e112708f15b128c44e093cf61a9b75142a317118f908eba7f2fff9170a7fa9f0348953cbe27008d9f17108e3e1f64497f55fcdbb144fe79171f6c4bc2bd1c155f9dcdb08e22ca3f7a8daca347faec3e45ff9c514ff86438dd569b756de4bf01d7c075d579170561f6d9177ffa19fce25d56abcbf2f9d8153c644a40ead57a1811760d9c4c91cf68a7119b8df28e33711fa982b2a42b2f2b73d3e17c480e7d8f7e035bedb590f8736783e3425e5647568157113f56c0e6869f0daad5b869fefc9913ca78de1f1a3a7c1a75c3416f19b8ec15c9ef3de4ccd89f622ba245777319b97916c34c4e2fe18993e643b2d6d80e2e31ab11c8932709fc1cae3b5d0ec8b27c39bca6fca63787d361b115967d7886678be90de075f85))
(br 135
(pk 8 25 0x86ce432b6ec7db9a27cb5556c16656f9ec86ce2d72fc4f21e31221386ccbff9fce31ce6338183233f8c6dc6784c6456e707017161c0a2d7b4e24b4519bb3982a1b29a1c44da0402c44dfeec5f4931613cbc51d9c02454f7f90e0ecf3dfec2be32dd9e59c0e87b71cdc05993d31033f51496069784f97c7e9b369c5fa0a4e079105e4eabaf01a38a5bd9606939917bb22a994e0374ca95361e93bf499a9131ff1ff32fd25857990a13ad637cdf871032d678c3c032f2587c09d59e66e050187e85b28a53fc5363377f94f5f0bc57c5e1fb21cc5f69d1c2f4f85f14a710d626daf17dc5365cffca3a9e4c98813dc307b5e037ebf66206e5e143d457effa6c04629922539c46c6709219cb1be869ed068d2c86e22d6cae2f24bf6368707ef)
(br 123
(pk 9 27 0xc59888c5449c289f24b8b857d37f0771263948a4b7f9c5257e9c21ed329b2e45ebc08e9c5c08e436019e589e80bcca2748dbde0364a8653889971dc07c3f21f3f8176203e2f36439278ff65dfa871b1b43db7127f8570f69c52c4a53d951203d21e9a665063902fa14f8aff56f22fe9fef6451b38933473ff54ffdb18b0599784e13b0643dffb2c560b0b9e8530662b56183b23a45789271f5950e7b4321cde0dccfd5061bc083c1c8b9de02e2eb5b6c9dc4a96f0d95aa78dbde5894cb97de73653fd5c77d1f4084f139eda4eb3521a9bf7f9be37bf62d493cdb788aea701d16af4d87393aef928f12797135bdbf3fff43e6dd36503272d2be158afde36f79da0cf607448774f803dfe32aff641fe82b3b0f0cb6f8efbeb787683bc4ca379edde278706fa88a6ff790d06cde4bd507a4ef16ad44b4dfecb9e169fb3f70c771596ca71687c88d0cbf6379c8775f21da15c90d79317ec1efd7f2f)
(br 115
(pk 9 31 0xa02d95f013c2d92d6ac6d5f7f02de25329e0a94e0f13e27d4d657894f37b39feabcbf4d8b347d20a47da459a54e55aeb4c66e5aca7afa6c0a965f93e0a8731bca61b9900d2cabb69beb919b974a7af86cef59391bc2e6d69ff0297f3c09e5f4d9fc2974157113e3914f6a6d7729eb90397e672f976280b65a58805eced8733ccfb244027854586de3b4cb5bfc0d0d7b4dbbb029bc7f694cab48d9077673c05f69fdbb873e2da7253cda3951d9ebfdb02a0b94c09472fbc67f3b85999aed33a6ce2124bfb41ed27b29efebc40e568ac2813c2b6af11d82a66e052978c7d5f7f98ae8530c8174cab2f038149764b98f62b86db314d96b495a5fe7f5c583efd5f2aeb371d5a732398149f290dc3c5feba359fadba6729e2e3ab796b494fe9b3e81ce2d21e02e1ac930c294ab5cb9ee8e03f681ef3842b2fae607f885eda07055beb93255db97124edcf14452f28e0a5309edd98bf9dc3f4bc2deb27d019fa561cdb63f993e2ccb493253da622c874796f709efc29f0ccdc9193b054295ffe4c8570c3cbbe4f2a39bebc4762d3bd2c77ffed21bc086f87739ff14ff7b222b8e11f39f17)
(br 111
(pk 8 25 0x1be02a90d8f45a5d21ad20b33b9cfac59ec7b993c70c5646b1914ba8ac8682b9705b68b4228bf38aee3407773c7f1b7c0b6702f49657728f6ea2b72e8d5ddaa8a067499d0cba652bbea2b7c5e3aad866a75e5cebaa86673df785617730a4f67d0db190f49cce158686ed306ae9764bf0f91757979cfb6919077cb7739d6fcca0d0bc6c2202a4ef0c8e7cb3232e2e53b5b2b87f8bd90da643e14cb01b9cfa9921a1b62cb28ba1938ae0b290dd2dfb5b3bc321b21b141e89e2f034ba62d14b3e3e322bcd9974995de9195797e020f1eae6e10db19ce60dd9cec2f0ecdc5f788b9705949e3ca7b8b997499cf1e0e1c55c5c470b5c42d2f0fb4d36af2fdad8437f0ca6d121f17b4d9602337454ced22e2f92819d2753bc6ece69270cfcdcee651bed545da6769e75f)
(br 107
(pk 8 25 0xdf78e7fe87c13ed8915c4f2ac2bdcfe9dabca75f7fd91dc5d1cc0e64e898a039f7c54f9fa365f8089f1177f99d2ccb3365e50cf43bbfc3645cf588d6ca61cd17709dc3786fb98540bb936a78f7b6fcbe45c5a2fda973635d8b5db6489cf1fde436a32b512ec9aa6b3d9e8dbde3d4f979fa2d61f36cc9ed5ef894ead27c3de1b28a6729e721258b1759abf4155f645ef16b6890f9659fb629c6c8959625f80912cb297e5331338e4be65d0de3925fa53d121b6b627273d2778571b8acb78e0b29ccb80b48ae72ad5e227dfd321e076f316e6cf3bc6dbb0befb3f80fda193ce901e5e720becafb33e52c9472f43064bf695f7d)
(pk 9 29 0x22f0a1f694f3380c7a1eb88de7f8f9141a45861bec9657c9602ddbc773562ccf9bf5c84edafa22dcd56520a817b9229bd64fe4cb6a5abcb9e52e5f45cf4c09a6b9acdc279bf26dc4dabe9206b43d309e068594924fdf94f1a60a838fb66496af3f8d6ae2493e22ea4e6f881aaf15a8c98bc73eb695e19378153f835dd84b7f4c82b64a32e25111bc1e5733e8e3e02c7732626fbc90ed4455e28ce9bf81929ed33f8ec449c965d70a9c281bca6393db98fe4fb551429cdc0d658d8473fabc9c4f98b3d0db76f23b249481a5e2a645c53d92cff253543992cac0a1b3f8de51d5c86b2ff42701a4a1e80d0f0c86ee45cb16438161b8b7391915d56fd0f593e2b104b929bc0d311730c9170f29ec13bf310ae1c3717684b830ac2c7cdc5b85cdc0794af05af89cca7ddc37cad7227f686cfd2940b477f89f3d1b52d6b3d87b5e496d43f64452593abde73cbc8b85ea69b22d642f03fc98f8d9e55913ff29e55cbe23e9)))))))
(br 104
(br 122
(pk 4 11 0x39c9a8160e16de99c7ad4ae4ab5d5de7f)
(br 161
(pk 7 22 0x324075e4943c03dba3b753fb0d78d16f7c45193e2b0f88ba5b5376b543c6a6850ee7379149f46adba1e27b1bc151760ac82db76a515ad516f0f85c2f57828fb5589c5adfc56dbbde312bb4a2e273899cfe0f159ec078f92f5927cce8703b974dc3e8b7be23b5ade9e383)
(pk 9 25 0x1b40b171c4bc2b0f0108bfec14f1e93da25a51f6e6f6a69178295949ce494d4e7271489d0f77310b02baa2e0275052b079ec9a81bc8f18a3f279672d5ec44a1a9a81fcdc059200c8d61d7ad2b051a151d8acc4a43713968fe0f12d19b99cbe271c8deef56c18e6d5e593143ddea2cb5a38cefe17a27e226e56724b40f1b52f7c8b477b755edb1c61e338cee4fec5627738b47c6706fe4f6522d32c4e8969c5c0fd4aaf6d6dad6178b62dedb867fdabe0cd334de57a877381a890fbb9fb5f89ccce045acf6017bed40bf964937124acfda9192f29a97e027ee0c0fdbf53f6830dd7700d255e5f9a63ec09ce83438e4b453fe16138bc7d80364f92903eee27d6a2f1cfec8bce5f97a4dcacfdc1abdb6035aa617ff6f23bcbca6e5c06fd8a45ed35586ca7b49a8a30e623de97ac9e5ac9f8b9fa5fd4a45c8d451a8e5e5a16aeff10f29b88e5fb745f0a13c189b80706f2bdaf3cb6937ff0be19fbc2abcc47c5fbd3fdce957951cb5da8392f26a4dc15322fd797b1779ca9f116b64edd9)))
(br 88
(br 192
(pk 8 30 0xfb17248bd125fa297c772d67f9371dc471e9a976c1bb95dc37978d4adbdebefe14c5d127fa6e5f8291679321ebfbd8472d5fda40e5922e4b529371ee516afd88e52e70397e1e33211d7d9e4dc46f42f36ee7b5056a5751ea2ee4ae5c60cdcbcb40a6b67a53114db92d4a5f3145ebc5ae2e0b14c40e53caec35362d62fa653bf42dbd26e17a7c3736f53f5fd1205ddcaf490f5472b81c9bb3b487b645ec5c88ffb659126d57c9c1fd37168a55e88e8a5e1e7f814990b2d3f85a9b97a4ddc67eebda94bf047fd0f152c48a637cb513143bafb6d35)
(br 224
(pk 7 21 0x3cb6b55b43b7628c966f9c679ef0581c147ce0b05dbb2d3abd89be7ad659296ed73057a8ed5fe25916ab454c85a471be459e11f2ea59179befe2297da83601c2cb59e26fe56ad4bb128078bb9c9ab52bcae96af5188ff89bb928b8365e5d0381b070588e4dcb48bc7eef139ee516549c97bd533cbe77eadc8f882a2f0eebe0b596d9653736b22b581fea30522dfffb)
(br 216
(pk 8 33 0xfe491f62dfdb2a965c5ab78730b8bb3b6cb3da1c476dfb49370f8d95f169eeee4f86d721ded43eccb9887326ab2adf5e6d9370a8df169925e2f99bbc9b637d2c8ad6439ebfc7f24917da2211f6e96aabaf17d171f603a4b925597abcb41b1cc9a8df5ab6eaadff322d6dbbe453bb164b4a6ef7f99db74923fc8f94dcaf4e3c5ca16896990519796e52662e0ddc8c9fd965759e790bda9595fda6a0aee4bbe4a5efdb3d5e22f29933b76f169b8da5db22d1dd129b26a4c8df4b7f655157c239e6ca2a645ab5fdbd2f41262e620a86cb997f78fb7240e4dcbe71bfb28b4b29a893fe16eece73dd5)
(pk 9 29 0x7ab59351c92bf6b135ff45c77e5f13c9783c1e23ec2c9f77864f9e73296b439ea3ef690fbdd88b4b6a072936e94cba5fb48bcbf7703cbf6ecbe648bd5e23b2a5b143ced6caab7c40723729685a5f15d4bf3c9e97dff9e6e4f63996bb57572d4a3b99c0e0b0de2971645e7757922913ce92fc575f3fab7ad7fb15e076dd2d19247329167bbdfe6716b17da9df72193de2f11fda589f079497e5f7fbc82ca6dbaf8a6e2d765fa0ec5e0f8adba7ecc8a32294c16cb14a33e93eef8ab5fd0dc5ee7264effe0703d4aace31357b0161edd86e7b2fc172d22de23726d4b135b278dfaca94f56f7ed4655a0f2fc969b9fe1b93738c9627cf01e4738c5aab29e3b92c9b896456b03ca68bb6b3c776a53d97eb2ba0dac923c513b05de5f83cfead38cba2d26e4b039fef67a6d5fbd07a5eff45c1762519245dff6ce70929f7538cf62fb91e9ce5a29a6a5f65d5))))
(br 80
(pk 9 34 0x38dbb7ea2ef6b25f26acf576037f88e4b07a478aadbd79d4a78f920c8ec363926a7b0f10e64b15eca1c7a71b6b0193e072fdfebbae8459ecbf6d7e55a4ddfadb6917d1c16b1753526e8d62a1c6b0f453b93cae8efbe0d16f78eddaad80c0b1ebd8e43c5ad776713e137bd7b3cb5282b4a2e1e56a6a396484e2ff93f6c974963cbdb247b8b79067a7254e3bfce91ec3dfefe116adb90382c7aab138e49aa2a8e71b3c623264b6d6bf20f1037113545c5f17b3ef51a9372580cfe38f6cbf1fffc047b9409fefb9064c4061e27651ca1f542ff88877f12c6d9e62491fffc4726aca391f3923ec490df9cd2f91460dcec0be5c4d432b96dcfa22fcee4ae83e0e55eec45e72bb6b8476b9056940edba918d910e0ee7392f43d5ad95ec0b3eb4a62bd0f79c3dcb0f815925f0e5e57afd13564a8e1f166e636419bdea6e06ec90c87abd45fe2b90e5175d458bd4d472cab92139e9ce470f4089aafc01f1925bb55c5cb2ba9f2d)
(br 72
(br 192
(pk 8 26 0x1fc1fc72f689eb4701a1c037bf7c40328d9506cf33ef403454184a4559af265e38d47fbb99f56c0f1cac9fd772383bb6bda5972e3b227579c4376d6a394988fb2fc6f453bd7d0e3b8befe1b7f8e5a4441e27c144e7ebf97da85b86fbdb68acf739e89b8f76451a1db51760b76697f60d9e994df26a5f07937e7189beb7e3db76cadac064dc7a3c4b23d0a8f67237c7a6f076f644c343752b92d)
(pk 9 27 0x1b8b5946338a575fb1f6af43aee4d7c6d53889b9d87a27e767b285d0f1e84703d32ba440f4a95c3c9ab5b29b4c144ed28945fc61743c143c48b9eed607afc65f8cbc227c6b5af84735838b17bea323fe39c3d5e1b69bfc239f64d5120a3ec5c1ef8cbc4d4d64cd6854f162d6ba2f8326e3c67a272b8462e2f046676b22f9e4585e9b81ea6295f7ebfe8e71f21bc0ffd9c89b8bce202272fb284dfca1cf5176d6017d7c4a40f7392d5e272f8f5bb725f15d36be5d1a9b4edaa02df60d9e8fb708eca60c5b90637fb0de725a41899016d8f62eb29281e5e113dbfd7acb1eac9740c46aa50637cbc52f63d81dc82f0f4dfbc5dcf3bc9b9dfc917ac88f5e0522fa60a8a7fe5f80814bd65350086dfe724bc5ba6a3d38e1c3ddc82972ff26ee76d6f88bfbc7d9352716b5e9357ec472e8894e9920e2e59db6ecbf21c0968f6e48f7deb2e7419ca7c05533bca65e8a5ad5e5f8a61e694f44977f39ce892fca5fe0a3ef28dae2b289d742bcb62a2c3dd21e912f8b5d9b5))
(pk 9 35 0xb5656a5725fb65b6edda350399dd40c7a32d190129a1e0c5ac3cb5a3b3cff139fc8b7daba96aaecff9472cf7edecb50076a4757a7c3ddab8cfd36b59047fd2f46affb514b8ccf13de93244044ad79373927f0f06cf4eacae49c87217d338682edbbc926e37844fb5c98a2efd96f8c7b1ec29e1a0cbf49b9680bfb066cb5281651c51fec8ae65e88b39fc7e85878f7de37f8c76cf08ef1f54d413a8c160d4b0df9e76b0643c5f132a7c76b6b44ad6075d26e3145cf452a6d25f8bdfa45ef5fe0236b1eb692ae5c9d47e51a81c5e537129beff6e2c048e57976ee2b7f70e2e91720d95768efd1776af438ecb2fc04a381c7d80f0e7a4ceec5d5257652a656864f29b968bd5d29b76298d94e439e8a59c725f80b3ddeff4f84d60cdf1350b02e6b20e35393771f62960b4a0bb4a2f0ed4a26a0e2e9c8a7bc4ddbb1cab40e7928d1aa1cf483c37e147f251b393e1e0e5e5176ed6b0bef4bf36afbfccb1a8f6d414d172d83315e9351cbbcce77dab3dfe3e39279d4a5e97c18b5fb5adc83d6a526a1c71f65f82c7394520ec37eef5dc05fb5c83c8f8ce23b8ad5))))))
(br 192
(pk 9 25 0x2b86ce73794c4cd93d14e29652adac1bd351e81c4d76ebf2c82cc59678ca78394f497cc9e3b1155b653255661b1a80c0b8d27d0ce34dc395926a4dd06ab36bc9ffa06c6f26fe33161bf4c9efc8701f4dbe65ed6dba1e54ca9372f8de13c7a6959ca63a2b912a6d1dd8ccae949b89bfedc96de1dc0845f28df252206f92a6097672988de4dd176e3ec0730aade83166ec9e8bb6de1b73ac93f630126e9a9657e65055f1549a882da7626a1551db7ac907951f6225314c08769b858de0ee16df904aa53ae416396098acb9ccba50ed3734a45dc955458ca4e1b530e76e6942e0a871f67b5e14c0a4ada4a86c167e94c28a394cbe284aed09ea3b4ae4e980fb713513557859f6298ed372c626fb4a6df07d9a2775e3710fcc57aa38eed33da6a0a1b92adabe1c9a6379522e3129a6a0a44bf0f)
(pk 9 24 0x3dad57851c529ad4fce71b837a351cda1e7b0fb312b97ed287593d64882528a6419f61600d6b6f2088e26b5edbd59067636ed798b2a5f9549ab482d7ab5ca178fb2babda332beb37416ca8a54e397fe44e09c64a6aab11cc496cab6e2944d52ecbc1eb2712fd74830f4649351daec56da2cfd2595c1e2e2cae05b703d4d47193a4dba301d7e1127f2ad895b6458834fd790687b2712bdeee60ee5739395057edceba139f8db7af6bc05aabe5684ee3178165d8a05a902cec52c915194a07b4f91772956f6724ddd91cf655d956968d171a0eeba871cab444cb9565996530f03f49c27a2df838823d2f9f62eafc294d436bbb2ad2d0b6bf623ae76cafd182f296531e739c2c0ecb68c4d416e73ec4ff2eb90203b9d95a3690797c6e342ba5f0526e3b6881da32bb493527233921bebc53e71f6576d85edb642f1eb92415931d27ee643ba6a7ec9ab4afda317e3929873b5aa3d026d5f13c3))))),
(br 132
(br 131
(br 118
(pk 8 24 0x1aa578d2ceb3fe3a0ea968cbe33877bc2326354740804f4370d8a71f131b1255d9500f995437d782a34fe29c5da32fc260364be448c28af30232c6d8b4645ebc964a9de7a578dc37d98717c7b960c694a51ac1a35de7f2fcbeff15829de0a8bbff553532c5659835d04f2fb4a1ccaf4a83604031aa2e651d2ea64af71357f42b8a228d9e836c20e6247992044dcb80c424f92a012329235ec1403a3259aabe8d47a5d6528d69a52c8fa2954bf6d4d836ef2cffe92f9a64a8b88ac6643d8907c7a0e00d9f334a9a869b3e75a0a0d94e4cafd1965043b9e68c3a52ef11a6da5109657cfe798a7144231b6e64b461dff37cce4941846ba458a64d56c115f9)
(br 122
(pk 3 5 0x23f2f99bfc040d)
(br 121
(pk 7 35 0xb25f3eab482834dc147926ebeffab1371b3899d5ec165b2be64f8ac3ef888c62536d37c360ad188c193fc4683b29f8849f0f8efa8f2be2360abe2a34b2410d2a55b7af904a76d0651bd4989b8e8f517027d7c8acba8bab4f31446d199c373c9e827e446b9a0ccecbb27f92ad18f45b419748b11a2946393e6b226cb1588d7c9f0fa37be77a5a3530b6c7d029d)
(br 84
(pk 5 26 0x33c4ce4f7b2a0cf62b2ba18195f1debebad199cbf4688c9f1e984a2db60b4a02b25221)
(br 91
(pk 7 33 0x1a62e1d4d92a89ef898a69b86fc88489da5722fa314c7bfe6dc4c364dcfa577fed6147de5fac94a34c24b19513b75945d061d77c4c17437b36e8f22eca141a7cc5c768d374365578a788f4bf45d67c828859683ea652ec6a45d356d9de053a23)
(br 197
(pk 6 30 0x11299164f9851a1f2b8e4d456413efcc586eda4968db613d2313d41f250de396fc190105029d5f484260a8929010759)
(pk 9 34 0x95013de54473ff493779a6d15120a5f97c0edb45cd2812cf8c8492260178b97eaf5965284f5e6d09fcdf26fe4d2ed63bcdbb87c9441c078d305c28d59621694193180f56dd856927b68477d4f24670b6b3cb4a42af23d673c086cb6c515f5789995cf24973f3b70cfcbb75bf12dfcdf36b01c87aaa85b21ac168dcdde3832d0b2d3a7d18da53a958dc65cf039ec1bbab4be54815b4b94929d7c46b46aebb745056d11a355e8b89ae87a4786e67c32ec38aa67c5db626d32bb468903bc72f9745f17f850c1967a351ef565a74eb0e34a64f5d4443e6128b6f29e35cde661469059ffe7978cc946b6d0c7a2b4389833de03c91e67259eca5f80ed6ff23fa9c95d3d88d0d6474194ac4c7d5b87bd76e871754b4a1b8fad295e7a5d1d8b75fe48299e3a694863a3b2fc154fcb4629b20223ef879c4b4a1b81a075e8ac424146b2b3c3ebe70bc74da356599715a99888d0c142bdac5f45c8b119896eca7126e2137ddf46b04960af1c377b2fcddd934aa5b629029a8075d27c3e234692cc2db017567b465f9b59e83a4252cb435983)))))))
(br 123
(br 146
(br 124
(pk 7 33 0x4ec7312f8bd8f22c371db5b0d81fc9e6160378c9f158a3654686927e43e3d27d956da7456af78c51a980e57979e456bed0bcdb6536d0ece61817f93d4692a55692f98fbb68c4d5a3693131c085b0f7cb2ad180dc8be62023186fa32418fa527e76f329778682138b9d282c5b1593012226a2f871e7e5735a131d)
(br 122
(pk 5 15 0x1258ef1a7e4d536db2f95cc5a31e8bd947207)
(br 167
(pk 6 31 0x43336853f6949aa1d368951fc88e0722e79a5f187a5b25917fc059522a98db0d45b785b159309a2cf2797f654e8e451b3c2c0b1f2bde60c1cf96f9a505a7c271a7903)
(br 170
(pk 2 2 0x26a2639)
(br 155
(pk 6 19 0x7f2fa2a9e99dca7b2c7f5f31f127765b763797d12cc365718fa40e0af9863a274a390381f96f0c7f9b1fd17e4f34fb2adb)
(br 113
(pk 5 18 0xda6b576e6e5f2dc2767333e973ad17e27cc2622eac902ebcaeca3d3fc7b0c8b)
(br 159
(pk 5 17 0x222b32c757aca8d27c3ef1d0c0e2763d5e458ed06ad)
(pk 9 29 0x377c985dc875e377ab451b1e3b6d6cf2733ebcfe6484f0e01d7cac076701d5d94059318f9e4b45654c8a303f11578bfe33c68d32572ae2f95b6d065b0660ec755ab5a133a28c6516d94db55f0c04fe32dae51a2b63ba95cf477c3615ed628ccca7b27b6abccbb29c556864e5f63dfaea3278d9f7bc676497c9c318eea8c273b658c7662ff8c1bd0837b49bf9b09f1e45533fcc7af02cbe66af31c5feadbd970542fe9627ccae578a331fbfc0fc6764a645194e294edaa382ad32b9e836a222977ff63d5e9e20959e3d277e80cfff1ba9c593c1bf30548bb48b12ca57223fcccaabe4505a494c44369b6d7e9455edacaefe1b7b249cbe63bc61b2b88a287ff33382caa57d2a6cf3535dc1509ed14679c49455e66ca3d4a9128bf209c36b77c9b24a60962a3f03f78c0e515592dfe65763c896628c146eab9a5bca67d6953223bf4ac4d5eab2546bff08e52ff919e55262b33a0c360777c67b5a354e8a36db28f5162981cff3d861f468568619c37f6b6ca86d3a8d0889b6cdf4fd564af506c7c875edd82cf39e13f33c9e7fc0e8665c74cf832bcf47fcac70c7f29d1467d115799c3a578f81e9))))))))
(br 155
(pk 7 34 0x4322e01c4effcf6ec6f18caed10d9051395431bfa4a7e65d5ab5496ab1792a6958e8d5941970955b795c44ba83ca8bfdf34d4d367fe9334490e2e2f1cad496d568c53251a4f8b56309f6c3e32c881)
(br 156
(pk 8 24 0x7981aa543a55810d8899cb181fb19325595357cc5b2bd7c5658ed45a13f2450af51379a28a330a24956a81d5ef2d1a7e440397499ef2af02b0d95b5ba9a52cefd525768047781b1ab8061c7926f32587d952b80977be753cfbeb19a3cf2aebdaa1d6265791c925c20777dde57699e83a13b95a8e42bf23102861be04961f31b18b4bcb18993e4a90e2b44130bf5309a675e6af7f)
(br 121
(pk 8 26 0x7918d7cca8fb698bffbe274f6da1656b196307ffc452c06bfeb19bc837fc53fe3504fdf16a7e7d254f71a07d2cce7d324f6ca93eb188b33ac5cff77c449546aae0afcba92ab187cccf40b09c51d0be95134fc1cb18b64b2547a1b6d7fa646f146b522d062d0ea2ed8ff0b77d847d2f8fac43ad2bc67b1681d12049d418df5e2c6cc560fff9de9fb0b975789963023dd6f2544abbe022d30fe8df458ba47946308e9dff28a5e77c4a83a35579840746d1)
(br 161
(pk 9 35 0xcff2ef938c9fa5708acce5504fdf58d93c78d79b73fc81fa64649114636c3146220e6dd31a7b749465feb1904c929d3207ed3468a3116915b1cff0a95e9f8a32ec696219e5fac9e4ee146b2cc53f8a2228ed44f88f56a9148a476caf67b4c8262531cb080ed2ca617f8a3698f84fac62233a9d9847c5827f3b4c258c7cb35ca8a796f29ab862384fa5bbe6bc768319f78b6c3444df8a4587cc2db4693e16fa8ce9946b6c9fb19df62ceb1ab5413b1d967d0c98be4aaef997cf07d8a8653655dff3bb33c2c051b381ff943f03596ca2da34a69fb2ad305c546a61b58b8c57462da574e8de5d69a54cf06ec604d292ada28d788de621c85905a6fd4c975b657469170222dd80dc24b2d12a04e173760febda564f61ad312ac5b628acafff1ac39a65faefbaa8e0099f5f250e59706f9779033a16ab29fa1f6515985ec5b255956df96fc0fdb58c56ed2e582c10db1e78190c1c43074e93e990db6b4ad08324b019697415f928caf790dd32622d8acfa79d292dd56301986d4bc2e636dda7f5e1cd4772efd6d34a965d388083714015cf3f2a17f9254ce49d1)
(pk 9 36 0x13997c53d213b49142ffc366f851ae8bc86cc2f4a80bf782d9e872bb4b766757b6b11299e7a5708746f4ca49e31c272bbef2e98e6f8d609e1e97fc77b1cdf6557856baddaf85af4cc48b63cbbb58e4ad45f3cefdbe28871766458921a544a8538714bf2a45d19c23857c37cf0daac399fda3254c96dfab78176990febf0c2559f952f2a9e64538e68c952fa2e6f65ea01cb4abd0dd1c2e37a2495efb3f2ad1b491622679f62933f5d45f0db470c8a878b8bc9f93b18454abcf68cf0f9108a592a96fff3cfc59d5ffa3096cd1665af12a4cb191ba76c6916b69151c8b6897d0e3ba345e8a5cec60475da0ec68b4da0456d1b4449b1e3cfd1797ccf8a03171b5914397d170b4e7c71ec0584d111d503b630165c33972779bcb3c2d1fa1daadac868e43e7d0ac8a1fa0c0fc23360a8d549791cb297abe651d3ee922eae309e70c9f0571e691a42bffb4695faf6de4334a1fb1f2c43616d6defd25b550e394d86de68b2bdfece8905f63e918649e3fd9aa649f33a1db4455e9b6a92c950d8e59845c2c44b76c2ee5b9536e1116ab3dd48bbdb44ae87026a9332998b611c9cfee6e2b62b0dd0fc86b2db7bc91e5e4579abccc4d1722ce8debb9507))))))
(br 155
(br 122
(pk 6 30 0x45c44aaabb23b6ed96e14eb6f146574d88cc45e5f92c04be15e5482533fab5d4ceff31ccf7b)
(br 136
(br 170
(pk 8 31 0x19fa6c94f4537c474d95c414ce91f035a6238fa2d7676ce21529654f2a9531e539bf14fcca79a5984714f1e6cf1e74ae1190e6778da61baca2658ece6f69b11e5a2e947d6950fcd46958e86b1af97e7222d8cbc6727ef6ef11a2f090d247d6d97e8aa4696707d242c7d29dac7719c952958c93a208c0fd8f6882ce582629d6d65f95ccc868edc23b94a1968a950d9532aa711bab9b9a544a9b17a2877592fccc46c61791c22e1b6d9565694446e1c8590e2e658193279b7d0d6373745d9cb3c236f70912a29f7e50b38b76b17ea4daf3ccfd107)
(br 118
(pk 1 0 0xef)
(br 177
(pk 5 22 0x69af83b2a4e623988ade4a59e9d2088a5bcba66dd9df992531db6b)
(pk 9 35 0x9fb666ca0b64665e221f6cb2bb62265f5324ae533331a1c4e435cd45e2cc383bcc5f17f4af67217e7865f5d28281c4ac1b2b3d6a2b0d873a57d9d50d0dc47c85d2850d7ca60adb69208ee75cf11c100e72163db2f76195d344b3d7dbb2b82876a60ab6f2082c44390aceabfa6226545bb63b298b62367b761c8592de1439f364c45f179923b299993872caf98efc207dfccc473127ce22fa58897407f36799e5eb5b182e8c672be2f47ed2b490d6ecaab70aa2b6d8bc47708388b2ad451975956ede5243caf94e414d9fda55dbc73317b8427832d6d0e434592f1757c16d2838cc29c8beae3deec760fc83332b96e8d4ba2b5a83fb6c78a326e5503f2559565695496332bd42ac95db12b6a6a33d9ca1996ccb183d97350bf3d37ef24929ef3ef18eca90fcccb0ba720e9501d99d53705312967905dedbc46746781d9b6f4691288ebd63d65fa32d07632255963d7a239c4b7f333cbcba28d95958b8cab3d950c160e4ddc2624b3f92a45c0e5d66392920ab76b0438bb0897a9558ccb8644af09be0aafb0e381c061bb28320ed92d14c711c566d63e929ede4ae3b949890d9974db0b67))))
(pk 9 47 0x17c1f45d36f28a4a99a74ab0c4506e12cf993ebd3fa2edcd4a72096e8929e9b14fc787cae272fc0e8346a799e7968a4f97ecc23aca356511b3a6e45955a411bcd8e1fca89b895f30cf316a590f6d1a2cb6da54694cb2465aea04665e1d7ce5574318bcba14e42fc32b77c26fa52d8ff3a9587d1a9b46a8325828bd0c1d3a7d6d80e076b18e11dac9664807f2834dc06894e9fe222d919f45edb014687c9fcf137b597e020385904a6db6ecc745cbe7701cbe7b43655fea4111a4ce65d937fbfe67133327c9965e655ec5be792cefc519b3d65950f8324b254bf0a8d53a3affa6ed280e05b7b700845c47eb47f32998a744ee13f97e2f2597c8bff818ffd12572989d3a5f9164f1dc8b17bf4bf82f88d67134e79e62a0c02ce8d2a818ffd170516c77296f97efd25a197d0e8bb66d918e5dfb19fb6a2548ad2f901d1)))
(br 159
(br 111
(pk 8 23 0x26db5bbf4323d82d568e931969735ce639527b5b4382a16ec650ddfb1dcdc515787244d28a2aa695dfd92c9dff99657e87178aa7f260fc86398a579a6c8bc4d15b5be8aed7c4c5f3a1c6bd368a87018b9e4c73ce8ae59c4bb18ce39035123b924144c01d21b63b682673d4261a9aa616d5793765437f1148ff93a5e11ccf650e7443ba5aa1cc18de6726f64d2c384abcec9d57c4c776de5b93717f906da539ebe6ca02e6e1d37c9fb22ab1c14c20da9e2f1ddfe6a93438c78b789a2dae2e277fde626af4c91602c7bc6c137d0e43c5ccf63cb)
(pk 8 35 0x3a8e5325ff2138a57e546a8d0de095d297ec904e45b15a64e28a45262f512d52cd2ce91a2ef73d6c633c18c733e88c745dfe0ab96134563798a3020177dfab2611465f6568b6a90e45551cf014bfe66156a1ccfa59f95595e396e4f9449207ef241111345559fc95709ecfab19085cd9d2a6cbe36f67234693e1f5dca514bf17884b701694eb3d3700fd94df4697ee6a72628a9d1789809683963ea9b563051dc9b885a62d67b5421530ceaffdac09babe21f108bc728d798525bfc495df57c56587d064bcf3899ea2275440d8c4798e79cf07e6db241e52dc5628e9445cfe4a97e026fbfd3ba4422378ed289ed63c937f80aeeb2831dc6d7a76a2e622b23de38842e6d6ca0a5a56ac661d1144b2c767ea817e5aca0ce5373be6718f5b91d))
(br 163
(br 111
(br 125
(pk 7 26 0x1fa435591fe5327a0ad1e0a554d8558693e1f46c51085667ea7f09fcc87770e867fa8a4405e52d19846efaa756a88d1a7f46bb79aa6a859307aef27690e99d0e7f7fed98418e19844de622bb9d4859e23025d)
(pk 9 32 0x1630847cb9db88c9f7f81f96329cf6143e555ef7bcdfe3d059fa4e4788f716d6543378c2ab7ac96c309f278d4db816c60b227536ec7324ec38145eff2fae46f1143a64a336f94216d1eb48882d0ecad13db0abc798f744c20b27c44a43a874da0ccf3c4358cba43f99a5632e954290e6f11fd4db2a0fc9633f89d822d43930f363199b8f5e9b79c39b7bcce07e4385c311a35688c73382d63d218e422370949be6705b6f6d11c3ebd43b46341ee882c3a6f8c666831599c92abca823c42d2cbb1aeecf03f6561bccdf05b6f46ad1c1132c7b61ea343adbb2d3f5781fb6cb4c21682c8f6daf446212850e8d6de617f95ecae89be67ca13b6cbe8737db5b7bccce0b309467f2eae446280ebc70b592737d3f4357660c19499c8b6dcccd1ef1572877d1ec8d628cc286c10ea75945a34be365551a0aa64acaed942bf377f502e1c668d30af58f7f9eea8b18ae8f11ca7114d89d5b2ad25ba352af6e75bb8b5a22328486f60fb1e22ca87b2650b46823cc7ab86518c7cf6a81))
(br 99
(br 121
(pk 8 28 0xba74c965a4af32abbfd4927113a645b47e8ac11181717ecaee5731799066085cd3bbbaac8149f7c02760bb1982c595ef6059780d4fe928165fd44404422d88d155e57609ed844ef54f16d1396e493162341b0514740fda23d83a565b98b6a0c614908ab89c46c6a1605ed80ea9df2b95b06db0bf643e534e989df575dc5fd4f6b546a07e28cde05626926a30dd3efc51f7ceb642b5b84e0c3a77cbccab884cd65cd8b5a99f9)
(pk 9 36 0xca8f4ca9d4ac7a6fa294875e3edc3d713cf6a3446793c91e583aba6705a751a9e4ce8f31db613b3065a15931d5a0333e93d9b7593386eda27fd4d837cb3c95967cd9536c99b66d7a6acff8d1ec5b439d2748cf3ea3782feae2c136b1d34859081eed6cb6d5682d0cc733ccbbe056a83248b9b6c0ac2e870e9f46336e5e0c53a88e93df7c3d1b87ccb2f80da4ffaf0dd22bcf1e626d8f95ce27fcc85b27cf1b7d59cff8d1d7c9ec633f89c926746aac56cc63dfa67148759f34c9a5fcaa3059d651a0b5ccf66383214cb1f8602a1f68be6c6dbbe7a046d80c32bfbec34ba7f79c184e51c5b1f3fc8a3564f6660aaaccbea0a125d5993e2f468252256dead832e8b217cc86438a3596eb8492ea5d13ae60be47feda75362f6955211e44e6daa90925f102b1a671197cffc13faacb3df159164cff1737faad3f01bc7fa5510b844d5fe4476b6301bb4e79ec04df33ab506f375559098ec210b6cb75aa0d966730b692416667f13bbe23ca01389fe5508c9c23210158da715470515585e68fc0364275965499e6212c60595f1308ee8829d11346a2b23d5))
(pk 8 35 0x17899b1b1f4703f1db6edbc51b4f7cbaaf3240bb1261a0c28d30d9f93fd5bd36ca87f6b059e9fa4a58eee892dd063b56977c8ff67f977e28c1929d9503f6ddf105c53f61d1a11fbe2adcb8a2c68a433bf26716d5af881f9ec92c105e934c6a0cb715b2a28d724256a18ad3f6d78de39be7f46a1c92833382f6b1d449869b13b3c165b9747717f90fbfdb597395468b1f92143b89df43596d5682cb7ca3361012e59eefed9df79984cd5e8ad202f1b3c9f93b2ab4ba28db5a1d0667439d3bedab90f8bd5e2662d14c930a3594050db5b2a4609d1442ff6565f9d1132b227865a3ccceb2496099223419eee45a75270c373a277ca331668bacfd950d9e87d5)))
(br 111
(br 167
(pk 9 34 0xba2b0b1ab9501895786ecf2bb16fe38ade2d3a1c9327471c3996f41b4a9b2c89e6de4e3b985257f865564e446fd1dc15b51e2d9be1b8acca5ac657215ea8bbb59842c9692a4341fae5474d54d51c89c3a24dcf534d123b82ba9e9d4b25d07e3ddb9a51315f90ac4c7a478b62111c2daf662f807d2a5f63c97a6458083e7a0a1b75b27219521c84e6c9e71917ead3253d9872219c87ab70dc8faed3e1a55b9c86ddf8efe0c6559913a73a0b9adce5aa2bb2fe69c52bb9b13b6f2cba8af6e0dd784e7557ed6baae15e8f4537c562da74373addc15f5451466fb4a8778e86afdadaa3daefa20fc775ce587245d6f63d5e2d8ade44628d0ca2dbf7eb6b3cd291e667a06fd6e6ab7c361ccc95289c39eac14d8af3329e51ca9960b2db59979e3a592dc6e594dcd2ce863ce4feaf5b95f5d9ec566618d5edb941d4586de42c794376fa4754fd073a26f27fe336306355b24b053a2b6f18d628ce45b0b7061cc6b4a8a2b3aedcc22308fb30c2de79d6e6af12ab25f45f28708f15b27de4576583a23ae56f9370e48f43608b62b6dd66adadc27a1a6bf647aaf01254c20a8df5d0eb5b6096e8b72751e8dc37ee495454d9649ea8c5a7414be70f5691337cf763ef)
(br 179
(br 161
(pk 7 27 0x57bc60aa3833ffc34792d8f37c067b33c7c4467182cfde7b234684ed56d3d8895a247f8fb1e27d122c68a2829ca8889272d97a22bf2bb7f89cbf613fc72f332db09cceccf28a99255a205cb6d138b7af44863db60a75b72d3fd5f632bc53a741a82a6f99c144ed14497e1399b2e96f3917eb2674c8dcce7d57dac6c7)
(br 170
(pk 7 23 0x2d31cc6c1146228d798988d9e7b3055fa2677522536b5136b590d8322367ba99f398636880d2447a19ed64c79f9a3b706f54d10a25a661b452cad6429b02c991532ce33912f982d0b6dddecb4fde661146672214746bc99594799cca2f31afa8f79e338b591e22f30f137da522552abdec4c5a451098c47c183e8d30e899568afb1ce437d3bdf63)
(pk 9 35 0xc78b6952ca0cf6cf357444dfc9323c4a8b6ef3f88e541de9ba1a4c3a7b6af512adb22e783926ca92d37ef30e39528a31129ecb458e6109c4dfcb295daa8653c21ea1cafcfe0c84d8efd2a56548f3db321b442d0b6083e8659654d1639ec894aab7130b54415b58268a1a727998e662607e0b1b9a528f0d3a87edbcae03494fac121a0842ce4cc9c3918f9e230f6730c0b1b864055eb1fbcd10e7cbf84dd9486b6944e28a5adf02c46ef43d53c98eef059be03158b7d57c0a435525a71cd15123c5ada1d17d37055b599e46bc7b6943a7f77b3ccff25fa2abcdf68a748fdb87f4fdb5e6be1d11289be2f9378de51582afb186d7de510e912a75159cda54fc984ce5aa3cd3713b4a3911b1fe4f6caaf6d6891e6114686b1b390ac9f5e3019ec8f29d5e71158c61d78e6fb6b28982cfec1146ab33338892a2be74473f88b4ac13eb28c73285f908a3c86518f6b2cace67b899fb4ca3de7a5898162325744df39017e5e39be8d51a87b59676c3db4446af1460363b086387c8f51de42237937c96227bb1813ed7e4f24564c7433da6ed5ff)))
(br 99
(pk 8 26 0x9e3a9ca0f190de07e96f137753943e94268315b6e3f11e7a02a0cebb672ae02a6eff6db6d27996395f385ddc9b68680fa91ed2b2c4deee57bcd7c0a3a07e2329490e4393da1a5287d6c7993e1f23c3bd76e41ba906421d6d11c5b1593729ca26e26fe7e4418f9455ef311c4c9bb6db73c3708c3e6f99cafcf7989e89e6caabc39494ce1bae619ce72baabaad1a265f0e75b2376c08565f6d8f686b2c4e1b4386e83866597dfe864b12f4c5f0287b1813a39592cbe022498ca24a88bcc51b4437438bfd594c648d0d9faa32a632369b90ca27a4326ebe4684c6c7baa11d954b056d2a350e88c0fc721adb487a863ca5228d3c4b1998a3658343b3c376aa1ed8ae06f1)
(pk 8 22 0x8d7da5087a8a97c59abb734a870586cf0febffa12aa21b639970293767138ff6a89c376763d94cb8de135f36e9a3fbc45f33e6a63cbe65c4ec651f9256e05594ced50358f7999abcfe2714a23a59d60cca9e82d437fb69fc03fca33f5678cfb70d90ae44655afaa89c3a66b1ed809b609ba1506663f936dc928dfb3c6f6997c051feb6169d7c9a6db656aa4a1ccac765477edb396795e359fcce4794ae5e437a506ca2af27de6222b0da1c8c4ab2ac76abbf034ce13c03f77edb3d3ee3c235795eb58119b54d1d28025bbd82d37f4ccc8fd28aa473fbcceb0c23b6af391455edb438d9a5f247e86575d8a3ed9253d272f133ca8caa497543d2994ceb1ed948ac526770925aa0afef3b757))))
(br 99
(br 121
(pk 7 31 0xad1af19842e27316d26e0a3aad118aca78ad9449537fa88c04654ad8426b986e8d623ef81a47988ede3579743b6abdb442c70859be4a809d5840d5791e29b178d1fe946651b04ae28823ea4fc83a4212bd72c33614eb6f288974746afd60a7e4a975fe266fb2c4264a35b7b51860cff1336b07bf6303baa6a85c5)
(br 122
(pk 3 3 0x31118acdf)
(br 118
(pk 7 31 0x3483ec4f4afb25784fcf4ea3f63287653d21a1d69ad48c4366c63f3c3e3d29ed34985be0752dfeb292a38462171189ff153e6d7f2e804999e6395558b9876bd2a184f429632c79e5f4381f82d64fed298a887a4fac6cb11a3cff1322d6bc6fdf22b)
(br 117
(pk 6 24 0x1476a0316cc50ec829fcf6ca97dc22d97594968ab50195bbedac7b1d3be4d9eaf26e678f50dcdc5194f57924baeba510dbb9fe66af609c49b92a438a26cf70f9)
(pk 9 42 0x18f2091588c7495cabb27ecd89f7f9595421c643b6d4911ff133ebc7ba397310da9647a37188427b3a158c7fe34be1eb88cb211e97f04daff4b2c8842883b58648aff5f17f2b72a8d431ed26f84f7fa7547667132dfec4be2b2a8429f4dd8d95ea5d33cc56544324a2e13eab72d068d51aaf0503f267532f3caf3def862efbca1b2bfe265146aaf2332c8aff0f9991eab189e9255f6311bbe67884f68355933ac6a5bb2a04c216f287a519630b255a519ea20b2ba299bfc0ea359f6c666493bf18c8f25cb20b42ad2ab6b2bac909741d8fc9532dec23add1ab4a01f92a576528bfc9645954f686da83b950a2613db3d972c5101b1b6b059d4da55512dd24034856536ff87e1ba3690f3516349571256a3b05ac996b5b191f84e117d45fed2236d01654a31b5678423a889bbe86137b119be155e1743a42668a7f99d8db595da537c16b54789291d0651012e92a28d951ab4aca84fbdb4a3cdf73732a5511dd4925de1453d391fe267123c3a8356e7a3516c1595159456a0f841b34b2127cba5f679451ab2a27d40fc5182de41e3df32f2b4a61031ec0d11d37)))))
(pk 8 25 0x4cbc9e4425ddb9b7d52e49cc591ab760a282b15f56ded50bb916c519455a5d5791e2141cea1cd5ca2dcb45ddad0cf39e5cb2cb97f79d11e5965d146f89be4ddfa79e1369687c8f41174cfcb11ca6ea4799909952989b2dd537cd486807e3c83f2682534182c2b4a7241945b5e5df13b187ff22111599458f25abc4d56022377ec64ddaad10a24e796b2f1d5a2d579be0b393c93710e53be12a1713512c71421022316b440b11a0db5babbe2d8ad9f94d16108ebdaa28c9bed34442b193e9))))))))
(br 136
(br 155
(br 124
(br 107
(pk 9 28 0x178e6ecaa7917434b706a2941bbfb06aec3626e1e3580846b33ec5cc71f6d6da52548926b373714a541e62f306ee5af93718e31cee04026636770dc9ccaa0751d0fc0fc46312739b9f615d689f020f45bc365e43198bdfa4dd5a562da8ef24abcc041f5d8571dcbc2b144503b78cd17224189da51989d349506a7722c5c436bb2aa9906bf5922e01e2e6b19204bf6d643664d0163e2914057a0b159c64b59419eff4798dd1165a6e2a54a8c70f2ca9912c7a4a5faae90be2fd2a93caa5fb5b5764f9973567ac0241bea348d53e65d76b3c2038234de6a93c6b2ac6d0d172aa74ab13c7d89ba98bee2dbc9a776d6572900eae3b81006bb45c156de1b1129c53cd7e34bc5bf71e0a6aaf1d24f55d96397e831382cae523ba54073240fc04a53438e295f0e679a2c5222952b9547d5f816792353ebdb)
(pk 8 25 0x6f8beb30dd64df3539a85992225f25254a2f3d8ee1c97c4d80a6e8b347b5d0d873644dfcc63c469b80ed8721e14b8db61665f580d0f4a052b21a832484342b1b8e55da7436437d21c388da59a3c7d201f327c23b60fbc74a90eac22fd270e57e0642786566950d9d91990f64bc66570c5e8d4bf4e80da6dbcfadb118b7b583c0245f5839caba3ce2eb2eb830bd49b652160e36b3901fc8bd3a0356a352dc519927b0dc56232941f0879c3592551a9c604568303703e9312f8798f434f807e3c5eb3a5ab258efc5e7203e5576dacc975e8818d372553aca0f709be0e22dade4a4c72094d5a5d1467636e6bacbe010387db6f267a51115b2cf67d078a338cfb))
(br 118
(pk 8 27 0x34a5386f1cd294cef0d46496399c0ff4b0d63290f32a7d8674ddde3b942c34149c0e03f4a533247713b2bfa26f6452bf03f6b16e0f03ea517bac55ca41b4ab235b2ad28ba59de52ce1f7de2f14a4f85e894121ed63b95ba95b7e5476292305ac90fcce3038ce0b77b9ab5292eca5c59556f14aca5f27c5ea3b6f59056b4467181c7205b7c77a50a74bd64481c8be51de93256302695958f58d673cd2da8ab0f1397ecf592b)
(br 125
(pk 8 36 0x19c1a81a2329c9521c3a3f798c607ed3654aa0cb489646936d20a5579c39afd8b83886b8935be2e96c6b70837338edc2648d623a24feeb0bd1a957e8cfcc52895c34e22292a5ec78ed0f28a32dda49bf921bacaad3208ee890d85b6c45d4e04257ad15954d2262795f948151a6cfa4eef7091667d62b6446735953126cc409a6caae9178332b9462eb14ad311c5b2e97803c5c895414fa0bd217a6d954f126ef2cb0c48814d268d6ba65f983fb613a6b6fafa906159f6ca997791c82955c24113b1ed305b6d7f9e1982c661adc7ac0fb35d1c4057ed205ed85ea1cf10d4a815863199c0c0868295f39c5cce658769bcc1dce3b4ca28b5979c4477e93734ed85e9521859888b84a6ac73f9ad3a8baea950f0bd94df558897eadb5)
(br 114
(pk 9 32 0xa5a94ebab17a035acbe673991f25cd87dafd1a9d17a1ab78a5315918e98c452e926a197537564db4c82fedd97a160f10537797b156a7324b731cfaf27255a0df1468a326e7937508eb55974567f03238f639b57390cba1dc55c94ae5e2f9ccd26ea518e0fcdea2f74d361a8c72e94a1ac8e6a5030516abf640fd243530ee299ad24e5f90614c966ca61f6bf13acb9da97ac4d5f1dcbf5963ca69b89b629a63814a8ae6a531ebe7d3d97eb202648bc7d9c6690ed45285e9f03d3769d68d29d41d2acf791589514c286d9e992f8a65e5f886d9d33ab4a7502f4cac0aa463fd2194d9c23b8a68a49a0e038597431f58bace67897d48ea790c5b88e5e6386c6b21e98195322f6453c10ad0d345b29ea514d9f2c5287631070f760d647024d32da69bf338fb52270d7170d7bb3a856a5054d2993e1a999eea1dc9ce686c9be49aba0f05070ba9a0f639b14de48698e29b39d4472f3910d1788e33a98d7ce0d645b39cd3ab7da52541501339888efd0506e1e03cac2c0f5339d8e63c59bacb3ce74b3)
(br 88
(pk 0 0 0x0)
(br 113
(pk 9 28 0x5733ad5a64a9e465864a795d9c6712a7df38f333ce98cfe381a2dda7960b3dafa2eca6d2e719f2ac719cb3960694f4dab4aed34347d9d17a4aaf99b3c9c275f8f20cd9558641f59be41e9427e118fdb0a0c7640d4506333d9db4d88e57336944e6fbadc3de339d50633e5f9268641621b86907c26573e94ca8387196ebf2e24d6f9d50f567915b6de7996d3333ccc937f4d34b77a3f67bd9959e44ae73ea29988ee1020e1463bc28c77d2f8fa167158c7dad02bd81a0786d296bc26f8785ac9534b6bc22321aef2c66fce8ce19955a2343e704e952fa6ac81f9f5a556c3f20eac23b861ccf21e0c1cfd07e695ca6ab337583c1a8a5654059e869b7b0e728d2a038adad7a936b4e25b8cf3d94cac3f22eb2a78e64cd4334c1cb191c1eaa5e06bcf2c8097e8d5a53de545072208fcd94ae5f81bf1f60c6b0d68b4e81ce22f8f93e41b302e18cf3c4ac3a285b452f34b5630dfc1b3c83f320a194deccf6556910bfbccb3db9cb7e5096e31a682d5a4353a2a1f8ada3573514d658e6f81218a7026f8a3695b65f92a22e14511d9c430a2397c3d37)
(pk 9 28 0x75c18ec868324367bc9797aad37e5578e4933e0c83eaa4fdb25f90c71cf5f07853fbc086f3eff6cfadb2aaac7775a2414fbf2fcdec12ba7412910ed065fb0d04adb8a3be0db75a20d98d600c4582cde78bde3925f10dd82ab4e8fb065552ad458fcea7e9acf69d60aad355a3b95517841f010bd988936a622fcc1eeb2fcbe7d85e0fb533c2f312c93a2ad477de5f2ff290ca4536a02b2ce26db6ab33925f47d83035f165229f6b5509a6330a2765679fc06fd25b6d6444074883ea37c0805c46714472181876509c728f7fa41a90f6abcb8fc7b3341b488eca96220dfcbd5e3942458ef6c37de7b7c20e1d84ccd679629ad1423c5465d51f95d9e0e2ae076fb3d1a1cf6c572908b6902ad04ac35de4376c27eb34b3559b68a39827d91f65f9100d599a23abb0d93eeafd2fc764b3f83ccaae236a29e332b408a55596b962acbad9e5e658eb36d594cb077e8a5758c4bd9ef61ad0ccdd65facbab3cdfce1cbc37586e99dc2628b83d16068fbfe70b)))))))
(br 131
(br 118
(pk 8 24 0x4c9baca746b28bfe1c79d5946197e4390f4a1d0f36b0ea097c8702db93f34b673c1b26e0e19ea46fac75bc7294a80ee2594dd14821d5683ace38c33fc6726c39402697fdb767874567a137834371b2a0cae07ed18ad0d9cd27a112a3c16c9f17f9184dc55a188ea58a6a487fa295f36e1e4dc4a93707144abd671bf9061321fff8ea740f3d03f11e9224ab9ffa507b0cfb01a209f61d1302eb18e79060ad2bac6e070d29525ff91e07016793741898add764290a075915b63c9655ff9c4a2358f405bfde6dda5137b226ece255657af337ffc4ae544dc15c4ef86fd19c9be8cb31704d7f5a34d2a26be653d36ea0c56ad7ef5f9)
(br 114
(pk 8 28 0x7ba53eac9b7550e81cbf3fcd1557c37468be14b3d4a94a20fd29d0478ea374c6a4371192966945ff247007d29d37c375e2ea3795dbbab695844abcba984ae0743833af3c758dbc99e3a5f9fcbe5107b6f362741c894476d254a716cf6868df94ccecf6ec07e6e0403e782e5f4e99cbf0f94dfe4a985d4ff03d5829fc983709bfe4cbffebd43208253eb6f699350c1d8f0ee96dce23bf90f80eff3e97eacff576d3493735892c1d29850be4d7e254b580cdf25b6ebe24f87d97a3348790e73d968c6c0537)
(br 84
(pk 2 1 0x137ef)
(br 103
(pk 6 18 0x67f5df7d7c8f492ddb2c0175ed73f01e1c9be384dfcbf119e38983dd61bae18329ac9eccee7)
(br 104
(pk 6 24 0x78e33f27b694c4567a0f161684bef328b2af1cff1ee507809643d7bef1e3964f4ffa45f53cd2bf3cff8aa2ff8f9527fa532c18ff3615864ffef019bb700f50cc1e1c365267)
(br 96
(pk 6 20 0x8777b294c99b5817f92a6543a0c1c73ae40e4b7f94c6faccf3d27ef6656fc5c0ee13aed1f66d7a32b917eb06e7404f27a7b29c94f2bf01dfdbb2f99f64ba67)
(br 121
(pk 6 16 0x1c18ecfa9d2975192521952799705cce07e13c041eff139f81a41bdaaddef1c27d4bed1e9403cefbf9cdb89bd9308a36853a8bbfcbe02ea5b)
(br 94
(pk 7 25 0x5d1eb2b497e0f37cce4a81f239e4dcc26b284b98396b1b79e4a9753b945bb38a1055ab695cb0677f8e336f9de07b705f6d9494c3effcbb77f0bb9e67ed81d1ab460f01713cb6b065b406f8a3578e01c1a74791bcfacfdba6e18c1cc2021b9304e6594953f9f5a5ea00f78324ddeccaa883d5933949c40e227b012eeddd67e1747b9ecb0e1773cea05a120a7e6f83cce3649)
(br 98
(pk 6 26 0x67bc9529447679e160904aa56d086c19290ad17873ce8c67f5cfcdafe7931989d6bf254e73d078a40b4a67)
(pk 9 38 0x9f8527db465f8dd7341a1ceb28456db47e6665c15596fd96f1d3a8d432c5d1257059af32fc1e8d60cef034683995e573439465cc0efa1580fe79cff34937f08a6e946311a8acab9e41f5b4a0f5d06d0e82779e99cd29b5bbf84b73ea74a48d5f66664a3501b7665494fc952fb34d7dd626db3dfa65f125d8bf9de118cdb52708ba7d99ac80da53db6ca59cb719c52b6c4cccdad2a7b4fcf7e658d5e65b948a6342653617f275df9e14a9a6f0675994518536cf4ccc5173ad7cf18a32dec8ce33b4ed6ddbf4172f9498ff9ecd25645d4c358899b7626c101fb421f7e37f905bbca6d6173dcd17d65feba6d6fd69591e8adcedd9b594df79e3e8badb333e8bbd65b97cf683e12e7de528a5bf0704159269a3d05db5866bb649738a36ed063fc0efbf41e53d99b7c892fc7dd29b47e830395cc4e133afa6fe76e7fa55fac7af5127145d360a5f81de6ab3e9fc3effe5684a4cfe50ee72fb68080c370225cd2bb7679c4dbe5f24b236ac06651be93c959a5ecbad28bb1ab2c5f45d1a9841e7f2e86ecf6543c18bad1829be6707b68dbc73b))))))))))
(br 135
(br 125
(pk 9 32 0x11f9685e570701c9a6e6b04ce0a520b20e5329ce9a5a4b7ef5bcc132d45db3cb320cf4459a894e946759a60ebf0be7e32b95fc41cdef2f113b4c825d2fcc451ab47a3a611ce525a3d86d181b2e873f24d6fb4c3a4f8de8d5e3a74161bff8ba64b5b131ea19496e9d78e1d16c7920a1a7e1d2dd3ac787c9334b47f5f8bf37c9abbfef33cb304fc910f76c832fc27fe4b6db384faf6e4d0b6f2ff4e93ef324a44cc151aae80c66dbbbcf50626a926136541858ae1ef7ed85394c746328affe7e7916e16ef1d086829043a209e938bc0b36da44add940fc3d57eb32874ca911ebacae4f9f43d03175d7e4cd7f9e259973506ab110e9fde646bd667ed92a6743b4a31b4687d41e0758bac5ba973a289bc71eab50e0b37c6333b6c92d2b6e7396810ca86de7292ffc9b46a3d021040b46cb2589de62f79dbd1a01260f00f59e43736e7b9e6583d1)
(br 110
(pk 9 33 0x14c28dc4e035ef09d5cc4aaff6384eeb413ade6a229778584caa2715d9189922b00b8fe9950df8ceb3d0e78aefcb32c7e5132e6c550da69c5bb31dc2020c78fc29065e9a710159ef6b64c21a2770934da0c56d0439c9bad06a4cd36a114e525f97d36d6dc2ddbe811fbf2cccfaeadd9421b21f8ee0ac715b6b683c640d99e59544e8968dfe5fac97d89deae0bb185314279b756b64135bda659d82cae441388b2cda2878974b705bab5b4482b465fbad65b6cab4a2b03f7381c4d276d0179a3516d7a07e07263a13cd17f3827ce3646e98f536d6dd4176320bd4b122a5d904513b26e1967f5a2e16095cb703f0581d9515b4adbf25cc65f3b4217be87bbb7e80f8203f87e40603fd1291957589d78ca742ae5d8f6e21ffbacd46e105591ea75b3705eda22bec56cbf2facb86c78c81f942c12dc56ca99515b07c995e7218e9941d1ab4af608a6ce8cd895c6b16c06e3)
(br 107
(br 99
(pk 6 18 0xca4c5b1d8322394cae626594d8426861f3f8ec2343ca136133b5033d4ff754b21d9758f41e658110d6507)
(br 106
(pk 8 27 0x36e07edb18d38ed9b9efd46403fdb69618559683f8d36edb6a332c6fed98ff807e6295222fc636085d18f2b050f6e6de341c869bfa34b94dead159960cca4dff6dda81dca87b419ed5a50dbac399c5fab99746f8d15b8cca38e18bc36d194cc44e3ee9464afdb444088cdf6cca22b75bfca30ff0c415f4489c36d18565e7f936d56c50c12d262f654ccbf146d1bfd0d487dca527bf3bf592c8384c6d7325dabb0b745b8aad18e1995bf63175945db9b689c362b433b75)
(pk 8 31 0x1856a1de5be24ab4a8d45185a28c8d062b65416c51ac955a9855a03979499dfe5fc3098b6fe4328edcb213139a2dd909afca64b430e8e5f6cf46f2d0c6c459db899599c269aa4cb0c64f68d2b2a5e1b3f81d96521d33ac888b62b5d0bd84b2a2d196534c5a5ff1d965b5b71588984bf68ca27f7fbd84e3435734ce7f7f8ed7c7f1789c472e8f4ae533145bc361372e298d650c965fd8c58cb1d916ffd324a915fd122ab1269794b5b1385e3d1b16b1786f461bbb1d58bd7ada7f1d88e4aa3516d7c4aa88d6e6b689d85951589b6ed4db13179b7657a508c6168f9676e3785abe0c65a5f5fbfdb4e272edb9a7f3df5e5015caa5bcfa694b6db7fac96326670204a6709d240f53d4e3)))
(pk 9 39 0xa25238dbb2966eb255947f38d073a58ded1a8acbc0fcce25474eb5fac85e7183b4638d7c5ff30743c4cd8c0b2adb1ed0689269ac6331e290d2d535849a14b54906c7c67066eec8edd7bca133817c515b7530a0f2db5ada2414ae0e7fb8c834aa3521d6e46abf228e90e562083f1fe53ad4bfb1ac81f9e9447bf31c62fd18c9f3207e5ba28165407e4dfce98e5a4eed857455ab6c367f63e6ba8094ccee5da31ebbcc457a5188cb116f1ef0c682c46789189dd0e92924095a5e01b19ffe69d18e8cb1ed228bd54ff31eac1429ff98efe18d631d0bda50e9e856b501b218ce330d46b95060a4bb1187d5a2d38938fe275fe88b1ceb2c82627d60b76d10924ece71af8b218e69fe56559576c559b7997e0fccc3d571fcbf1fe699b2a53bcd133a65b18195f01dbc33449d2d5a27b0e62e6ac6582672490f632c7de0238c7a0f0175bbf4a439680328ab5731e82e88b5a52fb04822b5a9853451b1933cfc5fe500a0c45e64a99b6b05a20d4bf695d60f338389b6c2c5f01f90417e82ca516d4d3307eddb5b16b44dbab9e98e695899492ce31d49a35a79f7ba8cdfeb5b1c37589f9))))
(br 159
(br 107
(pk 7 34 0x1bd840226010ddde4a96f09e716de612f9fc7f265dd44bf0fb1e5a96b9764ff57037feb24e2885e522f983c3973b14f3fa2582dbce29963ed4024f283de68b326c65b8c31a8ac7fd2b2a59138332d06b50dd5a87b58041624ac939165a7183bcf14664a19732d22cdf1979f632ca6e67197fee33aa8f9)
(br 111
(pk 8 23 0xb15f2bcc2645a5590dccddb5c73cfc5845473c030d562c98e22dae1d94b4ca058acc73fc368a491b631e70c279edacce67c5dd563f22af570a280c5cd28b80d8ccb9d6ee0113d933c1f9facff26547d8cb7e2b2970b45b7ae486c7496097263e94f207e9f9a73f1917d9e9d30ae56e0b74ac68b80985166f9e76b12cc26d79e71911d6c69d672c99c0fea9be580880adc2c1bf3b5ac96744ab6c72c98e9b15bfcfe555cde619c28f2c81f98ef65722f633396301ea7513b93b)
(pk 9 37 0x34a95ea8d4e3bd46ad0f82d86aac51bf5e64dd9570a284c517f58c04aa07e33858168b02d8b1c66f2c75daad734506e9b94992e1871484c75244ab4af35588b2a26e1325fa25537f25919cf1e5969bfd1ae91dd0e571bd3a62efcb25fcb051783f4a13c18be8265a9092175d8a23a01d8cf29bc3259a5022664e89a534b8f0a31a937014555ae61b3261c1df269674f2519a5d360925f463ac643137d2e59d77668859a35d992f228e7e694ce1bab4d2814eb762b5a8045eadca9a35dbca2bab84fa83324164dc4f288fec64b07596030c953b017d4e3b93fd143eb9b1eb90447515724d95077a83ae318e36512c7940fd82dd84ecaaa5cac62671d92c7e4cb4fd95e47637328985e7831c3de4a202dbc83a2ca261ba2b84519f4e32d09b808cab7cf1377f1d7096fd7337dd4facb0df6b)))
(br 163
(br 99
(br 125
(pk 8 34 0x860a572aa9c140d2ad1e5732b12a99577672adbf34667687297087be4ca37348bc76e12aa8efd07b6de603d43af9654ab0a999a61248087da64c29caf27970b2cc5b598f79c9a3393708f5044df2cac90ce0c0c3389c18f5d4ae0f0138b1fb7809f8ea7b364f2aa8eca90795fe7125b680de6fd26b0b6c9c8326c4c1facf332cd5d01d94b6039acea1b8a333224d233ac3583827d64f14391e53db4962dbac3b649491a8530914d271d49aa837792a8324117a6a0cada19b40c79d2ff61a02eb3497a0cf4523dca75652dc745517ae819039d78407870ea0cb70d664b283b067a32a37db09ffce1523301ae84cce68cfad0e673c265db503ab70b5690c7a0f2d5c4ca96076b47a040b261361d1)
(br 110
(pk 8 23 0x65e911311bd7a571da74d2aa79db291ec35b29eec65701996c446eb7d0ab6499639b3fdd6e12979132b9790f2a65ac89bac53717979e88b1b4bced8532ccc151456d95d658c9b2a5b82c740fe94db688a682995b7b2db2eba8384c7feda1d8c868fc233c5b48a7a26b2db033d48684d85cebdcb21ab8c20e23b2a4e330f5ec9b5d61a0338bac3a87290dc75e89315d8e132711bac6a1b59a5bc68d4475eb6d35e686ca9544d945d0783)
(br 86
(pk 6 28 0x16eccf661792b1ef66edb1da6c5b70ad5065d37c065575b9a99cdbb91388ca419058d6ad11)
(br 98
(pk 7 25 0x418cc5e178a70a1f26db20db62f5732edb19063a039ac3b4e9588ab41611db5653647a5bc6095a5e60717955d66d9307976c62b05b2818088f316dc316b630bd0c4b0366eb655b6024eaa9639ae72c64c6b11568a7ca37c03630703fcb1be87e43b038d622020b87635)
(pk 9 36 0x2ee52536d2ba3f2dd058323b11b1809ec3474d8c049207e8d11da68a268d763f2236549a68c50119ccd68e5c2e06310b0f76ee70cef6030700cf73a3b0515735b5fe4911c6f08fa53a9b2ae280cc73382c4ead079580f629a238bdfef2da4903d0d5905b2a2b73dac32c658d856595158b6024c7b18d1aab1bc1ab2d341e4f99c33e86e31a74aa0746825fd19a9e01238aa07d31d9b79b3255a21d5c5759566662da8a8756b09fe4eb5111316c46c18d49ab530a58271daca18adf390eb4272de1cdb71bc175cd1a82aac07b646ac658f6ca4b197dc9b734e8b4dc24d0a45626893a6db4467116ca4df469a5ec9adb37c56e16ded4867608f0d849b8f01974d2238dedbca77095d8f699f416db3da6b6e0431e1838d23d9a1f6880d93fcb1eda5956d12ddb6552dd3bf3daee4b30ad51a6f8b60b1189f2a65911249baf2807d8c0bbc7032495595116acc3a2e78656c6aeb25b6c0be519ac60e3249bcae4b97b83)))))
(br 107
(br 106
(pk 9 28 0x1962615cb193c51797d999eb194f48a306b667b37de667135765fdb9b5ff64ff2eace51b5ae98e675694f2a2fb2968e3d48b6a3371bad06ab28c5ac79544e535e95cdaf2aad36bda264916e0e146ce6591b76076348f2995cc9576a41b9156b13c46eb9968f77a69f33398ead8613899495c9294ca59bac45c61c6cc4cf6dacdacb4a7060d6509be4bb4689b8c92ca9c5b5b5da8fa13931ad655da3f10e374ae6da22575ad8c0ad9607e7d6ecaf566fedc268d2d419ff6a32bb75085a4616939975a5ad8c276490d4dd79420d8d12dbcaeca845b5b66ec11469c725dd76c7baca65d24bb4e27b336ef3c58eacc9679efcb1c379974a67b56f59a65bfcca4ddb982efc8d6731c1c5196386533246f84fe6762845fb18dc3b2b09aca24e2bd654c703e79cdd48476b34a6f5db)
(pk 9 40 0x64b1e2d99be217dc8d611b2e1ac67d19749584b9858fab2479d9a5b6518ced4534dea07d775eab4154522f2a6f82c69caa9dcb8de625763c4e17a98f407da0c60fff5616d76169184e46689763195ab6df6c17c5b959ac79923188d5aff16c763bb7f7e8a1f45bd5d81f9336e86b1be86fc184c0e62f25904af95139a379688cab222d99db5fe65d8c776463ca6dbcd6d6ff5d32c0fedc459ffb705b97ca92c8f58c772b995531399571ab1d992295ec3dcd6df51e3aee8b787c4e533dbab6c77565593655b5da8869f73c26dbb2adad84ab6d84b2bcdff133fc92d903b6b737d23086f575f096462de15c7317ed1dc4b4d29531c229d776ee5c632cb6b4e6b52cb388e0b5697372eff16ce2aec476f8ba4446c79f7e492998e539525bc4d1a992b541938c246b34768f224caab8cbe3c076dd932426440717e91dc9a0b59da597a8c9c6576e25d9388b5b42337d2294471313992f518de96f63c7c1f00ffc76deae19354cb4cf09bc7b1897b7d55429e579bd60394e3))
(br 111
(br 106
(pk 8 22 0x18cca91b97b5d5a0d7af1650bfd9963359d66426cb8a71b44daff4c16d96abb3d9b58acf3b2638bd7eb311dc626e596e95c50d77630b76e180d73c52330d06262335b632d98eed6c44aec791e26aed8b23704efc1516196aed770cd44734ba2f2bed643b1b45d643dbca3316b05b5889df85b1696e5283159becab6f2e82c458314daf29149e986399db596e2b59867610fd9dc2c1293eb6cf635cd5958c15d65fdb9fa111acccf3138dc1bfe9c5b7dacdaf6cdac16dba4dbe084ce3a2697b2cc375cf)
(pk 9 36 0x1b5c321cd1a5956d4e81a0a2dab059061596a2dc3b595c6d6bd1ad9546a6dc21d31e3c4c8626a19ad31d9952b82d8f33bfd2c9a44a45b1a42ac79482e79b5b09b5919eda265d8cabdb36ccf9bd4dbd603945d43692586ee5c16526f9ecd371a354db310e1355952bf50e2b29ed25088d25959a338a23524b42b1680c44f623a290e0c4e74b263893d63516386e24d9f915feb3a641aca59637546e50b59463c53b2c85b0f6c9d23fb1b2a8acb6d17b08719a42e1c5d85eb386ff5975a2bcd951311653892db6b9168dc05b3699660cc2033e8445fa4461111a354245c79df8ed3f388874d71a7e8a4cd24b4db2ae145d828bd3af6cb9e31c17a20bceb9618d42e19a87eda33ff38b6c06f337c83267eb6f58ccb663e8e16cc7e52d1359b6c2ceb9f99687a60e9d4b644466e39ded64e434d89f98f0d476deff26d8cbaeb79888eeda19c38a2392c38f4aeedad14779e4dc799eb72b938b71db6b65ce80855e3db72bcdca3fe1cd2cc8d7c60ab697c96ca0f6de6f974074cdac4e6143b3da26663e542758caed10ee354909c46524c87b6c58833382c9b0f6b1dd635cb44e329752b8eccbdb78b6dc71b3c1))
(pk 8 43 0x88cb8c8f87317085edaf7e28c9277e58e0db796e9f84e178decf833df83d3fea22d5e898fc12ad372964a52c80e55b613a0c879196796e4b608c65609d5b9603c061e8b88ccce2363cc91ded66784e9bd499631efd3f135eab49db58e328d1a96e43e08b623249133db5b2b6c466724ac6160b77c786672e95c768edc265efc4eab6e6addb3cb5f6876d7fb42e1324efc46dbc9231a7ec64e233c105b182c66b732eb5d658ca4927146ed963ea8365451dd58245d8c5eab267fa694c46ad22d9555bacc9418af29b65183370ed60a2f75accd493c676313db862d659b8c27a3e45e83c448b7fb6bcf4b04144fce24b6d16c149e6c869928d4b72c7066228d95c20b655b77b175d6664b65b6a75824907bcc16718989db6025a0588a680db6d1569ec5a4bb9))))
(br 167
(br 111
(br 99
(pk 7 26 0x1d48e87068a61014390ca33460cddb8b6255744675baf908e9b96b3ca0f3ce11b9d64313c3a795d7093713adc86f24dc37b267bd89be890eb29acae113b18b736be11bdb436e6e47f65829d09ee4cbb1f38678e91cf6d288d0da2723a856ea5786f201b3154d667f09bfb58cec91adc9d64a80c6b30e88df43d8c8607e87332eb3cc2f68f29)
(pk 9 28 0x34b35d639553080b6ac96e01fcec30d8ee27007eb75d43f37c3665db58de2b4326e6101d336b32ec1758986c4eb39e1b5edca564b755e6a36eab2500fe6b3275adace3237da21cc6a79dad822e9e76b2b4e88ca453d627184b7830b96765d6ca9bd282baee1ab9950d1a65dada22d80ffac776dc4e83695776326137d725396678776b7341575acb846e1576b708e4efcf6e6af1c3a522b926e7a8ff25555b58baae1b13ae4dafa9d886273b631d6695d0fcebcd4eadf0d82df1dfa13cae6516f0ee6eae6a6d1d37c1d09e561b2583e06c8cb47ede09f1486ea0e86d6e9b82665f539cf3c7c649a1f6df362ab6f2726bc70de748763d23301fa1ae6719375916a2f920ddf8cfc74e89b3a5f0f15cdfe7f6de13c4eea576541559ca795d1d9c22ef9716c60bb9fe57b9546ad2aacf3147704f83012587cfe35952824f4e939906df18c5f7b4378e5767d4180ffc72fb9712d74049b15a52d0acfe47cbb7165e5d44f0ddb4aab1b3c362cdc434a965bc4fa4593872edcfa2eecdce34311ba90d672c2777e65d7620ec975ec0abae923582d6c36276924a759607fe393acb335b91ba539e7))
(br 107
(br 113
(pk 8 28 0xcb0d7968d784c9019b1f78b6c11b52cc22db7ed4a10136b5d7f9df95c473248b16ed4a6d2e56dc23eec1f28d5a653296e0c9b8190c7b5c30518349ba1adc65b1918aab571827c25507e2d72cb7325deca5706446ad46a294b561418083526e86d2f643694d2e997135956ac6719eda51d0b78626d92ddc2496092ec877301fc6baccc4cb5dba1cf971894cbea70e94996dd59094094a330dfd2bb3972cb51c375ba8a37ecf12241d866f0984c254dc59cb5766df6b13aef908c1f1f72bb50fc27e384ca532a4726c54e38a33688e895e83ccd3a9c713d246a4919eddba5b88b1ef6eaa0674a3301fa4d69b50c4664e1a13eb09cb2339acba4f428d9574b4d2436d7e4ae2d81f067d119848d718e32d0b74a257acdacb61accb2490659623b4a8ae16d7de37ec68f)
(br 106
(pk 8 23 0xd23fff8660fc38c773db6b877767cd0aee689e412997cff5ddb86d51cfca90ed4dadb7261ff42cf9aff4349a3ada1b2990f2a5b83512ec98ec0d36ebe576876b64dad9fd61e91ae32789ac760dcdb86e7b0ddec34b2be2623bad14ba577b591e1b6552a1be1b3f9040fc3ba4a63b84db71dcc5fbfe37c8e3b15f29ec4ecf454dc37d345b11d86a295aa14dcf64a85771ac94637ed45ddac770638d25137e6e27431dbbc4bb7d0db2a8aca49d289953654b989acb319af8dfdb92a19335564ae5219ac23511f41b83f8d21b6b254a4b75f6ddab4a32e84facdac519f538f065a4d4326eeb2556a58c9f5)
(pk 9 30 0x3bb53eb2c6b55ab4b1936949504fa52bc196a5189d28cb4662923ec70c5778eb5bb88fb207e0ecac2b83db8cc4a93ed6021690eb5370c628e1b851a6f94cd0eed4512c76a964dcff61325d4539e3f930f5d4ffb58aeff1b01fac94a695d4c9aba4513027090fd0d4abaccf2eab446879503b0f4a1a6ac5b2ce55c27df95ca626238f45359eb2c94661dbba9f43647c1856b5430e94aacb73d92a532b9384d1a379bed22b312b9c4bef2aad2589ba98f515b5956bb861adf99832cb245191e03f3dd767d11ab4d2a9cd1953ecd0f9c447456ec9b86c789b5b6e55b767d11cd594eae95683860f8134a6f9f51aca89b6b2719253525b944d0360c8323b6e5c898a36551aceac96b064514d3096366263325d925462b2f631db8cc767b0dd97a5b53aa68f69bb2c1930b4add9590fc1f82b3db2a1bba8c6da272dc636a86b2e189547849669372dab2d9526e2b03f5265b4a262b6832ddb4364789ca73c78e86b859e1b86d9670a9dafbce3)))
(br 121
(pk 6 25 0xef7198997419e3e6a3196e8acaad45ad13d9a59f9392437708279e8a2d5a925f582552b86ccbb1b39827dfb7)
(br 99
(br 118
(pk 8 25 0x5611815314ffc14627a0fa09fe536114c9d6619bef24193258e22637eac151a84d3702f0c53ad0e81758c3d5756a1a0f39369856532024f81a0f21d8c56ca5e44cdf512cd492d8db40d2a83228d90e92dfe59ca1546eb7051658e94caff3dcf047389c89f587fa3c3e275594e1ae6068b623419fbe4c4a5d69515c30d81a277e9951ef2521b92d364f989bedbc3d0212a07ad067fb4e78956109eac1eca9d64f6b)
(br 113
(pk 8 24 0x33c614f1cbdad3f04a0bda96b941fd46b1468bc2708eab428ded0c461ec52e9451acff9c722c8d72a6488dd65d33479c232d640d18dad9df9ed0d0d904aa5af0a6c0693928475711fb7f630745b3dac675b2ab27b47c196a669a5ac36dad2eb03595132e8759677ef1d5a566e23f2cf6d0b2a5d56b485c0c83f9d04eaacf7356ed37e96f01384f447abb6b78ead3860ccf23925a4b711e9446823c949d8c5b1ace1ca41bd8c2d2ff81f96e70ed628c05be1e9be23b288d0d37)
(br 95
(pk 5 18 0x86cf218f126f7615f8ec12489d5a1bbab2c8f684df5dd0ef2b5)
(pk 9 45 0x630caed311d3a3b2ab42e118ca59fb7269e8a52e86ecbca034389c5b3893e23757936b09c2793e7f4b7b04f4df05598fe62a2da11fac1e75a6bc9fc1eab2195cd906d2f6ad36e67cd2633144c43f9627e1703e0c56d869c51fa693aa2d31dc31855c9b5a439b1d59ab429366b0c60c6b8a4fdec4d9fdadb9a905b5d61fbb984ae538214a0deda414c4ae51cf019ea9b79296087c65ddc198a1ba8fc53341499d666836083fa68a9632d772391ee12918cdf1d95f2d8c7080d24b845e337b7e1ba5bd3a410f9fbf0db2b045377b18ea3e66536396576dc08b71963e51308c794335137922c46661baab47e2b177c73d9be5356e54269a7f932cca231b6e7927a4144e64d3d052b10e692c0582f3952dec90e15b4261558adb84c9388ed3627b710e4facb39463219895406d0b1905dd6317a5ed8213ea08687a56ca1f1e23183cb78627017db8e3b845b65bac4c74eb4788c4799475c30632ed6a44ddad74df56c6a03cb5b8496f4b2496e0a82516ca7b34e9755a51655fe2621af6759a2c6c31a56c521a93aa6e546a01acd5a517f89b6eb23196e7bc11462b0f7eeb63f36a1e906c4f6555dda14eb0419292eb856a950c4f537))))
(pk 8 21 0x106ad3872cadf203f3d41393c9c652274190e57d441c64a4f662df28ec71f8e78ead41e88e36267e944ea6c51b4a5b9c94f1dc7a5a04ee311d0564a4b2c4392d0acf471e9439cf86345e5353f32b9e2341b9a8f5d4c456689da089c678ced614cba9b65668a7fe662669d90bbb5eb6928ba3d4199bc899c9a5c6407fd7b71064348f065c2633af231cb01654da1d8d1eb2dbc152094db594f689d45a8ad156f2e23966ac53cdb9e8695b94c462fe754d679c7e405d9e4dfaa751486a7e49651695a4e563f98edc73739794d94c9b273f8b376532d88a7a483996f6b6ab6513f3533d96f1cf60f0125a250d1476a4f3eb4d25da45c64cf1cc1d8c993296839534788aca56fe5e938e3830e44e9b630e44fa21ce79b75b7699d5f456cff203589ee9)))))
(br 111
(br 179
(br 174
(pk 8 25 0x10d65e554cca706445cd22a1aef1311ce5a50e5be65b6e66270ebbc886e336da189b9acdf46a2da74ef6dcdf16c6bca65da7b59952f91ea8c8666458590d1aa75ceef11136958e6dc23360697c4e870e9ecb99f4e4c701e780c98ed2b6eef391119cc76dc1911e737c9b9376c63e79a50b0dc56a94226f9190d320123e74c21c8461f967c623158a7938cd1f34be790da6e2aace790e0621cd6fae333c164797cec0679c6fd96dce7c14fc069d32bd8ce1c558a76665d0fe1a1d8202db590189b29be4b11cb2f82ec61649e7bf43758c9501d1)
(br 166
(pk 7 16 0xe316a0caaab58cebde02a0bd45a0dd8e1a5bdce8ac103f15ba876742dc62d418ac372495556b1bbe4648618fd41672950142a7eb1cdf6d6defe36b9fbbd8b02c318118fd4371590d58d7c2d19f7a6e21cc93700ec658c72dbfc658c724dd131f89db1e0872950e47890c2c4dc1fb6b87)
(br 170
(pk 8 25 0xb4c74e9840fe1e1b9c9ab24588a37e0cd58e51ca9f99c868746643efb1b6ed1132f19845bd118ea746fcf7e31d0d69a4a0b2899a6874f622dbe780eed68695d65954d98e033631b3db4bd4e307d63739d50d689b5c399ce36f90c18e69b5342d1aa11975c7171c4cf8f0fcd3927968a2b584c22a2360598f4355287b86ce26b29688a7e9933c53290dd10885b351f12da4b0db289bcce223a6c1509edbd14bf2bb1e9d332cdc3da3fbc8d43a22cbd43da3f3c1f06e2bf46b65444caf6509c66732d16ecc7be7046298ccaafd8e268c67b06be25f64f655b5b699d148b6888c27deeadf39)
(br 172
(pk 8 21 0x274b1f52c6eb63ab2b7938d607f34ab2fc52ce986b22d2a21ec68a3e6df1a9d5b6bf0f3d5166b321ca7613c81fb4a033087563db8f18250dd1af1e5fbc70f99a749b14a28d4c20ef79c8eaccaa2b2fc230e799d8323307e751f3c96cc73c85857a511aca6e1c872c24dc39eac1019cea2e30270cb6b4dc1b9343f672813a6e395b83236156c964d65fed839650f89f9d14fa4dccda63b43eb6155372d76229c8e8a8c9526ec72d0aa9b886b0e883943b446ce765aecdadf51a9518dac1af9ea750314474f2639d84e392d8736475517184472b9a4acb7797d65d53555b7cf)
(pk 9 42 0x1358f4df8d657494369c718f55ab051da65630ff64df12aa21ba93d14761ad0cf3374a7d4e939a7e9acb03456d7d90d46a6f84a2b32f9d1f9cb83f02c8c063b0e5ec43f29f9dfa93d1a8e45b6da75a5db85b0611de5c634b342ac3b24b4db6c6eb709d963b87e0270b865a8d29cdf0b6686e7f118ed1f81f864396dd84435e7ab4465f511cc7b6f9ec6650b777fce272ba93d1bf14f3a0c90da3a52ce7301f8af3a868555b81f859365be5839610dca7694a95d40ff4d8ebe25419cd234860ff1edb01fe9487151a9be722b4186e18ca27954a03718eccba275b1853c36d997d45b1d9be2b58c32799fafb3895ef36b6e54a1b22798374e61c4e381fb4c96db6543ef3659a57efc7dab2a309ced824e3bfb45b7655f0da1c45d5de8a9bb6b0394363944fa1b82c63bcb44f6b71d8ac0671b6ebe5bf06436ef4388e79631d)))))
(br 158
(pk 7 24 0xe5250f6e6393721d7670de22df5b0e9c24643cb0580ffa85739cf78e3b0ad9fde1c8ae951180c5b062af350dc66ef7dc866ef537fbdfe9e25fb19d6cb8ca4aaaf1e65a2cfe4596a35e6ff26e7f6f9e4e407e467d6090cb63296ac61a963ea65c6a3c72d830892a13d5c0e76341f784e83b9329d956f32547602fd2fa1933d7b767f39b71cac61cc301809be2b67)
(pk 9 27 0x9bff945e6661b659976b602234f3cf34063591a5ad36dc3eff4386df9fc95c8319a94566a4b2acb4920a4dccb1f36e472994b623055ca8d39d10b596230234a07bf2a3fb9d4e2d60a1c538b72cfef2a4f23c3703ebfa51e57f6eef08f6dcc77e9375506abc5a5ffca997050d9958315dc6b1c30738f2543e65b369a7e7f6547e718ed6334a07a9fe17d5c962395144d139026dd982b5b32e79e7418a21ae790c67bccd09e19fd7ccab3cdf41c691ace2594aef32e0d5d414ff4dc3656eb0950d416f44e44455719adf90e4b5633a9ded6ce5639a31eca9aab37e34a78e95395b81fefcf35b021c7d438cc6726d991c6b7651c60fda2cf0116936c77889b8569a7d16cb4dae3254463b1778fc8fd378335b38d73d4cadb9371386a08cd0d89baaff9ad9c61f0279ef0abd51a021b31cbed6c1a8c77f89c5b8fec677e7f393)))
(br 113
(pk 8 24 0x1147345b1a6fb0d55ae6cae101f94a66dd82cb1ffba9c2676bf13db2af24d07e50af9cbff97a2894f4a545fc37e8fc1d991e6693e62d1fa65e7b758689bcb8a7cb7ebd99579bfc2517b9501fe3c350f4ff47f79b48b61a2d99d630dab4a28d7993e04ab7f9fde61baef16d634c997c97f6c5f03f72e28e512bde3d17ef158ccbb65287a4785bb6161946bc7a9cc583f9ecd6df2e1f7ea64cb5f10d8d4437bc07e925b8336b0cff65875e5c2226f8ff876a4b3cbbc96b5da5ac7e28dd675026f21ad60c066d74a0fbfe8fc0ffe23fec76a29d9c6ff54198ef2224c494d6caaa6272687edba655e4ce0c87db745183543f2ba2c27061bca7a504d4c2c0b29431f7b1e14c8ccbe45b6dd33846b5cb9cb93752b70d3ca84ca168377ed9257b00c314c1a92acd37)
(br 106
(pk 8 34 0x33934d4f103f2ef32b9912aacae35a18a364f288a27afd09aa80ff6eeb1992a26a32275f1fe5f98afb2b952912945c63594a2889e52190f2ed8fbb46fe54bedec138dc0df8a34d20b6e944bf5595c52b6ec798fbec87e652571e50982a629cc8994df691abec1f80fd7e8643ab6df6dcb98974cc9a86625333ca84cfaddb2acadba195c51dccf3fd75826d2a6ed286146dbbd9958d5f2d17c7f94c551b4dcbe35b6e4dfaef2ba18f4519bc4ab6e2d29c1850c37eb6ec626ff9b5c62d96319e95961b2a65265117cffb1edda8df5af5092ffbcca70dd6ecb7ebd14607e4defb2e96e2b2ab4acae78baff1cbe5db67bccdb932c63a2b418ded29373b)
(pk 8 27 0x1062607edb15c37c9c476d8d7a41a545f5f6518924658c5a8646b46bdffe1dedcb57b1e667a4a277a55b637c30a331f0d1a53332d2c60441934d43351a8c8a303f1114a3d017f938e4c968a561a22864593eaddb693d9fd37264b1bd7a57234c37ff6cce0b2dc5607e15946ca839afb21a029b8b61d809377b3e2538d4c37fa51b756030c3bef177ab7099d1a50a64fe8d4df16dd6220d45292c4c76dbdb85b15caada07e867b3042cdb13809e9896bfc8f1d9fcba674a8bacbea1d89aefff56f14a1f2ed8d325f3fc8c9b1a8b6ea0fa8b2a268608d8f6c576a6d9edb70636ad37d89a550c9bc1e5163ff27de663c9944cd7a5ba3525d9de26767b6959515a0c9bae73ce3))))))))))
(br 152
(br 131
(br 142
(pk 8 31 0xebfda2e7b339d686ea4ea1bdb4c3d8f68b550d838cf8f7eca6e33f67ed25fca4d2719247471f3a7e1eedcdb8f7bd7205d6c2794e3bb1e577fd7a292c7a1d20b4d327fb13fd17531ef6a2401b8a2b970545f48af3d75a55fa6d0569ab79e887b431d81ffda2dbc4573a31c9696559cafeb754d451102650aead983fbae1d8ffdb922b16cf69fbbd72e7ad1a241aa9e8a56de4129ba88b6ed1ab5fb08f59980afc8aeb44b2a3d45c8ba4ff1b21851ff46f301d5)
(br 99
(pk 6 22 0x1a90475b5bac365503f1889e9401a3b964a0ea49327a41a1ab8063d1588c5787a6438dc13eb07d1114d73ba84fbead)
(br 78
(pk 7 23 0x418868198949c4ebe5c8323159d70c233af2b9729414a37fa136503d5936e4a2a4a3b17fa55602d19be676989a8e888b5fa889bf80bf50e57f58a256ccadf29327459514637c8c563a9aad751177c7be7)
(pk 9 36 0x26024abfca40fdb7026a7959540fcc968dbb6081ce2512545180b80be905863ecacae63565f87f860a28fac571b9a66662d2071b1d95ffe79919fe5b37c13efa18b68baacae0a62665fbabfdc6dbcef81c890c0fec38c5188da6d203efa685752aa25a67f4db398e3d19d72adbcfdff9fb1d00f4906a5ce4d0cfda18743e557394c5c0b963b15f3aff2ba0d9529532779266116ed7e3d017581db77b04dc71aca259330c834c9e8741b856f644f58f55e0bb461ee750e2e1375de234bd7570e4e9a503ae6bc4c5a5961d37e1c8c511fe1c3a64c5050ce1405d288e8a4b255b7ac43eb6d893134b1e4149532570db68a2bf3d1ed8b112ff1736e63fe224f74c1ee948ceb5275bfd0e5278ea2d20ed19feade8bbac4c62a23a077698b49b79309a89c621a0e3b29abca33a1af11efacdf03a218c388c446fb8dce125fe190da3708886ee7039a31aba875484c2ea9df10dd6fe56db19ed61b16daa5f8346f68bce992c799fedf15f6ab468f7aae7119b61cca80c46d5833f6a405efed64c830238f923d65ad))))
(br 156
(br 135
(pk 8 33 0xb1aad954fc470dbae6dfb417fbfb531655b775b6f31cced1bf9fbbd1136f34da0be614f4efec2c861b1128c5f7986f045f5b9b50cf43a03f8d419dabff3996b5af1fde61d5798eeb0710ec6220514652f26537681d1aa2af5fb2606def7093cb2b98996629d52f3058adfbb19cea10e86e96ecab6e8a8d45181f3c6713ace1bb4645932b96e4a99e5e28dd68bdf3cc3a438a45fde29aa956a1368ebcd7a4c6d261d2a92dd686624abcded1ab2aefa296faad2b6b)
(br 168
(pk 7 24 0x2dcef8e5639d530e48ecf268d5b58730fc0bb9ef26f84ef7d028aff665a54ef255ad8ee895f098387235b26fe53d951a92c3e4af3895e48ef7ec1a93db814bfa5197a27b025e17ab8897e9aaf)
(br 167
(pk 9 42 0x3f62772b9bf45284f05ca949892c3e4ab925eafa8e9b7b6959675d2e5c51b6fdf6d60714cfda088e0b4fc0ed2668b9e20a490e1d5651ca636679c836ef918953f88fb797ae10188e07d51a44976b4ee44db5b6e23efb7c5edca1c36e31fcf594117967137daae1239a7f6523fb114aa39d4ac9f136fe6f2770d02c2bf4db9e186877ea70cacc791dfdc25262d5679a4e452a240d51c27b30e46b615836646fab09e7b31fb793aaa7ef04fa9b3bf3c1dca891dc14c7b30e46c0e33e48abfdbf87743f29e0765954fa41656de7199fc2c9816a38eedbdfa892bb2b9262bf63369befd0dcf64f9630e8ab9e9b0503f267f6d658db4b746a0a1b61afd5e88e182cda563f8f82b69ef0e9e8a74a69588560e0750d314a873fb12abfa21d551dc9d5a40d5ea58a79cd0ea3947f19d4b658c8e58f055a1b5fdb79dfa43e4a8feccdabfd5140b3a77e95cb8dbd59518de31316d5ad291fec518eb63ca3a93448f4953f68d6de26fee111ca76e2c696ad16ca415471b6d6d138c068de5acd2da7791ec69d68b28a338cf63d39b5)
(pk 9 29 0x6d284470997d6ed115fed3f2bcb19cf27f6572587d5a2b255954d147561c84cfbfbf30741bd8c88da765687fd93b1a7e8d5965701f927b257a90c72d1d290da203931b0e5fb7190c4341cef5f3dea9632c64f9cd12c70da573e5d268a24fae7699fbab050eb12c62c6be26cbfd76a248b6dce368b9f4b6b0dda94c073f60524f4fd6a62bf0f7a414bf27ca513df3ab92fe1557d9e12b9745fb36f71b19f417672082c7b9aab754526c9b4c3e5eb4f2a6883af9c8e4af84f0eb9c0e4d9b58ca71dd128a5767f99a2671b10f0fc458693ebd448ee5732e37bcc071b0fa292c9524ae77ec3eaf2b9fb9b3d8757acaa2a1cdda3466dfcd167bf6d5430a62099c9e7a21d3f9327fb55f9a4379a557346c6e77edc939344c7131b654d1620422dc92082d1adac72e5d8f739259ed5261f255962393eca233ff7f4603eb5d26955208cb8d97e5305af44b69e846916f60b63db716ef4295f26d288cfe1d55ad5aab180bbda2af330d8f4a607b9))))
(br 161
(br 177
(pk 7 22 0x47bf91eafa40fcb70af841dadb6ad4b1a096aaa2d4fb6311b4f396a9f00d27af34a1cb703f70b5b27c826757ad4aad56ecfac70957f1fd1edac2272da4fabc7471b499e73a50449ca30afbed131)
(br 167
(br 142
(pk 7 21 0xcb0ce5d59e25754c789dc677819ffa2b18acd56789568abe19926595924475aac69f029ac5e9c94632e54158f298d6d347195394c8a3139fd9e2dbfe29fe654e5632555e0a37ad515c44a8a338d69a6b1ad4476ab3f0d12b720282eb91d1bc6b653e8519ca75d5a538cd3634541b6d58cb6343688a3418b6b90190d2a58eb4e27beb)
(br 130
(pk 6 15 0xca9462be71149c73c970ac6872c67d8b1f25a51b39206d12bce77fdb96318b3d2739193fb9)
(pk 9 34 0x1950e9c9ff67bad8f2b80db7ef814a67c90d7148a960ab9af19f371eccdbe3da2c469915bf48bfed3b183f4ac9672754dfb18e5988d1aabc1423ff3572ad2a2bf9953315b27d7a5b875fe0687314565b15e7b752c60d7ef259516cb75e9c6d2a1da6e23fc66fe8b63ab2281ccb94f055b5a6892995dfebc532ab3167e92bdc903b4c0787ca578b93a81bf98f628d45b38d95159e3945d5ecc46d29a6c7e90f8b1a648b56f69515fdabfe7fa7cab388d7955e91c1f2e67b6d259fc5c707b5e93e9d1bc77e488edbada0a294376b7c31c807a514935e69fe9158ae4c348cc35be1ed3faf608d6fd03b4d147262e3a2750bb8b041aa1c766f8ac52bbead1feac3bfb1f5852e78b60f916f51ae6fd75b05cb9a73ca65775698adecffd5007a76e07edac720e59fa48b6ec0fdaadad86bac8cc4d18a699f627c471f6ab83033ce00d5ee449017327f5b182a352c70665e524bf8b606b6eaf6d677e79a672bd6677f2a28d0d15f635695ecf0af54518e5993e5ba3513ffe0aec65b655a55e9c4f7c211d15c96989ccc0fd7e92b7b289ccf4a9973baab5aa69657b655c295)))
(br 163
(pk 9 30 0x379223a28b6221d9bd56db003577081a458b7631db9c51b3058077a2b886ccca86ae6d85b1a35448efe724afed36b61f11d7ba4bd28d9e23070fee7662944727c5b3dc18db574329d0e69d58479dcbb4b311d8d061f0588e4ff539dc655ac638f9d15a68f11ee1739df5e9fedcb18de71b295c65f7673858fbb743da823a6e733916bc529555657c311c7fd2052bcd3d84f6a1fda6d36bfa7eef0ccae18cf3c07e488f4588e4f8b61f0de1ccb76de71b6d7af4b1edc74db8ffa532ea5705a1db72a654cd9fb599534c39206177f46ad2caaf506238a366f1a7e55d507fea65d1283b19c6b567956e411d96b78eeb988d6a37a0d140e13e78a5d103b5edbd568913b4db63b8ed952bb6b197b9ef8c701dfc12d355f922bc51fe1abc464144828454c52956833ab3da43aec5305116aa2c07dbd8cefadce481e352c645db966ab2de90647116c68f2af6b329c97bd1eb)
(pk 9 32 0x65af5eb44bd1f7385bda65b193e58dfc1c92e3dad9636a8b68368b3ddf6b6062c7a59954770d87f58c9f4538d9ed16d0d8a30fbaf077e93956821c954b19392adaddf227fa99b733b50a76881ae1075e8ee1b2993e5523c831a2190f6300cac9f6db85159507146fd57072cf3ff29a6699b841cb746a378ac47edc7711fb4aa4109ed5df0d94cca8541b55a2f66233c0c07f293a2d6f171c51bf48b468cbb294f630de446527b50a7991fcc717ba24eb1d6f1df03c34414b7e8a35a96ab191192771bdec2761a2394fa63fb3ddf1399d88efe3c22623e528bdd13584e4b38c770f86d7a4fd5822dff4af4f62c6715cc9c560a8a33f9cf6a3922ebd98aa56f1bd17fd2a3d98e3327576d95e31c9cc5560b2995ccc7395271c2764bf5ea314a1f4b7b2a4595fa58f2d54c151ad5657339bc9075ce3b09da6c6392c6efb9d9cb1ed056d647d68d1389a48b4a11d5d1a83b2d06db655868ee412982b855a4a827af698de3b82905256ab1ddf228d954c56a4615c0f63298af31c032bdef457a4a9638a01b7cafe114c1bc912b733691739965788b36ab4acf6893ef1ddeda0e6794658c8c23b62d938291fd66d11c0edad0d7a03255a53dc4895b9))))
(br 121
(br 134
(pk 9 33 0xa21fd8c157f92cffb451bf746dbbbd3a1b43f2852541b4cfde8dfefdb1b4ae48a3448a5259aa0bcab6f2f02b889dfd99d968b0f9c96499f7a2ad6337ce20697a9856ae624a8ff656743ef398e890502f47e393a065205b4ddf80f8a32fcab9da55cc065efef79a357346a11427fea73a746e31f2ce4bab2422c2807c96710441caed1fbc914e554c7397d8c522bffcd7b20cfe1eca6c7e544715b38d9eead361a5eb180c8cda52dbc535ebecfe4125bc5a4a1b77a74a636abf1e77af95f25171c528069514657f24962315d97bfb2d6c7bbd964dc24a88cdf291edfbda256bdab9515ef7b7963ab32e5e5797d88f65f5717ff46574736b4837248b16c530510fc2fecadf12ff454d264a8a311f583bbdf988b32bb496891dca68a92b1e711c5632f19c3786a29fd8ee837515a825e208a54db68a9b250770b6301faa931fb2597b6f59a365c1075e53c353a0c93ef6179f72af324bace2ae655e65363c962393e8adb759c7f48a7edd70658cbc3a0c8536326e737ce314679b2e07ebdab8b9b4a43b8fe4c0aa6894d32f17116bd5da56dbcdc90d9891)
(pk 9 32 0x27e117aabe9a7b75495c96dda622533936aaf6d334e9358bbc05fb759323bc1c6332e6f82c8b7f04fbda314b6d256d419efc1379bff8c03e4f512d56c63c7b1d69e33bc0c4d969a5225f2e9f8afc9ab1fdcb96ceb0ad97631316c462bb6b2a0bea83e705b7faf00fc1ef4031ad1a555782db7135eda83ba277a0d9507755a2c15f603757b8b857fae72dd1a88d960cf792a6a9339f2a41a292acaa3c3feaedc45e8c57659d46b6544cac1c19c1f5118aff677be817058eaf45b578560311e89aa83578983565b2b820c6a5736582e8358db768b4da30e81aaf3e81dfb757b0cec6fde49de02e3bf49fdafb2b5f4ad9d68dc9124ee359922b6594b9fa846373bdeceb1a327f511e08975edbb46d4bc257ab6ee731354bc1f7b3e8740ec128c3bff68d4155bda26a82abd5d9514677b6f254476a77b551a830388da2adeb18adc90b3be2978d817934d7e888298abc6995cbcce894d2968d7abed1b539dedb7558740fa538c3db11105cf))
(br 111
(br 181
(pk 8 21 0x38e6ed68f33254be7f1189c6dfed9517ac47f9b54d522263f6eb2dbbf3d1a23da5ce26cabd85ea477e7e89e3ba8e9a44e15d58762957e732e8cd20a9d656093179cecb8efd3967edece5c2c45272b87414061b3ecdb139a72e1a1ccb2f80bfc5fd2890da75144e262fd302a75170fb270988cfe1323d61c6476c8bb4b6cccaebe0bd529ecc050e295a6d24b6dabde6b98988c0a1521e0a2a69ee0ec61a4f734bf456889d1e68f588c443a8d39)
(br 186
(pk 8 31 0x6957a0c6eff2685feca5943a892fc7d97dce277242974dfb3f8ffdeaf44c3285a322c2fd595f29564bbc78b601918be7b70a252563ce4fd97e0cd25f4a888be329123f493e047f2facd4aecc3fce7489d7e3be2e14393fbbc3927e7219f6c70e5fb2f21ed6db849fdbcc4495290eb846b65138fe7be48e7ab5422d8f330563b6e3ed124f9fb8b8c7832922e274788f9a5f8c74d2f811ec75d5b788b38c71c97e2f1393)
(br 113
(pk 4 12 0x31c0fc3a50e91378e494fc6b338c6d5)
(br 190
(pk 7 31 0x2bc5c5f2682a0b11018b61d23c0623b619be988ef1a0cf6cb32e0b21a2ec6cc9502a5e45cf7d611ebc50c51fb69916bd8b99dadb498e7b6503f26135f8543831e0da60d4aa1d79abc2bad144cfb1636db498eaed3450eaf495273af4458c4c2a0d95fb68bf5150fa32c7c911658d5f9c87a57f9376b)
(br 71
(pk 7 27 0x1fb31dfa07e3ec364796302ff2f8be8bc317f78be2c6578b91270eb2363553f65b57822568d5b765aad065bbf67768fecbee12dcfa521d4eb04a146a458b68d1dda2779f60b163d59f9fb8331c982677943ed3a8d5570e4ea2e37a3557b4628f9245c76eacb2968c5626b293a2e62c151dd1a916bd255a31bdde4cb1f5963892c6bf1428f6dc0ff9c5fd29376b)
(pk 9 28 0xd83989bd6c6bd2549ccacf0b2c6048aa4e77184e3b8c61f4fe2ed19164abcd4e2319817948b38bf46f1dc05562392a3c651b07e7565cab3d9549579b4ab8718b64b27eb328c7cf1d1d6f6260223b46c79f4c5b0476232916c3b0e346c7012dc633394aac47a510f635f925ef32edce4ed609914c62373bad8d3f2b917eb1bde655812946acf254bfd50b1a69386db5933dbab3da56d809f629da49f9a616b19175734cbc9c2bc79aaefcd2cc638eb637b4568a359f9412a4d0c8beab4c9dd61904fa597354e307e32e8bac5eeba53aedc45ec64b25534dbd793e2607eeb2c65e7b0e87c4ae8f78ce2386c8b8588bccbf4d6976b04f63750fa6b6b1bd7a552fc956d95c5eaf2c7d6893db281f9f61404e2e33f3b1abc363ec5ee146a28c2fd28b67b3873c296b11a1c23928145e54afd31cbe9d6d6ff55725a338da23b97ffb))))))
(pk 9 34 0x1783a4c035d4989dfa4b7f8282cae61a11c98e9dfe667b182d88e4b04f1e1f698af450c77654bccef37094a0a539479de27b59de396d6fa718f6d263c987de6c379ccf9a450dba8e5df436d67199c895b69a546ca92de6fd3fd68b197bbed41d9c86c06efab50675719482d0c27aacf1edce8f6d61de8b4c26c9d198f139df6963d36ef6a88ed379b6db5b2a0b8b9886cbf015a912905a1ddf0e6508175b70827de50b87192bad4c6c62749954c50e35924ce11d52f8b61f033f84c7793f32f84facfe4bc34df08eefe52d5c6137b04ec7bb3bf064e898ea35468a32d79cb1be82363eacaa1b6b3ec2df98e8b9d2a304a7a6b8439d18ee030e95c15d6623ecbf31fcf632d67f4317dd695009a4e4896ac90be027dc1817a275718e321f7ed623cefb198b85d6ad1f6d1cf08c5c390e6c6f7fb))))))
(br 156
(br 167
(br 112
(br 130
(pk 3 4 0x4fed28ecc921f)
(br 123
(pk 8 25 0xfd90ff62bea075fe7e7b0586f32b99fb7ef787f4e8df0df13893e9b136dd321cdf91f98c6856623600f367f4649a8ff9c4f8930dd6263c47f75a6a18c6d11369e53688e9f95dfa4b3bcc59bad3754667f75b28984f68b7c626457de62be0cba740e0b6fed2b87ceffd9991fcd3116811998a1f3c4367a1a873e934b4f6eaca722183afdc7eca8737c7a397384f3d1ada629b05cd0f177b4c1ef1f9)
(pk 9 30 0x1641efd8ad86df11690faa3512c79be0ccd203e83a6746f7f51987fa55e527ca4ac86897104f0a5f3103e6c7fdacf7583e71cc9bef16ad25b0d388a53f6cc7775b6f7f4681ae15598a6fd4659e5215aecd02ed36dd78a6fc3ecf1be73baa6eac37969a041a40f7e5a6b9f54d2ab316deb2c9ec358f7597ccc470e6a38b41ed3f213aca550d92d367f3ebbd374e58b4e4cb1fcebe5829d05d0e551a8f3ceacfef23f3916cd274789d7c6d3074cbe71cb3c39e121c731f9ce9cc5a0409ed30da24fe1fb23ec1c4e656f239de526d43477273cb23f3ec4cd5834efe13c6e139047da3741b6611d5452cba38bf3651c29dec781d95b371ccd08e52293ed42274747d968d9bd5a6bd46c78e4d463ba279f54160100f7a4a0ae72abc9fcf180bbab4e38ac0ad4671b3dce9d08ce4f1bf80cd2914d6ffd93)))
(br 124
(pk 9 36 0xca9642646e1b05a327f2ad081addc3ae4e36dc64f3b8403b9f545b3d9c626e996881da65d438eccce360adce29a02db9332afa6550fb583736298eff64509b0c1c466f8eec65cd57dab5bb3eb4662fd8a30f76b38cc9875ce948628c0e4dda51d39718c0ee13eb6b1ad16f25da344df4da30e89b9d8dfdb90cfb26e3c6738e439b1a66919a5458d3359228fce2379d371bb4dd6eb2a1b4ca71cb59307bafc86953778d0c3673f5f905a1cefc41d35590fc77e92c0792bdb29a5adb72988e5564f0532a3eda4d45816dd954a714c9389c6d116d5aeb01f4a4b1d995232ce9219766c7d0f27c3d39dc9da656c80e8d4de26edd2324e70b0f0204607698f074df8325d2a88b0ab9b97759301f93ed12e64611ce8163de775b46ad709cef6dda6f54439aeb132e82d33e48a2f6194d14464f8f6cf2a5f25b68b5c78b344f9313e87c92357244616725cbd6a6d37395a98f2ada23b6dd72238afd69487b2e4b483dce4b2f998997acab4c76c792ccd372b)
(br 100
(pk 9 29 0x4dc3ef4690d36c49b7f2e7049b0689b95b48eb8626db9f628c55cf695a33e90c1cd1e49aa3a6ab7dd4d15d175c601f35a8fcee492a2314e943a5d034cab1b96a8a343ef8bd864dc3a8d77d9e719160b7381c519bf942ef3da96bc20ef4a829995cc91fb575a34e45cb9228d93cff1a51d868b7ef860adbc269b89b839a49b8f41628c36cdb71cbc3390cd0ed28fb03c39a1bac94c160a1cd7241bd3fb6f9568ad41e17ae4cd0502ecb58a3393ded26245c32f7be5f07ae56a0b4a83715b9cc95d1fcb5a1c17725a551fa947469184a935fdb74ae9b018a32e86c1bdbc970b45b7038294c4a9f621f244fbd67ac738e5df44951b2ab66a1acb27912b6f1ebab4bacc933cff27589fe5536c11c983de60e883e19839ee48537f26fa4ab2e9313734146b5c9fdded21f3bc3c5b85ae639119749f4a8054a9e6687d3ab9bfb3c9fea678070c092c861bb8c1f3fb2a4dc0573147b90c9b96ec0fd4d95269b06f0c45850c9b926e9aca9fd5a7586868147f86060f8adc928ccf269649b4acf051f5d1b5fc3fa7bffb)
(br 122
(pk 6 24 0xd11f6cabd21d59164fa34069d14671bab46c4059bbb213cbedbf2a9b334d32fac9f754680d4b9da487c910d579572556cc94d80d7a4fa3474bd6f84629b90e9370bbe39)
(br 104
(br 118
(pk 8 22 0x2b21b17ac2be49374c8096fc1e3e47d9e3a91242f683c027f62228ac2cc9fd8291fd06280c0d4c8072ed16b654a82ce2a38a7accaaa3ad69462370ac2752ba607e470daad15369912b5a069b12b106ffb3bc09fb314df878921629d1f490e3ad5ad33ad4c56787a9bed32c3dfb2df82da528e9bcab6e311be1a2ade52aca8721662be2a8527d80c85da5593d8686c1f7f0a595ef51d1264a6e068744ab2ac4037eb4d13a4fdcf14bf604cbeb32895031f664b3d868afcd9)
(br 123
(pk 8 26 0xdc7b35d7c8b669f1b2a16b1eb2f90651bb47d0f72ad11916e3620eb60afcf5491a4f5465ad8de9b1dcca07fb43e0ca7300fd373d0f76b05c37035a53425704f07e1bb4b3415d68e85bcd1dda50e81ff601a9bf8c49658ee0bc48ad9abfe43e51cb77a34f119325d45b17c669b9165619388c8c62bef95a519e7c673cc856bd56d5966a78ff6e73bf4eb27832cfef0b6724d06a1a63d35fb18c3ba08919414fc51bbeef1d0f46e6d87e3ff8d89e4630c6cd949543f2f9161f035cde389a99093c36cf650ef964e6fdb278b6fd2f9dfae61f2540e0303405e3f599667e98de13c363b95c8b36c78951d313bf44bbcbe0266a387d7378e470780fc770b)
(pk 9 36 0x1959a66537580d88c93456ef98d37fbad325bb11de302bfd98c6e3d75f22df27832890772da10db288918fca6e94162d8bd45e77ed322d955df1f69d695dfb7074fd0588ed3119880d8f32eca882d3b2661f54fd2649a54afec2b059c7ce75db803fea3a9add9f7e7d695829fa6da31f65bbbd5b967500fcad467f7d6298782b33690af6fecd29e4adc60b07b2dd607f6c50ac1565972b321d79be5a359cdf118ccbe76568ccb3ec3760a7e8777a74b74341d06eeaeb05697f60b2dbf88a65e57c8b5e903c326233a132f469d3f6ea0bf1bbce4fd9fdd6da395cdd486b2ddee73f7a49b3a5f78e3af91d0782c1c0f0add69add88dcecafe435a144b6ecb52cf3d460730d694c9b47a7f36f8681766568e45cd104cacd558ee13d93d8f4cc50d8397ee2f59351512cfc8f257d4077ec0c9a0d0956933f247079354b3c17b5a35)))
(br 96
(pk 8 21 0xd28edfb0195a9b8b626e470ec1c9a2b4526f8ee4455556e7f933d487ce7651cb8cd2caa2b3c0e67dcbf496023673b2aeb51c3e649dfb469d778fb67f7c262eb8d3e11ccb1f75afd0177c968d49f38f6b06de418ff672070e99fa51bf94c1eb1372e84a719a551fc656ed61ca5405aeb6b25549fb3f79e07442ff50f3f6519fb795e20b8dec11ad1a992d226876d67f0db44e34509571e5b5)
(br 130
(pk 4 12 0x22c9570b4a26e5cc91c8a3caf28ad1)
(br 166
(pk 0 0 0x0)
(br 114
(pk 7 23 0x1fb4d22d7a532b78e95b6b2e73c1d8d7399b2c0e01c38a30d807eb1961be526efd875a505b4d5a3d332b0af6fe415f96236e534dbc6eadadce8978ecb330d9ad9549a515e884695ae64b01ba93ead0ea6ecf255a2b9012d9d67265b45721d5d)
(pk 9 32 0x13cf1e94dd6f19257a31b6e5377b2ed2ab9e711eb27857d613c7966f72a8e1dd13307dfd56694a92d342381076b4d2dc9a27f0b06b5cc9b2f7c290edc81cc40fddeade71465cc68ca87f3ff601f451ae5c0d26e28ce42eb2a668d63d3f778e405b79c593d5a4fa9ce192d30da64478ac79a69a4553053e662e3d649925ca99e78bb1f88b7ae9a8c898fcfe46f591f84a2ee9863c106f7aca96bef9a505d83e312a724b70e52a255547d983b76b714e48732dd1d86e7d6eca4aa3ed96c9228e74a2eabb1931e99d2626dc56d9569193c909c694f38f1cd05aac472d68b196c7936dd9560f7ca8c070586e53591eb2abd0e6661e28a5d2b04d129b2f95cc4cbb4ab47a294bb11c3775c5695c963c45eb04ab2994599e7996d297cfe546456926ca8be566f98ace8e51fc67f59d695654cc39e503056dad368960a64a8c9551ce78d3eac8e55b34cbd61c8aef406ef9370d336928c194b5d5b6f38bf64c9564f32aeb0debea34a07eb21d778a373b2cac0ec465b7878b923d67b44c93891599bead55a8edb8e5d4069bf902e772dac069b0529f7c0fcaad1cf266d8a8d5e989fc51bc6495592ccdde9f))))))))))
(br 159
(br 166
(pk 7 20 0x1b31c1466e0a90c86996388c094717ec773ab47db4c955dd73156a2b8b754397b3956af46f0e72a624593eaf79829556aab25488d1d262dadd5e6af2fdb47bab5a955320bb7823a4266fb18954c89563ac7e4228afe22855632b)
(br 172
(br 134
(pk 7 24 0x56cecf4dfd9648b51cff720df920da7c7b5ea6b243a711ee34cf0336d69b628e44fed632515b58737559655a40dc5da5cbe837032951fced7c9459bef1d9664b767d6945b6a5738c67b51dd4cef887ca4679d5cc77943945d5)
(pk 9 30 0xdadd40ded75a395e94933fb5c9c6675931d6a7b16aac37d8c0acf793c84a298d06c73e3963aecf26b1f679b249c7f18dbe65a16deb6b06d38e463cf3d6b792d493cb59558246bdbc6f160a79ab37d0ed4adad32228b06d36554cb52aacf3d5b588d1c306376a6da94829c769118a43956cf4c917e4f6f18b4ac99725634da2bc5a8eab2f829dc4db3ca76f58dd5c667bac6a19cd17e4ea7d03d8ccf1d116c73cad61c7089dcab3ec3c4c924ac7958adf23931e2e50b5b5a64821c746aab5e8df959a58f4429f2847da05ddd72d12c60620a696845c79c919b74c9f22f9994d363b258d7e053b9b624231f64dcbca81658cce0b6554b459ef3392c726b8c232096b52876f51f38e46cd1738731a3394e4fd8def54d4a0de906f6b34a9c825965d127cdadab14b19bcab89224477eca74946f5f1dcb2abca80e9a4d378fb69cd8e70dd9521163e236929c77296a527db5d792debf025934a2c7738c45d8c7db4d8f4da352fd6ad17f))
(br 130
(pk 1 0 0xaf)
(br 190
(pk 7 21 0x316a55ce99377ecb9ef892c7d2b761d3382c72e70383e694c644a993248e9a0fbd32b20ac626ecaeab195c4a9576b528b189e0e58e3457392649be3cd358c648fe893271fe98f7ec3fdf1c6fdb11171ae9)
(br 170
(pk 7 20 0x9bb181bf2e1db5c32b9a61fca4a8cbb1b55952bcd395c944b2b0c1fc34d22dd321d94fbab392d28b21c521d920af63d2a392acaabc8e7245b1a31fa26716c47254442363454fc8c1c6c4278da7c4d968f70de2f4b4a63d79164f83ba68d11c6723451928d594464411cb34e9d8c4dc3e49c968b4fece41bac9e558e6c629d137d3f22d947191c953929f9934c46cbdf)
(br 177
(pk 5 8 0x8d47627acb16a5d343e9469d9efac64d452b26e9)
(br 173
(pk 9 31 0x5e9a2c715a6c360a35d416e73ab8cbd5784dff27a87dae6d71fcc7dcd2b82ac9f5e3126bc64fb3a582dd9e69a53a0a8c937a58634be69bce38d4811d7a6e470bde498e538176524186d179bae54d165455afcf3a8c7bd14a6ecae9f934755fa0e39a0aeac9e2bf2cacc816e55e67d2b82b494a6b047631ff679ed6de2382d73e59f149b5682c15956998e893f69533bab449299ca487fb15b3da2d325446caa6e69dc95ee2fd26cc8f3bdc9e23b567e4b3447cf2ab354e24bd299b19fb3474a137676505208a34caac8b56f931d1a8a57c322de8b29ba52d34be3813c15374a2a753655694ad2d78e4db1cd3d431d371e0a2d92ccbb0d70a282567a6c5a82d3cb26b84633458e8b1a93533633c9d4c67188ef8b9cad2d05b55944bb1f24e48a1d904e4bd82b42c9e8932b6466eda725fb38e6c33928a8b00e348a163da912a5b36a588b15b2c823b1f19f548b73df)
(pk 8 23 0x62d4ab927de6394d77c8d0ca396b6ea35aad36528e1f6956886fd36a937bd4cb27bcc234fe549b1a916688f86f1f75e1b1e5e665d146a55fabc532cf15b54822d23ac658c440e2d7ed9edad33690664a732e885b8ac74c5a16ecf2aa9b84727807794dd1a5ac5ab1bcc8efd0b5fb58c1511d93da6996d1eff5a2720883439904aec7b4db7a64074dce316d93c473c7a2364d1ca35433d9e65baaefe9))))))))
(br 135
(br 130
(pk 3 3 0x19eddd52a750f)
(br 172
(pk 8 29 0x1046d354da9536dbbf6d3347bcfed2bc81b2ae8e79fb6af7db58bb948772d1b43bbc3ad1344ab146d79fe4e7ef9dffd841b18ee92b445abe0776bd3da6a573a8e0e3283729fde3644ed66d60e0b0e9328222dec552b03ba3823dc6a4933f6e2d32b39e6acb196303e514e0916acf65df6e0b0e963ef26505b5ea99fa51b733f9ef8231b22d5a1c74c904457aab77d35b73d9954ddaf5299e2967797c4c1ef6881ce22d58c37fd9e5fc28cb56344efd5da1f6545b299ab7731c168d5b7417eda56a56d65596bbe04411df79ce0e5b8751a97c140607e29673d9cec716e17aa2d8a4769f974b703f16c3a07cf14e0996f49a5adb85acbe403fb6a5029561fb1bcde51ae89aa20d8c162d7ede61cfe19ff7df3695d9)
(pk 9 38 0xd530d18c20ed4fdfb0f996be77b1030c031a256f5d45b815d12327c44ba18e540efd96ecf25bd803561e3681b18cbfd456d665d1257169421bf314cbf341b312f83d99b5b2a1baf32da94ce4f8897c144664bcd1a6628d343a7b07bab9d9edadb7d28be53988c46c02061f6d238ad9ed73119bed4ba22dab5d5b5b6e0b738759ebbac69a58c8999772818f461b9c5fdb8affb58db586dd7c8f255e8ac6991683d7cba0ab68894d0e1b5792cac29b6e5414cd32b18acf445d567aa9fcbd0da829b3164f0195c04956de675f4dfd94b6b0e94c9f113f88d1ab4ad51ef7c0bd572b797ec07e71126cb6292aea02d56b7b5349adaef4972c5de6b6bd28bc47fdadfb0fa4a539b2ba6b545a416df30172cd282b6f366795bf6aa19e373641739a5022baf0be56d577d8facf30955f439046f05344c40ebc45796fd6a57517fbe77db7cd1ab3c23cc89977e1ea9565cf2810f53e1ec69e4b4f2479532afe79d8caa1b75d9)))
(br 131
(br 92
(pk 7 21 0x1426248ed7e1d038376475deeab2a6203e92ca6fc92be654a61d209fcc74c71959351c86b6f325e3a35569c5e337dab3234c303bad15829b655e3875c9054a6414a95e75a55747f15a65d62557ed265486c56a9be1b3dd114622e7)
(pk 9 39 0x148cf32bd496f378c63338ed7a865ba994975730dccba4ae13e8174cbf2580c5ff31da1bd8f6fe3da1d68baf3624a87b799367ab463166e5467f2e87476625fcdef9242b57335783c1c6268a5f95c950a1d33d4c06ad2ef7c925bf599e86693b695821d0181dbb09b8d5aebb203bad9e5d1d9926718cc48a1f0e3d8993e4daf0223fd8c7921b13706e965e662531eb4aeb7b578b677eb5c2292333cf78c2b13fd9e3d58567616ffb1ea36f43a4ab6e698f64dc6159df7b6dc765266af07bf926e423d51df7b67a18597bb953de15fa563cc5a6696c95e87026c4ba40262d21e75852fc32b7b8cd507229b585c9b97c5f7b1ace31d9580f01873232fad36ca98b49dfb1e3b1eab40f9e439ed960a228dbf63592a0223758b6d59fbc601deeace31b90d676e1359648a41f26d921922de231d23fdb856c6e03725a525463249aa31bc607e23bc717c2924b35e03f676dc67524df583bc915ef1db8b7598f4b0c52318479e0e2fb495a1edac361cd323d293dabc56cc9132befd1))
(br 168
(pk 7 28 0xb79c443a2dbc8e6cb2a19fec9518a6bf2e83d5a7b112c9ca547ff36d60fbcf3cfd9652bdf15ebf4aea716a92d340a0765a4a3b9fc3667b6f5e9ff9c035302d6f38a693208a329e9b45)
(br 123
(pk 9 26 0x1374d7d12a4df4af358d9e4baf34a69a1f906ac4ac52eb3d636a8aa9679cd19769c48abfabe2f427f997487359577f7d0e32eb1a1d141e2d3445a7b27d1ba565512e16987c08f1d78e935fc07699b7f9209f45a03d8cf3892eef3657ee69a7df31e73b1e39b1bccb1d1cfe0331fb5b4cd38a0e80f94f7aa79b4ba2799565a9b8cae375168f9a636b89c7ab57316b71a7ed53d87fbe4c58daa4d3ad132a6e33e54d3864a9ecafdeef73be36338c5f76303f32f96a387d5ecf6949b9dfa2dad142ac1fd7c31460a387fb34cb1be9c87bd32d1be58c74f1cb486bf60eef810be69d1e192a28daa4c9115857140dc72dac2e1521c6a75038a31680c8b38de5a25fdbc3c7f3c8e8060ef1d951c90ffbc1d64b5b21fbe9ee91d5349675cf568e4f6d55a8b5632c70c0aa9e798e57cca9afe02c3d2ba43919c6c3a65da65f1bc954498e0429e04152f81cc72e8957f4486dc2aeb91dc1baf22769ad809eb3)
(br 187
(pk 7 23 0x9b8de2defcab46af4963ca656e407f9679d33f76ad5493ec9642813fcda60a5d38d368a8d7bebe4dda790f332cafc1bec9374d456982bfa24257f63a1b1a4883d5ed158da69b450287)
(br 175
(br 130
(pk 4 12 0x1f11bf6b9694457a4fbe2d101bc6ad)
(br 115
(pk 8 24 0x34b8f655a611a557a459e48e0afd193fcaa9a532aaba24947ceb3275ab3cd8c3902be26ee334a5a064f7e8aa90d333cd93c9bbd9dece655422dce4508515795da3ce5427abe68b76881863bc5faf12be44af984f0ec32adce436d39d2993cf3ccf5d26b8c1445a25ccb49f26d8ca53a8ce730e6910de6c9e238f6b76dd7f2aea0b79745c70e82b3d4738c449f697be7f029e69bb49251d4eca47c0ee73fb4bd856e307f441f233be378e63cd5b6937325b7a4a239a1ce56c14dd164f89b8295534e303e22479e79a2ceff8afb137071ed3e9955d1cefb3eb40711810be9a0a725a3698f7905d94ab7bcdb7f53f956b997c3e4584f7381b193)
(br 107
(pk 9 28 0xfdbd0faf9058f2916c16e3c8c792a9066edca79522ce308e901f5f2d15e6d793e654f263b4b0ca45623a27cc23ef09bf9ea2fe79e62fcdb93ca6bf89a445a8d57a3f79d8c3665753d99dc25b9428d43a1ecb4449b81ce45b14a524f82d9694f2a0fb1c07dbb3d7231ca49f6ddc604cabccbe1b31d72bd290c7397bd50ade5351ab3cba64bc5b6e3b29b29c64f889fc3a1b69ef97ac7bccc786cbe6635bb1b1ebc41592bcc58c1c0fde65e2729f925ad89e63ef48fd961dda2d6473455cd338922436fe63fbe04f9b95368f837f7d4c55dcd945a35a354735b4fb2aef87c08b99a7d1638ff6a8e4f86cfebd0fb2a6a3410ef9acb6303f16b6f3257d96b46a8e232afccfe4d66168f9e73ca6efe9268b913fccfe11e540d2088a643916b6b5b654822379a7c1b1f235c65df2a6e33afc981fcf5b12f947e23a643e8d11d23cbdae72aef93e694090f54d3e695)
(pk 9 28 0x45bcc3eef7eae4bbc3397eabd7ac35b71db2c8b7980f45826556b3c969e7d4ca87f3c2dd52bc5ad5ab12a873251c3fadac66d689fbaa16a6e99d27979aad6367958a8c235d44cd21997ab3c86725b916d161a55ac6c3495116791c3d9c90ee7a527c2d8d0e48c09fc0a2b9fcb586c0fcf69ba34519c6bc5ada689b968e32b0e6190da5671c7d4d177e7978e5ac6255ded364f37c1badc5675222d8b591da578eb9a35689371372d0b7f4f39fa4224fb2ac6cf1bfa2af020ac73a22d757934d8d9f32655de675c8895763d53d08b32c0a03df63d5009ac798d07e38dec0118f97633384f03f3c7e4e33f8e40dea2d62e96f3547034fe4619ec605d9fcb703f1cbcd426ac6a3bc0b2e794706c0a7c26a2ce4ef5ad9e67f9a649fd29a45a3e7799c319ff495805d4eaaa653932aefcf3c97f4b54d25a9b93))))
(br 130
(pk 1 0 0x95)
(br 111
(pk 9 38 0x1aa1ba3f6f844adce4ccbbf61f259982caf637e9ece36d6d28b68d5149b8a319811abead296e9fb359168a23738cd372bcd146caf92542291f2230de799e727958e19344d9516c168d53a390d92c3ab1937af1b76d61d2bcd26eca87c468d447259ed0c9509b9357bc70f92dd5c6cf6a90ce451bbf28f255a6e9f93116549a726ab884e28375e13b1b4c518170dfa4b2d045557e00f6f1347e8a2b05563678dfd3d11d59436f265dfb1582ec68a7195cbf688365a7b46afd1a3153714639679a22d58c7c9686ca92b3206c160580d5b9f4e439996598f6f98fe731e376dda65a1ce890ece68cfddeea1bfd5fb2bc6ec668e796313ca040a43ef46a39451585a58e1b542db788d7574487fb3f65182d82f78ad1a8ce37d4d14a8be8be43cdbcf3355ec788bc74eb9c72fd2543ed158c9686fe578dbc3110595fb58ea75ce06fc72d567bbde38725ad13d)
(pk 8 23 0x5590e01b19d48c99b618da4ce50eb5e39be1ba1fac6f2ea1ca85246d55cd26e56434dd284ca789b8b7024b0dc9529e984f495a54e66d26e8a0e8178f17605d9719767031ed2b14634a4d24ae4a997ef8ce0e9249afcf318f26ab7d1f4e5256947d1cb38fbdf5f3f85f51d24ceaa456792d56ef90fda623e66d75a0313499fdec0f9351dc63ccdb18a7a279ede572541126bf146862d17ebc2825404722316ad6c9110c7b744de61fff6c6711fd56f27d118b4df2ac5059d76f36f5f0f)))))))))))
(br 124
(br 113
(br 146
(pk 9 36 0x16cdf4d29ecc475692c44d2afc144e68ebd964d5f31c02462ab9d36c8147ce195cd0fcc90388e5529c461d20a25cbb697e222765ac9e8163eb7ce5eb4c70f21b766985b4afd95d5a332679cab64663a11e8c8bb739ca7964305f244e23951ce29a7da16d65ae67d237956a687acd93d7ac340e711155b927257d176c118bd4c92c64b77094f65b4a7d6dedbaca8f606d4c8cfa996941f86fd301fce8a68217ad611f8c37b4c29fb1d26c5038a7c90beacbf1393069979a766189f2a4d468d97c71170a1dbb16c4fc91cf15be2b93538dfb16dc929b9f4a03c76536f86c0df9356d13abc12995cb231bed1cd89b5f654058e72433867dd313a643c58f26ae6a22d285816b263931f2981f98c8b2596b3e90fd52b54c90e81d961f694be358a96694f14cbfa69d3f6047668d044d01d1f25367ec4e73a9b3452cd78146bfa3ab2c94da633fdb6f014d6540ec9e53c986f6d850a6055cdb5f9c90f17c87f122fa9eaf17f279cd42a65e841e7b688c7ed996a69f15e6f69852cafd35f3)
(br 111
(br 161
(pk 7 22 0x7399806346debcb2af67940ca647cb2e117853165957b9e682de99d0b7f0d6ee1ca9d051cef71a8758296f5e23b6970d21f9a61ed8cc3603c919997c96972e4e73b92ba32e5d2ba1f95e6765aa11f6cbf12a4e257937307c885e0cf59a523)
(br 166
(pk 6 24 0x3574a1f99e960b54465f8de151d91a910568d368fda55e205f25b7b2cae28ce74d4e75d6dcc7)
(br 196
(pk 7 20 0x34abf6913b6f592a4bb699b729351ad359578c4f81b23b3d84fc9164de4c57230088c51e8c3b46a28c149a8c6d551c2773576594fb6ecb78ee4998d78f31e78c87f374b2ae72a95dc979b0d6d1388b01d18de0aeb1f1355d)
(pk 9 28 0x9b5b0959aeb43e49c9e76587d0bd225451e8daa46ed97e63c099cd7c9aae36fcc950092a4cc7eb66970c94db66433b36c074ce1255e6662db04fb9cc66aed5b209e90a34336f9ec80ae9d3579b6bf31e04ae667249c16f2dad99f59743246a46695905b6c4eeb2e8e8c73357a69a76de67fbfd3708a3758bf34e3cae1f4511b4a0fcb30c9a63f351540ff460c71dd33a255a2af654da68dbf598ccda6d22382de33d87d351949a6d743460fda569934da189ccca1385350d95c165e174a24ff34cbc62f57a282cba2541f8985d1309eaa5f1f0e390fc297e2aeb607d7c9c5d697989e742f65f25a32c811e6cbb2c72b87997f481592a8052a263782f1f146ba638c757d31184d55234955d94f4caade32ce58bf0c87e38464e43a39b6ae73f9895e4934b5a7cf3d22a97eaee2e3c4ef2e05e9a66e1d46ba4a10cd549ee72bc337c0b63abc17f2e5393e57285b4bf31cbf142fe481b2f6995f0d15f6512539bc5ff30bc993a14b2baccbc4ae6daaa28cc63d2d121a6f8d5e78cbfb780faad9269d799776f95))))
(pk 9 31 0xe79a8a0f0d9554673750fc509d9352fde6eb0766cdbfa0ee54e777e5bb4a2d5c95e286eb36c49c9550f2fde611b1e1fd2519a54f0d30c8b63c866f2ad8cc721f5975c2264b6ab2a69043acae583ee718e4665cd20955a5d181ef4a543d636525b55d6447d724add18bd356357197ce4e17807ff16943e71dd9099beeb58da234a1c6a022666b558f691aa589535b924d7f608d0ca358db5c2078e8d2919be5d05bcc6b58ff64d50ad47dca8981faab24b13b2850190dffb2fa688b19b20a7d3e2c9db0bc48fab0756b4c93e1f2f6b65386caa65625822d95dc25fbadbb19364c374a2246994e316d0fdcd5a5b6d52fd64a32758c1666e9196495046ddcd65b42bc61851cc9744515d69d695b5872595690c8c99972e72f9421bc9eb36eb3235db8af3a06fca303edd81af5a3446554c992684c987e519bbd2837525b707e22a9ae9cb99b85329fda97f3829e99469423e739d9ed6359f4e719ed45b465e68cec3d386341751d95e483bdb630efcc2ca551728f7ac64878dd8b7fc92f3aec8dec79c9b5659cf631d7c97d31d0e178e9c9d1c31c94a89acb9c89a365208510c3dd69a83d7582e870e8de0b0c9aed9d6568ee8f9)))
(br 125
(br 106
(pk 8 23 0x45db72fdb49556f386cbf13664df30bc7aba0bf9fac8b9126ed86549cd1e97eeb1786e86c599517331ebacde36cf50c2e7585059ce69746e30f4e31337c16eb0f21b47a270a6a4dc9a8626bd61d918f31bc69e69b9d66b0e1671fbacf4ca1647e07a6aba69758789e6eb16f6e3a0e028821dda1cc980c4e2ee54165f8ba7ad6c9a5fa6db5955722d785e9a83ceb1347edb22db43accdbf334a07e31b6c9ac334ac4fb)
(br 155
(pk 7 36 0x6603b6e231f69d3eb85a18ad57e9c335a289eb37ca49514f5d11da6b50a07f9b4b9c0469158fbcdcdc367d33254ca76f1cbacb73b6eb5222eb120c2c9a0385a6e45d35aa719f4777383eeb7986cfa0b22876849544b44a49c75bf6870a93ed316da4192eb9c45a2520b2dde6555aafc028bed88bf5b4c4e9a625bad4bd5a41)
(br 183
(pk 8 31 0xeb2bca3658fb7372dd113af2b2a8d6a9d6953d5ab6c9fafc0bc79d64de615b312ba79cfa1eb8c0b0a1f606ce60fb23f1a1c23a32bceb5717e5a68f45b46a75cb80cdf0ddc21d25b6f63c3dd50588c3d3b3574caf75913afcc9b958b9250658f1f7ce354462ed2b9c6ac5c564ab9c442cfa1b6916c988a265f8ef35b47d8bc1615e934f2a2dff2e0f8288da568cdf06ac9e3b92adadbcbf07c9e3c9d1b9a67a45eef94223d1180de61b3eb2a4ab497eebdb0ed9565b4c51a349f79b5b2b97eda3edd6862f87070995ec78ea1e88260b73a7fa5b792a87e71b5b09afc9f79b44825763cc537)
(pk 9 37 0x1547d83ada5d0460b26d286e5b8d5d2bc4cc964aa29122eb644aee534fe814ee0dd5cd3b64ef5838411b9f82227a417f606c0fb5fb26d74ae3b87df5904ccbc2f625f83aeb1368c51b425bab42645c203858440b55a211db9486dab058983f3c5c0e9360fcd63c8bb32592b129b07c4f43f6991574bcab538ee45f69ce7d8973adbc8b9122e4b4c8a525427955b78d66fe907d77575797e43021b06f460ed1caf305b9b697ed0ca5a12a50e97e624168c3ab72a3ac5d1375cd1958bedc9a05a63b9f5a3112746c1b9f6415698b4394a5a521c3e5906d19ce5ed28b82c3c5764ab2f9c45c8ba68291a3a62cc7db4b9466041ed50ae0e95219df96e4583dfa02e6a4bb5cc9572e1bb4da5058d3152a6a1fa1dadabc77f1f292a0ead219d8e14383877c66dc160f568a34373c6857ca7d88b43d527cbc8771845c8fca0a0f9603b4a03abab43bedcdbc48ed960b6a82a49170514a23ad5a63583dfad56d8093ed29122eaf20a2467b596224ab4a0e9f60adbebab119e95a0da1cab34c4bf1e80e930780a2bcc46c7e924b69042d37))))
(br 122
(br 135
(pk 8 25 0x106cd35654aa26ddb44162327f1414e3632ca97d0eb24ecaa4f03f0f15ccdf7090616621d4caaf6b05b717e9a13ca940d2dc3779acbc70e97d3651c273437593339facbe96f5e24e136d0e83f117ac5e4aab813272fc06caa6c05648c1627e47ce1d03f220590d098eb2c37064a41b4d83f79ac8502b4968be2140cc37382a5f82c7623b4c7717a0cbe9a89a87839061dca6572fd95db12a041e73b33d)
(pk 9 31 0x14629058232715ae67e83b24688d355dc26a9bb7c667a09b6b2a67649507e13afc044d7ac86830588c3c0f7be743b39bc64688d26dad22b58d3f2e79d0c9d64963d09fac041d664341d28d9cc134de1c77ee778c1d9f918360fcb919f3f08c793aa83c0f1874e9053f58c0c9a978d31db6bcd650da2576926a4e3d331460307b76dbb3981fc5cab690bd37451145f29a44c0dc9e501fb487446565bb6c4d966fc386e538461eda9bca99488559a14bbaf8cdd27b782387b19953d09994494583a8766233057f493f64dba187536da3d2fb2db6d33f02c4fcd3b97e55a0d3a3d5715c5ed6c2ff1facb1b6f0091594d09e0a572fdd65ff30abd226c986e52cb552be579e8cb22f68f9c0a58c230b41a192ad117e90888c95db09edecb5c8ee576d16f645f15e549d5f9b42795146525fd1847cc520be736da4f46627d64e13016976b2da124ad06e705852760bb1852931acc494d1e96ecac31242617d613287c609e3c8cb91dcfc9c0fc13a3a2db78b86d8559665f6de021170aa51f8097eb228dc29d43f59177980c4e5f83c0451b27ac64486760506749d6770ec8cdf1d6a5c21645c47ce17c44c62f4dc0b064df19366f82f453507))
(br 107
(br 155
(pk 8 23 0x22405630cd4e18921514f48aa4ab121c5c1dd4c952f14ede1468bb1cb18382c8aba1be04c9e272bb034a563059a6c8de1ce2e16d3e657b26ae9652a2aacafcd21e0e444a81edb45c78bb9646018b7b34166393981d994e5579912c4d281f13a407f5e27037486b2e257c3ef9abc894a91c2989db684eea60b70f25964b2b93588cebd3f6de2392af36d98e9f14c3e1a40b256b65912af43c593d9535b627225f8a401f6d3e552f86596af17d9194a34364f56a8e6dd197e9465c49a5e79859b6d2d5993c5e0fc555251959238043e9515fa593c8c2f15abcaecb254c759291188ef337cc53e17bcc772545b138a54db8e0b09e71d464bf6dc53cc56f244c64c94c4e3ea55ed37)
(br 106
(br 146
(pk 7 22 0x6d9a2f27e49481fa64aa17d58a507acd374a2de113c92f1b21d911cbd61bb63e82998c31f0ed98d96851557e679afc496ce8cd0a1a35e67d68c3c07e2089ca653b04c7298a12b6512534d55b4f9930d315a3649895c85daeeca7b2fc0e6db6d92212ad2b4bf58f61a5fd934ac7b2cbf2fb71da1db6b67d2cddd5e3b95cc47a0f4509cbc07fa323)
(pk 9 27 0x4e0e41310c92fbec6f369f4193a5292081d0714a33ec27f32b746b56918e3d07b46d2b58d3ad065bbf56ad2d2bcd723db222e5ca9321f64d06dba094c4bad2b1eaf695a8736552ec5697888fb8f5787da936b243dcb230bc7db92f3236ca0d956ad26daf2cafc362eae607e17dc68aa527d91b9235b6f951dcd4611c7ef3694c93098bc4e578b8d395e6444963436d227596ec45faccb54944e71559557412b92b531cdf45cc4cdfaf33cef4f3d31a469dc452ece4b2d8c8bb689c528fb13eb114bacc45a467ad84e461b592d6c67b3403f695561cc36cb0e954a7448cc3cc36c9e9058f2c9148fda1596ecbd12cda307948748227ca91759638cd7e0f40fca6658f15cf289c37116e639a6d788bb1d8b22f99a14d68c4e62af20bcd1744aeebe578c66b1e5f22c1ef3da17e356a44a9963d5e65ad45b0f3ce6d8c45da72f96b21b8363eda53deb86111f4db644144af97fe6025b18ee07e4111a2b486b221b932ca9b6e265beb1b249a58fce189b648a452a5965eb1d644fb10cfb4694ed28736543ed2a33b2e4a2e1b9e8799acab8db245c51b3269e84ef4f34abac35a2fc9b9db))
(br 92
(br 146
(pk 7 24 0x1771a43eca9eb6a651ac3325a52f665507d8e8d02d7d5a06f4cd06351cbc4e1f6dd14a21b3d223d584e44bf0bec81b2b235998e9a5f6d0ad4dcd463b9764964a686853b2d281c9d96ad0ac4f7334afd56db93009498de3d8d33314a843bb89555b2da3d2fdc227db09a684c7c324bebd96072314aac1b63da47c95594c88811563fa3)
(br 161
(pk 8 19 0xc94ac5ca86c8c56e5c1b596615d5ac6cb19e908d653ab182c46bc1465e3ec0963db23158fb5cdcbb6ccc5b419a1b505b4a11bc731895579894d15a5cb861065e51b2c05ce81fb2da1dbeb219becb5f6518895417a178e6574a5bf73731dc21de4964ca9163ee6e2ad76eb25d90dc3960b22a3e2e15caf62276949cc7db4b6e434da1f57d928c57651ae83793ce118e872cb21f8bb9b8468ba3fe33a3ecbf737624f595761b6949203f1f79657c8c853b31f6b2d28de5703f77e70adf9c207e397eb431bd7328dcdc3c4eb1f6b191beccaedcc358edac107)
(pk 9 30 0xaa950f8a32b8461d5d3ec82aed96db94f2a45ab388ad6364f22c772cd782326225b554dbab85f8f13af1209064f2a5debca65fcd17c1f6b2ba8a5772e5322d632fc1fafda962693991645d1353b4ae531b19513070f97e6494c82c37e04656c8fb0be64ae435f0132a51934eec9e595d31d630f97e276657b12699809b737c3602b1b9713324cd5a532f5a80e519889f48366900d958c1c897d8084cbf9225515061d7097ccb2bc9cc78f83bc7d187b3e88d1acb0739bd595467646f1972f293880a18982f2fb4b68f92da3311dc4bc798f712098eaf2b80a644e6dc9ab418c4666becba62c7a2cd259129e562e0fa46cb2ba0d6407290b45c66f6226fed32c0895d292cda2769793d6163c7d97584eda11712572f88b551dcac04bf2ca55c92af2ad231d1786117cbc69c363044fb2307db)))
(pk 9 29 0xbc2e9f6596571e0e64baccc4cb27583904e2ab69254cd347ded895532690d971775917db0a3d8949d9c70fb4a8a75bc230b12b3232ca3d282da1b357da8cee67a066a46af1313ea6664ee5ac6b9910b60b325a55cdfacaab43acb12b077216c2d83b46b2c7874112d8c69d708ac36dab27d648519674a461463c4a4522f0b1f41616d93326972d370fb10cfb4ab4662717e94de6bc5a4969a43b24d22078bee407db1d7b6ca94c9803fb21f799f534e24c952babca7a2aadb4770a6167b4940e7d05565fa4b2bb697b2c8ba314c95798eeda5765b47953cd881fd24abcd5e9adacbe485e7a9b95e2623264d8d79a2bf4963929baf975a4ae4d2f0b67a2f9736488d2a17c5e4a15c1907d6137192463d1aecb4b92caa0f6c2f1379baca745db60b96f051bd8ab1a0e446b7c51717a7416ad4b78f4baaf75bc746ac9ecabf45181ceb9b5d83f630648fb9711b6a35b6f3758a4332505c32684e350dd6af695949576b231b69547720b6f7eaac96224ab2da4648bd7bc979878a1828ecedabc7a9ba987a4a9c56a831dd1a4b65534dbe60a39aba4d26627d93b6f3f01))))
(br 104
(br 168
(pk 8 27 0xdb37e916b1be27d23cae2936673406456638742e58fd854aac8f63311e8b0fa6c52a58b8396e5dc9bfdac96e03beb765292992538314bf61b2fcbe7b6d4494f7e8743c1383bf463684170dc0fc168b8bd343acadd99253e484fa24d82fdd83f924d564e48ea1c7d89aa922eb760f91966627298fb294d03f0a53d95e5a3a52c60f45c7d86e2b05994bb93a7e1f79bca8e550bd2a1b3c7b245f2c9d254fb07117669ab4a4732d068bb920441a7431a6a7d3313a1c1dbb0eb28ee4129324a65bac628793b609f2fa6b15e6b29a9b6d80bf4dbf3b70cc1c36d292a4102c36ab15a74190667b5be579694190f94e3bb6839fa9a4a916536d1bca703fcb2084e071de49e5540bb18a73f271e1c142b6b65758cfb075e76e2741dc9db3d)
(br 180
(br 106
(pk 7 22 0x7a0b8bc74868c6dab50dd0f634d01d5c0be84a62dfd1d6fcbc1fa55dd174487a0e31c7405cec8a928d1bdb7632c6d28bc62177d3764de68cab1d7c3ddbc91880e8fc6e0fc072f4fba49b82783f2bb7663641b81d3511707c11963aa407179969aaee7b03fdb8e495fa529cf4890f6d97e5f01fc5c63a6ae5c0fc789a83df56407b180f0e03e08fbb74db987a4d4fb)
(pk 9 32 0xfa11767f6590a6dd4cd22b0b6ed969b98eb18f44dc0a9a8164e8c70e5e4d5fa3f6d8ae1b3d02d7c09e9ad90bfd2c7071a636576953596532fcbe2394e9b15c9bd90f4ee435121351783855dda16eca4b23ddb98e51b758f4a6db6cb31dfb1d1470f05a690d6d80cb768564c72994956579e80a65bb2dd34a72bf62e15da56eca6dbabc143a539e97e5f594cbf4c5fb659f6031a6e5e4340663ac69b690745ca60f0c60c6165e5f45cf68358ff658df43a62fd6ef9235b43d794e7afd8329a0e0a8878929de6af1f613d52829894db76ed366397e5f0bec99475324f86eb4231c171710eaf29988fbab0ee58a731c0fc3bc916e268dc3b760a629b1ef925321d8e5f80f64fd8eb6cbe8bf8c830fca8b2db071798b92530f13f61ecb26fb4228142ca722abaeec7814ee9b8bb6c0ced0ae7a9b9ccdb957a4ab4a0e8726e1eac60c87ab703586874d6d4f5a87ba48b91c07af01c0c07da5e31d7c2dd5c1663b2c3a7d89ba6a18d34c73db0d0eabc0628d1732876b182d25a13da75a53d26bc92985babd9312927))
(br 192
(pk 8 31 0x7a6d0365e0d9f70e0a5f90fa3594d070dfa28b9a7925f1348c3baf01f2f28438792a0ecb38a3503f2094cbf594d695ab4a45527ef929a9a60fbcb953248b63cab7272cb29aaa1eed0f6f41b0af30f48cfd878378207be9653521c748207a9b76525183a0dd0701c3dfbb71350c4b0edb3224a39d79eac9049a94b92f51a64e2554b780e141662c7bf40d5e92a5fbcda65f0f7694ce4e893864f1e20a0e727f5328d41bd12a8a37ec1edb88c9a81993c5b4d451d1d3f00e513e8b3c764f3b117955e96429a6821d316d32e8de69902b5617938057e63c9aaf80a9ab24b39613509e054c13e56383c0253294c9541e68c6d641b80ff61dd1392724bc8b592bb7653324821d312a9e89aedd37)
(pk 9 32 0x591646dbb4e93a1603b1e1c0387acd8ca621eca0963e49c958d6535880e3a36839f64526e14bf2f80731d6482bedaa32c15797e53438fb31292b8749cd3176dc0745c073199253193c90789b17dd8da0f6301e1c07c129369644f171d0f60fb71f7e41054c155e9b95da44ec7be244a8358d17189171e05bd46be28c14cb532b80c3ce4de80eb180ed8be539a0c78f68a2eab01b22fafd3532c3b2bfcb49e9a72abbe94cae8d120cbc7e4828373a5f808fb0f76e03fcaee3182bc73d832518048cf307c3ac81efac1346a431f26383d0e025f82fca82e94c88d3a3a393e4aa1b1194ed00fd155b1ef32f832525fb6c05e3878e95b74d4d43d0b04637fb0bd649c07e32b3acb22c3a9b4b799792d2af0bf6cd6dbcc138756e47ef1db4ae0fecbf632a146c1b8bf95f2055f9fb51c089f724058e3d8f7e3012b97db43c9ad2bd27c1eaf6d1975e029a236dcf27de54abe497e27c9cda14e49bcf463eca6a0e95))))
(pk 9 28 0x2fbeb2a5573727d150e2207e9a0f9357c445ff307e8c9a233a2f89f6caf3d2c9c6c407021477ea3595550722c041e649780565e474a621c2f27d2f24f992c346f0c65603d903f5c98b30d31788d12d129e22dbc9caa7b05f4ac8cfcb2d726494c6f2645071101c6e0dfc84df58f4d17f284d924e09c2d35b6c7bf5e380da2aa6963c6f9b09eb413d35e13ae4aa7a68917cbe265d12a60fab8bec4f2649731aca8ad943e5e110bd1be5e70e51da14527c156de625543b47460b98a62c968fc879e4447ae332810f4c405e3ab43e0b55b44957c49cd957993e3bc92341b8beaff3a205b8c9f558a671b33925e38d48d3641c7183cbed131d5ae48bd14e4810c89a956279ac83d124418ec97da20f5698e53450c6162256439653e2301b2cc40a910794d125b82dc263b42c9e3e9a80e7b29db82d9737b6de53325e30f60ee3018df232cedb44230f4d43a27fb))))))
(br 168
(br 112
(br 121
(pk 8 23 0x5fcf1b5f67f7c8b25b45fa27e0d4d65e072a9fee2027395becc48db77c9a6c680e1f53c79cf8a5913d50a7642f3892d3517bcfa0d5aa8d6884c1ca70594f0a2a8299e222fe736c1c9c4cf786e0b29609f60c6782e473d84eef8aae17cfd8d68bfc46c95ca7a7535146d8385672340d4ef0f9789c995c7afd0585e179598be71f7ece05c0aab82a9e7782e58cc452c3fc5890969bd60d6413e7070bc0e05b257d53be062e0924b2bf52999d78a34f60b27178e7f20b339ecce691605e967fcdea0662e7b31c1ed1ef36e2bc615fc8177d4ea0cf6fde791703c9)
(br 161
(pk 9 29 0xeb54f6170641a877e7b31c1720b864a3f4ef2d6064e63b548b571ef761aa7b0b98f251d2bce4673f5155c883c0b8bc73e7920cfbe29ed9472ff871c91d064aa2287068a7b70dad5e48cfe43a4e0e95807a213c18fe8b453e8588c3335194fc99d97ce337099c1977b6eea0e538ca0323a0b68abd0cc7271964e726df93c9bc6707376cf57e4878d4f117f91653e481e283acf33c199555b765c1d6383f92cf0f9c9227b33c0c65c6e4b010741af5118e4bfda203011125a9e7b4cb38f616750719d0d14efcf439c91d11e522a2c87b70b5e58895c16490780db71199d0e713cc3531979e4581a53b84fadb82cae233381f041d678be74e5dc90ad9d9e2322f9e702e03e5d515aca3bdf3be3be073a2583faab5b705897c94d19839ec46f2cf838b8cb41b44ce45b6e231703c49faefb2a71cdaccaee735b99078888c074b316029a659f5de4fcbdad94cbf2b88f3cfb0cb0777cfe9956888413ecabb4070b2fc075725b4486072f6dc5117338b06d5751ca685)
(br 166
(pk 7 24 0x161c1ca77ec3adb143ef3725fe08a6bfd569529ee2eea1bab01815c4bf11cbf0c444c463eccb13532db6adfe23148a4626ae2f189abd8bf871d71e29301f9201a47c52f82942233dab914a657136d7f8dea80a22feb9dc4adbaf167f15ebdd5fef38b97c0623c31141898fbf22f82b45b492e111889ec3a26d539)
(br 102
(pk 6 21 0x96ade9d05b0d0d916c111a64138cc0d5f0d1705da0ba6a28d47b64693568e5df0befbf83e4f6cf)
(br 175
(pk 8 21 0xfedb1f6238cad5ef1799708f3a2e0e73fe87577f6ca4c59aff60de0a44a6539049f44ab5351c8c71f83875125393ecacb78c9ab32973bfe190c175f63f4f30a23b64d41d9cdb26a7ff9998bd5edbdfa879e0e7db23b40e0d5df1f6c34f6467e8ca650705db228d4372eef9ed5eab0f8e60d81c720433ea961f7e35886cc1ccfe71fc453500ffb67bcc446e9deef91823e79280e0bff9fb26bb7db02a58aca5)
(br 111
(pk 8 25 0x17abfcae2f12d3535047ae52f86e99516058fc3efdcda653a2649ce2294ae5f9942a350c47aa0ff0c2c504fc9e76dc4d44d9125a465ffaa4db97ca1f5797e861157bfe287f0b3257979179a455f2b1aaef7c4a8caa4e1f1bcbf4697c7745dfb4df9d66b9c5e4cca4726c0822139993e5f9499faa1a69553519f3bfc771344b925fdb0e3ca0365714f2af4de48e48dfed1745bc9f32d1e38c0c5fef867ea4653a2fb3ea725de271199bd9d498886726e77e997327c521d1e21d9f24cb1705ea8cd963ecae04064fa87456593eded)
(pk 8 25 0x65329f6508740afbc8bf3d6b29f43ed4245c744f979968f3249d398a45239ce274fb05904ce22d5608e46dfeea4cdbd36f66508c5024d1c80bf7f64c8cd1615bbcbcad37ba90e685e37b88e41dca3be4bbfda25de4c44133ed495c6f94939b5b7522cd3ec7fc5ca77fce77f087d95bde45897eba82e3a0ecd8ef2775e49348bce52ce7255c862b0a33cfb2195babfff61f6fd9179d82390fbea4dab94a724a6cb758b99652fd8824dc91c9106f57c52bb5b0dbf6c34fee49fa8bbf6af73b048b339e5f89bab3dbe411726133edfe87df0ace3fa13ca57f2029d0bf924b031df8a266195a6a10dfb0a528913816281634e23cd35cf131dd7d84e3aca39f2f88efffdce9ddb)))))))
(br 100
(br 123
(pk 9 38 0xce609d3ac3593dea355feed0528d77a2f5cd561f27d3a1d3f98e7a4d8d4cf1eae4251b4c34ce68a50e7fa3bb27bfca60c80ce34ebc6871ef507b1717e511e2fa6d33e47237bbc7a950299ef99a8b852bfb2787f3d26ed257f4f2be67e546a17a2eca3d0fbc72bff8f34ac18329d77f3b4430d1fd9f90faad1aa749f68bcc0e4afe9fb5f1924a875d40d1593e1f997383df272af017ef7d65b4afd7a8ca64129caa07755786dffe4f252a6c9f1caeefda248b0ebce682a938bda27ac9f9618493f3d1245954f3fd03f45c16ddbbdc3e4192e41c52a74e368a350de530daf1863926e564f43b8995a2965cbc853fc59160e2629bca54880e47bcca6415c8112a34a4e5f4ea2419865d7792d0e793941ae59c32d8e6727d526a3aafb550eef6944d5e6632f4aa61b1e875b43c7d086afb6b279beff29b87c88f0714c3279ef22f9603e8917f1c03a3c742bde8893e552587cfe4129a696e4359602f1c194eabdb40e1d3d01a890e80dcea5)
(br 172
(pk 7 25 0x2aea527ffb4d5c856de1f7f9a95044eb23606de6e43ecbce6a51c5e79a31a89a15a20329e35a1d1ae080b9fb4036a55cbcb8c71a65343989c5efd88d1aae52a6d4d3964f028e34a910a4a3e8d92e4bc770537d123ec3a287c653b841b63b28e75417ee40e1e7b74aa6db556144ae59987ffecbe69362e6d2701ce7cb2790efdb8d1a8adabd40aef46a8b8fb0f)
(pk 9 31 0x2693b52bbdb73fb5413f7e89e6af051382c0e8ba6d59979cdb8bfc9a943e02d5038f471a3cbf6d78e1d1398e53a5401d4ad54d47207d94fec9b170e80705138a717147fa1d33db1f80e953f6ef13e9403b3e3fca791e383fed3509545a4a1d333b80e7971c68fd9c61a24e37094e091a8d5959cf1629fecc13efa9a532db41ce429837ef3cb273c8cfda585e1b022bccc82ffcf1399e7d8e3712b99cea951350244ef45d25324a8ca6c13379015599c964ac18953f81f70c9b17709c58c85f201c8f0bd4ce928e4ae03b70775403f92dc0ee35588bfd3fd299c519faa10db6948321924d619d4fd4d73c55579c46db4f3fe695fee30ad6ffb14e533c2a3fda560c7efa82b6ea1fae61cce21b3f65181fa3594e3578193f4b1350265135cf3fbf4971a80f0e05290de5b54cbef0e836257c875744354a6aa1d1286e8d44ae54dfb3dfe054b5278a52a33f408bedbb54950141afcd58b83a46aabb43ecdb56a66daf08f7965d2a2e8d55e1b71d1d4b3635289af934ba23c82a54a6b9b44b7778e7f66a57fc6a8309ae8eacd9de3ae7137ab171c6fd9f6990f)))
(br 131
(pk 9 30 0x8707431a6a2b6509070e0d7df4d2b67f989acfc2b22c1ead0acfb7f106564aa6b31df452b294559accfc6158040c141ecf4daf13556a6dc42b6158b98c7b75bf2fb4a5714a14d324ce5b9df7187729b70f757ebcc9b01d0e0f18e2bbe64b3cce6b0ac0cca95569c400df79702ecd1a4480de737b3cc58895f7b58e954af41328ce3a62d9ea603f2b36e6e83a07eefc33a9992f30da6dfeaf3e8f74a2f94d350741ddfc90c6f30fb9b679165322f39420314d2a649c7f7e44181ee5f4a2b16e7dacfecb23a33cf73bbd95aaa59608ebeda2fc18a1d28955f895ff14e5793f5bb4f121acbc91a546b15e61cc06567fe7819229f61d725fe5f92baa135fd874a40994cb73af10d17fa533ebcabcae49a5678adf9457112acb67442bbf65b875e7a561a526720bbcf1c7ffd99e0c073598695a1c8a24a9bc70eb4aaf7fd580e890e80bfc071734ae267d68ad52ca298eb540efd8af0ecf368d9a5ef9b2641d37a3567b280d92ada565f28f)
(br 161
(pk 9 32 0x95007cb329589538aacfb8a3919dc7e41e8d55a4f9b5bc82d0e2b274871596fde573ec255a527db48253a253b4659ccb17d13cabc05df6781813a2ed6c7722dff1495018095c555fe8b1c6d254a55583c45018b992cf2fdb747c19e5b72ac3c720361a4f9fda56612adb9c556caf1d0537e96f5e2e745c1eea4781c7d660331c744a8acdd99ccbab904770d94dfefeda07e2dc5794efc9a0e2540c4a9bd7301f3cdd82fa25509c1b7fd2f93440eda0d14da2c9eef87c4d1bfc94d95fdaa071d3c9cb856ef679dfb6bf2b72aee6650733af07d5bf9254ca66e5c632712a374cb5629e0d0177eb4be59e8d5d4745645cd6d532838cee60c7e5940fc619e0bc5ef43ad2b62526cdf92a035e68c82a3781a8d8bd27559fc6faf7f9a5556384e6399a7ccf255df014eb44b6793bd2a5716c3ac9e35b1dccf92bbfc95e287c565ea99549f28c07539163887f242fc0ee765bbc365355a69995c9a6543fbd43b6b5cc14568938d9e4fe5b49fdb)
(br 166
(pk 7 26 0xfacbf2ef6d61d29a243e5585015abaf0ad3e6dc353f56955a27f6de29c5fef32b7562e2ba24a781dfb4d828734c9c401e2e712543714c70b62b0a2f62c4b31e52afd9fb7d03aac3e0eecb95c3ef34dbbc0d68b1c56be05d54d4893e95d0eef29e073f86c5ff357b697e1d330503)
(br 123
(pk 6 15 0x11b5dc533a870d6ecfa3790fc1f80fd94b9a99797a5bfcf36bef17a4eae3c593ff8d6e2f37c82cef568a31ca0de3954169d3395d2dffb)
(br 102
(pk 5 14 0xdbc547eda3fa662e2f0294617aca3ff61598e4d5b7ca59bb88c1da252ad)
(pk 9 27 0x138f14bf2991e27594d26b36a8fe4789c7dacabce336bcaadd29e4f3fbe64f95ba23bfc819145b0194638d48919f23a11e9533651f71a95e7ec0ed291e53367ee894daab2c71e5a29d23dfb77e945b295694c8c03f0744b3d3a798b86b33abcfa235692a9d47b55b729bbc2bd127c27f32f8f322b381fba9f452b6eaff2795f15eff349f4e9f63381d5adba743a4d74a4564f27d78b55fa9a533fb359cb0fb456b6c155a3f0ee52559ed14c936f7c895f327c9a798b172bc0c9b3f91915aa394e95c16af26ac70ad9e074eb6eef31d5a1d01e945ef94787794e5f93cbeb420b4eb4a791d27cbc8acc2dc6aa79fb12a7907b2531fe699f5a7eca314c0ca43ffec74cabe36f9401fec3729448c6cf65bd0f97b34fb0acdbbf60a86e171f27949929be433f94d5a1448b67f67f9853f3660b7e6462727dabb62bde6b5d5e338c4745cd13ecfa2b6a9e79d1a8b63e838468f33c0c0380e8fdacfadd82d1a87447b8ca472d5ab15f159956ad0ac7d94c9f8a2db44318187c8f285ce73946526488ff60e33efc8b6d5146f3738ebe41c8f7ed2ab201c53779f7caef64f3ce5279ca7ecb64fb6b6aeded))))))))
(br 112
(br 172
(br 166
(pk 8 32 0xd2d1c94fe11d9dce63864a623aa1cf9639709799da3025c9cdf542ca72299ff6724e1ab33cb16ce378dfb31c23dc87de7d5ad94ed1114503aa6230dea8ee7f0e624ce5f85c452f5f017aa14d20c82a2416e4b46fd838d273baa243ab999d1a22a6f32fcbe067e0a70733957555614e65a408a73f3579cd55f3a858b87f94cbfbcfb0ef45c7727d361f2f6b61b32f928a1bb04a408efcb03816366585c7205d78f2754ebfb2259c2f3eda38779)
(br 121
(br 134
(pk 7 27 0x68db4cb2f3bec9f59e2985e8b035dac7bbd96b25384f6d9b41f6db2479cef031d51706a23de14b2da1739d8250afb68d9fe4172b21a2d99cfa41593bf1ddc23199bbde059f46be7568560660e8c17b685cf31ca13053aef7b36e0b77dcc6df05de7d7fb3fc805cbdfc39808de9af306a1b591b8539fb6eff78e0522e127fa32e6fa649b7f27ff7f50de45b6ed85206f307fb)
(pk 9 27 0xb9e7b617e793b04a5a23797c8b1d66d968c2f93ed0ee9bfb3f67ec1c8b68d12532f9cfb416523b1b6c89c37bfc9a4ed1f397cfd8184549c2e39e2968cbe37b6c51cfc94943652b31a73965fb6339e5fe4119a5f36cee4d9905cdb3ac13ca6c5cb9c50ee5e6dd1a49e44e07684377c45e3ba351416cb09e749213be84eced1f8cf21d94b449db4e22f2fa7407562981017b2599a20ed4eb924d2700af9d53554b27b2990404a68e29b894f046ca2c2f8a75f8f7ba8df797c5c7493c828b94eca64e277d5b4d3f1dc3e9d36f689ccf2f1c516038bc8ba3a291746d10a592e735c905d3a8d29b4ca79c45e0a7246ceb8245a2b45fefe03b8649e4a117386eee5380bb4d05cef22e92e133904170a3fa848fdecff2093b3ec85e1793e8c0b9ede6270db3d3515b7ed199f254eaefb47f050bd5))
(br 111
(br 122
(pk 8 33 0xea50997cb86eb84ca5668c768ba922e52d2d3492c9e3c7f78a1249f61be3742c92d95dc16739f66f94ab794e1c5938eaa4e5e2a78ab2713c38e24b9d3f0dc6b01bab2b0427951871f5b2ce99968682a13bab9e248b388cdce5533ac88e277bd0d7505e90aba49906e3c095fc7707337956a39a7fcaa37b4e6c13a64733fb4c5c0b5f9470dbbc53e9058fb0a43a7e1b7781222f9363659332739c8b9273ce91fc384564be27c127e52a12e79425be6748e9a40c872346d82e5cce52160d8bf7313a749dca11f97ea1488d59981da349d8fb1797ce379876148b7c5029dc04d222159f6360fbf1bfd420b23)
(pk 9 34 0x1108f919cf139256f2289c798fd1f57c4cb39266e4b5b19f498e7bea46689a4409a66c3e36e233dcd8b9d7e20bb99643a890f8ced233b1e05def2db1c9bb9dff39105e5328ebde1b278cd9d5a59ae734d3b60b698dc1bca79a1f7c5e6893484f1b05a2cf259db0fc68ceef45d8b2fcea01ab796daf917347b5fb2fe74799ae22fcef1b8a650f9f60ea6d143e05ce978225d79cd11cf35663f278350194e9fb462f11b4cbf0f850a102af058e7695380d1b19cd8368b9a696d9d2fc9a5e755f388475598f229f871c4fcc80c46d30f97ed18bca70a6d8a8dc11a3da01e76dccc1a9c5fb69b6cbf1f68b93429dcbb839994ef3c592ed5796f223ea55e3cea39951911e37f9129c48951be25d56f3b1950fd56c122779a527a9e0dd0b2ad93e35a211ed36af9178a2f1f64e0883322036de3b46a7ec9edb8b3769bcc0bb63cdf64e21f2fc4eade5f69ead17fa2bf994398de5f807b536e4bfd474e8ee273f98f05694c94b46aec46f19fd129b0d9c6ff0e5c399c60c95181a379ff56d6fab6c8ab78dfef7ec16891f6233f86e8edbc273ba344fed9a36cd459d4bc38f6d957cab8aaa87))
(br 91
(pk 6 18 0x1e5df750582e870af54f3b639f6ddf1f7fb36c0b9f63a077bee75d3761d1f61908ef211fed32e157bbe721f66d9dc69a7bf6b9202d1)
(br 118
(pk 2 2 0x7dc51b)
(br 135
(pk 6 16 0x117de7ed7dae6ef8aaa444cdcbe49b1a2aa7f9c177c4559d010522915348c4ed52720ae61f4e99f781764d015bf227be8d439cf946f689d1b469dfdf03)
(br 106
(pk 9 32 0xc12fb1d7fb4ca61b993f6591dc645f7fb0a6337333cf269ac1d0b33d49a42e490e71dd1c6ed39d2ec3739fbc68f6b76527d03139c4efc5c15ded6cfed31394b4629e70e93635fed3df4fd14455f7fb01bfca5cf9e7ee8e31e669ffedc42b457fb855653d34cc4e60c397392a8e0b3fb5b469dcc106a7f699994c4e05d8574705a7e8b171c3b5541d891379f6f36bf6893338a7edbd1524fd8dcbc0bf9ddfb453c3adb9540bb0bfbcfa3b9b543df0adfba3938ef305bca76913b89e7feb5ea18944b78366b84aad31380d13c91fbc65cdce237b9a8d6ea3ef7ceff38cf92539c9c93062e0ee6e81dda1655658e5b739276727fca5cdc7726f3e50f3e777d9532552fc2fec936271e669b05da6999fa524f27f254d84f29cdaaa18fcfb249459b7be5f7cea3b93fb0eabf0e94a359513b4de71451dcfe1dc5f6c0eb6c1492cb60937ab297e66ab139b61079cb2d1fef3c4ee4b841b892fcecea067eda3695cd1513dfda39e6a951ce27577c4e7d6dda514177082dfb8b91)
(pk 7 16 0x29f5ad8d89c77299fb39739c6ea7394e697a244d75fde8c5dc16b52fca0e39bce550d7fb2fcbe41448286f530f89ec841553f6362aa9a6cbf1dc3e9d2c85708be4e8945db07211f5437fc55efdb84565325051d))))))))
(br 121
(pk 8 28 0xdb0cb95d3bd5defe8a77a640c24a5e9b9cf7d4375cb8af821b5e27ec579275783c0df177394e5327c363d11dbb26d853139272ffa5e69a6436afa2e920a724476993e561b5e2e7579a7649c47d5856fe5f6e4f9313bcbc167b45b987f917e4f522e5c8b17bf4168a6dbfe355a7f3dcd22e2b4bc8b94ead8de480c099652591d91b17164acad8ae0f0d457520c8145654623a676ca7ef01c2c0673a84db7f3dea82e79ba3581e4bca6f8c06cfe5f6ddb1dca652574e9e4be0b95d322b1ad56ef4d8b988c4bc50ff9e415c41fd401f577cf13920517f61fb3f7c97d72ed083ef241759bece1fda8e1b9a1c15085f5a16cd6db8762fcb058a7527ec0fca74f79e1de56c5d1381948c49f2f6d8b982f7a646d9fd4f1bfa686e9160f457983)
(br 161
(br 111
(pk 8 26 0x24a3f99cb9c6d9724b24efd327bcab80ce308a9f29e2e5fb6c872f5905e0fef058532fc8870fd2ca052499de332e23bfc362f29c45e93c7de3edfc05dc76586d3aef7fd781905f242e7c907b4c50558684ed3239fdc4f70d3270b4b922f4e8b5965243f170d99ccb7b271ff42b0c9a79722fde3ed2c6ff57253ae11bc36996dbf94f0dd18c7d82d0e22d9c7ff19c97b27c1b7938e0d14bb344357178132c3b89c567d6582d64cb9d8b8bc0bd265f78fb22a682c33ce1f605b3b16778370e2fb491dbbcacd2cb965bf738762b671647517539949243e9658ec36e750819e49ce9aef0572e0fe1d5)
(br 106
(pk 8 23 0xd26205db5ac369316e1116795e6b33b2c5c13f7876699f32435724acf0db041a82d641534bc3be1bfe68b5ed82dc4ea7f26ab8ec71615b92b56967817fec3ff39335324d7170b1915d9db7059372d1c867d9c929c1436d2ef14e8be78c6673bf2b2bb4b4ccfff7e8928748b8e6172a55cc3cdddac305f1799017c9db02ecf469dfa65b6c16dc16c64c5b857d9ac0348cd2e79465c3ac7219f65fc509c5e7f72ec34ba0a72679a4765d77b5b3163c5efd5597edb648bbefc6f1f606ffdd45eaeed4508bcac277f8bdc292abc1e1de4914b518992ff77ad6c35c9459a3eed86e31ab43a29c5e1d3b46c3e7)
(br 76
(pk 8 27 0x52ca5bc6ff4cd57dae64f9ed2725fd5677b490ec4a705593be2f0c8743490ef2fcf9900b56990d9f7f43bbb392ea1d3ea1d64e3ca1c9863aa133d064943bfc2cefdb9de0f18db7059250f826785ecf4b1ad7305b6e1b6731d61f7958ef4b5922d7882b381f862f0527c8b710cfd6d4752d6fe0684ffe27ec98e5fa676cd35aa6594fb3848b89c1e22da5394c74e4e32c16b65fb2ce4e90773cc4ae264f717670509ec997398fb0dea8779f6ae538745e8fca16597e3bb1e4b0fabc45aa62178d81)
(pk 9 25 0x7d84716797ca1d0dde722f248be341973db1241b2bfd0fb72e1f71414e2fd3df795ee7c10fb025cdc9434180b6c3a2b1ce47fd3f5cbf7f500a2878b2caad7f7f93ee5c1e1b738fbd501706d2db6ac393aca9a53874149dd27227dde439edc91efbe1b54c1e13bcfb0fb359aa92b5d383ef393aa9d1f68a4b014c90cd64e939c9db16517fdcf1ba178c46e829a7655e361ef3cfd29f92e6e72755c277b38ecef49389894ab3df56dc4f94eb21d392c8a71ba453ec7639e7650df6ab3c15b4546e4f67fc7bcef3bcd6459f7ecf171ca13bf2ad51769d86490bf0429f93fa3b0e127ff1de192f0543ac9c9a44fce419962ad4fb6dee61732b18a194ea7f79aa7bfd21f7ce29dec9b6a4eb1c8b98fbb6dcaf5a9cf2e12518fbc3617bbf924ebfc3393aa1bd97339170ae71f61f96138ef8b92da5364a32ece0779f171c86e97e0f1d4382ceaae458de620a3ecff6dbaf399e6204ff384ade4ece0a37875cfaa6d9b6cfe71c9ffa43efbec91))))
(br 166
(br 130
(pk 6 17 0x1cbbcbd0e7131c14ae0a989cfa40bfb1efddee48c525cedbb176ecce523916e97733b6d6a24649897926d72ffb8a453b4f1127af93482b6fd12497ec0e18fb)
(br 122
(pk 8 29 0x2741c8b93b473390f0cc4c96ec169a9477f0aeb4f60381856e7530d6671f6625302e15b43a8fcf7de14256ef2f31ca68a0d452b6fc6f4e3a8c9789cf4d8f0db047fa9f389a910bc9ae922a94485e0ef244532a79c99b339a6e4ed34e73392c700d4d4a5789899da428c59a5351d9a4ad80db41c2f6d035d331cc4fbcb01ba6a26a76670598b60838740afe3ed7305c0705fbc2a0297874bf448dedad25739)
(pk 9 26 0x392d326596a64eed312f0ae24f2ae0ef2ff20b0e61f2b8e4c597a614ce4e8a60535942627f569ec773229a8e22dfc15738e45e279138f1a6f2a606b1e631702f9e90acbb9fb170d94dce72ffe0e75e9b393e3f2522d81d724a1f263ccfa45ba1b8385663f92767915f3988c40a9594bc7cbcc85b158dd21cff676df9a8ca5e356fc41d725e33ca48b768edc581c3b312a750e33f2e1ba66e02e4d4acc6dae486dbb33f90e8fb3656e93102e1431b9d4cf26254f10afe21ba074ef78fdb1e9b22ee4f7874c4537998a27481fc8f3c99e29d7c4638fcd2338c6892971294d35318300e1d509f4072b77815ad7e98a6ce498c073580f0ef8b2793e83639e4e42f7943997285124939bb7160e285f4763bdf58e77ce89aa90eceff2638e89af38490b8a677c901953051d98eff39cb8b0cc786c6f7ecc5c95cc7db040734ca383e9149785ea61133b14d4cb01c56c86b698b5ccb75cba3f065d4cb8705bf60b8ee193b37e6732f92419f7de32e2874bf2b8fb696d1dfa5b4bf2907e7348bdfb112b9c81)))
(br 170
(pk 6 19 0x358f2849af56977c5c374ea77e9db1358a6933776f9c1d65d0e6ded34c4912f859bafc893ed0d062f)
(br 111
(br 191
(pk 8 27 0x64fcb4191e1f4b7e9c5e422577ec9f31d77db3f8440dd222f1aadef2cb17799744741bf5cb9ec062e3b6ce392c3ea38fb55a66c8fe5d6d034eff3493c3e27795f2697877ee3d91fbd27ebf9a66c5c1632f94695f3891c571b3bdec9a9a8fb3f6238fb6d6d82ba63f60cbe18476d26a9922c23e4f3f53f14175a7174b3f86c4413ecbc9c5345e3ed48278f338c9abbcacdb524c9ff48442e2eab0db2c5e304ac0ae921a529bf65e98a75fd51fa8af307707de45dc6ca591391c363ec9a9065f0c47c60d8378265ebcd313efebf)
(br 102
(pk 4 6 0x6f8ba7486be65de45f5d)
(br 167
(pk 4 6 0x3f6e61d06f289d3a5f)
(br 177
(pk 0 0 0x0)
(br 178
(pk 4 7 0x36c5c9a86d64e2865f)
(br 104
(pk 4 12 0xfd2f9970db6fdffb679c54d8cddc93169d)
(br 123
(pk 7 18 0x54d256c37a9fc49319ea0bca24b16197a88e1f271b83bebfa0739b5bd142b056bbfff53f9ec5b6563f9c64f3d938d82b1df51279dfb4395e748bed1d43acb15f9d0f17379102b1a5f)
(pk 9 30 0x45d2db6566d9a534a78b83fe9d327d13aa2844f11cd314d5991d62e639ef2c8acb9a6967eb4c278dd467d69db6555b4e2e4f8eb175388e658a1423b1cdce0b2ba6534cba8c94e13de6cbd527177a3ba9bc9d22e9afec4d4fb1fa27db698fb65da446ac519b91e53bcd253e9ecd2153fa6534c706afda5bc278de571b1ab178d3289a27ffde67199d82d257db09a9bd36b785c75ba1bd8f09e271ac9f56f14b3c4a1db1da1c16ef63ca3b49ac061b9471ccf6eb8e2b7ede536d8f731c73212537eda5916dd06a6d84f9594e1f38d472b9ec92e90737f92d77d52289d336e3426b254c95c4e13c1535bd2acdc22db89d56c12b93e99d30ac768b6dd06a2951b170ce3f95da5776d4493e476c8b559b73247135778d306f4fecfdc5bd965ceee3efabe24dc13da78a37f426a26a6b3d9a5967b1f609fff95cbae63791e7b247ebc4a7824f78c9aaade537e1a6965723fedba449bc66e65c3645d8e23a348b854ba717ea69dc9a77877ff95e68def3ea7f55a34c5c5cca368918b4d4ffd2711b793d1ac7b2e28998ba2c22779b36c9675699efbc1644f39974e897fb19b8fb455f))))))))
(pk 9 29 0xbdf429f9ecb8ce3611d25b7412de152fb9bccc44ffa0ac2fef2ec5c116bcb0dd467d8bbbc16628711d4f1f61b01ad55bc88361bcf45ccb938cdd2de294c19b06e71c8b55b1eca992901a18e602b1732e7e910dfb75ce1bdb10cfd9df8758317db659c68d7399d947d8bec96624db369f464f2fef6589c3af386cf29e8a53a24c536018d39c715bccd9b9fdde53db0e6a3a689d36891fd35867ee79e62b33c7629823163ae38b82b6dc5d143bef5af08dba22ff62e1aed59ccb28e5e03590dad4a729a68a7d8508bb44f0d36db1133887b76534db1d0bd519653529ce4da15c5dada6ce75d09e8e224d4c729ebc6dad62e67654d8e47d96fce3714187f01b17054a63f91d370c362722e9ab294f058e513a40a05fd5f9b62ba64d3146f757ffecff31d97448bc29cf331cb32dffb65b4e1b3ca797e89497f43fd1cee27164db6b0dfe0b3ec3ed2505b84fe3b8adb6831cc69747ec4f393539f922676e54d5f)))))))
(pk 0 0 0x0)))))))),
(br 135
(br 130
(br 159
(br 152
(pk 8 22 0x622f38c6787ae4935d8e990eba84bd757b9cd7f7da6d1b4ed6f5e2cb7c4be06bbabd1acbf4338f98fef63f6e7f7390935e390e9e986cd17e39f69c652284847225fbeb9106f6219c475dce0e9e9ae42ad7bed248e401a2baec73fd5886cbb7740d1ced26bf9ed5a6ba8863afee5ac475e98ee12fe515e5f366d33915529d22bfb4d14eb9ae3a17bf67222dfb79cadaecab73949efc462f1cf8b107aeda1d7c492e336f989f9cde93)
(br 116
(pk 8 30 0x37606ff6c584f2be2a46e8814e5a62f22a1b44aef0e0dd1c69bbb458f73e5708129bb8ad936af9b57faf152362c894e27b055a6d24f84f035dd688e57735cbda770abd64bf56ae61e9b0bd1462159445a64546dd5c23d1e3d7b27b5cc6b8faf9775f81fd70f55bf82f06e17f6b2cb46b8594ce4136af8471522bdd21ddd393cb7616e51da8fced13d93344e7ca3935e2a0f9bc26dac462d73af1afb52c676d7538b4d36fdaf85f26da5ea238bf637a2a1c9079c56867b752597d36b3fe6b9afe436f1a7ed22f136519c2dfe17d9e6ce7da24878bfd44db3c38376b90fd43585fd67e4375f2e7fd86fe132bd90868a1b3bfdc2c535)
(br 124
(pk 4 10 0xfe3d9a73f957bcc06f89c41e51)
(br 156
(pk 7 33 0x8d6209406b265cebb40d4d904762244a234175cd3d598e3c4baec1b37896fe6d0df8cd3d1c9a83672259fc7cda1b31d21cfaf9664639e896bed10a472965f132f35dc44707abd7aad)
(pk 9 31 0xcb0cf23d07c54ab32ecc768a25b4a4e3ca65dddd962b6feaf312ef150c59ec9920d99e1c6dcaa131c5dd550e2f5e20d4bf31cc79a8ddd5f92bd352af49e4c73d8614a7191915295762f26278a7fff5c230862b5a7fa6a6c4756b2ec4cd7da4426633e55a223d5957bfc1ecb47e211d19c0321fd88dd75cc6b7c50c7aaf7095c824d5fb0f9c83b26ff0296184eae687193f89c47a13559929f9247ab74ab21576ffd726a2ef95b4634fc9766493eab1f18642fe130f027f13e9beff1deb9351c8f9fe0e6e3220430ce2bb82521f932d59b4f45fae4e88499be7bf11d5d9929f83e645246afe7156c36554529ca5361b86771eb9642519d778911c2a371a7e46e1ca3965d9c55ead4b148dbe2ac7ac97e9b034be8aff0eb4af482da4c1493d7e732cad9b6b442592f87cbf7fc32af0d118892fcc798c52d0c06f1831e1763b189564ce7b53f031ac031b08e50254bab1e7578f03d95e69a97cdaf265c7992710d7e645a1cd052ed26ad2546551ebcbc66d7f07aee1f435f9154d0197c221e0a1f65ff2ee5fafd4754b7b)))))
(br 161
(pk 9 29 0x224af7b1128b5dfeeacad3aed5c4e655f956aa4feb8bf03569ec5ffb9aeba0730ebf661144a2a854f7bd17ee75588999f6bcf7308875ece820dfae9bfe6ba8882d745057544934afce238ae5f88ee755288ce411bebc6c67209aec257d6c9d049785ef70bcd30eebaad85dd2bbff4ed086171d2b7280c6b2486e33c6a7e3c97e42727128775c8616058d9465fe23151a666896911997e729cfd4bef5c767fafc4715e84d7af036cc8aebbcb48e7dc8abdf6e19f39ae7ffbe50588414632f1b46d9546c85e45f71129cd7b21e0bf66870e8bf6b6e893883cba9a35a34b42bbdc9f32d5a3512d3d938bf44375c171bc337fcd0ebdef1042ceaa7b9685ea21ca9c1eeaaf4530a750e09e10670c77e4bf1ac63449eda241259346be5e773569da8d57876af158c6e10dd0ead612bd44dae70906d37fc73eb867ae12ff4550f3a3086f2c096d03024b4ea1ec7)
(br 166
(br 184
(pk 4 8 0xa1d727a3b74dbd4d64fb6ea3bba1f)
(br 83
(pk 5 23 0xbb76f5293f954fa39739993563c7da5b73a97abc47ae99569ec44a22d)
(br 116
(br 167
(pk 6 20 0x155b7bf94cfa7b0493117ce91597eaf054c427b4fd98b319d91de77f9aeda4ae3efed0e7bf2a378b11abcc75c21086297dfa51238ebaedb9ec8b77f181564cca2712d07d35)
(pk 9 41 0x7eff993dfebf5605d9c4c911814b8edba5ac8a94a0586e495ddb5a11ca1dfb87e546e70e67d36e99b72ec635e13d8fd736d69ae09d20a93e1aec76b369c7ef5c9cc143e13d5bc894e2927bc606abde58f2d67f055b799afc4f84287e0aa2578a2a7b6899eafc5867b4bf2381efd9eadfead11d8a6a2f8df4709aeb97f6e2b9ec426dc9e7f57b1e57747035c4a44aff56f055a71bd5a4f97e23b4d90cec412ea4d4cc46f28769b6b4e5fee85fff83f56a3ab489dd1db696865dd597d7d912ed22f74f16d2153d954ab8918cdb4e56e3ceed95764f9fcdad72b7ba71057894668a47685c2db8cdb5a72fcb59fc63143bc0d896b27cf623f18ceb4895dd56f572ac8817a2546a3812492d19dde643447dc4a9f873ab5f64fa1ceb8f3fb4b6a8ef2db99b4e99510cf8948bb40b18b1e229b0f99933a4da151bdee73d85feeb8d584e3d5ed63c9f71296e985d99889c7c915b6bb17d65a445fcb2eed1c18a98ef1406f21f33dba7931e15a28a9fcbff163fe9c00e66ad8f2fde2c3e23d71549b0bfe4543a8e221f7c5c2fd88da7053f9693))
(pk 7 27 0x7f833ffb8b6f01bffa9fe12f264f5f376ea422ffeda4ea2e81ed15f2ec13d9d58065df16c4675d8e23899ae9be2b84a33afcab2fabd8f1ded1c6bb1982a1cbf26a55ff1f1357fa2a5f63d1a094e23be700dc6690e3dbce5d26d126ce72600ffd8f596d5767deaaf159797755913fccc6b1368d1c265f974e4460cf5635b6ed369d8f6918ed2ffaa8e262f38c47e3d7))))
(br 174
(pk 6 28 0x17d90b1a3b5c9635b6e9529478ab4896364f80d13e734818c44d99eeeefd8e55e27e76792107726c5aecbee317eccff42fa6d3fd7ea5dcc5740da59facec97aade667116d)
(br 153
(pk 6 24 0x9c4fddfa5e617e99b4efdbdc7d3959685bb26deeeacb04935874e909657cba53a24c70e8b4cef3116d)
(br 91
(pk 7 31 0x26610da34ef657988279f3afae61d0e7aee7edbc24cb9e71bb41b9d2bcda4c0c26af713dff45709fba762a2253089757d49aa88a2c5127b11b6e3b9fd7c36da1f05874471138d3a35b2edfaf325e88c2a4095d454d431397e21)
(br 155
(pk 6 24 0x5790bf42797cf6514d6232eb92c366bc5084967ffd1ccd9342a0854aa8424645f2d22eafc7735c2bdc5aab29c451275f3)
(br 196
(pk 4 10 0x92dda6b9a25a75761b7398ed)
(br 184
(pk 5 17 0x5fd2bd0496b3f954a61b391b7edd729578bf64893c61fd35d2caed1)
(br 167
(br 136
(pk 8 27 0x450a0922ab872388e412238a770eef6a39efb7bd46270eec4863e9a0eec3c254656e1abb8c5e47bef14c630dd96494d048a58bbcf6af05618c3ce41bf4191ada5cecb049ed353a726d4b66ef3e9be64a6b33dd2cda6b0c6c20f1f1b845fad6314fb6f4fcf6a38252aa6fa9a43f94295ee837927ce351c06318ed5a135f4377ba2a0acddf0d3f2ab2abeca340cd412a5b0d4fdea341bc6095dcc5e4a46b56f12d99c4067914f68a62958a68c5e76f1899c19fb7bd91c6be19ee8741948d68d1d80d9238b8f5cfd9899bdc52393119dddc2b27bfeeb49ae30f8a4c2cbae38defce4cdab27b61a9b11dfb5d15ac44b6de2639da23847f197cbaa3bf51af2b21f51)
(br 156
(pk 7 29 0x1d49f2aa6c36bd13a96fe54653d960318d3f12c0d4db2d158704bc814c2e143824368ad683f4746b2876f74686c3ee75e9fde2c0d57764ef04a7e1ba751acae7790f959ecf19a1f75ead67edb565d496d76209c5536ea9d5229653dd2c8e0d9c4b42dfd3f6da13cf60b093fb32a9e7188191bde7ee74e2090348231593db6f9b1affb11ce57a6de4d8f5d)
(br 116
(pk 8 24 0x622f9cde2f7b9a9afa4b27204bce555e26b856dc87151893169b4ee3f5fec87c2a282aad438ee57b129e3e8fe565f7ae5fda6b97e788fa8ab9af4470e7e32a862c4b1ddcebd0dae6bafb9dd584ea3eebc540b2d198fe7629a7891b9c7ff2d727fb16e35d2ec98e515bde7798be924f612793c8246b95f7a2aeb0db7af55aca792643f8cd76f80e7ae9ccf6dbc3e9612eca6c1225f7bc8965f59650368e43f338af1ab5b7af56b22aef29e7b0dce2471ceccb45513db8c42ddc36f4b2989a6cb28a8acaa0b43b2d1cbfd70488ead21cb487ffa7be1)
(pk 8 30 0x17706f7f932e1b297383229ec2268d2a813355e5fa7e4b34bd9a5de4b4dca292339f42693921faed0a69b0ca43b3eba8241456da71f94fcea3b4ead61961bfd1da24e989332a748ccba11889f8cbb8ad250261d2c1309afd708c6ba9434d43ed35d98e55e7b5b86204a844ce214a5ace3252ef5bccb9665c35a1d77eab4f6138d11d7477b488dfaea86a38ad9be2b28ecf5c0d3d8c57a9623a6abda11f21bcabcb5a7ed096e35a345cf6cd2d050aeb1e11b499d5e4efd3f27ca8d5bca62b39d98beb71cebbe2fd35e19af1aaf3dd935c47e392ddb7a697f6af4c5e31da2c3578c69d2aa6c52899aec29fbe25d258b43ffb))))
(pk 8 34 0x194beaf1337a2afbcb73102a1b65dd88ec7abc3ed0b2d1a7d18c3ed70fb9de43fb848d76206185a24e2a369fb29afa6da70563c9f3d96b4cd57311fbcd7bee67ddb70d85b9efae31f7b6e54a1b39315780ec8efd71c904de2bfdcabd77114746ebb29857aae169ee4cc54738b3189773b4b0ae410ddc2bedbaee5d0f952abcaa1b4492e742ae647b7bf266d4b33389b6bc3a55a24c46f2babd94cc96c26b98f8b1891c5a5de715a3ce53d97c153a03048744e73679410999b88456621f57d5abb1688fb4ae664bd2454e7daa4d15ebf9771883f93ccc1fcae25dadba71cc244a7170884b5a8fd42d7aed1fd)))))))))))
(br 136
(br 116
(br 155
(pk 7 27 0x1ccead147fdd4497c06e137caecec128ded2d3b4c2b9de0bd1753378d9c868b37dc2095a63787c090c12c50df438e0b5e20ab66edc747e62c8a367f2dda65f925ce8970b4ed25fd181c5eeb)
(br 145
(pk 8 23 0x2f7503cad8aebfec4e69b5fc9b40943ff42f137944b51915863fb2af5faeac40943bab7667666953957de5e8a89db70397e0b432fa1ccfe31de4e45588cdfc36d2572997ec7a8e651f239e46eff7ae0b2fccd0e278fcbecbeb5e33f636d2d32f97e0a84ed76611e4a1f63ca689026d2fcc80532673cfed914e23e9cda21fb1338bcfd81eb9be6ec3d0e53bc73697eb29969c1a319b02793239042f02d11cdf5e1e8c271899747ae67439981d7a332397da729d2c2393ff2fd9ecad4bb655f6673f606073f612b448aa9c2732d3f58aedad1130491)
(br 115
(pk 9 37 0xad7f9d93fdd9eceef79ce5f62673bc35b19e22f8e57e1dc395a2af695bdd51e0c16bed5d84ffcab1f0385c7f1efeaee66bc5442ec62140e1b999c41f5f11da4bfea1ef1a186c96779153b55b2fb9767ba81de325bfd0c3606ac1412af1313f92cb746f57603285cb99278cb701a1c6ed0aad90ce4396f837dc5afb1be779da180bc7733423ec1d6973c648701a1cf117305ef56b42ab64b3587621b0e2a5ccfd49684b9c3886c5439378c4a774d7e45b83bb99920ad0ab4debed15f89de0ecdf73e10ec05d6d701a2a6d07a7eeb6bc381c37ea051da1bd8eafa2686eb2986e1717fa4bb220b13dbe27083af8fa6ff384367ed0954f61b5f6f1e79b53f6b97c0be5159e5bf685893d5a78d8b36b099ffe058a82a3c7b5dd45db855ad460546e5cc373ac5554cff882fedeaf8afb02a15feef45d9ed155a5b9c8723519ae1c325e4967bcf22bc6ad359f40686877cfbb2f21c19f333f43ed36c545db9b9ff768a82f6a345daa90fcd4370c5b4bf13110170b773f1ad0d22ace678327f01bab398ede39be4355a86139b0a21d9ec59b719339fd067d75f27b3681a167526cee6bed3397e1baf85ff3cfa3)
(br 107
(pk 6 27 0xf3aead2fc0e86ee88ebd1129c36625f1316ee8cd1ccb973399d9c5fa8a613cb33471233812c879e532d388e22538f40e89eb)
(br 175
(pk 8 26 0x570daf43d67d78352fdfefd4d8b76203bcb6e3922a073129ae6ff07d2ccdb492cbde5e1a1ef6797f581fef0a7783db744b9b31e6a0f8f58ca0836220f3875cc4d7337f925b44497a103bae64cf3129c4748ad15cbd6ebe03e65faaf110be1fba1885b3de5941f2f0bf840f0bb6e2241264c87ca78615ac75c4c3e0fff88a1810af0fa33fc7d3666af116b850d9154942e5f9de4ca1208170b03bac0bafbc925950c045f4d88bfc8aeed95e386fa32647a5513a6d0de482d1f740bb767)
(pk 8 30 0x7c24d334ee6775defadc7034aa38473df9cc571b3489cca72b710fde1b690b15cb7a4f03ef4d2a6e8b705df604afcf43dabc498cb10d21f0e4c145731d190e0fb44df9af788376b88e4de8c29ae049668c6cfff265d8826021b24e8d849bca6ed0dc2caef29bcc54ef6594f0d9fde3b29842e6203feaf03a1af4bf2587cae0bb0d63dd5e492877794ccd05123d13b382e6c4bf6705878e5a43d77b3c4ddd6ec1549e63b5b7d087b750581a45af4cc4d1286f26103b289c82ee80b3af8384e18fee607f864a2a849c3a167f78350275b092f0f7839a7a4a6eafb3bf19052fed6dd157fb9b95cbc347dd77bcb380a25c2d3b489c7a2fe6a0f47c5e4111d320a1e8d9c2aabd01f0ffa7106d4e05c4b42264beb))))))
(br 102
(br 166
(pk 6 30 0xcc4fd89fb2f46b17eff466e3d07f6f29cc7ab324ab0a46ae92de17d5a7e6482e5d3129ddf302afc5fe90e818ec38b3ef55695a9d5ba3350abc5fba9c9f127ae7b)
(pk 9 26 0x1f1da23b48c7eeb3142c233af175664a334d318c7094617b218c2f7122261babf8fe412aa257a9933ecb499c473dabc0c8603339fdd412e27afd94aee9b312f84156b4ed1982515b76218ef46bc3d79776d552ac250cd88b69d6988ed0b85c6b4921b95ed7617e9553ab9aee533115bfd82375e1b160a092faef36469486bbfed35c99bb9356230d791a5b9352faef370c0c666d31fd88e069375e3b18d147c1cb09dffb4d86e5262bb93234616696698e5a137c0d7970828992d5ed364095d02429ad2aa8e4fff631abc7b0c4e69e33f7de6d14a1cfda15e88ebb81a7161efd4847e32fd73508aa56c86e22ac99c95e676453349b4d403094ba4bcf0bbe59affb5932f486f5526a06c464cb0f1cf21cd36a5887ab9b18ae95612b26ea8fd4392717351f9fc12bd978fde96ecce5230e1a388d9c63153d36bd11c2be7e0318cce5bb6b0d2fc6787865f78d66b4ab67c69a5fb2dd3a1f20a253611db556c6da2bd339fc98fed72be1a485feba6a558e87fc9e71f525bc9ef460afd7862389826d70304a44aafcf06fa87cbf03403d15e9ef4667d9337ea68e4ba4bf3))
(br 172
(br 110
(pk 9 28 0x8a2916adce234d15756cd1f9ca39688367ed853ad259e71197964a4b63c985a74609597edb7346766488c5b688e68e018e408c9f56af277c6f264b2a35355da8fae4e8ec9c5597f58a4bb8b31bde77812f1c8c64bf42f89dec229f1c6ee3405f18a915d19deefc82797782f53b7acf38525e29dad1ce98e144c587846d518902578dce46f91d06c1b2feb1def8a2549133ac641243412b42a3905a564c773874720ba6f772c526d8a65d2fdb9cd3e55e1f1efd5fae31de42539d7c0b7a37c67d1d88dbb6114fe20dedd5dc3e77e93775d9dfce0184a29ff93364bc64b5c7794bdfb76ca6497998cebb05c46e246b4acb84c25b14b6acb1e391109fc52f2fb4e5fb4d120363ccc3b939fb3923b5c0b6e237fe68cddca1e2e5c467132406ef4fd5e0191c1b0216cecca2dd7655a7f3201d15139ce2025369d65de9a11c05374b5c4e1ff30bd65fb6d44f595668e6ca43e0db9aafcbe5369dae3977aca68089e8eb71c4da3979f80ce6f3a8d31d65964fc2c6cbe41690e8576c70b29ca32c52314fe7369c547466d3913bc8c2f3ef17df92e2d5ea3a3668cbb7acda063f)
(br 152
(pk 8 26 0x1fea4360b2097da4cb096bb84a786d36276ed958b9dc2d31dda4825e3163af4e74fc75123bca62bfb03863a842fe705d0eef7ec821bda6d7ecce03ba746a4f737673338c4ad3b9dde1277add3be3f05cbfdd05084b9f461b2927e3a67127f6ef13a26740a9fdb79fb9b3905bfecc4bcda123b291c75c0ef363c4512e7023f9fb2f4cb497c2d9a42769a61c18d053f179c86752d236a25ea7e27ea3a536d381cce09145be62520a8a89dfe71cd)
(pk 9 33 0x315f61be566e82cce7bf77b9732446aecb35af33ca93fa1cda129f88ad9a38a55280744e551c8b01d6e7bf79bc7a54477f38dd1b4546df4fdc2f1e57eccd371f89ce37f8d64ebc716f9444e369c529d01b84be1f1392445ced39c6127c439a84d237f9cb7993ba38e73838ff1fa2ad14dd7022a24fe748db9997e2c35af344751c1e35a29dd6f8b6d17f9c80e0c66f98d24a75f13bc1aaf11dc24554862bb9df9fdc2b9b5df1119266a75528a4d3ca156ff96ee359043e23abf9c9a73e539e8e3911d5ee18a455c4a36fd97932f8bcd253f6e75cc12caf187c5b0325323b84f1b2b136d906e74bda7111dfad8731163d36d3a1d129fb5cfa5fa90d60659d10bcec45d70797745abdc263b4e5f2fd649222897eccf153683c0619a84ee311448256bbcc1c392b5a20344a8e458ec0e2f37ca4c43e44f38725b11d15caa23cd3ba2af1dd125f597ec82d2b9a4a358465ee7d181)))
(br 179
(br 60
(pk 9 28 0x7586aca24d565a12349af38434bf3973e8e9350ed8fced10267e1be5051bbe5686e618c02126b00aee6105d653f342fa5b0fa1d6172e3b658716eb29c65137c76621b994bda2037748c35e6445143abbe5064caa2fdf228b2888389a809d78d1c88985982d9be9dca6381c4e1ba7e1384bcd7732c383c9abf5ec3109308f41eb3b705fae6501af7466116c47e3ef63fa89943d7b3128cd35fcc6216ecb32bc093abe4d6184d5694f03d587cccbcf6d08746343be24b1c8d643d7118a2be22eb07fecb2fa7b78cf53f0f6bc370189c654eb1de393a30beb4475dd39075a13b1ec247b669b7997c1f4fd9746026ba6a5f86cd1825ce5b80cf666892fb132c7d65791d7395c9a86d44ca1d06fcddc092cf91c978ca9d11bbedc053519cbcb9c3a1b806f7fbcf)
(br 81
(pk 8 33 0x29df6bd3afd3fbace27ad730a290c86d37c41773533d6e8a3a28f9daf34d8ffa30dc364d4be6785b3dc32f2c81369feaf3fb0a29c5a10d83a56c92f2f3330dc6b2384e0bd44bed73899f90dfa887396f83c1d68d889d1d37c9fb1090e4c4ff6b80bad65d50ef18c6ad688e8eddd22752c90d87ca17bba1b88a93d8ca75d66fa24a72fba93507838a70e47413b7194d0e780b6f6b83ec83a5bf753a3b34e35a70d985120743e734226ead5bdb5d452b5cbd65e6411c7c99b1e9d3bc09fe44b2a24d3c97f58cf6222f2eb63c5b2096e9ddb8a2a726c9cf2be758e83eee1eac9fd12f329eda0e3add363bbba308ea1caf39753ba61bc49a97c04ce7a319b10d81c1ec7)
(pk 8 27 0x88ef117e9eed6b86d365fbe23cc397844084486b081d61af7997c0b0d607f636e5638f5361f9c731d1451d32ce52fcd3d738b4e0e97e9b7ed56cad76136abffc9b2af6fe9fb6d5e204c7b30c30e17ceab51556d716d7aff3899a266417cdddde67753663b6e0b0eb13baaf31de43a0ec7728b7a313a721b9fc4e7b3ce8d7e1816af4e9dd6395db09affb0ed567f6b90d38cc968474396672ecaf62f8dc4e0f4745b11f90c73d3081c04a3dfce68cc4729a9d630ed0e5de5e6dd72effe75f985eff6228af8cbb5fbd19a8c272d9a33f7b6c8c7e53da34ccbf04fb2273d0a2d18ea197c5e2d99bf7e49a89fe54eaac761e819c4435357353363e783897810f)))
(pk 9 29 0x96d757974ccc20d438eb98ebb86fb24b0d90fc0b4e45597462bcbfc9788eb11df65442f0fed178d96d07f5852aa186a92f62f333590bfac449c2bd54c4be6a24be57bac6dd317a8bfcba3bbbad197c1b63925044575c96026128a1bbace22a13989bcdbcbc08ab1f65331758a24475cd73b90c1793eb8eebd6587346271dccd2c516bcd03d5e0ed39d46bd58a5c49ccd344595a70784feb17a0f8a915d1b386f03af8e535293109e5eab0e64d7d05e4e3620e3ca718d7af40d9fcbc2f02af4e94ee131c3ac7b88d73118c8394047c6d2f6133995b43a61208d66761bdd0a58b69858f2094a139fc07fc020bf6b9cf4ce31bbaf129d36ccee98e52f1d773fa6cc4ce2452331dc76fd684fa1c770a748b038bd0e04fe26cdeb8e5a653a6a7ee9cbb8058af8c7cc7776b9cce5262f1de6bba6da722179cfb48d621f1e984431bdfe8926a360404a6b3656bffcc3fe5ab2f8c43988d790d7725b6b0d3fbccc2f2b98b69fbfd3fa30d7caa5c27f209966b4e53a253a4d47fa98d79abcccce1d5d1563588c633fb453f62332f0f87c5)))))
(br 133
(br 172
(pk 9 32 0x6b988570a2a5ba7431bfd063b1c8eec2e76a84665614d79874e32324a0c573ae6a1ce5b1977b9d1aab184d6ce424232702399610486a0daac4eb9c53101bcfd3e405e938dc2494eebed1a75f44e6a5baca6d1569ee93a13dcd4a943608f3c29c67f55a8ebd7f9a5a1c648680dd6072486ee7fd873aceb80773ebe9106127d47e96f5965ed24baad1f74923968bf68931026901cd3a2a037fb46120ad6c6b84e98d23412d1b5b7ee49e02a772d1754d52b40e03418afbda36ba2a3b9932c3b01054bf73e939125a4a3e5bf9ded2463484a2be402d77ee4a1e1de12044e1b00c559ed543924c27f1c8ac46823c95de53f8bec207306bb75cd7f8f38cbce8b659ce120a6d0dd0e7d2dd4d94af43ae165a74e209013b587bc295f7ae1b45588be328384bb07e726edb29d5b88263a30922365a09df65e5ae6b7a33922aadd108d0bde9bf3bca10291883960bed048722a5cb5f3bd3ba70181bda1d5f652d9bb9bb192f8240659cb05ca658926e8c994df94f1dc0606a5369c6d6e6d5968b13be1f54119ca2bfb0c2ed84a4767f2a5310dacb45a32b51)
(br 102
(pk 7 28 0x2bc2fcd7b22b8dabda4f59af4c7ab6825f151dfb779fc8dad4ca4a56aaa7ebd07ce43c091ee8caf0498e7813d36d3d7136bbeb81bebaf138e4f69e5b453f1c96b0d89c4b4f88e7f5ed586b9a079aebf0f86fcc07a34efcbd75f0cc0e1a25ba919d47a04b4f5ccb0199d79b66cd7627748c095f61039613d7b1888c1f094d407012d3ba526b84f9)
(br 179
(pk 9 34 0xc20675f68d7da0a86cacd71b9d7362ce57f3adece278e070dd79d7aa1fd86695e5a6bddc03baf6ac88f9cbf07588c4bf4d168f7c83904e8cc5defdb9cbf03f9813ddd7386ecbcd99a35f3ad35003ffd51dbccd5dad12fc0e6588c767103f51c8783646ff0e38eec7ed01e19c5fad76895fdd3f8c3966be9a6d6422ca55f582a393fa6ce23e75cd2fd773179847a31fe1bd75e97fe4865a16ea995aef21b2fd153acf1dd360a98aeeff664ea343cd1af9ae9aadc22096bb9da332c3c5bf58e44e4d40823036467f44eb80b4d34bf1db457aff2275e508dc479a181439b42415a69ad12fc3e9b3f839cef630af8af77347640d82472e703a24e3ae5ff908cb4d74d4cc26a125fa7edaf27f3aebbf63b6881de62d010f15ec2e76ed1aeaca2bf6ebac9650dfcaf75cd3af545a6bb3792fc1e7aa1)
(pk 9 28 0x13ee6e1b03d8b71c4e0286a625ac626bef7983d03f6a3597bde689664e969d6be3ba3d22c2781a7d2f8883fbd129d0217d8a689c04360dd7a6a31bc41ed7a09b6ee145de8a82af8ec5102b2310f135295f641666bff9afdd0096851b29abba245a7f68cc4894d58c8fe12ff777548a904cd7af35799704835052dc1caa0f938a24d7acaf610d53088a4a7f6789c39bf5fed72af7e99d60f52d1b9a87f6806a032509ed37f89ddd20f79351b9b35c3327ffc9d5f93a36bd088f9ffaa6bd6b3c075b82e7afde99dfd61eb9d9ecb20b197911d3b9497b47380e6f20e9b3c46ee88eeb05c15e764d1af935354b4d18d77f1f1dfe62d8c65343bf4fec2f259664d4d79b17c8e3fe5186f4449606cc30fad446793b0f6b4613905ffced0b443d8922cfe1edcccf230f47cff4b0266ceb5f7744f9a35fb44fe5f4deb9e65a65d526b14512fccdd7773a9afa345336214849e68aab22a845b05866e9d4526b96bed98125a1f11e94b3d50a9d41c7d18ebb71d77685653f19b8c68bce452319f90fec47a1f6b91026f475d72ada23ef29d0319a2d68455a452d5901f59ae6be997d5aeb1c71a2d454fd7e11427548e510f2b))))
(br 145
(br 156
(br 116
(pk 8 29 0xd38fe929fa1c1ca7641a8becccb9557dbf60a8932f595e64ebfd17c0e1e29b88370c4feb92c0fd27ec5a23813adb75f60a573780588fd8b61b54962383c9f13d18238107f49880b63ae7f07e89aeca02c78538041ad396e337ab06c8fcec8e550af5c1bbec983656c020d7f60d8506cb40226c423a584d98e72663e40918ebbf8b7196378cb9f5477e9b9c3e1e08e53a6fccb8de0943f29afb4499cae4b9907955d6873f9d6360afd98deed)
(pk 9 26 0x9a4c8e24535d4a733ff62dd2119f8cba63f19f6ef27ede9a5881fd2aa3691657d25bf39d0ed309eb73381cd3b70594a2a36048839613d8681a3781cce524f97f54d3ae7f015012be907f5c62476a99636068de52bdd188aa968da4d18340916bc687da557938af4ef6d368d8c68727fe4efd735f67b14b9c1cb7e53a746212d3351f95aad8fd3338eeb0fa8e0736f8cbd5d388a7ae72ee74595a3bf22af6b132ed5abd519039754e4384822759f5cf7b35c4a661f35d74c4e27f015088e2d8baef32eef46fb2ec8b6b6aedb798bbd465e37911c5bda5eb883728ba6b8fbbb4d97c3a79e5d829057dbf606e71da72dc5b35e6447d2659481da06486b9b848d799650250d799fb520677948b73a01a39c73c33b2d1fb4ee7527b4d82dbb0e88c120303a1c829d690247d9d1bed2b733916f04a931739e6ca035bf697abfaa4c31ea40e4cfe6bf51fe1a6fccd38e5f04da75d94b594e41449fcba4fbaca5d665b711c153169889ae69f3756dc15053129113f99b4ff4ac59ef690f))
(br 159
(br 203
(pk 3 6 0x456277f726f311)
(pk 9 31 0x133a534d2c488bca3e88a138ab4065ba2a6734c308f7d3f0544b5556fe17b6afd7a22edf331e04ab0f06d9eea6f95c27809c4bf0346f9bda2049787d7a0f87b48d78afef30631b214f33fe0fe988e7b21f937e0f454a976f61a3118eed3f792a509f3205a3b55df054e209e36c79cfa76983ebf25b456594470cbb43c55df455192ff5c963b688deda9c769d64155588ed37f0c7762f4e388ed3d273bbe6769da496ab11c1e042dc4f00f2edce0a86da65f916d1079106c1bee9b0c5959ef253bf6d345694d88a2c1134e79886d154dff38b5c288cd79d1dc0d7bb55ed3f248ee4f96ecbb2a812c5fb026e62ab38073a7d1bfb79324fc89df799543e8a9d19ba9ecb9e0f32919e5a61f43b5db7b2fb8aec9f87faa4c88bdddf7927c6c67119e629ec1e096a9fe23b7edbc1a0761fb76cbb2a853486c1e6724a1cd7ca31a34a51cfae11b2ec6ddf6936ffc9e60ce7fdcd2686ec8366eff737b4d70221ff9439975d34096d3b997dcd3492a81b236ec7777d56b71afcefd87c4f14825e5a10362a0fd1c4342a699b7f8777f06e621b0a3f7aecb3a293df6bfcfe1e5e690cea10965d997ce1bbe2036aa2a0f33e0c0f9d47e5b99ffb38de93))
(br 184
(pk 5 23 0xd50175da6615a0d5da2378affe8a84d7c3e4b5ea6b3d0dd6ef86c4e62b22d)
(br 124
(pk 6 20 0x6323ff3988cff7eeb25d75a741ca4c4f3ceeb434dbf6277adfcf7833547ce77b80d90cf9da514a50fd2cbbb4da0126cb340f10aadcbccecb11)
(br 154
(pk 8 27 0x4eb3c12cbb3bfce5e1781a8e2329bfd152fda72608c651beb63ca65755ae614f3989fcafe5ffb40e831dd3629df713cfe836ce0f75258997ba9d63be5b0d0da7427976315705448b731752732ad604a9dfb29b4e319620bc9fbdce13c343a897eda714be4138a9b070ad9cea1e5f8ab452f0bfab3db8e6769c3b062fcf2c4ae5adfb338c56eff4494e5369dc4f2eb69cb599ca41f675c9b13389d60dfe1f5e98a692d981f31fdf29c777ece2ff33592997ed386e628a93d3)
(br 166
(pk 9 33 0x51c99fc9b02da89592f94ccb8de0b566ad6f5e9a7ce834dd5ed332996b51c9f3bf4e1d9199448125ed11bc14afee01d7d3a52fd95f3980f1ef26d58d1fc15b554268777c541bbbccb8ee571bc14be2f1cc993bf494d362db4fd44d97b446f2b93e893f614a7292a888eeff711fc01fdc377f94933f9553bde13d253ba95fc66a9dfa7f5b72b44da24f82293aa65ce7d3bf5d45b78cbebf1c45eef3394efdbfcbebd2aa2415a7355fc45b73557ee78a3dd4c1412077f954779f81dbf633455ba5edf64c4f96e8176d397c0c6250ed9c3be7110bd5dd46ff719edd3dff7c84ccbbd55932e37a24ae0afd388f8dbee264dd59c46f6dc711f3dff53bd673956050497b4fb9cea42f014beb53a53c54179dd8faed1263dfdd62af9d4cad6611b365eb24594e8969689494cce8e115278f3390fd5db7badce51d986bd28929dc5a70ce0b0279c3b5a56c55067d4eb4e520e62b8d135f8576880afc891515fdf6e22da2dad27b9786eb9be29df1957fe454113b4699c14167bf4180f5dfba2857a25584937fe1102231f1e302fecfae74e9fcbda4f7aec0edad38891280ba7fca50653f5d7)
(br 176
(pk 8 24 0xdd925ce0b75267dcae66e77ecfa9f4d625fb62512e6fc8fcc4ac7f3199b26deea32ab7ed4f7fbf6dd1fbea31fd51a6a646b56f9f8feefc193683b99b66ffc88ab121fec16e74eb2ccc353689f62b73c81306a4093cccfecaf707186f96de5b955ceca294cca49cec855fbb13ccdf915e729e4571ea32a393256315229ef8b8b0711562b74e8e7f7fd9315737fe0c499c5473c9dcd46f1bf65b97f32f7337fe9195fccaa53677d3e6509456fdba95bee4ea32e2ccf65312e2de7c64608d884b8a971686a3a8cf7925a5fe9d6ddbb22a903e88c4ca62096c5d62a9f22adbf6254dfb68c6cfb948ad5bc52790df7c3438fb8e6151d692ca5fe869dd10adf499d2793114ad2cd6b)
(pk 9 30 0x4e7f28ca8f73438b5c54d3ef10755b7e310a9b7c7ee1b4ee9f8a7b4e853fddcd462128aa760cda637a3fbbc1c7f6d5bfc4ccfabd4db3d32876a96e1cc62053aef3f89c3b84949aadbdad9059404fb9382a6fcf7138d8829b0565519139c71abd33012df26588b707294dbf604c79979e209dc4e9def99efd9b7fb8f88206c8f32a322098813dcacdf7edadbc91ed11fb102feca4fee20bfbf9fbc89c0ecf3ea74ee1cd32d58a849fdb9dde150289e8e4c1303bdcda967136c5412dcdac44edbc0526623e36feff4da46a3a2a574daf90e410540bdf5f867b6fc785be53b82ecb4eb55b7739a8c99310900c7ea382a4da24b3fbf7489f11c77d05e43edbc9a8efd41841d317f9c3ebc4aafe020a9b48c27a6c1fd25f9895ec8237e5715e5fb01bbf0c6ee1a763f78cf6267973bbf9e4ce93f6464df526c0a6fc92816fd9edd50f1f825a7dc0d93430103a9eb098a76a75de833d96b452597e57368489cfd83936fe55adc9beb0fbf66827fb757e97e5907ff))))))))
(br 154
(br 124
(pk 3 4 0xf24f28f5d683)
(br 172
(pk 9 35 0x7380de5f3ae4d51c253a4d3da2c1f070c668e79ac5ce1fcaa4e71b8c794c27cd0fa4994d6e68d9ce1289b961c5618d9bc43437b358f6887d0f32314394e1f4486d7ad13d81da79e224a1ee677a6a2bc24d713be6cca171aec4248741112a67544cb1af947be7da711d01fdb940e78ccaa5159a9b4e82482716702467049989c520e5c5cd0194e2b0a47cc40673d599dc2dbf4486d9614477ce50a1c3a28924aa53e5db84e311cd145c4e70932ecaf2fc41d274a74488e718d0d9c8124d04e5359b5362fd716f26254a1e65d9ce2676a6c472095728e5150797874a954744c50bc1eda77265b536c346b1dd93de64593eaf1453acbb1dca6d3874cbbda41311ad5e839a273897e0f878e5142bf606d162dc0f9458935555e272366f5d7a5edba1d208a29a15a72bc519ab20f9981a2f1b39ee6594340da8edd275fb8bb5c206a798bc9f459abd1451653f2ec17abc6c0c09f9cbc246edfb4d97b88f8b2a9a397e3be784fff60977b2b2f6912fda904af8a35a706e6c3a5fac947ac0df3b2b973887343bf63933c72e70f94d365e2dc0c9ac4e7670dc0b82ce9ce1201de85607d71c57e7ecefdf)
(br 102
(pk 7 25 0x1c2cd12529b044bd47c3c72fdbc8596deb567f2586e2363ae338a1e99e783317878edfb04ad38d7ae3d79db86b078beb79af5a21d98daf43d33339354d88e68990f5f87b5e333381c3d030494bf6629b26a2379ef8efd6bce1af3024a726a9d44a2a2ab9bc99dfb56bcc72af77c96cf71007df7b)
(pk 9 34 0x5f5653b2eb9fc89427bcc1e1b4d5a76de6c7720b9caa26d54551b06c77ce0f3bc0c1bf320ed36a881a87daf649b1d5e845d703737563b97827874d414823184fb5a757847ce7f3bbe64d8e936ce07d963d889ab11f774fe392dca7a6fcb2aa31a2436e71dd3ad3904143a6bed13af58f26d2de6efe9896f615517ace2d39356998ac91c277747725b4cc564035eaad51c72cacf77c92dbb686e6f5ca2cc1d0d9e9643b3ba9dea2703acdce7a24e5d9e4cbd40f5c2f4d44626a1f5de50825ea1e217e54e2cab3baf424f31f88c036d1dc3a5b905fa675cc1c04b3310b36af26fcc8fc7524a9b25829b66fcbdb729c37aecbbd339d4bac1262c7af5a73379abc1ea27591ce729759043a274bc821d79295fb2fd7a62af7994f11c124d73c2ab9c0e6bc4bce567b4c3a55fed7a135ab627c5fcd7af1987bce285131d75ebcc9a86eb40ee995737df2b33c3bb56c53ad3b9c4fae07799351eac8622f6ecbf07e4a7c67e121bbf6790ba75ce8a69e79353a99d64f469ebf99148e5659c34f671ff1958944b5abd56efa747ae7034cc82b253a24cef30ecd))))
(br 166
(br 124
(pk 8 23 0x4c173b46816ce4c8596e9357bac06233f06e35a3407f13cb7c05dfcaddd3497c1cae0bda7493ac4e7edda291b6e774063d51c5e8afd7c40e37f9a925a70902d3502536da8d1d97c8d2613552ce21fdc2c5f65f8c2687dd89ae9135071571b1205b234848eea8ce0ffec12ee81c0495a9131ad1a2d9ddf21de70129abdc4dfb0e8b62373811f13c6338f147eeec3807bb36e8409551ac64cfda70eccfc807b743b02314d7dc3af3298302b520705c48a5fdce26aa707748b6837ed3f9d)
(br 101
(pk 0 0 0x0)
(br 156
(pk 8 29 0x1c8edb43727d7da24ae2f313388dfbfb3dfb8569d0e0236a64f7eed33334cfd97b6f641bb169ca129379c215f56763beadd6a3bf4e27d17abeb4390df768911cf7ee13627ed9c5b5f099ef0bae6556dc0e0b2b15615c2d39ecdf33bc6fe02ffd9fb5f4cfb80da7ef1c8b6898a97d8bdbb3115f91c5a404ab39284ccaa7f018894b6a645bea6a90ea79d2e626455fca53bce18fba6a8d)
(br 115
(br 116
(br 172
(pk 8 31 0x1f11f1ef1e30edd9f4a8ccc3e4fc190e72f1637f6ebcb9c6a32f56f2b5c538b013f89c5ed27e280da38378a9327123885d82ebb06bda7d159be4905c37739ec12df66857db76873fa64e2ab1c86e76016ac12ed22b105da36deeb2fa2aa38145e7f3351ecc7e223df9b48ac51266f35a2f27f1f8acceb99ed064da243f151d8f7e456b7e23129aa9de473cd77dd03b44d5a2bacaa660aa388eaee64e22ff74532f34dfef42fa2edb7d58dfaec1c5970fc40a170ddb74c4060719bafb38837e700c2cf62bff)
(pk 8 30 0x8a053f74d15b7bc58ae05cbfb45ec4576dbef5c6619c5ad04ac79545e7bee85190a0bed05da71c64fd73dfa24673b7762a24baa7c0e2fa257d8ce76b2bf26462c9f05cc9494fefd335f7ae2fd7c3378a7bff5e8d75f84f051bddd57acb4af4f607559105fc54c5cedd81c17ae39750bfbd732f813ba2f24b465f05034aa9b27cfe56cfcbe53d46438e676b687034a768ddd2499b8cf4c630fd13156df81c17d6954febf017776b5a489dddc73daf5c40a2faec590fe5e155e07327aa95a9f774ee8ec9235c575cce7f9105d14a73da255daf68e21dc22b2fc373ea6c76c37ed335d12dadf5cfaabb35c2dc4ae702e399ec46834528ffa023e2f85fd75fa65127106f15a4db5bd62fc145e712f8e43e928ec04aa47))
(pk 6 18 0x1062327c442256696613756a38d65f9c60d9c7d4b7aafcfaebab4f65b89a2b6b5c635f65735a0d3a1f1daf5fe0ab9aacf6eb3339))
(pk 8 28 0x1b7bca769dfe225fb468d43ea9fc99ab1257691aa0ad39497c9a353f4391af6577ed921c0556c5064d43baced29d158f635b75c4c9149c727c159901ab69dfe64f79fc87d20882bef02fbb635631648d3eeca7939be21ba1d8f79de14835517f6d697fae3876a9d1a89098173bc286e3389ec40aaa6bee3af5a4976870b1fe4c1c6717dfec7f7abe8e10756d399203ef1dffe8978cd3a39060e8aeb9fc7c2f3bc987cb9958ae76dd955a4c51b361f1afb20a72017f1ad78b039fc721f23265ec6bd94d9f1233d9c7ac0ad0bb1c65fe23708e40fae6ec2bc606955a60aa2492a394ed55ea6bee1c9eccb8d1d)))))
(br 155
(pk 0 0 0x0)
(br 183
(pk 6 24 0x4d4cbdb7bc8757a7f1ee043a6332af0bc24ae0bc9f39ef472a8047c4499eb00b892d350dfaf36905)
(pk 9 36 0xa27ec9d7ee1c6c9b4e69db7f23dc99acf733848a3ce796ac3224cedbfa6ae9e8f5699388250dc76f8930e753646d362f41ae62319b9a425fa0a5ac9f61b349f9c4897e36fbaf83e699a7a0a3fb29b4e1d27cbf0fbcb699c996ec4d36f1cfd8fd561f51da7f706f166fee54bd69a7baf86fe702e5d9e489a627ab642f714504a75fc3576cd0873b9be5509e9bf2f82fba7e5328af4a534bcae28c3157f532221f2fd880e9ea698b9c14a536892f89baec81491ea80d367f331e9784fdc1286cb0eed33e51fa5fdd02f7550e4e6bf4fe2b04a8f98d334659afd86747e2324955fb692f9053a9b63c5f34fea28735428246d2f1dacfb8db34883993e1b7132b6a1fba4c029c213ee1d5e8671be75919d7ca48733bc96e2d94af729fcdb34980cd59d0f765ded26bf06cbe64510eb2a8f0c8d7b9ee8c68e2a1c6f6c4a9a4d9bf4e39488bac129d1ed78667a3b294499d5e834fd36f373a584c13510e99ca4d396adf564b4569cbf0fb9dfb2b9fb02547dccda314489ce7b8486dfb4317f74064511b873b90fd6fd3debc7a7bc18da5e13d78b4a6c06577e88bf637b17981)))))))))
(br 155
(br 163
(br 136
(br 132
(pk 9 27 0xd24db4a8e8679e78f9dea619bbcf9cfd273ba529a4154f3cd428a9d4865f4caf4e3ce0a37dc3df6a3adaa7c2722e2853692a8f93eaddb1564eeec683eae3f7cc9f3ce2a2ad3a34ee34ec94cc51aba3e94f06e5214ef491bfce41eec830b20cee46f090d9ce7509360e8a85b55b278c9ea7deb851537c632ebcdfb1598ef7562e75aa6c9be4b5979fa3ea2a13c56ca95f1119be2955f514b1793f5c66839a9c6362ad370a7446f3350714cbb04aa3e85b4b6f3ebabb7a9b3f58912155d8bb1456cdf792a95da7cabd389da4129518cc769fc367cab2f5934d1d5a44a53fb8ce07455644d6de9d03e9285151f2a31dd3251dc5eeab0ed98c68a2dab488573bc9d964581ca7dc467b4e9993f454a4e21dccb622f0559f6905c503c33cf9c33737df155b61a9b7e9988cd3bdce4573edb7be795a39ac84572781ca4f70da565fac1111df979ee77b8f9c25ce2af7030716db7bb3e6f88a37a81)
(br 167
(pk 8 30 0x46882cc0b6e82e1dd42a3acb6f5ea65a64cf914a1ac7e19cf94ca96fdcb015b8b1a35e5954f39414ef454059416b66bf643e79a60646f58628a79eb7137cbeb20f7ecebab9b218d66645cb8684b4d83d34ab06cbd465ba80cdac99b855efdb9dec09e09e29bd7afdb0d2a9059ed37ec3f054be531dcf1876a60eebe190419bf12bf6b5e4e5cc6f4fdcf660790c12d78f866e330fea07c7786576989c12bf404bed690c0d3352983fd4081efd076ce2a1f955361f011cc1f4d82abd576fd71290d983c66e3f59a9807ab3d3e3c5b119bba82afd790e6bd5597d5186b55ae95e897e954ae1f4d80f5822c48f829043995ebe8e02befc05472eabecfb8af4d864b4549f14c711ff77ea347775b5)
(br 182
(pk 9 25 0x373ede84ee79571523fea55cf91acccf8352284eaf6976117d59e661907d9f55a0c16d37efe232c5629fbd209f4f38f76a3cd43b622a7d0965b49a79eb4528d4548ae500e789cf9c7bea6665d2b505d64d63de94db6d06af0acb15b73924a1349f599cb999cdef4295dce5b94d582db68334d52b2eb40ae5d474c9c5b7a1f93eaf7995e243ed699b9db715590cb06d5af49c7b1f16b5e5262cf3db05a4ab0af2c35672867e8e38c6a9e83196c598fba5b76285f532274aca0d9f550638a1f57acbaa6ca126dec0c339c09433ce526d4f1388bf53ac173b872c69cdf51947f6cae04c18389f4daf5e61b98824ea62c29d4323ee08a7e9813c2896ecd3a6c1c274482d78cff7e79d5970d17acd9ffa5abf53764b503fec2872aac375e6fd78b2205427b4e5722dc222b3cfdd)
(br 192
(pk 8 33 0x3a8ce2572094c4f0cccd2964f80e8b7a456993ea161a2ad591290f6f7e8fdd24b03b848955fe61c70e64cafdb27c4ce2a1a52d9f51120d74ca8a80c7769cbefda6564bafdb53f73638f5835c328536eb79aca8e294f61e01c768b0cf2c5b27f9c27d17a6c341efd11454cb9b26d49158fc9bcf752b812bcfdac97d15fdb3995e6f65b767ed896f3f15b30dfb31ce77f101ad3ea57c18c340cc86e95f6a33bd2bc9e181fc2fd112bc0d2b89d65dd69ab20d5e0f451d80a930439b2c027644abd327cc99ca556df14186b66b50eccd1f8de22f891283fa95fc2fd325efc29a8eb21e59fdaec7bf14d7b7c09533d675e7fb8bd16cc7d22b6570501b29fb86024f84595c7637a2a2b6a397c9f754314a66e44abdf30157127d7ad394d2cbd2593b0ddb)
(pk 8 24 0x3f48a56dd3dc30ae3b94fcc837a5d19707d781eaf0a4590d3e38feb0d15e1520816d3fa572e94ccf8ab31c5fa5738d5a5f2e8d2cd12b52fa6c820361a4faf4bafdab9933fc269222b94c399a705ced74825ef74e1530a75a99a93e41fd08a85cede5dd19a8b583c3edeae9bf5d906cff1867ddab88aeecbd8d685e46b86ccee8287387e22d5912ab5dd2e95c27b4ecf29e7cd091a337d22dfa1529e936ea2b4ca6be69775e323ee2b9ef9f678294f28f71153d369d46b85a6d25769db7b3e3197fa8670c86fdf75abab3e4e09ebd2c78dd5869c64b6545845e7e284f32cee1cc11617864fab44427ba80fdc65bde1b330d1c74d8717d7b99ab88714ae6394c9c53c9f2082a22d332cec163ef3a7453d8efdb44ae65f353781)))))
(br 141
(br 168
(pk 8 24 0x115489d1a9bd54307da22dd243cb57998cc1ccfc11ffab941f7fc2815127fa91f3fb3e0fa9a6da20f9399fb8a4cfb93aa96ef8cc5aad67b2b9d9ba5529a25e4869f13957faff119398739a01f484f07e6cf7c146ab7b2bbe4bb24d69ea19c337dc2d138af5feab578b5faa49d3ed6dd5a2af1c4ab8afa4101a770fa24aa1dca6fe44bf4e77fef81514f386a7e96fb92cef89d124b832282ba9993e2d9a27de51512d10f9973e92c53139ddbb182a67b77bf80d0a2d578dfc91f47f4d0f917c24b20b9287070a53fd92f)
(br 180
(br 167
(pk 8 22 0x4f8d54f9fc8bfaab656452d2251516033bd15fe627ea2bda342b4953c4e1f4f89f3b89fe6e41438ffd47f0a77c0c62412d67ef937c61777a62c1f52fa21bf969fe0eff5fd7a1ccfd2d01e4f3bc1c5a9d9f709f59738ee7e855d46bf721e69042dc53f6f5e4960e33ddf1f53e00fe3de1ff71041c56b24baf3540d1dc5a7f0ad8b05b7e33738ac90fa81c3c2706a5bb768fcef37b2b55348dff395eea06ee38afddadf8b40fc9)
(br 122
(pk 8 21 0x779a6a486ce77ab8b73b47e4b058ef2bff3bf84860e6a5ffce69b49497c964133838162b033ab4856ceefa8e5701b842b071ff4c9736fab24c9126c7c224fe991a0af39cfc4a34c31cc535bc4e3f3c53bee256f9dfab629e4f0240c6fb4e8e432d1a6761f65159050c1fdc2a4fb76057bccb86b6fd73699fc637980c5a072099c1ea3b881acad16494897bfa455734ffcd1716c9e6995dfc0606bc58df3fb27cc95ac9eef913278e63dd716cbfe11693fcddb34d733d93e035e2cf4489c1bf39dead7d439ce0e87c9)
(pk 8 34 0x1978aefb3c3b815117e8decaad4da359611dd815117a6a428a629330e69de9e39f62402ffbf1c1a3eadc6ec294d12d365876fbc27f848ddfeb879fdc024fb35f7277f7e94cc5644e06b751828716ff7edba0f64f578733d8a53f74c3fdd6bba393ed3993def4ba0dfd618b486e36501e39abe28db1cd9eff2d8cfff1bdc4287f453229b318f817750b7b6960ffb63efd2dc064b5e9c9cf77c077789dd57beeae0f83e4496f35583d7a0b37111f73e994f07dfe275304f0690dc477a42b0b51652359e6f429d313f3a3f117df3bed2adeb73491044733fed9fb11e4b3cf27f4372e50f57e8448a9f3159ff1959e44628b0572efd4dabcd)))
(pk 6 21 0x15de8618de0c9be64b2d823ce1c6975940e0926b57855e531488b28fe70c0ecef721f24078f80bb9bfb2d)))
(br 166
(br 168
(pk 7 29 0x450adbae252a36b637f79fc5ad518c5b38ca67bf24a5129d41a6c0b8c9d508a4ab5f155b2cae894dbc80c69ff093f9aaccf71cc2b9d0a6b79c2cfe94a834da74398fde88a0bfef2adaf2ce888ad5325e41253d36148b4494d3a83569aacd5bda6343ff6eab57dec55e67be9c29c6f2907d4d36fdbc9ffdc8ba406ad59799159827968cf978655f5)
(br 179
(pk 6 16 0x2d5eb923b11b2c0befa6fd99d560282acc0d22d8808bd6606b3f121625bdb24dfa4a5f73baaace20ed1)
(br 180
(br 122
(pk 8 24 0x14a1768d672d64e6a609225fc497bc2b4e69c1489531f3bef40ace2642ac469a73b21dcc4fead220482c3bad2df718a29ef5ae138c3e295cb9efa6928773b4ea8461bf15ba9ec160c8a6c7dc0d1519c1647ea50e0e07d9703af4166c1787d7a2e396b27d3699f79bf02e6731856ef3bd8b039fcc70df921ffeefd0a96e53c1a8de9b2642b4c634543772e63b883982afd2a308f8b22ce209454c751ce37981)
(pk 9 28 0x318b624cc8b8e33b10ee7896e80dbd02ccb4e607e715cc4a63980e1cd7b367122a5303b2e0c72e9266e6581c3ef35ea24aed3a6f04a3b076f0c2f06a8fdc2225d01f241897c51bd829278895dd40545f06cb8cb2f33a9e3129e0d26c67838905f961a8cfb7006c51f071c50604854c5fbd310e0fc914cc79c081ffd0ae06b15580d8a81c0737877ff148abf8b5f934e311dc2ad6c0bdd6dc0ef5183edf14f37b4dc49f1ffb702ba7228fde83e3783ffbb7e00a29be50bf6c49f039ecd38f9107ec876862d1acf6ff78db74ff4734d38e0a96b27c92dc5a8e929fa7c4b46b5e9fdfe3e0fd92f585d8c7c9587ef8c7d5bda73f93ea3a67a80a81310fbf0a16a9a2a294f24e6db96ed1ff5b7e1d9880a2adbf0688bfb061bf8943262edd0042b5e078b253e2ac2a015327c14afa39edfe2b6f925bd05b12bd27c7c3b82bf5b7ebd313f4ddf754c060560c9ff88a60d6c9fe1f2d61be8eb2dbf4302837a8a79a65337bfb7df143b84f68d6dc62d88afcec10481dc93ceec37c1952837813580fb7e0555c7166e313fd5c0b4faf5a7de448f85281c6f06b150c4ef789fdc4bc057f8e69b4191279fc9f6dd757ed324956f51c62a4ae075df7))
(pk 7 27 0x6dd3160b8ad4af5e2da19743715a74378399dd892b98b6e658cdc09164fcd62d9c75e3bc54d877d334d4c20c083587e60f9e7a6eeb2cdfe700871b151ca63e0a2f8d117cc07542184f96f6dcfacf95db794d7dfcf3d38c489a76532015b3ee7f4d8be120a895cc4d8fc500edcf3713cd89674e59221c65ed56de31ab388fb14b3ada747769de444d614af35ab4fba57fd2d))))
(br 116
(br 196
(br 132
(pk 8 25 0x9c751de3224f1c5b60bb348e60e6895d4db75c9e14f251dda143a6ca1378879f8ecb755d912b278119224f8a3fc8958b054e208c2e53e94d87dff11bab4c9c762f7fc37466fb7fa77eb78710a893eeec6dd9d04f1f92972e0b09e7bf5e97168a81c2aeaef80c773238b499bf813c6fff1dddf694482a65d4fe8a276251c67fd18e94d94c4ebd225327cc9fd56eac3399fce0bff724538aab790556894d9889f3ead3be531be33cfffc525373d69df56c48edd4754933b2eacd35718cd9d599a41c086677d38c599893a4ff7f14c0b4e9b756dec816f3f57a44a0aab5938b27d1cc44602ba8736ec467f33cfc296ac57fe991f)
(pk 8 31 0x11fe8229b4ff45ad39a7a437f749904fee85035270a5893fb1660702ed5bd4726593c5aca02ab15f3c12a7e6dcdb83f583781546759716cbfe16bfc2d996f8cd6414a8d475763dfff89f4c032f1eaca294a8d56ab6d511a7fe30dea3bf8f9d6894ff3ac0657594db4e65e4a33702ecb5b5b569a5a703cc9d63e546ade01fada70f8e6a3de8665a169db4ecfb4a7e5466affa8eee9fe28991db27d76033dfb6e7ff8d953357916b3d9f04a44a546addb2f6bc0d5eb85ada244ed38de45b57ac5c72d65bae5c0eab6f26fbba3b4c9fe04fedb51da6f1662e23d9b7293fa8edb56f20a1dbec167bc80c690162d3ef24b2c006f687d56566ce01fed5e5e838ac469f9c7bed1))
(br 201
(pk 9 30 0xfeff038f82a57178a69f77cce895192e915c90a871924e114a6975395512bd17b8b54d3626dead362989c0bf66d8bf7a3880bf5c21c5f8b1feb4ad6f8ce41ef9a113c5ec3d51fc7c717e808736da71ffcbd69d1907c2a5ecda281463d43e43b14de5c54f6dbb049cc7fb170b39e3b42160680d0714c3229f242f0650e7d2483c62a4d8f81ff62197b92896d81d5656158bf6fc02068be4645377c16093eb04cfce15d068c914a6436241010fbfdf883a6792d7464efd5b0af5b34ef556154f8973f852b92bc5fed09c5141561adbad32f3385adf47c4514a3b6dd0fb4cbff669cdd1c09039aafe059d8ff06db99d360499dfb43620540fce04f92d26fd568a5725c63156dccb89d4703bbec35365f448d362febd5d664387c4e43aaef56a43ae9129ff4e2289f664327225fddf0b40978076e5529c2f9b22569c3fd67580cc3c9eee81cebff2f7f6334e653a1da2b56d80e9)
(pk 9 35 0x578dec35a6ef67bf5c5127edaa64795d04f7f6dd9f0a7537a24b7a68b39c2ba893fb3edb85cafeeb4314fd4562fd8278bed784f0558698b4dc4abd4cbf47d1622ffab81514f14bafda989cc8d5dab027d797ba924f4f8170f974fe37aad9f27c9cafd29b6ab4e00a978a520a7ff43784f1a18a4f84f725df7edb7e1f19bb0d3bb1f8d64115978839e0576f5ed3843afeeb109f7ec8b519054ae67af53c7567b0d6dd33feabd4da5a677c1aa5daa298970ab6256a9716d08a569725fb64f0f85ba65896641d96cd966a41271f4dfcd33f98827fed368904abd75988b0a5af0fad4ba7f5ed90de0f8e6e252b99ca696f05bca720b846f69ba17d19714505c894aa4e6712b6e8f9bb1ccb8b19bff95eba2ed5852d97503ee29f13f5a28cb87c581c2fab757f9748959ccce4dbe94e4e24b7adba8c84f13a24e1b24e637bc94ef16ad2ecc936b2496bdc9d114ecab2434949c9fe4f2ca9b4ea96532db9689fd389f2bc73ef914f8a7ddf64f16aacea56cc9967c27bf512ffd65e9df4facb54e12ddb)))
(br 168
(pk 6 16 0xf2969a29d16d11dd259b14e9bd2697ede8865f14efcf268b73e69d50bc0fc9355c97399c893515aa86e48f9de8a0723)
(br 96
(pk 5 19 0x77b3c0e4f9892d145e1f685bb05bf6155e8a9ed9412d5)
(br 101
(pk 7 33 0x51f15a35a4a4ce418d6d3abc44d3f23b9973883545e177d961404f6cf430a1076596fd363bbe2c9e1ba037eb3d0f6ca7815b61f17a0ccb9ed152997d3acf33a909a0ea43ecfdb80bf0ea8fed39a67787386f403b4d9e5373a7596db911df498eccd341857de9b5e948bd880eaacfad4b7)
(pk 9 33 0xefe7d65b6d2fa62864f14316bfed26660e7a355b34176d892a427e1e844ba0d9f05fbfde18c68ec1502e9738b76bd41b3eb56712e1636cff3507fb13e67388a52edb77f6e51c4729e67f7fa0dfafdb92db9ff7acf9751adb8aaf033eacee48ce4668ee4da589b6650aadaca646f258ee5f41e98f367d4151dcfaf29b55b284ce4b798ec16448d2bdb077035cbbbda45b660b4d590225c5b41b8897bd0df4b8b61bb4c5386741c7cb360b29ec1629f3980e180b75725df285a4c591d5579fe46b048d2b26c67c1ea715eb302c50119c1abcbea48634c2f54d82c77695506ecb18b53150cc1bf19bad3b3db3898b1399dcdb025399d5e7b69e71bedb34a5d157a8a82e7b43db8e4b4a0d5ef3218b7b615dd028b37297f1b7366c6f1fd2c053a8aef9c4772faf7f6339c93cf6f55dd4eb4c976582512fdf158eec187073a8fd9fbe4a3f4694a0d9914adf91acc1ad3d80d943e4b6aaac07efad5365e01cce62d51e383a5e1936ad5e1f01c0c9665c28754b75787dc97ece29b7747673e967ccbb6e4b9880d9644e7fd34812d))))))))
(br 133
(br 136
(pk 9 33 0x278be30c860680f3c174326c6e2a310f0e63189608e4664ccda4a1c71c8ee0f11608737d2bd161381a4ba483bbeb3d7c27b2046bc3d309c97d2e11f675ddcb0b70ffd8b707f38e37a2b477966f92c7d8d6eccbd726d255bccb294878687756c13da3f1167aca74162ddaffb70e8c2726e2aaf2baccd0250da351115cf0560b85fb3e809fc1eb23973b5da257eb34b5d965221b1acf7eb04f64ef58a160848fabee121a5caf9a39830089768ca2d31114548ed8ac86b0f12e7214baed23ef75c29d10c3e0c67fb73f5196438a815e97cae7d775a69a015170a741beb73e53cd0fdcd53a7d3f80d86bbda36b60a8d613d5a1b3cc3e3794a6ca6d180c6b25c897f04e98fe5286f7126ede0f8127c0f9bc8937ba0f9be2369c060a93e295dd0d9c4ee0a8a5714d9e8d2746d5a7feb08ace90534bbbc060905d301758ee0aa74a4ae71d765db)
(br 166
(pk 8 25 0x3b34ebc31ce855a31016909739561b0118fa83e5280489d58a6c12cc37fc48b5a15f2e3377e97c635586dfc00b3048e72c47cc1f4f90d445229a2ab2032c915895e6c1569dce713bf4b92295167aa0f8a714e2d20ab0472e72b825afd616599c5c905857cfaa6ab116598f8cb0922049c986a23383bd3541fd0f556a0d4128372582fb9651012d003157fe5997fa4fb970a2044769ab445d62d3f8db842dd53be74cbc105b0c04e486d5d265da8dde58edfa2db5c050657e49c90a82cb5ebe30a3aad7d11c6a3ad532035ccf1ebbe27fb88d65137d06460e70ab927f670dfa0914a3975110733b35fba033925abd28f9)
(pk 9 38 0x67a1f58353f8ac157ec475ab2b92d34568c7511d1b420973fed8ad1a86c374ec89c7fca1f048970a9c5365abcd7b4437f5ebaacf6759684c9bc6c820680d1f96e837e8894a2ae711ecb4e5f2d6eeb4ca78251415f271578ee4b87d98b3d77ad50475ce2ab169fd368a1f0dabd88a665cfad312e0fbaa4b57aadfbe64bad624d396f495de25d4c89eb653880d9a26c4eb9d412536abd9e69ad1872ef4b81a715ecd835688c6be7255c69cd0a3d8bdf33576d94e20d56a9b890512fae3193fa734e06828d8d389725e412bd06a712b8c6cceb0dae6319c40d6892ebd1db4dd4cdfc4417fcdf5cec40faf93e7f3eae6f8bf6c16573a18bf34476a88af98ecf39a454aafe13c7d66c122bbb058eaca86dd88c728d7355578e7d6b99f38aa362afec22dfd358253f79ced71dbc62231bf613db7c3fdb17cdbd19245fef7357ee6c533e851df0c3ee72aab78733da6416435fb1cb976ba2a237901f5b46ca8836eb6b8b5aa1f25d3a25c8dce7b6897cc74827d7335918c8b5e5f6887d567bff05365c968a8b481)))
(br 175
(br 136
(br 115
(pk 7 22 0x2b40fae67a19248b61a5d51d5ef356c1af4365f80e3fa8ed8798893fa7b664b5c6b5aa0cce680e9633eb2d53651569ed157396e35a1979a40879fd3635955b7a8e17aac7ca8c0f5f2eabc1547d0fcbc156a623259cffae45947bd19e935f466b9107c8b1bc9f209921b03bbdfa2204ab4db4f58cd7edbf7)
(br 91
(pk 7 23 0x1fa0f27d0c09363edbc1a93e9755eb81e5280297272e88606be34162768d0ec11cb71d9cc37259ee37a255f99ae13a4a9777bf4a61bb534cd00afcccfdbd3c9a472049bd5ce031db44bf5e937f51514aa23dd6a50ab57a7b7387f74f768d4761a4589de65f03c7c972fd34970608812ffacf20ca6b849777496022714d3489375c1bebdb)
(br 73
(pk 8 26 0x29d6a07d4e0ab9a9886c4eee90d4b99402d7337bc3325dd1eeb42f2316c4487b628a9cc4444e55d74d2697f6ccf026df7443771666f74b8e1490be739f04f712fb6f1a18bdc3bb0e4cc280c493b6889732ce60c4b87cbf9b2d413cd318976d810c706f755999fa02d70f75f78fa2fbbcbc63d3c2aa5d9487f8af4d46648c62ec86bbc0149860333031a9ed8b5e8c069b2dc8636273eb71677b121fb8633bcb15e3e62ab18dd666536ece6a87f73e97ed6cbcf7d1144a397e9f15)
(pk 8 32 0x5cc9b539afee997ea49e2337c969a65f5679de319126fce431ae7e43fbf7781f6c08fbb976582e0eeac65a4dfe6e14cbd3597a786369fbb32d6e304cdd6832b8e919468386ec65bb2dc6379678e42ccaaa218b793d1f889ee077d11a489253c48f70dd284b746af50d2425f6f2ddef20f758bccb07b6cbf4d5e8bdb8b44bc99bae6c276a36890de44647f960e6d85f34c67b80d79efa7c548a89f4cba412f8298a5de6ab4cabccca20f00683fb8f9167eafcf34c87ef5d66982ad50e3f98a679cbcdb0f9af6b9425c5f6a2ff6d2c25c6b6b9ef4d56270f99b29152f9a457766d9cef73e97b4f13829c9eed77587de62d811afb6f7138edd6d1b9a82c173c2ae9e8851e4a532f4c88abde616b2f314192fae9acf139254ddb18cdb513dfac07bc9ad1828bc1fdde1))))
(br 154
(pk 7 36 0x1567be9ad4bdd69bf6556f4d90ff0d532aebb44ce7b5799905a726dfab5330a331b1381b67fe050700fd62fbd19afc4d8a556feb5cd127f5798b0d3dd98c6cab52fe9e7fd1cd31360f56554c871d6ad3cce06af5fe7b051f16ac34bd2c4948b1bc829b3fb6e66d397cc45fee4b05238a6d3ccfbe3c71b2fcc4722f1da343eaf2d07e692ef3)
(br 168
(pk 7 23 0x9919e194bf623db4dab7a0c1b2246e9c21933fb9cdc9b535f8471f21edc67393f4537f0e6f18c65e437b811fda5a799cdb0bca5a343effe56f6970b04722951538d06dbb4fa2cf77c96d7)
(br 130
(pk 8 25 0x8ead2227312fda25f7c46b4ca345ebd65435592d5e9af2d3c12d89cdeac4e43111f07d7c27929c633916c111cd21e518e8e8db77788bfd88b1adeea613e861ca18fb6f7efb8150ff05a79ee4625cd67bbe8a60643caf164b38cbc33a9bdda308f4c56fdbc8280ce311dbd70d377bc94fbb9d253fb44f61b8c64b4d23fe25c4e5f2086c6f5eb45dd46bf55a0a532fc3eff3daafcc06d17b6718c6d77522a7e9791671b4f4705097ebe617b15586bfea5cf66722511cc57c6dbfafc1cebcc82d7e355eba640d0522527c5a7188ef31f15bce753b6ef2f9ef1509e996de624b8733daac5e1fbd0250335f4471aaca728471687836441faf51)
(br 124
(pk 9 33 0x68c41fe8ed37ee3e1b8ad82fd8b63973835430a569bf8f76769913ba1f8901d36043c17954ce297dc8c334311a3f69c8231b845b2b058e4be22c17ed07a7866ce03a44d86ff76633fd804e5ce2307f0f660eab27cbe87ed18d65544ccb28c6bc9633019a03b55dddb2f4fa31b2c5283527cfe1b9330db66da0a3f17f36db90ff633c116cdbca433911a6abc96d3c29a799c17cc29338c6d3d350cbecc0ed1b9fc92e6596ef23c7b662c64fef1c161b8ec0d522323f3191a727c51afd5195cc5b6a9467c72dda7b19311190db6070b11292486ece03872cf82db86f0380ca4463b17a3f7e80fec53c202dfb338888f6d7336ca7541e6d8112e72cb17f38928d72e031d8b63f838a432435ba43e0b6e90e643993efd11b84ce564499b6e87c3999cd527e8e4ffc607c31fc3e87326ab7c7ff222f466d9fa1ebe37cab3b02aff751)
(pk 7 27 0x5bf5a4528893fbfbc93e17c482c3fd81c86660724c54abf167bf39a27751282ac173b38921a81f777dce467b734749a207d1eb932f67b8a53f87c63ff03fef7a3f5a1f7494ce8918c8b27cbedba295b768abd44d11ee37560347c08d3a39a3aebd2891014512f115ea24a8c37ee0247028bcc956f27db7698d3bdefaacb))))))
(br 115
(br 136
(br 154
(pk 6 14 0x678bf3e17b5dd6ea5e4fabd4c2f45817bd228d876bf027b175b30bc1fdc35ce92c2f4ecd)
(br 166
(pk 8 24 0x218a67f2287776f71339fd37aeeac437abdae62555f17ef40a0fee451b55b1ab0fd1db7a2a712a98e4466efa9aea14c93f75fd147f729af9aeea9c722c5287d7a233b83bfbbf978eca7ae0bbba0681d5e0bdddd7578c63b869d2b4e48b2191ceae32aef4f88dc18360d94fbe7c73b10fbaf98aeff5ec2ffbf58cfb1148fabcbe7a8d4c12a8e2399c0e7b38de6ade458128867738c618e4927beba6c6b5369e0703415d6cc779167b5ec32f7ddfa51039994dd6396be9)
(br 178
(pk 8 26 0x34b4f2ab88895b143f129a5fb5ccb9241f69d18281cdbccfd581c14bf0f979a4a69aa12182e095aabb52d40237150b767e7ccb8281d6a5fa896bce667755a2b7baef67d89a32aa4b12416933198533e36315f26d9fbd112ad4c863bb0cbc7c2fcf2d4c9679061cc14a75ad3c442501f9b69d720aac1bdba0a5f02ec4459e66535ef8c222a97afc776187367992532388a8b2986da5361f3381c440fb8a42f3582e1b8aa83cf73a74e36903f590669eb4b)
(pk 9 33 0xa3b62f862a20ab5f3418ee030f935c61a649bfa28a5934bc5fd1829f37562db258ee9b1474810090c07e6768a055cf8bc14d0f7ad41a31512a30bc71c9bb70c2f5f608e4975a6964f11d324b018edfa1f451cc43458bc77ee3a9aca3d64d6d80bdc39afc8629863a53a8be6c12fdfa3ba24a2393266bac3d94b77e68643fc5823b2587c5fd1b0dcf21f399f9b17bdef45136f3e0d97fd679a599f39739b605a317bdcde05e414cb4b4de3fb9eefa676217a918afc414cbc75eb4c765333b4f2fe2a41cd9fafe013374ea6bad99d614f5166e13c820aab29934066d82394556825cf99fa573330efdcfe440639fab6d90517cdf143af4fee10fe994ccb86d36112fa6c174d893317b05ce397357bbf5eead049e337435b7a8ef886c1aa1f997034a64dddb9c72c133936249f5e85efe872a94e229b693bf7447ed2a2eb337782bba2fe8d7a0e00c1adc413cbdfbeeb520ee6c4631217811ee5e4fb30dea718afcf72232788b17766cdbc45d7497db6cf9e7340eebd7))))
(br 182
(pk 4 7 0x5dd76d809edd65111)
(br 177
(pk 4 8 0x3f59f68c5e67d45b60222d7)
(br 111
(pk 5 17 0x297bbfda65579828f86ccca2026bbbba3259ae5e0abbedb)
(br 153
(pk 6 20 0x75c29b3b322baed39b337f85712298d8cec50fc33ebab49f5535c9fd1932f7ee3ec14ea2ae718c5b79847fcf7ea4f9fcf671919ef6a1e6be7da5b6cf)
(br 180
(pk 7 24 0xef86a68fdfa71284146f73af5fed3178e4b744b18ab9ba4ad6c9f0d8c429bcce6e2ffc9b7d175c4637a44a484929532262a7d5797fb9fa0299510f7530d82a6dd65d114389e488b5e98bff4f1a7c498e90f055b65f)
(pk 9 31 0xe30fbbf5cf7cf94cbed3dfe224b1070cd7ea5f35dfdc967c8acd94c28fa712ff576ef010fe3ba9b6f7782a1f99cd7fd1f6280b111c2feba1fa9c3b94f455193f9c55da4a029f0ab2b4efae0a29c3312f5762385f146205b799e6c620d18d7fb9ecea44625aeb063a7aeaf494a601a2c458de294a8cbfb742d02193f5fdd38e01da9ef152f1ef0c1456a2316b91671829477ffd0456ae253a52ef32593ce3d722c0d118899fa8c6317b27c579bfac2314c15471788fee6b9118cf6af27c0dff1f1d7fca7a43c0f697f90ccfaecfdb81e026bf56df980529bcfac693fbcfadfa53ef1fe92fb916dda61e3b22c5e5a8fb4662024b77d9edb1b3ac53692abbe3bf72f9fc0ad3fad33af4f1dda30be1e5edb95ec40f224b6db3caf51bd2b46e2dbbf892582d33e3127d45d9fca4bde385e76294ff9929c2f5f14f5eb92efdc96d3ddf0a32fff70a7f2a86e8ab9df13ff3ca792da7a74a733b6e5f31af3d81ed3f3e02e7de9ae3e69fe62d5d)))))))
(br 97
(br 187
(br 134
(pk 1 0 0x5)
(br 136
(br 212
(pk 8 30 0x8ad1fc41ada317c36511b522ccb3c0f7c5a38339d9f1f99ffa17a597e07a88aad1bf5b797e0a2f25d5a67652e9441e7f112362e7c1f6197cd14f56a18a243033de3262b9e2dab476719bec65f1cb1bbcb8df8cbefca439d32e28fa1267f08123b6773812195c2a6765b763786c9f63264e8dc27757c3b8abbc866f8f9160b1b7ebe98ab7e97f9f4e432385e4e6de6de1f5d84efe5f867d5d7e7cef07aad9886cd560b69a6cfe993397eaf2fab54caf07a1b976788e1f330203ca7bb335d0091f7)
(pk 9 24 0x5ecad7386349b0cfdcfb766be8c8abdccb8679e7ce37096e82c088dcf8dc098365b3ed1c69c65b87d5e1cd3532cdd351832f1df1756573a2b1f9323af8b12f067753666d1c69ee1668dff5cfd4b3a8d9ef95349b512fd9f116f70b7b794d3409ee3385fcfae6bd797e9a024d092340445d5eed1e7c671b8b5cdd33e58ced186da1016ec764680849e2fabe9e2c0f8ab85963f1f44b8fda38335c1638f3f3b37fcdd143dca769f2fc75a9451a571e3f386f4639f2da795f84990168e3f0515cbcf1da6577d32d14a6224e05fae026796cf059d09c1d835151394c09fc3999717b4f0569f3e1eece1e4d2fee9d51a534d7c60e2421193dfbb5696f22c3c8afed9b9f4f64bb0d1efcc4b78781a5722de69b1f2fc4e4543cf9e7349b4502014da895646fbbac19564b450f98b3e8a94fa61b372d3643833aa996e32e2bce01777dc83036748dd7009393784b355dd35f))
(pk 8 28 0x196f76555bfd66ab538c13aedb942cb0b8ee7531388eba73e8c0ace68d54bf67da7bcc2ffb86e9d3d86d444404cc2e81fab19eec17ab46864df12abdddd7688063986be710ccf5ccbcc996ebfa6bd68ce4436027387370bf4129969cfe5f20d997444b4f6511744768c66aeee95e5e1d969ae3ebd235a35787d0d158339daffa6bff96a285749760b3daf8fd5aeed0c3eee81bd4447133513bad1a2ba263204d76ffb85a667d3dc0b462f979973a16e7ddeff457543c97)))
(br 199
(br 154
(pk 7 24 0x1e645f58eda6533f8bc869d6beca24a5e57af6dc3e75a59e6cf365f0ed4da64db970f0bf6e1c734cded1376aead0bf84ea219d43f69cce27d71ee8bd6d76895c8b1db4dc2dd97c1bafd3c79539a07968530f6679f7c4d97a687ca61497)
(pk 9 36 0x5f29aada6aec9f774fa0b6a2d416ad0f03f5d32db945a7c37e80babbecf0bcd18a76aaf55a28797d1cce68d16572b5befd27519ae5c706acad3c15dd0bd986f03ee0bebd6a36db1aef7afcf95fa714da7bf41556993f97d1577d9ed1b3edb69c0f46b29fc96a37a16999121f59d69d016bb4e0797e889c0266531bc4e45bf5156887c4622d3c96eacf77daedb75af7cc671797c2d33f3347ad15d535e692e3ada64b8c5bba6f92f9f07d7c374cfe08977f334d00c50568df48fccd5ed3caafd70bad6e67cbcad679ed0fdd9465a9ef32891a35af50d155e6729e5fcf9965e657f3dd54519a0fedc54db7b8bcf702ea8de70e27597f3fe68a2fcd69d95ce67cbc57e7fba673a3dcbca36a4d3af3c5e3efbb46db8336d9f70a74fa5713829fddd4d0f9105ff32993ee21cc4b5597a0cce8d3fbaa6b44cf5c1f494aeea8d3f9a3d37740ab319850ed9d0fdd6f3037e1bc6c3dcbd97aeeea98876a665f75f2e7bde86f28e5f0633d39e68aead39fca79f0f21))
(pk 9 30 0x342430d9153c686f88240fee7b1ac0ae79061f55ede4b4d2f299082f210397c8b2988e8b4f06d44f75f8273d357925a72997e2b8368b0f896978a8df0a2fc9c59a82cd13b76abd715b153e9193493de6da3445b780d5f95c4e1b77bbaaf0721f321969990dae108f9dd0f8fe27306fabaf3f9781f5ba99083fc20a78bd199db7b3fee6dd57de9ee5a7b9ff4e7bbd91503b33dc89fa66a21579f8a1f69c665a997e8299d1ad368cfe360df9878cf5437c3e1afaaf4b7f166fb457a1ccfe66ca4b4d69c6c5e55fbb278361e13abc1cd6cc9494a6aa7a8d93d9ccf06b01e7f997cfe07339ec120f23214533f0cbf02ea8b5c3d62294c964f999087cced52fdd69af325c0ffd17e9aef25d9eea53c88f7211125f44034841a9ef1519ebb5534970bc97fd1a321220de429f21b3bbb9633f095ea23464225e2aeebbdeee160a6b2b54bf074183fb605df1a2454964fd6378edd4a657038fdeb15fee3b0aea530f97876bf6988a87ebda6bd46baa2cfdd395e5faf88a876ef377153e90fd7ee45531f5b7634bccb5a38b4d7e17f533b39eb815af34eb2d3dd2e07325afc6f22ddf456622eb9147c67661b0f5d)))
(br 187
(br 166
(pk 8 23 0x218750bf7737ae54a1b18d12baff57b445d0b4e81af32bd4451027b96bba69033bed4a6896dceb150ed4266eeeb85ae5ebf386c2bf5fd1100c08041606af45288b9eb4b52b4ae66538601cf80d22e0c677a0df7403fa5af53ba0929484f604b9db7114cbf4765a21a2a2205a2a2034cfe890d7aa2db9999f5a9457a4559b5cec2797abe5af09a2bd09e89051c70bd8a99223bb28abb22acc2797d5cf1da25ec579b829bbbb8af5218edf43b376afa30cc2b5c23a35a97d13dd053c2eed5eee81ad182a8622bd11c3e1de71fffdd9c0f8bea2cb77b46ceff4542d0219cb51575f3d5)
(br 124
(pk 3 4 0x2bccca2f301)
(br 174
(pk 3 6 0x1bb11da60a661f5d)
(br 132
(pk 7 46 0xd7752597169b03727904b7775b722c772e2c528f89cd7ab64323aac7bf56633708fa586955fa4f804886eaf45b024c6efb3a3f69c9b68c16274eb6ebf11503a2695169bc9e3cf8f7d77f418ac3b67c3e27b5051565577dcece5144b4db777b763b8899b46d79a33f1568d1fb4ed31173b4bc8acd1da84215b777945a2cf77fccbe2f)
(pk 9 33 0xf701935f4092c85a7b382b846f178ea092f1760d176f8a746f2884f6943d768c043ef1da30dd3a295e5aa0a0b6969e9aceca7b289d87644034a24b210fdab4cab0ff741e28a88bf4969ab515b4f5e9459fe769c6de7b810f904a64b0866b39ecd7ab33ffa2399fb50e6bd111bda78bda64e076040d15ad59d7e08acd4589c96423b0187deeef5ab5ddd5f0a28a4b6abbee744bdc473e4597e3b7743e27e1da37f08a81f746a74aa3baf496865f69aada415a33f8ada7ad4a2d5678bf45b7009173ed1b2ddd0dc969a9d347ce28c808062aeebc89d9c1da2ad0a0c0637b45ddd197f5da7867bb468a1f05a759f5519cbed1bba9d73f0851b5010935f4f2e9ee5ecf0577ebc1974543c44e5f57b480dae4b22a0416e7212d4eef191ba7bbed56733fe4d122435aa8977cc77a1fddae0b73bcd3a22f497e65d782506fd70945a769bcb4f110515b3)))))
(pk 8 27 0x1ae1bf3692dc3999b5c1b3ac9d6a4b68ebc036bdcb854bec34efcf94c0c86d161161ef31b9d6d7222d6bdd4f66623348d0df935d37ba4269079fbf493c0d27327c06b509e1cddd29b3e4546d120f938adc3788f7759175e53331acfe997ea35df6d9448736f47bd794d7e0563e1e5a77deecb29916b54d1d86d9457cfae8035e67c3c56d197c8bd6997e92c56daee103d7744d26883eaba8087c150d888eec14482f9b461dafccdded27b03945c22b68bbef746b6c5a97)))))))
(br 115
(br 163
(br 134
(br 152
(pk 8 34 0x12ec880c295e2f00c44fa2879766285eca5e68726119a23f3278735ebe2a125a68380cdf08932fadbbfb427126eb5f64f92de69bd47b52873126cd9d5c62847722e295ee43b8260d1dd5e7f79af5421d1782a87d236dc3b738cc4ae9b3e949ed9dbb276b4eadb958562e48875a5869be5f6062b569c7b7b4260722cf6671245e6d83f5ef1495b3b9f0ea441cc5365717844ad9f1b844d32b6db3fce15baa3f296d67f3c7b15eac773892c45d603b317fe8630ddfb0c2e7a818a58b3e0949d358b6dd8ac3790c1fbc7d5cb48b68ae2db972ce4e8dd02ef61bab47dcf83)
(br 158
(pk 7 20 0x28d3c1fa8a63dd162b0a1ba649fff01c0671be23186eadc79ffe63881c2847fd9973e6d18cfdcfe05535680e09de458ade55a53147ba7e5327c29e71e03e902e374531fa379de8bfce1572538ad3f79bfca6030de5f6dca70dca6a3f56ec3ae70d6a55b3a4cae86fd6d)
(br 172
(br 141
(pk 6 21 0xd6eb8e77ece6f303376192847d2b29bc87428eab90a0e1b8cd7d1462cbea422f3341d7518c370b61ba4b84fbce4fd9cc071bb9cf662cbe8abd63ca6fb0fbc23199d0773)
(br 191
(pk 9 32 0x1f5b750b37450bc772fc20e5300eff05c6ff25f772493178e75423583875826fbfde5a18ffa8e1078df8f1c4542beda516f29b1e36ee6ad0a846f21fbeb9763ca7e5f12498c01d425b37c3a3747d03b8ceac9192179dda6d194cb9ff9f8777f94de3b1e459937a075734727c8b708fa6bc46447e03df7d46b0dd73729b4264972fa1e7ff1f8d653633e516f7c47d7185b495e84a43f285a3dd80b83bc772e6f9c65bf697c53f01d7a70ff988def88716a13052478e79a84df18cc94fce3eabd035176d18d73a60eec3740d5a5cc77e2e64542f1cbee2de1ba0c839e3cfc8fd92625356b76f60640fde05d7d8a3bbfc9785e06ad6ec09475f14ea7e5633455cd2de87ed19f4926494d8f7791603deb76623a83a298b465363ce377ab5a16efc86eb380603edcc9376cca6f30616cff143821bbe47f99263a246bf37ab9bbdf141e7853cf7ff9f397158573a6fb420393a566b06ebda0d5a1ad3a06bfcfe1ccc103b972dd6ed5a7f71277a9be064eb399e45a740d62327d41c5520affc6b67378ee5cdf2485e01b16714b797da4176cdcfef3de6edde9fdcc67cffe20afbd4f39ac492eccf523e93f2f8314b38a41c1acbca4b9c133ae633f76670b93f077b18b3bf1933847051417adf7)
(pk 7 23 0x51ca65e66be5de744453dba5ce1ce2027713b739e17d793be6b26249533fe1fdfe6202ddbc77081ac7889dcff075e8bfe61d590b8bece114e877668315bbca69b3179b9c5ecfd27ba93fdde29a941bcae65f70bcc3abec4e99abcfe892252f20e63148fc079b29cc512d2667b5686e99ceaa14ecd)))
(pk 8 26 0x1d5894974372f80abd9ebd1997d5dd6ad4fc286614fe5fc100a16f6097b6dcd363f9886ec1679774c2fbd19810a7bfcdf06a9b6085fa6ccee6d0bfb8159c2d6f2b972efd05759759a6c0bb33a8453e6a742f0ce6855f6c15e86eb91dd5d942c78380ac367bad6492eae72faf74f0c47766c9e57fbe91eea69b2b03ef96d0eb116c6364f86bd24b4ae5829d03b0d7f9fc57146633d3b73dca4568a4466bd2fbbd8f299169b1bca5fe573dae5b4cf83f31d6ad0b9f))))
(br 141
(br 116
(pk 9 27 0xb82add86efaff7e96f291f574fd0c84f32ee12b94cd275a3a7e14add843a4a652717527ffceb2d3bcb5da80f063e8bf4718bffdb02919a61cff3fcdf9e6ed6b5e3e0defa0337c5add8321babdc25351c281d9b3e57596780e2122511af8ecbb7301cefeb27e0a2322ffc1f7f7399719312055363d5a5d1d93e449972482bc82e2d51c31b556f78de4a619dfbfc0ece29127b51ca6cfbf55e3de907cbabe448549238ad63d99deac9dfd653cefc0f56077a7f4ab7b6ad169b6e68934d938abd1488be02a66e637dec0afe9244564a6cf22d5a8e3ed69dfa247fdb691c41c7d5f2aef59e9852faaedcbbe2ddab56af22b70a7e3160e038a572871fe0c46a78befbf694fc169227ebe1df9293d8dc7d29ce2d32f999bb291f27c539117eb58fdb1658bc640b4fd8f6dbc99203684f63efcac46f1b7663730d0b7614ed1252db590dc52be0778d0fd45cdbb3b27dffce34bfc1d9cc3702b101eac7d2d59298de5f5685c99fe29916db14e3da63aad6cc7c218a2d3bc8d5a3b114b)
(br 172
(pk 7 21 0xa380efe71b4ab5e62206fc3a284a6464c95cd9cc4651fc65c81dd612866ee3ea2bb5cdceadedd949c6f2ebeb38b06e1731699a38c0c7731608b02fe564464f94d569e3d6683cf63b98bff0a517143bbd)
(pk 9 29 0x7e95bce323235ad5cedd8eca4ebe5d988db456f57735b7b1e4fb9718e4f751fd42024f9aa3942312b6eb68b8ee775b2787fcc5972f8f22ad4fe534d6956f669f8667f2d1f03e5a89eb19ba5bb78cc332d62ab1ac6efe85a8f3f7fc22af8f863159917add5321e1374973e779935640e1bbcff46b18d9bfd3f0797c1291ecff98602e9acde4aeb2dad2dbd3f23eb41f2fb72fc97b18874880c135f437660d7a7bc1e52672847647a0d3f86ff57bac663e317b0188908459976d018dea3b27bf4440e0addcd4738d93c06fdeaccea037100fcc128449accd61fe6b0d111ac0bb14a71799977e853e314e7addb3a844df1086ead467030c4aa5cb88b3b4516d9ab55eeb1698bcd2c65c423f46f2fb332f12dab21583bfcfd1f26ede9f862cc3caba388967ce67c2956ad73f59cbbd9e5568f6d80c96237a1d83e2b62b2df8b69b8fcbdd2b90dcd0f2ecd06cf8cf6d5e33ff4fcff43eb19d69d612be8e4e963262cae09506cfabdfe44f5c3843d2f2fa094462d9a13b632691b949f5a7fed8640eee6ad6665c3edbd3f119b64289dd83ec7fa115b765ba9fab58c8e8cdd686ad0e9a5c4668343b11581837526d7fa6b4d731bd8c95d9f0e94f386607f1cf)))
(br 190
(br 116
(br 152
(pk 8 23 0x1045e04aa383b04a8cafded2d6c776d3b28e05eff881632e8bdf56577ce02a4c3125ada197c4d158f692b5127d79f111f8c60a19dc38929f3685cf18117086ecdb7474925a2a2f9db7612c9b86cc4c5e05cf9738af788c051dc373bc4f6736611ed3119af52bb25a1a2bd651c0a5e62d306f152d602de15ce2b11a182e5f69166edad3492e68951e1ed45233eb09abd05a5b5a383)
(pk 9 32 0xdf7082eb264879f4b58f4559cde343bbc8b1f07ebc6fed052e817ab4da5fe99369fa1582c7b9cdbe4da893c2f3b99720a642f488ca716c10dcd4613d789beff0ef32a4f4d9e76af82ed220d64bdea37faf118953c5ceade6fba84f673794db4c174cb487b30b5129fa7eb3bd3f40d54d8f4c9759f7fb46e702e91dd3f2fabd15880527e38e82eb5929ff94932b2623370f028cdc1ed6da662f8f8b5cd124c83815d4e2750f5cca8ca6b26f0175e8544ae68aacf8c8abe03a7e5aadead3fdd5adacaf405c2ba92568d82ad4dbeac82debc40d6b61f44ccb9c8abd1f41af2660dc1d7cb20aa48a3ba9d1c0ee6f7580dc4af16f1ab79c4a7ccaa53bcff1bb9763cc483a4450a1c64b4722a98fb157580d64bc06e379ff66a4e61bdff72e76b7323eb8b3e5baaf29914be8e5203695975a2c9838e28e53b49c5a39916bfc2a2abcaefd6d7587c88cc66d30a53c24b33bb6b9d141768c452c6ea30526f880d9f25a195dfa05d2bd6ddb))
(pk 9 32 0x778cf6d6a3b8b91f193c1d856ae4b4916ef6dc8f33988efab38b6c769d596dc66dbc5eb271baca941c3efd3ad9cc5fed181bc83b50cd04a9ff5015848f5eacae6ad5798a8e997fb6d35fa576d0ad35697c1c3a9d2fbfc069bd2c12a575c75e8dbfa5e124ad84ef5f7060c6c2dbb601859e427bfdb7313b8c30e44b2e2d79767669fa287e18e246178e10eb08b60b3e8eac25386fde52759d077074d179c664b054203ed99d5a77818c7d24d068a76df91e3a3cfd7aff0a54a3bd862932b467e59f13e727ef621ed26b30f99cc496b9132d00572482bc40eb09bc9be4ae0ecc3e67ea0553b49a7ba5de74c4a63bb3e392db6129acab4129c46219aafa8f7e338d5b35c9284e275db1dca64c3f7236d7345bce22d949323184ebb69bb4618aaf0627116ca10190564fbf27727930b3fb65394c614b1848d14773395d5f157f8c2268a9fbfde43fd62d2209279898eb2eb5eb302fa51504a7141a6d3a2d0320e8bfa591f22afb3e7b8622f3130f))
(br 106
(br 225
(br 172
(pk 8 32 0x7dc7bcdfe4f94fa885320dc298ce379b1e4594f2999201425ff7d41819ef01d2416dda1c075f6ce01ffd8f2494f04ab2f31eab72edd8c68775a7e6494d9f24b6d06509c6677f90ab427375b1972e64b9fa9d6c951bcc9f4494cea920b3ea0d5a87b99a712add5e8ec77452ac0a5f69b79d1d645e531affcb9dba47e7675c49e1dd52877e70bc846ec28840d15937abcc51c6ee5c6b327fdcf17613f0add8d653c063b29a6ffd0fa73c1e4d80d229dd326753172adc170924ff02e065fef29c0b958571283132926fb6e9d85fbb13fff670a055cd9044b9e150e4933839913bebd8f2fa274803124df3b712b1e15734497c6fdbf7371c4266cfae58f17b3c6f79b9c77316af07973efdd)
(pk 8 34 0x1141455a7d7a9b2b96b31d9c52fed67d473f6c8a519b899cfdea23f49129176f0f7eb5927cbccecfff8174c0d757d73467d593ecfae8ba0e3bbeed255f59575bce322d1c52b6f34b89feba8367ccf9a424d4529d367110916cf0ee9f0851e535eb3f8f228f72b6617de9efce4dd3454ba0a3335a0d9fb9305a5ceeeae5b506eb30466b2b551d8ff719f3b4835c3216de1ad0e7e8a978db9e8f3dd76b4b5693ae68cc8507b7117dc06dbd8f14adb95293e53559971987327db714a44abd5734d1cf78a8cfce3329edaf01cfdc892b82b9253af7f59cda68338a6d997db7690f392036d56884cf668307f987fcd047f59aade718b6ad018ed1443a5997be6af079c445dbd64de767dee8a911d5ce29572dab9a1cddb))
(br 204
(pk 9 29 0x1e18878a56994f05463b476ee8cde7b718ff88f9bfd67d5e8a97c9f5ec309afb67fa9f42924efda653dfac78144d154e393eb9acf982577456c8626cd5a1ba8ada1a5fbd70c444c1295b9c7734327ab534ce31bab1eaf7fc3d2268a9084c87e4ff9b8acae1406ad4375952b68fbc911ffa13d32f535b7cc91965c4784e69109f384fba249e15893db7d260b486eab45edbde2e49e7ce6a7f8ec28ada1bf5b42644873c229e39ada35b323e1daa0c44feb497d64895325ad8f5a9322659e60b30ab910ff82ab20ee658877b997a67120553017071e4c9f044a4cece23b82e5f51dfefd19b9370c26a61e179ff155c21da014988665124466ba5cdde53d820f21e3ca66d0b80c9f5951c46bc8a1daf50606a242bbf0ccbd5e2259572982fd61310bfd5e6dd3ddf7)
(pk 8 29 0x2f565370477690e6033338b6e93ec78de4c44baeb21bf0a1dfbae491f88b48ee094ba9bfdcf0eecb99c67b4db178acc42bdace6eeb48856a67e70d6920722dc96997d725c5a2466e5aca8e695ddd5cd5bdb7b1efd110bcb60cd3e225763e6d1c8f26ae80d6a4d21ea0f1ce876096b7d885a407bd0ee608350df73597581ca7af4bda46242d302fadb5337fd34e797c27c2edcdbcd99ee223f219acdb70c530770b0c0f03b8b72d2017312855eb88140ae2d1b4ace787642624dd4674f9a7f50cbffe3313ad1fe7fb4d98532eb2d1a258f75bf4de2268e448bb4ff5718a7ec16737e84f7fa6ca6d368db7ba335df7)))
(br 107
(pk 0 0 0x0)
(br 204
(br 85
(pk 9 31 0x36bab09d52d9f7e9b49b0efe6dafd608ece3611752c1bda90a8e2e43b936ec779e129e6a1186b425dc9112c5e6b0c373152e426c235c539a9e6af67c0e19fa0d62773d5b55a86d250cd0a13376b53a424b454612609f53b3a911f4ee22a83218a454d692757fa2b4885dc305b046b116d67198ad341c13179b53e8adcabd5bc8f4d0f8b92644eaceeb7e8c39f6943020d6e486eab40686575957b6b491ec103817584cce287892dd8df0f90b05ad94a0cae61311adc2e5c35da9bec641a5d03a8ffcc67771406a7c06b26efa82f3b98cdcb0565a46ed9abd83b403ade1be781f134d98b862b3d655bffdf877eb9b04856a6ed857a5d11314b20dbb03ab780d0d8c9892cc26f9bb43590380d985c833a8d686919b9b3d82034fc64f61c65bb3ba1737c56b0d6f0f810a76ae4ce494303f580402ff3357ab4895262dd97a282fb9cf4300a48a50c4c76c315f7)
(pk 9 32 0x1848306e8ada4b76e155b72e9f9be8fc4c9677426dbcae9b0f92cbdb43775bf50fa908c3f11d499acff222d59f86358788fc9a1e799ef603f6a5ba42eb7c46b5cd724560c21e12d49837248ce1abdfeeb5c96eb683df1378c2be3860f3c44b9e481841ed1107be21bc9a282ecf94b055b720447fd417098099c6e224ff0514a41cb9173b9cdd11397eb55b1259c170dd2e44dd6063365da4221e3828aad079596462cc2f6ec5ef7ee151d149f3eae614175dd17622ddf4c5471526416e403492eee67c678c399c5a572526dd8a035efd1638f740a0e26c0d0b649959b99a5915a6ba099d81caeeeaadbfcbdd2455e454c9e2cde664b69437f95dd671678133d7ad2c790573178cc092f685e4fe29756bfa0343e298781e045ba8b45432b8ccbd5e62ff2e92dfabe6901a2ff18766f83225e3f69efdfa86056d5064f98b099e5269e0b399f5c219733eec0e3701b0c8a179369430fb69741bd7dccdd8a46e6f01d465cf42520d490bc37625903df5feab67b6cddc2ce6070186e171b73ce1b9a286e6703c5d8376f81ed377125d4373ebfdbb2e58b1f7ace21db3876ba531521f7))
(pk 9 30 0x176680985fa33032e4048a2a0100b382560b4c5281c3d6a230c34775bba530f915020f5e94a2bfc064c8627b643ad3d95a86334b51d8f3ada48817b270b102e041fdb2f7fc7bf568cef165c81cc565c2c59d8ad064f17b263fdd6028393310bf50ff26a787dd7150fbfe1f41bba3ef5816190f4ab496db0ec6e0262d39f95db85465a6833dfb8943d93f194f5cbf5b427e2ce2624b01b984da6dabe389844de2d64d330b4ed4fed4d33e9be23312606a2ab265c6fff56a0ce2c7805ff09ec793698a8f4a0ef5faee8095aaeb995abe29c375b68781577dc5e80d6933ff2a345db6bc592fdc8f2e8b79e12ed5365464fbad154551c4c1efd6080b6c00e0d9c336ffcba0ed980d69ec4fcc407feea577eb1e8600f50ded2b2679f8ec5ae2a3e338378b3c71ad3f437e95db406b445589518256d8c4086f26bd7136c041e8a9f015b5a6b2db877300d39bdeffe7876072234def5964dacdfe53c45cbab52cff5df721a0d827b1dae625b7cb74ad35825136636a575eae6dbd1452f8c4b22236d8ccf7e04ad26cf6121)))))))
(br 159
(br 153
(br 176
(pk 9 27 0xdb14d6ea8a811e7db309886de317fdd0e29ca3d96d438159a224d621f1790e5b7b8a1ab0df51cf56f19c62d9fde6028a97caa9a078a4cd6ad7f9c62d95cfe837551de6db2f97364c21d8b7e30bfef5e43cdf88be0f4d792b3849afa8a875bb79316ad45638db7bed2face08c718ee351dfef18bcb7016dab556071ad155797e746df755c33ab42875f6c1595782a1d6ec5b56bce90d316c9f9bfcfa31f1eab7ba8e41d91786cae1dc27b68f8e2638eea3854dba4632c7af0ee78ff9f9a5b614a64b89846b218f84efb7370dd00d6e8a50ceac972e6a3b8adb853a64aad86e93f1d1c60db60eeafdc55bf1eecd26b2ae1bff3c696cdc0cc2718eccee16ed82f199eab388252ac0c6b7986e99250932dd16e670b04faf7e71ce4fe1b9bac8bdc237b168778c60e7361ad0296c8f94b9c66e551dd14fead799327f262f5f02538ca16da716f37f8adab46b7b9133c1bc11acbe83f2420da75155939)
(pk 8 36 0x9b7094e4fa2442dba4defb50d152a8358dfee7b89fc56d86eed3891589a5b50bb268bbcf225154dec355a4213f28ab9cf786799a361ee36425e6d6de9abe14930723cdbb93dabc7fc52dccb86c6f31d6ab29aea13ff70396e1d37dc231ab4846f1c456ac90fbb4875e5e2c0f0e3593e6722b1c45cd5a932f9153674f3ce8a88a7118dd58f5abcc859eb25f4d875600f3572212a9376d1506e74e24ec5739323d5ef3221789a8af52f8ee8a4dfefe21c543968b988f697c63c3fee225a8a8de9d679c972f7024e8a4522e384f51c5e6d863665c0487e67baa823f7c121fae6729d8ab28a842fef231ea1e369084442eabd4d8bcc5fe1bead9e7f4d31c83b973934548747abc049a0e5f61))
(br 90
(br 124
(pk 5 16 0x5f86b20a99698980c46b91f02a8808c659c46725222f3)
(br 176
(pk 9 30 0x3a8ff222663c0d89e8917b1e392aabcae1515f70f18b0a84fcc0f03d8b75da131bdb496c7be2510dd5e39b9812ae6ddabc374df1cb977399df19d04f9a17a8f9e051d3cf6c310dbcc27f8c13f3997203c7915e751925846a48ab3827b893a6f839476db9265da4e24b16d4641b81b0d7f3c75a8627f1f94fb8a3214fec7916e72b8de8a879cedbf26effcf28bb2ba742790d15d9cbf0f9e32304fb933ffcc10723770a7cc5b6d78d7db6cf57b3e830e6d0ab49623723fcd31793381c3613f737dbb1cb6b190eb4a195ec98475da3dfb39ba94fb9ee1e2641dcc5fed872129158633a1c390c39f7e5c434bc0a7ba58979cc16312b6c0c09fee0aa2a9a8779b6ffc6d67437ff8c01896a2798de4d0fd5ee4655b6d0fcda91761431779e7134f92e6869b62862ead9eb2a3bc722edf709fc42f21a3728e7f051dce21bbdde6f2ff5f142758bb9d1fea13ffdf9c3dffb866a5f4b15cf3cf5a01ab5eece71504d3f52e738416b9e7339cb8e752f1dd5a87b92ac45ee261bb3827957d41c1bbca1c3ad0acc321)
(pk 9 34 0x1370e4fe188b68cf32068884f0f97ca5b49aee1bacb4b1e87d7dc43932fc468bb638a59b7e63fcd3dde604ea21e930bb4555a2d8257f32e0222b5643c3f72fa8875db4d457f9d2750e2104a7b0780a189fae4beb2daaf25bf945bbf7c1274ce8aa2a6b08b96dad5b55e7b07d76ab11bfd0c8f16f9cf70f642115273f56fbb3b050c6d1761309b6c9b0c06095fca4968a04f419ec85c217f0678a716515ddd4a7dcc20e0de130f8257fbccab9b0e027b0da2efa8fe0e8a10c3f1810bdee4c7695dc8f3082d584ddcf042bba2ae48f6321b01aac4f4c441121145362ecb92e79db74be54a6d8846caa5969e9279e0f21da9146781992cdd569829764ce6f5e2b55b2e577e49444e2eb76c5faf95d9165a9795cf7edb57aaee687ee319d236afbcf70ab704cf2b667b2e0328f8c4ffdd0cb97bed98e1d6862be4db56b977fabd14960f1fe1e87edb05512aed5a36c9ab55d9fd0fc5fb426cfae6bf1c6bcda9636dcd842764d3595ff712cc3e68a9148cdb9d0102bce1a683a9d78e87632f8a0dc27d433c89ba0f01638dbe73c8f39)))
(br 198
(br 45
(pk 8 24 0x7f273993ac73399bc035f06ec837770e95b34610de78457e2f1e3ea230bc6dee4cddb3d644c3a0f4e98fcdcc545676930dc7186ab03c898b1ad5ab9452e6b5f72e73cda8f8721de838e761c2fdd86e6b8eaf50e2a6ba2af737c6f2d7a95ad75721de96ecf009198908277af24c597c97623a6d14b7e5c464f1f73ddbe6b96c630735c9aa26df70c59f7d9306eae383a86c1a4f086f41b60b3d8b06c5b8dc1d15f208c23821bf9708a7ce82dbb17f38ae2651309d4bcc723ce47df9d41d0c3a64b055a7382d64ae869d2b0981d9ee7754e9b6ce56e7eee5cadc5ff7275efbb35c09cef717d7f7c6736e1c39f72d)
(pk 9 30 0x2887ddb5dd477c45b56b3c1e63eb9b60d28e97601bcb814b6bed3acf1bce415fbb7c27df21c740fbd17b5a6bab768a42ee486115ceba2ae30635ac30fa718c651dbd437738377a4590f3c847bd691e639e6e41eea38c351c56939a718228737ccf3213dd2c6381e870f16d9ef38fcf166f7903ce4ce7ce679593451ad150dd2dc09edf3b53aa58a35a673711455d0c237951d6a0f78b3ac3f709bcc39bdd5a9a3591d73492d34c5868895d7731ca20486f72d172f2ea7beecce9d2613d24b0ee057a137f5909b1cb91f15bcb74e81abd6ede49d7f7d92070c7f24c9e4d085ba874373a8397cad63f7c75377b7bef3cf183df0e9c5b66117819d5bb5536bdcc2dd8d9d456f2ce1adcf7a3a83bcbf8b6752e73e1cf2a25cb3dceda1b28bdd49ef15267bda9ee724799eea8a9e76415ce4b2fbdc8408e4e65143c1b19ce4b6bb))
(br 111
(pk 0 0 0x0)
(br 207
(br 54
(pk 8 25 0x8af75c92ce28723c3e10d94cbbf720360dcc53fdc4c1359ffa5b6f8b9721a3ff04a7dc62ed4cf792133d730e77ee63bea79c3ef58a9333ddf3db0863f7d7cff1dc0d55b73b495dd43e7fa2bfa2a05712fa197e4b23cbc33c77ef81a7f2a521a8a9c9ead2db3086df126b987d0e69b62671317997d0eda799a2f25b3cc2a2457f8b67b5e8887ce27b90875ce8abe252f34387815fb83dcb8745b7f2d0a3eeda1f39)
(pk 9 25 0x52ff43108f78a7b853df48a52d349ac2fe798eb3f697f03219be6b2181e02cf97e9f90ceb9c264521cf19f722e70f8c88b1b8de70da95b153de19152d90d8e10bfdee1e15297ee79c1c64d0dce7155b219dd7043893dce31b5d5a4fe740d6846790c38de361fe1b4de90e43c3391c4a23cf69a8c8e7427728a8b616f3c01b1d6aa20853e13ee63a935aa2ae72d62161a715f33cd6add70439fe411d74b0279ee15eb3e2fc49eb53dab496479c8a4d71b8a10ae61cd78651c7d11ffab47d17eb549ffe40a6d5aebc32589777f714406232d06c0f21eba1a059211a742333e74e464dc8190dfc99cdee11b07a8186d337592f277e1be736087c161d2f8bf5c843aae593ae2156aac51d92a2b98d660fb8c6f3e3148e4066732330473e32b4843977e31fc416f6af47d53b67903fdd6a47956430cff1c98e2dae57a47bc6c3176368145dfc72dde66c051452acb6cbe6de72a51b6bfae0dc4fb9192c718e44995d0d3bdf))
(br 216
(pk 9 30 0x3e88fcf37dee35beae628f989afb632f89ee4390f5085eef628968b9bfaf45b722b0842c3a15f399fc33f0eb72f7058867e1d02f84f6aa3f8a4fe42b982d176bedce2b9d0046cfe7b15878b61eec4a67e5cf9d17662dcb9ec5b5e984fa86ce21fdd9e8661e49cb9eea7765c83dc673b972ee2fb38a5ff721b7bcfc3a5df768675719bb639d4061fae27c4fd9dfe9b47e5bb421b8add4df67874cfe138cfa874e93436ecc7ef87fb3da91e0f4e9be723c6f751799376a757a521ffdffc5b1fc5ebd01578e5e6e20f13fff57642718eb345671b9c5b25db05f14e9c41e6d21018084a7b8e52c217b90d0dc1e2d944fe670ebcc3934dbeee63884e24b578099e720f5c9acf30c4c91a19684fc39da87795dfdca49a750cc76b64b36cd01348791f142d94ac96b17326fe1b2595c4579dd6d50c86f7710beee29f33dc0453d413e19ee5f9f0a5b49af88afb898b671a1a7cb5431493c344b75799ac38d6a4c3dffae21fb8c7f21f3dabc29cf9738fd869c43e15b8cb73cfb8cdd52daf316e7bec9)
(pk 8 27 0x799137767ca7b4ad472a328929c6db4dbce35eb201dcc239e09ec72bd5285af54557b92466966642f5fd73d84f9783de6af2facb3ea2432d0e34c88fb4149d7f67c279e59ffe6d5f08ccf6bab456e77933833eef89b53e3df9cd69d6b714ea75ff38da43a51739d6756a6716cd35cf33fa29c5361bdbdfea48a5ce786e9d0bce61c9972212583ef46d31ca49a74ae6bfff7c8f)))))))
(br 167
(br 116
(br 119
(pk 9 25 0x16a9fc31db9df57db192abe223568f8e6e88c36d7018eda110d870e4388496e7cf04e7e3710d21f8d5aa5060ee66e6a0c86caa8bb3fc2897ae1b90b9d8f7755a3b21d488d07bb21ddd3ae3c413b5d5dcc646f5cf425b86e4b4d97c13d8b972b4a2c787c067f1bd0d3fb5551a13b8fc3b5d331181efa873f4a7954fe3ea1fa19361978cfed081ebe1bfba6ed575c210a8aa5f510879703ec8375d4341090fc3d0d25999fc53d8a2ec7629ea3893cb21bc47310f3fdd73615c3d540dc1f5a4dbe88ed44342a118ed74290e01be9a19f83e420c8193b55b18cc398b06556d06434b7324df8fc8fd49d797b903c55568d7ae756623bb97286625587aee07bc9fb422e5f5928acf0dd56d8c8d65310df43743f78fdad4ff3745bc5d86b0c8fad0a6dcdd14a8cb7316e6ac646b0186ead07df609badc5aeab2a80ccf84b3ce043732fccc1fce0325d81fa17794f6329f82a1d0cec07b5d6599746b29ab7ba1dc1f9)
(br 110
(pk 9 31 0x1b4ffadeda9b02b8a2bbb7a22dc9c5d6eef92677d7c0b6414f0a4c37ef015b5775cbd4bb2c89e05573fd7ed21e3312aaf5d157a0ac40acc34ee4f2abff293ffbda49a6c8e793884677c79de311d84fd74b04d0eeb5d319ef63dce893bf697ed29b295503bb113c960d55bd725f25d97e8a89055eb6fe8a66652ee8114a71cbf695eaac96eb568ad465b4dbde1df4c7777057f1898ad753f4384fbed29b25b3e5faacef4380d3feb35ecb692ed7ac799d795bc0af1ddce24b6b80998f8ba332eace9a8846d7610ec1da0d8b9f94ba9a6aa7786483325a8c61ab65c9acef8bb21f84be7b03678c27ff8ccfcc24b0c904661c9fb19ab21d3f571cea61e136c8ca2ec317de37dd9bb27ef2ef5f6611b94babe89febbad5e0266873e95ffe0327fde6109871ceca4f62eb27043be721)
(br 173
(br 38
(pk 8 23 0x1de5a885bb2eaefae3e9fab2761691a485bf3b109edbb119c89cc7f0b7dccb2cddc10ec7d5bf2a3f20ed745bf213eb76f260f78a58223bfed407bbf50fa92067531e4c2eaeef3d5b755a35b6fc6fede6de07ae0a50aab698d71cabdc725daf4df1081b645a38a8879a1ef67feda9c59c9a8c3c5e33166ee3f0ec2c69f7d681c268fddf065ab08771464c315f9cb24673a923f03f88ab3b955ce0777ae40f63dd35cab59a935dd5e037fb77df)
(br 56
(pk 7 21 0x5a930983ddd431dc3ee25195a9088a4ccf4c275bceef8d56cc3e2b5dd3647f3f19ed09e5504a2363cc4bbfa15bbd5ec22b9683eda66a21fd776d1dca2896696136d453f998b442d0a71619b51beabc7f4b3a8f111b76137c7c61dfba77584e4262b09beb77df)
(pk 9 30 0x7780f7d5dd6b0dcb847060ddec860652078b9a4fb2aede4723eff80cb744cc2764fc966250c4a55b0dd0de40ed094add54643ef9debbeec0f2c8fa1ebbfe8c4a596f93f5460307c72ff4b00fbe6b885d667e7049b4181aad12549ec4686ddbbe62bb8e56fc62b3dd0869398ece41652236efe27790d5baeeb2ebbe4b2aeee3e9699885fe615abc9acff1d877f16d2fb798fd5a47e9fdaa0cc25f6f68bb1efc6779f5488cee82cebb27901fbbfa3cf7d76031895f1259ac62d0c1f7def9c96ddd9f16eddd059c8a60f9ae51fd41b6e8fff1434fc372c819dbcab4e5d5da7e77ead3eae4194d89aee25b7c0b03ef02cfbdf2bbe4a482b49291f74269d6b66e1b8e5bb7779e465d4da20c94bf1dd24aeb5298cdd7648fe8c96be33f7e20e3a581e1ab66ec7bf8ffde10aa9b45b3f3ac1e7262ff3bab35e75baae8a6ee9cff105948c4af2d3266d51225fadbaf8954fd28cbfd95a8b223b5315ca59e50cf3faa625eec63fe3f82a28ae96ba2ef5aefae6d2e68ed775bfcf8d798b093f2ea0cc101ddfbf38b)))
(br 191
(br 38
(pk 9 25 0x628a51224af02de4e4a55ed27d64e40383d9f56947d305bc9aee2d2b8c905bc84b7eaa7f99a2ae56aab645cdddd4634c995d64c5b4bf08f1e3420d4ab14060b3dff816b7e8677b77f1168f883db6298acb319f51b04cccbf2880fe21b4556b0538b56f7f0a56aa6035596fcc50c87fd457af2fd656e80e77cfdcb9482d0d6a235dcaf2d175ffc63694e2a8eb25f9e3af0e21eccfe335119c319b77d7c9728a7f85bc52ba8666ebd6304c972f0d56ab66fbfc1b5d06cc13eae9a18676249a18bf10ef84af833fc8c2730f51911afb5c9750660a9ad0f2927c06665c5bc6daab6b2b513418a5758af5ec78e65783c39dab2b93e36a5d7276f198bbfead3f9716af27fe363c6b1329dd8063b63d727f6cdccc3b77b9ab92396ec3d7df93c603a9bbeb9fe315903d3ee4b4d98cee406adf84252815bb95736dbc821c96965547f03cb544f883f1e1fd447f39456d5d183ff0fcb2ffebfd3ab043687e6dab3bdf55d982ad724827d7f6ec87e43b53b087f584792b60d74829b1c90feee7b437c466eddd996fc35eedffdf)
(pk 9 26 0x28ef1a1fb76adedbc5a80d7f6628aaaee5d1696e9858ffd01fde0764fbfe2e25f95d94d0e7e7783c67fa7f8a0796a66eed1571fbc6fd632dac56556fbcbf1cc26fd2aa8e532fd0d64cc7c9f839f7976bc7f336998aee1f289752c3fb69be1e7e9fa1e6fb378c66b58a231693f38bc64cf8a593f431689d79c84713e7f034c50d648215dab1e26713762b3ef566094d35d1084ebc03f1f91e5df8260ae8e5faaf5197c50c97df3fc033fdf10f156b04736df803f2359987d3f3421623b53e29c727c8235aae93dc4fe865aa49f1f1936f8936e3a626df109e3635b5da641249de72eb06de4c4a39a6c8249431c9bec7bac469f304f2ef03a188dd6bd4db5c2a3590473fe06ce437dd8926ed3efe037f239b42bedcb9be3592512393f81d0687cdcddd5c53bd48d363d5f149b0e4988ed4fe0dc6b09fae778d6a45364d75175add19a4aab1198974a2eb6b8d6778736adf1dea60c57a4adf8b52d9fb4d774b2f48fc3d6a8a7f6d49496c7938e4127c150d6421f23f837c41aae5b5c96651e6c41d303eee5aae964fea255977ac7f3be3f53fa5ab5c6ee1f90b08829c737d3f4d977dab9313fabcbbb31256fc4feee3e1339437ff7d8b))
(br 134
(pk 3 2 0x6f8ee3eb3)
(br 56
(pk 9 31 0x19aac85e2ca7de9b0cc84091655a7cdf2fd8f2e498369647f5eaec1f23aee10cfc665a77a895747198a3a6af14c3c4dfc598fd541f02787b9766511688cdf1d89abce47f4d82559f22bdfd74f89d4c482cc96dbc5a51d5e4ca287e5d00ddc9b53078afdc477b322c169b15bf5641da5ed1facc3d3f12d447f5d2bc7312c8c665a26593fabe8e15bbaaecae41685c20b13f36a3ba4fb33fad50fd8f02ec39aeea3abcba4e393368f88fc6259fcef2166ebc616b21ab2bfba107bd895fb7877a3b08128f889f1cc9b1fa663c08cc8e572fd3627d8977f18cfc5866ebbc328efea3236fe9e3f896b2a87db79fd3f0e62388ed55e5ab09b4aa9614640b4cc618995f064b7c4cc438fdf10169ae556a392cc2833b0ef7614e19ac13f3ce4236919be833e8ccad776edfa4b57a8c8090f0cb44187bc84f75c732e6d449ef18b5464aefd259fd5ea3aec5)
(pk 8 27 0xe77202d08e41bda41669b087e1ac9512b99c75e925b527c7720ed147568daad99b54c9b5cb76a49b1b930530f66b5806b6b3fd06d5a9f8ede45a1cc961dc6efd2d61f27cdb6abbaf5884c298a61e4f895fc27e39b56edc92d641da13f289737198781ddd55bbcfe6db9af0727f0ef6a4ffc8fca577eb0a76827e9bc662b53fbfcaea392d5e3bae8a55a63c27e9bac152598f6655dcbc609eba37ffd77d70ee393fb09de23fd35a9da6c720741afb775f139a8330c41d6bcad4253bdf1613ceecf880ff876efb921dcd572dda92fb4356b85f1259856a526b21)))))))
(br 124
(pk 6 25 0x92fe1e4fb1e31a6bc7fa52eb3ac2b515584f3367ec8b61da7fcb8feeb8a4d393881e055e47ad618992d7223)
(br 136
(br 110
(pk 8 21 0x7faadb732426993b4373ba8aaf67ecfc3e21aef119de873bdc7973686a43e7f48cfc3023bc3addd586eb9d0e64ba8e30cbbae69a580601add3f14a8472fd325bb11a1ba80f8cf18d6ff4308d45d5fbe47fa1c9bbd659aade369b4a2aef30b9c463bdefc085c7ff4e39c4374982578b259750e2861554c871ca6b28a4cf58e456ca12af4daea364dd4d2716612613665d610d9547652d751a190e46556c72d086e0df85bb15b324a12e88fc64fc128f183)
(br 152
(pk 8 29 0x23b6f0188c7726314b04aff558beabcf8a399aadfe3f2fdb48f38c05b7e06f504a35f8c3b7798c35adc26b52ddbb5788c128d652633a77be35a0ec6b56da93edbd7a9b0d75eab017f946186df1f934495dfabd2dd5a8ac12fabdfe4ead59f744921c388c6e8af862367d427b0ee7f0dc2a87edbc335034db693ea397e78f5c0bc3316295f284eece9c631ad35ebd1496094f70677a0cfa2309edbf51c82492ab6f1feadfe5fabb289ec5fcf9159b43f20d2caf57393ba891ff6988c7ce3abf82e4b22b33157645ef0efb537a5b7)
(br 194
(pk 5 13 0x67a667068a88c75f5710e79d34374f6ad2dca145)
(br 107
(pk 5 13 0x7456c637c4b74edd4c91f4e326dd88c5b9240934e3334e8edfa86a27b)
(br 104
(pk 9 27 0x64c4aba3b0d38adca94a394542359a42794ce26606a2586bba378fba81f033dab534a22fd903562d9b81a9cbcbbc55a3f69cd2fd15052fb0d14a23af5fe0bb08f19bcd42ec4d666f19a64d7fa1dcc5073617d45868a556f51c728760924573160a2a0a3b29d95dd124d9b30d5f9cbb88d6030d9fbff9f0cc3c5b4729aad064aaf29f9edfe9bfd60a7c39439f5fe623ef919f75de3b02eceb34aaa3da86baf3f4a665df10dc3ad23bb5a7d529d3bb823eedcd2ccad47fde23f9fb07c64fd0bb33fe4d2f8f2e3bb07d467ff5346f0f9f51fba9ac338377da95a77ae4c99b6a2a04b503cb577ed2d58abc5fa3260cda2acf805af86d6838e7638d4203eae8e1ad549faad486b8fc66f8bbc0eb990d29566ea3b4a3f78c770667b4be5f95db371bd7778b6de62bd1d819d71c555367f0f8ce6bc61ca849b9f1ad1fbfc04adc5)
(pk 8 37 0x1df1f8b21bb1e25f034ec1a2a5c5b26e833ae9a358996dfe33375fc7729a7ef8d588dd6f17341e661d9ae12bdf932c2ec3bb1feb992d89538f3a025f189b5664eb9c4779f3c683030a7563c44f1f1a9077e38a9e38b78ab7c5bbd71cd75d4d8266e303b7f6df473899bc5a7ef20f1e38fc9769f8eeaf11913f78b779c75c08cdd9a3186c761f77ce2c9a396b9ac7f4394bbebb264d08bf1aacc9264f83cfe3b0f998fee314aa2132387fcf9c574095fa0f4e2cbaf162388c076bd4cfadc55f57b453beb4a1))))))
(br 156
(pk 9 34 0x4f8981f4d63c1499de6c483fb4269f2fcd75364f5967d8f438936aba2ef78befc8344e6942e495c9f1541527c7657993d97eda6dc9e7104adbc5b39077b51ca583eef63c9f0f138c96369ded4ac2eebfe84f49aecc4b61227afa96a07e24a64b02ed06acf8578f26b1e53b2badbc4db3fa47fa4e3308bbd6b744736de84f92d38b38b1ead16d86a464c5bf4b74d79d79b0a64d643efd4d2fb5d2599b4b10b93ca9bbcc55ac7eb81a4c06c380dfd33ef2724fc0c4d3095ce3758ee0a5337fac545d4f88ebd4d92da6ac3b63ca666045cba8749816fae9a3b99454998b6bafc84cb655cd99718f258f11c96fd72e0321c0985a4cf3c2e6561bed7a9cf3406072dc47152f240d6e414cd361ce2fd852de311dcbab7ab4e379b55ca682ed1c49d71828e4f8d6aac47260ad74cfcd01aac0eaec1ab92b95eab4e311ccd37fa4ee97f3bc722d8716712ba6cc43c2cccfe9884f4d8294814e4be8abcc3)
(br 130
(pk 7 28 0x433c65686e658f27c83b5fab2f19d5423b076addaead2cdd779894dc5819a514a13bfacf18644b88166947479820f72415c2e5c1683569ad9abc462943e1aeba7f27c1e46aec0bb38b1e66ff78b0193259d585f1)
(br 121
(br 166
(pk 6 18 0x56e498fc7b19299c68aeb907de777c8c4c640bc9dc9bfc7fb93aecce483416c9bff53da296ead)
(br 172
(br 134
(pk 8 22 0x13bd6414d87cc2c793b7d97d3bb7439d54271ab5122fe09ffe4ff16d5a5660cd978bcd6f2e7ce9f8cde6697a6692e7836c7810b65f0b33e0cee1dcd0dcc9b2998af80dfe1ddcf9e712933e0c5f6785c3b98cebbcaaa780c8b0d4be3b90bb3af094c6f72e5f79f1f5ed5a2873c757d2b23f2b8f5bc459a71f9426deb7ab4db8194cf664ce87dea2b1adc28fceb47e0fe416305e63fef3be0c28eb8f3acd36fe4c796cbe0b418fb9e678114f3bbc5fdc75780b8f61d7)
(pk 9 28 0x1d9ddd65d455fe9b0f954e5dc636a3a687165f05ea07c92857758c94ca4379c67e622986a55e3ce339ab27b1ee4c3f522a63d8414760b2eb046cea4fd422eb2535f116cb7158c9e49b70710df9dab41635ce8ea83f1973f88d67d0588d82db8ed5a055fae8a06a2e393a368702f2404a4ff6116cf643b92616dc77067d149ba69d5b97292dd98377a0d99f5e793a6339eebce0ef82608516c3fc1c280db7ac82de3886acf988a15377497603b3ea62cebd6738acbe7df86eb3f1403f56b8168e8a82d14ebce6b3056e6ba2ed192d7025cf05ab46b6851477c941f90cc6c5b38d38b45bc38b2f95414c25f69d0382d3f3e85b648ecbbaeabc7bf9a70e081703ae43ffab4128da530f9c6bd37a7898b054d04a9d60abb33359afe4031524039169d3e92ec14aa664172ee48af5d067d0f12fb4cd754a5250b27a7166bc55cbb8c87aecf1f916c66ef8dc972e2b4e80cc45b6126d5817fc0a552380a509f5c972ef2c46538ba3bc592ec4755bfce2039f9efa9d79d15fc1c75c1b7f04bd4c58cddd7494d493dd6ff31171c0729e3b0f9f4612b4fdd64d9894f9a308af6e8c2361bae4ab4f6c10a8abdef))
(pk 7 25 0xd710661eabd27d5eeb4d3ce7a3d1463712e8ffcedab21c903479f5154eb6e31abce4aea28079eee9d4ec3bad27fcf5675974cfa7c67d76b58f69987be1ad9271a69840eef6841621fac1906b7569d4e33586e1dc5483af7748724bbd3af314eb828f77ccfb2e7661feada68a66562ebd85dd737d7ae701331f)))
(br 111
(pk 8 39 0x4f847f5692718acdbf8cfe50a8e019fabb775feef2686fd0049e1a23f52ee1defeb30e0d8226cc26ef6083cbf590fa1cb761a62c066c1d4ee90993acf927e8269271b84cf5db8e5baf247f82139f96eff09f250ed231b8863c3e7f2a82e4d3bd4cc6eaf09d41bbbaed29961aefea437147883bba58feb3529a3bfd56416dd779542b1e5f2fd464ae54afd25a25362b6bd6d0dd5eb25b87dc90a5df7735b480cd3697716d36d33fb93af143928fd705259c7ac8938b6bbaef63cf215742ab6fea7143abc6b610bb3f3330bd84597c6b2969b1e9fc7ec12843e893075cd75d3aa74bf284cf69775b8ce1982839b1435e2ebd9b73fd92f7f4265deb693086fdf)
(br 152
(pk 1 0 0x71)
(br 100
(pk 2 1 0x93)
(br 192
(pk 5 23 0x1717a63b97cc46f61a9b63cfe1cdb7f519fae36bb872eacf0223bfc9bf5a5d64b4d)
(pk 9 36 0x929fbc62b6d5957974723599e9bf35fa9c55e319a9b1d40b3c0f6a3578d87707abc4738a28535d8fbb87338e2983fbca59f7f933aabd359e29ae92cae2b7fb3fce33c0fea4e2a2e8149f59a471cf478268abc6c34ba2bd775aeecfbf8ef94f0ddb7b055bd1573b4cc14bb2660c5778eca64bb6dcc93177665b7a2b3e053b95425df7f4c3724952b9c0657d85ea758abfca13698315157ff59fd7426efe9017af24e4bbf470bb57fa860f027a0856ea99739b54cfe1eeb09854d39a07b11c91ff25655e8ab3d99a42633c12fb3dfe1bb6f07b3f7719f5abd15033a9d7b51e33097677d4277efb11ab4061b8ed3f24b9ecf9c60f0a77d25de05551cb924c50c57eb9cfbf692dd0dc4660ef922d8cf4a2879c660ff973f18d30eee335ba6c128be0a0f118ed657760977509565606392cce444e9955b53556b26247d69a5dd23f9cd21a8d1f56ade66b2ffcf33c142172d87bc6718ec988f053face7c26d1f56665cc3cfe39a3215899995c7775c91c8d6b38684cffdf1d4983e2a38d78ee814c5153b98b1c86d5edbc76ef932b83bf5317eb6f2bbadfeab1c9d7bf927f39314e35dd741f9)))))))))))
(br 175
(br 158
(br 136
(pk 8 31 0x17eef0dfe6d71d80da65ad7b8f73b3f69ae04f168b3cdfc5fd1cd7dbc5f2fc1d0dfa4f92c27d6cf9e6ae61a3160beb897d6070149f569897773739e79e366d22dae873434e1bbcfe2309e6f9a6e84f0728f7321f3cd34e2a63efb7580982393f9321a985ff563c0c1bd8f22dfcec03cf2b49fc39951003f722526fd2b9be0da7c96f35f61339738ec3bc346343ff06f01d7d371e44adbd7ac349fa6ba9ef12dbc825532e9b3fed01b3cc7a2c533f96e7d03d1cd2f3ff4367cae4fbf7ba288d6b903be26737cf263db8d7f326f74b756b9cfe99050dc976bd31fee1b299ee7651f3ccf1becff7ff3ad2cff8a876efdb91)
(br 133
(pk 9 25 0x3bc77e43b08f3cc162dce5f1c8737335bbecbeee4bfda7f2fb63cfe03bd2e62a287be4c36e3ca11bd129b0d9fd471acbf278687391bbe379fd4726c34aa8ad68fe0565db75fa02458fe99264dc10dc05dc5439e72fbeb8e1582b6f3f9c6dd8b6ad3eeb8734701bcaf54451cedce1bbbecf1ad0fd86af436f2ae183b4a21b8195fac261b06fbe1bb9c72d7455472fc1351fabf4cb86ddf2fc496b65739679bc0b51ffdf1666b8ae2494dde6f2f71ed723fd311d44063fbca0d36c7b3c820b93c71a7c49ad14512a1f80857d6ff1f476366d35c31aee71f7a8de4dde3ec54537f1371e41454cba1c6f4484f3f94a63f0d2b9b59a1bf4abdd20c9f7ca94674732e4b01697e80a171b4fc1bef02effbc4aa6989a885508c17527e9f5693a9bf1fcd1374d7882cb75f64d1b84df5dfd705b67321ae788d326515f438cc36375d6bd07)
(br 110
(pk 4 11 0xffbed3445b79988ebd75877e4a38e2c67dd)
(pk 9 33 0x1a60b7886c54435481bf01ea994f10d6c58146ee702debfc419ffa86ebd6842e1b01fbe05da19cdbfd470dca940a27b4c05cf83724cbf1d7b4a252f1c327e533332788e050dff8ed8f2921c1c23dd013ba22a6d24c26663b6d73b27bf97369aa8ff15148b5449f90edf5f93f3ffe947d7f7028b5b7b9ca6d76d49475b9ee973a6be125eeeeb9d3f0eed433904918cce0e53d5dd708b53c4c5876373ae9af109ccbf4c1bd2ff6e16a8e0958255799ffb5733ceb942ad14bbdae575eb4a88e469bf8e61cd198986e2b18d5a0b8d6032dd17f157c426ddafb77426dadd92caeee91f5739b50c28de52d28966ee95195dfedbc1bfd02a586fd302e7f8514adbd0cae4b7e8e2cad05d8fe268b51d0fcb59fea388e4b2d67f220ee1eb954267f8afb9e50c112ed0567cbf2bf9abb7c4fe66a39492d0facd31e03569995bee8ab3e33570ae157e3ff74f2ef2256bc318d9c51fdc02efc8ac6327cb5ff92dcefd4dbd027eefe5a139bf97db5ccb84fcc45a4ffb4a4372b8cca4162a1d94afbc104c5bee222b18ef4d7e701a88dad7261b6b439b89498df8f6de79f7406cf9c663d98b50c472b9fc960afd5f076a3b7b5))))
(br 134
(pk 6 22 0x2f7dc287e9afd469278acbef97f75d6dc07f2097acc5730f8bbae9ad34d80cf7ff43691101)
(br 194
(pk 6 19 0xcf876ad9e2263ae5f2fcf663af5b40eff1687c42679f11c92e7751c8bb151138c56071682e5f31c0536d21feb)
(br 170
(pk 8 28 0x2e4724ca4d29b60ba836535be3fddad9164f86c5b4d8b8e71ed454c4f76d524cda720dafc26d71f0f0d68f0e5731d96bfc076918a8c33dc0f267b8d9ed8693e2271bfc85e63dc53832667054a4f18fc1949972098b27c477eabcc676dcbe24579d826d5b9b57cd7f31ce4ce5b76904ce4b50c8347f74515cab796b5793e1ba6756bf43e211456ef31686c6b9a1730652f31c86c5b279eeb)
(br 116
(br 153
(pk 6 30 0x15663c676229530f2a5d744933b744727f7a4c5f57454d765cadade311cd869164f889af4735ff443d74388abb1f03e6c1faf678b4cdfe4169)
(br 176
(pk 7 23 0x96f4546ca8c55e3c361364f1b05eaca8c529bc37b30ad27b74c212ac28f8df8a88c5c709e55b9d8f2a32f817637ab84c47470f21a2c5210c3f1915135d099773c690f134cbc60ab4c1c2b2fb6ab46f699b4e556cab57693fb3e66eb03a1a8887eae5569e0ab92fb2178c0f87c32fb26d245b1)
(br 110
(pk 5 16 0x4262369bfd6d28888ec06a397ec78bacda55e1f)
(br 206
(pk 7 32 0x2892ce3817a5a6e1449881fbd0edbad3738378f455bb2a51ca8e42546052941bbd06d12a6cb593e1ec34ff78ca8c4763c89160a81ea20551d9f6d03af533578ca8c4719e3da65d7fafcff06c427f5e87974f3ce071751667d62e2dd6a38d6e755b72e832d02a087794a1457b9951852c303cb5e343b4f11da6667f20b48f8bd1fd716358e532550f63da6c35a78de45b3e5d79335f)
(pk 9 31 0xdb6adbcb75cc567b0b437859fbaa2a4d0e27e77e423072fc3c9303854388d743bb92b8576513e97e530f8526874fde40a6f454ae297ac1322db4ae146f7f076396edce4c3bb575e9019d70c0b81548d889b5a452a6c4e3b309e15c205d912b4cae37a7e559a48f597d7afa176951a6d1205c6d5bcaa0563e1fa7e02ec71613d471368fef54c6f17da43ba3e99361b5f8141b1beafacdbb785f854f97a0bbade5a53f224dfbcaf111695eb33bdd60371e660e568925a37b895a6eb01ae6fe4fc5f37c5498271f8de0d91889440f0e1e43218562036cca8db377091293e02c6cdd8e5a14d80e2794988737dae4fe14a3a99549f4546f260de98157e1e054581504eba787ffc3698851bc72e72f9750e1e860ab4d8695c9f1a56a6fbaa7e5375a1c3c0e57099bc9f45452915d322519cdb971b20916221f21)))))
(br 110
(pk 7 28 0x1a76a1f84f2969eef29aadb4de2c3b39313a8349b36032bbad0cbf147f57a1b11dfe47a0c7c5dd2101b9ca6d269e7657291ee197d5a0e4a5754435898acae8927d5a7fbd85d9aa279b92e5480c29351e776bc2b86c8bba4fb6f22d348377499475c0a974f61d2fdfe212889f5e7cc7)
(br 104
(pk 9 30 0x1a537ae14d33797c42523f74f3e69efd4f99feb06e2a239518fef61e69af2bca50c42eb71a59de88b7d5f99e57e2f98bc349b1f1ae67cd3cd652bd11c3cfe3487f599f9fabc77565f3da2a1f479362f81ae70e2d89e77a2940785db97bb74bdade4491db4215b99f1cc1fa3842173f4de20c54150874cfd992fd443dfd6943565468760b1ed375b747e45ba9895d9a6e8d331c7e5f9ecc7e083744f1256f9f049ba639119284d3b75134f4fb5cce421f14a638426b3315cd0a39f7e9d61e3f8fe9ac7feb680dcbe93ae1c69f9f1bdb4cdd6e5ce45b2d3f4663e8c60ead3397e52d3cd75f168ebfd4d8b654a1b51c7c66bd8a9af9f0f3e35e0bffadbabeafcc528ce75e9f86a6c18211bcfa318ed321f1151b369bda4869a5ad8de14aecc894d719d9b119ce48f0d6bf1fd564fd68d7211cc0db3a3806b3d3c3c9e3e64caa302e5a410da5bfabd56a6442be6ddaf0c671bcaf48b75158ecab0a5fae6e5cabd3cc99a0dfae52da8378c59f3e2d455327b6d039fa3e67dd1a5999cf64f82a414d9897e1f0d642c35e69a4dee8a5ff)
(br 174
(pk 2 1 0x51f4f)
(br 206
(pk 6 19 0x28a0d9b8c62563904a1e9a7fab2ad37baaec10e7fcc142ab5160e7d742fd582507d45ddb52b78a538cc49f04a1444e7c0d2fc3e076d20884360a512223fac4703cc7499f7b)
(br 218
(pk 7 22 0x1fda4464cc48b22505ccb8251f7695c036d225291da3c3d157744791336ddab78b09d1de338c3e9bae23f791c99c55ed1be0e6d672a5d75767181a4da66b9576a0703444ec9a3b2081a131f6de5333115083eae4dd27f07bacbf51)
(pk 9 25 0x1acab2d5887c36d378b0301ebe9bb473ae0a66a886c9f0f9ae1f2b5d17c1c4d35974821fee88e35ed59fd20bb3544365f9fe8e15e1a1757d9bc13c15a7e9ed32ae3f1c9afce7f2a59a4dd2a20e668143c9f2fc8206d1c10ebe7c04ada076915c7e71ce2cd26b2fb05cdbe6f74054d3b2ea8e4125d81a9c58d633f76d4b9828e30f033c69a4f103575487f8fcd7b538d720ad3c3feb944fa35a91fc1c9bb7e5f62b5d138b2b67034a3e95f0760f7f05c3986f0fdf62fb3f86cec6379b523feeb4f35d9c0d8a930deb5690fe4e6bba35b30e5ec2beb19f1595eadb7889ec6b27c3e47bba67c1e774eeb6afb3e1b698a26f2fb6393e4c47abeb84c0f5f1fcde0a9af16dbc8f9b0a5440e0d1373e5f86da79c99feb11c0fd24d97da69acc289bdb41e66f2078181aeedaa8423148e3ee91e36842ae3b29ab36aebba1e05fac1e27bf78da5e2cbe9aa3b30987ceea2578b3fb4bc61b79a694bae01bba076d14a1f331cc11e7f0d83)))))))))))
(br 153
(pk 8 35 0xf1e3ca6f30fbbcf2f35084c6c066dd73e235d69fce263e6ccb8f3a6e732e1b3fbcd8e4d07334300e8f1c81043b57c6baade7cd7a7b77e7c67c4da17790b9d3265d1486bc98ecf5531042fa22e7016d6700bb6de677382a65dfa7169b3e23b653330fa298fb9366399744bdc727701c3923738753f2dd233c5a6bcdfbcbfcc3a4cbb681c5663d78eaf2f7798ad9f2fa2e9578efcf97c9f450fc30359367cbfb6462d331ded421a427f1c86dfad7016d330876dcd47716954c7575cb84ba0f)
(br 134
(pk 6 20 0x6d436384fdcf71b438e5ce1b85b9d21aee1bf59f5b709afc2604f1d9c2229c99ff5f6d9f3157b4f)
(br 179
(br 156
(pk 9 30 0x5e6fd33259a63e5f855daf3343c407850f92dce26fe871cb5c4d7bab53350e2d0cdb9c71c84f9cb5bad0ed738c15da4b3bc7cff3221eb97e2398a240d21bfa1e745f8a7050553665d12d733b6bf87c7202ae3dfbc1c5fd3c576d89bae3b3d471c81c89842adaf32b993a5ff30bf563917f6d360a95d84616222719ee473f92f68ae1e5fb3f6a187689d795e1d43b099f0fcc92b94c153a84a1cdb798faf75615cca6af0dd67ab4f6db0588e698bc99fde6d8f92f689d39024e88b227cf6d56870eb6e53779575e66bb9882c315c057e3c9e64d83b65bbf4968757a74041cf33157812b9709e7ed0380d0ea10fa0ebed252995d3adbf5936db7f1df0c3c26db0dc612f83ce54738bf6d431d34481a4df8947db608e406221ca3f609fce2870dc3988916c29191876e09e62614388abee615fcc3906e7839f35f9e3ce80e7c8421c37054aaddb6dd732020ff71b64ce4069d1179abce2fd3fb6e7bb101d7e4b17eae1cf3aee6dcd2d)
(br 158
(pk 9 36 0x9aeb15472f1671badaa6cc5a64bee7679d475d6becbf63d4711fcb5d122db6eaede39f499b6f4535703822c77f00d357a57d3c6b87da7bac8b2631c288b3db7f30a7b5e6aecfaf1da7d680e798cf238ed3ad70178bdadbc370e6a3af4cf5f9aed3f9c75efeb077dffe6bd69deeac133a74e4999eae08e0eff25bcd3acf80a4cecf3509fc89b55a7f4d0d8e46be7ffba95d4c7ddb908037fd7ad309e8963dc4adbc29972fa8e615cc4731e0285bf695284f054aa78f12f2133909af876e27fb084e6d061dd69ffae4203bfd7e4b2bb3e25bfd5a1f0202f7baa2497d60384c2bffb863b9dee4d9e5705f4e97ed7eae763bfb30c10726232d085feeb8605816920df516ceb867510ce9eebe3ff390e684c0bee879e1fe492ff05bb37cfbf4d3b330285b9dd5d66dc036b82e6a375ab73df50fc8767134c0df15699b5d0c5ff7ef1b4d7fff2e7431d1240de082cce7610f7bdccfeb4e9fc5a029deb877ce7bc49b445321f3fab4e23a4777)
(br 172
(pk 8 24 0x35c047aeef55ed0f795ab4f03c0250f21da0aaede338e6475ae6a3878e66d06f500af9af15febd0441cc37f8ffb9d062314fe5ba7ff512577550566ffe13c738be47fadeb99b57c8b7a6d077ff7d63cc5b797387ef88895de9266ef8e7fbf9de44493160b8380ed318c482e1cf88eca67b3ebaafb4f15ccbe2f839933f9903bdb14ccbe046ef694f5c3c8bf71eeea3b7370e61ee7054bf1b7e98db5b3bdf40f1d3680b5c2797e63b5bbec127dc3cfaf3fe72cf4d)
(br 111
(pk 7 20 0x1eeda05cff66eb69eef108c62b69eba64fe4ef5af4636dc0328485ff4718fa68947ed71c73602eb660365b174f19bad3602ff5fc309d4d8d9fccff5b777bd9ae5460c9fcf6449f9ec63c1a9bf1c0df8c589e6ba1f9251cb5d62bf70f5cc7598e1ebe1f4d)
(br 181
(pk 7 25 0x31e3bb5c87ffe297dde6759d6f38a87f32b9bf5d5b37159fc8958ff70a79561f836c77399744eb837b79137a035669e5a530f0f6423a5f6787d0575a28b5e5bb608eeacc7c485aeaff11884a1392597c04f66994acf4784734ef221f)
(br 165
(pk 8 26 0x3ca1a1b8370f0458bcd254d1f73cea8f3cddc28ceaa059d0aa1ef31163f5c09e148fd3c01033afdcff7b9848bcd7a9235cc7ded45a2fb04ae752fc5a14e457af0afafce078399d7b97de4ea061de9eae7b95f3e249d6b9fd6a020f7388c23ea2d1d01e1512f1c8b5e9040a0d3fd7d9e0244d785febf9a6913a79a7bd98b16d31ca74ab035ccbe2957a532b9568b2afa9a639956b516f5d94ca17578d1fb6e45cd679a79047d0699dec8febcb557fb9a69a8bfe79811543b89d7210670ff32d02106954715f3d95c21672b6d5b763fcc05fe1c5bac09fe7ae45bdd848fcf2490a0f01a7514045aeb6b8ec3)
(pk 9 30 0x1a787df7037ee05c9e263ee3f9118c9bbb9ee22031b9364205c9bf7c105d47d7cff813f5da1699ff324e6c7887e37627f5dd8b3aef429a61fc2887fd8f312baee558a019638516cc5bb04a7d9d0554dbbfffdce48abe1c7ae9b3d8b62d453dc86e62f83ebcba8db4ca708b1f75dc631d68b3f21ff4e9ac5ce2f3916698104674f733028a4586de39882c49e47405ebe63326c7263bbc57065debbb1eaf4cebb6e478cd7e148b5e80accbf69a1f88eaf6dc0ac4065715f6f23d7a7b7d00dbb8ae66bba6d9cbfeb0d3a3bee9e01ad3a3b6f5e95cd3facd79989028891c8d88ebd2bb3299244cb36dd56479c4066c067f2a988cd127f6dcc42e5a15b5688f2fc0c74893fd33af3a03b51f7dc76571dd7a1dfc74e2d1f9eeef29ff9decb809167f98eb8773a890075d1e31d98cc7403db8e5e7ef64e2dfe022bebafc1ae299e9e423fb1e62ef6dd7cc795c6993653beb6ebbc53d954776bbac6c66c4bf05f3861e9acf)))))))
(br 123
(br 187
(pk 7 21 0xfe1ebe0dbdc9815a7875446f23f7e8bbe5b790e1f8b4a21ed3c2a690497b4da661b0ee79ae04ae1ffb7dc279e9278de54a9a7ba892c04f88eb4c5141750690c3bed2a51bc969acf2085f8fd440f6b818900b9b63ff70dad487f13846ed3c0bd43c2ffbae8decf25836d70222f31b57444961d1bd9ffecb87d19c0aa3b7a86cba43cf8d628e7ce85747a1a74c761)
(pk 9 33 0x3abca89be031da7eef5c93e221f5dd5679aaf5d3a1b4526ff6997304eac2eaacdf9916e3c8acca2dbc9e2efebf706e74317147c3c43f00dfebed8b66e9afd5e43c0e9d358eb63c9cd18b3331c1563c453ad3798b537f4eb7e8efeb57904ce3f7f836c707c9fd3146e6d3c63c5b19bbac3cc75f68978da7a655fae43fb5146f4154d864b35cf73bd355b8f3e2cc1b9d3aff932eeae75eb3bdaf0cffb509a0dd556ccf4cffd3cfe5cdf1391fcb76c430f1474d77083b57a4c168f83c71cdb2187fc4efeb14574265e20fda07e99fc5adb5dfdd7c60a755add9319f5b4f1cbbc3a2ea7544c7cf098ad264118d35a7974261562c26beeb4e86d4c7d0f7ff0f0a6f7ff3ffbc6f63c9f44917aef18d9e6bad3c2bebda9d638e5f076b93dba94d772ab3ffde5a7917cccf37ae65f3acd3aceb5c98faa39f2184fdc11d7ff03dee2d25d889744cd67bfc4f70ec98b55e6392c0da63ae7d4c3be108bafc74e8bb9eb92d47da7998f7cf8b4cd6a1f13db21a88d3f5db6577fa8ca1838dc0be06eb1bcfe4fa241569874bbafd43e077e99e03da75b3258b51e558882ad09ed12ad5ebcccdb607432880e4d5ef761))
(pk 8 25 0xafee2d98e1d4e9749f09ecf34f109a78e3e6f183beaba2dab4373dcd671eb8779ebe34ff7f89a7916147f17c66e225df77c44c8b33ff17d045f3bd5e29ced74b14cd20da785f0bee13c3a414d10c317cef3b31caec21561fee668325de8990f2dc86ae4c204362e4ba22c6d2dee27c437d3cb729b4cbf3fffae65f265126ab9e70cf72fc45fed3ff43fc30f26dea295669ff13bc25145a7f521fb93f261adeffe7fa18fb1f88c3aebe4845ebfb4f4b268ef2133ff8edc25fad4453a572ada914c3b08c20313039f)))))))))
(br 123
(br 163
(br 141
(br 168
(pk 8 30 0xce437d3bf0641f6f9ef1a0fe7a1c664e3430e69c2f21bb2a3c7d5b83e9a37ae4878312688cd0f3c8f1d17da6be82b843a77ecff514cf30c869a47ed69e73dc5b92f450c0c6effddee733afb0e8175535124c158fe78b8ebd608c66f99a3427d465f289c897efcfe65f1d5b6fd5d8f75344b04df3fd69dffe2d95e964d43bab3c2bffd509c87530d4ad0a2482f0c4d0cf38b4bc86d57521c3514e14e1e707)
(br 172
(pk 8 21 0xe6eadb3e243cd67cc5cffe3affcc839bfe28495e30b852fbe70701ef407033ab3e0a03315f02e87d24397b443bc38a73b4c93ebd3bf46280c2f5f0320e7b0bf28a6379ec4e17127fdd5b66df9e64a4966c2794e5bf2fe913c54e1f57b2d5ad10dcc45a0d5fe2f7924837b96ec28ff3bcffb887c110e1f92fb942ea4924afdfb6fdbb3bc3ec4496ec3521d6fca39258d29c322dca77ff39df9f3764960e847b77b38f1bfc157386fd45e672fa6da50ef307d5)
(br 165
(pk 1 0 0xc1)
(br 180
(br 65
(pk 7 19 0x1d6199e068fc1fdb24b391ecf0fb4c5ffa77adcca03dd97342ec92893bb37982651bcc50fa8325ba2c1e3ea24ce491bc89d437a9c1cdb1fe3f9e2f4db90de5743bbcc7846f832f8bcbbd0c76ddfb87b6719fa90bb6edde5ee517dbeaf41922779bcea312497fbf84dde78eaa707d5)
(pk 9 24 0x739efbb237f827081b4d9e1ba24e716ce7dd80db8e4796fdde5e67dc847a6b5637e92aef1c6086eb9e76abc7019ec1c651580de38bddeddc6fd83d457670dee71d39d8247f3b55def778e2db2cecea70e0819343bf72f1dfefa17c4e71d3420ee5b71dce0d42f7df837ef351b9b96ff3c1b85fde895b9c2d527c8f351a93c5ef77373162d9ece75b89f0dc07820e26bab3f9ccbca73b24befc7778c598819ce0e60e85ee60b43aa60e73538ae496777e30474b77d3a8079432cbf2795dff9e67c93c2f9903bdef314478fbee766d17b13fc5fa41df5119a679ff34aef7db0bcc673efb0fa06677bea81d3e9bc1e67037e5b86ec16916db6f77088abd15240f0e0c5a9c6fa4f15c30d0f79efddaacf448ae2f1bdb6cfdd9c29a5bbe9a233fe0dc9cce13c3268e9969aef7bb4a199d4e7bb550da41ccf3879c3a4b6586f539abfed26703a3c6ed726f0f63f692481816eae76376736859615c8f1dd36b7687763ef781c3a6861b6c352e60bee7def2cb384cf1d7d33ebb3cf399e0601e9354452cf3720eee492ad159c3bb2e7aa86e7f71757cd567ed83ae11bcbe4973a3c6ac50ea2496220323cf6cecb9eecf5c9bb3b16cae381c3a670dc930e19))
(pk 5 17 0x1149bb3721768fc6f05863e0d43a2f29c96af653bf112d)))))
(br 106
(br 132
(pk 9 29 0x1a47857f8c751d562b223d4393fc9ed2bd13833fae250e65eb8b6f22cd02e15daff914153e695ac4969d542704ecee7667a054502a7cb74fd12dbce2ab63d7a5adff3228ccdcf89a9f44a6db4be188ace05cdf9a779eb9d0e0b3590cb75f2e81e9398b8943d9ad18bd123395c28a71d8b5e45284e765ed6ec27d233993868e13998ee2f8677a194ffcdbd5124dd18ddabf85770a6eda5ce5b376bbb8a1c0a0522997393e2f5790c196862937ffe712bddf9991fadd123a692dc2f3d43b842f3c713ccdb34e217aa329c774c8159bfe188bf86ff5450bfd5425b9159cefc448635a2ddc23ceda83158b60b438397d9bf7226c6724b190dcb75de2b32c5eab6128d6d1a0d5a3b05856b6e7451ff7735725f18ca9477264517a4fcc862d4f24c538b4ecf2f84428325ef08a7bfb31c514febd4cb4cbe873f68ccf2f71297a0cf3f7d1ff4da44ed9b88b462feee658f229bb24d5888c9d18bc4f73346ddff9316e05e19164f8895b9e0a5f3bf299993fff78ebc696643f1ea6ca6a3a64455dc578c9f3fbf56b09924832fcc84c2abccf12018cea173a6cc50e05dd9259f2bf69ce5e552bdfc67fefd5df7)
(br 172
(pk 8 22 0x4fc9e2226dd2f8c58e66f2dd3ff6cefdd7d8d6ea3adc839b7eff6b662cb72a5315e86ee71db7734ff03c68f7316632de4f8d6dbadb6919f5d375b68fda5e64f82e8331c6b4d759fb894d29a8d3acdb4e267ab4b2b34182c760e3363c76d194cebb6f76ed9f05c48f751cec0f7a227de2850282e7fb4eda4a8d56f284631ada73de789ee1dea5badba5f1a7d41c0c3bca131c8922db0eb4c941dff3b752fb7beed5bce71ddee92b6f79b1eeba3346b9050327cddb47373cc789d475e9fd320a896de1d05d15038c6759a5e24a17035062b1adce0b99315cdbb0737397817ea24c54add390fd7fdc8bb748b5f6070f)
(br 187
(pk 8 28 0x3c9a2efee2b9ce5eea7b66a18d1428a705cf4a7d0b398357545d83b7d86e6872c53b386f29eb99a15fdfb2baab877361ee9cfd77b4ec709c3d6862a99351b2f9c579ee787a1fd6b7557699a22a14c7bbc30597732e35bbcb74499c861902e1e43f7058ecbef844c9782a1a3f7544b4a1cc7cf077cf1ddd8cf053fc34d8fea75dc2f457dc1e38e3f43915d39fba5c2050b26728c60600deeff43a682ecd49a05f745dd911159ed38d6a1b913e46973e731df43991e2e49c3a673d01937e2a1bf7091aefc479acfdea2f0d616ca8703f4e7f05dacda3)
(pk 9 32 0x2f2a369dea3755f63294e6d58fe06074c9ce28ce7b281d15a7a328a5786c76505cd64f39d39914bdd399764f4cb4bf42a2ba9c0645aca7699b0ed44f94ca325e65c77694c939bf8fe06da7a4583ba3a1aafdd1213f35b47a4d0731c6b32ed2f70a10cadcd67bc6a38d6ca2dbdfa9d45b18e1916e3bef0580c0e7f38ee599a60b7a65a59f0190fd3253aadc23b0195486a8d93da486fe7a5f5c85f9e0945b7bb88cc653d33a34fb358f1db3e5f6d5c8d633f72d0148b14f439167f4d83b32a8eed314acf97c5afd7bae805bcbc02ecbcada7449c65382c5388e233abca070acec066d7be92a85e5a5f0ae8f5e26b4c57bb3e5f6ed561dc9f01b27ba89ffd0355eae294669ae227d350fd93cbab578b1dabca61521a9c3bcd9167bad55e14fe5568db7fc0b32c9a6ef3d9825bec8a190cf3d15779ac508b6ad7a8d24f09eff3f99d4738b4924ec660675074794763ca738ba8ed15fe5722d7289db2288bfa3ffa9bbcf3255a71ab7cd3ff6ccafe38e659b3eaf7b8b406442b8cba1ca71dc353890bb0583b3dff50e538ee1ab496252bb0b92a6cfd7f0ae5e1769c45c2cc3c6f82ae59e3b45445d57d8d6fff3))))
(br 183
(br 116
(br 132
(pk 7 20 0xd2ea447d2637c122d333ea7a48925e3fc8ed0895b0982e5629e0399e78a9c5c99ffc76ad08eda84ff6278d6b0988e8c6637eb4082d7defa030e64f88d78836602d0bc67794c575f0c33867104a546264cd5933555d7808f9154367c49b5251b58b37551dfa895d)
(pk 9 29 0x114fa4f87a5cc62d4d8913fa538b48a92451f1887f29fed2fe3bcf42ead3fbc5b845aff3d43449250e07338e3721e9dc2f830bd4faf07dd5fa2d1d94f27e8e69452205c7712c8bfd473fea80b2f2b794faf29c442b333cbd57b168736ad644a57e505c55957bda5a74d96b1f194bd4c2bbc4cbce0f8565efd7f2f5cea72f10ff095a4b01913283f065bd60bd943d624b20cb4ca0ea39aa44490a31cf3f54721968fb3d31147d9f24b9dfe022f43a7e892abf4462a3bd98b5741fdb01a1d85a0e92538cfa315ae55e56aa301cd1ad2b42c5a69bb9e4f17b75226a8180681c2877d27b69eacc4056995664c5ceea546d56d80a5a0e3e053363c5aaf41b4e8be31ecd3110b29cc7fc3b8776aa498978eb56667d32466ead29da20498cfab349127ccdb68a9a314d3fc4063e852b925bd3157994e702ef7e920aa3205e1454afd195e04c52c664b20faff449035b6577e956052551d518af4b684aee8e62d14d94e6f2ac558391f185625d798bf4bceb4d982560c9ce62a786433c62b6566e15592dd67a29ec165817867d2ba0c1921927bce1430a5e9f59c0b870ec0bc389ad61))
(br 121
(pk 7 28 0x19e33f4c7d9f72e67fe2e38ee54abd6dd2737c46b1bd15ced146932f58f2eb45fefd67db492ef3fbac7b93c9667ae65e2e898bc0ce5c9bfa044d220256c9a022f7c5157a11e5dbe3306efe80dcb88f98e717b33163d4d7c496d101b109a26459937ff6c1993e8d130fcd1bc56e5cbaf3178098f536e289b7372edb3580d2e4384f27d785b2d)
(br 85
(pk 4 11 0x1b5a4fa2f7e9843a2d9ec051acb)
(br 111
(pk 9 26 0x194037307d0359ab97ca8a4bbf46f2b8e05d27af11867e62c5a45eb3d3f66978c54019f47dc9e6729c77d5061d059d4ffca37af5b4162dd33166531d7311ece831b8c9e4e7e655eb4d14970fae6bb875b69b0c1b8c2c7608dd06e5e33f3adde2a67776da35060b60b543ae1199fc3fa6c7a6ca76d4557899cf624e975fe8502e1d0f42cbc0b65751bc7edcd3fda7d5279735717da4864374e5e69a762cd3c579c57c33a9e6af16c31fb0f4c2915ca0575f2e05da3f61c51c24f54d3229e81017c9eda9b69ba9be4797f8c757d6998b2ef9cda5fa4fd947625d8f249c61bbc5d766116cd19a5827d5b6d22d7992e6109566a8a5b93f37cf662d8f3473457db3eb4d49ec10679c9fb2bfd7ada1f16bcd14c2757b359d4965b177dc74fc74ca9ac10b0373db0f8c2ef943acd3f09932e7691594eccaeda1f2cd7fccef19dea91)
(pk 8 26 0x3bcaec456e1343deeb6d6731d3f22a9233bbf16c70b3bd92505f3c57817cf16d9badb4c73bfc119c63f78b649222bc440c7431c2ec1657096fda16d1116cf61d02f9f9649403c10d41d3be37e672dfb71c86c700f4216c350dc321f4ef6381e9c685b73c67d56734fc03490b0d5da4b3896fc373eb331c1f57433bc32e5d3415d9d9b0875a5fe05cbda7ea72edb708b622ea9fa6809ed82d382da66de78cd8e9703a065ae7)))))
(br 190
(br 116
(pk 9 31 0x31617cbd4c432da382e41be9746fc540be102f4c737339dbacac9e244e105f388617d51f47d03e987da76d158bc2b5fea1137df4ecce0b0cd4eecf87c06d12a36998aad064c9297853aeeb55e314b34853930a5f25ff81727cfa0369699895ce24b6d88968777f9861947fd3ff680b56aac3e2f73930f14cf67e1470ba349bd85e6237c6214a6d29b29d8b0bd5c5b972192ec8c8c5b369d773042c70b31594e78da7a55e865ca9b4e1b8e2c47deb6ec2e4551c1e535f1894c573d05495b8ed397d36bbc57bc44a9bad9f4d83d14c43ba2ab93125955a3d3915af2e8f7fe0797b4b6c3813ea15a70a38569c38e624e65f12baf5a65356f178162314aeccc5633d278eaca8d843b7f9e9fe711f1de775a22fc5ad889eebc110a895eb4c06530fa2b4e2f1e9be77b46b456c57aa7ff584f6cdb5798a8e3d4b0acc7685e62da17adccedb2d0de3ea8fd5decf82d7716af9b45ee16969d5ecf87dd6ab1695dfed0f3e5)
(pk 9 34 0x1988dfb0a1b2d4738b6f2807aa1ba1d5279f4621937677c318b3b71cb7e6385c4b6db2f68cf34861e22b9427f3566389496c35e579c79708ff8eb942f52794ea7b57acf4618a3087a1583c46cd5fee166bba6c3dda15874bc8a9f5835e6391e9219eab2abc5b2eaac7eb1338ada65b6daaf869f97d147cd383f9c9a0f72cfa0a63fadb3391e2f72e4b11652d7992e22ea9336c79ed19817cd826729dfe971787c4918e7d3394e173d0eb49fdf185b5f0c9af64b1ed8467151309942fdd512412b9c8849d378e0cb39b84b705b2cfa1ba0d1a8a8acce7b031cf5e5f336918618fbaa3e930bdce8a9a3e65f58cf6816ee2dca1c215b6ff2a51e87d36d39549e8a936923846e773e857e5dfe3d3363978864ebda23ecd43d0ee5723ce6dfe9b8eca491f4c4abec747e850e3b9dd77717f505714b751517bf5562d115d63e63c321b32e9ec3c1c31d56da345edacaeb0e46bfc0e7b1db68b63b9fbb622178986385d569191597de6c238e69de128960a576d7fbcc3eeb3333b05faf62645644ba0316dfe97ea0fb9))
(br 111
(pk 7 26 0xb66f1c961b9dda4b99783c57ee616087534d2f75dcae8a9c5aadb754d97dfe08ffb4669cee43e933933c739fdfaceb23f69a44bd3abd772bb6803ce265f054caf4e2f70dd9829168d1a0292b1eda7197da5a79a37c8f8a9d4f427145e5dc14969aade3d6d1ef25223e70866a05d1e2b1e96e095848d2d43849e75dc14173978733859cbafb1d39701c3abcaf3)
(br 99
(br 218
(pk 8 23 0x2a6fc9cddfdcdc55ad169c1e2f02d9daa7a8617f586960e5bacf5abb46736ea822cc3d24864bbd87bcbb28c4443e318606679f16ff397cea754d6d82e0ac166116d80d2f72452f8ecfa8ab4da71780dce02b9267e8064403eb2aa6c15cbb6d350e865f696889b08fa1581a4362da02fc2a7665f12fa44533259c74d248aba078100d3eb30fb44a6d392ce24433916114c6645364cffeb067c233dc72fb4bfd0c56176d02eae3167db9387427099d724e64f94cbeeb0b1b54fa63e81ac41d9894e9b65b69dff0b04ce7a175b3cce616b98df9721f25baf4e1402db2b96b1e84d7acc4b0369caa5d0987a1bfc4979b853fcad97dd715f7)
(pk 9 33 0x15eab0fa2a3b1574bfda60dcab22d33ea5cd2b59febe05621db319effab2ae29248957a5f652ac7dd64bda19a5d0eba0fea8cc05faff3095cbc70ffedaf45e024f8ac96ff6969c634d248c4280dfa61ab237e53c9402ff33223312ea6d2d3988f95fcb9151796fd63dc2ed38bdf45b819d0e5865ccbd097b4e92ed02ada8a0acb7383ec4fbc22adfeefd1519e9d34c41969739f58e00c4b897cbe1ab02e0b4919b0b971997e99e862149fd6bc6ff6956f0f92e01a14c629a7db0de045e4cd25519d8b6b4c0ba7eda22eac1cb02efa3376ac7c67a71d1965edaa3924ce22bd0294711ab29b4ee718c98f727153dfac8f1f44c55ff9972ba4aaf23da76d8a5accc7db7e2bdb7dcceb797cdad1022f927543c037389f98d3ea13f725985d665d5e4d7b8db341a0fb101a13ecc4fdc2934c66d02754d69c158e00d4bcd3f7dc8849d109f56119715cbebeac156d2e44e205facd35ecd451c7cc71261368b08fac7579b57eacde05dbb9))
(pk 9 31 0x5789837d20a9b15b02f55adb4fee59a8ead4a795d0c0b67756d08cd23ce1089880bffa81d877adbe39407bb0bcb71eb428b7a2414c67842ccb9cc650b30ab5bb68f8c37f2a49e385ccf6ed3e0bceecf831be262febee34e2fcf20d25d69a890bfa8770ba466e4178cfdc8f08cd3089b4d961c15823d7d3dc63d4b7673419f493153a8e82dc7ada77efce1240e18173125a6a2b6874219ea6b31368e57091ecf56098191457979dc99da12954157af1b44e2577ffb9fe7a5ca5a6d588ab2dd5b534ae3dab67044ab974cf7fd3fd168664b1e663e7f82b5b6d95c961f7521cea17dcafb22cefcaa5c9d924d3fe6ec16142f8a930eb9cf74b2ea6d58eb568ab3a18f5fa64b6cfc223794e05ea319baf10e69969a24a7b4e710bc2aa393ebd454ba7522fff70f7e466954cffd33c2cf61d4b8aa7bb36d6de9972eeb0113576479f5b69acb2d1d62666d3a93df437453080da333b07cc13f718c54b9c50fbcc161d6d0f)))))))
(br 145
(br 159
(br 176
(br 198
(pk 6 15 0x368de456b7899cfe2252e15691e51a7f0ae9c26eb0e5698ee202beeebe309e2a455ce07e9c5b51c7cc13385615a71b)
(pk 9 29 0xa3786ca95a5a76d67c1b13d56f7f3244e28a09efe0f2aed5152d403226f1cfd76f00db54462750dd59c4a50ee8e6d13a6fd9e4d3b865a9e4973b2e2c221ea399696294a23983ae704f3b648b51da5fcc4ca5eb626457965b0e76b7b6646ff1c111db6fc39a644f18a5a2b0d1bda413ceeb905535b4efcc349de383fffc58cb09769cc7fc4f6512e39871d156751b2ec13fd466d2706c4e6f18bdbca213b25e3f8baec03c550fd4e7916e8a1b0556be2f6c26fd9cb581ca8d146b46b3d2e0b0e8b6327c83ac7652279d0c1e7f159124e665f52586ccb9342a5bd97611649e626552708eb66b757b413c97d11366471ce73781e1c78ac949a218d836e7ea710df2da26dff2273e379d429cf1569c1500c15889d495720a86e37a6f50ef8e4c8092d2def8b9778e8368ba8ac6ff73ac382d3e7518f6af279cf07c3644a9a5629d6b00d891bcb915871324c3e0190fe658815dc73df044b5aca94ffdb04f1b09958b5cd3b18b6b3e4b84eac1e1bd6c72f6aff7babb455b8e9f076d18a875a512daa3915db69c1e4b0a226f316d82f729d3fb79bb6381f37e2b6480bdbd354705467b51586d37e8abfcea1e63f8e8b))
(pk 9 23 0x10d9e9d56f6092d0e45bce2a5dd5eec78099f7982d821d739d76a75151ac884d813fe580de5aa2d1d83b6c023fcd6780c6f6da2a0721f4ef778daa25da778da68a8dec50c237a4df2daa278ecb03e53cc9cab0388b5163cc4aa7f1382b68f9a5b47647af5fe8af21e05690193728df9414f7d5339f53074887f76588c50eb767be78b7650393edb63c3bcfb4239f1b7ddbb25d89b47bf71d81c56d536e54559c9a32ed5145696799fe7456f4513ac3a8e8a7101f321c043c9d73ba836220e22a17541efe19cfa8380fce3feab498b4d9ef1ffc9a620b7380bfdb6e40700d1b1dcc90646f3392fd50615858efe74d5bd7f8151567ba8f7b4ec07b912eff1b9eec43a4e65038223796513257233d2fee751db2ed9edded02cc4dbf6e98749f81dee4d4ba2f39143fc93))
(br 165
(pk 8 29 0x10e69fc44065b871c1504f78f56ce7f43888d90f0416ad678746f08636051bb6c38e0262d9cfa5b82a1d8a8aa1157cbb15e24573c8171e362767a243ba5a3ae7b19dae024126d52180a19cc6ebc429f6d43a8ace6a347e0df8dfe8744b71f5de382c059e9712ed2cbce1101578f5d2eef6895dfabd347acbadb09c0915450f7397dabee7bb135c4c971d42a4832a3233ffbc99f0e3fc052ef1b1ebd7d2f7ac2713ef26f3dc815ee5a693c708bc6977bb3cbe8a93fd11bd1625f5caef26b9fda4170c692fdaa19e7155196a89893349a0255623fae667f922c92f72802c534cbbd21d13ef51)
(br 156
(pk 9 30 0x3c8d947229d4db4ef30fbadaadb1977de1b9adb3c7ca4d7d99e066532efbe7467d6c63dd6d3cbb411f474db8665d5dad125812fdfa61d16b2eccef7d20ddf67be88de69860465d2f21b65c110fed7e92c9705c0335a763de6bd894549d63c1c2afddea3da034e88bcd9e34c36cbbdaf39a65bd454cbaa3db24db8f09e793ba8e710a0da143a9a1f4db4e4e64dbe4b598e3781da2868a99744baf5c69f6b4cef02bd68a256a8ab1265a4ef1b0388ab80ded26890e9aa1417455342795d99a64def3dc4df99ad525b450c072ecbd138a9977e62ad8af536994972c1f4d8903932f214f2cc0de4af1c6f7ea6955154495c8def3375eb9a726f901b4496865af9bc66df76d997449976cc05aa1f0532ef5ccbb07c7af814f70ae188e95ebcd153bdfabed50f34ccbb01d83a653740947492d732efacca69e7be8366f3be74d3d9b9d6b7da277bc92ae44b13487a2b0e125eb1dda6d7da26130a071bce2897e92d15317f)
(br 187
(pk 0 0 0x0)
(br 158
(pk 9 28 0x3bdee5716bc992cf29ae7b58f0883645ed78b63d12771d8271b795c9d7d5ee8a94d9972e21bbf77e88bca24375e9f72ef4e0a837a65f0cbbebdaf32feb9e668bfaa1bfee2e387c8688837fbb27886ed577976c358f4cd4f7eb978b2a31bc43768b6f3419c60e7ba9cca5a4e6dd735d1663972f70dc3bcbbf26d117931c0cbc5aed35f261f5060b6dd33ab5e2ca71680fe4d3f704e0e766e3aa887e4ec799a6ae46f299546c271b8868b6749a249621f8398ed391623e601a4c6f79b6bf84ca71bc475cae6bc305429d422665561a0eecc9af46d0567a64e67a6b4cc584f696e0aa984fa719c308c543ee708faa5f3689c9f5eb4d5ffc26489c524f3ddb6f4daaad506f04ff9a7fb38764e29c943edbc9bf4f779d735c09e4157c4deb8935d5cd7866d2d1fef245984e74bd7f79e9)
(pk 8 35 0x274bc4eb2bb1e0682f484f224352eb319a98d878de8d3dc9c47c540f2254546bdca536e1a139ee079e7b837a74e7b0d3d6ab3fad46ca68d69d1563d4713de9157c860a457dc828761a27334cb4b3c7cfd337bb9d7368b5c52854664405d3aa22e91d88af48f3f82e8a915d5d31b75dd68a8deb92faf51a2767f98b49705ff70f217dc33eb7896e7bf39f4c70ea1f6916d51aacbbdb3a65dc543c60c5273540f4739cde4b93023a457cbb0ea2a0681c997f19bad465153fa740e6f8891f14d719f903e9da643bd3afcd0e33d5077a5e6d36b930f46b3ca627713dd2c23cc743d21f455a25f029a4e9d53213da6fd450a6969954e29d05de67b5ebae19ae0e6d02b33d87dd6f325d5c6f4540abeb925a6a34044ecfff65))))))
(br 133
(br 159
(pk 8 27 0x5e24686f966f837709d8741b8e39d5730a806b732cea37ca3db1662d0a1c65c038d93988c4763b0e3b7c53525578c63596ead2486e750f0c966abe579eb431505bc375079d21fc70d7ea3ac9197151ee78cba1baa6c05344dfed201a6c1be944a6a75d43263bb21c874dc54360ad25f32e9dd31a6186d127f4d8091ef30789ba90d2498b4d2f89d97042481d5a62f1f1e871dbfde5821d93698583b65839ed3f24871c070a96e620b18b061cc5dc8a213ca0fd5)
(br 183
(pk 7 26 0x87965703985a124a2a1d60973a72bdf4e71b862d5d883b86cf30ab43a67bd99e445611ea75ea864d3cd6906d5e61ff11acbe991541b059445aee10eb3c2e7fabdfcf51247a6c4de65f)
(pk 9 32 0x3ae70f652bd9e9943f25806c227f5cd7d16995c0d6a8cfa89fe721f812bcb5349734c3a0f01da7af30328a8082ebe2fff851da027f67984869332e241601b6f8e289aa5177eaf7fbcb5c8fe348dd39ae3fb5e1ed9ab941d17df5a4f261de8aa88ecf6bed95d69d00e4c6eefd82893e80eefa4f185fcdbf2130f1fc07aabe3165f53086b2fbc4362a468eb1369c2ec1c3b1bf0a7d7578fe1ef2d5310b9b40e28a49c3aa16cf04b98f9118adaca7b0e8c38203e2b6b843a621f60be2ab7fedd03dfe5125c44f663fa43359e635320dbacff348a616def35bdb1de1eae4b0dbde06cb0ee781fd40f1dff7ea9e854380fd701d95fe1f6592f14cb5e6d07edf92c079d4695f9e9a1eed829b6be75260387b977c4b75159e3d2dfa35b40ecabec758c87ac590c6ed0a740cf7a9c1d890360e04cf32e3deb03b1d24f95cda65f06ecb80bac5b4eb281fbb60bbc86a25a13df39120f57439ce496b83216738aa167b6781e3ac12980dde87f1c86db36c986dde9b4391e62cf6103a1e0baba4da61298886c15d7df5882dfec106f3c8f578c4f40a1e78fd687b9)))
(br 121
(br 116
(br 154
(pk 7 24 0x3fd9fd6c5c532eb9ed67c8697c267645cbb02968ebdaae7ffe8142a07d1ccfa59fe1b7136e99e4f42bf58afe486eb9d5443d67d2e3e8ffd7133b09db79df125ba9ec8b0e79cf169d65109f3daf8277bfebcbcff0569e0a8ed976a39c4fefd6bb4ca24b2b8f59fe1)
(br 172
(pk 9 32 0x77b9d1a5664832cb31622e10b0db3e2f32406cb1477fbe314e799b98e1b9cf108fb6d769e5cc1532db13f79b59f3fcbdf404ecd7778490b4686f3f670b717f7e08769905c19b59f29fa87157a250616f2e25309ffb62b608cd40a0c4bc2cffdb01289efee6a4f4f165a0cb9e9dd4fa5cc3241ede05b9e24de5cc161b96e0f77b6f0bf04b9f50646b325961ff730b3e8326f2dd0948d0bdc237c1b2dcb9dfe4c91175f19820ef3e2f68dc40532f679ad125cec170b2c699dbe9e4161295d865a78fbe302d9c8d6d8bdd66b6670b3efca3de1da7318abdec1de9faaf8ce79f310133efaeadb1bc23a5de318ff81ecfe08a7d33ae5d8bea20a85c012f3088bac1edb00f466760ab7b5c4d979f4c4aad71175b2ecce0b6d8ad385f9f1b60bf8c7b2f68d82eb2733f5b0e6d67c0a63a35eb2ecc64bc55b861e0dae67cfad1d6957b7973ea158ec9c87cb33ed18be241dc1e08c1877b27e18941653b4e76dbd820c9ef9c0de0f8c0b65dabb4484f310502f42e156bac4e6486ecbd1cf02cda274c8c5e8dc2d382e3ee7da79d8778205c38be04bef6d96138ed9c0be72d)
(pk 7 21 0x7c3614d72f18c97f5d9762f1593e163fcec567df23fc7d9f0baf4df77ab95a161f5eb9cce5ec1bfda715ba876170bc32cc0af6872fb1efcecef8301750641767df168a7e5fb9866c45a7e852202c2892172f9ed0fd60163e14df3da1d73d181751)))
(br 110
(pk 8 22 0xafeb451e828a3e4ccad60bfc3e0333d714784ad3dcd386f43327579454e179b75d7c272ff98c9cf90e0193b5da270ed72e6d5106edbc885f5e41b10ae74eb9cc13a74c59770e0a21be32d87626f52f51c457adacfb2ed5a03f2551e32be1cbde43711188109f6cdbc257aeb2ec2f511e32f610b09c513121a1793c3b3e30916730500f8caaf66bbfcbaf213a4af1c8b897598427cf97a5e79cbb27e17ce4c73814ede5d45bd7452d9f483620b36b1faea385fe32ea6ca76630974c5c4d769ef2dabe0f135f4f4b3c8ec7d35cd2ac7de6d388b308c95768e7c579b42de3312f0215db42914781dbc60203d767c9b057ad116cf651d976eb0e13aa8f6a220c9889ed8487ff1976d6c99c3ceea649450fe597a3)
(br 178
(pk 2 1 0x593)
(br 98
(pk 9 29 0x5f179c5fa032847aff02e2779a25361eed2f8fa5e17c3eb9352e3b0342f23b3e31d743939bc88e22c11ad5be2413c9ccd4705d32713bcc41279399980b3ef19c60b7ae9d6d3bf18cac3b91c2bc133ebee72f35c9a44a76d7785032d3837538088e22271d8399f608ee556d1394ffe21f6b2ede417274de96f608d38324e11d7c1505073fc7d053782a45a1a4e88e9aff69ca385c3697db1b49ca2714c8bfac4d4397b3ee1759398ec475d2606e02a773925350ecfb07461459f68cbe21f3e51179766b680c992da7bd9c226509c49d3c97eb8c7f48931358363eade790a1a7d726be6b8ec8912dbe6cf8175109e8c07eb0bdb7fc2f7b0f20c67dedf0099f139731d8fe1778cd469d2fd726d3e7fbac04cf93f985e0c82ea39c55bcbe9aff708099ca779a6da766336d623682b30f028f815127f438322993b6fd9763581d78a646f33016d223380e8d1e1f4628f298518da6870651202cbb1bccc65bf93f26318ef43936231508ad8154deb8d77d77b04acbc034d7b05e4c1db64fdfe87d181978dbe3178dc29aa22b9134627e63d61)
(pk 7 30 0x11316d04aff8a37a75cbab4a132596555592cb7534fe7d6084fbc761787885e4c963d64f72eeb7e9459f09e9cd767c7afd01ff35f6c039ce3468c024e5b2d35c9b9764b5d03776c2d978c6e5c44a24b75ae6ef2e9bfa786dffb2ed732b98aac5ecf8adab47a6d96e345a5d0efbcdff218f7b085162223d3fb4f6d15b1d9befd25bd8f6ef73718cef7d0f)))))
(br 103
(br 124
(pk 6 23 0x2d476d3c3e2b72e1e33af4fca24b88bcda367dd6479744c049605f1be4ced3c8b5ec103bac8f11019aca87)
(br 122
(pk 5 26 0x9985fe66eb6e39f42905120309bf80b6c4797bc63458b072a8de8ab3d35a34fc4eca3d)
(br 142
(pk 7 29 0x8ab17394e22bd798c5ce7b8ab8b156f1994a6b939ee358cb042753b4e67f299e4427f333e143e1fcbfaccbd46231ebffa79d6d75518bacea5e1f6099cd819d2753899b9d15a7ae85ecf31697014c25e0e67d9c62040385d150f12fa3)
(pk 9 38 0x35c2f0b352f4975d364b1d82b87ab4f0bd9733897189301955120f75e7c17f53d017a8cd336bb157fc402925d72f0fbcccc631d99d3f69ee113c4ee3806f38c9152883c1412be2cfb855e551ea493c50fb4515b936c587b14cf99728b4f3df387dea0be080666c0ced2f1d8252a9aec51fabde66d314d05da28fdc25579abd45fe32e1451cf9a2f60674f13f05f5cf4ff75b3cf144179d8f7c85ae9d6a7650ff2f158de677e8f63f7c4921f69ca718bda2b18e1a6d7aaf36d6817270bf048af3b304a7573b4e1f69f9467349af657910bf3e609e331064efda713b040d29cf6da0fea4cfd57a583fcbfcbe267035c2d389ca75eb6a2b049b450c3efd259ee3475d75d0173e1f569992d17cc29ed68512660b3bf43a7ed3aacaa53a6c45e62605674b8318a829796e62c627a25f9dfabd68bcc1eaf67d446f8daff264ead288f4974559fdb04e7ac36a09ebaad5a6662f33df9ec2259c372ee7110f5787c57eba5d9f21b08db9544db821458b287cc28ba2cfd233e8a9d48ab092dcbb4b6b11afa729f9c498675309e8c43ed406cfd18078295292e229b3325985b603258932e0b43a2bcc7ad3b4655692dd5e62ca76526ed07))))
(br 181
(br 166
(pk 8 29 0xead500828cfaae7039fda78bde5995a75d73399174f6ad29455eab9da314a1f3df9898babe2490ef60bd100a88b4d10398b77e899b54b77919d88c5ae8bc2c3b83659ffce3fd750d39ef175017c2be1d85e3b2d756596e191a3c19c582b7385afbd08cef62ec8c85aa13c8b506cb27da30e02dcf32df13e07dcd3d32d70fba9f5e386065dc31b664362d1b493ece1cc062948f0a6cd0cc5abc1526e293ab72bf4239d721afab5a62f19c1499eca2e7b5)
(br 185
(pk 4 10 0x32eca2d1bfcb732eda3b57780abda23d)
(br 91
(pk 8 33 0x9a029979cf5ed4976273e989054e43b8ccb95ca4fd211fd2695cba87314b99f512e56f3d5e27b79a655a7d861eb5cfacbb330f9888a744cbb1425c6582daebf505a2b852c6594cf429f460ceba1cd656a358b1a30d94472ef4ff5cccfa8713ca7f89fb8869a054b9edfe221f333d2ba1c3992c65ebbfca2264bd1d781bd1b05953a62cbb5a8b6fd22c32e968bc54462ba9afd457faf9d446857fbafb97c531f3cd782ad23d65434deb09b5c4e02a9db52dc8a1c38e033e86c0e8332eca752b61a35940fe4f2162b646f0907efb60545284767b5e92e22d2fd2f899eea2eb4392c5dcbbd10e4091ed5)
(pk 8 33 0x145e5062d8eda79685bd66dbebf4966d8101abd95aacf756bbfcd76799ecc62970fabde6336b9c9bb4b058832ff734f44bdfac0b79db2e7aa35189badde9acbb70b465be0944cad19e7abe2037e92c37f7eea724f6cf61c9ed5e5ba24c5a544f216c1b50737323cb77e92e664170a7898b059eeb7bff8ef039d01049db2db55fed757a93d82fd46bcbdd0651078709d5ccb8f47beb8d64963dd5321f3f8e445cff25f0e53b3999719762f8bd645577a8c516231d3cf75cd8b114cf0b261408f8769f9fd6b9829ec3e7f63cc497798b7f475f52bb2ecb7178ec1c074b10f9e0725ce99765a9781c16691a27ce450a3af9ef74d1692ebd054e39e90e1f4d3125ccffc67cc90439a3515a79972bbf48f25a698bfd7d74678bd74f7511eb460286cab5d1))))
(pk 9 35 0x1f0adb51b2f878d6bd3ca5cccf7265ac392daa510d50f0a9af61ff3497644a06a24150d99738bf482d192cbecb9f2bf50ae7605d66100e15fe536b95cff35fdc9d742ee7da781ca65f055976f76aa1b2985a2d2d19ee5a031a32ed74f769e688be53ff95c993d2772ef5ca21e8d26e7c793d1ad1ad1114cbfdde9734f17fdc98a157b3e22f3137f938a7228287e8ceac27b81023e47a430a1f70b46f89a7e5da645b0f2e89c4c168d25d3496029d4fcb421e8c5a665f69eef5e95ca36b940f334698461cf9751e57bbc3e2ee880bb1efd116613c969aaf288c686aebd7f91be646e7ccfa5cd3da24ccf9390f28cb0d840b8123cd77b899441fa38a8268a8f4cd3aeaf187ea84c5313b3e570dccb3bb443e0b1452ed7aaf22accbda769173664bb1d80c473db44635787de626f728e9ecbb112648af50f3c6ad38d56d769c967f79a0dfe35915ea674d1388b85a6cbb613dc8f02d182f25bfd5ed2cbb0dd06ef33d72e9d73e0f05da85d67d44041ebd1addecf9d3461b82e9d0167c4551fa794728fe6f01a6514766725ba9c5c2d30dda779b4a25977a7a68c69d650587c04a22622277bea817652d8773b1)))))))
(br 143
(br 130
(br 116
(br 172
(pk 9 26 0xc2d383f3e25c1e37e8c278933438e179aeccfbf8e13b6687658b8a7ba5df6c53330fa1db7a7869e76236543c5c441e1288ba9a35944639739f57d92e52662767ecabe8e2caeea8ca47d779de1eaf68f681f15708a5dd11379a325ca63b6df4703d88f8a9778ec29a5121338f331dce3b487a8e05da7eaf1130a2be3e2c23d102dde09338b917d3c68dc73f5a291d82565018883da2876d14e523b63c1ed11105c125f4501b2b3abc465467bf31d734f07f4469e6f094669245fcafb31eadda1bd1668d7b3e7967d49bb0567ca5b76f47bf6103c88129a39fd72eecfa5c7787bc82dc2cfa2a61f199f2f9163788985a76977f7406b3e628219cedbb65793bf4fc29670b73569369c817173d8be7de7d1d594904361bb422245b467d6ed9c6df748249325a1024e40b9df90eeee33f350c9676268d6ee11f6f43b9f8ce46378d1df6f2f8f38173e8b968da393fb4315a7a240905c5c62a5ce0f9fcfa410d89d374767c6d8b77593c7ae78fa95ac25e0121aed69cef0a5fb294c4ebd3879c82d3c3bd75d)
(br 132
(pk 7 28 0x37871c915d70fd78bdc2313bbabf5326d5f8161417685a48ad94d97c33874fdcedaf31719b5c2466bd386644721a3ffe87351c96b25adb79c4b3ae0933f787a1ed79118b47dd0f50c1f539c4669f2c91cc5b9c6715048d1a9f5c455bb66bb699ddead3336ebb77565495e0abd35f6da11bc128be7ccfb68a428245f77)
(br 152
(pk 7 31 0x17885556990e64823ee91788e538b7ab2d6dbd129b0bd89179fb4e2bdfc96d3b4954ee45f463e882ce1c36393849ca4ca0aaf7398b69475543f13b6f5f0ede351d5db4cbe2f36c3d70a6cc17f4da2f5f8c34ac37f093ea389d7daf50c47292fca7db774459f)
(br 176
(pk 8 22 0x33ed2eafc258ced09e310a5461f51d0c3c70b12705c67d16518f25b2b39889c0aae5d29d92cb6a2cabd259db057af623b63c620afe02b17b47d33abb7128e02ed69114fc17561e4974c3167d102f08e743b171278c1794bfd19b5641fe72a98974a666be6d2bb6dadb48a76db84471e716981f362303d9bc58aeba147d127c152ac95a69bf78b2e9c58f1cc8b2992c4fde778b2cebb8515a1da594170497d5ee1cf9b43bcad3fa3b6b6f451d8354488eee51df45f622dc4f14f09b574efc64e76df9409e6fb9db7bab2af9741623691c9f6c8efcbe32f)
(pk 8 29 0x4fcbc13853b4c82e0937d4eda27f4299ab4e1c5a28bf8721db565fac4ef4566c5d5ac6745b4845813b58b42ef2ba6c46bcafa38627bdd037647c7f4ce98679945556e743bd1e38a7f656854729ac978431dc39165bb85a769eee89dfa3b82b9c5ec5a5dee204964bd2cda6769bba5d13b4c49153bc2a8e7b4496ee7338882496d3c4ecaa407f786fb25d6ed9477052fcce8a9889eee0274f650505da1228decaab0198f69d7a7bda0a99ef124ca3b5905c14a7d3d5662bb859de2b1db243bf0955a64160f44d69de1df0eec8a4b6707686c62b170b257739487f4f45652f22fb4144eab774ba5fafb306c727f4fc765ac8941569bc9c4aad3c77385ce8a94ed338824f5a7139674b46eeaf444a76d9f)))))
(br 141
(pk 8 25 0x469355c3a3794af4a39c623978cf699628071719feb0d3d88717cc59c0fd7296603228e8cec9170a59caf30c20b12fcfe570d82e5f329eac974075a73f08aea744b333b457ada4f936aca4474d8d6ad45314b2ad12e761a1d699fcbf17e7cd7290e3d72faf328f4881ed7112e92d343fe60b5c5cdf64f7988e435c2221b296bbbcaecf6c32ed82e8705da5f39e6824db37baa8e04d58bc236433f5738a4df9f02574e779aad899422e697b6e2e026ad5d8bcba06117e65d55de8c5974498ccda1e2f05c41c31f5e94b1969cae5bb85655e26790edbb33949372e1b01e50ed7c279f2e888ae7a4b2d)
(br 161
(pk 8 27 0x438437755b0e13cd589b48a5ed98ab36d11e15eb84c303e341059f54b21c2c7759cd16618e3da9b946bed2fc1aed9b6d72235c62cc92bd5597f0db6a790d373e316be8d9c666b71505e846714267ae2f3d889afb51a57a5c629619d8cd6db42499d19ccad725b6ccb647f411cb4d99ed1a491d074621235b84453487b68d2d0ab871b7b75cba31ca3924a2a2d095736988743167698bf5c10db29b152dcf62f60abd2e65e5c1d8a0b16e32369ae27b27167cfeaf06d5bbaf0d3fca14faeba3325c57a5f6c53d96497224dbd2187b39b65bce32f3824971c75e7b0dbae19a80c6f2b8bc52b0d1d9c5b61dea96ad2e83c5a46651d98bf49766eb4ce21d27dd5b60f32445dd01ab45be40cf0e1c5e992495be6b325b6c469f9551af317)
(br 166
(pk 7 30 0x16b38a8bb497e47b6e97cc463670b61c649ac63d439966641d96e6ec304a2b60319fbde44d1a9f9b479ea4f69c6ced6c2787367cf2360bfde070c772fcc7a3ce2624304f9d28f1536eb8c3a310945809ab07fbd5c2903192459ac3e0bd33c8aedbde129cb99d423beacad8baa395d152fd985286e705b8472ce8ab44ae76432fbc679265d2fd706cc6b4f32328ef60191)
(br 180
(pk 6 28 0x21c825e4b6dafb4947227da5f6936afc8bcdbcdc25220d782a6a2a17d1cf3267522121b36a6d9107ba5d)
(br 154
(pk 5 21 0x29139c43ec5a6efd7019fcb58ee2394e2b568b4967b55bf5e60a67)
(br 176
(pk 9 29 0xa63ac913c153ad313e9b25a3c67f2d26fa5ce3096dbd8fb35625cd6791c71a69709d366f9dab7b1eeff31b8e5213c554e8e80d2e1df905bbd8f38ca561a0768f87944367af327965777092dfc6b06ebcca08c913e604cda755c46a1b397fa231e32477e6ee25819c6af70a24ef5235aca74bc434bb2b10ef87e4e325ed02d6da8f4b64f5dcb8bea33727d5ec34e338bcc8c2f3bd56677984b092512ea6b29a5fbbc71e5688ae6b30b4c883fb3e7dced229dbd32f8b1e9d12e5363ddfe6297982cd6798cd4cfe899f094d16101bc67522dd87d5eca25c8cc5b498135394b76f88253a19a88cf7e094df2d6976d0a722de4984f2fc7761a2b6cff99655d94b30c066d03764a57199f71db0923aa9cc49a5c16e5c566155abcf1c6b2997448aabbc70cac6be18cef35590e3af1b9724abce34365da0e9c90e0bd3086cec40c3767182d1a3b554b798b6b605b12fd8245759fb397c7998aac997c4eaf69cbf0e8892f152ba1d95a6a44b91bb45e6d61b0c649acf32203192eaa4e310cc4ced315b4f53a9ac163baec3b431125cc9aff3a3)
(pk 8 30 0xf33cd0d0eaf1ada3324fe6743a65fa531ac198bc50dca4169722f1a3909b9cbceb15f26122e1a32d9a613ca9a2e7fda17f79c5e3a1e5328bd265bbbc5a715957f9ee818a5e1c5c5e614d3b8ef9a5f2fd152b8b594efd39f04c3dcd1de2e2311738c4d86bde48baf917ea3eab937f7689cbf774eee7c241c968f82d094b19f659a4452066a410c69296ef32ab4ae6121da2c0ee56ec36f235918cf3a7904a90465af3ce16be23b112f9bdf95af212846f3d427aecf3e3262b4823377794fc9857322cc1091bfb795ce32fc979a7fda4b36c5c263e6dfd1dd9fdb1ec5ef892d1a295bb0da65a32fd64befd7516aac3ef2559303))))))))
(br 145
(br 116
(br 119
(pk 8 18 0x3987afc3eafae11db15d7cad2ffac8ddb84e67cf8760f8b8eb22526fde8275224afd74db9b63e4736ed1b3e8685522d65b7ae5f0346f5eb6e8bf9699e4a40e33ebb8d27e8693fab113c68bc395607f880f7d9560607c3dae22ea090ee1cc95f62378c250a43c6f5d106b4984cfd8bb152d1b6eea9f9aec40e24848a7ac072cadd7c628243b4dced18997c12e6e620d2cf3506c4c3fde2f89a9cd1cf9a303ba88d5aca9fb380f7f68cef07937595b0c3bdb69db77535b31139ff951)
(br 191
(pk 7 31 0x59ec0e8b192072fd5adb46a920ca5997466d70f156d48b4c497c78a497f205a98c597d9cced9c1f3f80d9b4e3b67326db6892d0d06236ec43f53df2982a29b264b42ad3bedd94cc91dab4170faca5ccb78a7e1b81562130f69798b8a55db7)
(br 111
(pk 8 40 0x27fa6bc50d25db70d8bfbdbe0b9edfa3b92ed197e5f3328b5c1e4b1454e5d04a5bf47ece6f1b6e834316adc633dea49ff350ec5a3bc5c098a32ae6f88b7491db39baa2edbe8fd0ca4acef35856190442ece01a849fa2e16339be3b0651769c368fd9ccf1c2f9c77cfc8c24abb0916ec64ab65ba2fdea4171690d0593f6702e2dd8ca2ea4ce771a650499cd9c1604cfc4649becd389c6df792ca51255dad1b5ce6e5e33138978b945b573571057e45f2817105e3add946c222d6787)
(br 107
(pk 8 23 0x7b4c316595fdb1a233bdbe7b678cf3faecb7ee5d16f569928bb9b9be6669f786cec6717d3fd0e73343726842c1893f2f8e7dfa19ec9f6ef6b3cef8d6320afbfa11dfcf8bb1be6858b2fb54c9436ec16d46687c9aacea4135145d9f079b53f3b0ed9c46e66eca4dab7093c8245f7f5599bbe04eb8ef5287f23222b927c398ee1b15ee6379fed5f0faada24bf168732bac988ec96717ebac6ef695437ef8ef523b6ecccc537e8ac675ceb6b9e3a91d90d735ca338b8760927c1e1bae6f27717476892fbf4ae4b2fcc517cf2f14f290d824ce04aabf4234bb632d3bbc77035da13bd5935cbc558b9176697)
(pk 9 29 0xc12624582de50e8d5688c0bc7817aa31f5af1c567baec2763c442e28413d467944bcfca606ea4929fb46275ccec5f596862a9249046da66989cbcc7aa85efe0acbc063e3399c5ded132efbf76e9299b5d7a707ca537170a4ab1f699128bc3d5c96258ae1e44522227cf8669c587b4e1f67b292d9f3b0f2437be2392f68aae6e676de93ca4ebfd45ca392f3d9f1ded8be8ba8ecfb6c5236332f8604edaa46fc543b9b979b6191282adb82417106a47c7f7103d4ed38c58df69f28ec6c1b2202e4c1f33ae1fcbdb4870f1fcac474478dbe3305565fa713fc5d2e26556adda4b35b692995d56555f04d7f5c6b64b5fbd0a47cda3629bd5cecb9a99c43d6b5186fa9f18a4839f048bf0cd73fe88d39bbd21362cb5b2788e4f99d7b3257389fd65fa4b4ba8f79e31106cb4c517b901fb5d663e190c2c7677)))))
(br 158
(br 156
(pk 9 30 0x8f7b282ca4cec12262a0a8245718f9baefd3377f3936749661a454161d056c853c83996f4da772ce9ccbaa77a9882bc5ad9355d94dacc129d0392d7e79db9c5a61f10fec81bbd5f94e119b39fc90ff4e53154ff3a29f785553bccd34e60d5657a9b0f888448e0fb2835068ce530a69e9c67271e6504672dda2849b274283bbf5b13a1b36aa824e27f6b65992f79bc99340bb112d6f36ba24961f1dcfe5734f461b9c4151de4daef2ea1b8ee893882bbb36b28d90f7db5416db97fa4b20ac7955a40b296dc6dde37b3c0ed504b4d3a1f865e8a46c718120bf7a1c672b905fcfa00e4a49338ee326e46de768120dce91629e98671135a46f5db7274ae2beb86c6338afb295f9b5de0fd6092af3445fa0d578b5b27ca720a2536bd5921f397e755ea1a2ace26a4c9429fde86cf455a66f0cfe6463f93f5fbac24459e679abcd2fc39eb8233aef4d90537ea321d04a2a535eb4c0c9c779a6e91481afd4946f5e9a48eae7cad6b81)
(br 176
(pk 7 19 0x1cc375a660701abbc6ef8b64f8cd6516139301222afe6db8ad3352bf69054647945b0a7a27cde3ea1df93cc0c9d7392446c3407df08dc9de0e05346aad24595dd63bb284876bf17eb58aecf68cc63fbe4c7c3b02b37903c3)
(pk 9 41 0xc90cc98d511d35e29b0344726dbb6f6b6570ae77f5ea1d3f198f82a892a86c5b99c9c23a77921c8c1ffd15fbc0e6cfac1c77b302532fd659f695681f665fbacee77c125368d3ad2ef5e87de4ef798b6e722c434ce96f419a6565269f3ac94fbe77c94cba403551488bc6d529b3c275f6869df9499094ef2b23329682367f78a79c2206360501e74ce09c8ed33bfe6d194d0d14c716833bdf4ef2ae91f7763396dcc0367b4824a4bf0259d945ff3f9267f24a1bc9de655449fc11f78ef87e8b1b0e3812773bd5c2637d7611bd235251f24bfa33fbc06bd4df20dbf4b5b05255944b306ddf5f8bf738731699a9f5ed02bc6679ffca687d47259b5dfe645dc456f230300f0d15b65568eefd67cecda534d19c0e4ea1a4c1b2d63275bbfce13bf85a53fd199bc7519f7d3f078b80eefe8c15bfa7e273b09db409ce228bd922fe6e40d8b76b557a273382d9e6494c76c7ae675816dc3e010956b4b46cfacc3)))
(br 165
(pk 9 29 0x1e2c4d14f7fcbe2bec46031102f9ee6a2f73934395cb74ebbd0dfaeb1ff54ebf36525864942739da258f6dc5e5737c3a0ddef52a6f1cc91dba87516f6dcfbf285de6f8bcaeadf184c3cef9190c3a29e75b8ce23ca39fcc7e77b28988cae5fc54f2672b0ae458bd487536caef690914c9733a4a35afb63c92a9224e88e8eb84e891124b4b6e8bbbd9443413a241698bddf4d758de044914f2a197e5f1253f32c3d24e918071526a08ffe45f85735e34558f6ab38ced233c360be2cf1ba690243048dba84a6e6a8fd2eca1cd36a32d2d1d7056a59e2373579655763b29b4d15570767f2fd9fe471b2b38a61994d7f2562911a9e3f97e13ce19c6dae5720bcb4825a70e455d5aed167a1f78b59342406417388c4bb5d9cf3cf06d9e53a1dde71af4be9bfa6797d1aca4714ecf0188e29f5d2c9b0243b4b287754093bf2915ba88f2a2ca02d52d)
(br 102
(pk 8 30 0xce66d32fc82629a02efda7137fa8ded12b87c5bc6b045e6b9ae1e2f0500934d68d0e7b0719d2e1c7d50f17174ef0f7e8298ab4ced18a15c265e8a7f13d5af4143e64999c62d8c5755a6b8bc076af43ca68c97e496dc78904c40f9bf078ce383c7a8ee0ad31a13ba9892ca74c025d8a9a622c9ab669a7a319a6c5c669709114ae02bd45d360723cbc660259b4cad5ad0876ce0b78c4719c390ed7521ae7e1e04e8cc618e3012322a8bf917eea2dcbc671701e744b91a1917090bc08f2c9d1f7c02660a5a24a127d5ca2aefcf)
(br 88
(pk 9 32 0x11e1f13eb99d35aa21b3039749fd708f1a432ec7e5e1ad0c3c2ff204a5867b671c07b3d39575a2846b11cc92587c637ee1a6bb382b5447157232b38b972eb2d36f98d50f223aebb4e7f3133a2e79ca6bb31125837e633d522f3466eabb3617a5c755f0f1758beef75b2c3117394a8845eba2e4be8c26b28566ca87668afd6a87d36f343ab73bbcc4aa5f2986da76d3bd4446276926f90a2f2237e82a299afae9e7463fafc8ab98887c3f4c0ea289d941d64a6f5e7823d69b25fbe328db83f529e9b27f82ef29d59e38489cbf330fa8e358a39eeb01a54666274c94d361f29c06f2b920a3f1bdd6fe68e71604c5234929c756f5c8b538b16cba0364f67a65e4bc03924b727d15ce236789e68bc060939bdca8fa6295c8bdae7f3394da7ef9146b46ba9747885eeb239b45cf8fdf6bbac89b43b2fd51341c3a852483a1caa1f29bbc06efbf8a7e476cf17c5c11ea69d5739afe4d58ba7e6bf78793)
(br 172
(br 60
(pk 8 29 0x1b5b7a2ba3368faac0eb91134bc8356b662e6eb92a9fda72f89f4c8ad75fbaccc3b73904fed3310f9ae0e31f1c03665e17edc05d5957a9d68ca53f0f9541c5a672256de7f38992cf11bcac98b4a6c5d95df5e91678b8e2d4fc76d1bc98a2b9a97ba5bb6d339177564867d184877ae4d2312e4726ff6e330697428d555c38bfd7739d67ef2db9ae66d573812bbbd0f1b75cc5dce2375b6a985b06e1c3b34c1ca5d62de50b557f134c463b2e9a60e0f16fa995e38132e795d8679a77e467f96486fdb8f39e972acc5ad9c4364f84f6de5f9b54db7d728ecc05db5c6f697f51)
(pk 8 23 0x6baa87572226b874bbce68c8e35a29739eb24d456b8479eb96226a8f59a3ef8d1b4c922777d48135cc5340649012e7be9b2f3699fce0a4903bac5fe40725db43a8d0182e8aafb439241504dad717bbebd11e9355a4075511bcb5c3c09024d3ebc680de32482fd7ca68f0463c3c8e6523189499f54d52bbd1910cea44ed33460eef20c54d3038dfd773705fbe2e2d74efa2f584721f548d538249a8222d2009054ed51126e8cfe5f9aba45b14eb85246c8a48f9429da6d094d9980ce202c40297511d7b438b6904aac45df51d943a1181b9b9c73c29f5c9d22da67b90b68713b288cb56e6508bcb3052ab461f29e514e7ae4373119e16763f08bcc55ce0160e4754f2466734c25de2ddaa1e47e5f1775))
(pk 7 23 0x274f2febd69829b72775c09510f00913ac1e530240f68043b0f672f83a1debe8c1d791789db372bb9a8b48c8b6badaaef89d7a7f332fc23ae0f218d81ed747935aecf23ec833ef515f313adae5e04a1bbed7db8125ab70a1511fca2f30782b6b470c6b3db3c5b32919e7be5f8fcf26aade2e0b)))))))
(br 142
(br 165
(pk 8 28 0x3a90ecb280935fc7ef5f981f0e0188bcebd364bbcae60bc482a35a1dc29aca22af0788dde2f2b8be1177e57528492de22f3bd5c23a4225f2ba1a5cef2dc8cab0fb233ce82df288d92df9251f83c7ab4da707a28e16dd66a1b0544416aabc49768582d6e24f4f246d90eb288f9c8d07b5bc741e04ef75439bd7224c35fd36c2015a75cbf208ea0dc2e73d8f5de121df56d32d6929fc163b46f96ab1e5f25809855f170f4a4972d)
(br 102
(pk 8 30 0x687a806ba6719c097f5da375a2ee257b5c2a2b6936ce87284a4e16f86b8bab5a71da2af43e87b49b62b236adc61670bd88eee4eab2fe4382e8b9fd74d7af68eacda17eb9fde369d6402ce0b1d85e098d1862a1b2e49c0201d7ee8130e04aeb33f48d308240da57a8a2e5873740355259743daf1dcb90a3304dcc3671cf35cc930919d413c976bd86af07a3f9e8d0f52cd77f2f9982b46972190d0e22c0b8087dc20687d4eb1bae1e6ddec1f4fcfe45eb0dd11ae4be0ab99be0b9992c4e5a09787078ad942c64f7b43a7256f9)
(pk 9 30 0x17651d5cc0669854d678ca0769d7b719e74be07c5da3022ff1722fb4cace0ef74cba31efac1d36f1220d5a7da716de13c771397efd7908b5c8bf7f59ae3a45d99179b0f994b4674b9deaef30bc92f7d91857c798d7ca455e1f33138100cd9fde56535aa552ff748bb10979a2d01d19aeeb115945c3d6e0e85b3ac0c0ef3dad50130e8a9b05bcd5ee7b922e076bbba146ad5ae43d3f01d1707969d60b4516c3025a51707b55dee7ad1980d368b97ef369cf03ec9d40b8b93f0f6722b4a2e0f5f012cc75ee3eb8ee03d5829afa2434d7e144988a63ad08c2ce6baf809eb5d2696937dd59ca7502d0fac768df255bcc1fa30ec8c6bcda2abdaacf22cd18b089ddd0f817ac2f5f9d6ce2316ac97c470a1872498b443e6759b979b47869d4af86972b10e6719c7586ba9a6ffaebd4688e4f87d72652d7e92cabcf25daab2ad3d)))
(br 154
(br 116
(br 156
(pk 7 21 0x6d790c4ef5cd752596d292bb5ebc38a9336d4c878575ff50aecaa7ac6dd70a4dedbce99264c89989c5fa82e6a7c5d6393f8f5e4d3d77e8ec96db9c7bc5ccd98b6ac9787152625f87880a8bf2bed9cdba2fc985e977a1254838ad4db50e50b3cf6a38ece26b9c66da71dcdba65f847620dab8473d15cbc2ffd1c44662b2fd41d1)
(br 168
(pk 7 26 0x2dccf14852f8dee16b65529906c94e6bedc57891a7bbd4f3b4e0569e4c52bf1ada72ab299705da12089926d3d970f78ee8925d832bec3ff7978cc1bef22d7a7d3f8bf9c53c415bb9f971057e05bf8acc6d5c8700d8ab2552bb5e654f690e11c1838dbde5ff501b83523d8f1033e496712fc870729b39b4db7a06b5f17)
(pk 9 30 0x5da148a7c243c5409d3c7fe78b9ce1623938ebf3687812824527775886f02d88fe56ef9164fa246d4734e0bd7fbb03c72e703a344eaf65da1c3b4278ee120773a2a7a0b05fb64a07a4817efd70bc360f55157b4a6c79c5a61dc5d7a1986cfebdab778e43c8bb5e244cb304640f23ab79044ea710e572f3d832d3af40d0ef0fd71b6794e239048bb5c82c66cef892a76e138e71b29db41532db8275c86b84828baf6e4056d3d7794c1503d9532cf1b19cd9326f22bfa6bae5fa53b751cd1af69cda5e8bd91b5ae1b29ca7ae414aa89558de0a9b6bce2d345cf5368a622dfe893e072928e5e96312c97bbc7733bf5155bc4729db58f57ae57abe1794f7898bc9dfa645b6f03f19249546fda339c82cc786ec9debea390ebf57b280fdf1885fb79da79b5476505579275c3ded2735ee42769a08cf4e3153261e8cf682b4e533f89f5f8e44e4102f65943b5f1552496af1983b97179a7c5dfae72d)))
(br 124
(pk 5 15 0x11be5a703ae476d3c146b1388c983dd6fd47e83)
(br 172
(br 134
(pk 6 16 0x72f1a090bfced4dae475ed075593e89eb14e9e415c81c0cefb9b5b1e4bf9c7b37806520b15ae6879d2bf5cefbd31)
(pk 9 36 0x6d592081cbf1caf46f149785e120315fae73f904e9aac821b2fc5e44a43e3c169b1bcd7b20698f538631fce3998a7bd11c44a3ea217da26cb4fb4064929e073d8243dd9d3c16a4bd3cebb3863342e522a73af4cd3a8acd39d12788e5380c1237444a2ca89986c828960a3f054e2cbdca277991288c9f9a6522eb79583ec7af4d62dc5bf745bb115879b44ecfd457d99c51d1330f8b73207c1819ba2ee644a9fa6512cea356f330e2de446f361a2763c9f03e41f743c514f88b9a0d978a7e703fcc07ef1b5445e5fa7379d73df511be636a8a0c1ed3ddd2dcaa235c9dd09274d62af6b5b27c4e3581f1a5fb38a7338383f15d735f04726541508eea9cd10357aca2b1bc146bab4e81bd72f57bcc29f2ede269794fa619e2572ef4d825d41456831ac1ebe665f89c83473c936620ba1c9f511178f0bee437f569e0f03ca7ee9dd4d35938f5e410d9d7cc495474e0a833301d7ee2047ab51224a6ef56f1ca64aa9b0da8ef334d16310a7b69ba9d27c1335b7bbabd2fccc461f13e786b60d72b059f0e06a521d9283c41dbf18859ae53b92ad4ed399ccda782c508ccf0a1d6569e5107ac99c0ebdeb))
(pk 9 29 0x75a74ce3d288e21ad98a222474a75c8d5f14f386b715ce9aca2e17d4e5ff5f50172b45dd7823917e2f3899c53628b848d33d38e78cce35e1483bc9b474461f2f4bce23588b8bae66889d72fc3e5f07b6a2eab7fa1179a4fa658f0eaf572cca4fe6b87fac8bafabdcbbf446f2327b30f17c50bc03ebc343169925e5173380c469b075a67ae5eceb69a649ccfa1cd3513ae5f2fc5ee77901ed13fd71d1de665fda5baa26bf50bd14cea44399c553c2f0b00f3c3d8bace534cdab93847c66c5175e97c032f18f93ad7e45c63afa63d919aeeeabcbf6d3d97c5f360d9567be1ac0369e09052f4f4031f3be27b997c5e758bd1662f28a2383657e9448e03f4d175975f98048781d178d00cce0d5b44e37bc591288e1cd17ea9925a688de586abc9a14e62a2ead3da7d7268f904ceaf798eccc398cdd4aad387a8e03cc994a5147f4178488ebd6dd732a314afd25b29ad1719b2c519e7ab4ac4d2fef9177b9b))))
(br 163
(br 141
(br 172
(pk 9 24 0x685c22496e87ef0aee5bb4499c5b8e86e55e080de731e66538472563d1622eac4932e7cde6aeecf7468f9942c297b0e7bc48143e6714ef91365ad80b7a2f3e37925d32266af876757f02b357bcd4217e68731993466c785459a794a3afc95e6ab1163e4d50814beab7bb1e6653a29be6d48294952de6f67b61f7e1f52c47d77e902d982dd58f43f05c2bcc0a6a85cd6d9fbf0b713f494f182a50fdb7b1ee76999d4eef02bbf02ca709e1a9eeeaef0a8a40ac782a22d2f2378666c4d22d219e953abc15871e653d6f438c69ab350543e77eefeb072f5b69ad6ce7f759752854cf70dc558f85b29df823fe7c0fafabd4ae4e1558493262d329abc28a7e66a839ef8f0e8b7a202e0938a9967dddf139af80d3783c06a9e5913caa29e9845fb859642ae4be51734b25a3fa926d78a622c2d894702f54995c5993cb4aaaf1f2ca68a7adb4c190596fc5aaf07a24aa62dd94f03e902c352f)
(br 102
(pk 5 15 0x2b46e80c467b0a42fda0fd9eff71925bd64d168e3b3745b316983db63b)
(pk 9 30 0xad0c7c1e0d4c91d94f579c496c79e7a57aef6d8ce5cce70497d1ad58643ea0b993f3ce5f2996cabcac798b4377541eb7019a59e15cad882b4e6cbd1798b885a9637fbe2e7ce0914e7bbe4b01910597882fe2245bd12c7c3b990255ce2fd7c43993eda5692ca70fb6f38df04f7ce7dd85e096dcf430bcaed305258b4e2bd55b7c476a4070b912dab920b3da4a63e8fd910e5eaf05c372ca7324b763b00c3fa10bf685fa68645525388a6fbc4c9e8ef9ea8efe057169179326fb1e8d8a1f1fd2c867bbd165dfbd5f14e537655be12dd507686fa78fbc967bf07c881fafb844a44588bfb0d7e86eb3c07d2693b08c50472decd044d3570507107e205ad64e65329c6fb27af116f68992b864b25bc1f4dbe87160ae77f1fd93d329b33bf4960fd1d48a5c453c23b08a8ead18d94e771cddb6634979de4316ed1f025b5fc2f1cf143ab9daa6325a40e294cf652b508fd258b586abcbcfe220acde61337ba49764d2893e871c39afb1bca75e9a4ffb40eea0a6734d20acbe1d4f2f4155e7f0d7ac7baad5bef5b6508c6414d83d5ed22d3ce197da2c78eda79f)))
(br 134
(br 132
(pk 8 23 0xc126d235e0babf4aeda2d83b849d2368426a4756f94ed0b84a76c5fe71be3743117689e78570385e0c290a3b80c68af22667d134689289778509912cd7dfa343ce7739d426d3313351b9a82322923b85c233307f701711073129e9b297388db605de7dde6ce1425b83a0dec52e1cf8173dc8ac9b6dacde6263eeec3a31f17ca68ce34cf86eacfa761cf731f7a2b605ece0ebd6535e4c4cf1194249698c6f2022dba9ecc5358244572b3d)
(pk 9 35 0x2753626cc5383949fb355ed22b2a9a4494355e9074e0e65c9cc26bd9b1ff6cd312137bb6c0c4d83b393652ad70939b6cce2782b7a4a74cbd3b83aaf1bca4278eef732e12ddb3590cd355e9fb6e8952319be0b9971dcfeb37257bdf465336d5cd53d15911aa53873d315e52b975035b72568564a733825c28315b3ed1852f8ab5061cccb32ccb37a6ae3d9e56f090aee5a159a8cf760b905a3f729933555cd53d0a0c7b67b295ced01c13ca5a65701ab96fb3c26129d16fa4cedd8f4235bce2cc56dc269af64f29a0c776d67c0805c1f1e5764903b76d18531f7264b4e53f28604ae5b515cbb27a6c7d70905a76850e9fae5b7054965ff73dc8bc9720aa5a456c46d9167fcc1fcf496532bacb9bc19422b6c9e6fb85cb9deda3b94cbe07313e94bf4a8d0ffdda5362b792f119a4a7a2846e4ce0941828525080fe74e53c077b8d3a96f8535b0b850853259c37848cfd399c120bdc80b33640709f3a53179301afb9e8675911bccaea4139f431fd14ae22f37bedeb))
(br 190
(br 116
(pk 8 29 0x1a714ebd847a45294db9156f18754e22d0a62ab78f8c33213da547757e9d61e9b67c99b251d5ebe29cc21f5592ef5a61876ed8053bf12a8e9763c124967305d66a5b9ab7886e627d69baca75a111f08a2ca38761e0b8896817688180b96838d503d1fc651ca3f12a5cd1ab00e1483f110ea476aed8f699899f63da64131116ddc5d6f16536925fa964a61f03ed947bd17930d3c7f7a0d472afa856d30eebd7a630c87d2311597877edf1598a1848e21dc7db75e22f5e94cb9b2d56d5f053d68e0f1794d7a4c02834ed7ad34309cc281ada3d11ef28ea73af8cc6bb0775d97d57ce0ef470bcf4157888b6ed34b029c4a0ed22f56f0bfe23d02ed6dc453aa036daf5b7286de13e81ced06656f82ef196b3)
(br 165
(pk 5 13 0xf375baba8b50c2f925dfa0311655792db661)
(pk 9 28 0x4d01d7a0ad0bf4ceef63d0c07a416eaae4ac3d16d2d8f73935940613a60f1ad9105a39a61932776d388075ee97382cf671708b7f400ee44593d473395b84a5840570e522d259c417075c94f4d158fd980f5eeb044c5a68d55958562334e22d2e47c1f0f329e8570e2856339aad30b0d2e40c670e4d4f90eace28afd3d8cc3e6c02586ace21840da598f43e330f61fea295b341e7b16c188b72da571046f22c3e8919bb6f4d38a2a6ca74c775907bafcc9abd019c536d331f21581629fec31122c680d2e24a9f855798b9ab457a09e53c458debd538bca3afa6d3f2cd74e872a839374669f6f0441cc4a8ca7a6ca725c1206af45e55d3235a7e44deb8a6dc9769a246f31295968eb639e3fc780e3e050f8c447ccc665aad4caf55bf54e2c7b6f3562aab69b460373a7ef2090f299311a095e6ca0e038f407577994a2a064d6707a06e20f47ff403806162d8170ddee1338452ecdb7b984b222da7ec7bbde69b29a182b6ead09452e5a5e6f1a7e6fb84ce8729d3686ad29b081bcf45b339c2824b7eb31686f5216cd25dcfb57ad3acbc80e223b01c1a8ab6f692a33392ee75e8250e53ca70f973a72993db)))
(br 106
(pk 8 27 0x33ebd6941967dce7071d97a441ec7b4d362e4fa52d1b3cbd8a33f1aa7915c64372ac0782095cc6b19f2b894281c8d02b3eebcaab6b667e0db784585c10286469ba15b7b3f7a097394e68c903f51d7eebd0f1793028886f52bd2bb696b62759d77bfa2f62b3e9b63c76d3860736deb9b2794f1371298f67c5bd594fcf21a2cab9ad6e288639aa8abf329fe9254f86e1596b43b1fd4e2132dda653db79e2e2bf5e61b954abf72d644928cfeed34da0d7aea22553b89e905c92870ed9c372dc53d3e7b9590fa314e0c27822d97c5a711795dfa3ba1cc8cfda9a3be73a8383ba1f81db76082de534daf159ea5c0b6145aad29e8b8f29da729b4bdcb58f5facf8ee57436ddb)
(br 99
(br 218
(pk 8 33 0xcaeaad2653b1e4b7e822538566d0fb80ace6c9cc0a4b38a9ed31982a5c2d6bd576109aa83e49019050ea6568892f6cca2b3eb05aa557eab5f14eb3c163b687480b91dd9a6c87d0a52ad25bad659c0a7be9da6612bbf565a48c492d9ee3b862f3429b69a19488d5a2d92d7c61690201d9a1848cd7a4fb5466f74b97bd62d63e4b2fed2ac072df49b74d36f161ba03a599db611ad9a0cf655a2d9c4124c0aa67bc1a1bf4ae4b047df4e88716ab36987c67a70117aca6b44f42ac76a3fb8ad7360b9c129d3dfa9309d6b44ddedcae2d9ab0cbeda332f3a810f)
(pk 8 30 0x7b95d063385f7059c55db494c46d6c27b6f36afa6d85d5fad36a8449f9a7b8f98f2f3cf6c533d590783fa70e6d125c469d6909e5f17a6c9f67d1db6717129efca8c7b85ad6de29e98a6122da680fe64cda2d9b4ae8ad6c2788b0ac9b54cbd44a6ddbc3e11fd07cf4ad9a2b8f482966d2f79f5882610893994e0929abde64d373e26e90c233574d0963c3e8fdd7b452670a4192e0fc55e9e814072b9b0ae5e1f0f16e53948acaa67110a42bcd0f34836156b3c98cc53af19ed349112fa897a65f5916bfd6893e4551c3ceb5793ea394cbed34db4af47c29e4ab28757b4e1f298893f734b4eaf1848acbf535e6039fab))
(pk 8 27 0x1d81dd1c0e547eedbc988caf2d01f6ed32bb53178ee0336ef7eb08b5ec3b427b631e0e15ab8ec149cca6cfbac3ead599a0fbdfa9d67a0ec16521cfdc72e4e68777336b8c095ee564d0b7de7e0fabcb716818c2ce13d1045bfd4d30c3d7356d5f6d14ea6da43a9a8652adcf1a488161013881da719cd75b455e7378a6d550fbf407f334c88c43d64660f46ba8bd14aaca4cfa1330b3d15653b03f1e134b81e9058a8e4b69ca653d129b6631da1ef5954eb61597e8a64b9112e3e179301e0e262253d3f7013b5e60f0443d9e93ccda339107b30f9a45fd6297ba6955824c04e9adc01b483c26742287fc20081985a77b83896629ad3bf62a15bdce6e0f94f74bf8f0e1369de6fd25d153476130b9fab))))))
(br 124
(br 166
(pk 7 24 0x3c8ae8705e3bb90e6da2ba97d076c554c64c7766de7fee2bfc47200e1f481d82ab7be446b999bba9fa1cd4686f183c4e41769e4377424f7073c9acf2445fe0b391a39020ce2c32888bac3e266f82ec65063a1ca7e87ce0ea1c062b41825f11337c175cce9a64ec388c8dd3c3fa9f734f3fab90e8a1d5cc461b4e8af7603c30ec3b9f01c8aaecc987d20e99ce48de7d5)
(pk 9 25 0x14e7c72dd98ea99f2888cdff7224d51dd217dcc7a2d91af3f2293591bce67dd794fd46c307408eb4d1117fe6273379da796325575bcdcea47d86ee84fcd4b9366fdb1d6ced25ba680b761d6094c18f252674518d93dcb8b71a03910523f0083b97ca83037b5e48c11be2ee8f11109673c8e83adf1ac375f66dcadb86787049df8321b9441c075b843e5073eb76c1328ece873a13420933f3812e779e11e7697e49591196e9b6321ba67054188a9db1ce3fcfd64176cdb6705dd62f3105b0903724d08f281c157276796d0125f455cf759c092319e0c9241fc45bf08ce14766876e070edb4359dd8df2a434fc2095ced2933b77cfee0bd3476c4a769d6532490eb059f5e81dd603e91ce9e0e8ec2331da51632673fbdda7b3e63269e76db285dd4eb4e72e7f5eb6ddd872748b3ea4d3cce3f8e85c11076f9b476d088c1436274d94e62f769eb3a459d3ddd016db47bb21cd23a5b9c8daa43a6711f3ea93))
(br 194
(pk 0 0 0x0)
(br 121
(br 172
(br 107
(pk 8 24 0x593b19f64da29d9f37b9e6a2597f494538fed7b259494571a596986b5d9124cd90f35de6af11c36cf33d57644fa7236b4dbd78d494fa610d9fc976991895d55e8fcb73f0ec3b5bb49e6d236c9b5673ca72694e7f2768c92f59654cd379b190f076a3a71a716e34d753ba838370339f5df90a37a6baced3693ab456c6abc1229e0f3bee99e5e46b9778ee6e4357d99d5e0eefc1dfb83dec13bce79fdae44cc53a697cc45f330f237acda4e5192fd3c3c9799da76dedef98f13a3f673632539884f30b4e41011175b6d6452d7d183c5e8bf467b8781dd6db23f41346efc3b3fbf4e9a6633c7033f1892de625ea60fba797b30b)
(br 91
(pk 8 27 0x290f917ae23bc678eafdd82bd347aa9a46f507c6ccc6bd9d3cd1b08d1ebbaa6904c436d3f1e035630e05ce8a20ab1e414d86d5e0e17fdd4c3faff5964085365afb66d8acc95e202410d989420ba1ca69d75acaf7be26a7549e96f3329e5f0b78cecd4a6bc5d61b310105d649cf36b82e2daac920d91d0e69ec4d7d190456fbd78a5650e92abcc49c11d1948ac17efed1af15b6f1a3476319a9d347152981ebe46a2b64597fbf0f158885c2703dd)
(pk 8 28 0x6b9a70db5f6ce85efa274352709d92d3afb21a238ac5b0dc761b9d4d9994d8ca0db705ed8519d8a809fcadce237a6a6f6cdbd75594cbfdd36a0ca2041eb22981e44904bd99349da70136f590d48d67954da1e7f1382f4c0936bea75ae02c206a0b1385bc0f13c07be88ac8b6230cc3d48244ef213cc29acfee9aeb259d18a82b1115632538de1ab9a80a684f0514eea3ff744683054118f8edbf1dfb1e16293b08c94920ce8cda6dd3e09d50e22d577c16f2831594b041c17827af9857a66cf4d2abaca63343a8828889c890ded8a35e6b86e562af7e74eb2882d362fc7ecf0db4f77d0edbd38c4d75f645b6fde2d4e0abac5efa116fb6411cbfdc663b68985dd8314566be42f774760ad1d19075b)))
(pk 8 35 0x7a2b29873f493654772e718c62d9068a81bad632ccdf685cd414560bb19ab6887d3f19bba8d4394b4669b16317762a1f8315184adb857ad23058c5978c462ce122dcf16ce1faecd1a3fb81c5703ae7b1ae6bababcf667f72279c10f18cfee2b63c0e333b2731138943ae03567bd7631094837185e4704757493199f9aefef22df522a327dce25f60825b7eb0ac3394c3b3d50621b3b049dd230f8882c12af7dc5b3d88ed50175f38456c9b4b704b6ed6d36d1cc97fdccea380a89ce43f59d228bfaba78abd7f3))
(pk 8 28 0x49b40bf0a2b4f79321604a1a6aa936f98a416e233c6a741f6277948116c9a180e3b593bf851b5aab4fc562dbcc46070160957b8b04a74678659dc777a9067f767ec98b4a75823904859a6440b7185b86d156dc5e620fc188c5bb20207049c6c14e85ce1339898ca938d3ac10143dbae69ea10efa3a74e3aafd434cbd80b260777807698ca959609470b8ce267233c68c51a31942d5018a9e63e9d0b6b37a6bc3870d54ea2a9cc467ad2619da50dcf94abc392b6227b2850d06fd1d098a119ca524630f9c765822da7412325b729f0c7ed91170e7c8ab3e3a21c740962efd3017bc461d16df14304cd90d32563dc297d8c8147287d51bc4d3af61fd5edb8bc5725248c61f699a71d388242e63c45b4ea96b3fed2acabd50f988151)))))))))
(br 119
(br 163
(br 106
(br 136
(pk 9 34 0x4687319d6a0d6093d778ea3f25dafb78d125098e1b9248b7383ace7d1ade7969fc30324c4624b1a43665b8324592516f32cd66f96e95c1549645eeb7f98f2794e7229989e58288c1e691acb99655ac8351dd3f22d7a4fc323453dadbcc9f77bc76accbaff75fe9e645cb2946586ff005c9fad8735fe77e896dd5e27579f39c7a44abb98297f907f48876478bd0eef3882de2db315b1439420d1c987b320764eef119f62f384f479e324a4cc295d4337c5f9679da84f3fa87d3acdb6fc1535e60b932dd6b675f196b08c955a294cb8f5fadba1ed83326be2ac2ffa1c712f68cb5abc0abd9295eff4949c86278f012cd3e224ec885eff4494eb244b13d21c4f4e1d866a7b894b582b4ec7abd12b9c337d94444c64dd312bf55f3f67b4667a84931431ab5d09219eb1128fd9abcba5f143fe49011926d1b4eeaa4139167d8f3895d252d6fd27de3dbf7)
(br 142
(pk 5 13 0x3ae6811956f018ecea679e3d68d0665adc73b3774067f68c890c3c7fb5)
(br 172
(pk 8 25 0x1e7d5c76c298bcc8b27d568a21d56cd4ab4128e6bff57b6f3aedd33ef427e73f83b493ff9e6487452f36ca728fa411dcb99df5acfb1e452722d599ffeab6115929cbed3b1e553f82ed9d9146f01a0d955aab6c797dd5b7a378cd182a956f2ee5fee69fba0ccfef35f7d471947991d9fde692cbb60e3ab32a8c49d9e5367cfe7505d1947dbabd234eddd3aa9063b25e46baadd36f5b4183b1f892f328e2f07776b7844d119ff439fd04eaa946ff3cd0879968ce2b21dafb4ec7ab7bba2ff70f)
(pk 9 31 0x2f8a11fc5fd09f2b4c947e3bb5fd0d79e7a1cd3231fa9179e191504b52946324b31956abd0bb7038cdfa492e9fc5f3619c5b94190618ad6d3d6f63daa35de8318c3a18d3e3ffe829e8d61427a86c78c905d96d5cd4820902a48a7e71ad4f3f62453c1c3d455d0cdddea3bf49fea5aa2c1adb70744cdb320d54ad3a8f5fa41c543b368c12abee4ab1253d4dacb3cf9a450c47743f68c067150e79110e532f052d67f064a73bf4482eb244ad3a64ef17c33a2cb796b1bd7a8969cae0ab11fcbcaba39dc2ee5f0c9ceaeec943b8bcb777504ff104bdddb93ba874cb6e2842564a70bdfc71a39df9eb3188bc12ff7585e87148fc733f95547af12df32fd3f47aa7ae9473fd89124b47ee0e677b436a52dba6778e190e063b5cdb77096ffa318d5e8a50bcc4cb94e895915c2b716ade1782bfa05a3938ec7a64df49457bd8a53f73de6c630643eb2d74e5e9118da32497c3c4f844fff7493cb599769dd557b7cf80ad396e5ad5bc0e0a97d253fb3418140eff9aa3f9827dd618d6cd944fc54ca1fb27835ba94cd039119a2c89466e2b901b3e5f2abf477db))))
(br 183
(br 136
(br 167
(pk 7 22 0x311987d133b8129f8701fbcaa4e65262d6c2788f3377b5b1beeedbf15de586b14143af2a3d0c97558c61f27332d882996c221d1e625d3b9b2ba1e5815e9561dfacf78d95ce03a901ba8ae1a84f3ae6cebbb898969ccef63ee2b9deb718c3e43b9bfcafcadbcc53633bba7e4d5ebdd5e4ed455ad4478c2976ab018a5c58a7dc069387053153)
(br 227
(pk 8 20 0x4d66331f596db3e4e6d11d4ee0355414991567461bdfa4b8ee049b0c87154b8b69db6a47a3b8289de8cdd64b9a3264416f0f34a67bf5cce727fe385a2659bcce3d8724a44bd9b27332ec27f804992edbf06a65dd6d3acb1cff01330eba99769d65ce1ba3c22c40fa9bac50cd14cc629861325c08a623fe13b512e7fe5c9426db3cc0bfd0cec537543f712e79814d29e2da1bf52535bbd5975bfd8e55a3cdb131c63406b57b8b65d64cfc37bdc379323c277a5e856890d2e0129e5d059297b9f593dcc4f4cff593629f9f137525e697711ba876d4b2867ea5d7a23b7e3)
(pk 9 26 0x3887c490f897b5e712fe60f813aa9e7bff9fe1f59db75b3e0a7d78ef6f9ebf5c222fad394e68af028fb9d648d9adb758e2049dcf85bd4e65638cc231cbdab3d9a2bbdf5b632ceee77784f29b2b0d4d02cfb4584af73b84e11f6bc96b2ffb52731248a1190df961ddffb61be6813a7088f94cfa664bc5056529bbda76d9743eb2ff4232eb4d5395f9f31cba8c8a2cf3a5d3f68badfe9a5cf2c9bb79cebb828355192ab5b09ed394e1190356db096e4ee7cc71b8739129b5b63e6a28082933dc44aabb8e3a7198f94f052f73e5d0073fe6e77fbac3794e30e7dce1f27f7769c0bd40498cc052c37af52524a976784d6fcaeff2ae18087c33139c738c3e02712ac59a3e95b7d95c1f034d33af496273ff3e25b3af3eda905b66ff02debaade1f0147a6c024529f0c0656e7c9cd0fc67564b86606e5fe45f70cb02bd2b975b74a7ad7f58f55bfd9fc9e38d791498719f8de05ff5fe667700b3f94ff2b8dfa314cbaf31f3fc892c0ba1bbc1f5729a69eb1)))
(br 161
(pk 8 28 0x6dffb99703a43779bfee234d8741bf49cc0b7b1cc42d6d3740d7fbf49f6653d9723e2853f2c8f42321f31c3417a1c96d41fab0bc57b3877efc4b798f0d345b51c9655449fc4362235acba5affb54663e0247ab9d45a90fde1d7a494ebbd250e81d998e478c60daa65c350ce2912bde3fd754c94f3382ae6554493e714fc476a28e86ab56f68417c7a24c7dce118b1d5eade2d88d06fe29e47af5c3d6491399125866af34eb1126e54192c63b332ccbd785eae33624ea4bde2b08cf9cb5b22f11177b9d9eb5595cb3088fa180af5ffb6117b80ecd6ad5d38eff715f0f0c5b21ee65d72eb2ff118a122fd78c0baf76c8a02e5e690eaf18fbda9fe5ab30141a4807c9e676dfaf169dce872bfdd6406223e97)
(br 121
(pk 8 29 0x13f264b32ec73f47daae7750eea78bcf7e379327cfe1cd56d1af4a7bf5fe521f2bb9ccbb120c0656ceb29eaa453a934b915be29e6f8ee78dfabd576ab25bfd89543eebf703b8344c2de7ebdd7aa535aa927b988c60d4050eb20bbcc63d42f6f89b57bc757f9ddaa9a0aeb1496b2f5937c5dd8fb90eaa4e64969e6c9a79feac92c56c27d6639f125a30100e7a8e4b2abcdde1f29314d67ebc52296627b64d5e2874cbf45b0499706a1bb4e8a524ffdd7a5ba6d964b3a9ade66dba8fabc07d567bac26823276d1b3d5e737f70505d772639c992d891)
(pk 8 30 0xea05d84df0dc05bd7895bf9da33be1c9ac92c2cdc278f77877ce3bb0d664557acb4ea3c94bd14ec2a9489b66103092e718ca726875539ccb27d62f161830983704aef2ebff27c68ea152e29e5e0255ac8cb222f67fa01378b4fd66c22ffbc5951a8caee16f16b02b0897af4904586f12eaacdb5e2bd2a32252ed6f67d64520a4cdb13d38adaf4b0fa5725d9f2ab7c44a4b59140a4ebc7bf4b5969f4656af125c0e2a329c2def192dfe04af45863092cbad3bfc050fac66eb15f0ebbc949636ed7810ee97137ea6c9cc57525fee00e17dca95ce995ea35b7b1f4727d06ab67e9ca665ce22937a19fc275e7bcd9ab6403edfead4965d4d01758bc7c572ee17cc0135d46ce18a8fc6ca99a90eaca17f94bbcba4b0fb1))))
(br 190
(br 161
(pk 7 21 0x2bdd6c78a6c4a8d5bcae294f7ab112e83db6b214e96f1a1b9733f53bf343dee739bc3f70adc1bf4cb41cd0e30c3c06bee0e31225aa4814c58e2b37575e29ab93bc2acb6fb643d56638b2a247d9a65cc4badb07c505eaff75ab549ccc729c448fff22b6c7da7)
(br 121
(pk 8 23 0x3aa5ce7db152b54db6b64499971160bb091ab21f1ddfef36f8616f8199f34653310bd859f26450fbaff4ea53961dccdbe56cdc388711ff5696b44bf5b64b30998df0911975e33aa941fb9ee7bc538b39a8e65ca5ce9a4d22cfd79ee43f537ccc3ccddd3d77b7ee0951425dd79bdcc8a89452b5866a5fee21dde8977567cb3b60f068a7e275f33acd258ad26285480ccbbf537aa1329eb15cf721c0d4b440ec27b8eebc292653d0e13b9a282504bacc2ad1bfcec70df25deefa17016f26fe806c2a4770f9c66383c3b3373eac6a49e625e68a57c0bfe4388b0b54b25e339b3df3e2354f59ee3e5e8bc3c4b8a6cd88a794a6b6c4645ab79540a927b984151f9491265692e6336ccc224c1e53caec71be05094dafef)
(pk 9 32 0x2cbe9c76ca791eab7fabc884e2bad1a10f6c4c28bd150ec23354a9b2bb712d615a129c71c71fd4398b319a5c0a4d3613cfa28996db1e4c0decc2bc60368a1d158466e233fd45844ae9629ea6135519c336ef5d61375e9c663e5dc4cbc0526872dd1209851796ea4a8c3e865aec8975d0f8a5c928a45b294dc45394aca29375af4893d0e4b1796e1fff18f25dc48948b67d567fc52d6eb130fa1c893ebc5729b4e538cdd61c6fc955e114b4334e0b7a132087c19457eaee57c94bcad69c4e6af3792d0dcbcfc27e292ffc538a7e133abca69b5f14ef1a0c063b56aadfa4b30b450e2f4330dff34f5e0491e6e45186bcad889ad7ea1abcaeff62335d089c24c37d794fd677f70e323f23019849ea9a310e459b6f75bf5cb88c66ae1f459a1dea4c7708894ece6bc4e26703af4cb87c9229536cd9f2fa282229a97fae62f0cde1d7a7c6aca721e240ac5d7dcea69c1406ad49310bf9f54ea29fbf08ad2988fbcfc8acfb55a716db7b88ea8dd529aad3f7381d8e4c3c3549e9cbe3313759970a9a13ab02e975696bf3)))
(br 99
(br 218
(br 136
(pk 8 28 0xa64107b6e6123c3e865d259a729ecc9bfe32eeec4929793429ff727bc366532a34df9528f4c2ec5e2a331616799bb34532256bdc08b5ad00e6e879347c1f4d4b039e596c66bae23dc4be6eb330a6a7edbc38b14ea7a6c1e62ff31c448f3e8bd5c25b4fee333dc7f374fa6383c8f1117edf9ef64261114c9e6ea6c1564fbb615b0042e0e2d972bbfd8a1db615bb22dddb9491ece21811ad9e573090cc2cb5abab332d9e5b1257496439a29ed80693b2055344fffc583e054057fe296ea64b2e84e6b5b08ed84f4e7f95d464300e1bf71188a64d371e317d21d8426614d38d59fe021e4d315726cbc0f9309b1b5184962f2ba3f69c3e9a0229cf40eb9430eccf6accb578b1ed962c5bae5d3feb)
(pk 8 20 0x12edb69d3403065f59115d50d3e6736f0d72e36d6e44baca31cf667fa0c8a22cc07d66d8c4627a3391669f986e8815745253f58927845becd84beb3ee453092d65fe111f19ec59757ad566bba0e6c9a43663dd857ad5198f88d64c5348bfc8f3b01596672915b66b26f97c9b0265b1c66449247b543c6207b1c0aa72a8f17a71c54e4409dd87c015fb205c22a721fe9ca79540f0a3167069060fb129b914c7b87811983c1d5bc62820347c5b17bfeee3dd4c56a2b4feef19116d35aa07f57f9542d8fc3bac75c3b08d0850128eab9e4c2607fbb311975ceca1f62bd15b25c5e4b30a0c0ffd4d31c8fb5))
(br 204
(pk 9 27 0x1727ec543229fb06b2e714a5f0f2e5fe964d83c097229d64beea6f14ee253c8229e28d6625569d5e4c86971fa037334024db09109e56790641d78cc3c8ab77fba80b280c4564ae7a308c24412318eca7104c4632607b7d5ecf4365cf8af313d29a6da21f052915cc4a74d9c43c1f57f593e05bd149be29815969d5e41265686f2653c895475e9899c7a0a44eb1787d2c2205261362c3ee333dc29848f25d36d413c7af50c53c9c6b2ab4cb0d64639a53997678a7f522e4f16e619b0dfcf850f86126b257051866d54759a44615943e70785e7a67ccf53fa4567d74ff25dd4cc630d5e0f688ec0637d0ec25dff53fb51853515fe9619d191748b62ea8d4d8294bacaf2f67caf0f1c49ab4a663d518895edf34464bbfe29fd09abfc637d84578fd9f721)
(pk 8 24 0x893fb6c797496f31ada747e0aabc9bd6052f049737ec18a76d8bda77f87c440ccbcab22fae51ae72625c441f264e65391f360885506861e5799e14296cb4e6ddd5a7576ad1d9107dbe5f147f164de30f574051f07c449ed8143cc794c5e05572fa6dfadb61f715d641e4b96b7e91e63a6bced447e4cdf2bca64b75f73ab388f054a71a2b9784fcd646f8df4b3df3dd5e6869a147370ad384d4caf86fd2bbaacbcc8f3b15b5e577ee43b7cff035927c9be637c4d0cb599fabf6d455b4b783422ce872dca4e3b6438354942f576121)))
(br 102
(pk 0 0 0x0)
(br 204
(br 85
(pk 9 30 0xcca62f0f4d5cc976ecaa4b1d88826971648b261e5723c59025e629a4d53caafd6ddea29cf33cf41bab998e890bc3dd4069b86ca12d4954cd362f4533ff47733b2b761d431db080966672092c3a3362d3a34675eff0dd36cf87de6276a31e30a9e7c528d3b38a4787c1eff26cbd655e290e897ea1f01a6d64e1376a4bcca455e4ce127fd4df57da89b66eb57a5807abda85ea67a424db4eb21481111d933ccee3d437e9853a67070b5978cd2ebd4fc968a33861f237e3309af07c08cd0d85647d5a8ad39165568c8253d6406b90dc925b9f53f57932bc9613ad5962caf14fa733eb1f4df8d025a7070ecad4febd9c1f753af5984ad9a23b0bdd7d53f3bfdd9d5fe4b221d924c59f5a72b8e8d758ce25a269c1d5eb203e59d59cf1d6eadca3e8efc76d1865e3b197e95475627dcb0bf71c63721b96f9e7ea1f94eaf3130916e5d14765d1beb72a92dfa7258fad1ad1be12174ed641c664b7e94d4f15a05e33169c8a9f7)
(pk 8 26 0x468a1261ec52dd67ce5d84076f8baea0f9854b765ec680ead2e98424ce13d10999ca11eb9e7e284bbd7ee3bf738cfdcf7095923d5e134523d0d37fc3a1fb506ffb9300a859f3ddd4ecf75d0ed1edda1dcc70b44d13b8f5e377456ce17df701a740aa4e1cf96e63aee861dcf5aeb67dfa3f284b70565aee25b3c3af181aca64a795eba86cf869d899c0e5745bdfecbaf0e715d48665ff8139f752903cd2ca999e8f36ecff5915fe5e599b33e7d610c62f1d806a6cb39eb403c79ee8b26a2ff9f48d75d90bfa9321))
(pk 8 24 0x142a3abc3980c15ddd38bd2568c0bfe4cd9f702dab1e05613fc56f75a722523c3f5eae30b4ebe0382cd8cbeb3d0a74387c063d63d64ae0ff12bafdc61546718b64b4da191ed5530eeba3ffdc776b68665d14ae3d5eacb4fb665846b2d6c9b4edbcaee5d6aeb0f94e695e6b6ff9af51829353994cdbfb9b765d69b7526c0cbb89cc0cdb5336f5b7569d647c4d8a96f479349622c228f3444b3ee4b7f38b60ed4d84535a51d5d828bdfe4d69dd639d79a22996f1e050314d37a9321)))))))
(br 159
(br 107
(pk 9 29 0x35c1bf6a97125b676f8a183a33eb65ba31b42d362371ccf6b966d91ddd03d92c9af0cc202cfaf452d5674e1a69bf13bfc5e5fb51bd252ff5c476d81a2aecb6c6f510550fd140d55c1207521d9ae27f7d8e9e3e52086c63329e9f5a1b569c3729013292e229f89e5843b65f0f55c4587a42d5b20e8481d4e0e6f658f292fb393f578eeae5bb6a5aaad94517cb9737c525f81c154969d9fee1e3d5eb948bcaed3ab4a25afb80b543c495f29c4e211bc821d9121a2ca5d88d6ecc6fcd6c44ee339e7bb49e24ee3847c717f6fc980aeb8ee623d8a67d78a76e3e5892df15f65972cc941301b21e2f08421f7d3876af72288a415d730a1f94f34c7f139ae457a5fb56c8deff17996b5626fa7499672827ae3a1889d9cf4632c87e7c7f88b26c59f04315fcae09bfb4f6469bff2afccb0763cf7f23f97fb616bf2f1c279628a9e3b8bc9f5a8c68a1f9a1dbc81ee40766bfc05ee4bb3250a247f31fdaa1e5ab6c7769c3e0f01066ea2b99304aad5a232bbc86ff704cdf727986ff189781e7e2d6746855ac4ad9d5206ba70ec5f0c53b65f997fe756d910765389ec7839364a15c371b17b6de397f9f01d1f888de570488d5befaf770f5775cab41ef28f)
(br 91
(br 90
(pk 9 32 0x13ead0bba9d7f89297568b62341875368ab98f50e86af6a9d7dc52bec374e8974972e5157ab4062d8930d061d2dd26d1bf8726c0eec1d6ec3fd8bc6b23d6484293d41e8757aadaa473761083e353ba22ee4cb17775de69acb2893b9f08eab028a26613163256e8a76cb71d5937368abc0e0f2e6372267cd7bba0c1e8a2e6f8abc46ad432103cdbdcad8b5dda3c07b2d7d8adb54efdafa10c35e3a47ee38db26fdd92bd7755ef327f34b749769e2860f23cd08ef916bd5e32965be21ba2821d78d4391be55e193af0cc235c4ca2ad64aeecb292dd1bee2d588e81daa6843c9fe89968f538bb88fdd345b0e84d842fd4985dd688ee9b16e347a071b7cdc84f707484ad89e239a6b6fc91f56cf89efc56daa5f125f596eea35b8e62cb70dc6203947b2cb24934196ed57b83caea45f2301fcde1c1bd79968f16ee486ea0f3094556c56c8f39)
(pk 9 29 0xcfbdcbb99f86c91d6ee44eaa4211d0848b9b177c7d767ba1dafa24dbdebc9b038c61d64bba91371ba20dee397cfa1b832f718eec72afcb13796bb8a25f89c39d53ff70f27410cd80eee1d1c90fa2a131e63cc7ddc2a2ea342320cacd438e1d2fd9653b61380bfcbe556abccf7af1466936c25792967ba8323caf26d49f4f721f71b4d72e57eb8eeaa32544139bd6cff33704db7ddc29aef725a2a682a755c9b71459fecb53ccb7b98436bb91e234ea0ee65b8ae7a7fb2d64c2f355e7c4e1d09f99cf2fab9755a0ce3d7377ee3d78c53b09ae9b38d5d345bb0c45b5c470e1867e4e0a28b5dc424790e1d92af3089ebb11671af4aeab2855a3d28f965622cebb3e1f050f2f857d70752e73713aab2a6dee5f3091e0f9297e14add46b76f18e57365438c6719df8efd65ae6497e188cd0e591a8607b1d101e26c6748adb4d7579078990fddaebf2292db6eaca3a112ca93123d5e9718442265114eddee3c0f0ef76d409ebf74827dfa6525138857714bdf1e7756e22d090fb60fea6350e62cfd5abcbbe591e83b9))
(br 83
(pk 8 31 0xaad6c3bf2121f5cff6bb240bd853f324997e0f67b5c96029aa21ff3eb541e9ccb3b62d095c9232418e524b4ea72c9bcbab4767d1448d2563ceb0e27196a41b3f988c72d4549e29e3b89df47637c3a55455aa0c250761c034700879971a28874fa93ae310759249549951601db0b756c7632d5524828721bb84617e5a1a0cbf070dd904841ec4fa07af092428f0760d918b67d6ed06c4f423cb539335cca476a3b35d846ba9c3e3b0243588a33461af35ffc62af0f63c53a611c18a7413427a7efdb7e9281b30b1ed3d710abd251eaa864ebab8aebbed8ae0e656baf8aa923910d03cf5e3c38c43969eb669aaafd8e29c52abdd)
(br 113
(pk 2 1 0xf2c7)
(br 187
(br 67
(pk 8 22 0x156e35a71da9077c8a592318b623172f21b6bacf8b684c77d14984d61b8f17963d87293c5c9dc3fb877942131c24ab667d6a21f16034189dee41dc8a7d778c511dbdc43943a64f8e042f1fc599cd0fee6bb1da128af72cf1773770bd9f079c6dc58124dcdde3ad572efc526583de51f8247ab527ef23b3efb8c2e3f161ddc876bb17ef3130790fee04a0937a75dd64f33181e0426d7f207944aaa74c43a888c512f59113dc3d17629b90bc9cca3b9084c249be421079450e7a7922908e8aff74b8f73b884441e57038f04f2bfc42684c71489efef3144423665439dc5204ca5dd44b60f00796f1d1a29d083cd3dcb4c8ffdf5cd70781ea2218623c42f70490f73e402211d21c06b97bb427a8b)
(pk 8 27 0x59455dc976b93459d7bba6c4e212f149dbfc1e0a53b54fe1466aa5ea8a7f94ed1063dcc3ab4762310a9613a8d7bba842499a11e6f17ae96f2088b4c1e4d365ad8f0221c512aa935cbc52422f6ef14510691f964dfb5ec9fe771b1e8aaa4f83137960941887762921d2ed7d3876ae07817c3bce5ac9954e8321c249812423b04364270efa0df5c22d73092e5757bfc7a3b3e9388bddfb8c71089d958f23c122ad91d3762ee7f46ffa94e63a6b4e31885e72d6517621a7b8dc5933f88477d5972d4829f0f9652fa6ec1ef27a8308cc23a26f93abe94a0ccbdd83cddfbc69ee6388d53770a3dcc2a50e37b5))
(pk 8 23 0x1f07b4cbeb9aaa7ebd3ea6dad96d87629d09b6f7452732412414d8bc510fbb964aaddbbf3cc18a7ba4783664abc1ecf1d9afe506ddbba094db1c0f67bc9af06bba1ee4f7111784f2fb4217cd83d0c9be463d791e2686dee7ab56842786e5f4dd92fbdb07e3d0ca701a7e8d5786e6d8491e5f5cbc838073b7bc183b4686e0cb1fba00792b4c97772fd923c5e0f31da72bee40f599b03c243b830883d67ba07e7d48678d8bc8431c8d9eaf796a9310eaec062716d276ccb82377f701ee59f4189a2f2fd8f57e516d0e130eb758e5729d1fb6ddd1fca39dddd9b78eaf32e29fdd7daada0da77d09d0626c23eda91e82b706cc286b57b8777767d7283e6e5688892126108811d))))))
(br 167
(br 145
(br 136
(pk 8 27 0xd751dd57a8906a52f23b43bad78e51881ac9368213e98a3e59a23d95fca3813375a3c9dc470e93ebd44b4c27bff9c1e0e6ef2f5cf9e28669c455e7a08b7318a7e24d18fa8e78a4707c4e0b7963b22ce36223812657056f9d54b3514715b9368e55c33ceb808c7f73e010daade41407eae727d7a1f4483d64fefd6ba195c96cc5229e552194ebf784d6e0a5f1b7575f9de04ad11c25f7a7e3e865097c820a8472597d1675663b628921c52b765839e402c6c8ae1e2b59a24776575b3cbf0f83f9fdc0307d143794befaa7ea3898c7c64d6f9c67f995d54a58cc8e46d69e55a19f98662f181edf1fc8e654bf7b5)
(pk 9 29 0x484bae3213d06c45b079ddb709df5ce1d2f8c7fc0d778dfb273cd0cb63720f0156213cbe10dfdf1fbc3a5cf3b309cad83e66ff6aa7eea0943f4497e57525c899be130f4d4d839d41e8f3dc3ba681d9a188af766ff41954be9b590f09f3fc8319a33f707877190f89c29d42733e1c56c8ee5d5a03189196b0348f291be52cf4d1f7e81fdecfad67443408fdc8e2872c8f0081dcb3ead3df9c9a4c8b3a2b653d627e290b8cb2c67ce9b0139fac26b70291b3e139d77e5013fbd94ef4e68765fb8744e11cea640f87e7b850115c24e70d8275582a09058687e5d25b6f09cb750fb96acd3a67bf41190fe3f7204ae7a8cb3883559055e34f99bfc085b712951a641216d6fd34fe29ea11d966aba1dd5933abc6831d8b6528fd3a77e876ec4cb4189bf5d4145d13c4e0e3bd1f89cbed0fb9880f05c360759ef3e82b9bc317d8efd4ef031d8e31a23b536f5cc0f94623bf192254ff709e2747e1dab26cb565d089c3bcd47f51c145ae5b313d6f04f658bfceb39f3be0c59aa849f903665c39b56f6b6668fc1a8ced45ab357452d56fc9dca65a8486c4ab03ae55a928279c9b3133028fd7))
(br 121
(br 83
(pk 7 26 0xe7dfe4e4d492d5b3f1f48c971f42e661f09f5d89fbf6993496ba07014985b212fbfc9733189383fae6f8973b10e4c32078a29332eedf83b87af08ec28d1851b1f92cae3b54260453d484d3993405f127c472597e8cbadddcfabdae1f59ab6fc19ef188f5fa2718cdfe733d34c2d75709aa8ab2510fd8bbc0d7395c3c8f)
(br 107
(pk 6 17 0x10f10d4118caf5d23c8def3195081eee8cb8dcf99f928ebdf1c4ffde4a31d3cd3de41a132874207885be67c3e9a66413106acb138a45270ef685c28d21f7774633aae91ecf57)
(br 142
(pk 6 21 0x236c9993e5f579544e8a41ef75ae66106a5b8cdae0f0b6ea04372b42402a49beb5726d146b26d85a2df83679250c8038d035630e0ed5cfa62b7e2b954579fbc9df81c19438b6a1)
(pk 9 27 0x5c8c124cbaf715e1262cfe6ea4f41b42c6403096bb4f69a4aa4f6856ef2cf20d7446ee90e76fa04878a7d462aa2d842025563c1534cdaeb3557a0c3e0f5216e4da68305d252eb3dcd5eeea3b16c1eefc1927e2a3534d3dd74364df914e0c5554a667b81566cf985349757f74c7b11f7422aaf86623217758f2769eae13549fcfdfb66ea4f69ef7217933ebad708cc61c4379ab6fc1e0d43726fa882aa77e2d833967b84ffbbaeeb28998844dc954a3f493c36d097d5dcdc4c7dd3c8755658ec5b67ec906570715a1e1db2c1eeec95e3cf1684f71f2a8fec634625d097c4311f267b90e47131d84d8f535cd75d2f91b64ad83ade750b8bb34f22651413a944b701741279f3a98c5296234cfb127aa052921ac221c9ac83ebc78f5cccee9305c511362cfabc0f092a52f10689c8204658ec0df732f3ec650e450bbac4e31092e8cfc69315acbf726d14b7028686ffb9ac273457d719f68b16111a4c4700b0952b1978e0ffb81aeb2ab6fcfe4dc94baa42dd4fdcb80fb9c4b733dc732588c3e9a3baf21ef))))
(br 175
(pk 9 32 0x35d364d90abbc8177d01de476022ec5da923c7d3caada8aef7d3cf769ad4f4d3c4723da69b2ec396a7d6ef2c570386d96d3d6a8203a0c7b90a090e7ad6c0726d09ada1d8907a78cd968f1ee0e23d55d64e66651521aeaea6d4cb15f84e56e18c8baa506f2ae9f993ee35d56d4a69b3e89b6ecbe6a0db2a192dae3e8e4f5aaf7752905cf85569adc86fc7a3a03ae89c68257c5bb5cc868e46b20a6534f7cacf431085d9fbca0cdf67a65f1652dc864963fb5774739614e7b29be07d110ea2a95aa0850595aaf8989361eb5051b047cbea6a98ccfe9e2941a3c5534d44af759989b765a9be3f84a1e4bf721f916a146f4d94c8695c1765f3523c6369e579fa3ef725a659ba43a121c08fe20d748f10e84f4d767c1e55146d4f3a7999528f4ad33832698d94ea4daa023bde21bf5aa2eccc42069df96aaebecd3d6c5d4341dd9b9f429935a9f79a9a12d41f21208c6d555ef0ab6a21288ab5666d5010f1d5efa12e997aeee9a63aef3d03ca2471f43aef20badddcf994a486bba3d0786de46311c1cf28fe7)
(br 65
(pk 5 19 0xbb9f10f128688d0e02318ecdf7090e51cb0555e579eb5f3ed378e4ef35048eb19)
(br 107
(pk 5 15 0xb5d753caa2eb10255c631381c7a3b8f70655c8427de7be85a783c8f)
(pk 9 37 0x27887293d0eb7f70e8535b6a10b092e1e4761c1e4b81d1e10d2106949f123b828028f9280df10fbac465d32d54a4be35bdd5e8bb2b827bc26e8666d08c8879b0648f2886a043eea497e6e0565ce80e1dd6c797b9f55fae0aef830ee5579265a8ab37cd4055d14cdbddae77d7b2c7ad3f3e2255f9f3bfcb4f41274cfa1acb78ed3ddf8210420f655babb1e537352fc77059b3092e514d33086c3da9df8af9f21c991e410a857064aa42096598421479ee1ab281c4350e0250825cd40ecb3ca3cafb515f2eb92e260a3b90719237e03d5d54a2d6c1a8ee0a3d69e77ecb134ee843dd6a6687e19838b7f75aebb282a1d5c3aa44d9677ecff081e86a1eae84d44b55098cbdcae9d28b5404367b9e8ee1f0e0ad3c42249e12ef34442aa5ac387d21612d5985d13c1ea209c84bac78edb70d4219d174982a93762e9e84fee610e398cb7749e515f6d3f2c21abb063bc853a271eb558f45258867d1ac192137da78a51d9423d18d8693e7ec59a7f815a9143a7f4d59a8376a30918c6097916fa7b5404987d5b89bfa4e5767ba82a1f8f7855e0a335761c03ef9f0a575962113d081ee59f41e23984124b86a9d77a0c771962e9e0a2147b1))))))
(br 175
(br 107
(br 130
(pk 8 23 0x1b6265b6a24b434d2e9b6ce97650d98bdc3e57074e33ea89b7bb1f4de2fae98faf37e33ff8d713cdf97d1a5faac365d2106dae26458ded369c3cfeef09271b6c27cbd72f88c8262af3dc3cbf09834492108de87c0d5b641316df81abdf335d746bcfc6f698a7bc99bd1c7b6caa29cc35d441f4703c6c4ef26d91cf7e2317e340ffd35c6f5e95fcce318c07fbc365084cf346d93ff0929a76ff5d25aa9a1658cd0c9cfa28c92fae238909cec11adc74bf3421e25e7e25da1dd846c70edaeaf513d)
(br 116
(pk 7 22 0x47e62262e64ee46b684bf258d751795d1754e1f172a7e2118edaef8af4921e09dc99d2e11ff11aa405cbbe21f86d7bb92c3ee12bb8fcfa570790d685d6bed955a864bcfc65cfc9622db72e270712cf4f8b6cc4273b430fa3f2097c9233932ebac1e422e9be9ff7433b42bbbb)
(pk 9 33 0x5dc6f046e4b731f5b07ee4362e3bc9c622d9c0767cced386a1d266f452c5961eff03f6fd9e5ccd26ca6de9717d548f2e92c22b9fd35c84cc9a3b0345d02326662f8a93bd2e650faf4cc44feebadb760ffad87c1d8e6b6ef6df812ac55d75314214da6a1d75ebca66e4b9792ee797e20951b5ca45f79baaf46a49c79f17e188d9a63fa012380e67fbf5477cd6ec3eb994cbf7c5948467fbc3d4418ecb09e4fbcc4e9963dbbd711bae04df6526d39750d9e414d33e45fa47954cfba6792de50caaca66074c809fb96d7eb00e5c81c4dfc52c5bcd56eeecf0af77d71fd7e1ddf61303a195fac7fd525c3e8df071dbf98b1d546e44d7f8fc7f5f95b56c6bbaa192546fb75b3d8e298ec3bd767138df288895cb594e4b569ae757f014d2dd27d7a224b4b9df9e13ca26e5ff1337be44931f957e14e770c8452bbbcfeed9a12fb10a84b718b3b36c745156886e5bb0872cce1b315587c1e8d04f5d3d)))
(br 99
(br 121
(pk 9 30 0xcdd1adb1f5b27ae62579b5781a1e318d763a8905a708229cf939a2883da7f888d0f91e57314deb92ef899f9a415dccd7ccfb55a17fb7dae1f63d16f02c23213c4e54a414d01931363f6b95ca2d101b6ff3e2fb39f7e068e665cc8d5cffe93692907ba23407c6e5924cb51110199c981099ab1a51eb03dae47ea2d0bba02171444911a524c44c4cc1f4f1cb23c3ccbfd0d83fd618e4d475c514118ca51478d6b60377427af4cc159f1ada775bf5364701d730199a6c6b32c3dd64bae8427a67d2c4b1ac060943bad00a95eb4401d74bbba5f7c55ec3477408eccef8aee434171acaa412a55e99bc9312c8e75f33a83fac31cf6693f75cfc1818e691089378b32d4415d66741bf4cbaf4359eb5c04c583b6736e3af506bb899f74d35326705d24a76cd34c96b10484bba89aec4027a797fbf5aeaf5d36d9f13490ec4e5f4da35d623aee3e0449bef7426a48fc837f862a5be8bb4fcad3b7c66cebdd688fa170fa77a10ff7)
(br 225
(pk 8 26 0x17c1f6988e1e1d67c519aff1ebba6667c276bfb9effa0f5d0bbee29cf52c86238ed359e4b61ac70d70f1b6b65720b2b3c960d83fae0ab4c76570399aebba992fa6cd8d1d7774dda881096bbe65dccc141fd71ebad341918d1a6f82fb70499aa23d7f83564f27c07666b9ac7fee828c6ad0194eeb7bed867b622d729c6b67a3463297757a27c7c36f736d7c04156899d2e15194fb651a3213c7a4b9af360eff8feaeca07339a4d5d071c2a0dfdc9b7a4d0229c6c9beb0f664468eedc43edddc4cfbbf404a2cf87803ee3b47e3e4226d8faa1770f01832e8f51e293dd5d8af0caaf165d6dc8b1bf5df103e649633cd2bc969a42bd798571b20af122c3aca4b4d6643ff77421db2accd1e2bd444297b5)
(br 173
(pk 7 30 0x315aa195dfaee91eaf2e9ee3e5398eb98796b1a35a6dd4fa2bddda6135d6dc8fd761acacf67c96d54d0459316caeeaee94efd43d7db09a5cd7f31fc159808cedd94e63b3cae6be896bb7e41335788e5d07a181abd6aa69ad817934226bbed8ce0a558a59c049b55359f322ef59ae9b9f36e72a20e3b42685474f)
(pk 9 25 0x3dcdd93774cd365a87cfe9b130a3dc291c36ff20b3d34261b2981258f43d13c024e13d3c0a4683904aad3c6b6792d35e49779c1b547f1313a65776aed8025d26ff330991df121fdcd7670ff99f7d118f950c039e0287954459e313d2898ed72168878c4a51ac977fb3ddd791e98e66f36bb4ff402532ba183dfe276981f0663ddc775398299b4f656792e5e20f3607a199da24bbfddd6512574836a519419eeba9602808f58faa18e5525bdc05a76bbcc9f35b3f94c04aa4c215b9aece5d4644a20a9c7a0aeeb43b77335c4239babc1f3356ba893352392433cd26d5cf9a6333d338ffdb29c0e0357999086c3d86ab0f8ce34db0221818d63313638796a41a5fba1ee88c709e5ea85521f307523b61b82a65f3740556fd5e9886df10fa1a36ee07e9e2b476ca42dbcf974c620c158699feab5a29908e17438844595b72594418da3fa8fc3aca52d7cf98ecb6a809b7db266a4c8feb))))
(br 91
(br 130
(pk 8 26 0x1e4fe35a34ae3925de607d163a93f31bb5236620314497f19c6d14323f5cf32243af3cb5d986b1156be22625e366839860575df1117babc3e6626dd88d3242117aeba10d2b9fa9b62af3442eb81a2d6fe3aebcc9b8bf21d236b4727bafcd7227ea8844cd1e17f4498797ad135f3e87946bcd270eb34538d9c6d111d74b0844bcd2e9fc4e27feee9fa1bfd2e92ebd09d896b7c4fd53b2b85987319b2e0febf6614cb3225e3466960ed9fb9362443abaf4fc13d34c506dd99934cd4ef767c29d9cd97af0827875ed137646651d397f3ae7b897eaa22fc554b2b477341e51227a20998149bfc969a4d2fc43e63ccd3d3cf3e109384efd2586e44cd269eb3e4429d2e2265dfaf7d7db)
(br 142
(pk 1 0 0x1)
(br 145
(pk 8 19 0x219e4227927eaf898ab8e13cfca73e23bdd360536413326d525d86b8607e3c8d1f3adf6be67dae070b8a40cdb5c9451a26020f5e81d0c1724bc9d8a11d8a31a4916de6ad8eb6d954965262ae380ff9b6f713012e83c4406124997d89fdd3450ed80a95cc21ff00b108dce846d8ec53ee4cf9bd750ec6b4682ef287073c9e4a76d9619d5b6f20f654301ffe6e24a344ed71d)
(pk 9 31 0x35defdd0a408ee81e350e493ddd75bd73314ae75462f70ebf554b95706c8e310b8f7b983173af9f0f09c3e66d6c92873f9895414d6caa0b470da5ccff982fa912fd446d5b9797eb76390ea88f7d741c33449b07fdf5ccd7a9920b6e5f80f5b283b0ed1286eac27b6f1ac98a72d5e27d725d7a5fbfc7bebf59d66427f883f067b85c8dca31815fa4732f3e7ea0ae99f33e37697290395c4eee93e558d237288c3e661de9eff236e4266b33e52b5d36ba8301439a7bb5d364ba58bacf9a299078e5fa492881c6c630f80a1b553497195750e473d39b94b4235b5b14fba1f6c4d25f3e5ba7d2b99f3b0fbaca20f2fae63587ef9a692eca4593544779f86468983937bb32cc8b628812583a65f225e1ed90e6cddcd407e7df44eca07cb21d5cbfea21fa95be51aab675dd9d7e2f180c8d9f9b7fe4b12e3b5d32f45d6ca07f706bdb6557b84c4ea172321))))
(br 165
(pk 6 23 0x10c6b27da788842975acd387cccb97dd60f4875cd7d12587a87273db132187b5410af1cbbbadc28b1520ab9)
(br 153
(pk 5 15 0x3d1ff7016deb816f275726f96dc0e396ec3acb73713)
(pk 9 31 0x116dd9bb9fb29bb5c9bc0f238c66ec0af4d6dee7a23545e2cccfe5235b3df10da5c27a78639ead49c9af71db2da78c6026874c3a2787354d1b90d8089c97059b174cffc289ae63cd439ae7a31bacf890977d5418a8d2e2fc0edb4f5c9a15d1563bd70f087766841ec38baa486eecd0ddda784f038ba4ed3015c8c66c216ef6fdc7e878157455db0d92c634d7f8c729cf4031c7e74283b510d01e77e446dda0d36d3ce55c8318fb655da89c36d3d77439559602390e886829341c64288092cba836ba69f51a49493c36ae6dcdf96c46f71d82a5d09d89e60c062adf607688fa8f2484f6dcf43de6e7b8fa42238fb7372e510186edb927426d83ea2be68463ae3d01b0e6bb1daa1e26ff4ca613c040f5543e59eebba7317c550f7f8ae368369c969a188c6236518bfb1cf47d5db520c46d7431d36cfef2ab0f8cc3c3a1b288c96252739b008043c98a61b4d8b6026603c1f58fa3e9ee9e2886b22cad525a69346cb5f72ea3407eb1474422f3fe1092dd68d6ab6e9acf5f177db4d0da356aff75c3099169b11bc8cba886cb66d8169e834107a8343652fbad1a1b23d5c3a0f689749cda7a6d6a72b7))))))
(br 187
(br 165
(br 152
(pk 7 22 0xa134f1127bfbf5340a41ff7519e19cddf4f1ce3c205d5c2dd3afea40ee5319569a517b9c4524da6be18d0c9c5f2f49c9a3be613297fbc7389fd946c671381211491b3a672b82e4fdbe0963ee429ffea8c84ff0af30284af47a4b2e6686df12b9f131936d4212737169b0c7f90b440972bfde089fee41206bdc3a2769f0e29e7)
(br 136
(pk 9 33 0x3b3452715789905d4635cc1fde26f7e510d11f9b83bc22bc8e25e186e29b7779497cbf13bb82429cf4d2f55a4b93acd48d3194209b92ee8bee23674ef8fcb5bdcc594c13b47bdcdc2e77e139e8fab7e6a343065b75f61b84e67a3445d7bd08c92e0a46c766fa1a8c832bb9dfceb66e5f06afbcb45d97725d0d27475c2ca2b8487160401459c5495db73eaf5fe4b96b29eab8d1de9d0186b27539e415cc633bc4e415cd3a765cf084e462f96c53c74027a14e8bfcdf2b8edc2ab69d0eae67dca77c5d93f011ea1a01090f5fc9fbbcfa52ca71c321853979e433df2b73f55a7f3880c6b0dcae0970babdd0f4f3f53409c0aac831b967f1f424b757309c057db2c19110dfb8d6285ef7716c461d8c7de3bf7170c01344049c1e9ae5fbc5b28412230b804f74bb1e3195d0ddfd4ca15c74e97e353566aab520b8b62322f7ae67f234d638e1adc438d77babdc7a435088e9fda9fef732bde190faf9006d1cb752df4f67)
(pk 8 32 0x3dc0533c54a0650a6ee7fd775a83d1445aeea5a277975770dfb9325bf47a864fc8213d0fcaf3a5f7388366af1de62b88b8d5d9a4320b9f54bdc790c733cf4f143a708b9a96f71fd7e4f8ff6a22238965daf106e5a20f1346c9a8809ee3aa27034977387595e4baaf5aaf4ae65c7afd433186f80dbba5bca94829b38c4eaf798d81e436b6a28d41e88e2ae1d6525dfe8bb21a091e81)))
(br 145
(pk 5 16 0xd74b0fa6b2c239301143e482875eb450ccc367f51)
(br 81
(pk 8 30 0x330f6bc6169e4366a7651119e9c68ad5a67a22d3bbf25cdebec5283573942f74e9be29cf59e1e9d8063a22d8421661eeeceba7d71afa2ba6bf995e53339a5a96a193bf69da1512d78429d9ffc14d4ed318e193d654d984a2d3810127a4e14574d38861f8bb5e2889ed3745f65c5fd10061ec7651118e97298353330a91ee0323cc2bed3dc82db455a8fdbb1d84f3a7a1ee324fd74d74bb4f14ecee17b945feb90b821fb462d7b4f7e827d75d0899879e8c7615c9447d0350fc4e9ad32bc1ef70346320adcd75d110f8a75178eefb5377a77994a6dff0e2f8ba1163ea75234e6f1099cc79d1441a77e7b80e89a74b84e1a93e1b30875a6ebfc174393)
(br 161
(pk 8 27 0x184af86eaf783034675f8a7ab877a6514d11e8a0468406fd0d5719c1a0d5cdcef5397e54aca8fc847ba37bc3b7bbeb5467861edb87f6383d0ca15f62133b9b848f227f76518d74190c6afd39de0e367d70bb4e33cfc03435cdda7b2a3fdd8d72fc1e0bfbb4e8ff843be7174d1ddaf5722703f4e2268810f984970350e1c8d67a688cc231d989e746ee658cc382443ae239bbaf13ea725bf1e33afc8721db79d16fe258f493c9d87e59b807c3eed52843570f1192d060970b9caa5fb4c1a11b856e3385c0df81565c339dd381e33af32476c718e670cf5e5d10b6f3b3467e45721c3b771f89d66d73fa65faea4b2846f2b90c8534ba4e228798ed4af3307b6e1f11018090f5c29cde87110fa1f8a1d1013b7795f7a511d)
(pk 8 41 0x15d7442b939c6ed7eab5241346e49b54cc5334f7fd69e38bf9974304371512aa6d32be7b9d41f77fb91601e8afab4533204640ceec09861975f639ef5e3ddbb5f78b77a1abc8b31f4e7b91d735c44a3e618faecc0bfd3a9379efa2ff3bf26d3daa1e6de11faeae5d32e29c7bfc353dcea7eb8ba8b635bc5a7471ab3199b57ab9efa2ef050286a7577e15fdd4e2271917ae0fa8bcccc3cafca22c985f5123845eb99a2c18c64135c5fdabbda7b2c33aa5b55359c0499dee1e1721b5594963a6b8b7f7454eb55a78124c824b8735cae7f43611ee2119b93e13f5c8f4383529c86ae4c2ca043627)))))
(br 158
(pk 8 24 0xd38b95529e1cb9cf1d554a6f137d6a06849b933cd8a4741d29613a925df8b95e3ae04d3afc554499d6a6f97e825cb8482b50b8aa37a24825faf14d95abd14ae4ffead3c9c395ab95ec947165cefcf92544ab9d492440acdddf301d789ee672629b2e13663b42329d4315d7cbc428ee03eb8ab3407263bbf43adc744bcdded7bc4fa86576b7d42611bc4b72baf40b7a4bf7fc9bcf8b927aa0f8100e676ceaaca896b66f9e6aebf0731bf7a51c894e823fc417b91ef013bff59f6a97e891dc174eee17a2fbd3f0bca240e4b949ea486dc8756a4cdf494cb95d9fe7)
(pk 9 26 0x65abb1ee482eb0e9dd09118972395e14fef2d3c44020d9139714ae7a75f397e23c7bfe015f0f74c39ee54eeb69c987a4277513eebb9eecb2bff5154e7bf387441892a9ef363def5ce7f2ade2558de0db3d719e1a339d35c7c4b07eb1ea373fb81d86954b5af1ff3dd37949bf3699957cbf25c0a4cb99aba29de5ae4d22ee99663d5d7a7eae8ae44210a15c87bc2b7cc849711d1087dcead738bca6bdc15aa093bc093523d20892a5c671275c14992c04cf2211e6ce1f3579d633934d4d8094e32f5e6fbc8d9d4ba226be3d5c1b5797504265d16b57debba4b7984f5dd7bcef15be75a2ee88ef7260241d31d48eadc9a609a1faf4a6fd059d77a6d0c21afd6c122fd05dd1e8e8dbcae5244be7f0bf261422965d754326f5c04bd6b88f98ae0a6f274b9efd16addc6b94e023188e0926d3d0c6f37c7bcf9f0966de29af073bb92cc2d3d73f90e6977264d3188e15e6978f9fe9ee0a820afaf5fce3dcf95fdd2a87c8f337f98e5db5)))))))
(br 159
(br 111
(br 153
(pk 9 24 0xb3ced21b31c8be560b441e8a4c56cdb3ff28b6f1908521d33ed2bb458b98ef1b08ce0607ae754ca5a16b4e77f0c45eca37ea4f0786cefc1933b5fdc8a738cee79f936a8241969cb740629f18c7d2f70424ef78b83e277996965ae8ad504917d387c265a29d8e65f2c684c67f77397c129d32ed2117f3a8fe273f0c84e6806ca0dec2e79c999769cc7078bc8f45c5be40f7989abd36021d2e6cb45a426b2c7348daf45e47a6994025334a7a0cc5bcd3a0a8ad38262e132d1a6c917d3fb81ef7d56f9ae57c5fbe08f31f4b05843e30e9c3a522f18e3c90e50ea2564f62f078b61826c3062ac8813491c45e1cd86d3b955363d0944ae5676c616dbcd788bc4d040f978b4a242204982ada1087c5c21b26dd71686c5e1341f722e2965f74ef370ac8b0c1ef27f110d825362d1eb5db62f378c5ae60f130845ad75cc5670051ada4cc33402ba62eff69dafdf87)
(br 90
(br 116
(pk 7 18 0x13f092b7e173a465730980bff3f25a184cb5645fda308127e423fb3c5c8b9aec5ac87852c58d917098533ddc21c57082560c5ccf0e25b26e9ec5e03fe1bb1e422cffb6bc59300c253867e13292bb06ee08f5d88ead89625ddd56ff6888d0eaf04bae14c7e01ab65a6b9cdc9f53445ba423a8e5)
(pk 9 25 0x9aff07bccfe4795cc25100cea186d0e6e3adc86142f603612dc1eb28d0872944512d0e2c71083c04993257a4d29d2384296387a9458c98b02e7556d7204ab9268769db36fc87a21078c7b2f2b4e0fd2db8a00e53ab092cae75db34b6c4d24eb3f275442772698722f15e7046333f68aad875150e9d670430c06d17089ae75c2b0894423fe5f138ff64370424f17db338db22519f91faeeea475c84eb2c114aca2e421b305af771b6e44277e02d707cff6436bb88e11d17ca08c9772f28edb4d0130eb65caefd4989fae4988bab4e4b3084e2e87561fc987877f951e06ec116e1717d226b6d17260f1af776de523c425ba9911d17c826da3d0f8850c4725945c39572f7ce2fac80bfdb60758c8ad96ab0a11ae59dd4b74eb6973ce051b06ec932743c13db947a39e7e674e825696883d72e151d53c6633ae6107b04c5a751534b745af28783))
(br 81
(br 234
(pk 9 35 0x138b8747a5110a6db4aaf23bea777e1b2907b9c5e9ad700c287beb92dc774492db68602218bbddce1128bff4e5e879fee7da13a7ed701bdddf792f4d85e79a5d06ee73b2e10bbe2dbaa6c868bdcef725ca2d732fa41c5e5362c5c1129c53bca25e69a9bea53171786dcedad126739688ba5f4e7f9e77741025eee75cc841d3cf4e63a6b545ee7d2237ca88b717eb812cbb7c0b7cdd041083c4ddfbc403639b8e92d25bf20a6e2e691b296bc39d42634b9dbe919223d16a1847ccaa754ba0dae879a1328ead92342757b78a5bc0de7209450e63ddcc2d123d5e2d4db4e52f11d5c221798b4c2d2f88ac061da4f116ef0c1bf0bb0a726125cc12b5bdc7d8709ba2fb86f775e6e04adc927cd9245b813d54c5d8c86c3239c9db414ff413093aaad71f46e3cc5c3259a86a316e75265c8d6b8321bd91061d06015f62fa43ace7508938b954121b8de89098d92ccbb4e25ebc26047a2aedfacae7be1387078fbee0db38c7ca0190a693a097bad6dc71f4671b9b1362e6cdc254842f75dd641e9a4bc300d36af590791786049341f99a5449abc504dc713e77b)
(br 225
(pk 9 29 0x5f41738bca49d0bceaabb445ee13cc74dfac83508827cd4109d50aa938b78318e20a848f0d85bb8c263c389a373636ddd9721f4e26c7749b4036d228913a6de6295f2ce0967a82978ce822c3a704e1e687fbce3498ee274233771d58378897862109b09e74e873072bdc5b3aa94da84523ed278dc8714fbbb4e6111b351d635eebb8b6efcbbf391447f0e428f8b8bc43be16f153b6930ffea30b7949173acd32f64efde84cbbe0f3b4f145b59a98b2d6716da6d3a2b41948ffee553dd6e60f3a5c7bf3ea91e099974926e7eefbc978f78316cb4e717a89ce62c6c73ddf5c1d3cadf4917876f934a73080b48de4cbf1711c8b91b0f6c434b91e22213089c502cd8c3ee45ee6792b6b9247d871d62e86d7169851a492896b2d829e2e14741baa815b8ea5aa1b04b190c96415b40b364126eee26e346c8df76b827170d904be4e5de7445e35ee065dc351061c9d551cf17d2830eb39a401b088bcca62e9b34b283767ea0912ed3ce93577efb9c01c5cfebba1c0512111dd1a9d2f93b1979ae4ce0552b20f6dfb68f70a41552cd6693a121b6e3917d25df9ce72f266517b4a1d0deef1a890e5798fdf837b)
(pk 9 24 0x1a4743786f4db2260a05bb9a54e7bbdb4eebd4a75969d0cfe2d14ec2f2478be97032f15de2978aee1be0c5c492acd8d57bf371b2c8d2f6838c9772f11b1729234b48f6b86cdc7b9042d7298d3d8ee096dbbba8f71f9b8e26e841bbb697b4f387378d04a1f3b2a1da2ea47b483c8d436385f1f87426e9cdd8c81826e15ce08b49732fb96549ef0e12ec15acbc6c8b653dd5a773e909ba37dcdd1f97c15d4b76086ea4f02978b083c5af325e340e2e9bc781225c4c0637c4fbef72dc124901190240e1e2e43917d2f1a188e77fdc8baabd8f7dc75275c759acdb190d864ca2dc272f01bb5124da7432efb6d209978e83abb96fc5efa1b80353bab2b1c8d65e708bb48240c049abde64b4d430dda77396b7b41ce8da5dc286e6db29913c5c3629d7741aa9643d1b4131e9b0d4418739cf73a22d0fa4cb8759ca1)))
(br 45
(pk 8 22 0xbed0cb61bc5d1a72ec7168bc8fca22adc24efd760486409c163265d52e5cdc36bb87486b66fd4054b7078be350d6e826579cc6b8982bb64608f47dcbec4ccb177bf382d10944e126756388c3ace647e508f0947e63875721ba49325e7bf8c3604a761ce7f2df2348bf543bdcbe1d048be6c1d06f1ace6aa3f01af172e33e52fb6a84d9dc21ba1d6e6a8ebc8ce5b2cc3305ce374bb98ec14ea1c821235c5b9ccca6dff39309c381bdb5ba73855e57d9590eca47bc65e5dc8be516a199ddff7025e66b7ce1ba1b7bb5c967bf158b66aa3f01f8c67877977c8f230b)
(pk 8 25 0xfa1856e2f26c1dd28bb190775df4247db275bb8371b338cafbce237a8ae3f3a864ca49c1056fa71bac316fe30fb975487f221ca41201edb05ce4ceae5d8497ef8d23190a68fbf434b98431f5d5bd35e71a35f6d441e45dae4b96ed577d16eeb742ce578d38b25fa91fbbe210780daa8657388b4a215e331a0932addceead5ca52f8b97689f549e0918d0d16f24bbebb8d6b75e4870e2dc3267bec6390f174d33b976326f96ee71ba13293df57739efb68856b70648bf8d0da435f7ccfee24985a406413385b0c26dab247b9ca43b945e30dce52550562e0bd770b6198eb726d278f4368d60a3f0e85bcdccf0e2922f95ae6143f70b71689a6e9f184c1fca4786d35c2b92598463798f41faa19da4986ed760b9d0dee31eefdf790b)))))
(br 107
(br 153
(pk 9 26 0x57a68bcbe3d79b4c1ef212ebe0232fb87e2eff18c1fa71e74f9e3feb80f025734eb4dc2cf8dfebb288e427b0ee6d1d1fdfb4267d2110af9ce37e0aed898b96737c5623b4c3665dc213f26d2bb4c9720a6bcc5c615cf7ccf1d03ddfd39ec4b86b8a1b47842f3b679436d968e693c13c5c86971683c2dee53f2f8bd3415d727e361595f1701ca12e5646eb88588614791c1bf2790c38c98243aeff20a7459aedca1de2e7b96972041e1b263de2fa736a7e32a9f5c7430bfd9415265ca2ed2748904ae79d38f43665c5bb602a629a30e5af4cef27bafef8e5df8426dede10e79e57c6f014d36fd71d87d475e905b67f2667908088e79f727e46e4627a7ba2edb4d79ad634ccb95da7217b9045645f2c7abd13b39a7e029b824d4784dee5ad5173ae1e6d3fbd8ce72efd9)
(br 90
(br 136
(pk 8 24 0x137b8be4bb9dc80a18475d24ab77883adcc7e920691e53cc849eb6a24f8e5c9b7673dbb12512a4da0e6f1d240d23dbb29e2972597febb39b73ad21bd162e13acb122e3a12548d81e14f3a6209f9e54a96f0eebddc2d6c129eb72fd123b956efc49568e9ecdf18c868b7f3a16b7dab4a5a4f63a319becb45d4e4eab9f4cb1b124ad52479f42cd722eb7e19a8c62601ad2afdcd7aeca225bff6cd77f89945fccf56e0956db87771df8437fef6492b52cc3f09cee69c8e5156887fa78a928c498cb77e7fda9f7ef1687ea71b5dfacabf09b42dd5db6efb21a231d7b82dbb659ee535c1d14c69bbcbcf3058b194373f8adab76ead83acab74ce22ed95da779c5ccb6a1472b6e19bb295ddb7ee6d2add95f3dd56ee67ba5df9)
(br 145
(pk 8 27 0x269322914f9da2da8eea2379904fe4d378bc1bd53cb3995c41e029d261049cd692bbab04bf11c4794b745b3af9b4e25bce7ec78cfbf95db47763c235f87c7f27b659119bc9b0c2333ea8da4c6ff7218b76c8afc84c44ab9aad16da763ce24b79ae73cf70f3294888151074670e8476ca2899d31628aa51fece0fb9af116b3783adbf24c92728c423e73c26996516c8cca31963bb11f70926765f3726eec4c625e8fcd6e741e7523117ee658bf3c23fe593789e32c4f17bfc6fb9d7)
(pk 9 30 0xb61bcd6e2905df87735b9f859399f6e47fcfb4932e7a92d0c452f93f0b45ca55a4cae4b6969d9f2ff6c2604cf82c475c4fc0445af15bb0f12e35cbf3f78b63daa4133b6d7a6ded0087bfda49d93a972b9897f81a62bd2ddaa23b26b858c4ee4c7fda2b6509ec3ed334b9679ae7f0138bfccf059dd159f0793f303e74363915d82507abdfe992588eb88cda671304a53c8b45c5f3b988888eff0786c273fa6556d73dfa7895da5c1284fcc5369cfb8c4af8bbce18a41fd4596d3137d96af15b7f8257c50c47ae31a2e7b9a6b9afb676d45213c5c637991735c9ed0de6b89c5bdabd3aa9227b2bbad1cb096aaec77e1b596d264340cd54eb84eb50f28ca2f231af97cbe2868b9ed5a04765a7b54f129d2e130f678e814eb2974eda9845b15b7f96eb3874b2f659ca3187d5acf3d07de633c37967a2ed5178ce235cd780bfc1e8f0b27f11c5bb926f987d5e6bb11529dcce5fb481ada4c52263c93b2bedd9b674d38e9b8e7fca1059c630546f04a721bc3cf31b51)))
(br 198
(br 130
(pk 8 22 0x387a94888acc59c2498dd70992fb63182692e3168b5a88da991349612efbb369bb6d519708b5e594ef311eb8ee8baf811d772e9271a18b47afe1cba94333a4fb8bbac96b799c75c4734f7431248c2c0b0c70c47ce9f4b2e321e584f172f4a24cbed5c5e258efdc6466596917f7ca35e1bdd5d9dfaad9bec117b2b761ea19dfa5c9a3a720bf5cdb2d6cb6098bf34538d0d560dd38e34865a75512e6359be8d65fb871c6a1cf13a8bf0cc5b6c3356b65ba7091ae671bbf10f2f2f9)
(br 113
(pk 4 10 0x10cb6c99f6736abbdc5e3d30b5c97)
(br 142
(pk 5 19 0x32c46094c99d721f6986cfef237fcc5a5ba23aee798d05b3e0f)
(br 105
(pk 7 19 0x4ed226eb8c627113c79d4915a19b66ba9ef99cefb0426149bd3107e3ff1d49529368482068e37a6d9ad3988462b7f67d77b91fc77311eabcc25df5cbc54a35c9bdd24a21e3083cf72317117da6986cf8aca78f4770499c5f9427179b794cb7a7ba92743d0c8d512d)
(pk 9 23 0x125771b6a50fca2e10e514bc9922f2d074d0b043b9667eadbc75769d16df165ad30594a4ad64824b75f14e9849d2dbc718d6e294ebe26145d94ac511f75d2e15b5cdb1ba75cbdd994e2132d719cb83d5dbe2ddb5d56fdcd715b7732fc9ae12b9522927268255c2ba95f1b548424e2e38def73167c97cc29a1d45efb136ee8bde88bed5761b68456231bcae7d5e9dfe535de4be5147eaf0d89cc25dee6ca5e5dc7bd95dcf8eaed07968a4ad491248c5ad21d0d7175dd73127a9b73c4db2b12669827d15ae7ee1afca5cbb8997751709775767c0f8b8124e62539923d9d6fbbe1beb9452532e892dd69cae2dc5b94e5ddc3a7965f0977c135cac79f7753cbeaae2e14e5b84aebbb764bc69e582211e86e9765dccb7095fc86c4e61288ac7b5a6d6b95c04a2f3138f55e21f8855bb222f3e271dc9b42bb886e41dcbbeb89c99799630f7e7457b5d96f8ed28a68ac5ecf89e5cf)))))
(br 207
(br 54
(pk 9 26 0x364d36fb945fe3fdc9791e750f113af985e5cedd735d940f9fd92e535b589f13e2d79fbc8e9aeb95dde5efc3bc5ccb146ee3f82cdb2f90b54f64c0b6796e1b2bd933fc97779719d6d4b92ef1a3fe504874e25f2375cf36a0b9f91e8b8fe025fe35e4b410e7317fca2e7949f70c413aef21ea447b6885f4bb9f136a93edc9b728db7767c24228bb5d771dd94fa4bbcf2ee8bf90449ed84d4257ef9b584f75a9c9e623545fc773cc3cf63d7fad4425aeb8a57c7216a3d1777c515af930c34d77daef22bea17ae7772fc9195ba78a2a344967d968d43486371c96bc279c132c74c162cf2a45b1e6291746cd1e888dfd7798e6b4f2ea7d2f91e1219777daf316c23a5eedb23c7a216ba373cefbd8bb8484668ffd50dee37defe4997be78ffe63ccd79bfc82365ced972451b7996813ae12d7d16d4b272593d21a3e7e97)
(br 63
(pk 8 26 0x568bbe849fa914eba748292296232dddfe413092e9d6096bee2d433de59f13b8a5b4fe3bf09a16d390b59474711fd25693ea89ee97798b4b710db997d9cdc2122932ed078ef1709fda2d8c6c14d06bfc828bdddadbaa24773e875a170b4ecfac987be04a3c2feb9afa12480b3ed3bfc5e069789dc2f412cc5cc24d2d1851e3beda9732e5399fb20b6791e445dd2e2d3db4ea24533ea43ee4da6bab5242b66d521d0490d709f129cb32f3c317fbd23dd7295a9762ce57d2ca5c3fddd965e2964892e321)
(pk 9 32 0xf2091110d687ca2f3078733bf64f2adcf0875c2171847d403768f59f1b4e8b50c43f31a11a49b6eb6a2196c1b46e09422b7c45152750936ed44911ce97cb945d65e664e1cf3dfbe0b64c1faf3f3a8986decf7393dd0cf6cf04bfc7fb92dd2496a5e67ddc1e432e7062e25c841d595ceb88ba11e8e46c8bf7c1d9d7d2e667e518cf667cfcb36ad72caf8923a5cf7cb539234cfc345c1e22f71120f9e88ae66985eefe77eb980467e235809848cf8848fb9e7b05153cdf283a72591345c47be2e76442d2cf0eeb9df168f4a20f811fc84d3ae6bf983c0221478fe9f30ad609ed09a45acc5834375e210a0a684fbb8e46f71f694e65ce2612892cbbe90109e411dda70e6b51e8841e04eb977866d5f36a7327e8643d7b27947851879cc6dcf5df28b71b329ce0934fe2109ef747ee14483525bfc047a0f28984be396b8fecb978fe07e7cdf46b4ea4f0dbbe393bf833b960b)))
(br 216
(br 63
(pk 8 29 0x229d4577ee519f9c62dbf8ff3a15848849fc309728bf89897f7431798442031a1eeff3fff1a54412b97b14e79fe1b45bbac9315aac6ffba7e7182d8d8de89708ac4755a2a5a18f7bb978a27b93b536cd1cb908114acd7977178483ebe146c80b48255e9a5fd384dfec23fc84e36de1f5771723c6df72dca44ac98904455eff69cc228da97c8f45f3e09bf878ff54a2a5628667ed248a78914e1fb2c3451f30674bcd4f8ce70b6ed674510cf96d47467437f992359bee3125ee67dd99e52be0138d0dee5f16d9f5e310ea34c2ce65f57bfd9424b50fd70b4f72d545ff641e479c8a944e8569762ff09e917a24ffd720ddcd7d397cbdaf36d9722c5ccb610273fdf)
(br 105
(pk 0 0 0x0)
(br 81
(pk 9 27 0x23c9737d6e4ef370af3c3ace6397933afb074cf65c2af3d91e61c1305e484bba6588ffc16a878b4268a47af4c4e32587de6ea096546985fe9d078b442498b9ae36f5ca24be09b58470a5fdcff62ea42ecc17bb5166d4de4fccfb2a44ec6b2988855e478827b0ea75d49239685cbda8b49b17192a6186d379b57dfc824fed47729c7f8a4dbb8a424bbe536fc8ca72f636b9b9457c6f9cb4aee7fa09a75a949ec776fc8b995efbe0e84f67d34c24b1dda4725fd70b57bc5dcdce325dbf84bdcaee4bbf246c339beba3f77c6fbd8e43a49427046bed69c96e13e8257fabde6c12bb2123f3c2167b5ce286bba34f69a07a3ccb6a67c21cf0497d48c2d7ff5acbb96e6739bb4364a7208891e2132ff8ee3d69c6849b5c6f49459bb4eb2bc768cb772dc27e0964e46f71c3103e42efa25ee0f6b8d9fc4b3b9a68e09e8b342141bb835708422772cf99f5119731612f)
(pk 8 27 0x28c68dd08bcfb9ee34efea39f19cb9515ba3f3dc8c7a0f3a8989e5ac5e622d9c5465a12fc688c1ed2ff7beb8a5ae62af7f91b171e8883d1f96ef3bb1581267e37bde3446a48dd08d836026ef3f2efe427fed38bf655f9e0983e7e670adb7e4921b991724c3e0213d76dabdc2138bb3e67ef84daee32eef728a2e1d1e83dece13921bdcb7709c59cca582493a89b387cff22238ac962d19c45e43a533f35dc67b2e64b38c8c3bf98473a12eb3ae7a0f1b67d16cea8da9b6f2f721))))
(br 105
(pk 0 0 0x0)
(br 166
(pk 4 9 0x46b8fb85e04f3b53daf4636a86f3979)
(br 225
(br 81
(pk 9 25 0x6b88fcf5a88f89139b58565aa1de6917379b442cfae5eef63384e0d27548d8538a366d48f558eeff2d5b7e3baaf696693cdbf212f1d3967480d1dca714e27ddc890850ecbfd0429bc5a70341a906e44b912450c4317135a6ee67a3c825f2f62e37c845dd2ee27993b545dd1fc35f609e21523667db549ec2b5ee39641d67a2ebbed1ebdca27122eb5616a9b46cda7090aef7a6d796f9e51e6def9159f722fa6b6bcc05736fc5d9e9d73704874f7b534b39af1a389091e1b4b97dbd89d6745dee3d0e9461964e7045e2d710824f25cdb1720d94e9141bf7016d81ad21dd394f34ef73b9ae122e49b4a88a2b96b80d29799fc7729d13b6ee3ded57745c8f5ce7cbc4bc6d442af14436823ba7421130d99ca7da1bc3737e67f481a6d2746c7767a6fd6a25d04a6ee6d4797a4ddb17dbc7b9308ddc26425f7992453c6cc2d72c81ba71c9ef9ffff1c5df5d5ecf97c4e02ff09e6d2653ccf86a411dc7a512f)
(pk 8 29 0x135ac51bc5b2901756aaf45e9af31c5453a75595dd14a11466ae48cf709ee5f4f77b6786b0ce529bd6d4531a862db973ab7cfaaf3c7b908cfa1d0dd72ed39e7ffb9657f5cf75916a6945cb96fc2d230a33f6d526fb3c771b35c9fb85b4df79932b8753a52af1685a46d38489a4bda9ecb5513d045ee11674b94b3d0c5af32f8ffb53b171ae4dc63aa4a35ee42013af9cc423b9ed1716d683a67dc897bb81d50a2fd42f91a698b0eda8a767cae0dd4ed85b15bfccfbe8bef49f87618d6d5aa45e8671c69776d291bf2275e3b3f5c275dc98ce27173df7c5ad92df96afa2339))
(pk 9 24 0x38ead9e31adfddca7abccf8bafb1eb3e67a3cf377dec216bb49dcd2727f93810cb789d1724adf8437dce8dbb6d28ab2af30ae653a2e21138f5ef0c21378925a1cbfc777981ab24e93ae68a8bda88bde8fb34c26d263eabbd25dd3984bf37b923c722e5b54ed39399484cf91ff371b06ca72084f69c9f3dbcc443a8bae5aa5136cdb25dccaa71c50d23c63308f43a5187823fec84daebba691e612ca9da22509ef11b11f9e41089654c5c479af7709fa4da65ffd38a4a28be7c8d5a994845ad57b9c55e8b91e6118e188f33e4ca20910bd9128bbfc42411e8ee4697ad77dd38fbb45ecfd3e79478e4d74db2685b472b252378d8821297dc7234537213daff22e774e824cfa3c61cf22e6733ee4770da9c26cfeb9f167a29be094e944a78c63b90827b47f6b8d94eef9ae05657a014134f1712e8be7cda7706d32295e69f8475ffeefe3810eb9d5aa4c1a9975ea251af735ed49f208c408ca4c4f09f7c9bff77139859f1e99f512f)))))))))
(br 91
(br 153
(pk 8 27 0x3acf165932f94b6ceb38b16d067bbd90f564d35dc8378a20ee457d762cd78bb6935c744795d6b3a593e96f94b28786753adaa19dfa1f040ca93c62fdd176b98f482d287f22bb5de776079b535e69b078f49721af30e0eeb89b318d2109985ec2b41a3c1b9b61e4a2be1c3d27f14878d4d15b110f49f66a0b724e988ac38eefc8d5209f489949b64a799b2fbf715b76190900cb167f0acaeab2d21d35e6854da050c8af6aff1360b28d914af4d95c820a7b61ef85f0c84d361d642782a4b9fe7a2693592feb68915d64beaad115c3dae4139)
(br 198
(br 130
(pk 8 23 0x9e28d55b2dd790fb162bebb4a2ec828bac8f619952c4bafcf71b897791ecd2b59463c1118f30f6c16a48e8a594052fd488c7b34ae6d0f60f510ecac416ddce9e4d75ba1dfb944c21cd32264ded92c9dea5f90e690ec9a1ca367bb5de6e67ba1b9721eb98496439a319b4865f85ea4365c1bcf876160562594867d34ed1d268987d322d2fca2220f7bd9689adce9c857daf3595cca7527a2ecc5a75e3650dd174db0472bd5f)
(pk 9 26 0x1c9aa64a904baa743af1864bc63d6b90fcbeb0572f74eed86e04bbf149f4efda2bf0fbe3d272ed56914f51c91e1ddd8aefdde588a2ca9d0e98b6b4572e5c8f56b0873e38a53aab62dba985a28b91eb9aee310f21f8ec16ed721dcb32dc623c2896885f116c36ad75db063db3968813ee055ef7277c09f76236ce7762e636d16ecefcc43b970e43794c97da22daee650d6fa035f61278eb9aedaa4ea97b91ab9cb32c6c46ddadc7bb6de6297e79097ae8bb3e2757b497e9a92f185438b6078b4e4391d35d37a8a3fb9676b49058c95d348f6aaf42d395f0e4376ede5e3b982d398622ec97570b773a77df650d91e2d5f686893bf07ae60a97e090a635ae0f7d3255ac138c46dd8741df507ab4e36ecbf0db55829d4377c8d77e1d1f42595249a45e4ac4eea9aadab743b3ed716c38d6edb86652b21a979177d7ef9b67255b7c7dc1b316a828e5648f29d11942410adc5b0c56f26def8e4ef8ade50cf21fee697b8adaecf8e5aabf1a24c36b2bb95b345ba91cb28b4733686ca76ebb0ddc6ab5657d80cc3ee871caf4b738674399a7bc31f5eebe2b3b0b))
(br 216
(br 90
(pk 8 25 0x2eeb545145fc42248173e928a3ee1aea2b314cae6fe1b80fb83c293176a9a0fd73d85f494578ed6ccbd731149e7aab982c4428a58b1aa928d2d3dd5e9adb7fbcc97173aefa92e2e1d48f9f8dc8ceaf641b916c523190bd525d56cf6cbf1862ee61c8ad76d8adb8f0cdd94f92c9b44b8c9f7f2ea0de7dc26bd9369eaadb760542c0b513197bb50f51e5f6883ce4513d8e67439433199e2497c4f69d125aab71d)
(br 72
(pk 7 25 0x22e9d2dfbe134bb443e13995923c092d1e8741ef311a13e47b213dd440fd71efc67f9c85a366d9ec5b6ec367bf50e8e4390244eaef8511f498b4199fba9dfddb2e348db2f7522b09dea9f9ed4a2a1c4d3d947abeae66bbfcefd5ecf9d475966b69b1b5926eecf60f35d453a724fde46e3461b16290df042b8f5fed24145cc42fb8148ce3b5)
(br 195
(pk 0 0 0x0)
(br 179
(pk 7 26 0x38f2cfca260ed188516cbe9ad575084246221bb8c776430b78da4d359f11d5e0b79850fbe60a5c7d3922879eedb12ea20938cb59645d963d10ad6f4390adf59f048fb1738caaefb5d7716eff078e47453c2212ddb5c0b1d77c9762cbb3502d0e2165624f16c46dd84f750ece812d543b2ac97c9239d10e384e8788421b27fddcc24bbbed775f1c6c37)
(pk 9 32 0x1dfb93dc2dadcfd3a5c935928aab45e647b6973174e8f41faa6577f9732b8c5b1199f77e188b86b46a965cb7bb5b2ddea1f4cfdf616923df2f762cd73e5b93f77d48321277c8f5278f41ecfb6ac86a2a9770b07abc1aeb89d65552489265cec36098317b5016f7f1c0436b204eb86d7b6ae58082416a4d7ef8212605eaba817dcf1e6c0b0c86eb2a4f027193c72b5acfc0afbe9b0a02d7591fe6dc8f79fb5d6a7efddf06a78f7767c973c79d8a06c9b764b4d43756b83c047a7efd64a76851709e1b8eb6aefce835527a6e6588b38c8158a7474927b3e469586d64cbb194db050dd596db7b8142a05a48c6d4be1d0e38f6372e6bb77e468d6dc7527bbeddb2bdd83e46b7363bb6b44a70e389bc65df6ec3a3d621b18b8618b0b75188487649e5ce09943a868a92782554375278373b0e07ad40bf1cfa25d3aff6bb45c2f307cb79e3a3c3a1c706a72054f733e120b1ef7c77fc786f359043eecb2887d357b94cbd100b62092647812ea42891ea2eb2f3553bf3af2390dc0b7bb456a478f46cbe1c741)))))
(br 92
(pk 5 15 0x4226ebc7bb8357098b23649e3104fbb853fe2e342a59726fccb98d93bf20b49f4d787)
(br 225
(pk 9 31 0x1d4271d527dcb701453b09f54f7f1b191d4ef5c3b35c7fa4bc6612adc5cecaed53d827ea8b95d2333f33e0cf8e15641df59aa49f84faabe75f26330e1170aaf0125a65ae8745b920af7be172b24c4e2bf70b148d6f1c52c5a6ae60b782a1c78657e085fdaf1c865a46be207c304c1e77365536899548312ea22abf09b8f65b8b3d97ed40fcfb44e426f71ce477296bb3e6b60d0dc264ed536a3c2795d65773dbab2c823609daad70aaa7716ab68360e5bbed6c82d2570e3a1cefc16e19d1f438e32e789c8e8241b7b81ef726f25a932af389345393160222a9863a931d3dd7c5dde49abc2452d6c27874e251146695cb475ff4d1493946e40a9ad1438b814125775211fe4fbe4d4347b4f514f7d1af8812372251ddfe77d54ae13c828b88756848efdc4d5323202416f7d62c8d47815170a8f77f1c73dc4e62c151e9eda45b78d0e025acde6e3eb2cf6e5da2b51d871dcdc09eb73017ac33abbe478f4e33a04bbe8bf92280acbeb6a23e19ece24cb16d14e824225a726d0534b69c8addf6598b208d90c237d1d4b85186efad5f11ebfd175cb0496030788886f5aac9)
(pk 9 34 0x529286ade9b25c5a9921a376944d7f1bcc430f7b899c9ee96168135d14a76c3961018bd6ec2c8a390f3d9850f5467d4986bc3925cc28f14bcb76860b2114749bbac9362987ed6c8f1083de50eb27d0562e051e86daeab6bd709851addbca18a5246e1c8e8fe4b6320f13fa391cb75b4a731208f43ab984739ea12fe5aeea613d94462d6a5a246476ee78f545af528a93a8dd179a24893ee6d260b5ea6b5411eb82af48f43f20a6acd4f72762cd1513770c52bf3ae320dfc88f395f35c9e2fe83288ce7d6e67b5a984b9871698b6ed141622e92ff756895c97f716c2686e971fc1a3b36b16d50c5172085ffb926bdc9da28bb2e62af5bbcb3dc6c8300bafd51ad16d684eb171183e78892c59bb8a2d18cebe588d08fdc1e513bd51ada49929f98ba83253a6a289317f1d488b0e5165c318b1ef1a762316c569f8c677e48cb2482d24dea871242d73f210fc55876de0a889edd4af57058c7b59f1333e3a61b5592c8c2020f453b4783ba273e2c390ecc776dbf29d175dd066493ec49e030dca4d7ea573a9d5e36484faa830182d3f1c8ece8d23782750ddeef21d60982c586d3a3d6b83520b48e7be09))))))
(br 163
(pk 8 30 0xa12686f3026cfe0c5319d22b436579e7f92263427d4eac16543db14f0923c0ac4e2d5258af0961010f8a4f31df050660be89ca7937c4278fc067b65cf0f924f2270932a3da709b136d2c29db67fa95a31f30fa1b88a48f29db426c50da725b088765d20ac1307c924975e31e7702420bef040944df73cc1db24a78b29fd063ec69a75f6eeb6f5f267c547e86d5049b58892d3610fcd0cf273ebc62923fa9eceeb13bb0d8277e05e522cda764208592cb11a6b2aa99f04e99fdaaefce862126eedaca4e6d0b5911fa702d65b5a77998f9210843e969a0da26ff72e9f993e62e7a35b60338be29d4b812fe25fbe3d8848c05aab704fc969aa7981790f)
(br 179
(br 67
(pk 8 30 0x14431f5cfe4231d24c22f0258abc867a00aef949779b5f3e1ef74434e90d219299ebba9c161feef9e4b7fb6c44c2319427f43569ec840aa49ae5ef32ee214b8db2151da2efae3d034474690d37cad627f774928653e88cb1472a34a7d77f809fda631b6ec86186cf590f8092e0fbfbcd1e1ecd01237f2ddc4eb22efae02db3f95525317372114ec20b6890d2493099aed3bb92e9b3157b4e7b05bbab3df0842108705bb2a8f5963e84e781292633df23c2734a3e465f7c4264919b44ca3aa57bca6da90cb42b75e19ec44a2d50f)
(br 83
(pk 7 29 0x10b105aee75539efc87c11b6fada557982f4c1ec7b3c455eda13d8f38d06ad2aba98b4e0b4390945a2b5d7177d72311e01bea1c86b1e2b168489fddd7ed51ecd52fca1f48582ca434bb848f50ebc4aad5169397723d2492f74093977cc7)
(pk 9 26 0x3a935f50d2e06a2bfeeebd7755e91968a3f3c9c8a25a478bf6383c0fd503d64d77d3d278b2b1047b4e198b3e0bca4210b5c1ed55dcbc0bdf00632de489405a2479474c374a6ea1df1c177c32316a305b7600d955a64a465cb9ed0eefbedf65f6b7ef1c5e39cf02d3428ea9febfca169c8c775f211fd497685bb0dd7991911ec20b4e7e22ee4372b97537428e58d1e6bf4935c3c5ddf484ca75bb91eaf07885ae5e35df4a6eb76d0a7ef22f620298e4c8f07b56287df92ea121cac6de9ee3b973d9776481bf249ddbedbb05e568b0af1e3eb121d775f84800eeec917fb7e45f9f5455e8fd06048dd3111484ec7bfe5ce5fba15bd131c8fcf1e45febac8beeeaf11f7f19376ad5ab290c9fe092ec976aa2ed23259e6e22d6e98fc64c10b7a3f78cc7e57d1f42109ee9aa3e84b5ce2e6e8fd959ba555f638e4919e9b773129e51136efb594278439f6a9321eee8f4bc0a0947ef19244ba3ccfcd6531fa95a86cabd6888c5ebf26db4e463d2e6157b2b68bc46cbef91f8e442cf07bc924bf0af35)))
(br 153
(pk 6 20 0x14e4976b4e7d658f48711485a3aecf6de37a354eb53a848b498bc8709c50f01969d0e22c22f06a9a17c5d83f9b84faac4314d3d136a8bd475b87b64046209ef9a717e08b7f239)
(br 187
(pk 8 24 0x652c99f6533f8f0a273a91e212f32d762cde2a94b5329089d079a8cb2a50dd6d07a2b55cbb66ec7b9bc6b24760491667e1ccbe6e0a3b0ef280d067a0490eea0c8bc15c4a6e80666e32e6c48f1e1d6eb548911a0fc6e6e3ba4f05b9345a6b1e3d6aa18edcdda705ad53639a84ac82f2a0e2ec41d35a8875c56ca5b97eaf3aff8bd0610e7d1486f1a6a1e3454a1e65b3e2f2dc5647a1ccb83cf219af968335f3d8f13a1cf40f67b5d150e12108581fab3a024991e830793bd49d51436aa69e2f2a6c10cee7c5a04ea23e6f934c3dc7f7c710843bd74d26f4e4b1e80d9fd4eab2d382d0e9aa21ba8a6d5b99e9fc18acea326d7c856ea1230ea906cf6a8f536c78177f19)
(pk 9 28 0x431270416cb211692ef30498ccfc4664b55343d30bcc4c059e65d13249717a8bbe4498f2735f87aa77f98ecb2ee05b2ed13e1964ddfaaf43e54ad53097701b6bfbbeca8705a91df846060b07948b57e2fdd4ec6107a3c29d6ecf9e82d6bf309d8e3aa9252d483d4b736e581ed7bb90e0677e0c8f2bf3e1d859785e5f81a2d650598eefb4efa6d0cf85258eeaa2f214d1699f32f694f6a4958e4783b0b5f9f5a7d30e4ef919043fa8b24864210a3cea126b885f417b24df23eee3241243fda2753846ab639085d412a4aee21a8f3b0ecbbf56a8e5b5df04afc0b1080caa3ee3ddf29c1ec70253f2888d4eb73a124ec324cacf3b216b8496481ce83b51d5079ae213a878f4048c4ebfde6da5511168329b3db242446a1b54126fb3d8cb2557cd411ed28885150c123fe7da76dc3bbe368bbbfb3e5e5399fd336854df85e5df6b4ef13eceb71d36d3acb050f9608e4a728b084123fb6e1869ba427a4e9aefd7607642f3c1019250c9716a6bbe6d98ea3e409010589ca779b55653596ef9ffc7))))))))
(br 163
(br 111
(br 116
(br 145
(pk 8 26 0xdf1115ccabb6dbf41eb25f4325b1e7f04c96931080e9c968a778784f6d254481ebe3e592f07d64ae0f63c28cbd65f1dfbe116dbbe5fd300a65df43698bcae439dcbe971e2cf19ff4cab3b01664b4992163c43f0bb62af7816cd422b714e9c2d2f26fd2850c960217f593c6b28452c16f16e73da8e7df8d68375024ee652b3380b9bf5da0f2ce715adf8127f7807c609c88eef1b895efc230e0bd2c842d05ccec7a6514f7ec127c0a4bca4b8844e037bca71048925bd3bc14fe22eb5bc8a0aa1045efda62f13bc606ac8ad3bc59fc8a5ed50f8782b3b866a8fed50ae777bf49717be2674341a1c77efb3)
(br 97
(pk 9 26 0x3c6f1c9229f4f3399f5cd4191adc2ed5cb7ecb2363f3ac977f235ed1278cf678c47f06aee2b9b86b3eeab973c756cd3f44cb5765d6dbfc68570ae76092ed572e0ccc88c7785065a78850eda76c58064ae4fb5435ed775a7450b1a23758bd0fdf1a7493bd0ed3c872362c4dd234ef8dcfacb45da3f249cd61c3b2f23fd3b9c56eb2321c5be37f97608df83119b5ec70a4b2fa857aa2dfbc7ef8483e2e8331a7b33a4649765d903c495becb72e5bf41bc7048511159ec04a175db8147f3bf7b655e53da6714519c39aa4b2275f18476c041bfd71c371da1dce2f1bec806a7932f74e00dbe8d65edc73ff9a7df0178d567797ed2e9a2688343bdb0121c9bacba677521165e3b4e26765b943efe3f3c63769e2b78b3e93e6770a1c6ff3858fe0faac98509c4b9ecb5b19cd8ccde0fa9cd3ffc491bfde971d59fe80acd0fdd55ca3aad141915b33b6ed143f29c5aa109e9c5b92eef8924ebc0aa7893b6135519bbe0fbf8cdd5e8a09da022afbc3c77d2eba55b4f1f7fccc857c3d8482d94f192fa9c205490dcb721c844c0a5e576bedb6d013b61)
(br 67
(br 92
(pk 7 21 0xe105c0b84b2cce9f968d71c12af46177fe22c5aff69fd655877fed3fbc6177b4069a233504a22c790bc60348fc56cb09ead9fcab6f6cebb01704b3739ed3fef8427fdb02a139dd464a714f363dcf134adf8772f05ba6c8413be9cdc714e775f27e6f89c5a04aecd3fedb0178c8498dba9666af3c6f899d1c067d12c4dc4a2f696d78c175da7e577cb8ad84715d)
(pk 9 33 0x38514b74192848c6fe906fd5e77a0b845e77e493378f0e090df093ecb7b9c0b8242d38b27f2323be7e099e22be7f0c13993c778bd88a1704e9e030176f8b48704f0bb8d0272c7783e125d1689ac88dcd2329bf43737448320b78122b686169f959d67759bf5e3027bc4c7d2107912aa4389ba2345d883a79ded3c5a6b5909ff7a1c5130782cf6d54df90e1253af1018f7e3d1307a6fd7882ca744abb3db4edf36919d7a7ac8b42e4536a2de24e21d04b7e2d659732b1b85769e3d094db6b2c9cc5abc549e8bb78d2547eb29f97815b7c24a1433da78a7eb3cf46435a7e3860c12a1c38b483d3c06225cdb50c16561f425e37b2e7ce78da7919dc832be288825de7b1ed064dceeb17f7c23053c6bdf9845ee176232ebc69b02ecb2176f1ae645cb8df83ef55b1be1289fa361cadb9cb7e6ac33bded5d80c5ac5856b9ac98b05f6e5788b06ab6176dc5ae76708a4945bd6485dbdf80fbc7fc7ee6f5d99c0ba3f0dc2caefc714f1a2b14e9f8cd4ff3846f788170dd6fcd3c924634faedec15ee3a7e99865d1a785cb4d3c8fd253fe755b3b02d231f3373a19ecae0915c199b65867a7bc76dd963b4133bbc59261ed382c2fda51d4e1dd5451dfd2e25d7404f0909b58427df5f))
(br 91
(pk 7 17 0x293f7f84ef912e983de171f646405ce6cbaf168ad3f21c0b95b77d36e1608ac6e4682e2ec2321ebc147b03355f40a856c6e7d0b84f1a4fcb58b1def7b71820fef5f0165f775b564ae35cff9cef754686eaf2853f27ef62b16b9d0e0b2ee5)
(br 79
(br 56
(pk 9 31 0x12533747c450e67369e9eef93eab63ba258f07f6cd3ceb8eef69ed30a9b1f55c574d82afd228a34fef7bf397efaadb30926d85d30df7895ca143f591e9380fb7c39a25fac79fe2f382347055b63d01a539dc2364aec7a66afd38e9c13dc71fd4efd6896b4daf99415fff79efd56d78a93d12f1edc22ffbbe054905556c0ae256fd380ddb63c9925dbbf47a50907c59e2c3bb334cf5fa5acffc9eb2d102140d2fa258f334395c4e4cd927c1569cef911e94202c1ad374aaef93e0d564154395da74da0bf43b8f44e04eaab67f7e9596b56fab0731046e8dfaada3f2dd0160a2ed49e4907ddf2bacf38a5af0ffa6961fc7c1f4fabde32d61c72082ac7b9755b78b55bbfb47177dfefd016587cabd319c3bfdf9fefe2a6cbcea05ebb015fdb7ef01aadabca115a348d0b08f9cefefa5c778178dfb71c5fd44b559564c04ec1dc9cfc27a21f52ebcef78c46e7ab6c2344df06ac8b266e854488b4ec783449665c499829709c689756c068119a7c1f6d00b0ad67e978a3f577985e2ce28ddb117696ff014fd149778ebc84d15d32a34462b2d)
(br 38
(pk 9 30 0x32e99a6711dd15b408dd74c4d12b21770bb92b4e41e59b5ed3778817ef12e15077def8a0d56d3635b076e4ff9c7b592f0230bde27bef99634a4f1849c2c3ea8c85dde0a82d17613745ee72ba6cde3042a4e69b2df82d962f49178bbc2ef1c41d370bb73509ba6dd27bbe119ac0bbbdb8f1f9245e5d872295d87dffcdcaf6591bde5e139134ce3365767dd3b1edc58ffd31784adb8c2fe11b2969b75d02e7d6dcdbd5befb6849d412233efd893cefde3812efa5d0fc6f63cfe616d9741fa6af209f7e1720f6eca1375c2ecefa7fcd4838df89fedfbc2d2f3051b362dfabda7757782ecb4d81a92118ce0c76ea7b6577bac426104ed3abbd060b78ded3b696fc38e29c2aaf3db2db777c46ca7d4fd36e6b9cc779db4f756560c7e097eb820b0e396fc154cd53687e8dfbad56cf6e5c6f77910a69e9fbab29b5de0ba6493bf3985bce5905ed71c77d9dbf07f4e613ac6fce757371c24572f1b5fc2c0925d97360482eba77edc34d985457780955ceda0f36e3e2d1099584baa75f)
(pk 9 30 0x10e3c5c6b2c929fb68b74cbed3906aec7a2deaeddf032fa3c7831bb9c9f9590faa45dbe2496106e4397f79dfb73d88c27dbe9f95c5e612ef507c53852df8b41e02dab2892fbbe13b66e025f05a5cb253f7873787412fb4f02c9db409f079bb4f0a6cdc71c410a983df3c6466cdfa8d35389c87dbdf9cc1f2853f0172ecb04907789ecb7fb734ccb0a41118ecbadb8b5f405778b41577f4d59babca72df8dc32e7e8d1adf5825f2b82b3747d05ef9964e3ea7fb6e6e132dfe9e3e8548d1df834b9aa26fe259109db4bab25f2d7a78fec205cdd55b0cd65825dd3cb74c879278f7b7a4f09d9cdb41f5f29ba870496fd242e2c9de0979bedcce607f7ecda7964e2423e03de01bc4aefa88c03d64fd425bf2eb685c64ddea9fb6f8233985c12c149024dfe7305cefa02ab2cc42ff13579791a2f44c2f9ccfbaa1bfce5a779de02962f576509de02f6f1b69f5cec21266c6e02e3e02dbb8fd4462d5ebaca1469ed56c0adc947cfbf3f7f1d46d502adfa37e9b0986a597d1df82fa70ef6e09738b5bac5a5e6dd8766e125a7ef78e2b69fb39813b7284fac1e6a01af61584c3e5)))
(pk 8 27 0xfa2297b28420d177970dd7ac780d2613ef8dbdec7b7ebc761be0d6d1384ebc06e95387789c862af14c825953627fefc2ed6f666233a62acab1ff182ada415392483a4f6fbbebd098dc9639b8ff5b296b3e974427b4317c6877e341209476a4f6fea81b802821714e7bde7d2abf47772e432b89da6fd4c86e4900bc6df0efdf2e99a360c7d0b02e264bb234b83f84c33bd2c4d56c210df8267e0686fbbc1a464901b947de6e5e2763164b8ec066fb2bbc2a0df047b049bed2efd3221363c974187c6f7792d0cc3b604a4b8ce6d30972ffe4b025492bd84fa1b96fd121867f0c0b3b3ba463368e50128de6fd65d2b))))))
(br 134
(br 172
(br 141
(pk 7 16 0x26c44357966ebc73bf7b0502fe5360cb55ce2dff5306340a0d269ed945e0305532521f6fc66ef4508c943a31736a7194635cd1aa3a6ba9720ba1c6f0ddceab7e471910def679f366a123f608c61164f2a89de382a9b7faf40bb79a849224a9b283)
(br 196
(br 60
(pk 8 26 0xd302ec584ed3b9027e5c572e455c80c9bcb80b334edbf069ed39ffaf68e0916de3a7eea4947367518ffa394aab34e6dfefd15ea3019bc1bc28731c719825d427074def6c143b0899ade964de1bc4f0353f6099cd3a29fee46757ad86f3b86f1c7fd0e3b90439f583738b4d12cea36b61deac9a52b4b4eeb1f5ea301984271cd565dfaccb0681569d12a646f09eb7b48ee03e2cd38787e558737590fc1bb732c31b9dec0556de3bc63db4e1babe7e8779018745b39e2de454384a02ef6e97)
(pk 9 27 0xcb3e9fe9ddb93673a9c154ee98a792e03662dfbca4f2d97777e08efbb9bcca371a7ca8a2ac9e7e2d9f5b729ce7cb758254863527937770209da595a70fc6f0dd828fcee2dd77653f9c5d63b8deefc02d394ea4f7a8c9f16cfa2dc25d5cec114e774ef0935735dc3a16fbc1bbe86e99c630539c771bce75dd8b0dcbbd90ee5803694b86eb9778c602f1c6f9d0c64122c04ccb73bf037e3784bd88b7ae73c46b6df57398b928b660a4809c5a5d61ba3b8777b36f541ec0acd72c24ce3dadc77e0c53bce13daee0949701e599cb76dcc61963c5bbc72c9c5a778b8fda47707301b1663ee6793593e796714f2d92e7b4fdde35b5bbc73da7e1247ecb829d87015770fa0b8f25d14a7e0e58ee5e3a76b618f538df962d94f049840ec957716cbb98c1214774569d991bf32f931f49966604d29f85492977ce60558b4ef8e5dc04c5b55c27b0ea749e29fa28d62db2e0c7e5c82a53aeed26743b4e03de65bab29d7c9a5f7e3702b48743bb4e9f6e0dd47e9d0dc12e5c06b7e0ddde873e995ecce33ce8b68906f65e56e17))
(br 211
(pk 5 17 0x1a6f82524494929cfc94e29c9c53e985339ed3aaf2ddce1bb4e87)
(br 85
(pk 1 0 0xaf)
(br 221
(pk 7 25 0x12785cc119f3712474e32f5424e665b1dcd7c96fd3f6aa0c5bf0916c7d7b2f19dbbbbc9d02e25d6ff2cdbdf631e0c6f60bbd4e73724b041a60982970dd41bbdb767037dc85cc724a3a0a835af004663525821279792bac4eef5214b7)
(br 191
(br 53
(pk 7 22 0x3eb4b39b4e8dfbc7ea20f5bbb4e0a832b941be27be6e5bf32c748d6580d48f2fa7952f1e93c46a9e6a1be4e7d67e655cda7494b7e9f96c0c94f7892cf1209cdf29e74e737508c75bf7c7840bd797757ce80b91aa16e393e7d2751b39afb4cf9754fcf2df16cbb849e208dd02797eee9cc57939a0e4bc257a9c1)
(pk 9 25 0x182ad4f73e1171c1a8248b69d3a69f97234772caf02e304cfc2598dfa9c828d69ba70cde582a19d3bc2b22f4e6197b7057841b2503b1a8a43f6f8d61be03c1318970a99756ce14102f97c8150640af949750931a4b96f2d3bc6f89d524eb16f02efbf1ade39977d8d30bbbf28630aa758e18e6fe58f2b3963a37403262d7d9f45b7370b927c82fe5f563b56e4d380d256a99d943756fc37c037d16c225c145f21cce5f297af29e209e3bff9e5169d0b89279e9a731be9765e253b0d0681737cbc09db844adf4eb1e97cbbb887f567f14e6f397672c9786fb91d6652e79e9a286f0fbe59be20341b1c3986f61ab9054efc971f64a78b24bb73b98ed30e68945cf90e2d9d469d04947c9e2f75a2ff8f24e1d16c7717b6f7a371c33f2e0ab30baf4f382271780ebc51ceb8235f955b0dd6aa7e8d0480ebb01be3a840b80333ceb2b855e04a76eed3ac8fa17cb2bcc60a8c2a117bd81ae356525251cba480fab5582a42946c94c72ce532bceee8321761ba3c85c9dbb8a424de295dde4a131c770c792df6094e86a3c85cb8e09e0dfe5368bb779d693c63cec94a413c225ccf4e7927db))
(pk 5 14 0x1a72fb9741abb18fc9f5cdd36673da745f7f9c5e613edb9cf64119e9d369deaaf)))))))
(br 132
(pk 8 26 0x450b8a8fce4a9f8352bb4ebb83222791d37c625237bc832d94a1c460300bbbf48e8b62341906cef32abf40b9e95ccbe6e17f0ae4118b7743ce89d6fb846e1ac50f9817e17f889ed16f37fa86fe9e722af151970b68142a5ad8f0c637c6b5cda7a8b683664e8169c4fd902a9d8722a2522a3548c5f397c18c8deed9a68a413fc2a37eee714d0e2cd8f13bcdb46bea57438a63487837c41dc8906eacc6b53ac84408bda4b79b3c9e7cd3f2bce5cc6f3153679ddcf68d6dc3)
(br 100
(pk 6 25 0x26877779101b4f38b30ef5edba5cdcdf2bb849f2e84e3b95c63baace984f709bfe669971c05fe5218b2336ab0d63361fd3ba46332f)
(br 152
(pk 9 25 0x1982e333b99a5b2c2e4463b1efe1991272a8cc2b6e927ccb0a133d245c253e66cddde33178c5cb4c85dfa5acfe4ff5817047aabd0c8bd2e6e79cfc46e104a5349e31c9d6096ddf8eaa12761d6e8c775450c8bd3fe98d08abf0d19866ea2dbcd93c44b70b8a78d758670e1a95e8b08e9f48a12317bf5c43a9173bbd3f1ddb4aabd04598a17f63bcf4b9b94d595e6514ec72195bd25f5c81731c284fa719feba88e69b46391284cedb8ee6675cb5797c928502e19469acd205f308b5487e146be2718b616daa71b0d73b043a671ba70a2d99ad84f2ff3719a9089393fb62ada25ad9122538b4e556d64f7992c4e522327d7aae36d56eb034d15fde3b8c7579bd995e370d77243f372bc14ef6386eb91980d0e2706ab83761aa745024b7ea42f8184a27c6b5cb0d1ba2383)
(pk 8 23 0x10f069a5e36cdca50bc584f852345e85cd6d3a6c2f035dc1216d43063f49f22e694eaf4d8ee0b147ec1c386b36e776f90613ceb28bdceb732a1d86ab7bf55e031dc6be5c0ba1f6b4f6643a9cf56b9a0322c965eb1cbe0a81a894da2815eb6d1dc1467b769f497baa70917b6025e597e4fec35deab6af5e98fcdd5df2832ea01b357aab60ab291556adedb5ee96f9a5b64d50edcd20b9420602542f2522b63745b662f47f9b95de5ba0cb9dd4bd4d6f8b6234fe3f225389106e8d5114d8b6cbd336dbee5de59a1c129426aa4a9b5798ed3b6e945f3)))))
(br 122
(br 158
(pk 8 30 0x18f159f4cee704ae137c6f844c7e615ad643d761d34f8d10e4ee79284d49a7844b9e4f662e3bf7a822b580d3e69de89c7233f1996b4563caebd2dd0f8440d1597d15367e8b09d0e674681aaa0ad1a398294814ad817f7bc718c9e233f04ac79301cc82b7e66985110e2cfa52fe78e662766e82515b5e9be9908f78cdfd8f710bbff91059be7f00a9ca331114a509e70eef14347271d548b4cb09de8778f0c0b00c4f95e652573e9a6a132a2ccb5d9a70c6faa8cc03498d05c1fc8e9cfc3789da4beb202992b957f4b4c7815de0338c986e942524608a7ef33fe64062302bf930468edf1fd6b1fd4bf4ef136115b08e5433b)
(br 172
(pk 9 25 0x992b3fc8f8f4e894917857a5e60174969ff77853bc37b16b982e35b78174e8e46b8c550af4a3583ba8c55699bf0895422ffce285de2bea0ff5088c29bedbd1ad380555223f4769ca07f299a5bd3f056cc3e14398ffdd6ea34dfb6f75b9cb405158b5ad80ddd4388a6cbec7bf9dc1fc28ff7f4c91a39474df326b8c4c91dd462733b8d60327e0b2d02cdfdc85b83352bef5c94203168efb7466799dd84332d5cdfe05dd49fff0357a3bb4ed20ba4937ba774520c9d8ae7e3e856a7693384fe7309163c490ac2985dd46b8c1cc53b0b4bfd8f1dc570e05ef1d57a77cd24b4c5ac78290e67d247c6285b7b1e2b38c87ff0acee2308da4b54f3fc22e3033ffcc3b29e671dc531a2b4eac8770b08e1c2d739780c4e7b743b69c6f29e8d9a0bdc93838d49be318250ef3f6518c775cd435d8a10699c46ef79d1cbed21194752092b738a45f27f9c2c509de9217148afa8b7608fba5360a51e34c10495857d54e690ed43e30acbeea275905c7e13816cc6b6dec136fd2dbaf1c123379bae38888cd3341e7fd302c5b98d5bd1a520be3cb74f1981)
(pk 8 21 0x2ee565f5c9594b04ec231dbbf16fe30ac7662de34e8287bac172d4380bfc2bef0feefeb1eb4c4603011de516ef3aec3b0b7cdde87717748a69e3d2e6ea466b6e87a5cdbe122ef14df46851a7351669d0f3a454694a7e8b43d863ef3bf80ac69be19a8efbc8aef0f274120664f799fd7c8a18c891e1ebf9a6df22e9e03ca538ea18ee23f4f7509ee72359c16248923b9fc2d49e4d09166e18e1c7f86b71fc3c23a721fbcbe77851efc2ba4d2ef5c9c45ecaf33faee295dd72ef1fe34fa15d2789f4c6e2da4ad3a09450de8f2bbef1f76ae61c1753c13aee45a7b4cbe79e08ee47af42b2df48082bd3e34b9dcb68561e4d4cb683d7ad32092da5fe6d99e643ae47a8a799112e65470cd55d88f2f9d90ee36679aa82c170161)))
(br 98
(br 158
(pk 8 26 0x27f725c853fc23de9709af9fe56cb9056613f327e125ba25d6fc4fc27a616d2e13ef2a97dcf721ba48bb93909de3a77b38570e2151a9b92954bfa6658486e41bef08fe3fb3119420fe17e13efd1bf0188ca138c7c763e8e92f287f9042ed2db9df3b255904aeecab58263e15097592f899be12e3e262da2ce205f37786ee77f0184c8c42c7089399de2c575db6e571eb68ec27ff32b328f8f3fcc60950c8d7198f2327c96f0174c9c690a0caee3b0e6c7aa9fe636d73a1f784fce687f221390bf5b725d4824b37f388083569c9cc3a135528415495725ac16caeca86d2fed38d6036394b08112d6da172966261d6906ba784591b8f3cceed3c99b372d8ac1366389dc06577ea84268515ff95de63b9109942d2d32bedc234d63f2b6a1f9)
(br 172
(pk 9 33 0x64bed275b6fd395d8cdff2c7f538c9e2346f8d4205113184f0602e598e9b6f8ed951a6772fde2bbbb875dec793877a9d9a6ce2dbd66afeeb063cb213bd5daa8227f7b63c63f18f190c185dfbce1ee89c06d9a98f56aec2504efe4e398eb78cb22117b3c612ab7dc88e68427098fe34fcf7e2363cee198502d58c73bf991f98f0fe4442e7778d61bb97468bd9ba12d5a7e1bf47aec78f1eaa576414b88ccbb9337589fd5b0df884cc460955dbdf982ab5c9ffcfc8df143e4a7d3c5df9718edf11a0c7710b4f01b8c0a3bb84425b3c84e50a78bbc04aa10cdeacc645b753229d3ccbb93c9e5efde338d2433711412cd47bf92b6fd8694e3d98c229775aa8df23f23cb9e7cc0518c772527d86b6fca723ff0b7e50b4f3df832eb46cd79bfc38ca5e6e1657c4773525722d8d3dff37971dc06f2561f1a40def139e36384e7729025538df718664e5b1185b50a0c09a5061f17e3f0f)
(pk 9 28 0x11e339a37fbc4da3c79b39a5c56ca19a237583c6f9992c895935dee24d9f934287f74c1e21759c48f862840856ef38825113b2ad16f7b05cfd15734be2f25f78df0e8c6e17ea18ec0623ce1538f7edfef00d8e23d4235b4e4d9b1bef30d5985e5d9f93407d62334c3ceb0f9c49f38c460f185db303061acbe9f974460f109fd868c787e30fedf285b4ba108088f666f8cdfe6c66760be52ee15da84423d66eb17dbf3417f22f8ae0b88d032fe9a7edbc63f9a6bac47062b6558644595a73db08508d60f01ae4cecc4507a79360c8f16cfef18c60a86e5bf660cbfd22328b78ccec47e511f1f8670b9fc37509e49a8f4b809d6df26984b7e0d507e626d97969e5679e9c1b832ef4e8975f69c0be62f85d8e010f12e1bf34c24fc2ef23a0263911fc1d3f8ceebcafd18d7337c12a840c9083c1be9e4bbde9)))
(br 104
(br 158
(pk 6 15 0x977f63b493eb202d3c06f322d252e0377806c2fed3c1ff33f5649c71855b72e7359817c8b9a7e920a80d95e405e65a3ce521)
(br 179
(pk 8 21 0x3e5ef9159e477e678c7a5a017f52efe27e973fd7973ca7b0844e92a6cf67f6d57c385ba7810bcc55ba1d94ca569905536b2d3cbc661feb074145bf7815fd94f7b70fea76d69c160c99d0e63abc5af3108781b9da0c5b04a0c83c05067acd6c79ecfd1f159fa97169fd1e2293a1cef1e8f897778b7688bd3d94afe5c59371cb7e9b4e6d3dfc0ac7054bd229ec38372d6607cefab9f998adb4f791364e33ab6d2aa7e8ad3c15e71a05d8a8ca178c56d1f9c445ab87ca77a5cca1657c190cd1368af32125ca141bac5a77ed0227c7dea9c169282ad396b18e7ada032a9a7af2bfac0463f9837535fc69d6fde1095e07063e2063b2b1fc04428f61)
(br 141
(pk 5 15 0x19e29738777b4d7a2f23c174fce24535b29ec0621)
(br 152
(pk 6 23 0xce147a5f5e9fcb74ad96bd38c5b50b302f1ed39e7345e4fbac35a2c7f7123c047faf00f972aca515b397ca7b)
(pk 9 29 0x1b8ecfc8ee2f3cffc1eeb3d87cda2147817ddda729cfd9a494387c50cc92eab664c96802fe7fd2e2d89a3e5a1693897ef6e2e7e17fc5ce06fe46b7c4c7718cec10de5ae702e4e631fe974790e66eb025bbbbf28c71782b4ec3556f319cd738befe479dc521c974d0f8cc3de6eb28e4254a53b4ec1af1fbfe5e916fd2d6a393e895efe9127ab7a245c716cb591667798a455f1fc28eecc7fc5479fa45a2e1a012bfcd0596843a5ddd6dc8b4fdde7f3d51c5a5f0fd791414cd3a1bb9db71da345a1ff31fc634fde5f10f878143b4d43dce6c35bbc245ba064c87c3d7f1680f28cb1359df665ed78e8936e1e1f7781e638a03eb2b08fab4693e0f2840bc9ebd99ec064d2d79bac082169d12490fd58ecfe9fb6bccbd15290a5dd631abc5a5507ccb097d363b32a91a42d38d631fac870b8ed366727e665a43859d68ffd34c53fbd3604660cc853f1dc3e9b178ec56c3995e8f8712f7778c15d60fab2845a051ebf817359decf1436a5c3e05123b4695586a6d5bd65b7af4fe9aeb0dacf4cb231dfcb5a243bde9e85fd616810ed1e53a6ff4c9e4bd781517cc0c6c7fd212783)))))
(br 101
(br 152
(pk 8 21 0xceb7bfa7e5715d54774aecc02f48bca4aefe21ca3faf90fde3fe9cf884c2e7baf0d65cf2b6e8733dbacc613025b0776de7b4d7ff327e69c3191053f932348fd20b2b8d1095cb80cac01d28a216d1797c772b8ad56df1050d6271af7f5614a3319b4e51fe346b2da7e1adc449d33daac052c18f2b9b97d731182874192bb6c577b46b8c67365b6f5626018290ec723dc2ab7de3587a5b38e0c22ab775a62f758af69c0d1be1ca76623018a760d5a2912d8e33f1180c5f0e6985156431af30ee0473752af719302a7ef636fca78769c9269f9c04fa2fd25194fc370e6fd708f487db05178de53b68584da7738bfbcae0b714a7b6a7e4c936993fdb32cd15d953f118898cac033df957e60193774ef2d86331c12b84265b212bdc6238327)
(br 158
(pk 8 23 0x268b099595dfa5768bd3cb637930d6a8c1ad9b4c1cf2ff947c78fd87718cc0caed6e817ef012222da5fb1a4b0448b1f4181acfc5c72d6bd4b7a6f99dfb7305a5a7b6e52ef31caa14270e60a4f82a6380dde836dcf4c177b480918449fda1182deb67d34e7e6b469e3a962327f819a72817cb419a78c6cb50844aec7d6b2376e0561bfef1c58e424d1e9162300c2de5224b2f84c2af5fcd21387322de3abb2bb29545b27db705c88f405fa036d2d)
(pk 9 30 0xef63c1fcb688b4ae5dc5e034391e0b2b118b734e595cba4259ab8c2f9f8425fd334e65a3c57362e8e31fd164c262a93b0536ef294fc6b69e42142ccf43edaab109f5dd69d5e4e45a7e3491774ee93ff842270a05756634d82b4f8f08aeee32b973348ad7d9528afce43e5917c42bc1468e350b3063d27a25d8250461c163d71884ae9fd6f34bff680bd27fb33fabce31f0bef4b0d6f9c665c51fcbc66e2dad30f97d5e9621f482b4e573f91e668a7198337d64fd77286bfd3fc7a461fc9b4ff3089d6f30f9fc4419d21ba237e99736f6158448f15e6eb7164bb0c61738df175a34a10dd1c7fa5b34f31333774bada1371c1821c9bfda69b31a7eeb5f6330f6dd1a8b564b2f8bc8a1afaf696b0b6099deaf295c0374e0b29c5e572fabce32d6d37fa6a2998f9567a270984f94cb1aff3d95c5336259c6b58b7224223c8d0f199ec184c1520a0c1e299b171cbed395d35b5b72d7e613139681)))
(pk 9 31 0x2284a425d25bfc4ed387dde53ca5967b9a7f1e8ac693d18d963bb3099695d7705669ddc8fc67a7284562dc2c7d37966ee285c60a9316ea7cd1dcaeda0b58f1bdb564ae4b9b5e2856e83793558b512211dca7aee5723db6640b3d09b885a3e4dd2448a2227d6698844f1e7198ff315b28595fe711692e9f87d124b2b8a53f9949f07e4a3592e893d6d75876139fc8b3d0b76839e527fe5e6792107fba2a9164e29ec6097dcb8f6c9f45b8842f4cd084ee0f8d34ac8abef469643cee9dc2de52655a7c32d9d28f1be3dfa37bd2e0457692095945b7799ca4d2652b8d199ac2349e7b0634eb4d82e10dcfa3588dfa3b2b798374927cf61615a9e13833a38a577bd4699a8335d914684e096ac8d71bcc9f5c8aa991397c462f46bd931159abb082b06b132b0b065b460b3e92bcd47e479ef4f067974f2bb5969c37217998b0776618d8b270c6be2ace995f4cb3f0efbc66fe4e989449576ef1ba2853f1c795840c7837374990a7e7f38c68e318d3f04bfa16ebe9184c44c28a9f05090c6afb1ac26df27db4b77c994fef88f51ada237e968429fbbdfa2297db)))))))
(br 107
(br 141
(br 136
(pk 7 22 0x53abd4f5b14125e9e97ceffddd6860f798fa4c05d77942734032a57c533477112593e2707f6ed8e10e8f9eca796e29e4c274f8be65d8ff89f0cb835307ffdc321d43654d13eb72f37cbd1a35b3d7db2a1bfc44beda2707bcd34630fabba87d6662094683de61f36f521cd0bc99c21613db3a8aeeff2da89aa72492544966e6fa37ed317bab6e90a634539e8f)
(br 168
(pk 7 21 0x4eda7f4943e5e896594e17833347a13269384c7c0bd53559704f9e8f77a24cba4af29e29f3faac09266fb9b91e13e1735965e065ee065f7ecb29df6289f23cdbee7d02c983aa72942665efb14ea7949ef7863385e167bed65bae92f5350da5ff9f)
(br 104
(pk 6 19 0x3aa9c1d8a8fde386e2dbde93d98bda4565f07c66be9a0d42b53ae6d2193d8635a924f6f70b6523d9f)
(pk 9 32 0xd7c20e6b98c65bb2a699d7d87e37eeab536dc6ae75f1cdb1d6ecda6d4d63964695d1e376765614e764525bbed5dadb36b8dde1d9d5258262d5c9acbb932ccbae57d8764a65fbbbf0ecbef6be84e13fee7bbaae4eca48dff7ab9f7e2ddc6dd9d6fb3bdb72cebe3874fa5e2939b9d876f1f3d7dbfc3a139e99e35877a7f3fdcfebec67b77ee3583e343b7133e64bc0e75da58cfadef839af91ad32bcd376ad4d77bfcaec9f6c70c6a6bbeddafb67ae4ce6d69a276df45f3ebd82b1dfbda86b678e3d516ce27b25ab51e1924a4e7a41db3c125edd87c5b18ccf8d33c5bc68ece1b52b2933d7c8d9a6736bdf6caedb667ca16f736ecbe9a3199db456ca439ea87f4e7a45ccad1e16cc3d80d11ad63cc7543e4d458b622d3e27c74f3b635827d5a8d8a39fb84e66c79fc44a606a4bdd723b9883537b751acd4632dfb761f6da4a9cccfb6c3a2d87792be80b5271e5234495244c96fb053255318c524e621bc7d4e29f487729c8d92b761f31008ca9f4b2b3ffe24aa6623bafb33e4e06b6ce25f690e677fdf15fc27129b76d25b83b16c56dda25a58314ddb897d3216f23ef7cf76205a90c42e68a63a2df2978a662d2cf97fa93))))
(br 134
(pk 9 30 0x1108c235eb989c921d342fa976a98bc78a25f4e4b17b2847acf3343872c5697f33cdeebe614e861775efb5a6f33e8049a75d424f8982097c5dd2dd966529e093e951f7a6b97ad695f64b9161ba75bb16dd46366df027af131b7bdbb0ea74fa77e089c899ba8b69736b76d27d4487589b54f158927ed2aaee5e45f33ccd08db4ae9ac34baf34e9a8c5247acda1234c899b0e786111bcb7c4c97db17a667bd69166b27b0d25bccf7237515846c27bf5e7974633f925b7fa27e2ff70bddd3bb4ba8b631ab432e5f96232aa19857da7535e64bbdb3e0ee37845ee5bf284632595b7cd3bc724ba94be2bed3a27cb0976f864f614e9d64fedbf5f69d208ee5ba4913e051498bb88ee62b659972f2f44d7c0652e27b6065a76122b6ca7f4f3cf83bb7facf733455f6092cea98a75b66117b4eebda3080af4bada7591799ec7d59667f948192f279f725c9eecfacbf5a43a5f657b6d67)
(br 106
(br 182
(pk 8 32 0x1f618fb7ae1b567974bd23c320654e35a5c4bbbf493cba5acd2b5270f55f56ca7f8a225b62e9c0c87b9e9f1672da7ccb51fc6b665518d954755a253fea18b3eb2d121d579e93ed2f353c57219597d16336f8cc9ccfed32ebfc8f27cefddd2b9bbb9bab89b4b415857659b4e095a94ee5d94e287e53cdaae45954a63415b68d6893d7519ac89f49c6f31691236e463fcc4e530e6717f88bab2b3c76bddb1566623648d8a5709f29a7dd113a4c76d0494e232b88bab76694b864a48d5abcc4693cb5d38b2cce2525ad27b4e8fdbb752b8c6b9b292f0ccf1af6c84b515dc350948429737d9e692243ca3fc8ed8acfe2d1dddcff06b0cc68198645da43d39495dd7acee94e2e6a7ff14eeee092ec53a912f6a63ca7772ee5e1122ccc3229d38ec999f9f)
(br 98
(pk 5 14 0x172ff3efcbae179e7b3e3d6511e56b56d83cdf)
(br 142
(pk 5 13 0x15b9eabeb3ad75772b71e223b25cfecfbfd6a0f)
(br 158
(pk 5 10 0x67e793ffbe9549cd65943baf9fc22b2a49f)
(br 116
(pk 9 28 0x10bb572997b1e770bc3ca76649769557a5ccf4fe62c0fe250bf6e886096ec5e33b9c57faf16932ee253f819fd20aeecfb12ef94b98245badf0fb14ec8ae25ff09f49df85f772ef94842788e6cfc55dc8957642f576ff5e237b76cadab287d60ee0659b4997109744c82bb979495bb4448ac48a2fab04e67144253888985676fa287bab292aaeb596413bf5dca767d8f69110cd442095a65214cbdd7feeeac9541097aefe9668f9e4528ea46f1e8a1576d3496973865d7fbad6664c17750db41e2d10825d624a9d384d251f4ee52552e8affe2d3f9643d7cd310ebb33c6fb3df4561cffe287ac42715e3c7094e2a08b75248712ad19e62d5716bcff7f3ff3e112fb14a6272dcfe8dfb3fa48a0ed7722b9109064acf932e74e3426fbe94d7c5f0fe2bd7c5135c8647fbb978adcfee95eba11b297)
(pk 8 26 0xd395cb7573593f8cdfa5621b2d8cc522a48d0dadccfd7f590ad64bf688b9e6b2e9148b6a44a1585487b746b43f777cc539e666197989da6bd2984ffe5f3f99ecc6b8a9704e907476b51bc120642de7ad4631795e28d6425a95b16ee17f696855c5cfeb14f3efc98760ef9eee8bccfd2ad7e95d772b4d6eb2104b89be33cd2c456cd16f3fbac4d6a5f04d5b1456dba5baa39fd6afd7d5916c683b93228a6277998a2427d393508cd7c82ee8f5b566e43b1585ab166497749f2dd3c53f18ce3facb46acab43a555ebacbe1e0fa4da4fe2d75c56d69d67299f9f))))))
(br 99
(br 136
(pk 9 24 0x1dd23da147e9d0bf2cddb28eec853efc246a7cb23b065f45bc30f7fa4c63dbdc3e4b8ec6330da9cb876dfea2ce582f3d94762dbaa7463daab6db2cede24896cafddb6a11eaea786f65b6dc4d0aad9c53a9a53da76d9e83fd611fa1d224b1cad3dfba9d09271571ab20955ef3110f8d6649ef5a614d11b6cf6318b6eaebb908b6f138778253cb25e450f16c98e6ef6617e92ce35de9abc1e4e6d2691365939b7d4d2f78647bba696d92ec8cff7133876c323852e539ecc2af7b84e714ed0d96d45227d6774cbe10928c9d53ecb695dddd23e74d2da6d271c55cf7eb2c87896c2265eaa456ed95a11c5649b2d0c863bb52d477d43df82517a6b7c964783dfe5d3da1ad7c59923e89b2f3c6fb28b7cf25d0c86f7e653b09d658e43eba456b7d659fb66906ee7809929d3092dbb4d1bfd46fe50ee19341f6a25d76e62dd736d93e5b14a77acf76d948986e9d65b972f73da73bf5dc5ba3cdb594b752ea184bbe96e5286166b99)
(br 121
(pk 8 31 0x32e7dd33dbc75782cbd5f078fe46beb7ca477ee7df95d1bf0e6eebaa68165677e8fcf7b44badc3fb3f3658971355c8be20f4eddcff4d551f4989ffbb1197d38fb9f17c5b1acaa4f974041e269934c5b14a1f78b2213f30afa8db376d5e07e7ec84ee7c16fa26c21995ba83b6603ee059306426f60791634fe4b6f9b58462e24d5511a567a3fd7809f713016587c97ab65e15cbca6b3d615183da32cd5a7bf2efb8fbb6b2ea9a05897db9d032126df9b2c45f7eb3af3e7b355a65529edb3d9327)
(pk 9 23 0x4523618dfd506ab32b75849eda769984ab5940cb09ec4da134ddd252b949780960e59112daacf012747e7fedac92e1874cfa2f595dc1622ed2b12fe6452722e1a712293368ac24eb7b2314e2dc16563b0b767b653cf60a80b6687e86c202d997862ec95e612313e904ecc92d24bac9ed8e09d6ee1eb3d3573e0792f6a2965924cfcab9b05aa70925cdc04cc153b33ea79f47dee8aecb0cf4f85f0b49245779e5e7092fa169c4973ec99e5953d62e6cf289686c269ee9657cce6d0b4beed184b293738a9f5767b0e65d5799fd629d5f7a4919ee2cb9b09657db613c742fefa679f7bbb487e4c32294c92cc4494ba2ddc7d116ed3f2abacdbdd5ddcdcad61091a75dbba4f84ec9aaaa33713f565a5a77f2cafbacd0be8785ee132d14732e6c2eb38416b73681957092bdd666d080876c2db65e7b284fdd10c2df425c67ffc2d2a769c6637d93df7)))
(br 92
(br 136
(pk 8 24 0x3bf14ed3e58f4128d3395d6a5abda195d8985ac84c9a44a7bba378ee571798e094ebe9a44fade3fb9a74cb27a9a0ef489ba7bb518fa4c3b4926848d35eff2ad93cb164ed749a260e616fbf0bddd3eb6a9e7fab99c7d592595c16ad2922facd30c9a0b073263b3184eb43a4ae520b6edc25d1de79be8f04fbaad2f94b6bdcae478bc960e676c265f5196dd89d937cfa9d1da2de31af75b5ab0a429934d891dc732e8de8b7bac23feda1d36f52b54e69f09d6cb9d49c1d13ee84edaeb5dcbc1cc1fb5570cb9ba4a733ddf82cae1d479ee11fa687e8929d5bac44ce27099d95ddd436dd955)
(pk 8 27 0x184ad16f0fad5b60bf8427d3975fe13f75bb3bba129077af3faac4966afee70a3c77eb5ea1352d5a5761230cf6be8d2d32ba6912580d91f47bb7fbab2db4e94a1968cca4aaab26848b49f9331cf7d08568f3e858cc4429e445e4eee01009367e7c658cf3d67dc52c29a7b84bfbfd86a64824b38916d2ab4d23caad3aeeea53caea60f911f499673e33bed3a87d615dfbba80a6b491e4e7bb2e893eaee75d967d9c2b85e17d63132f4d14fbf29da4f77d15c25a705924c70e84eb21d676605acbabded405f5aa96aea4608b3d99f76cd36d84f960ee915e245ef73dc2c2f7d43613d))
(br 183
(pk 9 25 0x3debd83ee29848b6ead523d9f29eb0fbff723156c22db3ddd11975fe47b163d8dd433ae687adaeebfdaa62448a3e2af688ce9562ddcc5a3dd3784b772e56b04567b16d0d37427d0dc3a529d55a5c1d910493224ffc5b4d46b6c2d9185bade6211ad7e8bcba6d96846229a9712e7b04fb9aa9667d58ebaf020498b6d9e8eb1dfbed269ee976d898fdc80b264b92db661f30aecf94e7b865cbc503393c16bec8d520594ce8a664632e69d16abde6dbda221ebd9348c6df7184f6d457616cf8484bfb84ee5fe5d7988cb996c4bdf67b3b672b4fa1974fabb2afa9f424279eea63e9d817a44c0b92865dbe7b9d9738d316576090c809efb6eb727f9b5fe4b8adb6e6f14ae7d23dd5a488095713e167d23c3ad33a45cb2f5d4977598456d2db5a95c1287a714c0c937992e57324769d1adb647985d5a7235908cd097b5010259bac1ab489cc172531c23d39a7b926ad6cb2cf44943237f4e576dbdd0c865247997d63465da75ab6d5af72b9d8318b6095ebfca51b5d93e1626ad622da4798f643d0494f31df4844ba6abc4c8f43308df9f49)
(pk 9 21 0x4f9789f13e5fa63874e2411bdd3e190f45eae36e9911b7ad1e5cf53fc4c7bdd1f7e699e8e84c3aea1e0993fee775844feaa1ba89f758799ceb754d25c5c76aaf4c312576ebb6308e91fe38560bd85aa776b49a97b9695a973b62d12eeeb39d6d27b3d430783b0778bfeddaac998496ad431ebac13eefa6d2e6441e3d75d92cb3e5cd9da3b99f0f5f6a99f61196c3d4cfa7c67d5c8c7087c4fdc9644b0a736ab6c46d3cb7c525be68ae1bcb4f4b99d0da4f9dc1e5edb6969c7acf848123a7b9b6128d0f61948b64dea7b9eecc7cf704b089cc9956861e178987d5714264d55c54b84ba7d648c0b2e55e740fcfe99d6f1c4be9a3caec6167d567ba5f4dfed512d3ed39eeae6db2e479d6c9105b33e46e5b47719c8d4ba1859348c899d02c247a0dcc7118257da1b3eb3a734cbc675c8255c2b19ea825d5b687777d49)))))))
(br 103
(br 136
(br 110
(br 141
(pk 5 9 0xce290e6b301b07fdb43e3681c1b1911597752dd64f65edb)
(br 106
(pk 8 32 0xa1c1cb2dd55b0cd485d90fc665c7e97229db9abba0a696e2e1b4299632e150824a48d111905bbdbb43b327e52ee82dde8714276d0afb12f3c5bb04866a4c338d9c58cc4da5a104a1ca6ee2324699853d427652ef6ed0fcb860e5cfdc48d3fc9b1eaf114ed2e1352ab6eb4d21b88ff3b4fdc3cb9a424161346f7a1f3749a9f95b3ba1290c2676eee509c286fb3b6edd69fa1d12ca7a6328d38b760b91a4cbac93426627d48fda456cb74129920aea8d2a8a10965cf84c295bb15b27c83feda867165db)
(pk 9 27 0x30936ec01e52962d5e7b60b196841772f0e1dc89dd1ba5796b2f3ac976e5d56cb751e019c3cb89a7eab6fa468eea13df80666dda7e4b30bfca12b6111dd6e635657b420b7fbab04f602eb79998994e1ba72f9683324ab2de7e6522397cbe33dfe900f6ccfb4e05d2ff51d5e7359a4b3978a31290fb7647cd9cd5a8c0aa6e898cf8541a7f828bb23f3f634a466c2262257e09cbf5cb00c3e5388a7e0b351b850e9d00cb770ee38a58cf356ec53faea6325b979cd54dd3872d5426d7d5a2b844594c5b67a4332f2e41f8c45c2f16a3b6cc9259749bfff13758051f33de00c166a3130167d176dda7e7fedbaf285f06cbbec2772c1969d7d81b6c97131dca1448af26863b88b4807d51a2b64bcfc29cb44f8c3dfe5c7e0eff2e75558c816ef3164fc4f2ccb7d27fb45244cc41c3bbf32cfab7e6a46b3e220c8c5cd91a53bfd1fe913fcb3b9b77aa8ed39558cbd816ef6d5ba02efa0b750dd13fe6aa5de8339ac7e2f3bf09ba41ed3d850aadbcd4cdddb449df8eda66231cf9ef299621cbcc60ddeea0b1420b8070ee17d0fb0e8f18b17e3243b2403cad460f95f565e9161a668d7098a2b28b5ed9e9390e09e192ecc94cd47aab6d2337113e9ec0cf54e942c1cb6d99afb09e35bb09)))
(br 104
(pk 9 32 0xad49466ec7ab5e34c905824bc577b4f0fa4fc69c7346366870f9fa9a1c5a1c63ff18cfd6433d3c3c9a8f1b70bd7897ea0b7275691f1412870243bd9a7818c53584673a0c18d3ef93cc3a7f355e63f28a1db84edba536d1dd36ff1d8ce65f107984bc5b8f89b5a8f056e6997de0fa3dec538193f13f13b6f448adedd56be21cca72a87d3aef23c0bffa353629ed2e25fa97a47bcc17198c65c5be29fbaa352e23e642753954f2b5897ff04a75a2033d87cef0ffd26d12f309d4e04ab32c2eef32e9c1412c749fe0a93edbc8f57b4d8f14d37944eea79d9308cb3f14abd82972845ba29424b84e17f22466b4ad8a171ba95e47bd8f3ab6111f86cd1568d9a77bda24a79575e616230d9ba79fa06050f12e4781cf9342f0248fc922ddfd1eb05cbcd05adf25f60962f8897f184d62c128be5f11792f1a2b5887877fe3979a9d0482e669e213fc5e3af1cbd6a3493a79f124bfcc4fae5d3a2ddef1de511728f897ea0adf2ef663c4e7bf799542b70e2b59f7ba9258463b50ad87da78c60379b0ddb)
(pk 8 22 0x67cc287184277c53fca4b65b6f093f9927e8dd3c8d69ef7e13db23594067c61c960ca91ff951e30b8f4bae6d065eca331f0eff44bdc70183347cd6d65d3310bcf6cb4fd95849aa4d3e601e7c441edb03d6a4c77ae91ec796b12555329c59347c444de697ea04c92a16d94acd4aa419ada5f67dca024f3052e675f6db9a18fbaca17b12d7f4a4f3da2b6eb09b3ea4d7748f57631d68efc8716db44f613312f1dbfda456c8f25c9d8204713693ebd1ddfaf3113bd8afb25d58c68911eaa755265f88088f19a0d4afb259ecefd944b5af0888c662df133ec4b7271c62813b6af9d)))
(br 132
(pk 8 33 0x2b78c9f0d5bc56819f3307fddfcf11f82fe67fcd4d95fa743988fffb0ce5d9eef94d6e8c1efafb492bc9cd24dc1b50b4fe272e94cbe28275931631c31bd365ba77eefb3304d38b8c8f39a993345bd37d48b7c188fc2ef1afb3efdcd72cc1ef4d139a6a4fcfbbf9e5f66fb4cd99f5ba670dd2a924d32b3bed2317facb3e272af9abcc9ef357a24bec8fc2f82552bf4e4feee479fd9f8b0ccf13927191e6f7edbd82ffb53c7061979ee172e09507df3245660e94fd6406371c9382670b932bdfe44b39193053c51f9969e2df1199cb5e114206318ac50899c3476dc92b54318c8656332f0b8df18dcb80cb316f0984a13cf6de38e93ce1f7fa85f29d017c5b68d)
(br 141
(br 124
(pk 5 17 0xa40ed9e59987ac94e09b52ccd80d3f0df9f1973f1f75c365259df9be0b)
(br 168
(pk 7 23 0x21dd61ca14309bef7d64f60b04fae7cf39e414180db5a2bd03267f547823eb416db35d444f6fffd268f8868f19c565c669620e29e462fbf82130919c32598365d4165e29c12410f9245e2b19f1a67d68650677e2203259ed9416cfadc2f41a191e1f753d)
(pk 9 32 0x1e47eff898b8ead2f6b7b6d9eca5ac5b815f5a7829f96e832ab76fd5229c7bf8612ca5f6efcffb215b2dd160b152e7fcabe68a51e06a1047c6261af59a9c16cfabc7ac4cb1efe199c92ab3f7aab4cf5ad9f592dd3f57b048a86af02ec12a8e6755829247b7a43db21a2d94ec49230f4a6c6492c79fd82b29b130f21bd84ccf99f0a9b34cde053d0a7aa482ceb64c7c4904c669973afe913fd0d3f419755615b2846eabc38e287b28c4a231f36c4c8f3111754184f2b3e0f595781b440f653f58ba9ef685090e4d561493ca91956832432b9a4d13090783532e5babcf62df3c0c5b115b6324960c387acbabdc2478ee6fb339a9596e126189cfd870557825b51ff9eefd8684366a178d5a6f925f13bf6b756cb141f62b34d75118f82c06832f14272fd4dbad3db280d2ccf3136ffc627fd35e8982d9f59258c66f98ebfe0645f71be5f172e5266e848a13791a8b3ae23260d6825263fe340c266dc6a292eca4455add88f288d0aea9b33b4cb704bd812ca2b45624d861249f985f9edbdf)))
(br 172
(pk 8 31 0xff7520b76b5058190ba788ebe3018af04a78a1d2571caa77e62ef017683fe89cf1f477fdfca0ff201cdc5139e99a3a2b280db6dba1f18c92459d850130be275d500a7d4fd8cff94927cbc76b6276a96f7d8473a3becf0b26a39282e144f825ae5693be9205093ca781507ac905ad8de274fda47777b6fbbf90130a288cc4169d16812eaa1caa5e01ee834eafabfcd5490f35664aa65943359e17939ffb661307284953da6ef7c0fb51fe74b709077a1f94e8ad365c125d982a4dd956f3929d63b9c7fc1524ba677cbf3cefa08c1ff319952469ca7efb2abc44929f8193f09f04247fe0ed83fc83b9fb05e689d27b0a54aeebe29d30b56f40241e890ae937517c96e88cf6caf8a75aa2d013080d9cd5d1)
(br 161
(br 152
(pk 9 27 0x4395a2b46f7cb753f6aa1ba9167b019232efb37d579884f9ba13c1539743e995433d9b76ea2befb06ac65a2fc6775bb4382c8b5ba139db6e2ac248b14a7b9fe913a7b29b77a46f688edaa08e914ad3092331e8a459a5994da65e16e122bd6eabee8ec5e0334b316ef60bca1789666ec5273f7eea13be9fdb37228bfbe3e8e3892b32950fc1534edfac6989295828de8a4e5eb35110e382da734d12e6aeb350fc66156cdd2447bf48b5e223d82db743ce92cefbf997359438806459e9bab57bcca6d77512bd7d0548f08bd29deb0eebcc78e394cd2c5b705b3877d99eda287962306217119acf47ec124e96dc625e67b06bccf62c0b88f280bb3c29f2fac664e337f328f12a9c7481a9e3304ecc8f86af654fc46eb6a1b4b5b3750e39b61a8e8a45b6efe9a233886f1a7696fa60ab6e449f5eed806ea667b67b6cce9ac10dd83)
(pk 9 32 0x32c69bfb29d80b547793a1c56c5a2dc6e2da729dc2878b820516e3896f1fcd0ee6f305a73d5f0d7a17cf55c53fa8e712dd1a5a70c14fe31cd3165d8d304b58cf921bd8c60c14f2b27da7f4fe990309d2c4eb16919eb765f93ca85cba8e8a609121edfbe578f23185c034eade1a486265d4f21bda6496dba0c835ba759c4399fdf962211ef8b408cfd2ef92c040bb66f14efb3b6e7bca328ad7dadd0e53ddf67943aa2bcbc8a0be4a769c9d3c85ca783569d887daa5ba64c580a0c3d9994cf0bc271f629261f9305a79a4b4c80823a55a9d6d43f7c3eb17b3496f94719f44faacd3f093548c7d6d34debfc2702e8709d5e9fbbd59b9250a7f44f911c512fbe2d3c85979de7d67ea9122f7fa6412228ad5651f471c05a722c1547856d269c2a77c3267db91a01e78b48f5e83ccef2d16dd160c7b019f5b73fb280a0c03cf07888ff593c42d2686f0bf973502ece9d7c4124926ace518cad18337c8c69d2b424f63de57186996dc976a6929c15879a7549f389e4a770e084b3fc6c18c5ed98cfd24415bcb3ca32a9ed53574cf61a9b74e03d83e6d7a81fd54d65117f93e0a9ffe5b72abbe9fa241f7107e2ab446bddb))
(br 122
(pk 6 15 0xee8ed8f31698a5798facc49468096861efe90adb6ce6555185edde337785ad3438feccac3d9f)
(pk 9 32 0xd38638777d9a696b2bfad95b79967e19b080b3c1905ddf5b8c336334596af6006b6ac6157b1f974804294ce6cbaff578187f6177caaeb69cf627f30fecf6cdc59685e94dfacc8dd329ddf16c54db499652a0c129b445b8813cac4fcd64f2f1bc8f3e9bf6ada44a977c434fb6a6ca72ec526e941b30ff347fefb4a291e09db94777db71d948446452a0d6b5e17de99f21e5ede3f6f40c4d7ec32d34ddf9d4efad9f8511769973fbbe0b6538a6c7769d3512d2836233d35a59b3eb52dd3f13ffbfedb10d163362a3a2b6c4edabdf3f2019ec5d663e654544857dd6980d3f6debd3acefa6bcc16d3b6f0af1e92bbcffa47713ac8d2c35e30b398bfc6784babbeef3f9ed9ed3886d63d9b6f4fcb71bde630a92dd09678ee711db6ebddb67c5a4787c891a07fac45312dd7ab5ab168a6620b62b6fc92e918b2ebbbad649f29ff48a9294e65da428c40ba5c43897de857d7c8c4a3e90575af564a72938b4dfda71a77aab053cb13cbfbe29ddb95604cb6915cd9e4cbb387d9862cfcc2dcf93a2d17ab5540957bdc30f0c231ed2c24df375efb4d6a8334bd98ed178b42df887c63d6476dbc777f89c3e476cda529c4eff923)))))))
(br 167
(br 136
(br 116
(pk 8 26 0x5ff199b4a653e292cefc667aa3b4938ae1516b9b2e87c52f287eb3f571610d5a4b1d8197d41c5653bf2e947b52709fac8229427d35e11725260f432c4f3770781e3d96f0542781bf6dc8b51d56ca7b287332e57af20a6c4b0a13b895fa44b6101a4d77551987ec83e13d9bba54aea13c9f64f75b493af4a78983ca6928cd5e1e255574d8ff55fd3f4a6b8b3c8cd5c289625834b9f913694dd9024dfbb9d44d84bbb6b1ab12d5efd6994d56c46c50355e4b05482cc0fa2ab849cddd61cf17060650fb466e254605eb21f49a614a16c97a8a4f4f)
(pk 8 24 0xe13323cc5b55a5d454b04b5662f1aca8e4b1ad941487094d95c6fb2da96f34f60f15ebc7098a282a4a47abd9b09771c335e5657716fa83d7a1f57932ee65bacca1ca6e16dfacb05252b812903d5bd782ae5e285d3463699ed3623c41a3da231a37f161c8b1a032b741b10ecc6d445875582a9b3dfbc66663cdc148a49754d3091ed301572adfb645b9ecae55196c5cbd587c92b507ddcab32d4ccb95fb4824562b272eaf5715eee25e6c17c99665c5530c66ab7f90e5895a24d2732effd25d0b69a9d684baffeb309e3430232e9619b2c5af26d5f064555ddccb0f71ac187522292ce2d1d202fd69a6d77751f2280a1c52f099602555787c99642812388e2b72e94bfc0337ecb8cba9e0ad3c4d88a4af5557cf))
(br 152
(pk 8 31 0xf71e3c795e69b54acf6f76551ca5fcda41312bb71da129ff7e1bf4dfaf16d6cae7a62712934ee55613c8bc9edba0a86ffbde91eccdabe29e6dd5705824280d2d6961e8da20cf5993b284ee2dbcaf5eb922c777dd55325efeb0d6aaae281905ccba1cc4cda657ed6de4b5594a5789295f14d71db8e0c8b6d0b8463da521e95914ab724b2b8a51dfb91ef5eae091ec9c2887ee0aca7bb316c063185f58679e857b6bda6463f94d733675b689ccc15aa37f08cccb6759989c24759ea2c53c2782aaa9bd2684fea384f2bb6f3897a7bbfb33102f85327bf5b509d0e5c99cc9eeb96891f2505b495c0972d546a7532cacf6ecc1ef88dd41262417093)
(br 132
(pk 8 30 0x66b977ff5a2478a55aabcba9b137f8829cd5f2560b4db7bf4e24fb6fcf2ae0332570c52e4c64deec8aefed22d591e622b82f9e3af09182c28c644fdce1efaab484cbacf3dffc7c370fd59167f417dc17b51a7b66ff41b3ddf4da6b49c43ebba8e13e19df9d2bc08142309ccc17dd56cf753c5baf4ebf5327be899f1a67e92ea691e0e65619d59075e05fb996aa0a9d863860fa95fdf3d)
(br 168
(pk 9 32 0x1367eaf43eca7f7e8a577c6fdcffabc3e7f331be4adbc55d97b235fbaa4b4d4c90fc9c030b9e5eea67bedf9ee1638ab850bd1f6bd367f27c28142d7701b0fee479e4ad3595b7997018a34252b933f55b7b6e9b0a9a13457bf94eaa9e514d0927dc5b6589aee65d4f26d6e02caf72af5dcb74332e02cacb13090deb961aade1f434cbca693e66af5ebc82578cbad113ef39e066186b47a747d234d08c09564acac3628fdf82c240666e6fcd575319ee7bdc8260cea5b2e5efdf21f817ee528f6f7d6f682347af463d223d7a27309dc3e4044655658a294031f3be874b20ccd95fc1447a0d5c096785916e47f35b494a643939540cd760678628fef6695c5b55df3beb590ea79df2b032ae6881f73d07b96ea7efd9401b1432fd117fd5a867efddf7e93e294fe3fb36842b5b2d653d0fee29edf8acbd3f82cd09c1829de9fc0d6b6ca13e4a24f0b420b6df85c8af7412a80a4ec94655ab22daac8253d0e7f77ebc3dcfeb9558ad364ac35950715645b7518f69652cdacb965fa29deabd34aa65db497a74f)
(br 172
(pk 8 34 0x24a7b9398ad95d463057fd820363ec965fbf3dd3e5977e45f7c3e231ee64057bfe4527f710ef8664b34f2ef85cb9054a40a2dda6c7b0532dbd24d5dd982633dc7cd545bcd9355dfea3dc297dc4d5049f3459d577e1178f4e655e9d3c4e6a7863fbe37d9694d89c373dfca75540a89fb2994d9aaa5e4bed29d0f1be358ec09cffee9cde3b767be9f1a27345b6f05c064294c0b3677e27c102aaa07e92086e9d14d36127a6b2c534c01a1792a2a9a69553a4113a6e1c8a0e2c92e10680d7241125c46305d32f29a9d0b135fbf621bc04fc13fa6924320b1193e1f0a9daf1eed520989fbf18c2c15362d849ee0addc26524fcb05bc15171c279993e53cc41ad516c08f8acb43eeea77e2d988241f0bcf)
(br 116
(br 145
(pk 3 3 0x9cbe4159)
(br 40
(pk 8 20 0x15669a7cdd855561e418b25559050e57af03ed471c35a43dbd156418a53c1588f30cfdab0e6e25da3db99040f0b5c832525acb73db48f6a6fe579c57b946d7f5f138efe0b645713ad5a4f69651c43b9b2b497ca5ff5486ea3176aab18bf94705d52d56b0270d1fd7d9431716f42baf2aead95e737b54b0b7f8824f5692cf7ee27b69d3cda4fabcc5fe4b696502696993eee8190bdf)
(pk 9 25 0xfd7f2730dc529ed869bc15bf8482a036f45701621dbe394a4be0647f0b054c4a7853e20b5e0143f744fa1cae5acbe524b2481a02412982afd2bd887b7b14cf6d7f87a4fe9bf6c87f0b6a7c44fc68d67d01b044fad4ad95d59e46fc24315fdfb043724bc6825e8152dbe22fc4575e6785bf098fc5c48d684a618df7bd3cb5d2278ea9c40a316d8a1ac25d4f6452b8c4df0eb2d3561e2b5e3af27ceb6ad24362b245bd55b77c2b5f033b4ffe45cc390fa791bf3167aea431b91fa4b690e1213ce2db3769218a487eec53d8ec15efc2b21e3f60825a42c5317669e4b785fc45ccecf6d2e12965ce10577e2ba4a4686fc7e9f3843c57ab18f76295f6a7b22bc8ed6af1ca6daeb0e5760a1605ab677d14765283ddafed2191a7ababc179465a905b85a1737439f4960209774af1f7569cf1f57c72eaeaf693102769fcf669f94be05853e2efd055c7)))
(pk 8 28 0x1a0ecae361a64873a43f892c04e6eea9ab56c4fa773c433d71019ec0a9242dd885aca6b2d2534f4789d77d26d3493e4793b4f07aee538203f2d0c081205a3d73295ddc203ca189577ba43d5dbe2e5f2c0a83f27b0d32d3e72faa6f91e52e10dc52d569493da759496031f87ee991e57d46f90cad9f5e7e82bd37e98ba92cd3093d0ac3db47dd521bd82730ada2f4cacc48f3070dfaee033d94c5bcbe7157bf9c25f45293d92c16b2cf0a0495ac146ea92de2ce27f019ec16af01b90ae6854fcf04f140357295986138f96428123dea55bd85206fe29487a43d4b16d3572f306751cb879fdfa6265b435a5b9a10b13856cb765da07819942618f7e9675bb9d784875e7bb50f2af0553da60d7772e52b96569fdf)))))))
(br 175
(br 136
(pk 9 26 0x4c81b82a3e4d1c7cf7534bdd56af8607dd74a3d9f6d932043166ec6feec116d9cc997d2660d0dd487341f020d42336cfb6ee64182e0cfef734d8f9a51e8d6da6933587b7198ceb4f6d11db6c062202db98cb98c60d4528f40532b56dbdcde55a6876cf752d6e60d4e6fef33518c5c72d627012aca502cdb6d2e0cf32c7fb8639a0255ccd4b352769e4c9ab9899a8ffb8b7af266ac77526930881154c64cd76c8f26497d79459a933396e3d694c9b75368d31e0a4c63cfefd37a4b569d0e63b0d11134de08af879f0f76ca32199a02bfacb9350c528473e8f13577d267abe1ab7871c14876a263e2ab499c27c3b71570d777f916294c7111d89bac064deb942a36933fccc96b028cfc23e339e9fe23b6052b63449b7c6f3f4223e6f9744cb74babfdc7d0e3b6e3d03251b7bd134d31d1ace67b8555f724d6090c37d269da831329d0f9ebd4d95cc792b2b8413d359b935b6824dd3c7ec943fee21cd4904f6cacdd9669bc1f5680cf60f799bedb92e2622e1319a4081fff4b00deb7231cd2d3db69925b6e439a41b9ae58bd3)
(br 132
(pk 7 23 0x2e735e46377cc9ffe5369cfe677997cd202be61bbe8d290f8534ddf117a55bc9f316525b9189a7b062fdc9b66c29f4da414ab1ff70f6bc1f022e7e420cffdcc70f9307ba663cc726dbdfbb60fbce7e0226b924ba99f77296dc8fd374895a6094f7050fb6fc895e65bb4ee6aba8cea0bb0d3a604027ab914a139ff6c922b5accf6db1cd2022b24ae5779a4dbd91)
(br 168
(pk 7 24 0x3f41f4c9b76a82a667f116de47936d20ffd31c295de434fe8fed928d599b92ad8693e0599ef8996a936edb4ae8665d9f37867c8ffd693494a676ed320abcda7f76e2b1fa52edd3de0ccb8ff367b8e6c34929336d585357284cdf7a7b90e65e46f77f4e3487dd492cb11ccd53602feecfdca59fa633481)
(pk 9 31 0x32995fa69dc958a51bddf07c6f0d54132e977a0f854d3ade9917d9da7dc998320f3cf71eedc3df21ebfc20bf87647489c0d1bcd3d5ddd33e6ceedc9a7a90f60e687545e9ef7b516b5c916a387164d4f92c7f675abcd93cf7fd0f72db701ed8a74d90c9fdb3d8a7549b0aa0c7b2949b6adb97c9b724df7d9eda5afb85028de1e31c459ed502e94183d1ecc558d56d927840af7d82b969687ffdc7bcf387e26ae8a6b3986e576d5151aaf44a3ed8146f6dc32cb2ac0de2c469acf18de316ddf304379fc3e5bb4db7f7ff6de4407fdccf77dede2d3433cc97c56f367d8f3fbc5a6bbfaa9f851df8d02b7caadbc4692a47d3bea5a20365a0d8e19e41ef9161419f042ae605117b653fe0b97cb72afb8159f340a636dfe4caeb8f7a66f378b469fd56c78ac3e996841759a80a94fbb2be9aa37690a6506fc7da3214a64285bc0b8254a2a36abbebe22c9f2ab1e53bbe8d7c55bc46f3374f0f75c853e98ed30dd3c59463e787c0baa02f99a3e80f4f7c7ffa925198a60a94e1ccaa8309eb93fbc58b63799ba8a75effb3993f321499d38493e8e83f76916c39baaf814c61f46879ee08fbccb489c0862daa0b78c64487e04152946b3d3524fee93))))
(br 183
(br 187
(pk 8 28 0xf73d0162c5b435c87a27329f15973192b0f70d0f4a7ceb32f6ada2478f796f3eab374eae917cc036f5e65d1f0deacddfc964382d95ee02671df8acf0379eae439bbe2d9ed9731ca602cc673a9bfda3cc19fcc27efca60b29f59b90fdc496f3af0f4a7cd19ffa6c02015cc65e64f6cf1bdfa493d4fdc0262ee453e6fd3a2d9b4b98abbc19155e2bb88f853e2aadb52c8aba41f98a729f3401a1c198c65819b00ff9088fd987d59ba6fd3a335d55b419fde6717536d7a348736d44522cebcccbb27babdcba42acdf3e29c9865e28573a54aab67f3884f4d79a6d9f130f91)
(br 207
(pk 9 32 0x31ddf7bed96f4b89265d4f2e5b5f4cddcf0afcd0d59b9edcbd1c374d110e68663948327b29c7bc5116d9e7cc17fee5c2b2851fddfe9acf54ff08ed091fc0d5894cf11031ef2c668f2e5eeaa28e77ee449f7632db25c325536f54a53ca326f03498920de14924db7e05ab613db0340af647bf48cb97ba8e5895b79fa445b389540b56234d2e8f86384a1c398b654692a8ebd134368a6b09b41709858248f3bf6dfb84270e53985b792e861bce9fe1f29e556888cc2962e40beedbfbd32e7111b6c96fd431bf3e36d3bb408920acf8152e2dbcf4832fa50e37a352e4fb45b5eecb4192cfe6d8f9743892cb99c4de01e856b7e9b4d0d5b2225c6f469c50f726df20decb8ed0da58e158c72d6fe7b450af6c45e4cdd5ee90ada5fea3a2f2e25dc432cc04f44b8ce1b690e28070d1ac875a25f6c37951955c4440352e220323ffc9a37933aaee87940906429b6263d7fa3f0b26dec260fedf81a0fb696252772e0f3c612aae4090a3b6d80c44baf30240807440aa732f9f2f5b40d6d94ecf8988807c595192df472e89ffff714e29d55fa65ca79373e9d7984f050327a92e921)
(br 247
(pk 8 27 0x5124c5b57dd35e79f0dd0c8642a4b93fbf0214952aa638ceefc0a0df3eb51598ecf33858aa537719c2421873dcc767caba4b901292249ea58b215b90e2217124096dbfca4856a2b06e15a46302f9667c64f724842498631b6cf7267bf7c0aaaea06b873424f7b9f202b3d77127054d0e556ab191598e190140d1bdaa2b2a86496993f7edbf6b6576505ed1488d96b99d31967c920ac13092eefb290fee9d53c9d69052a84f166e4e6a32d0b2c167a4196e1b8d0859eb4ecb3166b61a94f26fdb4461c4c9bf24cdb3e0866f49b62664b7a9a710fabcccdbdd131f7e6f696599f53cd23706e7a116866ca4c769c2973777d)
(pk 8 31 0xb96d1108b69eeba4563b31152fe619c3f7bd66aa3c44aa7816693403b96d9ff4e054ec18082dbdd4fa401db0e1beee4ee7c6643f5b4bba75b3ed3bcc8a6a75846dcb31d72d253cd30e7a26e7cff4547935be51fcc9d691f0df61b527fe42df4a5c2b7b66d91136d422f3d2caeb67d77ea7fb69994f2252eb3e02eb30fb977639088d28e5d665537eb50e1ba3406acdc96d3927acb58de75e5f7197cb4e8c2a7bcc839a309587f66b9db3dc8c0a9e30c33f7f241a3c0a05d54d5c975e6ca9d23db79f016e4aa7123c9f25d474e80c44f6cf6dd4d16cbaf3118f99478bf705b3c466127e7bb1692142cde6899494ffcb5b24aa7bba55264d020dc87e53ce2c59b5253d8514fc644362d9cf73ddc524cb41b1c3170c55495eb6d94444e68c5ce8c5dc90a9))))
(br 191
(br 55
(br 116
(pk 9 30 0x1963b4d99d1bb43982ece6ff6dc6b774dbb382d6acf1db45d4566dc44fa064f19fb2c52f3a7825c8571f047d73d08676730ab425292624f69ecb685d4b12a6cce49e11564b1f33b10156de7e60ad7420b99b4e53bb2d4db85d1ab982e183370abd603666f7fc9f36f5e75ed265568d6248ce969985e32f9fcf1bfd0d6ac151c9661185fd98cd746ef3c3859d82b96de7894c94df30bb2f6349e3e32aabcd37f56f1e3992a80d8498c59f4a4c4ae87df7b07c07375ff1feb4c956c5a666ebaf6bc9fcab02bb5d67f56f51d0c92532ba4acc55af692f853cf893a729c992902a52f2db9c2773c4b7467ea14cf1b90eeb4526085744d3378ff677563ccc46ad1bdf64a68d6f0731f261e316b908b08cd48c3bb5e805f6de99f586b0d6c57bdf67cff14b9705f764cd329d4650fc7aeb27f7a2b686436233da43712b084fc61a2bd9293a395aebef867b6df9e2132c5b36d29cc4967df8f8a74e1f5a146b324a1fa8e0a984efc0bee398bb99b55a86648ad829b775726f8484952aa6ec127dd25fd5)
(pk 9 33 0x9877fc9329318fdb7b480da791fc3016f864275e13cb1ce1cf3bec1dd87cceda3d0842486d0a5d3463110f88cc2928c3b7494dd673049be7d752288fbe0b93f57f09e59cdb3602e530fe9dcbac09e5f6399cc41218d4e7b265ca2e9d9f3874f33c77f3d2e7b37cceb9539607e18ce35f1608d645210f34f5cea9aada5555985df47e638c6ddbc95ac36192e9fb2d8249463307ca7e5577daa079325e34c1078f5be0b06b17d99e6b4458ecfa6c86c1671bfaa07930913425df25c1760bca9ba357874f093a7a938941fb72b00b63a1ab74c123d06ee7318e5244461fec727e4526b09908c708d49d73d2e6e385c6cdd8ef20618ffeb918efecf049aba79825f7fcc84e7ecf87da5f413d505d3f6717f6f0974f1b910b84122b79dbed84df2c756be28d36ede12f34c5ae6bd6dee5cc48f19b087c070caa60b3a7e75263eb05a12118bdb848a1e75db90f4fb5))
(br 79
(br 116
(pk 9 29 0x27e4b782a174d9ec5cd2f967fa9ba5cf66e32fbb68401bd8dcaef3984bcb798b33be8cc4c97437e02bfe0bb4206e0953934db66e66ddedc03134d95c765b42668fdd51a0b8efe5bc6dc2e766df71c3bce6496d8df8fa2b29bad9bbfc6b6853f0dc2c02fff4c86fd368df92cba5f2b8a71be887f8fa29997f4dbb034a6eb66eaf2b924c5af5a6eb3986ff1035bdb2c2e96f25d1f97c371332d058f6ed88aea4136dcae4b2eb6cc8f75e62ef94b6cffa70764931689315827fe824f88b1efd25975b79f136c5b3999ea437753e99b6be3d62674c155eb1e7f1119b165f29815d39a3143705a6e4adbb764c0ad6f7eabcc487e7fda572ac62ffc7c05f6e668fc9262cbaad7c5b7ac24e7da72ac7c26e82c37521e09a0925a76dbac0aababc9f9ed555bdb46756ad29611fe1732e7f85b6cfac7827fecc99627fbf9feae0cd5ebb52f18cf4e135f19ed3fd2c53df36bbe2ba9ebd5)
(pk 8 32 0xacb56175b6df113775b73ecfc1aa6c24d3e3461dbc972947e1b82b1325c2ed39f59cc376deeef531c6d818db03213be4c9f95b6e8fddf8eb03297773e1098e62db72915ad6746d69e2b0ba74efc156ed9cd061b9d9064523f26db02de53e7c85f100fbee5f3c25c2e0929b39806c75a94bad9fcb09b3eda529b658ad9c711091ff51da35d6832484cac126625ed4ebb7e4d300ccf6d960b8acfadba37ed393faf75989e8423d7b0172b69faa1e9f59ed57592e1645130f))
(br 87
(pk 9 35 0xf71363ccc9777476b9b54126a30dc53de60f457fa6b5595df1e93ff7117541988c599d66b66e14a3e9719ea9d484c209b9056978bb11785d99d9665fba5c9a69779885dd0abac2b9d47e15a0c839d77f4229e92b42eb0fa754e6848accc2f319c1b2c8ff71c971bd94f7d33dc319823ff720911bca697c96f310ed856cb3cbdfb04127b6d899079fd9dd7ee43d36516d9e6ded337cf6ffefa7748d0bc6ab62b61bbaa6a2ec12b3d94ec6761799ee974ebbeeb3de18ce9294fa63a8cd50ce1baf427bf1bd25d3c7b92e2372d52fa747bf53989be4cc799e9c2e1fc2177ee8675eeb976555b6721e9956f85da75a70bb4f048c66a32bda8a462e3f5abba1b98f3714bbeee8f406ca86096381b8f99db535b6610ee349205ee405cef1945d81bee3a5c24c3cadbc626f91faa319f76de9fa1a921ce98e693f80f2bab7bbada7848f213820ffa1f78fcc112fb79e1629d0c6aa93dc430d9c127852cfb7e47e2b3186329e6ef23054e9e3485c0bf595cfe2260b0899be5210e7a3f4ee8417c2ecfd09bee6ed3c6e2788ae8e624b6d975e67bb0a68c67618c6721ee9ee61758c2769d79737132918d72c10b1343b27724b1bca70ae8ca1973d630af877a769e839f)
(br 71
(pk 8 24 0x60bdc6091d0aba6c9cc134e622d261cfe994dd235820962c093d7cd29969e3e0d59f3499b0b574cd3d9bbac8dff92f94dd08b16cb8efc44c580de5a8cf7684dc762c1a111b8790b9e4ecaa1521bf46fd361dae2cf27f7e4e68d4b78971346b16cf97d9c097bbca689a5bcbe16754325b6984c597c9732d9b551e0544c3e6123d94aad3cfe0b6847baabbe5f5c9ff39d7825cd32b3887c2786ecd5eeb695ab450d97639e44438e9b136d8ad96f767c160bb39e9c1cc3367d5e5d69c0daa2bd5cba9ff733ebe32ffbcd34be9cd3a5cb553a6afb8be9d6531e34b9670e646e9ef3df1e3d50b1c534c24b884b75e595e38647a9)
(pk 9 27 0x1361e7c4e64fbbbee1ed8b632cea5464ff579989b4bbe5f2730b824acc620b23a8d8b16f49f7e53e65369fa34aa52ced3c2a673042cb0c4c5b1b94b04cfa118bba21090a7b3ec504ee8675247ba8255f3c50cccdf0dccba16892e9d03c7f6e7531982d080d0aa5bc6f0dd3a0929b4f69bbf1b7ee97c6f4db4f2902f25dd875418ed1a9fb71c1e55670a825dd47e9b316b512eeeb16db4c4205f4229d3f69bb36c2d8e108a5aa3986e82e29ee966b9f3dd0cbe0ba759f469fc3d73006a79745d8c5a8c12eba70166b110355e5565f39a698b0cddd65c25a131c0b81756e7331607fdcc31a75efe4dd4d9ee4cd3d502d4dd1a78fed957b734c0ac94a6eebbeeadba0812b357773e6df4e36e0d6d45db4cc7c14e9b548ce9d68477f82db9482cd5cf81f56fb819eed3d472e92d34aa398c53b1a01816ce1267d327f41f7462cff59e24e8eda76a9dfc16841663b9)))))
(br 87
(br 215
(br 132
(pk 8 26 0xae9b8a627a2d8c5ed55b3860c6366267dc7c3d35906be1dae87ba711956e22f87a2d88c7f6c198358b565733b4e1cc475e55f99a70c6648bcc08577159a7e02ab60fff90cd61b88bcc999b00c6b325ee9f87dfeaf0138b84e162d56f3c6705d5cffdb210173156a0e2906be2b05dc8babd5a93f1a7bb6f058880cce233895f72eea6ca786e7be9dfc6087ba62a6cccf6868d1a13dcf7997fbe694190732d3b6cfe6399fa9d4cbcf159fda72fbbf771a6ae65ed7096ac4f6cf55b3ae327bb16d39498e5cddd366f)
(br 145
(pk 4 10 0x6222f3fe0f77cae5f69cfef3)
(pk 9 24 0x24170894f3d2094e0374ef2ab34202430cb4e53c0bdc9fd887a69cde9ecc229ea4acc1a94faf1a16605dfc1ed567ad55fa40c92c06cacf1bc0c9aba4d20b94f20b1089bc96d3ad40cb4f9b6631af6dde9727e8ce44c7dc66056ad287b7106cd6a3792c6336331f20d5d1e2e598d2c4821f1153ad5b6928de75e9ca42cd3cbabe0f664fed3016d8d38aca024b6d8fed3ccdcc7fbd0de99b91feffaa6d98c1c7d3c993ddfda767aada2ad42dd6014797ccf1985ca5a4ce22cb0cab5a6523b16cc76dc519e183d6669d50b18eeee519b48dfa7012fc9768d50c81ec5a79a7b542e5a859a79d76c7cbfe623de79f1ee3372aee62916f4f7929174f7587bfb99be319b64ba40cf529e36b157da8637341bab494a583dab0795cabd2ca22f329e92af5d6e2157ff7319b8c692b6fce238abbaa0d974cf718adc09a78325b8179292cae0b478dba76c411fb56ff79c5cf8b9b3cba5238d78c6ff62eb6df915c67cfa4a3ddb86b67a3f2d61b9251ac1757919c24ae66db8a64acb364263cab571e90cdb0310ad4abf74187ba59817eb12ebc9288cda195f31967a936cd956d3a72e412d253df0ec7a3afdd6a87ed3b4a42c239f61)))
(br 207
(pk 9 32 0x1eaee871bf2cb749444965711b3a0f6d2b2e76cab76acf89d666dcb0188b54968a23277fc4c1efe078c3b4975dd2511b6fdb6be31f703c7a63e45c95e77be3307ae514b72f82a023ffbad59f1093ecb2e443e69921d8b18caba9c4c93746286dba788b24849ba1efd2f92edb362b83e6d94fff4d80fb87d2e5b91eb57515b561d176337f36cd12ecff333d85a78f70696b110dde5351fba908c18d04859df638fe0ad992e0221873fd1e63c30ac05afefc637e924e25d663fcd198f90fe64390ad4dbd3d367634f0b4957c09ab622b1109315cc4c39f0f4ae8ea3108d47b675040210d9a0c38cfcc41211066ddf2faee33f2263ca4878cc24a70ef3e7e99b694e0f0f6b372faee0677d499f9d09e9f060f50fca7a2ef422dc7f7f97d4e8ff68be3e05cbf250e5c8b624f16ca75bbcc3fb4a7a1fc751812d461fc8b4cbfc83b59687fb8e3427bdf07a17cdc96f31930a186e062dbcd96f2220c8f7dbf494cc033d29d8b131d8a7630e08b0354e92b3798b627a781e0b9d3cc21625396b77c967f08489873e2ad9642cf92444be3b77c97bbe9)
(pk 9 28 0x3f5fd5cc1cfdc8994464b12a6fc9ccce1055c254640a9dfb953cd3e909bffba5ae39ee4588ccc4feeb31844cdfe6f34e6b7a54e34ed2447c1c58ff2bfbb3e2644087750488de538c756861efa760ba8ffb6cfdc94ed251192c4a4e7251897a38b5f06f29cbaaf7f82b564798a2b2d6a33ead2e494afe61f32ddd2bbf8b5ab7fb2971cab20b3025733a330fed9a4f706a0aa08dec798b6da725956977f9d63e660fae91466974db599da4534ecc4c2759ccb13551e3f8f8c7ccab5f0f024d3b4ae26832dd72cb368c734f8eeb0e26cb071c2c0aa9db749504db02eaf3a4d1055f3e75678830cc24b6587c45eb605f6a64992267e2ecbbceb195192bb11ade90f17253b68af0e8255ce98806eea78eba12915ee4ea53b8e6382d246283494db15b6411367ddd3790816f5e8c686acdc3e846537e67ecd5e66223c4d7c626f11e9225854a74f)))
(br 207
(br 71
(pk 9 24 0x195a116fb463137511bf576d0dc17c26a9c43715bc98bf701eae0d771cd3d9636fba19c56ef227250cc7d8e33526ab694d566388de47a9bdf228f40b7859973895c22967f55808ae539b7201a5ad0d98afdf79166e4e6638cf49fca626b3ab4136d35faab0fb688cd85c87fb92ddf437fbf536ee5dccc3ebe1334f13792aa6cb784fbfe6452fbcc4404069d6d92dfa86412bb4e7c37c6f8fba8cd5db41a9b14f226db1c3bcfa757a6b73401032b6f245525aa34170c84f3197268cb85eac5b8595cc7da220de447332d54371b6198e62cf41f2313e5cc5bc840b82c9a39d765c98265f68c4a031197205f6ee386e46ab90cf4633dc84a42a5c9fdc2f233f7696d809b8ed2421cc4cbb911ef50f6752e6946a6c04972f999fc53a783c156aa3ce5cbe56ef9eeda7e3182c0c677ab56598fd23b1187734dbaa1db697fdc37c0d945b1d916cb11811302e6735cab82c4e7457cf9940966268a9a9d210ae17018acc72a9fd5d9724f445f4d2731d876c70167cd2170c9a8f61)
(br 203
(pk 7 29 0x8a2231bbf32c7bf58688bab28efc13ee4563af5aa7b05b33fcad6a9b2adfe3e054f61f6defd4dae92c23b66df31988aadf168b08dbdb345ac049f15ad4da6d66bd5acca6bcc2e32c967b669a22fe0248499fa7f114511962543f01134d79c94572ac2e37af9ff9f)
(pk 9 25 0xf99ed3099605b666e26e6f24f066e05470dd3aea1e2241a75b6024183e4ba288b16e26d0a984f471274247b849851a9a8a0bba8acf43d19be7dcc13eae126304fdcf6f325b6dd4dac2fe4567a69c56a26dbf26789aa83fa783bf73089808af547fed4d15a0cba4b3f8061ef1a9d18b83519da714d75927939ab3718c7fcb66f369e27df1afdd9eea02ab23d6a2b6da680d96f236cf5ee23054aaea976dc4d465e621928561669e537ba4a0f2ae7c96f67d34c236fb819b36a1fa744de66175566efd2a8121ebe3f8191b7b514c42e7166312369e188f8dcd5319aa1236c5f3017037c5470dd8f79a34e262c269e966dcd9e6da6ddbf5f278e7c1887fdda25247a6cbeae3878aecf98908971190627c1eae3fba1f9e2f2d9f36b088408090e2ccf7dcf72169e31a37e296dcb1c728c52cffb54d88f5f3292dfc65e7f98db2dfb6331d88d6af72fb08f7397ab6ccc3aa69f9f62d97)))
(pk 8 25 0x3e0f333fbbe3357b8856610ac66c2ae7f67f5fb8de095cda785404fe411f19b894e1bc5114fe026157bcd5f6e4788a3e19fb87cc5bf4e2ef871d5db73fbcd2e43f69c3514a2ba8272c5cd2da77c4fe0f25d1af330da97a8b9f1c4523e44aea0baf5ffb636fee0f7977c83d3cfef336e9767e6c30ed5f057e251bdfad3fba641e7f756a8cd85df25c6306a2bbfdfb55bb7b9df079761f88885a78aee2319fe288acd04be75f303e6c23fe3ffdd36046101cfb1))))))))))
(br 167
(br 107
(br 145
(br 136
(pk 8 19 0x1ae9703dafee7526027fb14318c63f12bb2394e5ab4d3072fcae18ffab50cda8f2911da6027614e5f583e29d775fbe508ec91ee9a6fb5ca5fc1b2613d98ae3178e41b51fe280df7188253532d33889e7f86c98d71b09e57591f08e06b76b21e0a728fb768d590f137cb7da13eb04f6d75997fe8fef0b61b9be31992ad19e596b94d24bff8b567643b931924dcbcf33ccf27d49bd65cc3b665f2fd959e3ff5fbf9)
(br 176
(pk 8 21 0x43f59c784f27cb23e7155933341b0f81530deb7f1fc985696ab2194cd8a07b31b74050e6556c3c56b8e8d33625f8661eae0737955d89464f266646b29591664351b73c3e628a0f3f999be09fe549250c3e4b09ecb6d15d7556cf13315f13f3f07325b3d561f314fc044f2fb8c4bf098f99a683e6fcb277d9457094ea8cbf80e7c5d25d9e5f2fc1a9973ffe32c152289b10e87c962bbf8563ba257f32f7d2655cc12327abafa282a25c74f2f1d88bffe7ba6827691b3a21af813730f03e7bbf9899af9f43af16ca9ad3644611bdd745d3f93b5)
(pk 9 30 0x26925bb09e7d0ea24efb33b9fbe426467b839df02cf97ed21fd34aa772b8749b123f8480b3da5565fe98d3034998e5026ef9de6588350348f37c5a494495ee59f2f97ed2ca556a334d94788ff6a5277cfffe33ef1a6cc66bf648aba0ee8d7f29eb03e1d797ba5c8659f777c3e04daa7514c59897d217e1fb6f695cc825c97cdbc1ba67b9dd3a29629a07323835074c9348c550931ed9bb9722c7fe45a0d83fdf4dca01af17df699047711825b7eb61f406cfc6ca4121d14f78103682621f660fda930965a89fb3ee62cc2d8ad2c7b6f7f3be168f90476eaf24b3de35fa75794b9fcbf5d228f1cdff703b5b2fd4ba8cf52417e88d72894ef7c118257316649c70214c59a11e9077cb23f7ff20b55da93bc9825d4fa1b6964853ee26cc2967fbcdff5ed354035e5ea329592fdadbfa2815593ff790c3522ab947dbf3dccdc126e607598732cc67b4094ef54fcef33025f0f)))
(br 121
(br 116
(pk 8 23 0x559ffbc12aca8e8d4fc0b15ac94d764c29abd704e464cbd68373c427fe5cc1f5e4b046165a02c1a4fdfe4ca424c10351bfad86564a465d7df121098acff3f9ecb8b7e92df1b996b0352502ebd3c465dbe6241d3c450c92e51759fbae09f23240f5f1995b5c469f8b5e4820bfa77329b20798848cc42f6ae288b5a7bfc139f0f2273595f8fc53e39db197c58210b2fbd1a7d6846b3d88c12ba72e6f8bf3f0175bf5ae1e2ff294f17911943df1a8dfe1e27b21ad3c275e1379522133ec42b61cf)
(pk 8 28 0x30bfc26a5cd3b2da0f47a299604cb6256e7eb8563e23af47fab5a14ebbcbe4b4d15d85e59e6b9fd36c99e1afbc2cac19661feb7accf984fef25f11d653476cfaf18ccfae9a67f6b9998b69979ea267c13a911cd4e9693f7b145e5d5344e2ceb9ab35153a0927ed7cf523fb5e3f35da8c627f613acfef6591397db7e6261daff35d47010f1ecfe9760553f1694db4b73b9145f614d6b924150da4a991bd8ce9e26d913b30a45361da15854ad893eac84bb616224848a7e2711894cd2746cd52d578a54716810af5c2bcf0b2666eed3194afb678ce75642ccfd725c0e6499f5a7d0aceec1752e622c2dede4db966b9ecc73e7950931195dfa6ff7c69eb31a6f9ed9eea5721))
(br 175
(br 103
(pk 7 19 0x6ba36d5b4d75df27b25dd61f19f9acb4cb4a1a892c043de91bdfe99259a4eccb29da9fe0485aaef82b13d33ff491e21bf556b613da7952efe79b45a90a484397e39949621130123dd6ad25cf6d577c8c1474e68f405cb92daa5a0f)
(br 97
(pk 7 23 0x3a191a2394dd7ae7f6d5d1756e998f7670cd6ead326ba592324611968d67ba6bbc1c51ead503d1ebe48cf7c6d9a6245955feaf7592c7f125751a621f17c9b3eebd7384a2cceb794796b0ddf0102cb4f7dd9efddca77de4fd0107fb95d9f9e20bebbb45dcb78b3dd2c5b7fbbe23b3e5533cf)
(pk 9 30 0xf24972e5f679d269931c92484cf4783d67ffbaca2daf66d7bc7e67d78509474dee7d35188dcbbad1fb495823dff9e2fb21622b288983d13a4933269858264dfe993e1b2586e90bdc275bc99379eebe2f87a2456d577dbe2e899991c25bf58fd74318c47312aa71c9f1fd45eeaf7fbaf3e6588c2375f5b5f60695c721b7f8f4fa45b2fb9ae42991afe4cbf707885826bb8dde31a695d980ab3d208e6a7c4b9aef3955466217b26b5c9994475cd46d407caad2b9553f77dde4915ce45fbecc4f7d0b7cca7a7be590d09ba7b9d9ae26efa64f33574b985a34629a16bd74b9987ad7f735ccff41f4f8985af5d940d511af94cd349f6dd78baf7911c512db504b5a98e5334d03a64844ffc3f97c3eda0f90876ccab1cfdde5fe2699751775c043c11bc88e2d3fdabac4dfe28aee7c5d77455017effa7eef88ecfe784266512dddf67bac5ad5014cb683c0e3c4caff3107aad1a7b2088ed5011681db442cf75a3c4b94431e56ab3d5e0f078b302cb5d63519303ffddf2be1)))
(br 181
(pk 8 25 0x11e5d67b7604ad4367d0e3b52dc5a35a1997078e7f977cc25a9ebbc8fd1e184753f23ddf1cbbc5a465f665cbef3dbb4504a748d2d73507bc75226dae9e01aeb6ba60dafb8bae1621911a5a92ed46c8deead70a906c3c24a9aec5f652b175ee2b609053a0e9a16a7cf1f3cfab98f41229478dda3f4f0b3bc928ad27526b61f3128a19a7beafad44356a3a139a299d1d784e4326be5139edf908f63b2dcbe2fa3d1aeb22ae9dec41e1cdd4479586dbbcb264b71587d9a7b60a7eaf06a53b54e8f5e398748b52e864d6dee5f06ccba4abb4d67ae64f858c3a6e8aef876fc7a7d149089fcb7514a3c53e43ad3a1)
(pk 8 44 0x188525124f3518a1aa7949eeb0703ea425e40d2aae8c6314e9084f4f692b94c3e6602862316c76eb3fbaa3f5aa74f642434a25fb05341577d3f248ac87eba5a8eb4c21aab2518e909858659618b2eefc15435ab90995743aa4b5eaee8ad9677e7d21bc23fb4c7197412319044767b55df01457f89c519a4f3e38c02d89df90d53cf6e143f65b3e4d555d15d176cb6521d084cee19fef49ed3d0fc920916a431bf1322489212f97e2734f572adc3f0486596d221ebbdf3e7977cee5a97c2c5d07af148be56ae7a788dfc6b3d92e21085881967c24d3c2cd75d03a3c50bada7ad4a21f012fcebaf4d10989e90c92caaf038fe163d2d21819f709312565acc8be0d18aa8bfb7eead546fc048df8495a77fb99b2e0a874b50d5966b7a4efd730f)))))
(br 111
(br 179
(pk 8 27 0x10c8fab38999eca2b711f968d084377748ec1419be652dcad126d28a2bba5a21a3e74035e436b9c4cc3cb24c4e5791e66ca427b25ca2c78b42d3d6d25d936e3247e4d23216ea98f0f16eef8a6d62c13969de47c307a0e1caf169be4792e2b136a8353d89caaef18d1bf9d1d21f440eeaacacb4d8745a8df9a8c1aed32e2757bfda784843ea83cb7e4b0486cb42d5b84f57b5c4ef216434dabbbe59f7)
(br 99
(pk 9 23 0x21d95d48213afeca8f2b469ec4382f0cc21b652100c3a86434bb0404df3cc68d6d13dc18218726ef8130ba1f6a2bfd74cb0997dada285c46318acf65b84f0e43cebcabc27df3f7ec1b903c32f1f82787dcaf304ad5c08406ba2b2883c9f9b6a827aaefc391e0a5f525d2b11c1e1dbffdc3b6ba914e0808c65f2677e2b2d62b6434b75d7aa5cf95783765d103dbe23f37d97ee26131bb0536421086e0266510789bd934ba2b1d0aaa5e404b77b973d61bb5ccc8696b5796e9bfdf1ae4ddf11b5b2b82ec7e4f0404376537cb710b44b5abc2e3365a3c4185c519b0e1d97321876447954b7259ed951a78fa9e3f726c3da69a758f8ebf77525da656158b623fc6096ba7598f602ca1f6999867ae562132d9ff2293c407dd36d74d264d6511e17131d20d14cc4c57e41e20f123bfd3a66fd41bdfbe6b98b35cc58ef29edfa213df9bb04278cc3d0e1d4d5377)
(pk 9 25 0x3dc12b97da04a6ae90f0c087280a0fdec85f4db25a59d50742c63cccfe87f719bdc087cdbfa437bf5a690c85e3bb887069a61478f7bb91e8643c1a6c6c1bf27be9e31e4d34461f309f4371ef7c8734d360fbb90cede5df03faabcf6576d5d1708cc84c658f16abde4173db9aa250e8aefae97db1f361e2359541ea5129f9f43714c381e5a1df09135e0dcde7370ab98a57c9b0aa77ae1f56f079be3788694853d92eeb3303c5af5eee2edcc65af2126cb77511f350421587b3ee4310536125080857d5120b9ecd53b30a3c07afb0dcfb36412fedd5c0b0ad8211eaabd5ee443c324648f048788b601aa8d67b16c1b2887ef93227a91f9322613450a132123824874643c423f4c9378d8f23a280d35be0f269983c4c1256d72d6754790ffeee05c610123d3f4d7509e10bb96bbe020fda0eaef123182878bc613e175bfcc25103f442bf1ddd2ee8fd50ce0c76efbc62d5705f2091cefb6ee1389ecc2eeaaa6b68075ed716930abdf079be478dd3bb1433d50b01b2f90d6d30bbfaa2b3dabc9bbab72bdc87b1543602037e9be211d9ee642ba321bf38fdf03510ae2c3daac1847ff21f8c66b583dae4547ddd5ed3cb9d)))
(br 99
(br 145
(br 136
(pk 9 22 0x3052fab3e1f75aac1e31ff3fd1aea75569ed1ab20f0d8f10255807ff5c0212e0da7d535825b997fe56e7c767b4789735ed5fe8a35f92d4046296ad16cd123a743a9b94abf1948c5465d493ae0f8372e3135b691e9756a0dd565b41e0f1d7cb15cc5b4044e06ca1a60d8b310d691f11e7602adba5ec667b5223dfe56cd013de7c5699e5f912e6586d1a1f62f2d10e8ceb4521e72ef76b0cfd1328fd711aa49802a47c9b4b08e56c47ab9af9f3494ff8a669967f90fc3337e695b9e38af16717539bc195641c552c4b9a4a2764130672d82d715b25fce79b7b491504061cd9f0549f3ccd887ee2c4ae137f7551d64a3213c639eb2ca9bd71bb62da9631335a9481ab2b988e41fd2286cccf60a9173e2b5499ebac87c0964ab2394878a4fe09ebf7)
(br 176
(br 142
(pk 7 25 0x272c560266c9fdaf53302a2b31698d078d90e827b50dd45558ad3f1da37c812b57983274ebff721fc0f3e07bfc08d3cdf290d4709ff0e84f16c969a4f99b6b1eb51383c36625d595b8574d8d69a2769ea0f316d2e918098369236d4b5ca16f3e330f4df907e44738b32d8f2dc464bad7c620d2f9e78c122b2dd72234683c68c99b2b3f5a32e1a9)
(pk 9 30 0x9b0f95ccd8c83f95a4a8d470ca02434278279399b1091e23fad76253295b2e69205704f70f093ef37e652d8fb46403e304e18b18bcbdbca79982a96f62312dc6e6d3782787fba7e2be0a6a754996efb3ef7b909b0943336569628acfb04a41ffe5a8fecb5f0dda87884f138a4b5a4f8d56a6fc5f65a320afb95a27e86fb87ca5149ef6a2b4e818a7ad5bc5d6507b881f633215ff9fe9714f228489db5d6ccf733d2b914ad41fe321a8c94e7d6b0ba49f76925c4d36b51eea5a7c6eaca464cad4ab1252d3c4535bee2d997fc4631134ef7c270faca0da59f16d564b63d36094c81127a8c4c582eb9a75bb5a92597e33dc1f2bb96f8a4744b99bdccbda0649c5cd9b106f482a5a89e5a99d904f6a09e6f65badfe51f4a0c8362e5e6c4966c13ed44e3a4db4d58aeab2189d990d562790eb43addbbe9a5659cf98f294c9922322dad9978ca8e59ad58ac539f09eb56ec9f9))
(pk 9 34 0x36c7acb7c8b01939a6c827bb119ef1c5f2012e39ef7a78f29efd43a63cf23c7be79b93dd14ac98c78122bc86c5732cc331b9bf117dc7c9602a2fd96967fa35b0df417577dad839aa8749d363dc98f92f691ecf95e8c81e3b4dba68a557f05f8a5df7b508e453166d27b650fc308be3f72fa74122d9043e2fe78b8e1d77cfefd4e2c8cb278edd955361d4302bade3c2797cfd63dfcd6cfe551f3f55c8f0f33c24b15df29ec5acb425505427a8fee9903e1bf43724a75cdce24b1efb4e24b7eb3d7d9f2ba91e3266fa8ebd0f9b7be527b2b84f67c4eca67341e208e7f7efb9ee4cfd292f9fc3714fd413be63036a40a6c8a23f184f484e69ee021b4ea6a2dced2583c55c8ab936bf82ab21b4947fd6c92e909e5725ccf582b0f67cfe62554d9ed94464b899fb96b5ff)))
(br 121
(br 116
(pk 9 23 0x15a698498b5cc1ba388eab0136b12481412ae034471f28ead4181a9b2a356f0111d57a107d36da715f2c95abe4fb699949fd441fff2cd401fe66c325c586c472a5147d7eec949bb25e2a46d272a54d87c0589ec1dd92ccd8528e46f7d7ca3825fe27c2abd15045924824569ccb8b57a1cf66270a0944073e337918b52872a9e63f6e38ace1b9be20209152a73156bc49450a9e2ca958882b2538c8f293a10b261acbea3ba9e3c956705a10ada49df9d6f611d55feaf7095cf8dcc577f87bba148dcb2f4ab0e688488bd643f0a826d70b2d1a9736a8ae8df0789d585c2ff095278dfd0a3f1072cad434c162c4fc042412ab5e347e5cc1382e5d1a04f5872e67f86523226553255a8d6850e764d95eaa069b6b46fe327776fd829193161406e7c750947ec43febc2b5cb580d911fe0bd86b0523fc1307440b23237bfc9255312ba921)
(br 134
(pk 7 26 0x32ceb5257a5d7a2df3e6b324054b422b18b60fc50ee18d6232ad5cc129b52e6085c0676bfcc59f69fd4c1438198263ae2906524dc76328765af554d55cd3f3880dec98c4e5d4858cf925209ae3af43e5309f69f7e660dd0159a9255a31998327d6bb42e10b659309f370f64e1c0d6df95e74df)
(pk 9 28 0x18c9991a4e91a8f1e3ae55ce384ebcad993efc9f9dd83576ad61099244e6daf11cd135fe28f208c65625c4ffc2de34d155b16cb760d5e3580832016fa748435c86342b35b3e0b064a29609e58979f034c42ad2e27b60c47208c64da347c47f584d654429fae23b300c42476d3304828155525264780633f9ba4f9b842499b1ae4d560335842cfb7d8202930c96b26cad8060d610ce0cec1996c2123930866cae41a3c12043b1249b024c3c186ade2c9f51c3edc7791af477f2607a3c0d07bfd729e069be19a91e7fab83343d65adfa4b23fc118cafa83c48fc4faae8972ce5bfdd675a3ccca514b715abc2358d5975fe3fce8c54f2490e565b8049fd7ca2a74b7c11d94abc164cb5ab669ec5f314508fe353f11ab548f7e78b0b59620e2f71c238cd8c23337bac446ad18da16895556c192fb04929d70e594711dfc9b21d44be414340c8503cc4b3a794b6833523959310ecc67788342906b2e2f12bdbf1fead668f0ac55ff2588fabeb1241eff31455732c13cb7c4633fc69e30226f8e8e0914de89c27645605ff25862142515b0924eb5b7e069fa9b0125945651bd64ebd9bf9fd5)))
(br 175
(br 136
(pk 9 28 0x33e1d947a9ad7609ef0d78cdbdd9f5a96e0b795195fa41e2c4a3e4d4135d36147256abc745d4b21a6d6b32684547a5eec467e94781aee7efc22679b9efc247e599a9c27bf9da1d96e9a35b2b05248721a6d4728ad456c72e134fcf99ab289bac0de1eda4fbbb335699275cdda3cdf25c683f7ae1fa658694472273350e96eda04cf8a20a9b1a18d6334766f872056a41f08998c430fc7e5ccc6d365ad43b9972eca478096a961dfbb3c47f73659943e5129dab3ed32d5066367f09ae9a4b7ba0d823b4e2c1721adf08f9fa0c1ee169993cb5dcdee6fbc62387086b5d88092c56de4f7ec123d9e3bd46d79d73aa1da53735cb8d6f1c034b2341a5cf1921d1e7087d3f0673cf73873c36c65e5a56e7b89be63f8620a3f5cda38277536cf99fa4cd6b5e0c76a5bb2cb9fba0d9f3dc7ca692708f4529faae13c361f6d3374de6b93652586fb50b8b5fd6d27da6835e8e40d0ce0ca6961c8f96b5e2ab4f67e7c4e647cd8e8f75a8ebe6683f8594cfc357b71cafd72595e0b787d3252816f47b6a6c29561f052995ca3da905b72a532e1b32fb96a967543582036640dfdd6ed29b6f90e65a3dc2390325)
(br 142
(pk 7 23 0xfd55956c9f25d3c9cdb4fe557912e8c99ea41b5accf9b1ff0d31fa66093794e47ee1ac7a353f6edd5b57cdb6a32c946b8e47ae69d539b829a7556acc5582bae0a1e34f66cfbd869cde58288e9c77f8ad6a97)
(pk 9 33 0x1aeca0369862386d472e696310949f36fe8d30d2e35d2e476a655217d25fd4d7092c475a34f861b018255cdc2af4d68bd8d61cc6b0d558e13965292fa35442febae63fa8e68598aeaaad2088e79da7b35db79a17f5688e1b20af4f6497f4af1f0a43295465e35bc7fff03cd10ada7f5107d3e78c7b3ff42cc7f1f27c4b5bab7a1b6fd1a1cee6d36a6b87f1fe12d66ba8a5c31d74fd5bdc4a1cc8b28fcdcf6dc5bfca2ad3fee797dc4d2986d8f0fda96aa4c5b5e2cf7ad558b62b11c9936d30e578118b0297c56990d932b98b4ea82bd526e9e6367bbeeb1df2675c88caf4ae7f22d4708ff4963ba15f59b7a9f71355eb9e5d675ed29b5f2c130ac4148a777efaf5e28fe5af34d7131f07de52e47e64f119254ae6393dfc67e91cf7621eec5e63f67f53a9d6e65ba7ebd652b35c7fca5f130344731b50ecc6a25782988c54d329a239057ac79eea3b8595ae5b9a1b993098f8c67b25c4f0fbff74dff0624fa8cbab35c2a8eff56ff7439ec630f5d132a2af1447ff7d769eff69333d)))
(br 181
(br 85
(br 225
(pk 8 27 0x1ae339a66173717869eef1048abd79b0871912e0d2e6a2450204b1628e8abc45bc5561e08555ae2328ce851eaba008973347de25168abf3c25e1999ec059f8211c61556babc0499c23f95c778e1910d5b8c5c7edd81bee11c8f297c404c2c115b4467155e26135d23ff743eb0d84cc5a0c2b0c84ed4121b0fa42b7075be60827df48d3d65511c961b69b1e9d138743ef7332889ea83e23ef835c775c31063bae432949a630aee6358d3098d11d9e3d13010db5496ef81262fdc0f076d74805ee216e38322f48f097bf8e7bb7ccdaad3c0bc7eefadf5b)
(pk 8 27 0x7efc4f6a5aa2a086cbc4f5adb32d748518734868f0d65ccdbf866266e9d0eb4eb8562399a28f47c318a30f45d61847b0ebc7efd2c215cd564b63d3a52d6da4083376dfb311599087ca21e1fbfb55d2ac7504b09060461d3b7e1f6b8a2099a4da4f02e09c648d5d47f37e3fa6a0c9d1083c8f860e98f6656eb3ae921c68ccd7823323c630b32fbe7530bbeb52635c84215130809b7a3d155a6e2d2e41ae6cc5cc840d2665949368f63c96e10f8088fd31a0b77dd79e02c3ccf541f331e32119c3016aab4cdc21ea109302de5cc8574219e210b7caf09d9cdf8424dfb30f945ae1e2e6129b7ebaeac1cf77c16bdf7))
(br 142
(pk 7 21 0x8a83eb02e56529152e6ba98129dab92b5b208172131384c4a788e7b4d84297dc58a584b6097e8a53fb1eea4115f09ed820f63cfeea476a9c35aab6b641b12594f6645d0936fdf81216b569)
(br 105
(pk 6 23 0x52272ffbb427d01b1924a64174d4eb04727be782574525c704d7474df1480da14d60bc826d45f664169)
(br 215
(pk 8 28 0x432d77161725cefcdc5f556aacaa2d92c046b46b55eecacf048f7756501a1a372c87ecf049258a6feec9bf5b9176e82e53c70b307a192daedba29514e192c1819d324b6a11d97c2397bb2a1aac8315b74a7b4c658a7bb05da7a3fe1065dfb5b5a86ccdd3602f5fa4d6f0443b5692882506f7f24232f84f6b56e2cf2ea420925deeba07432d52e98c1c9eec785a5a618f5b5a8cfdc5bdc5631cdf96b97426bf7c455d5f0dc590fb978da8cf5b15b55df523bf18c566169ed6dee2ea977cdf69eb)
(pk 9 33 0xb5d6c21861195825aa10879e72c6b16cbab9bbe5f01b34425afeb5ca596024b4da28de9d67b55df33d7474d26e97cf7f1ca2325523f10f09c30fc217b9e86407aa92ccc05140ce9a4f2281253ee029a53d3669e9335ac6b69d0cad4563910dcb249e9ccd6d6e833bf4db4c6fcd6d35fa2b4526da94f0da0d361279ad847b51ad96432b1ae8aa61e695ac6f5692c5b5cddf2f824f0dcb78239992d8f3f82a4fb54120f6ed37c2cb4b784f0677e2b695ab04b72a908c82fe52e9d1eb3d36094cb7b5279dfb4f1196aa2430333d755a4e932778421ca6f846a46325847df6a8e914d37093b54df2a83d3a77e2b0b37c7a5bd6b02b27e10541eb514cdb04219d2f5df95424f04cb5cb2dc12055c2d35a85c8ef73908d6abf788df2eb8496d76a97d062b07e8843b512c847455f735bd108ddf9ae1e27f84eb6609af)))))
(br 187
(pk 9 26 0x7621909775c2febda80cf62ea899842c22363f0a2bcd0cb1d80d078c9443721cf20c1928ce9a7b5c47996f70f0105c33d9aedf1eaad9e23c7a022b37dee574b81e3e22a3da7b08cef4d75d26a8c38cd969b208c6af5ebdc0fb54d288087f481605ae88729feaf5cc66e5f7905288a28ad3d9668a785b3775049048f1e8c620aee7c23ba9043e026653cc20b8fdfe790eaa14e5e7cb5d3c27823e79090e03c27be505266ba1c7a4bf7ccb668acba3c6f6525bfdc438e78f46f11a2ee2d3a10b488d3204cfe6e0a38cd0430c05aeff652909d85f11182b4faf21959a7b3f6a35d975d1759e4f9858f15a6c3e0a52b56b9980a88d082b44bb1fb19316630a785c06378c6510f35d14cc9769010f9461c187a88c18e690e7d1404b745db49eda7b5c1e4ddf33c4c2c749923dfe3d15b3e573334f61d5)
(pk 8 32 0x1afc79f13d718cdf11c1d2b3cf580b29ed06067dcf7d13c834cb88f43651cbdd6e6be84efc479255cd74b8ab5e1f308134d27caf9e1d32e4b3f9dd0aaa3187ce5c3e99055d0160a1d839e4cb16eb41bba87e01dbf0500a1e7c53fdcfe3187ccf67d7423f3d972bde267f533c4c4743f4cba87c63684af94876f852870d925559f3169a024b05af1cae64279197af23d04cf178ae9ed4f089aea2397d754425c4662cff253d89951b288e5132fa4cfb6f11c96fd432689ab49665cc590874efcca23bf4c24b430ff533eba4110545a45d57349cda9ee0127ab9971591eaf27345db9ab8493af14aa1c61853d80c82c949814e453aa2fa8b4baae61e09))))))
(br 179
(br 134
(pk 1 0 0x13)
(br 51
(pk 9 27 0x45aeeeec232e6e04a49948ccc4de4458a2ab7d2efae3933873b9b75f85fbebf8a21a8f4160e6273e13c2391ea6049cdd23287334c945b5aefa13daa2629e1a82d880573efb642622f696845edfac82ddd55021cf82ccbacb1678ee49084b767aade769948c4d0c7b6d4477580ccc57d455b1ed7db8210877da4cdb8d090b3d8e89b416a78428f27e6bf91088eee5fb5429b2e720498fda5bad8cc6be7d65d666752321e6da28f168e477288a2af16ed0f4a3aa3fb5c99673c16a8859363baacceee4dacabc7af1945b44f2c15fb7e4b60d5c38a7641fd72ca3c6bc3cd964d747abdb7524d75789bf924f4b80bdaa34774db3d972bc24b2c47128e7c9b3f899c8bf6ba6eee432de32c4356436618b38a9b265a2b5091cbb3b201263339059b4a7aa36f0d64b43916bcb55443c6535fba539b05cfecf82c5a663d27)
(br 59
(pk 7 19 0x5dc09f36bae613aa89e6347736823ebe48421af049090d419a8de30af4de3a1d5f9e67e88429d05d7aaf26c251e105f5882c15e7b5d0e212a925a213c8fb225bfc772987dd68abd68abcc247989e8d728bc91fe9f50f0f4b4f1cab0f23d77d5)
(br 43
(pk 8 27 0x5105baa4d96d6cd36578e4b3ed9678fef1f29995bc6ee84f29a253a263905d9eb2d3288ffadeb8a2b247689ad8ab658996bc3bacb9b68a759e0b84f29abccd13aeeb3098acb4d1e23f3e11f5e534d0f99944920b955a22d07824d31691f641a9e8bbcd938a665bf8ee8a9b1975c4b9c8cf3caa534792421d8b9b2732ccf6547f51fd35d73e3ece8fa23e6c2423dc461ab0fb3e5133238cf7513f92dd3af88b7cab269aa809849886878facf1c84f0e09af05cd76787c1eb3ad8cfa9e3d2aa5bd36cb6223c8bb67ebcfe0f1276fd648bb0b876aa21c32124d83eee2aabd8430e5f51f4a7954774db118b135dd9f05c9fc721)
(pk 9 27 0x857da1bf04b7696f0583be5f1c210af688eee658e43c439c156aee2bcf3c710a8b545a6b64ff4c3c21bfd082c0fcb3d056c8446bb8f7c610876cf21acb437e2d6ed2de9bf210ed0b80a2edcb817393106a03262421255e7c0bb3e3947827e66cca061f31d77fa69ecf2cd17633b525c05d69b13b233e9cc774db69ecf24de3cb05809ca04eba93d82cf47ef1ddcca463f99fe5ae6f8982c72a22890c2e1e1cea8a796be8654347e06bcc48df3184f20e982d2de393684b769b4904359f7521058b446fa492ab4c27b5aa02e42d5510a21767ed41ff6c941a955aa536b61e0936892b6cfc16ed397d2981bf3136b2c35058da93a10c816ee8994cdf018ad9ba668dfb6e620d4aa189eb4dade7c5b9444be8aeef3a2ee76625333871e39b21a2b1ebfdd6615aab7998b5e4bb9327)))))
(br 187
(br 51
(pk 8 25 0x2bc3b824d3d6aeb0f5c9b0205dd47c51450f3aa188a9db50f2dd5e9a028d66cc8f259c556d14d88ca2ff0180abd84450e385d364205ccbc185d873bf72e0369e5096e1f30997289988a172163f3cc7aa88b0e3a86abad12dc04424c26cf3c853f42e4b29b28ab37e4341b3ca7a79adb2e3d01b24321809978d2d04b84a7ef1b2e612b4cc5b0e5b9388c633bf44bc618f4f4fcb7b5052d6685ba37e23b51bd9e0a9b23205c0ba80fd79b4e8cbd279a7c5d90eea4c87b21903f5405fc94bf49a1262d3a3d30b3c21ff689fe13cf25a68f48a639f851f2cab532e6129e3d67a25a28ac7c31fd14c255873cb289938cb9e26a3253c97a788b351e2acf6bc5a4502d5cf804cf4181858d7f3df)
(pk 8 27 0x1d4ba31808b5351403d4355595414c3ad9440d73c0d7c6862165cebc683295a93807232232883c0b966e5533cf4835ba8bb09e3f65ccbed774a94053414823782a53d062621b2d6e090b8eeeafa5a81765d1bf2ae53ccd85acfc2507cdc07b0df66abcc204e7847fe96f02aa8084c8626534db45fa4792f15d58f1693a1f3e1c4a139f4d025973ccf9445a9cccfaaa93d1763bb683fc7156c88f07ea8a261298ac3e66d71683c4d6ba7826dbc8fea9b0794f0354d4682eb3ae6523a28ff7e0486ad746dab0812045d3a8093cf098256e4d34fcf05e0c08f66e5510827ab3e74590fd5c64cfa0cd52616118b7f3df))
(pk 8 25 0x1ced65c7a8ccbc9fb59427d936a9e596d77e26a6e6fcff9f369dc0bad48b9f3d2192cc2022d03b57915a6cc21f7580c5a3b8e59f1e9444d248d7924aa85d0bbc939148ccb3f9673f4f199156ae17921130f8f45ad3c24b5168588fd532bc610a488eee13ef8a60b66a1808e75b3543c5ac5353ae41afc279f19f2147bbe34d3416aa5f9e90e0f6621b3c77d6c395505078addf1ed784249433548dd506432b2a8cff40b29a0d85df0aa2b0361c167bb45aed09ed567c127828eedbf24a72ff5789cbaef9072c719253f45bc721223d120f33eb513d76ab68a7a8a4cc13ad82cad10a1de34135c8d95dfbb8230bb3e5267b5592eeb6e2b33f965133e2b0305995b7bb825df7d9d))))))
(br 111
(br 175
(br 92
(br 158
(pk 9 26 0x3490fbdd6755144f79f4161b790e62d1d92ec51eb18d868f597ce168e8ff0e39ddf759164b11aa2fec7219e839f4d8e3b01e3d1f86e2b43bad2edfe52896aadceb4d16aa9df05968dedaf2cca40bf56de277352689f395422f57adfe5719f7b6e512233130a8bc5d6dbcaa41638cfbe57259d66a24155eb6eff2fc3ad528b9a85234a417ee1428de705cb72a9e3a96dc2396249bc3a1589a5149566e8686c398e75b8092d1761b6dd9cca6f13195bacb00ced1bde739cdf042a7796ecba1c0b7de8684f5e88cf7378ff93daa15edceb0d92ed16335736afc265faa84db721bad125551792b97e1284c2a7396a08cdd36fd644cbf23b16bdcaa73934382b868a273d76cb6dc5aeb1bccbbe81285bb8278632b118238f6611ff19a85dd28b6eef0dc7ace39d8eee89828ded6dde43d231d6b6dccef711d719c33932a369387c598fce16d7e1b97bee0b6369625edcff18d7a7f054fe698fd700dae02ff2fd86c321)
(pk 8 30 0x745b0c7b35e1a25cdd8e31f9cf4baefa6c19f56bbbd56ba6fa7e521ff71dd2d21a1d7b94ea8143ebd2639d0dded3055b757a688c5beabdc7bdd34a3c9623bbe1b2fcaeeb0213ff6884eee36f5666af3fb1e576898e862b69b492daa9a1f6baf88466d718e2971b687cce8fcc74fc3350ff3d5b1e1ba99ba7336d64f29c46dbc3eba15bdd3fef174a70e98fae0af18b64d5e3f908cebae73bd8e0ab4eac4626aee3d93c0bb716c9afe69ef1c6cf769ede4d116d64f38dae7f16cc7663f8f95643d4bf3dcc7738855e04d3573a99d0e7a13d111627d60988719608b65faf5a25e27b8506a65c829918c467b1df7837d67b812ba1cb79b0f736bbc32bb432eb447a6391ce7d2d551))
(br 173
(br 179
(pk 4 9 0x7f0792ec16dc5186d568bdddf)
(pk 9 29 0xf2d9bbdd9d450daa5741bbe09b05d50d9c679a33968155ca2d7db319638f74d26dbc47139fd7a8324bf496d36dddf2bae84ca2970b9eaa257419fddf31c7ceb78cdbef811fc13775b51271b1e65dfa553f96e78fddd6576dcb5b3eb9257a23b4c67d579010f0d3bbab371f0a6eeaf2ab2e527c6b192082ae45b259998eefbcddd6d974f763cfe0f2f17b8c623af4cc83470a4fbbfb8a282ce6dbae43731c5b9903fba31feeba04adbeb3ab1e1f2dda786ed72935bc1ef8a20dd8e4589d8f024cdb0571aa3346dc3726bd5792c0372f36896eef949752e02ed85663a8c317202069fdee1b96e6f93d517572bb98e65d8cabde6024b92cbb8fa6bbef7de31e4c23867b4a29f89f6fc0d199698f7f19abbf76cf6af36c087c01b9ee912d6c6f69bf4f606954a2af11c5af257436a878cc4d3f2b87d5ed72b369e5ae4db6a4d77d2bb1c59ec044e3df744b8f18d1441a77fdd327913b38b7bec1e22642792d0b5a8c77bce99a8d051f84dfc972322717344e7f2588eefae938b3dc7c27abd63a9376931089daaef92e7f5792c3e758118f26bafd0b7ba133fabcaef2ea02d50f9e214634ae665d5792d56dae210e2d7d99c4e2d77de4ff73e7))
(br 182
(pk 9 29 0x863fba92fa48f5c9e82844f265254a5b89d9cef412e4425578e4173713b6e87a212095c4e50e9b7c27ae0ce13c991fd43e872921e997e272de46477f523c5ad746af4a940d1395c578228fde0359d8f20cd8153641296997e1f3d89c1295d7414204b564ce32e9edae4f18d24656e86a227149bee16b89396ef13974331e82ce323cba2db9a19585dcada6356ef1d1fe9f3822c79338c8da4cecb297573a7e1b8dec34e7b92e66d44bf2bbbc3e86479fc4e333395ea863ae74c1f5dff34c1865f7a1ca156f7ed59165ad8697e577f87d36862d5793e47bccaf214189c097a226b1ae7bdd0ff334588c52b0d0e8adf797279ddcbf38d4497059f435bcd5c37348a2df15832bd1ebcaada0da463cb0dfbc461d2fc167d639960bb4eb9e118e3313da77f8d62725d6e692d0b59ca434e9a897e4fb0d1089e3a65ff91b378d2d23f5706ffcef6f8f4c7eb8a2ccf8f085a6b1393f0b1be97e71be37d7d9e59dce3b69258aefe71f5058b488fe2d870ae4ff9dde435a4fe451a77d6f0b53f0a8622c4fcc273d06fbb8e343872970ae43aa3abb611775afdf)
(br 191
(pk 8 25 0x6b85e3de18fdc76dee5cdc6fa842cebb95dee0d96ed87c33ddc93aa058dcef3d3bccebbc30f5b6bf23c26ba0ff7475db35c3c471e8b5a25d17499dfc213b91b7dfaa78fee13ef8821bbb9aae6e6dfbf5b2e59ccb9ef80c86b9a97ef75ddc27d8fc632bf0db4ae5b73e86eae3e86ec70b9df6a98e4db7291dae6358c6fd7fbbe4b11cefed8f4973df7906a103eef2e92ea44db7f71d49bdd442646fbb6cfa50f351f4c7d236c6e7d7baef0cf7119ec631dbc8c675fa9b6f1c2e2e8dc9677ea82927b7df1d7ae0c6dc3fba774f4cb608eb3cf1)
(pk 9 25 0x6d88ffab5c136592ef8892dfea1c5ed9d51fa2ef6e7b1addd0dfbc57d504f5daa2d79579fc4e57337e92dfef7e71eea2bf1efce7a0de1ccb39d8f0c8f0f5742d348dc32fc37517f827bbc3c6dc36736c4cd6c640f18e212257fed8887d5c21eaee9747a2b973ded323cbf1ebadb62d0207c19d6963ae91093e7f61a266d3fa0c3cccba31d4447f588f5bb6f5c831328847025d69ed729cd7e136e261b2100e88bf3d0cfbc7a876ba3f0f08887ba47e9fb4f6d035dd78e737572d3c716843ddd3ee708e1f72ee4da6d15c84f548f39b8d842478dc7bddf19ef0996cea630edf40def16730d9272c1b9f79a84f37e6f1ee10f0f7874f30cae390d972fc920ee5a6fdab1a3dcf6836b80bc8745b996327bb39a4cfd4672bed8af82125417599d302de4b32b9263d6af79df1a0a8c1b95dc96571e8c67d0dd7a5bedcdb7583c7ad7867ba3f6dd2e4399d7fad85c183b6acddd46f2492dc2d38776809d53372d3dae172086f3d0dec773bbad3df)))))
(br 133
(pk 9 27 0x1ae21130a4c6c372b8075e4316878dbdf16f1856e94204b2d942e308e3f597e06e4ef78748729f5c3c567f134d44b2bbeccaf3c61e8f02e8d01a3627a64319adebb0245a2647e3c02df3bc3633262316c5631f536825ec799430cec0f23c362af577d734d65449ef9cd3809d72d6927e9ba136bb08cddfe673ea6bcd8b426ccabf321c7cd3bcc9d121b36c34d77fba4c9fc572bd844ed31c5ff5d34dbd66d068761e666bafc665a6557bac7cd75790fd7df15e1a9df0eeb81aeaff2fd345a2b11f0e0f332265b9e248d6ba5cf46601abb05c14461eef95daa8ed121d0b16e0f5f06c1b77d6e9f92ed7050e8b70a84d9afb019de69eb84fbe3181f260bbfe9c0df392e831d88d49e2b01babbb1269c56190dc3c583524f796b999344a7eee813de0a0c86e1ab2c7f3afbe5fb2e35fccdbdeae0eed326f21b46bf47f2102a0d404372b86ccd9513af0e12efe6be53332908351da1e19a755db)
(pk 9 32 0x4381277b387b9dd4fa27890b6898ac4602f18b507ee32c86180caece439aefba8aa12cb36750d89e07c7e21cb40f21753ece82190b9c170f11daf213c5ab72ad36e714aea893bfac5a711133054789c16ed7b8cbdbae276aa687ccccb833dd32824a2867125cbf3dfbcb9dd4fe025dec16997e7d69e1b9fc561b13bcc390faa3b19c2e89050242ddf73ba93db229a7db08c24422de196ebc66ae503f6ef26a82515943e1cc44a24ba6afc961aa272d26040fef03ffc53eb98209eb04f71c7d0b94e020f41f510faaee9bfa243af10c053a2d0f3da1d141227653f92d35aa8f1fc2ddf1d0f72115cd8b421db75bfd5ee74ebbabe14213db434ccfed10d84f1dc4eaf006a3f6829973ff746d72ec795dde2768898128b384d7e01ff21a9d7a10aa8ad8acdbd65f611b5562dfa1a1c6b0759cd3ee89f5cdf075ecaf6deb21c7c43f5eab9c5a8f7b94497333d)))
(br 110
(br 121
(pk 8 21 0x1445dd467e6bae81a3d13b3e0dde84eae75ff8cfeb87c5b61a7bee998da6db2e3438b759a8c9f9339b0435c69ec37568dd3c9b7ae068f444d7eb04f6840d51059ecbdad235d756758f8f29f81aee99ed9395c326dedbfc8b1ef3315792d560228e7cae27e45fa5d271ebba1f33239a13adaedb016def8bba4c64a9310343e7bf73689f7cea0b01aeb4ff84976c12977cac6ddb3309b6a88f4aecf9e7fc0d2fbeb3ffdddf7d)
(pk 9 31 0xcf8996e23a8b55fa4b6dbcd56d5e78bd70f99874f25dc3e57177ddb66597776a22ed5b52658169349489d9f2317405b65f6a8a24c3fd665df6bd36cd70163c9b8556f887c4dbbb42d7690e8b623889efb65dfccd2f2e1d3742911650ed58b6045d23513defb33138512fe6405ae52d2dbeb6aed1af9f1efc0996414dda2daadaf43a67fca5c26f90f91666eb6dd725d1e3adefb5567b7376a89c961f25ccd7dbf4059fff33fdd1c2d2bec3c5a76ec76791dd73311d3f2880bfc51f76d9e99f016bf7cee91eaf5eb2904475dcf64e652263b17d9e55ad70c8b613ca3d61a4bdb0e2d733daac16f6d9b97da2ddb6971b74fe8adda2725dae3a6d5f709aeaa1f11be5afe60d9b50deb78e02c703b562dbba16c7892c92f7bccf2ab25cc7fc1eeb86ef1f4e1d8d64b9eddef31187e0eaa86c2866bbd322dbfdae4cf31f8bed457c8960bc74c9975c97635954370f4ecbf3bcd7d0a5c69d0e59944c74daa3b66dbc8ecaa3d2dc3af164e32ddfa1342044dddf7056cfaef27c972bed84fee6a334f566deb9b6aa25dcbbe23b13cb32c78a3f12fe2c9951e13dc4ccdae6de5f58bf795d21))
(br 173
(br 156
(pk 8 29 0x3c81a2d1cb6afb3e904f3eb755cc89ab36eb8b5c79bcccd71f2631e1f26473e3a4dbf3e01bb5ae5514f916876723ceb81b721c99b4e415ea24dfa669ab9affa36a918fdbff2b965abc1c59598f2315d9c55ab8345a1f3cc422dd2699ccd08e11eac3e665b9f5c2ca0d4fcce8d63da512becca5d79b55c98f0f812677ababdfa63c8b57eb83b11ed4a6722b96fb86bd588ea45a02c4ca5dfc91a5a7b0090b2c477e8e462fd1f0ade7dcf3d707c3e18ad31f3512622d9367d7db4bf596f71ae096aed4ba21169a50dafe60717aefd61a212eb3e5ade62db934bdd7be55e32c98e45c72ba24c5b65ac422d02971ec31b9263967ce3695dcce862dd5)
(pk 8 33 0x131be53b6ee9253b9a2d76cc89c56dee7994b2a4ace5ad0ddf1bcfe4be3cdb4b2b91e27b50db7b27bcdfa37b4e6d108de63938529763d4ccfab88cb95dd1e44e1a4b0844fdcd3ae492d68858f298efc4937bb6bf8579af31396bb52556b387f261428fcff7425d4f77ae08b27129a45871dadb2796b6def77749769cffb5facfeda192d8691e57bd3d96b5e7eaf7ac1369eb8b57ada69ddc43563bcf7ef8dead2bdc9ed56ee8e4969a47ae687aa6a89ad496d247af4425acd660a71fb604c426ba1f0a62151cb58a52bbacc8fe291f44afb2af1e46ad59d0c298d620f9fd8f24955b59f57d713f07f4ca77eb1faeda7f4ca3f57b4e625715b11da4428b3dc1f392d042f3ee6fbbdb748b0e68dbd27ef677f591e0fae754395cb4eaf23cc4b5810f))
(br 182
(br 170
(pk 5 18 0x32d3f108972acc75a3933bfd0c0b2d7993eb92b556c349f7fbcd722d5c5aadabddf23c7a27)
(br 158
(pk 9 30 0xa2df31c43a6109cb3e671195c26d4608492a31fbba69ffca41da8916bbdc972529773592cbb94d6f1452e0177b6d4639e9e53e47eb56627085e57d9492e7f1cae4a244f35c89bba67297f88c6b27c972589c7a233f1448b35f697722339336b7c867a35e1dabba237f845dd43211fe12f092f28d3517961a5ac9f7989c64918867acde3b2d72525a0a25a3a35bf279d329d8e18ea27a24b332cc74b996d46270b5e6ad232d4760df84651525ab5d9c435e65ac3037ead210f497b90d8efc79b5e74cd3cf93e6d233319eb96a4377775fe79a585a5128faa10ff998b753f3f92d2e6dd77748c8c857266efb496dbc5a13c2d69cc7f933ad618a2a421ee8c3487fc539f08d2e270a1223b5a8b4973d31e9f06cae63b30af6a5aed1e9be9faee63b2f5c38f5c212210a8b553f0c6c7234d386fff25dc42ff43119ac9fbcd696a3b31d2e63cc71095aae5109ecf89efb2d598ce2ddf26f92e4f899989c444635b29689756b5b33357fc5a7b789ad84f2c4a31f4cd37f494cc4ecfa099f291452e46e3c6b3313b5ddd087fee58b)
(pk 9 34 0x973e394e35ebf9046332f9316684e4d7b91c6cf9f3331c5a6d333ca8c687627167abba5f48239f2edf6698ee644bb51973d38841da24cadf12e427b28e63b79b58e24997a78d6b87b31cce63f5b4b89e6d1d9a799ade9a65a753da373ea266271a71a69e7c9f4c9989d7a0bb92604f516d3d9bebbb2c24ddd54c4ccbf2b99fd32357abedb4f6896b65f9995d42fd01351cad344b6ddc8827a3c4e24b1ccf91ae43e9e2a4d225d7713cf9ac2f4ef51b93bd8e539c64c5a391591ed27f7e8f754cf99f22d3a3f234ce56b93334d75aaf30893ee85af2ab798ec3d5105a3f342798feee28a935d9d32d3c3266ba1324879689329937d875c26fbe231924cbbb219ac60b2b35701195eb853231b1e76752211da7a7bf072ca3b3d4b32e34109168946889eb8c46f319886cdfd1a35aac57546897993e21118963d3e82c467f4b957b4655beec4ba24e323ae086adaeba02e196995487c4b9377da8c16519d9b0d31d9f3d19cc87a9f08619d57467724131118ba3e0ff75e6d51893ff143df)))
(br 92
(pk 9 34 0xc5a14691613d1267059e94c4ebbeba3f11cbf15ed4ccb55d16805443e3eeef24b5c767a3612c63559088eb52e998f9dd709f4ac113b75ce1f7351809f4f5dd0eaee6f12cbb7a34e76d728d794863884088e2d842bb91338471f009c9989cfebd2abc8b4bab575027a90e8e5a5a7793751bf9528ba7662211458e4c94a53853b43e71e3c444fae4c343ee6718c856a5f98ba94bc8ad772e89ff85df711cd2044497d61ead40618868f19d489b6f14a5aeef72ee3dbc482d22936f8622417bab9d7ba0ea89897ebd6df9745affcf9e4ad3b18faecb6914b38a2042893eb1be3b5a91a19a5995c6721da8475df688cc708eda92551250fc71b0c73f9320808889caeaed0ccdaf5bc9628872577099cfb5a6bc3212bb5695bf110fb84cbf3311ff16a21c794d7767ddec34dacc23a7432bbaca4cb8092f6fc1258e211b3d04f1ecfa3456f7292d08ff1e6394ed18ca17b9fd96553369c82229ff776c36fdf6bbbdf)
(pk 8 25 0x23aa07812fd6bee2114aea436d2b95486b845298ebbcdef771088c5af247109af562d988b43d7d9a8dcd4eee5b4235d44c720bba4fbc89ee4558169c63ebed0ffae2d4b8a24bda932cc98330f11558d699d74690c9f46ea89d5e75f335fba4b904ac5a8b44fb1d7770bba238781e4451d3850daeb91e2949779fe81b357bc721e9f8a55a89c9779905e7fc231a1876a478b572997b9efaa62cef027a1316dbb5ddb4977f9ed32ba0bf6625c77aeddabcf6d516808a4ddf73d1cbcd2c7ba589713d75dc4718c7f18c5b1d9ec722d2fe1bfcbbea904d7eee7ddf)))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2.result
