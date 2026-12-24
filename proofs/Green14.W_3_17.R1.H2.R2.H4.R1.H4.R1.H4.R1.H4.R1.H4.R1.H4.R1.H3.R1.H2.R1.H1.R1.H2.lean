import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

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

private def cellTable : Nat := 0x1000b9800419f87de0016a7d9f58003a400116001aa7c9f13e6f81f47be001cd000e98006d9ec7acf6bd5000563d2f44001f600075000e43caf2400378f1bc4799e13cef040028e00125000723baee1de76cefbb47b9d98001f40036a001d70001d8000840043a0000d000013a2e81d273ce9b9d0000f39ae61d472e0003c729c93aae41d671cebb8d0006338ae24002e2000fc709c1386e04001de00069000d937ade1be6ee0014a6e9b98004bc0032e0010c6d9b536eda1b86ccdfb64761b18002640034a001bf0004b35ad61ae6acd7b55000bf8004dc003aa001c70001b34ad21a668e001df0005c80004c00436000046799d33ece400418cdb3468199342cc400260cbb2c6899534eca1a864cd4b25000b38004e19063e0009d000b131ac618e62cc8b15000bd8002f18861e001cf0002d8007418460e001e06098130ac040010cbfafd0006c2fabe1865ee00191000582f2bc40019a000465d9758000e1745ce000565c9718001b9705be001925b96d80013c003f0b5ad5000282d2b44000b0b3acd000402cab216c58cbbac45e961312b01b057e000f7000542baae4000c60003f000fa2b2ac15a55e00092559558007015454e000610003d2a2a8400338a7a9c5494d2b6a64001120001b00101292a4400400a3a8d000ee28aa24000bca1a85000a2282a014a4fe000d44f93d800374001a09da744f1392969c4001e6000ce4d9358002fc001a499a644d1318006540030497a5d000bb8006212c4ac96a544c12926e94400342001fd000f924a924003e20020b0010a242904004508fa3c4891d2468e400086001ef0008e2328c11a45c8da2d000268002891444e0016f0000e222884003d6000270001121a864003fc85a144390921e8411241c8aa0c499058002b90440e000e3000c2202804001747f9fc408fd800304001187d9f500035800488f83de001203d8f51f27a0fc3ce00083000d71e2784000e6001e90002080083c000020000900115800898e839c749cc3a8e5800858e438c759c43b0e11da700ee37c779bd000b21ba6e400266000a0368d91b66c40026a001bb0002580014c00068699a4350d11aa684003506799c358cd8006340027865994330c91ae640f231c9398c578c58005440016600198308c11866040018a0007f000c717a5e4001545d9742f8b917e5c40029a0009b00014800788b42ce0001900112800810b02bc5895d0007a800058ac2ae002102a8a915a544000885394c2c8a5800710a428e0006c288a116a500b627e0017d000b413a4e09e26c5b935000c5800154000e04b92d000188007b09424e001ca248918001989023c4a91c2608d8003788c22e0016100047112444001684390c228858002440013e00065000ed80002c004420021e1f87d8008887c1ec3f8f5001030f23c4000643b8ec20075800760741cc408e420871106384002d8378dd000ab80029c001f0358d41b0690da3408419c4c8cd000648005e06418e001a3000248000ac000482f8bd0000a8004785c16c2e8b5000f20b22c06015c308ad000c30aa2a40027e00148148510a62806213e00085000d609a2640030025895000d3800174000ec2388c120458006784410c2488500061800250400fe0013b000dc07a1e4001481d8740f8390821c04e0de0014f000d8800668340ce001740c83106a1840016e0015b0008805a1602e0ac178550003c8007ec003ec1384d000f304a124001c011845000e180032c004260000700007800864000200d8340701903a0c01e05c0f82d0001602a0a40005e000eb001040220801203c0981c0800d0420602802e0015c02809800564002bc0380c020050520203600c3280431001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x20440300080400000000000000000000000000, 0x40000000000000000000000001000400401a8000220000000000000000000000000000) ∧
    ClosedState 279 (0x20440300080000000000000000000000000000, 0x40000000000000000000000000000400401a8000220400000000000000000000000000) ∧
    ClosedState 279 (0x20040300080000000000000000000000000000, 0x40000000000000000000000000000000405a8000200000000000000000000000000000) ∧
    ClosedState 279 (0x22040300810000000000000000000000000000, 0x40000000000000000000000000000000401a8000080000000000000000000000000000) :=
⟨(br 211
(br 164
(br 165
(pk 8 21 0x2b69db825568a5688a1e7610761145bbe03156838aa6f95bed14c3919ac2a56e71f7a770ee03eb0d7c53b053e9ae323058b751b950b8ec239779165be7084cfc2f30ca8e869d09324fc968b37dac0718564b3788a1e4fe7713f0eed7d6358ebe80cb3ea358975a558ebea64ff1b10a7725aca99758a910db9ff7a7b0b4c04220b79378473ba5c124ea33c9fa596f657396ee9d6508a7e53bc85c4be2035a64cbc037b5f)
(br 144
(pk 7 19 0xbc3d50c096b3fb88558117b738a4ce7c998958869c8905c080e282eaf37aa2cb17fdce295df05e2dc611aac3a2aa3f70f0ee8b0d9bd44b124d67aefaac66fbf224e6c7dc5bb8bb9fd2ee41651215de0bcb7d8767aa4fe88b1700c54daeef99f7cb88bdf6a73897b6e960afed1609152e78feff710159)
(pk 9 30 0x108339dc1705d4f3f4b815b822b7227890ec98842eff93266933790e35ea6449f173e28538145589c486a20845e1788912b74b2deeecb108753341e27f89616af38e24eb12d65cf1517cc817338a25eb4b23d65b9e9deb73a497ff114cdec3864cac4c488a673f65f11adc082a2ed33e1d75166fbac52f76095eb26619993f3d25b5a8d59c48705b12724becb2c42e02b745fa13abd842258bad64defa021dd7a2b109fe647bb25a835696412920fde559bd268b22213d60dc47ab722a1dd3aee589270f08c2317258868aa28790fce0ba44666b43caf0acca5c6bb705deb14b259b9c44e4d22047f498fe69c69811a71e87a2eb7ff95a15e757926de1a8bb4cc99ea666c258a23fa068b4eb44a74fe29cb55e3d2761d594cb33c96e77580ca86afe19ff6b51b8d5fc522a46b5682fffb716545e6446aad30e539acaca27ffa57f1205eb61e9920d308f42af2d11598721c43d67f2acab4a33dff2ea57ee9fe29565245b7b0cb7e705dac1735c3c8bf429516192d897d7838cd16b293fb)))
(br 172
(br 77
(pk 8 22 0x55a5a8a1e2b55dbb9ea23f47957f6c34b8cc02de37a7e37db8ac3a33e25b8efbec872a1cca89513f9c519ffd04f6d438dc57dc5171b718beb9c23bc0a6a1e8f6a488cde44a5442de3d2a8570dff38a789e19f138665f37fc2e97ba37f2884e4d46643f389f346f7285bf491a2549322ed0954e4942b2e6afabae70ab7a8889f6e7b8bdcd534049f1473a2a772abd258cd22bbe990313c6a31278ac50b9bc97dce3d3e64f11a8dc54a1eb3d347ae7594626db7fb0c5f3e791689b487a78753b8102dce075f)
(br 57
(pk 7 20 0x52017d87a3c4b6de25d6180b500ebe5dab3880f3c01840a2daeab27b68fc0fd3dcf6b8966bc46bb43a7f01b9f262ec3d7a9dcac03a25d7d6b8853c07f62ab5579de80b5d16292bfc4f872bcfd840bf0f6c243eefb6bddaacc35949e8ffb077e79f74629f514e1c2a3abd35511580cc9747cf9eba4d3d79156f354b9939b4ee2adea7e71d735e64e7d1a3)
(br 67
(pk 7 19 0x2f4260b4239908d3dc4ad1ee55597a09d5fd1777f629f7b66bcd956d55f22be819c5bc33a3bd47874bd016f38b59171b95433ab0b82b14154fe2ba95f212c58e8727ff4af9633b89e3ff12b13b08390ec7479fe46d6972a9622bf764db53eb93d5c68f0c277322b6d1bfebfe55cd27f5f0aaa80d47cf)
(br 62
(pk 8 31 0x10ccb2633291df108adcf1f90708cc415fa8b577e100b78f5060091bf39175f36fd8438e984bb18a0c07226a91a89950e2950e8ca2bded9766d3402fb2bf168a3fe65469e3fc29b74522fb29100d19fce4d5cfc300aa193ca87763cc307e2935e8ea18081849dd73d547abfa3dd911908875ce1726dafaebec7f18aee8fc32be764aa78049f367be262e077092be47b78e8472864cf3cd4542a2bb29934fc3a997b88cace57e6c64ebe667be9927a3c678e73cc3aa7b670aaf1)
(pk 9 30 0x452aa448dff7385c167f909fce51f8611b8955ae728f6d4c9fd22052e11fd51bdc661ae7e3385cccb2b0fece1990ce8c2133f747dd2eb50cdbc33bed327f519552e469beb28f6c553fd455f1d0aa542a3a5d6f519f68f3caf8aa8c3f5b9fe9930eba0774c55162377d9bcff57dad360e8ee03bdd2e6a0ed14a181dee99fa8237594468a6a6bba58abea864bf3ce23a08eeed0e67e422337a6d6525350eb1fe854949cf8b077ac67758755f35c307565a3563edd4cb1d866193f41da61fbe866fe9ac726818b8a23ab2b1dae9a998b08dd3c8be7935545d4237eb4fc3a0ef3ca846e3590798adeb51658ba317522d7d4648d16d11f3f27a459351acb74db1675a7627e579f50c2f67f75eeecaca5ed7cb2d598eaa5d9945d9f91944a86ba87cf2a1bb2b29549eafb9f9336abf164c9568e3184f703a9e70a760e9a6d633c982a476ad65ba19f928c9ee7d7c5455d7fb6265baaa4fc9f875f74de5cf152ea27a764641b75c7e2122b)))))
(br 154
(pk 8 43 0x39fa78d77b1ba8876a37275ea4a2a2941966eca68123d345ce2844a4323fe6589fe0feddce7f7fd1641c9e4793c95ff14abe8b1523c9fc5eecfee7f27daf0cc6f4f9dce2214f91122f76e5e4b135ab085cbff467d3ffd84a317d4f21353951859db10ff262543fb2b5072f53ce7d9e58404fb5ed0d1ef9b862816af9a966e74ef3f9d23d63809feb7713efe8cd0f0ff127147bedff45b9dac4885bfe8f624b318a8c2efa518159e234d353f81975770f4895b83f0307e5ddad3ce346abaf13c2caf2c322e505c3f24d4691727f13d08e7c8078927)
(br 158
(pk 8 30 0x7a2ec99387e31af2bd640856455f149bc1495a373946b30c5cf7f2f42ec6ea28f378c4a2d5f33f8891173abe94150bcbe1dd92217ee5113289290d8900c3ae22628d47bf429cd7b6bd378dfee2ea9d51b7520ef99fcf758426b3e6c04e7a0b314ca0589153f9a7026a28939ea24ef986f68163d57c36f74dbe68309c47df02f49d6161d4404a2126381ebd5f4508be6fa461f5752f56173c2e2ab8c1bad6370652b6cf03bd124548b0e1d3f927ee219efa66ba5aa22363cd)
(br 166
(pk 9 25 0x26511b8a8c62421b35c46a2fa25aacbc69d16e74508fdf13b04a0e30e8f1b51f09aee77fc52ab588085eba2f67e336372c43a35cef8f3c3a899c844ffe6e5274f0f5602a3273e6578499c84bb387ea9c11242e5f3e147beccec6e5d86d7776d264f3841d2e428dc1e779630dc6fbaf0926549843d3448e4d388d9612646ce275771b387df4596ca0e43ee24d32908c74ca933b6135663ce33b63ddb0e9d538ede3fd98ff3510b09c18e38cc69dcbedefbf8bd015793b9efa970963324d467f7be02d8b2d060b27ba0ac3a671993976c1ce15d21aac0b53b945184b8b1cfea33283a36267f2153b89aabe4cb5a55dd11a8b4cdf0bcfa854565716f10b89ad9e21e10d8879c315693d71c506c4b978088dcc7956976c5f34793d8eedb9c46d341c4fc5a1255fd81205a12714f463555886f545f627f56667b9589f9)
(br 168
(pk 8 22 0x712c90932e26f0580737f909a5886685ebbc16178ece40b2cab27bb7ca21e7268f44318a8b9cdef23625bf8c70fcbda8cc03148a6a7f4d2cfd8e93d2333905d129a0d9eb4d89928e9911fd5a96165c9fc2ed325bd4947a87b1c8454fd805f7ce64fb78900297c629c63d25b5fc8cc243abd5b2a867953ab4e71738629cf5e19e0ee6926230b867acfb836030b839c21d585c95e5dda5a4304c9faeff38e1786b776bdf26f86ccb8a2306dbce7e52c2af4a79d312e1d72e22372c87eab0272f933c8b4abe53ddbc1dfb076d96999ee332c3339f2cf446af2be299cf22d72f6c578055ee92f44dc9e57af72a99da6366b86532c8608abd718e4b2d5a6c6e21a53cf6ecf8f)
(pk 8 33 0x16020b823ca1105dcb5ead67bdeba08ac22920fece5a962e85e240b316586bab02258ce2e64c7c98175f02bf6171462538c7ab763867a5a77be7561118acbfe7f3ec54e50b9a56b12ab045644b61c2a7a6b75a6a1eff9fc7ffb1fe29bd4e3fdaeffa695699fb73d6e31259fc23221e8ad18bad6eafa6a59898ae788e2a7a30ab912be0bfb19a1ee3893ce58f58e6b7fdf35b9fc624318eb3c996e3159613e69545ef997d9fd755f7fd3443af1a6bdf2ab7298972270d879b8d178921cb14189cff3fb62f9abdff7bee9ad6ee78982255ccbed140b8b6b867b5c0874269ab29acb08f456f9af8af4be462b7df10fdc4d0b5943a6b2c2f7b95ae1311dd4f)))))))
(br 225
(br 174
(br 144
(pk 9 27 0x5d8f1c191846e49769fa8b4fae0d553dfe1198a93ec4cd04332d1430d96a0a6fbcc6211abc62977bcdb1139767267cefde0ce59ac399195ae789ca9e9b3c73c208cafb99d8eb2cf7fc857ea73dacf79eb95bf18ce65197ef335d5846f7cbb20e26fbf4d2e2af7179ef4f3df195182ce5e6f40d337bb3b0fcd6b727b5d46b30866bc101dca7219fa10c165db5de46c9a7be4e78c97f251d588651d71786dcf392a18cdde0fce4b3da2b6999deebd4bbdf14a8db81738d5e59432fe714f7fcff34e29c75c72f22faa93dfce1ffdfea799944b709931fbe89789059fea28a39c3cfa43b9deec48754550c9e679f12d939948a675a1c96e34b243a2f12dc4ecbc56d8966727f45498477fb87ff8d9372966273901c9ffb88cb6555235f3abc8cf21941966af391a70b33e7f92c56038968c8d2dc330f21e9f8a7fe8cb2ab4f3457a274caf769874de6741b942cc4a7c32ff71dd)
(br 95
(pk 8 28 0x2dc355f22557cd05ea498cf4d759229e8612652e6f39b87326058627904df3ae652c3f61950a9233f07fd6c3c48e57fa88d922046b4e52db5aea861af8de43f0ef11c3a186be01625f37fdae39f937c39f930e9dee85e70ef282bac4be34fdae033225cd5161b500934621130c778a45ff2c40332a34673dacf715330cd22c9b9ef49bd35864f75937e30d0ceb46314a32aa283f9dc2f75b5dff4cbdd9fe9645912bf86013326b0f126b2642f7f9afe922e3cf538f54a839557a4f08a688dae4d38759850df53f4b64d445111a3618287b4143c499624c456e0c9c964b36b8c7acf1f1017d6ad08c754665106692fe446a369dd0cf2c5362993a86624969dd4639b876a28d22d7ee3)
(pk 9 32 0x61d8ef2337241ca3bd7d10ddb0737af8e65b58941bb6c3539e58f5a29cf4f794fee0ff2353954d43bb2fbdee535be357ddb1ea8ae8ce6531c2c53cd2658905a7d779508ebc39bd6249def8646d02498cf05962ff9fe5eccbb67f258cd4611c5510c847f4559f24ca9bdd6670ea89fee9d7a793519e749b0a0dc20514b34ca7743cb1047d4c9d430454e01ff8ceb44b4f9ac9336d13fbfefb5f1e9a3ae729e5cc877d009a74ca3317b6e5ecef511987784c99cb9dbdfc1d5e15b3850c72e16b07fef126b108dc258abccf5f22bcd5374bac7058a50f2cdff3fdaef76f529ce5455e834575cd82519d7c225088877fbc9c36e677bb579fdd65d7090ed7065637419cf8e21850f694ea304e1592cd14db890c8d2e961569bd06367bf3c332b4e386e7b954e758d6253e270cbdf15765be1559325a1e56cfdb80bc1c4ed77941dc4ee5d7435ca5e919fe9f93f5a67b8c023a6ba9cb756bc1c9dbadae6bcfcc9a1ae874a74fa65aed64fb692ebe56d942f528cf43ca72cd35058e35e5ee194cb0c22317309daeb4339b78f553b5aca1d6bf14f)))
(br 154
(pk 9 38 0xfe912a37fdb84a77daf728ac46736999cd643be64ea450659ae9ea5dae8a469dcafa73e3862930093c131caf11260294e22219b94d6913994efb251541cfcfbff09e7c914f858067df16a9a3530e9f4fc555ff24fc2b794761234db3c54bbc21534e7d9fdbfc47d98dc639c0f90aa0e0b0d39483f277fd7ae79caff727d9c55f7fc487dbfaca449325f7ccb17fcff410540cd40816e93ed4e291920a44e9cc4b1797fc051e83139073515626ac4fc3a53a44e654fb0fc9d43db103f73c1276d893a41b76b0d64e433efb607f1ff326feb1ce75bb1c94627a276be2f09c4403e4eb192ec8a6f15ea78b782af7912d1904b04fff61517db12c8d55ee9c65e417ef5071a72bfe9e6699d9888621e02e1c32ab3faef9e46219fb21e229f0c507e80669f3288cbed7dc657a093c325c6624e5595fc4d462597d4d2ac2c9a595aa8fc601bf85447360eccc6a23bdd38a188e24e13988125a6a72d0c434d00f900c15121dff4895efe76f9e0b004a4870ed770be116c4437cd5e5ea78635f4bcc679653f20faa68a7f2584f3c62905c4d47e9fa3)
(br 158
(br 119
(pk 7 17 0x1fdef0ec08e7228ac74c957c66f8d2afeffa45b5324a8a317bcf93e419537907638d82a3d02b2a2ae3a306dac6b0ed7c65929fd2254d6992b00eed95a4ef767115f4123b37bad1e6f874e6c74cbfe97ab)
(pk 9 27 0x73a2af4542db1065579c1df5ef268f46c69c7766f81676ee37bacf9b13be62328d0651c508f9cb10abf927041f90c41d06231ddabcb31901da33f99c3bacf3c6f8d548cddb13b69acfb7a15387b6d409c2fbce347480eaf5182cbd270aaf7b6157f166af05eb9346ca34c869ebea55d408a695019bd4a91b73782bc3ce5b899ce968556e78dd3bfe53ac84e62eb16768033e2a7bcd625f6d405816d11c10b36e150127fb6d4683637da8377a67118cc5629c27f8cc46fb410d4ca5fed684f0ec6bb4b7910f60a1e0dbc6fb5a8f3fe3899b29543b85406b4d6009539dfef46631fdedf1641691730a88d4e56b796e6a62568048c624493ac713122fff429c036e5416335ebfefa91686eb625b462271cf8cc736fbedfc69581193bfbb244a29642339b7954d6111982d5a013855e4e498ff221102d12c74f91c6ce5790d14a74d2a57907f727e2a41d5af79b066fff41ab3166d52e1b5848a33d8951babd0495ea538ccadab686a3278a4d64e9fdaf5f))
(br 164
(br 57
(pk 8 21 0x5144c221b278c3b27b6b127f5df1934f2c5cf7fcb2430d525b89a59ff41717cd779d2230f529ffcb9f32dce61cb20b4ef54338c576d5eff84497e887c5538720b13453a4b21d8449506bb1c2964f991fe157d71009ce3b759fefae2b23faddf304ad93d0d76ddf28adcff73df4e5c677006de1e4fc5165c56edaeb225f37a9ca0cb3624ac4c68aac99c926dae26a594fc26fa1aa86a28b56353af8b6a896ff493414cbfe076ea8bf8e61df72dd3fecfb452afeb9c5ee7af49f5f)
(pk 9 25 0xba33f2fecb124cba04ad11de560999874731c9fc4ddb7a8a52d20ef473a867fc240395a5412d03dd157fdef8566c4cf9f3c33ed83bb6b7c6a5234b76fa2bfe7f37bcbb69bfb0a1acf034dfad3f9bc27741a39db809fdd3a64d7957a5dc2436e0e2f5270422199a92d208eabcfe29251e8bdcf5e825f6be3ff32710249b684c666d7d7fc34b1018aafab20c943d1afb75a2bddceff9c60abd7aafa78e73878aac3b74b6c33a22b39c09f73273b8424f54b177fbfa55a8beb757959e091116e9602bd2dfed3c02e7c976e262ce245e9f53edcab997fcf2bb19b9e9993659c837e60912d2588abcd3a8617b9efe57a7a08e3f6bea70061e43d642861169aef882ff89a6def11b88764b3e4b04e0c72e625cc90f25a9c3874b7fd1406ac02832227c2a0922496a0deece74b70ecf32cde44615392cd064b58986fb473c9b2f898d0ab70ec9a4533c57a9e25d7cda0b4c875e5a67f4ba288d5f27b9cb6ddb152a94e27964340bf993ab1225394996e9fa5ee96ed4b184968acf9761e24f9c0b2b3ac76b7ed07))
(br 166
(br 144
(pk 8 26 0x2257738468760ee6d196b412317a85a2b0aef7c9ce3620d58246b84ba9cafbb185e5e9579f75a6f1afdc3ae7ba1b5e9ff3f912cb41abc5f02cbb3838106def2e4bf3d073dc17cb3ef8c5ef0ec9caf0ec8c430d565c5b1086fe3ffbe3f8a609c57614812780bf2364bcfb27118e5975561b27ffc7fa37a93bcf33e7f7dbdf4135717cd0644a8c7fdceb2fb5173d7a317d338ac68b2e725f6ba5c2f912d89760d93141be876f723c3713c0b9f35cc4cba327b8c2cdd119fc835da8c60e3601f7f4cffa8d5ee71196249a893a51bdbb12d70bb5dc049d4195efb9c6a8d5fc41b20b6bbd5f310d64350b1d93cf3f401e7c2a36c5f49327de9aead512ef811b1f81a5e0dad3505e46de6b198d6f4ada2178ceac7123e79125e8593df456f91bc7)
(br 104
(pk 6 17 0xa35dc83a71832b9ca2e506e524546e77d27a247df2de7393fe67094ebbb07086735e70fbe3ddab794d76f4f93d0656f3e39f63cf7d3)
(pk 9 28 0x5929e36c4274bdb79f97b3b9e75d892eae4d89beed90e4f6be39ee6fbddbef3b0adac1a41735f2c23b6379e31c2c948606ab505ff26f3ab7b9e73ccc6f77be37bc1af3db15ff37a00d5d19be569595ab0813cf036ae3d7628d5f353f9cc838d79158ecaf87e5d95f2ed121d9ad8dfde616f56bd72af8acb097ae5b8c1afe57f9e75e240172f7ad1778dfe8b456aef093f961275077388ac947e46e789d6fa5cb207e97dc83f5dc2caffd132e23ff7069cec47dc53c64eb89c46b8383461d1225ddce0e7f4127052f59ddd95b93b23d2cb2af93aa35432eefee71fc77fe57d3ce756a45c4bbe0977978ac953270f3d2e0b097f85c91e6b6762182c356127e3d78452ef1826ba79653260e718f3994efb2bf56196865b07dc175ef3a620ee563bb68e37d82df7b6ba61cd6315137d7aab3dea246415d4a6cfa45e76ccce4f7b98e7462b08ddb9f8838778d0edfd8d10d2202af7d393fa3d1c6c1c7d9cf2b3cd1e3110c23faf7abc1653bb66faef0adcafaa28f73f1cad15a8b9e44beabc6266c82c3bd1c7678baad395ea5ecf11a64e3db7d471a8c164f5845380bea38cb24f57d1efb796983e98c99fd77188d3905a6459a327b4c9c6994e460bf767)))
(br 168
(pk 9 24 0xd836b8c53acfb81b21a6f08c4894d33dd92e3cb2dc87e49f13cb36e1135ffccb2cd1b8b2b8fd5224789f4f0173a3dae3691658fcb70df1e360ff5dff48abd7623fca53c9e46f1c733ccfc04e5ab35e243f8106e2b9d70148bfe05a799ddb065018477634e23fdd126f88d8e4a0df904dcd9e3fc123d05b1792f7dc3d01ce1e567618e5abcf7591be2d7303ff7ab451cc6c9e6b28aafec57323b2b122b927e71877278d01bf79abd6b886316c4c1de446bba6cf24df705bf83694f7e508d1e605b1d9d074ce50d796c4def7658bc361357809f734218940609e46896dc897a9c9894eeb1996f56658fbcb19b4c96fe1dc37890d78919c52ee10d7731f2c3d4a796aec682746f6da7ea09dd127ee0d029a13ad35c77536ab1987ec7823dc4c7a25d7f27926bcfb8dc787a9890c95d94892d1561e1f868f482f52754db713b4eb1dae9fc4310d359e528757a63d170a7e72af7fce5d312bfb9e43a29cb8922979c65c515b7ae27a9c675f)
(pk 8 24 0x13cd55e31489fe76446ab41a3cb36ea310256835c7a7c0918b703ead0c874524f8957461ab4c7a31632a3dce06f49f27f8d7ce705ebebb9c62bbe4b4ee35f51ceb522a36862705bfe7f90e8beec8ad4d67333cfa45aeb343cb74abb84b4fe73519b5f8806bc3a5955655eb389a73bd7770aace64b5a18175f27cf43fa315e3d55a8f8954e2072be2966220135bfc4a1a79affa1c256860b5edb93a9157b5c227f90f06096b38752ef7579297702e9c52d0c1a872696714f5498e6af5b92ba70761e64ed97393f9a9434fe31f7443e38316712dd7baf4ac8ae4af84e88958e4b454896f5ed719e08811c988e6ab6b96d87f4670cee358f115c95ad54e19e6395f138a7cc9d64c810d5d7f)))))))
(br 218
(br 100
(br 67
(pk 8 21 0xcc5987da4b6241fd185cf77048464dbb4f326df562a09a2895bc3b1521dcf73323cad689e352f51b1242822bae559bc4296eda8cddb7c6fb1202eda8f0cad61cd854ad9d98eda4f21f1e155d49617bf8553a8269e19368c2a4fd715deb86ac143972ad3c091b4d956df2ae7e45bd22dddb1c96d7624bd2a9430bdfcab56d942fd0df62aeb58927514fe87aca0928cc5aefb6b5f)
(br 57
(pk 8 29 0x6249e4220befbde9cabe55236625ee16cb989fb76cfa65a1ab17a5976fea8aacc39072cc961327c7857c0a792fdd944829f463ebb6bbcea42b3c891589cdfc4027bdee9932876cb516243ddd6c14a54879c8764b12eac03c49328cf8e62c9faf8ab030402fec48d7ec64ba3157c965d829a0cb1294192f13c6cba267ba0e121bba7219411485c624f11bb69d144b3761b4cb5609de8d79d6c827467bfd8124e7bb168e6e15d4975ef6cad6f3dcac2437d325e89f343b49751804bced93b262b3792ee6449051e0b3fa8c24bdd322fde18e6bd9b)
(pk 8 22 0x7a4f7db5d8e9a31518322ea7b0454277b8b5890cfe84ca36a1dcbdb297ade6f9746ce113f26279ff567ba1c410314bbbc6639669aa860ca5898328a7d4f1d83b7ab8e5804362b7a3e9a8982684978910464e925f5bb1dc97aafa5c66726237687907dc66ffa28453e4b8f0cc19ab3b72e19c786656152d4abb292e360db7957448f70b7f6d695a19d591e3f3769f23ca4bd4f2cbf661d478615a8989c30cbe947ae2ea41c2865e7b81ce29e47b78dff62105a3b131bb04ab419137fc9e01eca05b7c2f499184b29bf891bf8ef7ddd3e3d306c1bba5d6a3137c134241a335fdcc4fd85e2d972b40a1fbde9bec49573)))
(br 110
(pk 8 25 0x2b57734f1bbdc66016f39913f4479acd342b7a164a569cff4f43efdc2d14761eeea2be1786f99db729be2b8e76dca599cd349462bd110ce03a692fd56dd3950759ef78ad4be0cebe758ef28f4d45d74d566180f7a37fb8de32d7bfd1a6baeb97a69aeae61a75fef2eab79acaad1cf94bd039ef2cf9fb38f5f459796d91efe52cb6c9ac3a23744d5b29f810185ae0b0899de0ed0c892b040b5d1520e4ab3ddb1ea8d86b0802fab6567c113)
(br 90
(pk 9 30 0x2862729deee665ef25f64cfe219caee0273dfcd5c664bda37380628e47205db4239e870b92a2af5ce0b5d8bd03ae39e3f263f95bff043b2aebe73aa9c2df15a427f456b850dceffb26af9560fd8e7d1cd044948abd23d2e4a1d7bd68ada1c115a87dd88ca1d9be2f6ba78edd6e245b90af45ed74f624e5cf131cc437a0ed680ef7659059c038895a9ebbe8f6bb1278c3b37e7cf74f9961673c550b8222c1e102c762b62a4cbd7f37c70a0d68a9fb0d533f6499fc522f01258a9ed853c524da62245bec0515a75f043ad5eb89ccd69e4ee57d3bc5624d4ff0127e9dcff2a9179e2201bd2b57500d115f6ecbb1aa58e44476512a48a662ea174cb584f53a8b7ceb30e039abdc549afeeac6472088235a24e28f8745e78230f1572c65460ce25453ed763907099fd351e363d5ff822526489af6397a16b72f6093ba3f9caf59020640929d9820b2775ebfaa807260b82ebe4102c092cf8320c8be2475c1a339c861fe0987379e365886590b86d5fae2528f84439a0ba6898191157c16fb4f886ff9352badae9e61b99dd61db5d96c4a6bdc97c890653507dd9be219379ead8a0657b1c2e4a44a8c96fb47b947ae21b19dca7d61)
(br 60
(br 220
(pk 9 29 0xddd79c4085ce0eb8c96a2c5969c9635e4b63af44e99011e8483f9a026e55f1e84850f12067f7de2865a27d31444d7a170147fbcf7f3a95e838e5f5ff014d7cc224b637478f5295efa8a3d6f96623c9df70c27ed809028af9abefa09965467a063ff864b45b7551b12eda6473b79451aca5de2af80cdf45af6bd34e6c708b953ca29901a290722e193cf7fa7c391789acedd5bdd99330de293c83b0cd5db739ac13ca55a2aa82ee655949eef4c0b44f7a5600d145a313c330e9cf8b9d44e28730fe887a30244e34e732bfefda27b6a8c4c09aa6e97515f545462b019ad5fe7c1073faa299723d01bb6361f75f8a24f884df413cb1f715647a4509abdf4047674975865245809527d8a664827d137f90f57cbce74b1648a43cc8763d0db9c444a06713ff14367375a2cff4f19)
(br 158
(pk 5 21 0x66f713c110c77634ed74ca68c4277f65894649f7ab6497e7936ac34f14023da30646cdf)
(br 210
(pk 8 24 0x99454d1884fab07e13578f6e9bfc43b0c4826ff1c735d5f464171c330dfcda13dd28ebbe65545252cd35ea1dac84f829f618b3e521cdb463163ade61d8bebed77aed25f2c2e727abe7f0b92a7d32039c1df30652cd36dcaf824f1abdae1da68c58ef9af43d9737c441671533048222131892876e4f769876091e8275ac6e73a8f6e9fd5f254bbb6c337d8ff439fa361fe7cfb34dad2ec378a111ae64f5169d66af0ec0986e1efdac8055f538d64e3612f7d008995f22f10dbacff4f19)
(pk 9 31 0x7ed621f804a48710dba1e4e8f46dbb3e01259936f106443b564b0872dd50e38c7792b9c48054e63c78b0eb96eba59a3db4adc72c86c3b6ba78c4dd6bc6d190271cbc6d827fa30bcb090f6c4b00e4e049664b69c16b876cb18abcb0bb62259e314ca219611efd138d050be63d47885d263d47780c24534ed77fc7765ddacb18abc3b31c25f44c2df890abeebe6c72beb47226a2e7961518bc621d9ea3a422e4558a18b497dff06517fd22a5177e0cfcd3df25d355a3d73b1295bab4c560c978124eaf0dbb639c7065a61397ed2c2086e63725f21d896d0d8f7df04abcb080e1d8644f74599c8645e09578769a1b1341cdae21496202323978c0cfd845647ac73ed3287b9d05469f438953cc7c48763127cba9f34c7d720d78e44c6f847b716138641df39fd349e2f5e956af85e5d45891cf8ff419d34f8320182bd8a7be4fa300a2bace4b0b12fa1da69a7116093ab1242ab1e93cb0b9d43b57866e9c4324f63713e0fd9cfdbc3))))
(br 50
(br 220
(pk 8 28 0x115ce143152cb33352aae30ee6b51b0dcf208fa2d095184f869a2b6f6df77be8b25a3d7741a692a71bde3d63966c32f2bf44edabefb0b51c7cea04e7630c9dbe13a0e31212f79ab2cb20b6d4d512537d86b3dceafb7437fd5c68b5d4e3579ee4e59acf250cb1d4586e409478646c16b3b0caeb9d5cc16ac20660887fb4ca8b2d1e0cacd894d1345bf482fafb4d55b1219c320a588b055f7d4f1324f6d76d8b2d0cb9e2741c718259e39ee4f1b05c2ffab08b313c65f4df4d113e976e72cd868a41d358e4b3939fdc4e17ca3940465ff18abd0466f2d7bc2d55b3b5d08fe3042e5904a28f449859718c8aab6def1ccd21c6ae0e7d4f36812329b89017b7d4c4c5fbb1c735b93a8f638f48b0436af7393d89159aa0e7b938da05168c4989c32170313)
(pk 9 33 0x194cbec629f9ab6b621de66c92ad97d2ea2b196d6bacf4cbe9555f15850def1994efb5431d2eb58446b1b618de1b2ea5b374cd99a13ac20cf75ed8322d07576ca04eeed883bc7a2f2c2f7c22e613d167659e13619b6cb4e5db62da3ed89baf73eebea232538ba6b0e9bc941367b0e68324f1b30d612b7b60ca6f3c7d19279cc822259fae58544b3ea976c2c1973c9f9404f954422b64667368ef47184ed55e787271f6c197dab466736ba68c55efa20f5ff7bb945db8b2ef46088d8e63f21ab0226c42c9534621efdbb9dbd739bdeaf2ca1d13824bb7bc5619d1399cbae7f677040489df6d71e92bea38cedb4d0fd16f7abeef7484b0f3a8398d8756cd9e6a2b35bde787676e7573c4376c5e16aac7a6b84d561655b893aca5599e39ca5683bccc5e066ee4e59e2db276f15fad5515aa337cb4ad78720e7db576c2d67604b26afb3b0ee6ed779e511104473e6bdec7099cb5b678f4f0ee750185aceca77bb99772b064b0b12eb1594e337bd94730c8d8e7509b5d6e1fa2d3462afbb9c9eff422ed89c858f56070fad7e5b3c4f0c93bec72071e9f7cb4f0ef718819bbed2cf42cec06df))
(pk 8 35 0x2297413f75781ffb8b41b4b417ab2ed36416fd9eba60187bfe57f1216381de8f30bc328e41def0ff42efd454b9bc22e6d93ff3ef7bdf418c4d7f761b87e8b2ea6a733c385eea7d45f497d5ae750b43deeacf94bb27c4c7bde8cce6a2d72ed091fcf05a5d6ac72d9ecec26e75595cf19a891feeca755bac0e45710bb1c5217d06e4d30995b67acaab08956070b5ceb6c8b3f4c33e53dee501ee89ef0e6b397ac134d9822be599ccd339f285c4f420395e97c4f1382d8be6c7396250739e047cb4f78a41d792fb621d8042cfe59ba2f512c21ba316603bcafd3b3d097523cc2d04b9d422c70986c16433e9616988313165a5846234ed8816897cd5e03877bde21b1c0c41cb0abc1f85ad910c36d8b4d29f51e7d4790f96e1cd))))))
(br 197
(br 174
(br 98
(pk 8 27 0x71ab32625c287937c6f7ab69af5323f37c3aa270e27cee38d4327e341b466fbdcd3afb765c602e30f069984efc5f6ddff7cd679fcff4b30d0445ab578753d899a0986acf73c5675b7af4167f499ac27f081b049fc571a8a652c4fec492d34934cfbcf26d4b39c2f8f47e87a28ccd682a300f13ccc9fffbae08c26320d37c9dee9a24db60834cc7bf05379c2f9564f0be513d5e378d585362b5d44ce1d2c2297d7ccc385dff24d5e4b1878b3fa093cd61dc4f4db720a6e19a6f7da9979fb)
(br 194
(pk 7 18 0x18bec9e01711312e09146423cb14edf1993257c66885602ed904326ae2abb8c50c17a580b888832134105f2846d608ac227d1932359186463cf2f48356a322a79bee51a59e313fbb615a88d67)
(pk 9 30 0xa33298850daebd046b3fde627fb8bdae2bef5b8df186df69a891961fb20f6c53858cea6f82ce4f48383137d89c99385db7ce556b4c164e82419a2f20f560c3b97d6f8862f412c23de64e72c3f798e7bc205b1c683497c227f43dff28c54c82cb1013a5cf1fd4e291be114f1becb0110d06725d92c50cf79fd3e7045e3254043f659d2f9b12454392c2eaf519f7327cd4e57f08f4b77f07a584aa7956ff14464bc5db627488933f434e1627beeb84e620cf0b013431129df6e1413f8c5f4c4b900e1abf8e625f63e77a9e2b3ee0a8c6a526aac544ec7358986b410b7cc827aa2a30ff05a7a288c544487625c5b4363856e8a114a822f72f710d348a9dc235b887c4874d39769068c9dd2d8915a55b5340755a7993f8c1160e19d9e2cf23fb045be1b2b7dc624abdd342e6505ead4f30ee79aa8dc5b46835612d9682c4c6ea35c26d826c529767f3ef125bfb97a8630ac20d3d178135db93ed67d151945efcf20b69fe6445939470487511113d8e39fbc3f7fbe12a9deed32a2c4a8cd5c466f7c4a63812eed2d8928b512d1d5899bd1988da7678666a16be370833dbda1b7b8ad53b7c56db9fe8a6db2753c6a330e317de1f9)))
(br 154
(pk 8 22 0x18ff60beabd1641bb8c482931edb539050e1890f34f7757c5ff2504629044e9af2539624a1924dff20815582cfe54312c89ffd02bd05a692bfe3f3ea2e248f2ca6a282c937d7fce45c0b817bed8be62185628ceb043f22416414b58e598c5f5340c6faea5c4e17326fa9bd32de7e419584421988d66f8758ece01f27bbab09cf769fd59ac3b9bc43711bf1de4cee09142c3a55357a9e6398e0605b1d3d0f25a727d82011f9f79e17112fa71af45019b6cc40b20a7abc6f3d2dc6544fe0ee3a3fb91ff12f217fbaf9c42203254d1e87e593fabdcf39a3)
(br 158
(pk 9 33 0x3e9efaf86ec8e8836ac3b9873b6d4df20e35ad3ee5895448395b04df4b93a21b127f13c8d9d84c0729d35c2d32e35eaea87951b7b605aeafa191b02341059a810d0c957c6ad7fd894c8cc016ed326afe878b7233505fd84edf2b1b404fef782cc38ccd4afdc7645525b55e9be316ea7dbfe3abe5d436194508e1e11fd7b84804ad51e72080c3cfb9a738985f1fcac03320f4672cad4f06ac87a3656a898a5a08cce1a0534432792d7d350586d152ef75848258533463fd6d94ebd2aab396be687b2c224b4164eba7686eb326116affa3ccb1718b6805d9822cfd8b0eb80446bd1882db688c9b55e8688ccff46d47811b0a82cd5b5f4b283327daaebea31f89e3f8a7af8321a563d020d0b2f7e95fb3c53fbb76c0cbfd127e0398709f641a7bdfc3dafb7cfa7beff3615ab0ada8cf4629df4de36514308694eaf84d5613de846861376542aa32e156a5eb7933461535f7175fb326290fd0f357da64aee30a9977a6aa30dac231344071751eb6a6bddf4089c4f7484c9a36a309c37)
(br 166
(br 239
(pk 8 28 0xc5c9a6afbecd608dfd7450147b26311794e1dcb0893e2ce6a2b048d31cfa46e908c35566a4e33a78cefe156fa46ce168760bf71ef8d149c79cb2d710c1a9e8a39fa7f3576dee8307783476312532d0e7b78ac9d168e5bef7cfe9c6ba2351994af9a83b5b9aba4df11aea8ab7c9e4a728bcb786efc877862c1da6363ec573a0f08e7b7388d1be29fc64143412c21b7118916be4fa30fe1d1a5d271bc57cf4bbcaf4270eb55586dee65bfe8a1a165d0efd835091a61eb4e7d1845f7c24ced34bbdc4674a0c621973d46f79c113)
(pk 9 22 0x106bdca41c4e9f66235ef8bbbb98dc624b1a773aefc2175158b7c8e4f2e9258c9fc41e2fb7382c055a195bbdcd641aedef325898e708d4e72fd950c7609fc4f1db3867fb57d11c8655e4484c6cb0b519f88e5d27df39f75f0be3ed9c5c73b9f798e20b410b87699679c60d7f19c34cb41ab238b9af2dcbb28e762f3a53291221a0c18c4bd4f0d6b4e246bd12c9ce3cf13132cfcd4f23b37c16f08cb49fa5fa1beb426e52afdd9615e9acce83511bc704c431264e57dff192bc2c6ed5f5902e88d6fb6a64ef4bd57dff64dfc1335b1db12557c65a7dd43fa57e8c3fbed78cb4bbcec06cb591abea3673846f4ced9615681d8d13b8f5ebb8365778259208105a72008b512ff92d38cb2f9ba435b50165a2cddf595f8917a2b37b92cb8a4d45ef9042b01e2fb2c27595f61eb461d4e11fb9645e4fe8b384bafa78d5ee3357dceaa2ba230d37d5be43df27e2ad57868ccbb4b897ba52bd7d7fc5dfb8760b131acde543ad2b575bb5e9752c26751698d9cf463f))
(br 164
(pk 8 17 0x1573a641382714f25d71be30e9ca0ca7af9ff3306bf997141a7f27ac95621d14fe264b35a0e4c27d5bacfe2cf122b0e30ed61dfece36ee296e7088071c51153b88bc813f93bc1611452eb59eff9c11aca7089a9fd7a5635c3c3881625b121dd70659bfe263a68822af99974f2e56f5129fef4c83009cc58b71bc4b782992085917ff3890d44cb439cee3890a4db659962e9c5ee7a1e0b0980addfc8b41bfecb7da8977c086a662a5a418981af86c969e5951686438a44b32ff9a8079e1ac9e0788e773c05462c678044e2858db80bfe258a0b4bccb7eb3521e09150413337fc37)
(br 168
(pk 8 27 0x5ec4b5c7f133dd3d5e09e989e31c765e7a264bd761eb5c9e94f2de2535c9e672fed8c4f10bf5c86015bb8f389a135e8773596203898a3edaa775e8cc56b73593c63e255fc4960ec7717734946258b5c6831e2d73fc2643a29fce608625398bec9ebaa29d4ee58b124b068106e37389eabc24cc5d20fd640d9c77f1759cc651357bb63d29cbb177ee59cb30dc5ddd5b2f2589fd8f34e2c79b18efe3b06b1d281253e9934e4b7f273f0a7e8ae51b0d7f1a89be1d791619fab4821df262afe335ab4123f1bf5e2881feda81fb54543c3b874e28a6edbdee3967389afd93f7d954466f3393ad11fec9a1f7a275d30ddb7a5d44d4e7cee4ea87becaab21be89874d875fee38f)
(pk 8 27 0x1cf0079c3462728a879cf738c5eed1513c44cdddae1a9ab72a4b3b2948a161acce5b812751649f11e85c94164bba4c86d78e23a9a33c2e9dc9d686315e9282cb125b1d6e55c56a02dc92667a224c2be0c96778f7f2283a368c11afbfe2ea71b764b2c48bd3abc028a9ddd93fdeeff92d5e6793654ad87977c71886f029423e739c87817fd167f82cb3251d00e1dd14620b7fc4feec8b4657ef53c017bccb3e272a27ba1cff353f95a7abd16e729caa7f8746243a8ce204558e72bd568777fcc74bf3c9621c63d9077b7250fc167feb)))))))
(br 166
(pk 0 0 0x0)
(br 204
(br 154
(pk 8 28 0xb956ad0ed07738455e54640f302bb9fc2bc5894fb9c9e57c335afa59b4c87b6064847c3c12aad0498903bede841bd4a0320fbe15ad2cc5e0ec075e3108beaea5bb9cff478c49fa7a7dc4f4a111e54e69fe7845f4ed97f083b0a8c8c40305efbe335b4ed910f195180c837a9f3b6af414f2ccf798becd89e31253fa7dc4bb2cdf48422df00655f68f3b7f4b318a8c85e30a8fe5bfd8c8c546429f410b1ce44f089e07ba3b6d164eaaf0155989425dbfe73fd6c5066f518c5c85669c4824f0ece462ab02bbe013320dd43caba37da7c2fc4f93b62a4f4fac218957c4e304e2588ca2c8284d6714121c16589be7fa3624039f00a7c1631759ac528b10cade2429e2bd3d6127)
(br 158
(pk 8 22 0x442f0634e9b7fcb319288d06e86bbe0caec03d60d00d7af535937f8371e00fb98836835ea64620d27d895e3fd760b088c49e94974cb1fea09328f197c44c7fa4b4f79a2b5102fb04e7c63a6dec115ad8bdf4d929be197de7c98058e9b43c9416f76e9cf7d89895aa28f1882c4ef76ab4d83b6fbe93f38c3bb6235a8164eb4374e17006683234764afb02d899f069db036e0ec44fa6af1a64e9d3cf7ffd5eb2077d66ad0cb2315143d068cab37d2e09fd51138a3477a058d8a32a838bafb93f9639e8d38cb241dff0d92a7c2ecb9bae0ab50b93c320d88855bc03b7c31d313bf466a208d586273a881e127dcfd0cfa83f75f)
(br 164
(pk 9 25 0xb1af808af815d3df49a122d64f184b427fb932633c48436860b45a7c569962403ce522c816054e1500c1ff8763feafc1010ecb2c48bc96e22e01fa012c58938acad0cff76cabeec68221575f4e06c090abe59b77cc1dc3c1dddf36235dbf1175adedb21ebbe564121be805627bdfe9e00786e8975f7f09fa19744f4b7d43edcbb65b12a264c2dd678c3b29c5e5ebfce4771376cab43ff3f09ccaded95adef23deb483b12728b0adfd56547351d30ac0ef6f5ab6c6a1b71837e94e0d20d6b9caae24f7d37f58564aa2824f0ec4b567f5dde53637dd7d5c7d3fdb8813df9c8724cb1459ce8b2abf854af5871fea196e1200e5ffcbba69705ca9766c3ff0aeebd5432b7ca6d6605aecfad65dfde4580c12ee9e3f9261ddef1d85e05cdc185921def038765df9b2d97dba8072a15f7c094481274b2f3cd36598d13)
(br 168
(pk 8 21 0x5b93cfe1b06836bd0393defae73d79ee4f0db785cb7278ffae5df11ee9fb102f125bbf86b2cb221b1da6e33e7ba78d636973dc244c135396e02d7008d95adf5613e5d89e59891dbde644a6576d8ebd57c95565e12dbc138869c5f7c27fb91bcc9b5fdcd7e727af5e40edc93ff2176be39c2edaa9e4bc0da565b9e137ba2401f3b127da6c773e69cee7c13cabcb29a829b3d23b0e9616b97a12026f7b60edfcedaa8d8f097e4e4d7c79931cde4f7ba1)
(pk 8 26 0xe104564f19578964c43ffd5e37fecf7e0d5f0456cb4b3c737a8cab027b9ff01627cabeafd89899a35dc7124b7bc0bfb17bfeb7088d1e49cc4fb74e6f7b82ce1ad18cf9ee129d235ee9725f0b8d3bde60cae17bf74af888863157a78e65d9f2f4ffd698bdf63a649fa24d021341dd217cc55448957badeec7084dcf3f5a73fdaac2f6e171814590e6bba7dd6a6518908a805295f9b514c8582a59886436e4ffa7638e779afa51ae693f46bbe21313fd3c4b1fed6f70ba644faf759c49643af5ef96259a7d334631011aba324cb109add064f3fc62174c8aaea53e865d00a2c730b7156cf94e10f766462564f8a9bddb5105874a75585c22314cf3e08a22fd75ddef85df61b29b0db9e41bac98869a1ae25557cfbc49c84dfc994fb9e4f56af63c3b)))))
(br 172
(pk 7 23 0x38bfe166d73e73c1746830b8030fd4635ce173b24b5ddc5473e049f3134c060b818a2b6bea35eb9e2d1ce51a320eb3448195a1a290e317febc438d3b905dabf8c780d7a16abe73dcfd3df18bb2728f1373c067c567f8cf73a8bdd94e1d4590e833955977adf4220b27cc55e84e723ee829d3af2753e4b758b325022cc2ca3bd213fcfb7bbb76398ff4622b4f)
(pk 9 38 0x6329664f0654ca9b7be2187651aecc385c2c873e80c53edbbfe0188722ba424b0b7910b3f9f66c2e4f2243babff6237bc9b5d178861feb8897d31f77108be64a2dca9fc5903b03a8f0dc96b2c4d8dcfad46bca5d85a59abee27d93c26038a8b35da8d09c241cbb0ec95ef049677469f55a4b7d9bcc3bfe313ebee7c94011db883288659a2a79775df3f27104e7d22187baafa8c2c227be9e318b12e2ccde4a460915f38e0aa8d3659a2b8ae8daf0b3f5164e3686b757c52ec192cfaff2c5ef3af5c8a83e20bf466c58722a57fdc83840e3ba5d8ee506dc9bc6fc9845cf224f21a26728b4c37f769fd1ee17d89722a9b712ab9c63eedef3edb22f5d2728dbdc72276798ee773d745deea1b018e5bd36ecbde4a05ae41cb31cd7804a44332fcf8060cf29effc78e4f3f52e14e4f0ecfefff941aad4605d658429c4abc0edc912312785afae741fd8fbe1e528fe639219e42c627c90c518fc4554642f795575f357e98173e03c3)))))))),
(br 176
(br 57
(br 110
(br 151
(pk 7 22 0x1c4f190d77c2eb6433c7e8b74e75b673eb8dd9ea9e059d12fd8f18075cf473f1339ce430d7fc5d66e371bd6105c2c630fcd47a0bc33dd920bcbe7b87a1a54e6d7c9906f4cb229539e0b627b33bb27f6481827dd595e85c0454bb21176d966a7f0d6b8ec8ae53fa15f18d7ede997ace4a5ebd8162861ae20583bf7649a99c96efd)
(pk 9 24 0x13c39775c36312ca294750c3103b3a4dfa4561c2a838625aafec4f05c2632594055f14ed62992a633a93d2cb76c4f61b225a196443357385c168b1f8043acbe4b73bd4e66a7f45bde8caf087753f0335e94933f90f3278120e1b2f937e9efc9e20b3768c8205937fdf56e499fc17ae7b814b4f1890dc9e376165910c32fa51c51bb7b30e141fa0bb2b2bddb2fa1c67fb7578d77a815b93c2ed48a597d34432c92bea59eec96fd81e9832346715327a6828ace961569ecd3c334c64d70cfbcd339e49cfa19a71614f25ae42b3ab49556fa1bc4a32586bebec1a4b192ad3cf528c9e67a1e6e7d0d1651ebdd22b5d4fd613c6edef4d97d6ca7e27fbaa920ddd8d393ab26ff9877d0d3f89e0269d7cd37f34eef89378c83140c0745fa46a321b709a9fd04d2e2e70b953892dbc039d27f14450b85177dddb55bd514620373b8437465d1558441bb925d5339528324ffa14fc62c03c31132642dd18be956361739ba75bb2cf9bc66a7f0670c6b04c3c900e061569ef73530e8a7f59165cd97aeff))
(br 98
(br 190
(pk 8 35 0xf50bc5df30ec4305966c778d4b267b0dd30997ea4bf1e219c9875e58629eed24ea7ccf7e3a182fd91abeac461c69eb063615dfe70f1fdce9f68fb705d2c3da14e7c43bdd48f7f84b8f7f458e58df5c6ebf5ce39e2d48ac1604171f915562252c4b1151348bdce589fd1671021a0b0fe8c8fff8e509f6d77b944141602ffdcf4512dee1d8f9f0f5e31485e72c416b71587e173b2d304298c9ddf117fc9686130ece874e3567aa2908755786e6786977c5ce61fbec3612a7b416485c3f0d8f3430b3eebe7adb8d87e9f77a0ecf961164366a789127ad7c16ec810b25202bd0dabea32c28ad375bed3e3b06b4310c16172f1ce4305af505fe2dc2d3ee757c49f101d74f)
(br 180
(pk 8 27 0xa7ce56e697cce144805fd166ba59d9da218554c3d5849f5b8651629457d83acbd704c86279e92c3d587fe584a64b3e3fc756e2c29202557da8cddaac963fd3c32eb08e3736a12cc4b05b5cfe8f518927bdb0620c6688e11af7ab0cf865ce5ea58d5fc528b02c5d064f519cbace14794d90cbd84c93b4e57a4172ab2acf60ec39b51e4fcbccbc6e028b20f5c22e7357de236c2af4054455bac1f8103f0b0718f6de01fec1370b3b4fd751efde4489e227a5839d6923fa58f6430778ace1587750cb039ffe8f7ae0ef5109924a62f67009fc7b7aa0c3ae7016d27c793ef1a8c3204f2c779817d25e22caf7f6259172cfe0b7dacac96baadce8327a2c32931b5cc33448b2b05)
(br 90
(pk 7 24 0x7b9f02c7a55de83383a7183292f9c8f4d20144c764209bfe028b4557b2cd422eb1938f380af77392f9c87e6ed0744024990d589f1365a0c8620e2b8c10b3c5468c1fa7ce70c195580b0cc3a3014067dff2939c033fae41096f125fad14f78fc998734c3af71dc83c923ffe0c81c8a8f112f51e8a291d895167c21bad08e33f010ea7cc1cbc9f9bb70bfc2fd74f)
(br 220
(pk 9 27 0xa216a67b1ec3d89a282b9c05160b386899d6607eb30b3697abfea617df30b9179e8b73c10a6b31936b905d155e0cd143cdce2cc14139f05ffe70c598dc2c9848ca6939bbc1d298458385183c21902e193e520c8149e3b13fc24f14f690c47a984febd8f5d39e305a2c05c5b4edd5a1b62ce8bcde4fc53870c7ba323d8391e52511933e582ea30ec61d9d43f088558f518bcdeb2874b133bff969620a28bf85ca8559416727b0ddf08288caa229b0733d58a31e193ddaa0b0d16da4f42b88a4b0aace61dfb28d44434547b2db128f389e2e1b258a5f6690596114fe9838f9c56741528ceb0e9f1e93e3209f082d5f4599d021dde86c9826431670c8f0523eac24e3d866dbd480a132938a7e8ca2e2af9173e730e93ef7f63dc0a2609fd619d652c939aaca6fbc778262f39875561139738a586cea8df49ffb36dffc37c7b69da18a5e910c366a6929a88f48f0b0ca8d2859bdbece69f0ebfe0551a5967bdc526d2186c7763d298640a3d88875ff4f3ed44e70665)
(pk 8 22 0x520135f4e2b6b89260644d085cd722cfa8ffe38eba892c524304c161925aad641370fd094ff0bbff3f3c3817ae428f6d35e0c132b4f09626da1934abe19f462b36fd451673ec322def9d050f5c5ac1974591e6299f376b65a6a325816719ffa0991fee4320b364f7492f46b3e567312c3f34bfeda258138cfa2c7fe751b3a8aaf8281351a2e9d582f8a4a34f6592907692f83b219610b909479ce4f72de603ea41779f161805134fb88093cddb0fe9eaa2fbca3901cbc053ff96738125f3eb98bc210ce4e296291cd584451f0c157c931b60d12d90b22e1f3fdf)))))
(br 104
(pk 8 26 0x1ee8c6ec03f0bd93b5eaac94a97b5af78ab7f8e857926f28c25ed950ea6f730178a780b2a7bded6789b949a4d11f70ab50e111053b67a4480bef552cbe2b73d679349bef912f605fb819c28bf432d3d8ae99c8d46ec2655aa932fa9c4421bf91496069f1753fc0e10da8cd9052af77d1939546136b82d9d69bb7b41511399bd5acebeb9eab1ec17a635e7d16dcf50a9ebeacf3f82c0cab4f917e828d7552767f453c7c4585cf00c0d189f039e1c9f11153ef16a351ef889537aadee0ec5489d31ff328c9a601a244327d3ce1c737aadae0bda3688b949197c2658554b100e6b1c020396163fbce40b44559567)
(pk 9 33 0x9f428619524a6829626930e423fc7b6a285cffbde7c32a627c171df77af762dc4dff7a5067a95156efaca6a596f4a60cfbd9f27c0959c5ce8b01bfe170e94d654f9fe02029464b7d864feecb8fab583a608a83a6a77bdb1e1d97cc3a15c4d30520e1db24a701deecd355ab2af3a2ac54acae70b9656e6ef4d0a5ecb9e33fdf68f39a2c3ba273a893eb4f761b7854130dbd7151857d6c942b39c2853576cbc0fef502a6a24bbd29c678c4b10ba2aada9648403c58e29ed27938cc1dca1dfdd365b3a1a2f33eb8567df29ab9053a3254d676977d55267d37db26f76c3569c3b3a6ec2285649460b5f0359c4295e9bd9ca5376c5ef765f511cd44af3c249564d5a64b39eb3f21279fd77def1153e4fe3c0a544f2f33de8bd0ed3d96c93f89eb28b2b0bcdf4600f251e73595cf13d3e55170a385163dc82b1e6ed46ad39214ae8bec2493e549f8a83bd674deedbea894efb42b50de575d61))))
(br 99
(br 110
(pk 8 23 0x61d5b5037768b7d8f4e63125a1f9935d017be99175cd35d4995b8e69d18df4f4d0d7b6035193ce6676190cf782cd339de969c26671cdf0e45f29efbaad01dec29dbe347b875653999d925380f4e09611ee9e030d4f8ab249f6af99776737f1be2abd01ab443c71ab5d2d07e7643f7b25ac70d9a01975cd93a6c31fe0813ba698cf2eebb2f9f6b092b0fde41e67b8a19a9bfc63c730e6ad5efbfd22ee8431fa6b1cba34b20ce19eeb086fb9bdd76cf3dca8e704f73111)
(br 90
(pk 7 18 0xeb510b39e22018320d6161944ac944ad45e2c22bba47b900eba190592a2a88447a6a584689ef6b0b0dd67f39716390b268b31df3e758cbb665faf976afeca21b6bb2fbb69115b7ceb7bbece61376dae539c5caf55f089eed60a0a1d7a02d72db64a6b2fb0ddb3dff713cad44ed8d816df30d4e67d3)
(pk 9 31 0x35c53bed5f7b1580bf2d47d12b5613efac6fb071bf933e961491ec4d9c838261de3dd584437d3dcf559fdef24978d05e8f36b7c4356b883593af969ccecadaf89b39ec587de05b0c5ea708f1a6da2e7aad0f31ecb0a8ebb38e71a430698bef968f7b66bc14d29b37a1ec262f47b0719bb0eea2f4aac92ad164e5f4465459b53e6fb9df4f68709a6a8f283bc68e5b556c33db69c7a2b01cb4e13b6430fb44305bb2d3ae8cf0e44ad9478f56141ba37c1ded45b3755f3f8da7e2f62f51b680c266ae7b24a755b2f90b1ddb24cca1aec9954edb5492d93d0a1ccaafab57af7ae8df60ea6c9070778d87b5b3359d87d2ce1b9c53c569f25a4335451774ba265389f7a4cab2b52eb7c135781de3673fbf68f65872f928ef7bfd2f2d16db070199fdc212b5ec073ed1ee4e7f9688f4f8afdcd2363dd3f75071616a765a4ca43a6ccd03be0bb60746d838b09e8f65eda7d17b39bf2e29b2bd288bc4ce5ab10e920ef27886837597defa5c64a392d751b8a46787495cab6516af93d67a9b27313ee94ee335f556c37a5651e99cdf17864977bd3)))
(br 71
(br 112
(pk 8 22 0x649c92df6b2bd21a6a1d39ad935b95247ae122bd86b7b1afb63bc3db5c289fd6e20500a28f42e42e2d408bde197ae4a834f65e72f6c2f64bed1e4bf6d9c42b84ad1e2aada20691feec36d5b392b3c97ed9ef9e1c95d739439e2dd401f3ccc3a14579784db6c9f4f42a3df7135c9ee565c5330e8a836a3261c6249dd9cd9d59e21e57133a5e7cfb39b253f4ca974d15279c859924d27cb88fe12a15f728ed3a38c16e87ba2ba8f398bd9b2e388a4437b2a154b0af2915839a93521734950b33a1505a30eb80ae7c700dcae2bb067202b1ce683059ced397b615671b)
(br 104
(pk 9 29 0x37c3fb98c49729f00d3e8a3200adb251157cc91363bf846ff3893a911ee7caa328926281737dece774497f8e33ed4e1399a4e1dd46222044e7ee6a1de2ef09ccd4cb4538e6e5e1f2d20e30e35aefbe9a2419f468ae76a4d55a1dc162495828456f8a48702f083bca751925ca41ea90ce95f0956d4e6f7e5f0444aa73d9a9f7971ec5d765ec1670cbabe9e278288f0b173fb5c3da781488b662b97887bfae4051a4450738492969f50802311142b4d45af462482d2ee33e1460ba959e7661c661db4e4be449ec9309b2f81cd1c2e66f9ad561d699c892ba9c21351aace6ad30eb65af7416c1c37cced1a5c15cf8e018929f0602a7d146ec024b112134d1526014b41d7f4f8f0e26a23207a9ed3510582e380bae02a0e22f18f38d19a676d94e9ad763907568193e72e1bbde2b3839cb0aaf56bd975c9511251cfa2a45c4435dd908650a224442a9eda39bfc2aad7bdbab680f8eb3ccbe43a9cc6f92569d9f782822783d11dc01eb5a9474c2bcaf70abdbef6c2a73d44ff01d67859bebaf77d3967)
(br 68
(pk 5 13 0x27d97ef402df57c896392a7efb428dffba62f0d)
(br 98
(br 97
(pk 7 30 0xf7974fc2f874cec3210b9be1df88ace61545193517b6897f5448aa26fb6a4dcf13c2a962f9f0b3ee6a26417f92e2185f746561b92d3c3912039cc9b053f8f057dccef7c73857de53691564858f7226a98a70473a2729fb940956a36d7d09a148a9e25e7649b9d1e67728d13c96a2da134fadd3280b8485820a7084d0515345e10df4f0e6b0d8fbbb)
(pk 9 24 0x3ecc36d1727abc836d42c783bc13925916448a8f61bfc73edd7518d64f9f23cff1ae7e6852973769135a89ca7e6a04e7f72ca2b6d4113cda95f672c3854f86905a8ddb4e8cd3131ecbcce358350edf1ac9da581bb53e9bae39d87ea707098e83a9a2a1719e7e38474d7a60d134b80c7f1821935beb690bf678712426f69720d943b9c6ac6b4ed7a0d425195686a1950dc34405a64ca1339388c9c3ce47f3c9a16714d2a19e0c8bc195607dc2175f890e277a627750c977c756c1ccfca3ef89aa8aac262a9741860f6561b684537946d3cf889da0ba784c23ee670644234e41de36789604725eb5827ba89be8a02ab7bb594cec99c3f46a075314dc4ce970aa5b1e158283a2bbbb23d56b3d2e2a39bd7bad0cf0a92b0df4f873ec3298ef9433bb0af3c4f820ca083476cb618134c9df045788131a4b5a6535157b69c90b477b622f154993451e9828459d5112f5c2a4ffb3fc2a0b349c9fd45ae170152c78161bb45ee780759fca30de657b833de9facf6773))
(pk 8 27 0xeb068a97a56c7670ac444b1e159bed42b9728c0485149e49a686b750ea17189659d8777d01c579235d7cc3e2036ba29ed3eda11479be0a1eb593df42ef76eac959ee5852f40b4441e727bdc04852a42857ecff4f80959eafe6ea2983510a72b4fa28ec317d07656828351c93de975b89907954612d3e3210ea725add3ec9057aa6a0d05eed46f94ebe3eb5eb9ee4fa8f25ca4993cda1927b245cce53de855caf73dd5e98c92be78671268d221924c349f7a15b7d0a7dd5be96fcaa27b73d9d7319c03b42e7f9aa7d1e8ae551ad19c4f192f)))))
(br 64
(br 110
(pk 8 21 0x55dd559353d4605f5b0c4bfefca7baf5610af6cba5d7bb3c1a47bd9ff5a64c4bba325d1dcfb150b94eeda2a3c37de42aac44c99be78deaf79ef8798645872fe48e5ab7bdee08e49d6ce313fe08ff23ee8753397be910edf0dfe3ae0cfd28c57b61c6ec7bd832e3ef331bece80a0906ebdebe0c8d98642b0c835df19012587ed75190a033e0c95baed83f15c92caa73dc7423f24f55f518ab8b0c32d76f862ab518db5)
(br 98
(br 190
(pk 7 21 0x19db870c968bca7f5ff4598715ee61d18e75c4e8338fe2fb452c2342a35e1459611b39df52cfb22af1cb0d0804ff858167c43a7dcae705c1e2a634194034603082dd92c85d67977d1c6224beaf80b041a3b3897a142aff06a10146c83af4f)
(pk 9 27 0xa60ee3ce3042e0b8c9c2845e21f9c57c171390cc511fef9fd1691258f4874fbec84e4f6f717865ce9332f5c76d91e0a1b016d933bace54bb84d3bdc845eaf0ed3c0c969d6538ce0e0ca2925f2c2c3258144b1748a8ce504f4804660ccb0ece7ae0c92d64a080494153cc33884c64833e4f92d088519e738d1986b0914597df14fa8c260a418b719eb3fd3e1d8453c0c20f4f64a4b132161bd506294139164141dd19145c419f8f164228f41e271d734e059464f098292f80ae4fb438fb7b7bf280ae608c11c3154747df2a076af83292fb9ce4966581f7c84163879f0c3247eea7dffdae7be9e67fa4282b5def24977e3def9dd9afc5f67df583be0c8eceedae78c3f06525ffa0672d92e7bd5f325aca969f353739cb6235f2ca9bab2d613e8973e3a09d19461d93ad892d6ba7826841665a7c95b4ebd0b9a8f44ea7a8ca31313f96966b93f6a849f45a4556132165d13ac9632c3996a370bbd452b74593a92c95ced89cbad228a42a30293e3222e7c950e0efeffc028a498b0b5d7aad64b9e1d1df2752c4960b518f006adf324c56d0c2efb098c9fe0cc9a89245643aadf41db0709b38d))
(pk 8 27 0x15b8a7d568b926facf728643b87664ca84fcebea5dcc5d6f5cf00c9e563de0b442a8a1dd92854ba8946f567bd5f535fe044150726af49a0b30797f71f514df518f7bee731908acba82dff418c5c8d95635e927d4c4fde9e351b0d9d73dc5eafa728a8f7baac53f6d9c353f80d1672e2a20515f50434a7ae339bef67133136f4fbdb0a8d25c57de438141ecb90e1d89ec32a6482f58545745e93b60b41c7fb39f5c9ea1a7bfd6a15708d51e0ae50d595e93392ef6648f434cfef26b94b1a8cf47ec6ae14d7a4f6530dd71463ccd610039d73c32225d5f4d5654284ca361bed5b946bee7286426c9a267397da0bd21a53199eebe3576c32e12f)))
(br 85
(br 163
(pk 6 25 0xdebbdcf64f17d520d5855ab290e8b6b8a485f6e3754624893cf6704d932a5d73e086b5b5f69bdebd0b226d34d99c346ab08075d5f27a08195fe5)
(br 167
(pk 8 30 0xf5429cc555a69b4e3e6acaad2cd9642736486dd2a91b2766a4d6194458cf0dba7b268106572f59755a561ae0abe9442b24d63115c147b5353f402a3355389b54f3c4da3cd63182e7be8ace434322a660d639a92d05fc7f27bb6b081383b4f70ab5aadcaad29d8ef0779b34cacf6698dbe8338fed9750b9e585bb2bea86ce3762b3557d75b415b764abba6676f8d351ea504624167167ecf551e39ebdb0ad7f0c27dd6492c4b6bf6c5d4d4e4194a721d8f04eded3893cf17609989ee76b7d28cc46a4aa0c783756224d79be50a8d11)
(br 151
(pk 8 22 0x3dcd5a90dae93be689b13cb3761644ddb3bb00ec4591dda79924f429ccd556c70ce6c4411376522f52ca8bd6ecc99b06764163d6a908a17dcb0af42a414bb375258b1d0a6edf673fa7ab519b5d96c36b0a7dba20f6b0a6fe9fc68ba2e6a6b8d9c83bb1b353581259dbe714be64f64b53b46a0595824d8dfa21b672ea6bd4b21a6acb19b9e0278dae7f619cffced992d3e71dda0c341a549b670626c207fe354dc103)
(pk 9 24 0x1567f81b2c3aef7c89da12c26ffcf1aa6c22326bc136b612ac55045603149aa6fec5d7f846ca2ccd06ed9356aeeca76861d5cd656564a0bed3c4f22c23b4d782e786592d627d1916fb8622422a2258db4cb082c0b3b2dd99c0abd64a78227a3493e09049e33099a6dd8194d353bf89e1339e08a5177413e781a274464fa258d7213c44969c9fd362a33d075c625d0ce5d5653835611eb4c622a9ba31d9417aa79460a08ac9adb165abe879823ae7233353fa8d78d485a8c358e0545b4d04e4d45951f5a8bff3417fdc330cfe4d1fc45cca3ab28c757abacc3aa414d5e74eb6ec5669999a939b5936ff568fa36bd584ab5eb511759fe1315b4cfe3fb7609fd0d278d4ffce0dac2259bbad014fe7f8cc164b0d41abed4e4b839a6316734c9b3704591df55bd5aee7a273be8c4d62b044f5a2363775a51c10d338fe6a5b63c6e6c9419b3e965aeb091b8181))))
(br 188
(pk 6 20 0x6bb544b3017d2299e0273ba17512e847959d595ff3fc2734165525e12f6a2b5d6123f0ce2585f6130d9363dff20e54e25667)
(br 190
(pk 8 24 0xf7c0616d3eec6ef9abc95c2365316105b0df5ca41c44bd2b2cd44661ef1e169151a7c96e258492fb1ef5ee80bbb678037d4f9a5749686f359e17a6059514dcaf71a734841f974cd34909c11ce4a43106ef1514f9e361b2f9c2b0bcb457de0d9ecd6be2f2eb254685059e361abe3313cac62738da89a5f4d41106e2819933e33a2a36ba735119af53eda78f1ef74b0a88cd560db4eb97592536baf544ba2f82c56f67ab242a5624dd29abfa61305)
(br 200
(pk 6 22 0x192bd199be2ada76a4ec3661951a63c6a2b110ad119856bef4828c35852f80bae7aaf4542c6aa3ab1ae760d89b945e3d7b6ce738a856f45ef9b955fd334ecf06cb9cced772aefc1)
(br 90
(pk 7 23 0x8673e45cf7456bbdef8bd5e3202d702a3c6a3f38d194655f0e183278d7acbe022b57c9ed70d8167c4505307016e86c69cbbc0a16945df1e254f51b0ceec356997464434a6929deed714696f608f7d320e06699ae37db35c0ace0da7d864f0182d61)
(pk 9 31 0xf51b376027b99aca730c966a272816f784162ff7cf5d332608b359a9893ffe4a2cc3fb84567b75569ccba843eee114483c159b0c92f984497f9472fb93c3de1191b609dd9c354883ef8eedf347e996e3610b1e64d5acaa33868fbe732ea47ab4cc930886da60aaf36202967cea372ac2175051c5560afa43bec26b29cd44162ea93f7d86421920f2b4c36e7abe9b374278a5c23bb099ef455f74731b192737169fbe0a317d828ef538bde5b5f76c4fd45f79438e0f3f7c93980d5f1dd94ed376cb0b387fdd7bd7aeb19bd2a3796815653856115ad92e89a88b09782cced37b0f44ffbaaee9463dbe02fdd8640a2cc0a19ac21329d6539b94fb2b3ddfe39fbce1a30180a22416a7a8d8bc33ef81bbadf2eb95059cba6fbec26e505bb62f33d7cbba6c1c209c3cbefb9d586a86731ddabeeab4921b15685198a613ad0dfbe0a0284ce6a232ed870e496105a8fbef60ea7bdd41cbadf17cca24c068a2f33bdd679eca7d7))))))))))
(br 99
(br 211
(br 167
(br 168
(pk 7 25 0xab26bcabc7a4b0ee9e633ae08c9a798956f6d896871569b7911618bfa71ada8e56e311326118bf88387142f18b2cb09052c266a634dbc9fd141b89ec7d7639e886313db674aef27a719268a82022ca2b907f5e56e19e528744b64a0b5c870e888c9b1d04c63f2c92db88614b9dc1fe59939a64c5488c2c3931d2abadac57918092daef707f7534c79851487338f)
(pk 9 26 0xc92f26133fddd3138daf74f4e4d3631ed28c63f13c17c3fc99796173c0e8d69da7a770fce4feabc334ebcdd39a6afa1c47a5a5ceb088ca680b0d6406e11887933870ca68e1e7721ce50f35579d689603b4af56bc89ec64ed96c71a70fc94873f9cb6a0c889e2aa1e5e7282e790ead2b26964cc5d190f7c9166956dae4f72bc32463a8438fd46e636370ea234d10c7b8e0665f9433270a99e08876d1272256166e99c365845e9b5e62c3ae17898177048cad228a6aedaca759793b258562f556babe1b0add5597794558a94b0e8aee3006e8265eeb48c3f4d08248886de6683a19ec3af4f25f5dd3b1c3d61810f5612be3f09deeb27b6d3689b9f462147bc9079e0bdbaf93d89c4b1304f4c73f30bebc44a65cbebb806085e03afb45384cd6821d3fbacac794f9abbac874d6913fa1e4957cdf27b5c431e8ce56130bf4cd37b0ae68cf04d47bf20dc8206f3603773e8c224e497d9c23f2479384704233cc14de99a67b0881b89de4b28712603d3811f2a34dabf1c1e8379aabc331))
(br 171
(pk 8 19 0xbe74e06bd3874d2ccb89db245953ab4cc0103a304609469e5e846aaad73cf1a8c888547ae74e6b0f358d2030993b9a27250b02e2cd7af02d3cc65113c112d721eece46847aed35aefa1ed74d4147a8fc88f4f3fa2d462f73daea20dc9b1385e432132fb53ccd1281ba5f7bd2e11c13cd1c33128c14ed6aa9b61baf4f8751a765ef58f1c590fc93d688bc299155e98ba15d3552bf719659d7593c5c793b28cd5a019663c5558547ec87bb27f39ccf24c87558fea700ac4ce8cd5a6bea594885559fb6bfd)
(br 151
(pk 8 33 0x75746cc37677d7e803ec2620ee989f2e64ddf57986bfae1c7afd6a327cbb66369e4cfa6a3f21cbbe233dbdcaa1d7a92ac9b4ccb31aeb87658d7656a50fc4f6b0896664db9a44fe7149aa586beabd6baec13e92796d89b0a0d96e73484409b19ae78bc6b74466bac21d4ce27199877bcf54d10cd2c65f71ebf6090402ce26632d792c9402c629720eefad89a4c6cb0c609c8372098ca8b2f5fb12e9f864d9edd956b3a1f8ccb2995f60dcb805be7bb3b1c46d3138a847b4966903)
(pk 9 26 0x1fe2ca86aa4d2900c4f29ab674665844ed547b6bda82a273909fe2f5cda4fb29eb0f0c5a916567d85e620dc678f7276c9874fe6d1b36b519eba1e9a91fa0193f0cbb8c8fe5557c064f591e769a9fdd65845e276aa8209f0f3675f75e45650cb0ca328acb2a71ef46b453b6f3cd7a364e4a0bb2f7b2daeab0c6be3b304f654824e414a130d9aa881f8d8f76b36674169855ec2911912c70c66ccf06517a88c9cb264e8c4d961115392e275afbb2a3649befad34f1ab244c0c4f6314e666197bd5354633ddb4f2c8f55a539be3108b0cf711b1d610d97a4ea26a84bd64dea5b35f19e2f518a5ae335593b0543117aadd3d08589e26c934a8a0f91340d04c6ad0dc89a682597d159a47afe55b92611df7838a4df29c91ab2ad64ec8d39653c369b7389e065e8ec1627b4cd342f234e2b5111097cecee87b52bcb2427482796a2032e8d9a7e8c8ba67179bf3b9ca1e61b31c37ae0ca9c67b4ca0b04c649972f873f4319951205a0847cb4c7a205ac2518b4e3148b3a2ba263a8a49be2f4ca7269cb9459c73f41911065ecb0919e0ec99225e0d88f3ab29a8475f1eadfad2f4b1ab2f60892ada3e7681))))
(br 218
(br 110
(pk 8 23 0x1f6590b0357c522d1b1c966767cbd8245f7ab5748b163ea7de557a7ae61a2f12cf13edab496bd257280ebae2132ec1150c68da62731f0cc3f2150eebb50074d74629e5e97b863fcf8dfed804fe8a829b9d1bfae2a76d3deee27ba0e2630e1fbc0adc70496b621d964ce4a039ee16277bce77427138f2e91e9efa03876f2676f67bcc46b9d57c6b8e7bd6837f719683bd5ecec060edb2449ee4316cc13f9bece9eb753decf2ed187a95145c7efa669938adf76998893e4b23b69406af01c4ebd5dc31a77495860dc442bfb6f24a6763966838f1551a29ed61)
(br 100
(pk 9 30 0x7d15e6096af725c25bacc6116dbef6c6b6cbdd06be7c381bd68a397f8cda497b1565edd9ac08c53fb5c0dd8642a34124a3cccb0bec5656854979ae49eee6127dd56ce0c4268f0ecce824901dee435a585f186b117b3e1c0ddae737d8cd3b0093beb51f442f57cab6a2d085053e1d81bbdd54926b4567f6bbeca86eead86a3a62ada9fc9db243bbdcb08ac554450c6765ef710e98e655f62b125612b6891e2d126ac116bbd0ceacf5c6f74f90b5ad2c26ea9db3b065eee60cbd99da22762d5e805ae6b0ecb27b2547a895158d9b10063cd60b3533bdd97f5464b21c4b7f5b24214333aa7027ecfa6d09af99d7204bece6b294eb65f19a95f43a3ce67723df0ea2398d412cb3971faa321d70fa04e9da7f5df43d44fafb9f06536fcc968b1e8ad749ecbb45251e966167d4f90f1519ea0b711ea2a7988a731be4df69f0493e7a5992a3d866ba79aed2674d69f1ac258e7f14e84b2d7d0f65becade264e191ec76babe9ff449278ccc256939f197ae756df)
(br 50
(pk 9 43 0xb2fb9c9a89a38dc452e7348f5067de510c21acce66df7b9d586787ba138daa92509cc4dadf39436159384defb3cda22eec510c646f8b4da0d84aad1e61a8da0e7d0dbec260dfbdec1b14edf569aadb02612691e9665b6730b5866f94e4a313d9795f7105a8d6e2f189650e3944437541138644ce541cda65a09db22b38cbdd1540ca7f72aceb0957d92ad3c39fd451c60309bd844fd3dc64f66d1173b26271968d836973113c8394e1a47539899791e2d033742709188ac3a734bb959329c7236471bdfbcbae2019385f15b26fb595cea8b3db0dbe7d64d162b7bc4efb37c197b23c6d8647898f65e53d9f7720822f67d416d39fd2e1b450985a8bf718bde2f01cd03239f2acf3963defbaee8745e0ef0473b2adedf6aa46216836ba2f271edbe5381c4f414208a693c266ad74b8ad93044651e925b22727a7d8637c0d0483a5c5e06f8e059b5121913aca3331eadd63bb09c1997bb82ad1559076bb6b3b09f7025ed86ad17f6c47fd86c19eb3539444a73c38565ea306dcddb01824a9776b9fc94e918772fb2eed45b9d8e31e5fb663a5bde9a10c0c8a554608a283711e2386249789d61)
(pk 9 35 0x16c80dcbd2aab4bb8966bbfb95f82f7acf1fcac69478d3f7713484f7bc699fd32b0415f74be13087dcf4459353e0acf0b1ee540e08b955371a8b2d5eaf373a8ad50c873ec0e973c38863227e693c335a00f67b988f5bc13dd3c26a321c3b05a2ab4e61195ca248b4169b5def3dcf0e73349ae6acf00e87942bf8a8d565dba706521d3e690982e09fc7ae7501c038cddc5b2323df06cf4a2c9ee197ddb2ad10eb8ea93981525c474d3ef2d25f55203c17cdb1165a699a45393dca82cb23dd741ee85427b5e0b88bd7ace92b9e126ef280ead0ef1e9c86425862f668ad67b0c0c471fbb5c84d725e0a4b4d5672f7b38e780d9d9d568f4f72f0c92f6c9723da6221d82c12392f0980c6216fd1c861c65db1134f5c43c56e69ab5a80b2a9419f7c1944a3c620779126910fddf46c7daada6438cbddbe186fa7345f592cfe9f09dd018546c2a2231249be7d8c854bcbb7733bd869f7069433eaf7a92b89539179f6a306e3de1a3df5db58433f6cd38231179bf8eda27))))
(br 204
(br 151
(pk 8 26 0x1cef569b8b9e2f19e4aec92cf6439642609b1827e4e4fe1ebce73c4c67fc304e3597c920382d44549496f769a6b5c260dc63410d24a5c82f709bece6494bfbda66f9ce1a544bf22ce1cf8e42a357af731a0daeb0806b13c81b8a936f661e99be3de5f34c9c037ad5eb2fac27aac53c73f893cb08079c6c6341692f40dc364943b60e35364b0924e41bbb9766fbd22f3071a4b77f2512cf9c893d700893d7e3e42f4ed8ec09c93dc53e17ebf9c72b609e41273ab51adb282733cbd8139db2cfe58bcb597c69ee6bbe1cc7e26ac91f1bdb2507d4667a6f43b9e70c02bd0eeb47b7b93c341bcdfd)
(br 123
(pk 6 21 0x3fe1cf9cabc0dd05f434c1c564f559be0901d9d13c197f269ff8826e78b064122a072e31a0cb7cb7a20c9edcc4eb3f74eb53ab44f5844bf203)
(br 136
(pk 8 25 0x154f3cfd1614227e4cd231108d1992ce546c30c90421588774f39559a89ff40393d8ceb9c641c7065f593c326988365bcda0b1c4e06018c689718a98c34624209d7349d6d72081d19861b1a8ca9cf751ac20442194106e14e32fe43b4e090974bdb15b9fcf64d98808e7cf4baa929c36f20d698c8bbc1e701bac225b18622731b81c31377483a719613da6b5de437e85868c3bb26065074339dd063590d73e868338c06fae31156b4d7f253a7f100c077b89d366f96e5b817bb5cd6030ea78a3a797cf71b3ebd8c30eb5f077f40dc776195ea0906e8c659908d1f7cb0c55ed244f155081b928689d619f)
(pk 9 28 0x64264b9f26f13d9aee2c706e1d4180608938661d7974fa04c6f482d9d33b44343b579750e9ac76b835086cbccc67b6dce5bc10778cad339ccf252e3d7145744c96fe2c971b9f4ca415bbc67c19ab38aaf0c0ec6da6c33dc9cc4fab0b5096025852e4ac36a82e2e79655746186fed46a62585aee7a8d4e0494e9b5d2c929cabc9606e1961aacf6276f89d62c9e69aac7b3d20721cc6e21c12d9270afb8df0c93c8caa201ba786eb986c993fe8df73ba38d595633cf6484ca73b6f758442fa2721c62a2e73fb0c337bd638fb80b1341809084bd32abd196babc13634b83532fd065c93fdb0a9539a6df0269f19f27b12f9d8e2727cc4ab7bdcf1573a7c338656ac25e2b66c36f52cbe92c932c546c306cdf26cda0907e93e3b39a5c55a613e18134d3c56039edcf03))))
(br 190
(br 100
(pk 8 24 0x13b6980e7b04aeedf61785f6948e182c34264b7bc79874b93a90869c9eebb351ddb2c1dd2c01491123cbc3bb7f2c523f4b0b5c33c96b72545a8cd2d74883734cd6084ee3c5485493b1dc8443a1962d7176d613b026bc7783647fb8bdaeaf9136e4783734cfbee2f3bb7391e2ac38f78f0772f7da8d2c73584f7829e0471e045e1b65b5d462b4446112454fbd34bfb9fc9607744b5e3cd651584232f9f)
(pk 9 34 0x2b0d34f0372a845ae9f4780f048c555841257def35568921255512cf73159a7f4fa06e07229ca4a34e9e691591ff40dc445b2070452546598b3c441babc6ab0954a17bc12347bc128fb3c861ddd01bbe9788374418ffaf78a824b3cbcc61db9618b081915b14f5694ec957c127f518429fa6160311915122169398063f109893fd902c06d4319b3eebc69a780e3c584421dd1ed73fdde22e9078f580cd29b4f946d51e3106e05a7dc497c8939a8a654173d5a2a584ac2ec1738c53dcf675148544b09a45603703111ae06e553609225058c8ae2310ec0b9f224c6692f3cb49f2f130b16987757a443f9b048bab65228a5385b0428613f2d3489e891acca4d81a5c5e037584c6e3bfa7db88771539a5cc658b5c26a373ee1efb5699cd1e8b10c3b0fc03a35ba44c616ba2b4ca115793ce473f4546c9f27be9a626e2eb12512c3458220dcaf04979c55f3fbdc0dc7f0b5188dae2f24dd11e26c67d1884cc603324455f1a037619500df48a5392cfeaf1ffde32dd311386376268b2c20386cd9ee1f8a45506af25a8b488681ba8cc371b319616bb97b))
(br 167
(br 168
(pk 7 17 0x8a1cec2065638f07e9baf06ba7b72ef046c2117f1ada91e7f4b26c59333118e6247e993fec390cdb26a3579ab08b7c3118eee425dcd391218e38ce37ac4b6c4fe27a1878b21b140371a027f27a0eb8932a18ccdd8ec36f324d042670e5bb592c2fc79b08ab0f0ce28ac77)
(br 179
(pk 5 9 0xdd740deed790a080b9c2c8375842f6989f1cfb0372ccd4dd5ce59988d)
(br 212
(pk 9 24 0x107ac5e7239daafcba6d3b9a93a92c9baf12fa66b8e08b198efe11a29fcc71e0a1a4c671aba65f4798273386da611957df7bfbd56f218909e5a704969211b4c9e4b395ddef0cb0d2e2b74d39b6753d2188895fb1165c9fc49b1938c6459da24cb35f1db9714308c4c1d48ab25e2db6a31a0e383aa108d7436585542708f75f71867b1d4b0a6f2f8f27b6ec3a6b2b1e48fee6528c1aaf594125adc567f2296768572866df71663ceb06ced31046db38fec3b9194210ca4c9e115bb9cebfb353cb4f1ce43159104cf8a5dc937f5a73ca2909cabceb23319fc930ea0ea3442541f959ba88d610ad87f61793846c73de9914678241c7390ab186ddc69ed25bed04c63f95a1ea373c0dccbc33dd6134c9cf79555884f2b2fb2c27f997df23c350459da2f3fabe3fa4cd41a2204e2d5e113f9af4ee8b26198b4e6ed9)
(pk 8 20 0x124499886ecbc4cbbf563ffd86202964f0ee7d9656f38f1875e8b396a1e8202e9c7e61d188b0d4cf133a462b283396b9cc321c731e3cc78257dfc6f99d403c78443f410bcc4d4685eeb189fd77c82d687a3d2655a084da7468709e98d3826e4722f98c5606eaf34e094eaf82f96e3f4f0d369d91bf673926021b1e2792e1e69d191eff3b94634d0db2634523c6819d3131a6f70fed93a52419c7b4dec418ca5986da134493c29d8776deec7376c3fb1a6bb86b1d86e7db3042f87beb0d37cdbf6421313cbcacb3108844c4980c10c86ff584cac2119daa31ee2ad39ef966cb5dcd3c7179613dcbe37))))
(br 171
(pk 7 23 0x1178643419ca1e2728dfdce1b4bb1b81b87f31395921dae5ba7859c32133c59098c8fe82c37031875f3ac646fed3764f2c2a27ffb03565b41a666b4b9cc7977d0f1fc9682c0c9e6b02376133fbad3bc62d75b9a8cf47ab5f7f475fd86df1b24d56e3d8d6eb5836c95b9a909fdee677c6f873e335d7c5e61c3cfb5e86cc396da184d56e87abf4459a3d3)
(br 153
(pk 2 1 0x1ae4f)
(br 179
(pk 7 22 0xdf35fadbb63d649e4b3f84452c735219664aaf09e63ceff55e4ee6758544433bb4fc9ec3b2518abd7769b7ec2def1084d5ecb353f939cea5849ef79b7ec6842c7230fdf6994122779349a86aef0469c79acd9f65410f2c161af998f055e4b7d8aa2def06e25b3a87bed043a7f1981744f75f09c96a087eaf86cb095f2c3361a6a97157d84f23d303)
(pk 9 30 0x13d5adafb4f413592cc6eef31a70be1f8c4e44f219a4363cb8d0827d38feb6c5578c1b5b89de3e778b1113589e359623dfd643f046ace58642affd19defcf087e8c5f1a0925cf03761abf44af868c89deacd606e1939f4482224ee5e6755fc6e03b0e2c78c36c6512e6141964bdda27150c93c3f35b9c0cb71653c34325225b5026e9e777387f1a0674f864ef46e8312c74fb6770594e1317b0d08a379dd3c15cee19cbe7798ab9dc9dc643b80cdf2db19ac97a35cee03198fc596a2cb9c2b05c1a23483bacc791eb72aaaceb5b659043b11109691ed41790586ed0bf9a8f1c781c62a8eea3a67584cebda1b57d6e4ee344fc38b1b42219b7698aa9653826b72c86d5872d4fc32de082c3ce22130d033696ec7421d9ec897b845960b16506eeab34ca9040c37accbe596a01b9e89a6978fc6e5b8d641e6423f849936e1de8dd046ee8bd273c593335fb8dd9ad9d1128debe63965db7398d3bb873dd6f562efb76aa64d9d35ae31ca169864aad4a3728df4c34327242997ac4b3ca784c3f6d0d3cadc67e3a889f860d0331ce95dd867f82d87e8100c9e133b0a09a8d565d3b4334c06fe06e27e1bec43738c61e3b71e5b68318abe2919a0a1e87)))))))))
(br 190
(br 71
(br 112
(pk 7 20 0xd42e7b7d5d2100fac8a6bfb3e8ac867c1d7de253836c606b843b6a033f9edeea20b958371f4d20a7b6390e193efa96216dd3ccb056042b9f450ad09513c86e8858d8615fd3dc16e69735d0b44fa36c7397f83fc430103f739211eb1c03057293c0bb64372454b2b75df250ec16bd39a789e0605815113eea2b1ce46bd71ec6c4415bdcf69ed7512f)
(br 104
(pk 8 27 0x1338a49efd929c12765ee3c85226a227887b8f8a63cf932a0e5dad0f4172e0090730e8529cd69f8f4505fad72b4c45dfb5e1eaf6d35ba7c85c7e8f4436398e0a294557d3c4927c1873093ddab1c567fb4c2861d94785ef56b187b6b23ea19a91f3e0ef8596af82d2a8cd303bc248b44032e399b4fa6d70ee8b1e05a5dec3dcbd68134d900a7818ec9cd7aa273bda449409fe8f455688644bcb4e506637111031858f546a908bd95)
(br 82
(pk 7 21 0x8f6743a8aab51916093c7b05877d61fdedfe3db4cbcd6e94ecbe34c3bcd39da1446a372dd25af2d399ec266301fb846ce9caf5ca490b58669bd9c7e6ab6b3cb507e53551b12c747abc94c6c355aa184d5f0194c34839af24542331)
(br 98
(pk 9 39 0x105151ec92ea6b0e80eeb33a8bc23ea5b21621e510fbd5a733ec15b12ca79a7678d5289f77c738090c11ad87569122173fb823651db69407758acd4fe6756c45fc4295b8685d06eb213d2085d9ef159e8a1a913985f709c7d4fe59a322886411a4a11d712f120d25bc617fcc479930be2b117dab5cf649a80e0ca424385e096ed73d0f712278d33a89fb117d7876488ffae3d6a40577a2976a3416902db1259fe1ab71782305c89239e1e753d89c6af764ec81e3d227f759a81b1e0ef5eeb69f11e9087ffb08e487b878f69abc850ab71edad3f8911f51de7b8ee9642b84a623492bc926a728b049f569ca44fe8a0a710d674ff4f8bc162ca10ed3c1efb92f042fab457297ad4e62782e4fd0ffee4b31234f62b5dc117645c2f6973c87bfcbbcf9765585929c5d61182558bc7f0d8f34e0fd2ad05ae0b3fd1833c5c342f95e3d0f60868898f068bf1256b91e6b758591f3e41425435690bfd3c2a7bf138b5489cd89313ae6bd11c2567cda7d3fb06e428f71ef7b9472fdfb24aac460ef847d0569095ecfe0dc117d05b24d42ea353046bd067db921c3)
(pk 8 30 0x4d46018a15857dc8dfe8a3d059fc0a5d546e5175af9ccfb16ca9a4b24a735b51ab3b35fbcfb3535f09f417865c66ec56ac39af49feeab35e5f1cfee3157a0bdda29a9c232dc36b80a942a230a1876ada77bcd7679eeab25b9597d46c494c9e015dde1cbe98fba60b0d659cacf7bb3a29d4e3c01619ffa62339d1053d376446fed734c44ecc7aadca73457b30fac2a235e97b9e35ad)))))
(br 78
(br 154
(pk 7 28 0x3d5dfa3d020b1f78a7dd223796582816bbc2297cf5539c40bf3f6f7989598edb218f55df625f775ef119e37b3edf4ac05492286516c8281b844f5843d05a11780a49019886bc43aeb72be857a6c48bdc269859e5617bc063d2cf1c2f69d78748063fea2c858915becb0b9)
(br 158
(pk 6 17 0x296d38d93c0308b4b0af41102d19a697c2beb2ac37144608961ad1a714866988d5ad74513021defb9559e518ab9ebbead5ec1)
(br 168
(pk 8 31 0x3fdd901b173b21b024b658c55fea7aa51e6b447893fc790bd62b2de7c02b778d77d3bce943c83c42e3d3b6c84fe917ffb24a61c9d4ecd7b2c97ce7eb6d393e9602e3f1374419f558f40a1b5d5d9d682d3bd31217d694e43846be584bae569a0bc8441b795692d594e6c92744c6264f3992028d9cd0a7a8b928f5063cba29fcaef9196f3e795de273b95611280b2f92dd61d765efbdcb0abc92bd0652f05fe6be9e728f7af7593a5ec484cf2f6057fd053096172088821dfac6658a45ff9de4becb3c6490d8c55f2ec269f5bc5)
(pk 9 33 0xec989821b29d56731e93a92c461d5a69e20a7b12e7b2628c9baab6244669b49cfc8b78b41a269a2bf8d24fe127da89e7ac125bedc35a85c42ae21fa7daed38f27c1641bbcf5e26213c2d2830fa715c49d4b21f8c4d2e79cd97ca76592d924a1b2c23d35a3178bae70182e106559497db164961795681d417e3d14ff29c860b85ae5849d5b157de4629e223ec7fa785845cf71f9802ff4fb9546439fd45961d6243ab840a8f2082daa2cb08bf1c3c857a69e43a2d562ac4b849f7f42e7a8c7fa518a3cba8bc4c22e2956ff4111adc22851ee4176cf34ca16a6caa9249cee94dcf5692c7ae75118441a70445fe2732ee7a1fbed6ebd6b97556c95b9a7eae71eb5c4604ff10fd93973d5b05f31ae39f74410c14f3fb69c5ee7ab494ac2182da415e31e411318f589e42914b3c45eecead90b9cd92e1158f53cceb04873f8c48ad5aee7ab544e31e69e244f5848f727b8d8844c5f5e7b))))
(br 110
(pk 8 27 0x17fb1e033fdec667bbfbecfa94e79f156b97b679a7f335c861bbd3af02d3e4a3163639a47f8ff7b1aa31ec3653674c4d1673f11fe69f5e191ed35d33a69b963c5546137b05d125d1a0dce2018a85ae531b881bfb889ee676bed75433dc0ef79255e2a2198c26a3037712561b50563cd4aa473151135e28b008191f3e1cfe8f8f8dd569f6acbb92279a743f700806235f12b4c068c5b3f4c4f57fc1)
(pk 9 39 0x12d464fbd096051f7afa0644bb259152f8d1642c493f26359f0d54fec666edc482d641c83eec3505c320c286bef97cfa234fd10d7f416c30164bdd44246a02428b717daf8538f2165f18844ff75a2c83b0db4f5629d56bd7bd324b9e35ad17885c241c57bfcad0b5108fbbed1e0523c2a5df4c12ad15bef89ce870086545b24ec8590a7d4442ff3aef55f82017121170ecfe24aac02343b47e24aa4164908b4deca3413493e8f1ad70bab5d641cd3e205013f876c4a50169eaf217102e188961bfe1d82c2e2f08a0a3dc9a673e24fefb2f5774f39f0c7bc783710a15a62e06a59f2bf042fff9078fdba1ecd452a32523e7cb386e850bb5d0635e657f932e38ac5d4f7a664f8413f78ff2a676ea2c0b4215278885413c46c1581710ae49caf5ff0b9fd86c4be9767c3a822eb230af28ff0893dec3fd3d3e0339b430b9cb8b5b1c01888d81606f165b2f775eb9a943836eb4fc56c302c0df5a8cc11818078e3373e8804adc92f10ad7ed61))))
(br 173
(pk 0 0 0x0)
(br 197
(br 78
(br 100
(br 154
(pk 7 19 0x13bbecdd89d546661dc54fe2be068822560154f0a29c5e45a39655a15fe698484ba79227f5656ea56e7f9bb0fedcc3844c9a74b151a7782cfe017fe48772ae88acadb3df6df10b1eb095789)
(br 166
(br 77
(pk 6 16 0x45cea2b537d1ef49931f8df6ec7f99956258b9627b69d4c6a31af9151f44a26ecf69dd1e1fdb9549d2192f2148f712f64899326a334b)
(pk 9 34 0x1f42ee284cbc875b98733a560bd4ef1971fa5ce64e3c0a670d9eccf3d334c662b4904f53e4cc9d5bfc25a347adcf647b76f8d9d99cfe69c29fe33233d261da847441311840b9d15466ec6efdcf6d31989d5bba73da08963ce614b717a891828661f895f1b08d93357fe499d0be2c1b23376cce050eef8fd2558d92453bfcf4b55127b9f5c2695f40a0ca8242bbb2df3639cb9d42f113486cd714b261f86d464b7da3d04c39933f29da8456a1bc9f7c2efc5c95dda3c279e60991917f18fa851e82e129be30a1fa4f674ef4987493382f4a4902def4c64c2aeedee1b354fc771eca6538bdfe7bbebcb492050dbe37394c3b9edbb41c3569c28ffc99eec56033f76d44cef4b3cc676782d215ee8394cff065ab4cce1b28f3ccf8dec66f484885f7515193c5e6af4ac26ba2924874fd890a1ad910738899ecce5e10b1e839a8090becc9ab3da7ee127fb9eeff38b7613cc3c29584f2b187c951924d4770dddc6f8e2cc933037eeb0866b8c566eecf00b9344ab20e1364dc4667b02aa18773fc57e9ba3505a4ef9d51e49475f6d38e5f5f330e6c26ed469ded0dae1947bee2893e945be30ee2b59edf))
(pk 8 29 0x127a284dcec934f8956ff6b81686f9926154b2ad0e5bf17a4296aa2fb451145732c9711551821515e981683ce3fc7fd589882b8e6422fe845e39f89323f2dd3e3c25cc9936ba7988ec87a94bc9e25265ff628a2799d8fbb86c38e04134cc10538b1f890c517889eb725b5dc589420113a63cff46262bfe176bb889622e7189891317d7c13c0a122ea49d4b08258e724b0ee3351624624eb8932fee737c5f161ae07e8fe624b2b44c8a132c3d91ff1609f38dffb19ca85f2c5be9aad924142b533a8bf645a9c835a456f95a9622c838129d5a014b624bcabcb0092d1444bbe714b7da1efa64e096645854f1909515ff99a3)))
(br 104
(pk 8 26 0x15f7314930b8092ff0bb67b4cad771658f49e065fad31882c34e320c8d3c3b4dbf4ff0a41c7f724f1e9f30b3840805f61e429cbeccad30063078a218f4ff3dddf397d3e9c86785bb0c470fde54b394e5da3f13db68c4f01a2a3cd256eeaf187348f7c43da4a67501c6211e12792d699f7625dd83a8c97c062af98f55e7766d01898ff12eef16045ee6fb9058227f25098c8c5084216dad88c5c4d27205b9e99394a219be2b09807fa0473afac9385be67518a82a2c5842bdb09be93dfe307d3c7)
(br 98
(br 210
(pk 8 32 0x8ab84d24b43f19e61dd6cb7221664b35437f10c8700f122acabeffa2c718a2e47fdadcafa791e4f2c2d3414a3f9a9e9c5ec25f41024990e5369964b31a92d29a5ff0b9d97f512b4a3a9fb3ef2c4f13c2d6e05417495bc2088e8c84f8241e3ce2660eb9146a33890fb4a32fa029a5c4bbc6609f52ccb8f017dcfaf6d735c868b014e941350c8581f85a7ed1c2327cc9623349cd59fdaec4a3cbc22a7c1a3)
(br 230
(pk 8 39 0x2502a86c96c443624e426499655f713df4d161bcc2ee7758d38585f5de7492f8f567b6243b844302fe6a26f8995db48871f8a6f4b622973b3a43924c3886ffb520b12e1251efd2df88ffa865bbacff721f34b53ce48ce1afa11784499cb32c5e8217db17cc544334bfe4f38ace3ce106537c96b6221be63d69844d272232cc549e0a3ae0d18e42cf692302fe8d33f255def997190c2194e6514e8c13dd460a47f3a8a602f191eb08262f8f78b5f1cf13dfecab10d641a711bfe8b5df0fdf64aa382054f0094dc54621a285d1629ffc12b7099280b966750beaf827ee1a583abea2a34ef2c4b2fb0be73c86585ee133fa12befffccf9a7f0874c11a70bebbc9d6c4b2cb7bb88842d27b40be0bda13257b)
(pk 8 22 0x117f64e9156249b9e133fd468f066088664423f6b8ffc404daa34c92fb1b9b6bcaffa0bef6f98fae961a509908fe322f6764605c2c0a11e9b5cff547784df33d8bdf5b4329e209188842194538867ed1e0254f6d709b6bee58c91970a3c26dab3dae4f0a90c104bea9966059c4bbf6c16c4ce8c8f441a372414a6d1f8f876c4d333d1e496764fe507e725d8860505fd1fe2cc144c82051114f2c708c978323942540595148b3133fc2efa2f1a76b25466d4f47916da4f7d820ac7a28bdb7884427a9acf25f3a443765acec223d4784de934815c22f994e7dccebebd9a7)))
(pk 9 32 0x5139d0a1d01d32da7db53de2d3fc69877acff5e89b3aa2562e335d37280ea629d7c7a457a7ee7db3a53af59c4102b89a95d69a68508c14e4620b0caf55acea8bdd4611729fe8a8f29e48579e3e8f07055ea8c93cba669aea03b25e956d5846eb3521cff7d5b2678253acf3889a8f4dca5efb8996ad896516b775b12d77127b95f54777054464f459248729dcac3d31919d4d5669c56d47845071d756fac9be34fc3b874d3bd01c2b44c1cd3c97a7b639e6ec2d29c8ce1dec7bcad9271192f1aa0cca26583c23d8060a6976c85ee3d73c968f0d3bdcc1ce20a598b399494f600c1785ef1528ebd8627aeea3624b325259e8114f439228c148cc912a29d6f4b0c776bbb628bf40a2b1e9959e2b72349a80d321a79f6b951e8bf6d75842c2f8c262f2499deeec94ebbb30e5615cc8570ae78754508e3c8fad57d566628d3fd30905655cafa8aa37bec729c0adf))))
(br 151
(br 165
(pk 7 22 0x38981bb0d0f0892d7a4e4eef63fc2c11f7410aa15ac2ce49198606fb118992430c4689414c369ae85cbbe6b69b2574261b5e4b045040986b081deebeca8b0bee77176089c1788b2e50592c353f5e92975ac7b42e48bcb0fd025f58e111b)
(br 175
(pk 7 26 0x3f8666743777fe9a55e08b18fe9681b6eca2e768b3c47f3189823249989cd5d9827bedd9fd964b58e691fda704e665926b967ce6a49258068234b23569fd046fe94d999744e5e25afac66d13075e23fe2677124bbfc464ddffb86411a70c82066a0d4b41769ed25624ba9b9935dbb0e60b8950446dacfa5925a4a635bccc1d8934a0d05a70f)
(pk 9 28 0x35fa0289c5e8b89fc7f3189944fe0dc037aff99c5b5c85854fb7f46269256a55eb3d32dacb177ebcce3d250d84c073680dd4c249ce259ff5c93bc4ebb3df0534dac5935e6495cefb02b4d367ff98167f03288fe95ce35fa73f109f9f071c72e27f07bce7f73e09a52d1c9645e8787659929a46257fd3ee5ab5060b2b664fe22649fcd4bb04fa7a2abd26faacfb77897589058450f35b6272310371e9fcbbc45e6a0337df5370a3266caa1dd8942b840aad20e56fdbd2eb6b8bd7aa26aab389381ce2ba05018b0cd95137f403c13ee8b6b38d1f58dc4e2197657e58e4c564d60302a082cd24a417fc31f7a62a1a726700c9cb09cb577c83759bbda4d8d905ac09c4bb2ad61ac4177103701c227f068bd8ddee1b2c427f52c6aba06e992c25de72821303731ad90ba65274d8a8f436d8b2c22039fd87ff)))
(br 159
(pk 8 21 0x24d998a6566b07582675d09c7fe531e8ccec771f0eec26b28cf746ee285d302266924163d58a9565e698bc04966bd72ac366f9eeacb6cce8c245dd04827abf4bde5d49189ef2495867461088190b5a70ac344d34dfd86251cd9258e2b36fd961138a9a65e6b55ffc53004aa5b8836b0a15f6fa152b188041756a201a89c4ac116b09e081baace120e2ba63fcdbee38d84433bbeac8a6a34629df4922a024b2f6a3db68bd3c17c56ad20f1cb09bb1ae84a8573a20e3cd9628512dd96c53c2581350d8abfec6e21b12fa853b29ed843d01224fed7395909e82bd764acd2490abfbfed71fe6c964d99806ce088d8a7cb06da9cceeff)
(br 167
(pk 8 27 0x55c77b886496b8f59659826c63fb51fdf3af391a8d19e69fd12d4206fa6ba33d0f6a4877d824baaeee7ab49267154d8328f5f43608dafead36b5311f6fe0751b0cc31513a1536698cf9da6d0f829dd4658483ae35ab0b3b4ff74966ba081eb0cf6ba8db16d0cc08b3a936a49ce321ea59562f9fc4b1734dce6225fd3521893e1888eb16d939d7a1ab575f5ca827b116a5f68b158774f)
(br 153
(pk 2 1 0x1a94f)
(br 123
(pk 6 18 0x739fc6d6aab21e77349f564d7314bccafa2c550f56f4e6bface9a50f73868aa6d04cec66bbeb9c35efa1e2315423522f4f12188bb0c3275a79e3)
(br 131
(pk 7 25 0x1b5aed49e6b1fc84681b6b7b1ab6ffc10a792f5d896d56b240667ab3901a847ad6c4c589f861ae9c10d565e335ddda3d01c5e6f8aa1362dd82544f6585363dbeacb2c838625c9107692dfc05ed1b3eb93ee24dad4c6505a88cc3b9a8348dc11d3048a5864b4597f6d34e0856592c2ce060429258f47f5918a1e2ac32c3cf)
(pk 9 29 0x85ab0dbed16a8b21c3b954962909c362a8b57c246a0712dc39a6294bcf2655b763304e12d60c71cd22c8d0b8f5f416ba2a9b113fe24ed4da2dd66d7f83ae74ef182e1b0f0c904ac3a936c71a8d0d447e835fcc7d4882af1124868f5f45ceb1dcc6e08f38ea0762f44af0d7d6a4afe7591642e2634c0f31beab6ec36675d3a775f393bac23c1c75331bb6310475d486ed64e504961712dd3bbe019af043349559ad12b46c304066a8b288d9616be74677047b096b02753d31be365857492723fbd98e82ba5623b44101cc2bbb526929c520440d45c3ce3f8d02ca62e738685c7664d651625927684ed4d58110b6322c2274978969fdb4d4ebce8bda964c7ffa45999ac4c64136747f355df43cbcd6abc4810bc42fe43876310ea2b0b864220dc088574c0814a724a155f35b1c4339319a403fa4208d590e0b6245e31c31093b8036d9ddf5ae08b52da4b3eb6104608cf61a164877550202c6ec443b024beb06fb5aab0dd719c39f0ead64d922a2375ddaef92d9d51b8bc53d900445f304a092d5a850ec370f3531621d0c08816a556b2314f))))))))
(br 110
(pk 8 26 0x9a6273ece8aaaca757b50b9a7322701bf109cc429b5a338e19ae82fad8be617031a993eedf2793e6b9fd8f05c49e37c76278993e13a7bdc1b8d7edbdfec78075d37c68267d09b3a5321daa6473baab27817f68b264febd6f827c464fa01dfcb3578698d86197b3e6b087ffec64d28b579741b89dc652431d730e3ce7fa7102f0c05f724bb9a193eeaa9248c6089e698c9244cc323f240cd3155390a6af75eb26afac56b7c54ede99f7dd96533e8d1a627ae159927c0c3101bd836e8d4997f82ff2ebd241cd3c3326077d674fb56ad37cd669a777b9befb9215492e8afbcfa19330ccba49b8d751a4b64646cceb9803939be5db6468a61b5396111)
(br 112
(pk 8 25 0x45a7a129d1e71210edf3af3fefea221a33ed1f8627b0c5ea27f2ccaf25a64a75e90ee74b9fc165988ddc420576f1c25a1727db491eba6bc484b27f083baf624660406fcf2771ad928347b97fca7029ec9eed8760b2cdce2f49045868b21cfeffb9c926906525bee7c13f436c48762416bd5692cbb2aba7f093c31e63bdec7b837de582d5e58b1d06724b6ba8cf18a492f8cb2f985cffff0102bb6341e9e108a113bddcf2a4a59b3cd3294ddb13ded8c676eaf50a6a2b649cf2e2f63fd1472ebb98c924c951b)
(br 108
(pk 8 25 0x56d1e10cbd206e4263c1385044ce1279a9194348ff0723c2273f3b5480685356b39ef6058b2428ba2a335533128f19e41d933db9e2945b8845fc51f0f583a827d6567137d44320266037d3005c4360a7c64c453d4441c4dcf21ba0375dab0653ed72f27e2a112f5167241f8593210cb8856bcc9e1d462eb389597a5d46b0a8f710377bbb6cf37c7a60dbd95aa663978222fab165aeaf0ba8c35ff67586714f6253ee7a8aac5f76e32b4adf7150ec71ad41c31ed95a36d33d822f075537a02c0a7c2f746b562fc9)
(br 180
(pk 6 26 0x13e7f6c5a1908bb4b3e85abce10c837514193f05d66f8335610bfd3d4663bc324390977892ac9ec92c85cfa922227fd97708f13882dd189aa3ddb)
(br 104
(pk 7 22 0x9955a35d839db4a173fb8aeabce6ee7b2bdf46227bea8e75ae43b4dc44b7f3e899fe41c895de145a0c0934c4d8c4b39d3c0226630ba65c4fe8b3874db1418c99d0471d089e19218ed3c45469f6248720eed9a4e4d4ed898329419a2c71bfae155db0b035789ed771398f0295)
(pk 9 29 0x2645464ab2f51b12a21300a54f85fae008ca98267f0ba8d16d7bbabc19e204fddaff5868205bdd05ef51a78ad190aaefd64fc92082a69f7559c8578509290484e42bbbfd0ab99070c038e6a97b7f851cbe4d9d8974fc90ba7ef48bc4f6195017de1f6e317e4f5c4fad224665deac2a9255907732ac92f6237462414cb50fe7f80bae1105f26eaac5e312480cd4b6ca76f8e25613c70e14abb977098c9c68c114ca0b8217d7cd67dcec7b830470ee9c26760af48bcf6a66335018c58e128f0a8a73e6111904b7c842eb6c8580a26cf30641283833067bc26c970962977fe08088bbe909fc642b51820ddf19468c8214e0b5215187bc0a3df54c14056fa5c65f6afa1163a0e4f29ef428a9fbfdcbb94d46f7ab27cabb8d46f76439562241dc5f51673648c6be7d2bd770c8143b6ee382aa4e3f6557f11de0ca78ffb121caa57732654446755dd3bd5f08b436c44778bbf143876c33593d54fbc42fa82c3625fe4c8a313b285cb2fd95489327d6115526b2ef5616098aabc22057d0ca04d6c952113306504551327aac861113fdcee9ae2246556c72f147c22f29d922b7bd309f2adeb24e653acaab2480e41d4d9d568245fdb))))))))))),
(br 112
(br 172
(br 145
(br 134
(pk 9 32 0x5fa28095b33765f194ead2fe6c2d99f124809bff49e0e235e98729c92f504be36af28ad2b971337aad6bb8939eabd67132335b76ca77c6494bab53b3e3339c37ae5e43338665ca6727f9311a50c9f742ec177afa87b8afcbf4773a2daee524aea6d2ef3ee13f880ce256de3fe74bd239acbd0faa9324caf48c99d73df7eba9143d164ca2ca93dc86b5f195689cac742729b1ebfe91419b5070bbe80c9e51995ead97ba19c296b3a6f458b7aa0b76de5ccb72f42f49de972db8e670dd23ab76ada14dbca5cce216f5fb567cbd1382516d7715d395cc92ad79cec08df8536dc54987e43596b8caaad7d338ac0647851bcbd1567ddb675aac4bd5ff48a2cf7d779733392efe56959e49db55ee3d15a0ca7349bb23825326748a1e216f2dd3df7893e99a239b3ae515c28842fa65f1be86c5eb27dce4fc910f72a23318e173264a513283b7450fd0f14abc44b9cb09da43d0fc2fce27a5d170c1739ff93272f3ae138cf92066bb78664ae7428ce0619a9d7190bea693d6884fca55379ef9287bf865e4af43abd3ce6f39ca5ae43a2cf88963866461f27cfe3483036dd2997ea277652e41d7b55ae79599c9fcde41c53489fd3f18f)
(br 106
(br 167
(pk 8 24 0x24596906f56a433996a8664f04a65db1533084374472fca3437319e87aeeed966ad1a3699342996a93d36f8dcc8dc7a23ad4d94d777bdee7bd077ab3b5b22a57e1a543a8119542c4b69ca359d91d54332786bb6ce0e5bb30a6aef7a99dcfe89e1f9e91a42dade7b87c5dc34cc9c08dcadbb697e3391b431a5693887526f3fb5423997d2b2dd164386a0daa2a9a232a88f32767ec50fee6ba2b452abe307dcf229bb6f5b227175336b)
(br 174
(pk 9 32 0xacd68e2a59a6a8cf857893dd7a9ae64bfdbfe7f0b9c8529f5d89dce9f8a93799d2c72289eef08fdf6e599c8971236cffd84429ff85cffc212cfa5c2e7a63a693e8e2711c697a720b41a6b99ef2a05adcf4f7ed8d6b7398f48c74e55eeb33acfbb74bae11d5a6dfb29d483d4fdba78fe1399d7bb5ef8353cf7ad2de89661d4dfea35fd114e6db6f861cfa77fdce1f9ea52f799b0b69c39faaecb71703056eb2382c7303bd17654bde6e53a74ba996f5a12dbb6117b5bb4e63aefda059f3ad170a97dfbe396b5d6faf7dc8737af7d3c34e33ba4189dca7071528a33396f6e64396a7da9b7089fc4e61d74de8a39d1198a976d86f8e2c3877c655a29f7d61aa925ee99c9ec9932d63fb780f9e17af57bc54853afc2f4a29576cce0accdb2ba1520adebe35d7bb9987168f56b956b313065bf3be8e7ca5ba6b9c2fbe9fdf68b7aed38fe4fe645c036f9b)
(pk 9 23 0x16ffcf845aa2f6646c3eac4a6bfe9dc9f1a4fb727e2cbd5fab96e2e7fc34bbcceb84cde95d8994327eaa16b589b256be5c522f0c9ada9f82d99499f7df184e464d5985497e54a11b39f607f85ff64d7fef61b92649933359bce62945966c333dd02b2e557d61a0fb25365846e6036d7bcce15c9be376cd6bbcf3d4838e77a7db91778bf0f1077a2a406d620e29550a8b42af499846732371ac77f9e19af4c3737ef9bb670dd0afb847b473765ea179b1c87b3ef52dcb652aef32570d2b4e45c7267ef93f1ccaa7d5a1aec95f2633fc71ebf398a4fbf5376e5997c655738d5733857e15234d89e6499626dc6be715d575cd735bd61e27f7e2e1a4d9b0c502c4be95c9719cc2ee713bdcde1a8b741a8bf4997dbdc34bb1483aff696e7335e182efb359cd321b2d72eee41bea0bc512fd8f1442a4ce662c731ae3d16edafcdfcf7f)))
(br 99
(pk 8 26 0x85cf9f6a57187529deaffa2dc4fe727daff6b0ceb4f3ee2b244ad745ab8dbc4ac7f45fa0a5095c9e729dd1629f8b255ae673ea8fbaed6155ee2b00caebbb272e7825ff36f127f24271a38db29e6a4fe6a48715b5d36862c59a2d5c6671027a78a2224af4e5aac32bbe91d7efb45a27d1adfce636b5fa9f4fbeee5aa7bddf3eb8710e6be233b93a939d36f8c7e15dcc9e1fb9ce515cf1526b712a17aaafe5439f438c3bf46e4f7c7f628ca7c7c467916b5cec9338f)
(br 156
(pk 6 21 0xb7479515bec66277b9146c92d2206cc19a5ce3d21caafe7b8b82f77c8b167deb97506c97325d920333f3c42aab5a688cbb)
(pk 9 30 0x3f8979c3a9447f9873a627ece7d7049eee68b4c90a518f7b9509985f729c3a975376739b36a391ec9f215bf017ee556190b12eb0eaa37a7d032fdae4f7d764fe87a2d30b8a6592562179713f8ab25e9673ec2b9910eb9ccce8f30e6cbff247e4948cebac377bdca0919e14d7710aeddf65cb7472e8896cb2c3adea7701ffb3ae5cce879a5f5ce11a2398a4cece91d063be2a0b13f53921d76f766ca266390d27b885724987eb9d3633bf3b275b9c58e611390199cc9e2dbcf9a6b1c52e4be42f74fbac8ba21b7477c2efa23738e24666b8a2728bd49e9a2b19b0c2a7a9536539362e9125bfef72999c4e9a0baee060d96922e1e5b682a7b37e2573a6b0e2c5dcabfe9763a6b6eb816dae47ad128deb6b5c987ecbb36c3775856ffdfa2d86e77f0ba56679e25e285def9ca2d86037a9ff245db73262b0db5ae031589fce7dbf99d5472bf81757c2a29392f9eabf5bbffd9619af3645c909cf41755325a4c9da7af3975ea9e6d33b98f0442aaa8a19cd89ce48ec36d6b1a5ae832789f1ebf15b6a6f1d5)))))
(br 165
(br 153
(pk 7 27 0x6a40e4cf07674de0f9cdcf7c3b6664adb68687a141bf430d3d4c237e3a7e4b275ea72d9b547335e4ce0fa0f89b414162767c115da2c96834db9ecec84f457e9cce17c3f21ec7027273c2de403b4dabb3e2ee76b61efa8db1740ea8d0f88db011e8d0093f590a36a6c5874cee6232af56c96db436a44ed573d3f7f897ba3a78529a7e0fe4afd7ab2b66376b6f2270d37c5)
(br 174
(br 136
(pk 7 20 0x1adc405b516b7453251752e61fb9c04ff45a29366d32fabdf525caaf480b52e27ded84ede92abae5ed933b5eb2475456f1379a6dea1b2fa1ac71432f5921f12fef3df34ac39e4993ea6495bd26b4da526c97f79efbde4a1957d514abb66f7d0ff4fdea55b12d12f6e7ad4bfee70f6bc5d8a1bde0f937698c6d74b9450760c3d2bf73437a9bcb656c949c6f5eb8a2bdfb3)
(br 182
(pk 5 12 0xeb3fe5da1bd6ea7ef456ba0f2ddc8e6a77d5b42b66c979)
(br 121
(pk 7 26 0x2dd30a682cbb2902d5efa7a1ef3d3205ed9f41be633c59962af4182c67be6962596e3ff52641b8e9c6df3dc864b611f8de732aa7eface9465419676e9f3b08cf0214bd4e91bc4d033e4bda0b19f8e0a47e0198467b9c96f9c3c021fea4c67affc232165cb6bd4c9547a8343c67b9de0ef9fd9ef3e836dcedee90be53f01138adfe2de5c52027afd89e28d8487c592c67f1)
(pk 9 34 0x4b2eb4325c235ddb9a64577e4a1f667c9853bb71cd324ef9e8527c5b0533f2effbd43d9913dd158b62b6726f97f9eae905d9f5b7901c7a6f1b64f8b7172e37e8639e4db85dff1cfd5cf428fdb32ea2d7b0f0de459eb66ecdba6499f53a50f1d4678b625bfcde8bd49b4990f5cc56fde0e8543fec4fcb96dd919e07bed7ec96cda97ac51b092f3bd0e856e7e4aa90f7dc5b7e919e5fc5bb2852f43a3d686f28b2edfe41a29c87e58b9d5f3e7f96d750af7764490b6cdcf39fd41fb9419d94b215eff76e7aba769cff077fcb78797fa927d15ff2912d5ed98f536d4bcb1c5666770462dde8b774dec945da8501db36b17a4b3fd3ba0cc61f868adce39e869fdf8739f7612f41e2dd5e630dbf5d85215ab6dce9c73593fcf43d15920599e06e5385dea5bea4e5545db1cf7cf072619739bcdd248681ef793fc725a2da5f16f1b98e523983da19eb32dd14ab24081ac700b94fb436cc7314433975236f681b966177fd0f458f7e6378b7f68a36ce1ba1430a8d922a48b7ba0fbfc2b2dcb97fe4bf459b0bb20e2f68e855365deccd4a5cf70c01728a3d29de4bfd9f1))))
(br 167
(pk 8 28 0x35a573a694daaae1a03fbba90d2edead99ac14976abd7a7397912a69bd325db1c3f579cce4574e9f38b22c6bd7437bcdc37b6c4e2fcae0c559fbdcb37bb73d5a85359a1b997e9b924b00bac52f5e9c7b6f662a9932e0a37993355c42f5cd86f155b2eb9bec8e5da15e5920525a50f5f61fba72eabeadb8d4ab96eee10bd7f7149a670d0377abdce58ebb81e830f9158c03ccea6f59b1cedb1e86bc89d776498c6f1b6c54e4c60f9d3ee1947364df95c2703f54d613a9c6e67b6d6e72f79de66c25b8687d15ce39b783ad5fb2293b666a81ed98759e0c3d03faac7792dd767294d99936cdcf6b03cce27759bcaf3ad5b8f0e60f96c9c94b9d16683671935bcd5e9c257307d6c0fa49e9075d3cba643f594b7ef2155b3637b183a4e5d378486f9a55b311)
(br 188
(pk 9 26 0x17a26dd026dfb12eff85163a197b323992d8b0aab6172700eccda567be5d8e93f670a49d15a64053f5e89db303fc829b768607bded513b78d99bc3a5b6aed02df733bccd3192966bb858b7e5709c1c4ed98db2df55eed0d32544e8ec2050f1482deecff2c44ecc8b71fed0b804cfa8604bebda05d389c3ad0d50ceb078db16cb457d7aa9df9216c03864b37abdff79dac96a924858b6b01fb493e41b72f74b6bb8b64ca0f837396ec90b4165b4c85c9ce11d1e76aec07fbc1f96deab662f49daebde5573b67b5e42ec96b1ccbd97fb0e646de13aee03fcb39aa2733b3b155ac6db84a90f3c1dbfe8de0b0aad89d2c791e5bbec05cf9a6b3dc92af14ed3ee0c17c1e0bee0e278a17beaf7da59bdec924b54ce855d03c3e177c935a5f03f749683799573a0c4bee96ccb66f0be78767641ce0e4dbf327e9b4b64e6301f0922ee9bc462b4ba5110aae8bd02ba36c96a3df699595e91589facbb7efad505)
(pk 8 26 0x2156ebfc93796dea1d03fce33d0f7d3180f2df547a5b0bbe8d7eab307e9dcb6878cf31ffc6b2cf6673ac63c961b6de3d5ebbb55b32da1e43d661102396c888f8325cc9aadac374ee984babd203efc4783d8c59adbe80f679f02c03feb1e7ac5c9156140895f27546b5d4a87b31a1c7fa4d9adbc81e94153663b1e749a1a5457916e5db4bf0796e560fbef0c8f5ba2928ab9274b66672fd32f52b359abb4149f12f7f6ed5358441f27da1ed42822af34ff)))))
(br 175
(br 134
(br 111
(pk 9 32 0x8c5b1a97c9bd272d75de9a5b358e9fa3be3e8fc5258bb24bc70a54c10e4c3ac7e535bcf0a7e210f9ae564d173eed3992a27fcef85f3a51bc88ebc95698e91bd2ddbc3ad7792f68944d6c948af52ceb4ef381f9ce8ddec26c21d04a89d84c9946f92290bbd46fbd4b08f89d96b6b993f483fbbb1cca371fb8b2cf3778adae844ecd637b61ce8d2f4deec93ed3e84b3591e4aca09792533b446bbd48a1ee23d225fcb660ca29baa4ef1414816491bb5e487b7ba725aaf7fca37e73a32b611cc1f91139f57af8caa0b6b3fe64d2a88329660dbbd0f48dd06b890eb99339cdf92da767412b8d457b6e56c56acf89d875c55a53aca0908f24e673d131d83834e46de2f79d7e6913a2451dac9f908e0ccec528eae184e13d1bbe8f456f283459932416b9a65ce1d3793bd6993bd2f6d943cced1458f)
(pk 9 26 0x7fda8a1ce243e359890fc189f87c7ad2673dc7e36bf8b803d14dcb93f2b22cd0b87dcccb9d14a70491cce974d4dbc8af2c265fcad17ac8373bddcb7e63989177327e3be34daf7159166fd134e7b434f78ade367457a0907cd60b23bdc1bf36a8477efaeb37a5c0d3e3124e18fc24fb4da2ed9aca5eb5b3a03f47945b5d4c92d0b8a59d732f5751c924ffacb79b29de49f3ced6f1bc53da696d3b3b45390bb12f37e27dbdc25511b12cec0647638eeca72e0d2b25c5f88e2b6ba6acaf70d6f231bd6cd63d345f3359bc924e238bed298560623e25362ac52b43fef4209e7e6975aea8912c737a50d9dbc87e737d45c302d8d4df0bcafc6f4b46f3d737b9ca9f8f7a72399c75ed977bc29211bf6f38843e0e938ce5b3588c3a474fd8656478add60fafcf7d1dee34e4afe2efe74d2dc693b060fc1fd48fe0d5bfa23a6eaf1052cb0b764061bde7269f94e9abf0d3c9cdf4e5db20e92f725ee9f353da12f442bebda0b2535a1efe058177e7a6373f8b7da7259fcdee3d7d1772e4bc4e748af5f406e57bb89ac7a9fea5064b9cf126dd5354f269db8633b2e79738f08bf07bf358b9b4b66887cbd2985646672127c9))
(br 113
(pk 9 33 0xda6f4d65bd2177d579672f441224de8e7324a032f54dc4f23ccb827699834a9b629b59d366b13836142e72fc5c2a34cec9bfa6944cef0720e749cf69ef964cd18ce34fc56e513be25d5532a37c66eccea2b2c522fd1bb53ad8974244a0cf419ad99e7e00e835b459ac4e6f01a6d96a316c0687b3ab8b6bf6d39bce627108a4e63d1ffd57e494e32a3fadf88e7db466916cbd4a1ec199d365fddeae37fd3d62e18035ba7e7334e195dae99457b9257faa3857eae51997d6d0194e51497297ee65ff108d4c2a668aa3049ac145b05ccd6e0b348f49933924a6bb95c722e4e25f26f3586bf737954b6a2677326cd61d176aaf53b294577f6b8ae3fccde86759935b91fc524daba8962e614fb32e13b4bc9bc7a8be182e6270dcf5558a5473624032a346242ee56ec34d82fd92bbc869bc7e0ef94c7a690fde7dc37e8e6971cd9d36f792f109df10eed8f33a6f1e96d9db69d3f3486b944e5b3d9518a36a81d17a4e48fe237a889346f713ed15eff14378965cf5b4979b5711)
(br 106
(br 116
(pk 8 24 0x106daf7b1d7729af465acb7d118da039f8751a1195bdc1ae511af4e6520d7de727dbc2b28cfdc89fb95cc72579d8337287c503bd36af7d146619f935c8de464d3d5dca72e4fb0ce5b53f27e9a3d08a1397dcf7facec428f4d6ab6b9f127e20e03f10b4bb7fd892ddff6a97786ae1992f894d65873b7361624533ed50b92efe218a6263c438647c181a7bd42c341a6d5a23578193ed5479cd07c49a0b5d2c35702caea25ea165b88d2a75816221a2db75fa4853eda27e8ba7ec93314d7d493f0756d9cc6793a3)
(br 98
(pk 8 26 0x41e248e7f658d2cd86e74ba285d3206a28a5169597c2fa625869765a666c038f444129e832b2c16c3725aaf1ae74cbecf99339b39f474f0847866723b5768dbc2232541a64c9cfdc834d52f9d9ca1a1fbeb6906e45dabb9c978a00ed67356af41b0f456a4c9fcd50f270cc5553673ff371e11d2e2941b52e2177a837ac22dad539457d2cd5ed4665745cd3de4bcd4db6fb95abd19f6bde14cbbdc23831c23fe722dfe4c2fed49c2664be196e4e0fdd39ff12138e634f4da34e598f4162739170b3e1fa8a3dfe56594d3eaa5060b45991cc673684574b90a7dc24dd5045fc1d49c663a485a908e5cced5da8a993af9ec3187cf33acabd45b5c1611a34626cb91eae7f26fa71195548dd91a7751326d4b651d146bf4fbee276f)
(br 89
(br 111
(pk 8 35 0x15bb6b509185453bb9e7c4e13b947182cadf56b88caf071ee85b5071cef072ccb15114fbe729721c48ad626dea93686d79883b6bf9c3f4b7449bc73159891b0679693e0b76f0a0c9f87788d2e6f4736a0df5eba910ab445aa3988fb68c7de16d8a7bc1ee24224b0b4e6a34a0b769b43e9ad557312576ab68849df515060b990a5891afd4fe8a74eeb984c4cd2b923a9139bdaa1cf9d465a41c122239d181f196ed3feb708a2a64aefadac4b55ea7093d68185be25ad0f569fc8ae4da960b171663d2dd29b50a1ea37d05e2b55060b81e1883c4993d78f)
(pk 8 26 0x265cf961edb92bc1d3b997aa9f0594e4cc50ba3c5bf0e24abb60199df1b129776ca69f512be76472653eb8ce653a3cff2995c561685d897bc8e0ffb86788f2b327395e0c83475c66b889ced703067898a451ea9cc9b91c844a42b0d7338937b26ebf526d89177f15c731669893fd6ed505e295f0c08fbc74e4bb73f93fc495138e1c4c509eca4fdfe5b993c4b393ee164d6fee7a9fd1cb29fd15894cf59365394c83bdddb23859c245c49bd6ee45b8ac1f1e87e1739fa9ce1a10abd58914bad147bf12fe172b93f96348a6f1ce6c37e9f363a7e7b939eee905b2daabb99c679a7ba9869ee1f10bddbcf70d731fd2ed0ae223be2b94823a373b0a774fd71b5cfe4b396a7a707cb2cc8e6da7f43c348e168aa29fa3))
(br 111
(pk 7 22 0x19372a24713b2a548751ef2b653877839fe08a9c4ec0759412aa6b7c69f856a23a00f934ba8dccd491cd6275104a610194ed76f2991937543925ad9512b778d66f76ca62a1fa1e114ca8be3f50d6dea253158f1c803869c6a7d1529cc1f01966c33eb900f756d29918d9)
(pk 9 22 0x3890bdc22eb156243a6f512ba7c215b606199ccf7d133cc819b90d01e25d61d43e3c2a1a8e37987ef33a7e159bdff5770a5cb643e4fcdfca728a213870191e88ad45d12993a177147938dd811f57f12b910dba3c5d469453a78394ee7bb87fd4bd4e6675bb122e7667cb701cd2de287a5b3c5961a03a686c9fd5ca91944ad3791c8c2d07c239708c24ad6711e7e5319f6c35cfd65210ff8901b2d77cae4cc799bdc7f32f5c47cc9e93fce57619c22a51fc4575bf64b7ad3d629ae84a8eb427f96fa947b0d14aec4aec73179b0e45215f83aca1d13f5a03b541657732afa7839ce7e118ea8a1eb69cdbc2772a29bd9e6d608cafbaab3b1bc970e89d96db983e992376c6f3939b3a28b6c0744f4ea82c67462665c23f73de6ec3eb295a4e733dfd6385cca1875ab90aaa2962b65c49af56a42e467acc9fcc372546f4ecf72ef2b9d86b2aa223764de0e9929c037313ed6bbefa72ad594e60f94d2eda8a46e33f1eedea3f184fd0d101aca1b2fae2d57b94c1f5df38849ef67ed89ae747cf)))))
(br 99
(pk 9 25 0xd26d5d351e05cf8fec3424d0913bd4e22ed5c77c3f6191dd39b4e7cd11d1b547af251cda3cf4a526a6f2451ed23bcd1732fdee8f26d1eae5ef931bb9512a7595d9c572695cbb0d23dde8f26df887d5aa064d26cd96674b279d141fa8cb33992bcb47e46996fddb518bfe7bbcba937dccefc9459c947aaea173da51ea89fa302d0929d27a5190a6148bf8ddb9ce60fcf423293e3f2cce9765a943e612776922cd75c77edcf25d48e49254d9db6b2bb6d5326b6d470c153838fdb4927f76d8e9b11b257739aca34e3ff3aa8c34f7e067be0339bddaa9945577a6c956e26f5ddd807112efb55c9856ec378a6387ee2732bc7cb8463d4bb4fdfaef691e9b70c4e4f89fd22a0b2539c4e065fde99264ca72a4bdfab855b6b4033fbd485e4c9dabd36fbc697faa152b888aea259aef05bd2d5672b108f2737e8a7f6768f2cd873097a1228af4358e83ccb33fa3d5409f491fc4da221d37f225deae47b9e7bdf966f4f5884f79b74c96b9efea4206618467af9493d40d756ca7c075de75afe68f4ba85a8ebc96713feed49e0f1ef8dc4cec32bcdfd)
(br 176
(pk 8 25 0xe77ab507c761e2834fce6d7112c75dcb3254db6b8bd5fc64ddfcb73c731960a3f3b23fe105be6448aa0cce27e71d9e7225961f36a6b54dabcb36192dd23ab8cce60b63be64b4895ddee03a6d86af2cc2bda0372df873c96ab952cd77639c54c2b36f5139a457d73d014c90faf45628d2eccf9b4567365aee83726d2494d3e8a3d254d717c6d711efce74d1a60cae4aaf15cf587745ee48193f2db75b253e9b3639a8b3d18153746c87b6d30c1eb98deef8783cfc4494d68cff35d36b6d161adfc3f2f49fd423dd3fe894414057a9db69b19a2d0f3ad28debcf0a6fe44be65733a80cf7dadf8bbebb92d6d274cf75db4dbdcb8c52febf3ffb231b9533b999)
(br 85
(pk 9 29 0x2b11b1214f14f937ae0155d5e59ae86df8ae2235cadf509b5762b87cc4d136b1d92ff1fe5707c842c158d39b12d483724bf25aaee77d516a639ff2ef6b124b2cc5c291df0b845ca65450aee158b822e64719a6d7534ce158d00c993585c2cd20a0dc9047d2019adfe2175f389879c12bae9dca67fa6a5c8b33f8652f46b7fafcad977d1ff3214c3c6b931392ece43eefa88cf128b1fe0fe1b882b9704bdd3f419559d99ce664a599d87c224bd128afcccc975a8a48ffe528a7e2324bac9cba5d0f9fec96b053920fb9d83cc2ef7ce6990499d1251de939b589d45aed0b6c0ff385caa271acc8e4a823cf0acd92b5827996b999d6cea2675fe4bc3e3fd47335a31fdf1bb2e26252b2c6b5ea1ee78f19a89897fae974144bd6359f348ec22e25a37d618515d8e792470d94a6a3315b9c969d213b77976bdd75732c226a152b3838cdce8b61bdc96b1cff9708357f7d8eeb4cbfe0b2cd7761beb129f2ec351f7e059a954ff0d3b08224e25d175a8d86fae29f420b3991125e3c97e764865aae27eaf864cbfcc9fa1a9f9b27d7e4b0bbe9efabcd3d)
(br 78
(pk 9 26 0x132675a87216b7c4d68551cbb36f496e2beb36a67c806da2e659fd30b126943c071e15670a3ca1f8aa1e0342ec9bb19b3a3d4da3f25164c8e92a0a5d5164fd289335afae50ea477a517b4e3764b19b5c3f43da93f845b4e59aee3d45f11099d937d793af258919875765c56e2db8f02e2ccebfc1fb12e2eb6bce4fd30af589325fe07e1e5d11758671e053b2ce51ce9ac50e451bba4bb25b8ef99fd777fdcf398a4c7bbc97699374dbe433e29b2ea2b8648bfda94afcbab3b03ff4174703fee67da0bb94fc2be201929aab87f82c47bfe76bcf8ff39da70babfad23b5338ccafca489233e672a5d5115f2464f3b50b9c8286afb30b136e5d8a2111dff366d457105a88bbba57111c5758b0d7b20b08a6dae8b460a9426d149ca0bba3f7d0650a4ef9f6ee2bea5e4766efb5dea6b95b12f76a4e37e0be714774ae0b691ef91b24f44f8aa1b739d92ff15c446ee2f5cd)
(pk 7 18 0x7317b92bbed75954d44c92ed7ea2e76b9c85d1457112afa15092f592ce9cc461f39e7c3e222ddbd94502dcabc0b4215fb20714d25ef01fda72c37511e90bfc731a8b41393594ec844e2e68a172a399eed4af89ba127259cb72519d5cff2309cc67376a6f7aca11d105a220b2feb4116b15cd6f41f2b))))))))
(br 180
(br 134
(br 151
(pk 7 23 0x1fb501f336bdb75e469bf7375993c903e8343de592940ff380fa1dce3a673797e7bc4256a21e77379de63dff80fd97ff6a164fa6d06672fe1e6f795bb6b9c1f27e88d7de0bd727dc629c2f23328fa49f032f119a6dd68336e58fc0b77999d47ac98532de41b97e6d8d50a552da0de9170db7f024271fd6c8cde6703)
(pk 9 38 0x5f97ee66d9f83e5892d440f8b6e65d4b63b9d0aa24e8756ebd1d90fb0e0eb5cf93e4ef52ea8fa44bae2eeff69bce256d4bf0e6b6f2d4f46b82575a8584e635fb84e62b3a506922fc39ad896af4d56b9da98e4e7072eb6d8e7c76a6cde594f67dea0eeb9c2924a33aafccf27f0f0299ff2edb9c66f52d859ce56841faef259624be749a58e3be295103f3e713d4282e2c5535daa9c6bb989c3a889bd27d3a8793b5b8a4de67198ad17ff108925b6af57129e280f81f39ed33a832b434289c56d492671a85819753f5b9bc1f911a9afb4db1a8b9778b72b6ef0b8cf93f14a7058d6fc0936cbd0f80c563333fd0f33e9211a98cdff1c49d5bbd53b9622937983ed1587545a1b51ea44bf0b13aa736fbcbf36d360f89c06670be48d5e5c41b81606efa031e9bd165b264c03824195719f1d68748945dd33aa178416f29b513d292395db6b92672f4e6de0316c2964b0f7f3e716d2b13ac78bd603eb74fcb151b92c8710c06ffb1d45ea17458efed7f))
(br 162
(pk 9 26 0x55d9aee912c5cb7fad55e6d3d7df9ae79276ebcfdbf58e659b6daca5bcfd44d615b5069facbd1f99e6d36ddfb3433d03d6a1fb6cfb12f54388731e7d2c9f5de9ddce297f9b7fe0ff9e843431f9adf33fe7c7ad773b2d22337d0bbee6c4fcef4628f6b1c8931c6c947ea911527edda19669b65a745deff02a449baeae1fe5bb763b5ca39b2c592f57fd22fa177d93a74b2caf0f047d76a0cad0c89199bcff15fad892dabc0724a6d924fa1031cefb7d73db32b9bedd0f3ac15fc2cdfc598bd6bea438bb1c47b73782f360192de100d3f3ffb58eb7fb1ce7c17d70a9e9777be33ce9199123d43d6e5996d37f411956bae96d0a554fcd4fecedca0395c4e09029d253cb0df36171fc78fe35eb93a21e7aee64aec125d53087ae6cb63fdaef5a310c3cb75735c158e178b)
(br 113
(pk 8 29 0xa5f62b256b81bf16863be8ace9bb5e84eaa5fb99ac6738ed5724bc9bcfba2158289257854d96e7dc510eb93a55cf039ddecec77be572504925e50bb4dea2e782cfe9b70a285c7a2a06f166da328cb68a09358adf4ae221485466733e3677d12d3d79e2a2115f9890b0a9776e7a6285c2fcb707c515a1a8af42e0b38b3e5873e2114db12942a5b570d6b66f05a285de5f4976833d6d3627038f)
(br 106
(br 197
(pk 8 31 0xfb199bcd62b1bfd223e2bd38b510e5ed73c8333cfb0b4d929afff3fce314420607e72d45e3d923db5fcfb36171686a2e789c8745af48f1f9500d44db7a59a2c855a33c3e41b18cf3da02f6df8840c8f59b9e7a5bc03039b4acce0fb98e607fc4ff1df3fb9d1769cf0fd19364253153d0575dd6f7cd7b719ab4ad19f11afb256c50f5fc562776a675df686bbb6af56e1f88ed65ba59183aad9b15bc4dbd93f95a577e6d36a136f64ad6abd1df38bf8bb293fc42964d676a22b6380c555ebf4199c1f1e9fedceca505b9e24a33990888f7d1ee7abd07b45caf36a996635ba0b7fd9d85a0373d7e674d8afda0331bffd)
(br 225
(pk 9 28 0x3cf93f960b6f5efdba12dd0f3e7be160f8ef847147be679f7f9662145035da44fe07c8abd6b46715720c4471e75ba2a7765bfe7f8f389c68eef914f8f8e242abd33a8a281f3be7ccadf1a3cff0cf7f1fdbd540a1de89f03232173046e247594a65772bde7f9fc67c2eda29be6c439fdce911df43c960b5bbfe05a8e084d3b99de6f9aeecb138f443b4db4603bd29be19f3855c6b1e6f45ba05a94f7e6b6816a3874563337f1676030aaae5bb3b1c7ab64465687fde6d7f384a82d26dd733e32b56cacb74165dfc9cd82dedfd884235d473884b94ce351d2e9df31344bda319816a3a8caa46129bd2bd01b98d48e73fb37946f78efa29bdf736119fe0b08bacb32bbec0623b52b10a8cd514ae552bae38855ef977686cbfe9b01abe7d227f5ddcc7f31bbaf8b5fecb315e433e7a19ab8d85777382cff1ce7d1547126b88c9f5bb8953f9fe564183b36f7976038fbf069e3c9f80c969107cceb77f4ffd)
(br 218
(pk 8 34 0x1efbd224de3335aca736762701de9299753d284b325595abfe534585d1e836d109391211ba5eb39893dfb4246a1d84971bf085c4a89089149fb22de7cfb8a45173975c126747aa944c6e42177c77a09ed8d445437a066d21f7c42db966bfd3f8c7daaf3e81c1f3a4ed989bb06578199d1636577c421cd0ed01df8bd1665ddd3fb56bab86b3ebf75d18a3ba272ef9e3120271b86f33766f5943abbbe6872d98f3f8fe4e57ed7a42203bedd36bedcf67518ac5b90dd6d089184fee7b9859b6dd5776f8865a5d5db215f88947359f6deda76593e7afa5385cbb5e8e74736073c6ebb7a4ce0d93be8b3e21111cd971e25bb377d1619d0845f68b29c2e8a8f62577d7116f49c475713ed68cd0f895)
(pk 8 33 0x1c5cd9e6a2559f7bd1e09299a96e297cc33cb708a6c8fce3bee7ab416ec8e6aa35ed9d9273dfe33e35fe6874a62485d22f48dfe5ec18951ef9bb20bbbe6b81547f6e9b5dcb67adc5ce3bebb9f2f42cbdbbecb08cd1bc2238444ceac373383e7373e7e8c2edf73f1435d7fa059760651993d705ab4d7bd5bb9eae211c53a6c221b9df1af67c77cff08b2c0ebef27d7af7aee0b01ddb9b198249b5338959e877e7e17457d2b80efcfa42fe5fb871b80e9110e463be2973a1e0ca59886f7d779f0a75d96a313e59694665a7111b7886bcf4e2660b2d424e6371efb093f670d67c440b5aab867aeee74893a7616589dcf43c85aeffa2c5d885c546bbb2cf67c4efd934842cce5741e1b93ff4d72ba8e29c22e7f47dd024855ebacb38b397629ae2e0307f46fa0fed))))
(br 99
(pk 8 25 0x678fe29b15214d25a2dff4887b4638badf5cf148a82a4d996a1cc3bcbeb25cefcce4dc7cf8b764bc832cfa3e8936fe4dc525054851ed73a48ebba0efdea5dc753fa2a8c2c12508eaaf33a5e45452f54192bfe913fb5d151ed45d51e061199cbbc25e5756cbdfb447ed7bc9f3c1d7a5406f8db6fc942b44bd6d421510de85fd853ad9568757a5b2fa079b351cd0b3b729f45a634180de69776bb6518493e5444e24e073e2a35eb249669e680d156ef4a6d1ef799ce3775dd9aa612efdaae75859cf951eaef0adea8be9280cfe675695cd6112b)
(br 100
(pk 0 0 0x0)
(br 85
(pk 9 31 0x274bb13bcea31df1ecd2cd8e5896737340a55419a516dbc58e6b138ad7780dd77af58e598efa614ef148cf2c44fd60887cfb07c3d115ef39aa1d44164b1c60c734710c58af36270377a4da16439746aaf47ae03e6bed15cd6258eff1ab12063682dae71fb35cd269590adaff3690fbe75e488702e6b94d61688d66c736a53b206387682c3e2cc8456225fcd9d6ceed885d64f3e73a6e3c71837f12ffc6d05966f7c8703762593345c5fcd13bb51ff44e93bb5c164afa3be4b41ab4bbbfed0441b9de63882c074fc122ac9686fa7f6a0a713f9e806da7ffb147b79c0f9c38752ab3a7f9cc66a2038c7a4b3bcca3f63befb890dad75df64aa3ff8426793be24e3f4d60b25517fcff438bfe3cf1fc5dfb788e736bd36fd893ce712cd8c9402b9befdf12d4d9e8febaff1ab6ffe3c0373d3fceb2b1df3687df66b05c591ec90592da19fc548fcb17f5)
(pk 8 28 0x46ecb99ceff88a646aa47a0bbaf780dc4473470567eb46a1f27707d5c2e05c51cf9e0e64792ff0d784c95702c2aca2388e85ba2a573241bb586b3e173843e0575a44162ac4de83d07e7df18cf0a7128a849dc8447da19fd6570f78eb8c9219f7a85d896b9ff44730580d5af79755c9fbd1197414bbb44344052bf60f8db5aa9b37f7506ad23b3b7583ea22a050932c57e239bfcbaa89450b38dbc4675fbe327ea9eb2a9a275845b5228c27c6c3867e30611bfd5abd2dc9df50b93bb2f5c1f2b))))))))
(br 185
(br 151
(br 156
(pk 7 18 0x19609319fef494cdb1eb541f3265c7fba3f8ff5da5176ce22b9dd8577c2a3dcb2ed6c0300ef43f5f85f7289c8ed54b8b774ded44b94ccf96255b5de0bda4b80cd22743c076a814b62db507db4cee70b87fae074a837)
(br 162
(pk 8 20 0x5b03cb32243f19e5875e406c1d921f85f35f2b84e5ccc9bf00f7323fa4c9331f6db55b04aee372772a70cd9bc2ded11fd8f4fe59ad9fdd6d52397a060783f9b3902447e4ad3332cfef2de3af6c28e1db924d9a574bdc9f73246635ba02eab071b496c29bd3f23fa65cad1ecfbec735b43c54875a977ddcf1aef42a4cc8e2f65ce6fe2f5a819777bbd2332258e2372ea992fe4ff0a676c86e334e30eb95964715ee1da87966bfba29ad80c5f1ab786ff79bf8c5dfb4979b3927e4eff)
(pk 8 27 0x1cce76a7eb650abb82c1e729fbede4ce333998cb325f7c87cc27b0bacb1649924e649cd0f0321f30b0cfff508ce739da9850f4fd6ed72cce6d225cdad7d45269357241f1a85cc9ba44a6daabf6b83cf9cfcceb939e584301e2e73d93689deef4afe7c1183cf409f9c2fde94e67398cc177ba617da6d74ce331e8ead864dea0bcb0364b542d8185f5dda99dcf569029d3cfc0316b0cb77312f6574e47a54638d3aee05f2fd7696c17dc9129b15e50d76bb4d29b2529cce3339a611ea14bbfa8aa1c5b6190bd96d1b0cee2f45f79764460f83c07b92ee7243fac539e4b9923f73cf99ebd79dae4bb1d29cdf1b7974c34299e7a7d4defb7f05ce454de3d3f837)))
(br 163
(pk 9 31 0x277ac49673fd225aa9ddd93385c7ce1d428ef845771be2917547a1b6d2d4bd457d37f58d6fc3d7f83bd933cf7d969d54332c6dfbe035de3d7bcceeda7716e6d91a6d0a75c55dbb2116aaef9cf9d257d2dc7a0b2f7ebb2d5152476741e06e7dbfc90e9c0f379b77187e1105bb232771f3aa19ac9d45b299264f3a9df2ecb5788659bb23d03c3f058cf4bcc06162af2cd969b2e1d1e96fee2db07f39ce94078f7e63788877f54bd277adb8a5bc3c0dda86a51bfd13a1ebbfbe1105be6eca5e6964eff8d0b5a0f57636df4ff5dfe78695dc0dcbabd25b6a81fef8796a6da69e86db26777643f059aedec657339c5b977b987ed736f2dd92b7e8d7e64bce2a1c9a4eafc224a9f83e3d09d9a164b45df68abc82fa70db73cee9b339bc9a9b3196774399273e78db3beca8b46268cfb68d7189cde1f9a4940f61bb55cf45358b3b78b)
(br 171
(pk 8 23 0x6741161b579e8b7640f2d9f1b7af436c666f67467cee1fe1f2b844ded62d8ae225416c3ed61161bbf93f6d3d727e8226d7f8abc924a719e06ebf72709bd5a271994e4fedcd6fb6512e56e75abcf03cb6f8cded75eaca5389d3feb2cab70db85256a80c66ec8abe81b95dea6d7ffb1ea4bbff9ed729d3b97ab7465189c1436df7b47f17ee8b16b19e0fb557a6f1bc0c4e572f56c3bb8780654db9206e01beb3a2ada856a888ded56a4c9bda32b5f41f795d2efc951a1417f5455a9c310bb5d9392cdf687adc0f0180fc31721e397ab582b5)
(pk 9 34 0x4295c0abcdde4b0fe5d3b94d8e729a3a439dd2ef7721f3778d524b66d8b666e65b6382df50a1d637e51765dbcc7f989d8cd162e5c6c9f39c24e728d6e89c6699534f8dbcba8ef2139bd250ad7b417f5436de43a33359cf3a2db38feafaeb2842fe5705be9bcce9af9b9cbbb70bb39a2c2efa67b7764e6441b6f24b7dd79b250d76a6d89dee6f2da2df5d93921674d70f1fc6d85f9e2115c335dea422b7d1e8a8cdaac94882eb6b2a1eb74d928d77ddad55fa1e2a5b255ba6dfc446745d18e90ba51b96d949b6e6d534b525e96c93b75965731f0c965cba1fda5d4389d3d17f97362bb399dd732c1f34c3c4e9ab9e2221f20a936cac36c9c4eb244be4bd8577f26672179e878ad22ce8cfe70e685ce0b2b90e691e89d36d61b7d6368a7166d9b75c95fce725e66d8d786087b7a72bfd27e7fb706a6da75aeceaefa44c61b716571b79fea1e7233c5dfe00bbbb5cc3a7f7d6399c66359cc67a1e5ffd6371e9a535f32cc8d360f35dd6fb13bd41b8fe0509d92ccb056a7ab54457e33338d5bd36eb25d0852570a5d66d8d5bc9d33a6c4e08b58cd9d6d7fd77659237a143a17c1f4fc4e33a348b0dcf03))))
(br 190
(br 163
(pk 9 27 0xc210a1d486e855eb2dc41fe71666d896ff31c4304b55dc940f42c0becb2f9ceb424a4b1cb78aec5b35afcd2bba2c9d429ffae05d18bb2775fb51ff96bbe032512d1c5229ab8fd02c2c5761ef397ff4968b10fd9598e6eb176b6fa6a295de853583fc4471a1d72290c5db5e8ce748fbe456ba5ba228874c24bed0d8e0fa110d761fabc8b4a210b1a6ee252901a44018fc6cb42faee3dda4ff519ca2faef77c3799c52faef1efa77715da51287ce217defa1546b7986f3215de4b779c2ed7782d0928ef9d796bb93bae6b8bbf7d966d977d486ecbfbb45d87e3d03f0b43df5d97be3551bb898cb75acb98e615c6ce8559d5cc1fe6f325f0a95546f3f0ea4c2565d0f8c376c3f68b1aa5e29309eaec231cd5afb456485f0de63d971587be4d497c5ddeb5c359861efade842edb59658a107f6f3065018b1f7c25f5da1cd76afa6d887f28f5147658dc1f6d424bee2cb18dcd38db632a2d0e3d5d82c43fd256b8184878db29b706fb7fa39dbc8710bf6612ec4365ed2e87c39b7858e2de4707c9d6584684f5e4fa75975ce44b55521d2ebca6b791ef09ce210f99c69d7e3d059bd92732910852d6281aa1e507c77d9d4282dae91985929b2ea67358f5e67e0f1c68f546a73155f8d3837)
(br 136
(pk 8 26 0x1ccdf97aee52ece7039cf46456908dc450317c939457779b7df28e448a16e78f4a301c7a0f966c973d6ef7d5c237be8417ec8e7da2eed37d1c5803cbfa7d7214d775c1b8e6bb5df2d8b6c9e16ce8ce141cd6599bc5716b69d92d8a5aa1f35d77d0a9b39b690e3335a9c3d492a993f539054d4f5b306e2ecaef5693df277fab52b71496655352d0c1ba2ce508839241f21e5326396e4bb2b287abb7a9279cc98a37aefd36dff1)
(br 121
(pk 8 29 0x58a449d0cf98546ed0dce43aef9f7d417cfbcb10b937ed244fbb5fe45fbe6a49d51bd4336b98f2ff36c5d18ff3d244a922c7e3543fcb031a8dff6b703dea3d73949925628e2fb201c3c8aae06e2ec17edd38c5480d77c7a1fbdf764e62b03caa9173e24966d392543c7a3becb5ddce293fcd2a31aab938f54570b0371aadcce55031a8a7121970a5b623fb2495d0f01aef94e474d96cce6ecdebd51c5d71468b43b430f79c3d29348ae567d99d42a6ee5da8f69d92ba77a2db49221d9d530bed8915b993089687313f63d31a10f51642e54efd4857e703703dea695ffd1a1b853f06edb6e5dc67a2cd22bd50aff64be262f1)
(br 124
(pk 7 22 0x2e64f5dce6908de28af757e0f9a8ac2d19ab9aae6e55b9768bc5f4cb6d36ce25fabfbe2b858522bf38d382dea17ec9c62cbf0af6bebb2d572274bd6b4611cdbc5aac911c5c55aaef9cbb2d9a2d75ac8a715567)
(pk 9 29 0x3ee2bca12295a47fb632a0c77cff7d1c8b9287ed49691398b6f8d6533bca5d923325efc7ad0c1f159cf8817dc55a3be58a0c169723c5b738a29760b0fd6e6b9b0bb1dfb75ffbe2ece496913fc2fd93ec29e7239cc2eb76b65bdf03ce50a7322dd15b89d92337b50596f1c99162c672778aecaef0d3b7a0dce2b1763f20c5c4ff87ece252354536db9ce58910c52f7dc52f9c62d0895d937f920d22bb93a05d771593711481eaf73df85da1658867e2ee14430f336d8bbf7d7736c4b176d57741a45aa0b6900fb9af5ceb64edee2a5220b30dc5fa33122c5eb15ce914599f24e1711cd2ff3c72c948fd312916baef886ef658d45265eba5f1eb15c8e197a328e7e05a2ee67bad98320d228b6ab48e61724aeecb36cadfaffda0cebf83836bbed5e67158db7db722b7916b56562768abdf73c45dae4d7913ed1287914e42ef7d22bbb9cd3166decb54e7d19466d73cdb738f5f5ff44e2fa0dc3df7fa2adc8937b55f6cb6aa373c5414bffb20612b5c86bd355faef0b3fad77d9ad0e32eb5d282c2906e1af5dcc77cc61f85f12035b9b5fed536fbecb57)))))
(br 136
(pk 9 40 0x5c6b324a8a9b228bb98417b3ebb151fdcce46730bd4725284422e4fdd24da7d3a25cac7854c617d77478de64a13f34e548bce7f034893e03095be120c064b80c965567514c68b41fa9adf1841e66155abf16e3c2a0dc6be22fe619f24e765e8cf688b36e2491df359cf662efe1a31b0836cb91f0a89fe8f3192a6cdb6ca2c77d77e9d3f07c430fc564ba28ba0f244b95fb73b4f92e064a830aad82536236f3b67be8a8f31a0ce95187e173ffd4c9a98adae6b1251517b338cd9921f13acee648382e99518aa8a0ddb5f84a7cb3691efaef428793a916b90e7f4719e1c2fa5dc2b659a6ce5a8b1df2a8a69b732a49648b6de354b47341925cf7493e7f8f084a92592749bc1baee41d46e71eb6ed7358b621b793a913fa2d7773f110ecc6f4dbd58c1213ae2218ef9cc873fa0deaa3d0d29e938d9603b683e598f495ae835fea9328068f450b8286cf34caf780f325546d53d2d54927d28423bc44181eccd5307da6f27)
(br 116
(br 110
(pk 7 15 0x1985cc94fb983c8446f9ad9937bca4bcc8775b8b4867f18e7e407ea8a90b899a8d968f4f80e5b01fcb2e348db12f3fcac9037519fdbcfb31a2c84e639d1abdcef38671217937b9d8660e336cf51cd0f838ef81fe1a7e8cc97f873a3f8ca67a5e884cd9294321d3f0ba2885fdf18746dfd)
(br 134
(pk 7 26 0x7bd892ec2ee71b67bf686dbccfd0f61a7cb7730f4b791fd0cdefe5274168f764230b9fc579227c0714874c9e48ac8de961b5047ca6947b69c3ab0c669f85cfe2b64e58d4247329a7e995b16cd2e425c5be73b2662c6f3529bde090ba7e5b19c5)
(pk 9 29 0xc9b89feeca2d22a3393fba40dc5b2bbc14e59d85a598563c66a3791b732c34505b129f0599b65bd77bc676b6a3f7c7a23518d3cedb6f9abcc6cb0556d4e7db37a9cfd483aff0373893e56d0d5ed76cd47124f8585cfe093efdbbd47fcebe67f82d06f2a36ce64e386515ead90ea9fa649223238976f69358a176d2b73342217befb3785566cf30db495941273ccab99eb32847b7f4eb70fc2efb418dea3ef3fd65d4855e5a8e0927d2f7a15214b99884976db3a57704b2d8636eef1d22d0db60e21530a6876673a7dab5794e79ea1cc173eded98750884cd3f1aa9824bbcdb45fa3ebd5a93fbad0a2d1e8a17c2ec488474cb36c42e9c93df2986d8b5ef0ead919843ea1c50a282fd5328d97bd3f14e65a7be3a29927667936cb645db7a39ce0aaf970e7ead94de623ea856f3ef33ead8b60b4b6494fd96054fcb91c28660e5305f295486936df45a1753659e63356bb6f9875ef5b2d5c9138de4865ca65bcec36c2577ed)))
(br 106
(br 111
(pk 8 27 0x8f5b47ed9dabcd0f64ca748a7cad551ca7622f0ad970e9f8547497b29cd9d708dfe4fdac20e55ccb64c4e4d3e03b945a11f6c2a95532b53ff18e1d3e128b4a9ac9c27568a4a70b907159541e387359280c16d527506e71b68ac9a450f39c1198deff0a11874a36c36c0c1615d59f25c034bf0b3b7f99e670fbc56971b60fa38c1bcc5a736765320fb4e10192966079ca64c644b69c03c5fa73ab5897d67601a67a73851201f59cd2e01a5ca894f46da0c247093bd470cfc529b262b1899f976aa0c2916f6c5de6b62628f506c98db0fd222b860a9175798a5ae61d71a7c2d7cd1c630ee6f8d5a7acb93fdb1fdaf938f05a70f385d327480ce1976d418db47bd1ea2de7cf4fbca46543ced068a55138db6f)
(br 167
(pk 7 23 0x6d1196603a6ce92539e0cf5e7a7e5dfae9f35d08237a87e839a711c5554fb15723387c53b9f29893df333fb551e478eb9e1591bac4a129f398d79b459910ed0ac435a9b47e1097e7f52ecb7427a6cd1e211bbda666f0e939c26cfdef8cdf9d9ae67399cfd)
(br 174
(pk 8 34 0x13f1871bf6918662d050c9d1c62b9929d65165ada77d83e1d0b46611cba0c99c49bc69cb73d28f2be311cded667f79657a84733db0597a29c8c9f037f97a9fbde626b54554bdd993e13b388c99c49ad4c9f9c24653731cd7a5ecb98737cd8c9dee760e6bbe1138e67a1bcc16d4bd4297f3d55a70aee65f6033929c2e5418c39965a34f8ddea07de8af847a03bd222b5d3e07f0b6a0dce46fa4bf299c7a8a91acae527133ef1d00db5f46d955bface119e7c6dbe80ca71bdc85cffcf1548beafa3d39c3)
(pk 8 27 0x2f446915b95a0f64db35dee7874e6cb01e2e19af5cf75c199c2565cc96cbd7aceb2df13ef96e1a78a0673ba4da73983229cf3c72f7cd7cb6abd45ca803f0869e3e6ce132647b4672cd6cbb20d9d55782feb85a43cf932c49eadb17d9886d4a771a72582ce7eb48a2dae4398d14e4ece24625cb270607b6be31ee76ed91e01fc24a52dd40fcfdb444ddec99bd063e68f992cc17ce903ef41f01e2e01c3cdb7733b264e6cc8f7db84c6973b669f127a81b6e7601ff791b265515e52f42c8a23d2cc80d939b05cc4fa9e9ebcf26454cee57c63d23874e6e79540f019bdebd66d36c547a6cf8c0c7a0b73cffe77f1d3c52f469c0f41bdf5b9cbf87e2b39857ecff488f70ce53973c9b9711b1bfd0036ae5a6dca55f44e3d6258616a0db4db))))
(br 166
(br 131
(pk 7 24 0xaca66da8929c80717468ff5659cbce48f5f7d09e5268d227f4e3395943a853a586d436c2e4b3fa2d650e80dd961ea4783f0a3def85d32ce8749345e96b84936ce7c301b3af25661a5973d377987aa4b87cf53dfc9255def8d0ad52ab5de93594cf0eed907579251c1d09189454fd5e7f2a85d45e96ab3bea72d70be991583ece6499ce4532327)
(br 121
(pk 7 21 0x71518cee4a8de62b121fbece2564bc5a7d15224b57a2c8e9f9aa8e5c97f2cf3659b60923c85153e17ce40611b9bec56fade7a9394636f54426f4f89d328a4e5ef333ccdb7125d708ad32e730b43abd2393f9233f2993f5ef2d94527d17eb78dfe9264ac1e7a48e03d9c36c9daa6f73eef)
(pk 9 30 0x43fa8db394fc2ed525ef4b16b874c96ab5d3b19bc8cef913a0d9b745a3daef7c190df279dcbc29245f27a42cd79f259700ebc4fb9f2eafd502daa0a37a8c7433b8597bbc73c57eaa30fd11ef8f090463a6f270698fc942acaf48ac433272ad3c39241f4780c3f0b8ad5e66ecaaad5942d4fc9596bd37b2492464e64a99ccc941c1225da7c83c37aab5466e234bd28ebd796b01e293980f45c941874292b01ea2169543abd649b6148d3921f00f7d76495c51546afc99f058c1de5c4aa7f392edaed4aca736754629418db1f41e1d4196c9b60f91e79aef0db0dbf3e90b72307a2b946d8e7e97bcaa0b5ded6299e5257a4e1197aad07954247a8c1e8cbea8f5d50a78b529951a7d15aebbc6da38c9cb993bd5c6e25393b08c7565049930b5eb5a4713b7b5087ca0cdee793b29cddacaf9b94e61d5e8de4609518a44e19cfcd65371d9845c9f503d5e3072727e7973d16830ec2924277942234fd13ec278fbbc1ff128ea9aa07b955ececbb7bd3f6cdaef8de54c49a367)))
(pk 8 20 0x25aa22383c34f2ea30968e950db6f01f148f45ad0df1e6656bfd3e08e3c0a7fbad3e36d96a315270db56f91975a6f673d434e01f1e7a9685df46d92eff9b09c2922cc8f506c3717d8fd99290821c496c81e761bcf5032779da9fa01f3c75fd9b2511f324e9f0cf9d8cd448392fe449339382536470791e35cc9324e0548a2c9b17739eac4c53d6ef51a7f942640f273966d7b1e06e8b217eaee297380c8f5551909bf66161a5d64bea6483cfb35b521c07eb92c8acb7be4b6b82827ecf3933228b1971eff19c968a9b228db07a2dd921e7c8af57be8b14b9f866493ed5cfa33d4295de512733a6cff9975a8cdec973caae761bf81fc792fae6bcca8dcf4f92f1d5)))))))))))
(br 158
(br 157
(br 180
(br 155
(pk 7 25 0xaca68ec9213986c926b293b11e89fe76cbc2bbf01c470fd650e80e7f92c47d8afc49f7c1f448b74d2b24d151ea22f30e4627722a1470db3b5fad93b8488564a3aca497da282c36ad2a2983655ec1702d093884cc733fd9cda64db96c5ddb51b198b6542b2242158a06e89fe1f1cc1fc981faa8a85884bc038243fbf22fdf64c90b9c254f61b9b)
(pk 9 27 0xc8bec33b92d4bb9f4282b7f7a476bbe9adb412670a8d8ff2f408fe9f16768b2ff6a353ffe804bc098f0be6c6a47bf8ad0b063fc95ce47aeac71782d2c59fb269fe674280e4ec5e8f04a8a0d3beb8e847027daca12fc6ac9598a238d535db29d7dde0fbdf6c59d93fb3c6a4f7a11b98a66607c0e4fd9c9f5de5423bd466fbaf4515420a9756d479842a7db5a8f64af4d04926f8d06d8acf514c2ec8ccce512701cf5435a1aa388eaa6b7d7db6824ce731b19df6c5376d65bd398a8ce4e161fc373f159b0fe05ae9121457d05976dd407676db7eb6354d428a874c7bf837efbb29126db8fec77be8ab72ca7717b3a045dec74dafd6cce49029ec4606ec90770acea2e338ac275b0d9edb116fb2b6522da47fd84fae47b0e010ae15f32f0adf977a11ee6f66399548be3d3e5d5f611959b19b6b88e123d951fc9c58abd6c275d80a8f7abebedae61d362b3d8d9925c655ae9b04df93ebf2d92d5e84db))
(br 152
(pk 5 13 0xd75fa29ad1e44aeeb73d8fff494fa169a9f)
(br 168
(pk 7 17 0x1379ce6219865e64f3a324f616bf9b85bc57b44803920f25c9310999ee6c1215b39926a0a21d98d51ed626fdc7fbf6392908b32135e73999d6c5b3502e899ce6c77081de0a365f814db)
(pk 9 36 0x2113791172ddd64fdf962592b0bc74c907bd5b36a417da27efdfcc9337da3caf7cc7f42dbae3276a4454e7af0ca39856fc673639c86fd6edaed8bd6c2a85f245fe4cde299c8ad6832527d5e61a1452735dec25f3bb0653d966e739e694d8dd0670702138045c061489a47f8abbe57e4929ab62d4bb69b804ffea013fc929bb528a84bb61be69a1de386c15429b1ce9f4dbd4fe674215d71a7cec154297c3673acb6c82ab650b54188469d64d69a8f5b869dce2a9a1b6768455a90ae0c4338c92748eedf348a7e1b2ccf98fc9bafd88b3d0a5f07cced643b33ccd62b0ed6783e6c66db221670481109669bcea339b32a094dc9c26e5655b37cc9bfbe60e9b0d99dd648bfcfe0935a3d6e9943bf35a4d77b269aafeee1a93a52696769365b358546c5b5ef6c9a033713efb429a565a944558e2f9b310addf9f69ab325c1e4fc9c9a0787e28584d8a2e0b965db13b0dd943d6efe7492cb12524cb70205e38748f3fd7a249a6bd79fc84db0eed220d858db05))))
(br 152
(pk 8 41 0x3f8362addf32fc167f11cb125a8dcfe2904966fe6b75383a141f9b69f8ef9d64dbf6c416ed9ec5e5637fc66483c6f671aadc7fc97f992d61beffec1f1a1bc6eb9ee4ef9a283f45cb9f22ea41a8af9fa8c99b864fcc9155c36d5e7f2ca449e4b4d170546d962274c99def1fb3004c5274da535d3cd79a9f115186f2761b66846cd3f3d61856c83ee7bfbec8f851675c7f4b353fd6e9935cdb30f52911ed29624f7fc0f4d7590fd)
(br 162
(pk 9 33 0x1b4d8a912c6e1a3b6e0cd53b8762efff0ba65061d8efbfa88250f1ff9c33f2d32f9b9ed99556faa232ed7773a8a0d0f04cef036092d9bffef98aeb89d74865c1e6f373c5e970ed0f3a5ce995dc2e9dd2ccb11234b4ef9acc27407d5b798352812c9225b1251382e3444bf99793517cebcaf65be644b2545a46ac90d92caf7bfa1fd0bff0d8ff45623495e29ae2beff54d2fa1b0289caf1a7ccc92373537a5d4405c9ec4ff9a44f166e1febd3ba6eff0897b7ccd55e9df1c65cddce57a12c457dbb55a4194d5c7224b74dd8e6a96911eeee03c76214f11ed2b309d284f14bbbf9771a9fd1259824149bfcc6bd7a2b1cd6686c5f90935fcac7ff7c7bf98bb34e15828ef85636217cd92d51a72ea09028aafc61d12914d269875ddfdcc7f6c7fe4d14c1455776393a4b7fc3a89dceaf6a3580a6b73378a8d6fcbbfb1a16f2c524b2cc84461b5f98f5f333ea3)
(br 177
(br 136
(pk 8 29 0x4be01d9229eaa89545e8904b9e6aa4b669b8546fde1788655f763fdb264ed7b0ada4d4af3dcba6cb642357de2dfa966da4af8c125314f667bcb6d53de540b4aaaf083a226bcb6bb9ed15925a79dc5ee4a49924330db48494b304c719d99b938a61ef66661ec3a9ba2724b69b0da0e3da6e03844bd95bfe6a9b2d909187b45c927bfe029a5bfa16ca9ac3643ae4fc9bb5484a99336cbe21230ffc99a1521a23fecc2a023f80a110df3676835b3559314c9454bfd0ac852e1d7d0ad1456a09bf1f302498d31e383bf836b64a2a9a57647eb8b6b357)
(br 145
(pk 7 16 0xd603c9d44ce3ebf8e732b61cd6c6c5b552bd22f54ee59619a57193ca9aafaaf47b6b3a2f7abdc5bbf971b7552e1b0d355fd3bf253415d5354e61bf66e13abd0e1b5d32e736978a95e9e01c6c5b2932c9c9b221783c919bb25f413bfa12b)
(br 174
(pk 3 5 0x16e2f1a72a697d)
(br 151
(pk 8 29 0xae1afbd7bff6b96c432aafdea6951252ce5b9f541265e19d215af1abeabf7f25857ecdebd909f1dff7387e3330725adc09ea055989d183bf8d06bfca267357248509357fcf9ad9ac3651055f95cd53fc68ff353cb46cb60deccaf6b1997711fb90796579de57aee2cb4e187f8d03b4af2cc432595d6e8534b54d55fb2443cb9b9145b571fc68b6d41a3673a0e5e82846e4df24e957fb914375c3364978a69b2ddf8aac9e7fd)
(pk 9 27 0x366b6673fd579838d629d925d108ea6d4a287f7e2da89f3d981e3e96e1f8d516cc0a2b9e37637346b3bc4e4d218d40a21e38f9c5853d535a55e13ea87cd35abfc6abfd35643a676cdcf19a7e9dc7fb070da588329fb32d346ab3ae7cd5ef74ee4f010dcc85e648d6599c6b57193aae7418699dec6641b1dce118d2b1ac1e3501f937e4bf3c6ecaeb62bb2403cf1b16cbf07ffc8a0a4fd50cd5cb04b24b64e351a72def8abd91a664d759376e7a8b55f63a0d89c4ee17669d02693fc3678dcf2d388c8ac3b52019a276f4b213f4ebf075071778d0d9ec0a4ad4a5c4365a38f1ab88eecb669b6e2dd784e8d2dbdd5ebf675340f939452cceb7d500afc8bd383c78d06bffb1a40f5ddaa01052bafe65ff68a9349d7db69fda91efe8f73667359156c95060ecff5e6a939ff69c3)))))
(br 197
(br 136
(pk 9 37 0x4bc5007023fc559043ce87496737fd5f92a37b12c796645694dc4ba8bda6e8a5b4d86e64153d95eb8024f6b93a9b94dd92b5a956bc926f64a295fb41d2d9bdfcd537ecc2b4fd2966579bdb36907f5b7324cc2d1938afd527596dad7252cc2fa6a6c461b3d9a52fce00ceed70d3c792cff8bebba69264bbf836af9925d32d21602d8ec357bde4e32d31bbdfd509d4c9927adcff2d94d1769cde7376ca71a714e5d36d986c46847b378de3d90d37924d0b07be4e6f250abbbdf3074d11cbb840b6a3788d0aed8493f5b21fa30dd2f9c1c8943dae54adb37cdf19ef7a27b0eff9aafe2182c9b9d9aed273ed1bfe8fa048c2a9d3dd9bdf5a8d9a19f854e715619a4ac9341d1055088fde153313e6e6bd18faff7fd9dc925e3c4202a3354fe28de218a57953fd3722b4b5c4216539b12e2a1d339939d46279c285325586e832be6a2886598d38842c969c1ca64dcec6ffab61509bf)
(br 151
(pk 9 33 0x4c9fcc0a016a01664736cd3badc5e21a8becdb68792d78763befe02a74af5984e7f7498f8607ce6bd4b829d5992cdff24d5e162c9bcd6d5075cdf7db7be41df36aa5d77708a44e829ed6f32cbdc6d7e218b332396b9cf1b556f335af327063e60f4ca6f619552eb712e88879242bff680aea9659d96d93ef93265fe34e598c9da4ad53f85e581b1a6b429ec66831a93a8b66b7154157e21bdd7765cef14497d2e4b6cd7faa7f368da6cb62f37b24b3058be010587e58b6add0a499655ae702fe6c925966afec8c6e992ced690960fb5339ec66cb579bc54b3059aee67f8065c2fbb3373dc0a3071a4dbb2017f0d06c3eeb1bd4e3786ebab592218598e15027fc33665b5fbdcd5377fcfffd9f0ec943c124e9fc4373b3b2cc5edb9714c902c666b0cf27ee64e39eeb22ccfc6b7f807ac1237b535e88de6b23325d6ce050f67337a7e0f99c12a26a1645051b092361b26b579bc6d6f092991233118aaf6eb4d9fe34338d3fad8d47fc97096d86094c9783f4d992a6c37025adffd)
(br 145
(pk 7 21 0x13c551a06ed0b61bf710d10b579d6d20586b5b3bae10ac3db9ac9d0f197b66e35f9dec6aa175c9e5e2da240a27df8b237bf9ed7ee716c6d9278cd7f4c93f9affe6abd95824469702875277bf10a47579124911ab4afdce6219b92c13a15b2f4b7f5ff0ac96734f16d9cf75f9ee6ca2366b99)
(br 192
(pk 6 22 0x272ec16e70bf143f7bbedff25be8d68c07c6963371fdffaf09c352895cc675fbfe4e34aaf0dccb0c270d2d39120b4da68a8cf7586c97aa167ea6e8b6e4542d7)
(br 174
(pk 5 17 0x7bf5b23b56bddb07ccef7ce0e57fdbe6494b9ad8e65c57d)
(pk 9 35 0x1446bce4308247e2a9c91387fd643dfc53b5a29646619c691867d5d98e0e8a73cdf73adaa1b11e1b9b345358cc473235af54c64d92d9a8958cd16fc7d85037f5a8a4ec916a930ed5b3d88bcfadd807df0364e817da149744f7e77896e0e1a81d52511669a7277e58580515afc227495ff9935d2d261450be2f149c1d8e5373a92848fa161b04b55ec7bf9937218e7fa8a330496d337e674d9a2828a4deff936fdf37f3fed74c8a494d558b9ce77cc0ac82fa64b205f3939ce2710e0c99af043c93ed790732024603f07c09acbd554ddf416b996d7766758737b5511df04e9b2d7d516aae36a7b378ccce61f9cb22db76dd44e08c4ead08d1cbb0283e04366730f926bfd9f534fa9d2ca77c50ef8bc0b76629feb139cd44ec5850249dff93f398ad9d2d825ce61dff2f75df66ed0bd61d8415b614ea3bcc9d68dcff029de6db511df3b25b37c50ad642bb72dcdff67daf7fdfc6ed01b1a273dadc0a87afdd90481457db5cd6854c9fe015799cbfc9457fc3633d653c8a26f9d0535a6cde452f2d81ffdbf22939377daf41992bf4fc33fe21555645f810093d7a5df6733f951374e8cf2589d7f41a1eaf2bd64839917e2193dce0b0d25edd513bd6d7a3))))))
(br 192
(br 154
(pk 3 4 0x452ca8c85b3)
(br 145
(pk 7 25 0x42d75dc77dff2c859126773ea8df1e4e8376874e2773f550b2452fe994432e2305287525c7326adf811fbb799d0f4cfd0bc4efa420f045b56ebf911abaeb74cab8bf9f2cb9e767acaefa7f9a5782d961b73c6f8f1be6c47fba47249dd1fc264888233239c6c911a47ffc2f8528955ba6429d75707e424e26f25ab7f37)
(br 136
(pk 7 18 0x3eebcdebcc97fa8cb924d68f1bc244e4e34de292227598df8e452a578acc8b28424abc94ffce8a4258aee597fe7c42c765a718df7ef79a6effa6ea80b9aed9253ed525f3842fcd91242c7151b)
(br 151
(pk 7 20 0x1ae342cae4a0964b9d308b2de6a81e3be7fe1c65885f396c52cea9a92bdd3bb2c46097fd33b4b4e4fd79d203fe66afd3dc1b15f48bf335eccf98cfd48e167629f3977d579cc977dd73240d0b1b6588d2ef79f32ccd7e0d2b952293cdcd512dce35ff2d38cf7d3f912cbc7)
(pk 9 28 0x2f7667642cfad60fab40f5f99c2927518a7db1d2f3514893b6e2d3b99ff13ea829b7e719c3627a3713b467fcbfd563cc91522bf0e92969d5effb1c4eb76a81f924515ffe4b5f8ad6e73b54369d39ebca24e3993a2b1a453537abc97f39b8ad5a9f83e597fc3a1fcd70abd6e4a7beb817aaa373981f03e46b70ed6c99ced83e53d54d8e1c24af59fd606f69549182784535525468f7fddaed539cb9aa5e2482deed7270a664268d6ba282defb2c3abb39c1ade2f58c20b0ed7a64137e5e81621b1bb5f55083b7b9658dc8910cdb6bf33c496babc1f5a706d35978e238ff7fcacf73fc3b5dc2ccbf44b7aa4425e0d490487f8d9a5983e0d4d0492c166ff99ce2902d221fa1d726a247fcd8164e0ac681fc928c2886097b9ce4fb45535efcb1510fc3b3fc9d259efc8824195ff225b4b32bc17dbcb1b5252ef732eff5413f65ae76c4e859c24ed093db0b7bc6b6ee9df644a5dee37379f)))))
(br 179
(pk 8 28 0x1ef151edb0b198eed5d44bb7cc3f4f9fe2188c3455d735630822a62ef1bca5a9512582f680b3e8f08b56589f5e2bd19089c9ada279187eed82a368f1aa365947f3213b676c2db44e7f65a667c29ab87ee17cc4313824442ba68da8d96599089c49aedc22188df35a71b42249ab909fef989dc3a957ad8a32e6b11d54670a0d9fd5ecb42814f643f47b1bf6bde5b0485246f98b3f421d7b2c0b37d1823c26d1a5314d441402544e43b3)
(pk 9 29 0xae0532af4f8bd1e4fed068aabd86b627ad3a8c1aa3d98d444d882cbbf6922ae24f529913eaa533d8aa3c671455c92793ec79702b0c2b91888b62b9530e28bdb76673c29334636a3d3e21b9d549351962f9b1d69c3d814b60b1a0588a8e6816e74c9367ebd762a89d86848bf5aa2c9fe05912af021ec0c78afd6edb0c279f27d2623dd23b6db10b216cd06f98d126da0b29be67b9902415163c229f6d759aa8be92f91d4d94c8bc1de420de11ec9cb665adf0c53ed8f6ae23829ef3d868d83e152bcbea84f0b09fc3b4edb79b4447baf387660deb2bc9c011b378ab2544349e33dce599d20b7592cff571a828ff0cf8b0a4ffd93f32512da4d8605f2dbc372d3b52fb4cb9db3452c93254a1c6c9429ff1ebb26a28449a16cb1aaba8c87d8c273a1eec24dbbcd8bdfd522ea415daa7d440be6a32a5f4533fe2f82e3c02012a50e3c922fd83535bcd48361e43e8d45a1b9daa7617dbe8fc1524f322b93c4e83178a455d614c791fce4d4f8150f39c6f2c1ad537a5da9419ccaed48ffb7d08dc1b5b6a96459dac30159629168c6d5799c3723c5b6550299738a9d9ddfbd))))))))
(br 154
(br 151
(br 167
(br 66
(pk 8 27 0x254a630bac9cd77bd5b34295ed67f2c610ae6f835de0ffbcb3738113dd203778c59455de4f429779e97926fa2536daa2d89e9fa524b541f2701d4a04b2495def991c41ee926fad51b6f539f088e3dfe1ba0a9236f13edf50d9d9b36b13c1b83c11b957be65de116d66cb1523b566e1192ab5b3f239f54aee7b666f1b68a83129c9183faf24f6809199bfcb55ef03c3a85970de477b668507d9c733de5e7b23a7e0a79cccd42f2a36c6f8a853595fb5aa1b6da114a127c9c850d0a0fb54b6ce05c7)
(br 209
(pk 7 22 0x75f98501127aa47639ed0663b597474e6251101e9efa35cd84ef2ced98f54dc07c8a89cf1bde06e472ab665e6adf8af4f4dc7b8543c273d01217d4f542f9216280f6bc92eab8544aaed54f89c73d98aed5f49363bb66b5b)
(br 53
(pk 7 29 0x1fb54d204463647a833a492078e7df35a157796676d95ce1d54f874e37fb07f9c33f666a9b71d740f4188cdb36828b25de74a26fce63a56d2180f256321404f539964e563638fcaa4f4ae111cdb9d2e77d822941f3ded6054f009c98d3efb07c434290646fe25438fe3f96c044659924bc59bc850d0aaf6707c74aff94d6ba04b1b57e95efada0fb9487199a44e9bb54fe93)
(pk 9 32 0xba08b9f935b555483e5b2eb3846665dbf0b246de2c837129516f06154adbef05d77846b2039293bb18d38757d1667cfb2a5dee6318379b2fc22f8cb66b3507d3f428a99ce674a0c5e4a05c705e3dfa36ccbe7028a89df318dc9cefe179ae298e0dc7f07975362af7f54d54707c63f784ece0bc182ef79abce65979f5fd14c75d36cbf2d9ade4fe3d632dc6d93fcf6c99636e0c1f2372eec745da42b555c7bb72ba6b2b82f63590db59be955ce9e4f0b8f515ced8aeed987466270792fb5db0448c23c765f7bcb66d6b1cf24ce392a76fecf617844f7365d13c191c479867365b04ae9776992d4f6eddf956be77809bf2a857fbf783eced2e6ea8e30fc2bbb4f9360939f90ccae470ecfc6f6a4f9280e541185155b59c03d2b586b4a67e7853746dd5051a4222f319efed27165f41b9c85b078bcbaad11dcddb9b429a88673d268a051399cb67c8d4e769155c276b1c8bdf53e77b07))))
(br 162
(pk 8 30 0x7e2a4741a6c947aaf6a4d62a4875bb9d8c4f9f3c6797a4d609253788d745536bbd3e47ffa5cb758966691fc0f393b6c540a9b6cd47549f5bed3fe4dcbe584e5b5e91d7447da4e9622a234baa1b2da8c6dbf61eab357b545477dcef98be6327a6cfe6931cd32f1425ffeba6b72d5153a495b5e536830377cc3bb5ddaa4ada17cd57e47152fe6ebcfe2e45fa1cda85e2e5fd79bdb14fadcbb965b2780fc93eed1525cceacb077ea82ee90f7973737)
(br 165
(pk 7 22 0x3243f0758d16bc2ae496fd62a7fbd2d996d280dd92b703efc4bb40797bea5b6cdb43f4dd6e2e3624f956cd075ef7c7ab318d5e2f0bfd028b2c95701e17894a810bd8df313ae962f267c9b9b5be6f76588073a850bbfe17bc99ce6c6598892198e0afbf53c8956c73e7ed67ce15eed6fb30f4cec741b87a9d0bfe9ea648112b5ed05726de0fc63179bb9)
(pk 9 28 0x2777a83ab217b48b9ff7482ff309cd38f56aac96cde34e932c43fe2ed40827494ca0f96cde4af491cb1010299fdf1660db105f2c5b572ff1db31a87b6b4af7be6c90892ede7cd3611d51658cbbdaaae26ebf3b15c974a1f21e7f63abc66f55fad9ff07d92255906e4fd0a9de636a9766b677b3196c7079bdebb6280b83c5e9b63b6c507ce687addea1f98e6e3d003d662bfebbcd295e57e250521c07b1875b4b6731ea6f3e3d47ed4bd2851529de5dadc43029ad065b6cd3f39a6e43bed5ed5726487adfb87248db36ab94072b9fe7b7596d5cf6a931c5f30ed4a6ed98cd755ef2117a43fec67e0eda9e6296ce7d539c5ceb2dcdcb9d6bff7c4bf90df2f9203bd2cb4db94235726efcf3db3d424f33f6cc175b2f31d973e1d66387f3f7205f5356ea61c2fa155e1700ea8869fda178371e577d43a9b9bcb6d51748f2c6f06e790ef3255d360fb3fd04b156cde45630282e04ffcdc3a9712ea87e731e9c95))))
(br 123
(br 111
(pk 8 28 0x1f189bf1368b9e32c523753e396690ddda83151e9757336d683b7f5dc79dab264f1cdb7a151b69f5e95954b68291c720b5e586f3597c0fe68498cfe597a5548f48e2363885e4a95ef2565df7df8437e26db9b60dc7939029b7445bf3909c92e6db8ea8e1daf3f4da095f81bb548ebd155dcb257d6b1df307c0b142a3a6a9c43ae5ac177e2b5589018497d7e61d0678d9339bafa41f1319fc9d43f9a1d35ab8707e11b638a2dd0b98d5c179b9b7e86dea889af08eeec71e9c4a8748e9f5b)
(br 121
(pk 8 29 0x594aa4206ec4a7e4f0aa7e5d850dcc54bd4e4da39e767f6a8872cde32e6ab8477919977776c72ce7b0db3df9248e736639522ecb6232ba7ead15d9de5f1958ae9fc4711282e5aee49b1ddb393d8ad445b397e4f25493e14e50a7c5633c52ad42825db3d8de0dd45d9659a4c6d53f887ea6c7b6727f6506dfd6a9bcbf429f2502ed01628e61ccb81ba1e637d4dc2f91cc53221ea56544b955d34b997414739b356b433d644dbad5bbb2eedec69dd5db16de4decfc6dc39a14f80de45a943c87274c6d53493fce03785624ae3f)
(pk 9 26 0xe1624ba3a8a956f08e6aa5b6d52b59c7361c4344badeb2ad8937f2dc8cb3c46565d0b5aca271e1d9af44a5b9999d14563fb8b55ac3a6f676d9af4e336718b27eb122cd5251c99e2d7763bb41a7fc571af43b0fe69c4716b8a7361c093986dcfd2e470edbab699db3f4974b79fd15710bdfdb288e2aee77d27b1c929b6f7b04ad536d066724b910c4d5b4245e249ebd5d5b2690374fa2951cc5de27b72a2abb1cd52a723338b5828c3f932def1cc50c8b6e4e85c0dc3fcf95e9b142136d17542e5bacb12547f739526aab80dd153e5b792cdb73b7d369fdcefa5be3b9056aa93114aa838c36dcc2dfd7e95d657f152c4cfc0cee86550965d91cfd4aa21177d59ef9db850cae9e1e0e84ab12176d15755d92cae4b74fa44aadae67bd3a2773b7d9b8923788459783fab769f9c3b2f82d4ec73f7621748cd5a54578b51c06ca1f5aa4d55786c9efe6729276bc866f2127959807368aa76aa4897bc128a7f15204ab4cc8ef3742a2b6766f76c74ad5ba6ef2cbe03ba72a1f6d9d81199adbf79245b6ddbb2ba1fd872a48e1d9be37e2e8af142b2197a25c652c497788a8a3359cb73376ce77b6392fe4977327a6e9b85)))
(br 116
(br 191
(br 221
(pk 7 20 0x5b66619e74aab8de4552a00f23590b8aa6cf792eb0dfef325553b1ec9b95cecf7d946a4cc92b29d209325a9a9a2dd5b40f1782355c77992f672f6f84324dbc73fc5b7651229dd659af50fdb554e2b6710793e7e37ecc1d472d5ba07aca5b37a6db4f6330bde854ab920b4ab768b7923a8965331df356742370ebbc9bf6ccebfd2259b66bd2b)
(br 235
(pk 8 25 0x2a0cc466dab4124fd1c2bda0bfbc9a546ddd0b8754ee20eb5cdcecec33ed88c556f8a895ab295b22f98a40dd894585b59e2178a30f7a1b6448ee62dc55943aaf4f62b55130ad91c3a8e6aac372c577bcb530f5c6066911a75b7c4af0945847932d91c2b553fa8af41e64c558ade71793265766155cc732db327e99af514878b9932b187d9cdc324db2d9c3a2b52f25922e245722ff21ee2b2ab5f6d9b093aa22b37b54b13fb12da8ad4d5578a9ce6a8f50b51527b03d360ad1f69cb623aea23ed01f7a649a9efe8d4241b75af4af7c821d69750481e5564c678c3d9ebd2cbe7659f)
(pk 9 26 0x6cdb534090ba6d066373f12cdff0881b8b3dc9b1c6e06ea27074271079b12136c9f1b6b3c3fd6629234404597a4129b212dfd3d58945a2b94d5c4f611a381e35f48253673d3f330926d936debd73caa24f28b314d4494719e49c589238f6dc52a324562d21c7ea023df791944388e59e207b12e6e71bc8f255abbd7aaa456cedef5b28338a7d658dc6ff497ab66a98dcdb4727e120098d640dd169a9b8db624a854dfb3087882456cb7915625b303c0ddcf1b68b4dd3600ace49988e5ef292450f266d624668b7a412732db89c8afe78e7115c5942f5037e11b6ffa2c77c2aff25e7373786d843037b3c89312e487418d39ec7a3fab8a93eb207b98844272af22d6207b3b4d733d9dbe724dff1a7354f4e1592bb1283c6e637649248e7b21c7aff84449d515624fe0fd650673c887b2f30db06e567fd3ff338a69fc9345b122e1ff5e172145c5291c81e4fd3e17ebc5e713de3949c92b3e6f657cbcc548348a6ac86cca8db2c8257a2939b957765ff26a2c5c598a08b732cdd7bc5e39b7b9796cd54b52e70b8ac735e1b60dc8e3d4fa1362af3671606eb3009eef89623fe7e173dbfed481ba7fe8e4928b57b1c5610c8b72f7918b2f6c6ef9bc85cae4704ed4f)))
(br 136
(pk 8 25 0x7aa8f24053d5e654ad1daca06e8b488c37211a7454596e680fc422d6af56c543aed998f795236cc5de847ade649eff17326bd8dfe4170fd5e026ae73790ed5459b8716f43f4512a5b9f02ade24e4a8d779fcb17fc665b42e90f78e63b7bb6bba7e5dbe6f7b94d48442e46f7139eabca0d9617578cf68e3b424bae12eb251642edb98541b85c4edf4876a575937c661d5a737fcfecea44cc6f569fe9b85f0bbe327e0629ff4fde8668affa7c9efa27b9885bc0dd7b6528c855a56e48f597dc206eba174fd7a9be66c4f8f5590ba440a8953da6ec976de4d4fed57d6d2b)
(br 59
(pk 8 22 0x73c70e54f62b41b9ce71be7d74169c950affca4c48b93e0dcdaae73fe8fe2b7fcc6e7a0cb21d4aedafa7b7fa8d3f326170fd0f03737a8cfed4624bcc9a1759ef9f2ed06ffb2ca71cabb69b62d467f6a8110e2f594ddf55e846da7d772cc930874181bea4e45cc4abd169b8e7d631cb6beb243ac497659a2c68ca979be6043573ce21e8c43f59b5069aae352b9bd16fa9ac77f4da6964abd2da0780e765ecaa4956aca2cb78c3fd2b43ab2ad86677651b50eecac02dd59d4a3edeaf1)
(br 48
(pk 8 31 0x136de21d0876573f925c96617ce9399bc739b175168bb15c86778b8bb2f2a39f3a8c97396709d9497b154f63ab751ee7e4d17b51ec0a555653996649e2ff950acdcf556a2cbc72ff4f958c68b2c57a7f93c9d516cdff4f85e7f36cb34506e6ea17bd81c49325bfe854ad0ea7ed9be3249cdcb2c6d842560dc9f6afa07fa47d7bed8c905a55ce570be591e96d65552a21d37cd4fc3ab8514392acb4fc045539b2c3aa7e4972bfdc4fe8a842ab309203366c4ece561d650eaa9517a5c3f4177bda8e637cddb74baad4fdb36d03d3639f4f9)
(br 37
(pk 8 25 0xc92aeda0d32a68e7d205d0be95ce4e941dd3fe57da092bc1e792e32afa235943b36157b0866e21e2da07bdede4506e0e4db6d734fbeaa93ec573a88240f7bf1c177905fea0cedf115f667b6d03cacacde73419622943dcf21cae36c54c9910db9f24c39f53d8a98d8dc437cd22574f27c1b86dd19896a395989f277698faa15f38a98cb3278e55c8710e93e21580f02d98b86dffce726fd6d659bdaa0ab0e6dbb6f52793a3990fc42bff9b8fcaf6d51419098c3b7c67fbfe6c7d5f32ccda2e57811e839a19b8a887e24b5a928c093db116d5cda9b92078c6fc4bcd8b53e42f7a454ae0256e44e9083701b98cc4bfdb67c42178abb)
(pk 9 29 0x21c176aa11ab3592ff08e8caf2cb3ed4cd9f40885efe2713fd5cc9078e46adef2a308f25ca572f28cffe4bd99e6237bd5a599eca9efc6541883ab57a36d6ca3e4b7559e994c90780eedb940afbd0aca6f39acf069c7a85aa9973cc3b3a506f7c8972dd0db1377323bc78d6466e7013546dc5228b93e9f83728c1d423bccce6f6471572aef19b0a847788e6fc8542a5e748db2cd5c38952b81bfbd7af8c0770bb6078e35e4659bc8db2b0e12aa3639d259b9de40f5de2ffacf01dca1d9fe36dc8d5379508ef51b932784f7def357cd728df3674935167c9b7083c1e97f903726e7fa7dcf452381babdaa9fab5652abe3729b64dacf2f823bcff6a8defead7c736722b08ef6ae55d1aa1fa0a8477b798776c66d9a7e6ccde9bad901def3239bb56f1046deaa5ee54caf8cf377856ea8cf6830f417f7d066add70aef4cbeff48272c23084e55b3fbcb903c2ebb8b7aaed83f473ed795c169cbc21d57dd2bccf35b7d23bc81e8bc714304ed))))))
(br 165
(br 136
(pk 9 31 0x478e6349251e95423428e308fc1c8391206e4b9d9c90e907126f5c9e43bcf21205fc9573cc2892d60f9925605d5d5ef25ea12a2b8e724838ade4bc1b217b95b192a73d97a562f0484aaeb6d98f61f14e83b97de7971250379b17ac92f56e6912091e936d90e669526fa8966cbd41c974d7b21389acc1d365b048ae381bd524d67496bdf2502e4a17d166aba6ca3156f39907225061ef957dd09554abce0f8e5b2172be92f81bf6c252d876edaca89569ecc6da2ad9af55e42f24e014d12fa131bea0df30741b80fdb9cfd396cb2f52de50c8b797f8752a9e7ac83793a7026307dff33c975d3d3e5e5a09154be6c5070bc1b81f277bc9b8edc9c5370ea5df34198f523b2db3d36d4a71886274a7fd35065d84694b3d07359121dbe6634d8ab53ca01d2e2320ee5b6433b34de634a197521f201af301cb6d992f370eaa920ef79e9b137aee591e8068dce836d6a455f32f644e29d1bd8df5ff571bc4ec93996fb61ecfe4c57324e2af2e0ad5abd728ab64ba48d6123972b9856f67fdc475ba92ea34fd97cd644bd23a46759a55145e095d97a7157d482b16e3371ece23a0dc5b152728f662dcd993db1cee55e6974f81bf9e1)
(br 131
(pk 8 32 0x5d75a45cdb94eb287439bd2ed6aca23a860922c02ae09cec22c6d9572d639e5074ae1f164ba572aa0db12176b973134d6538cf7330916ecea4976df506d42d8b9bb67873d6375930e9ea0522ff98cd621a29146dbfe637a8e5accf4fb5253cfc22cdb1d8a41f0657a9cc5ee56c5b71c92152abfeba2f07c1b8b28e3580514abd8f63d8f4db4daf052b710d0a298c8f371ae6c7b2ecd4531ad96a40dd36576776c855ebfe33d5e5d5e9ce7731809acb206e4be445b990abc67b52edaf53e8ac73da7779a319db972825650eb1c1f358a8234fce5ba2c9cb6e542b9d85346e42a46528c3fc2475b2b67ab9dca2f2bfd)
(pk 9 35 0x6c4af4987e6b07c2e05d5f52149b1914e8cf319f4ad9faf546e5e8ba691c2939396dba0c8e595d2741f676b6e739e292acd154b9673a7632ecd8e7eab9344a2bdb9576de5f476599cf8e25af6d128f4b2e74da68a9c1da919e2925f421cedfd4e39238b7876bd1596f46e5bb99ea678e4a4f78a181fe4f245ee4b8fd2bf5254337abf58575db525b5eb66afa3020ae177b6eddd39b66a46edef048acad2a47b76d4dbb65938d18e7b38b0aeeb24da916c2b579a4d0f93bc4c61de8625cdb238b76eaf5180fe28b07d8ef58a454d06e15fd6944e051b6a345cf9c29ac74db436a5cf02ee788abb68b371bc87992bdb70eb6658a77976852744329d5a9131bfe33dc8a5650df6e2b0ea1d64c583faf68615d496eae2d9b6a31b302394ea696f5e3789d08f78e6315fe91cad42f93520347c53e39685da92176df4bb1df0edf306e579642f81bc52f)))
(pk 8 32 0xe211885e21dcd5716c09bc0f7a84da30beb77ccceae0787faa16c5bc4e3ef3382eaa6f5baf5ff0ed5fdf05c07123df21f54439103a9a6f5de59b12b8c96a157a17d061dab9e9aa42a54503deac4fa4e7c583a64c535bfcf7e6e37bd80bed24ad464a8da62a0c0f199bcce5bc726ebd5bb553bd896866b159ee7c36c541a8c16898c4d5745962917be9f3845af48aeff6ab1d3703d44db25cab5e421fe7ada7f02b57b62ba2ae9ac66cb64a14f6af211ff8f36709169ada36c02cb1b6e2f1ab90abcde2cd363365a0cd242f557b86cf76c563db6a0cc642691b78e5d9785bda07bd5db4db123fcd0b8bd4b227f8ae6d9b71dff0166e63217486d837)))))
(br 152
(br 136
(pk 8 28 0x32c47f18f4f825778ccbc599a8a2b1a0f85f3886a69ec120fa285f058be8c1d15a2c660b455322b926c3a236cd08a39a8b65b660f96696214d4926c7626bb68b378d45049ec2f8ac1f0ed8cb11bca7ff069bd2a0c6491fc5653496ffab819dfcd6cc4e2f5b9fe1db5c9506ffa2c5c4d8f67a6f5b82e73343baf12a58ffd487bef86f4ab74d43c9dec87bb10768c4aae43ce534686f8f2aecc8439692fa6c3f74ef4bc9d35e47aebb64e8e935cc127b13b662f2b83fc4f505c509b6f8325214d29afd5af7925750b160163b1e72e28ad707c56f24354936baf7150d9f4f017c9e28a57912e886fdaea2720b2ba3d3e6399)
(br 151
(br 134
(pk 8 30 0x27e342c0b0fb5c63e20ca4b45e0d4a31bdf7a9393e636f02ca44a7a31fccaf831c496a933a8b5d6f3e7f41af5360b2ccbc1241c1ae2f64706e38475e0d637092dcb09fdc2727c6b84de7b07cc67076398e77ce5a06f17fd8e0bf58a2ca2bdf06ffc1b362325adce5a0daf257cc76059e4ce9b1e8d709cc2d1793e4ef7bd56e4b06eb92d3a5f341bdd5eb106b2d7abaa217dd97cc960b57929fcb17fd8ee41a0d0caf24b3b6c63599282d8e1dbfe2e1eabde5ee6f3d29fabc6a2895641f3da783b357cc9eaf2a85c74fa413b25c48ccb7b2491d36e12f15ee52d3888ddae6bee578e6662936f2a2cb37b248ee2c64fc588d3798c95d3be6997f36c31abd46283e74be61d39ae9ad9389)
(br 162
(pk 8 32 0x6778e852ba2e5af4afc94fc3644ebbc9bf7cf4b1937ee4906ba4af093ddacaf17c5fcdc189b4ebfe33cc389c12573f951925e9f248a9d2b326ee95eb13268992d882467a784b4afc5b12c5ae633f8bfe630ec97bbfe7ff22edf341b627493c761665e1ec6aee588eeca69c66db2d391337f44f31a502d6f64bdc25c9ff9620b6e9ade5f31531a0da86aad177e384924bcc71d85f65f2a94f2c4776ffbdcd6f2ba2a6341b9)
(pk 8 25 0x7d713d4590bd7aef258d19dcb5d8cafebb9a8969d059cabc522a2741e59ae41a77520ec7bf33d5667affcfaae35b2c729e94f50dc482fc935139c3be37cc87716ba6c4ae3f67c7bc199d8c4a677ecc9eb443de7a3b2cdff7cce9357ba0dea7259cb21cba85ee55e6f739ba75dcb379259fcf7fcf8b527ac51fd5c734ad71969be26b9fd77978b2d4f5f76a57727986e97e8f52cfd515b9fce48e9f357bdba8aa0dff2b86b18b24f7d0a8d5126d5c2ae27bf6de1986937f4967d593e32bd524e9874fcde4d8de0394d0a1d4d8074e93f7f1a171ece7e855ad548b2ae33acd7fc4fa33f70aec4ac9c929c45fe632c9ccf441728938cd772cdef327b929ad7a855f8aa8f93d472f3f56257be6f28a711afa4a9fb3)))
(br 67
(pk 0 0 0x0)
(br 163
(pk 9 28 0xed8e6f1afa49049d0d7a6aa36f2983b2b1d90701c2d275c5ee4904aeb1cfed75532fcdf8de2f8346a7afb0bec70b4b4eb34c85f140d2fbb9f6c725b5cc9379fde5ff63a65142d286f51966169e0fe7adff30ab9229251182454ff4da75ccf69f89e7f1cef5bc717b21d7a7faeddc6485b7ebb92a6c8717f0837874aa7eeb6b8d2542aea0ea556b3e9bdaebb44385772a7f23b5d7afb1a7b648b3d6a23dfd2b02497aeab6fc1235228535b5c476f7fc94e15ffdb1da8dee1a30bdae5fbffb936ebf3342ff43792ea7f513fc69ab187fa48525e39e4b1c129b5d08e5efac76f076543d6a26a4f902d6bf6798a0d0bb9b9a13b925e4deeafb4cbe88ec664ac5142bff7c60778aec42f6a71090e737e5442a2f2b18f37477e2726a8d747a2a7fa6dff6babcb7453fd2a79b617936f6bd51159bc4ef28ace3ad3c7391708a4876b86dbf837885eb20fa64d4eb63127e9f42ceb8a0f)
(pk 8 30 0x35359c7eabd74f4f6272250f2cd34f77f9c46aee716304a88760b12fe8eadce4940977a6b26b51d759ca1250d57bcaeeb705eb9366b0ec2aaad7fb0d6ba6abf515e8cce42d4dadd92670fe69fe8b4cae30ec164a6357075ae2e8a4535cac2f2145e29b139accfb30566a9bd76492c66290aa1b349bae9b0ec677e15aba2cd79935db34cd11397425148be6446b4ca143b7d91cd59272eb0595c678256e917945588ba494dbc9ae2b2645eb12d6c50b2496e2399afa0f)))))
(br 156
(br 151
(br 162
(pk 8 27 0x1ff1397848d972879ba71cf3aee5306b56a4bba58e72f6835ced211c760d7bcf69125b29bdf0d9630136e0fd3a6f2248743c67b2cb3e207617ffc9634e40e3fed725b2dce34b37cd622a31c18b397007f7f54198142faf4b10daef41a74e47a4b6c4bd634ba51b42628de6486c13b4e94543cb34180e5371151eb9d2ed5024bb4a2558a7894e57592da2a050dd108cb32392c9d5d5101c0a17c7a7b1aba425b51d8a65403c2974bae46c1d939b42e7498f266e2777cd879b3fe9b65996b33a495f37f)
(br 167
(pk 8 28 0x5b15261007d51f90e2f73e583f1739ce9bbc6ae58283f65fcc59e245dff36cf699673113795a674c2237bbacd55b74ab962f4db250ad732c7a3a39d6e33f54969734fcce4155b19b2ccee912e240dddfb45d4e81496f9add89396dd48b67be1fe59ef0a6d1b2cd364bb316cb52d06fa5d92cc95bcc91777435361f92d7cce4de748b62a1fbddcef9b5ce56622b20d786e35a9a56cc0ba541946eb20fb9c831a1f8f4b93d12ce30cf970bfeb24d2397fcb095fc7483d520c352ed55d7d4b4fa1a6abf8bc8e05298259c017df065dfccf9cd8a60b8dda04722da5276ad649bc4a7afa8513ab30149dd51bd937e9e03e33a9b56d3a2f1a971e92cf980a6525fde4e92d7424e7fa1788ade66d8aec85997aebe62e01f54bb3737)
(br 157
(pk 6 27 0xc6252998c1f358a5ce87811c8ecb10956e2be618fedb98df19ad9373add6c362743c0a4b7cd360b6a4aa850ea5cb10b877ae18d6f68470ded05be663649fc69663e7b587)
(pk 9 30 0x1f6ee6a952c4b2f48d38cce43b1198dced7224a860f94cfe058a6a81f024e2ab667f9c825accb28d694e448a4b8d548e335e97ae601d9b5c8baab67a468a61993a589edae630164c966bc3722de977b9a14442c930a9ada6c876a5ce1b428a4344ee914daa114bcc355aa23a0b3eb78b66f399260b2ec85d9ae31194c49b54a9ca7893041c6eee27469ac66b6d9964a685da00c527844167488cbb396d5df923799cb33f8a912630bef79f5280333aa4cac4d9bdcd447066aa4ca24a43bb26342b25c3b4d5015336aeed52279c1d254dffe07daa6f31be64719259b57b3963076b368581f44906222ecbc06ca5bb8bcce4717c9baa953014a77f140b6d2d90ed9659aef6a8bc3f9b8d69126256cc08053c1629e95bcb303694114f4d9fd8c01359266f73bfe972c4fc90be6e1bd29485b64954b876faf9a6f54f464fd2ef72ff8b6520116df3428558dca6c0bff9264393ab799053b31d829e5d524e7d6912f3802707d9926ffc513bae2d8f56624c678a65ac93d36f9ea9ef92a15ae5deef6482f69142fcb11f68d19c542ccced9c51787ef998c4e3b0d9f7df2996e73fd7481fb90d318091daa5365a5823373717))))
(br 136
(pk 8 24 0x1164a2cecc29d2fd4524cde0145f1388d1661da8e6e37a6d17349a8b171b36f4d7bda95e83e0dcdc56dd5ff0b89ca6a3b5740ec2dff13b662ece50f0e811cdfe06e6a0c7b2e067e7329addcee5bd00f65ff13b9e2d99755227ba94da58926e7b786c5cd2b9c9d37b19ae7f9be8c6f26c294cc6b2a8c6f539ae29372532274961f894f5f358c270729b752edef1525a9b17f11a9179b8379507c73e5d1724055ab2cd26bd89425061a632e9fead74eb77594c6f53b98e613b73ba6ed92391736c8a64c6b287adee3373249c015b9564a64ac2b686d635e153756b251522090d92ecba6f4a8331ea46f06cddb9b528a9b1ceb4b2a37bc56b60376e6b737bf67169ecb)
(br 145
(pk 9 28 0xcecd5ea8823cd4aaa6b0a6642ae934b2653a4496731cd233716f145c4f3d22bf916de27eabe8525906cb790dc96cd0d428abfe8e2572252981c9b538d6d239d54b67a27b78df165b86b69a64447997d12cb79baa62453daf742876dd5ff7ccd2050558a6901d64e516d57fc5614a7cde10cd7a0d36cd734286276adb5b3a53b54d225fa99c9836692462e6fae0d1356cded54fe7b2c0bc56d258575cfe6acc8b79b8925f9e45b7df8855115be93a7b19cd3dd6c4d85672666c4ae62ab59aad20d4d2cb0dc9ead259cc168b6f135ccdc7bcd25869fd063d7fdae916a8297356a456c56156ebddbcb720f2603a2a78dfe90d28b6f44b71a748c597770cc82e992548a2cd8d853a502eb4da9ae6dd44a73cb488b7322542ffc079f85d8e7375c955a8a878ac8a2a8db59340e4cfd267528b488f50b89fb)
(br 157
(pk 9 32 0x1fd6ca494c67f9877cc3a3894875efaf4ff0fc6d876176d319c52cd511e977a88cf25a0d9b6d980e2cc531969da91e8b6712e36d1522ab26a5342a3833979b26fcb42eaa8ccb6bd47c998c9b1721f062db908547bbb3fc12a2630ba6c75b301c2936c6d36c5e6db6c49477d45cf17344dddef995403f77cd4522cd8aa39376672392536c720736b19d85fc332162a6cb6160f5309ab6ac8528f2227d77d0b60bd701c9d44e297d9906894c6dd4393d5bbe7937bcd74ce9b0654189a8e1fadeef1382f5def9761da2be811c45202d73d86716691562711e81c5db486805aef79121abd510b8b38ab615630be65222ed93b40a75d653531b264b1df7bf3443f25fe6d81215c98b62ff7877b3bf36602d29c98e2917751ff262dacc5b1d43d16459b61b6070feb68be21b7f30590d32b620ca391dbde633c073a50f4d96614bf93a9aec6bbc964385c6a8789d5fce53bd86e0fc51aa5129666b2f312fbeec81a83d70cf2eea614fcdca8a29a756cde35f8a66ce2c3c97c371ac28d7bbd2852e44eb17c6690a35555946d9ec3acea6cd767158cd0f45ea4518a0f9afe8597f1ad11b69dee32235d9d3d83ef7964173522fa7a99fb)
(br 110
(pk 0 0 0x0)
(br 194
(pk 0 0 0x0)
(br 166
(br 123
(pk 8 25 0x63245c83b7be0db936cb2fabbc7f2ca551326728b22df3b79917e97a73298746609e55de6bf58d28e64e7797f6514ded4436cac71babddd4a2cf3436d360c1b2ef35e90db2bd987fd2becd2ece933b797496a91b39729be773c6fa1fbe6833b6c97c8e219143bc4ad577930fbf34d29bb2c2c34e2925428db2eca631cdc9bffce37ea20b3960e04812360b516cc5d16928129d5b06fde9a0da39754d0a4286dec1b7f2fc55ba0a7102e6b38aa5b0f89d9b8d)
(br 116
(pk 7 27 0x4bdd29aec96b661d1191cde32d65a71a69f4669abd10c147b593516c3b4e3659a537e64fcb6fea23d95b1b92f77977240b43b2ee5119bca37b63717b24baa65bf78f6ba0541c9b96c2425b2e1a2f7cd4412e9)
(pk 9 31 0xf18119ee92da19a4e9c860b5e876025a7fe0bbfcc6911fe5b0eb9d6e9132555cf7142b431cc1fba7f4a3c6e903788adbc4e9fcd2596a4f18be2a64e75b92d0bffed0c16258d3ff22639b8a39a9b85204c6b798ddadfdf08e45c49a949ab4e6a5fe2c78c55a865d3519b439baa9049ed2e74936ef15a98fef7dce0ec682d7798c5b4a36427577949fe8331962917fc299ba29b602534f604fc641dee55731be657a4d9fbdff428365637de8f646051cc3e5e99833e3ba8b6a64d0b3d22e712db382ed897a6dbde2f3d99d161291f12655deff8760ee5c73093398392d1b0db32695fcc68e1287cce6fba5de7fdf33936c96b52970103e12a2397f1c945fd0f37cc29e23f8117b9e68eb9aa2dd43b2c5ff6a26ad82e36ffac82f8b4d9b86db1f089f5c631b639bfdae17c47ce8acb2e5739ae4ae725ec4ce831b02e7e03e96142906dc9b6dd407f5ffe45d18aa52e4954987e793b8ba6e215161f2cb9dae831b715f668c94aa60ff1b7293f0fbad46e7b751cd9c5e6f418ac8b93341d976d98b8d06d35928a2ec3997557594c120dfa4db178731b33ad96e2ed482eb2eca8d3a394d1acdb00d196455d993434a5d94b45d8ac3b64ae99c1f7fdd92c887f34f)))
(pk 7 22 0x298e9fcf48e6731824b21b353fbfec90ed2be9e32589ed729d65338ac66c90dadf8cd38ecde920c472988dff0fdf4121da2bdf9a63f7075372c719b372e801d4d9216dd5527b6ce0ce926b5dff2b19976bbc1f8ecc609bf13467f7a6ed98cf743fe21b207faa9b060905aee5da298c3bf9934943b171d2d709f37ad376cd6e914529cd54733bd21dc592e4a9a8a2733d1))))))))
(br 162
(br 151
(br 155
(br 134
(pk 7 18 0xb8ff9eb1b2cde599d29f1ce48669f3a7f2e13c8bb24cbba4f8be27af1cbca79e92dfdc6c79af31ed32d8e2734aa198e36f314af13bdc7a6bc2ed73d7becb3da990a2bcfcb9b2cb37113aea6c8e31999aede9f1f937e4f6bf3d075273bccaacbe170cd8384fe95e82544d8b6dd10ae63351658fc3d710fdbc6df48d8d)
(pk 9 26 0x59897c425be66cbbc68e9ff977b496cf38e5d97faa01ac3b6daf66d746c157aadd8e6971cb06f57df2bc1b9b17c4e4d9aafffbe4844fd8a7201c0a7b017553ebf79138f4e9224d5c91a8b49e17779e69bcb8a5d868ec354db61b96f9b8bc87736c60fd6dee36494bb9ee71efb94f98cb7d3aa90e9ee125dbf1ce8835bc0d8fdec0fc5a661a71be7da8a66a1b6775e7be726246976eebf6cc5ff1330e89dbd37fd92e1a5373e480972af2294f1c5f1aefb9de7325b88363f34b24af5336dadc37c84ba2cb32f5c4b9f1cbcac48706d929d35f520db62c6395ba7f2606e7c1443b635e32dcc512fcfcf2718155fbafd13ed0e9428cc7a6b2ec90d9ede42d7b0a77b12af22434c66ab2cc6977fc54f7c0e1dafcf7362717389f1f94fab5f31a49c09cb366b679bd23875444f907983425bca60d7300eb65e9397a2ed4f998c58b97d6d23b2cb324c2885cb9b2f))
(br 165
(pk 8 21 0x18c68b69461d3e0dbd93fbf31c0e1eafe1e61cf2614bf2a5bcc8cbf76db66648af9d883424173d41ee9d14af6a5660bdba1e43f9caf79971874718ccf20c2457e4b9cbcf99cdce59a0d0f31b52091e82fd3ba43dd7976940ea9975acafb74be2453de776aac41b9f976bd1194c9209179ed770bb9df63497d7e277bed36aa901cf6bd4f9b53bcb8285ef4ae8b6bbeec3797ce321e967f82864e98c5f55271676d5451dda1e33caf4b972512db95e6cf5496ac506379929ff089d75e4f30f3129199dc54192fcfb4da0a138a49d40a448ab880e1719eaf25bdd92ffb5b9)
(br 180
(br 185
(pk 7 27 0xc73ee627199bc67aee748bc9b6dcb36849969d1cca83f70a9b1943a90e7c61b649e9b5c93e3d7f0f79c04bc8cf3fa6c7ae6526d0e7e5925e2759ee76a06e6d7e0e946f3e0979dbf64eecb21c8913a3b3fdaa1f8cf4d9b57a36c9319cadc5c7c6276a77987e6f199ec6b6797ae44ffc6bd1981c35b50932469c50c6aba7b1b06dfc1e06cd50f199bc544e33c7a69df644a5)
(br 55
(pk 8 27 0x73b739aec73cb01e6bbb19454f6f0706dbd9d3512d283f9f1297ad43f579ec66c659844fae2ddcc77f246ba7773393c6c65c496e520ef8fdaa6f1d47cd3a033ccd6c55e49daef01dcd92550bdbd3f1f8538ca4bc41bcc85e3ce19efe5f9779ebb10793a4f92fdf38a7db1c732d839fe7abf85ee40559977d53e6bb362942fc4876633d2eb3a733d3360923b9ead258ab66cde66df2c90be893f5b007f4eb9547f7faf4b739c49b301d443f1573c6c0786db45e7356af4f5c93fcef896bd6a2e1aed2cd6ec936a1c6e66d7217bfb88123629ad82f73e10a75e639b1c3a6c12de1788f3af3bb1ca234294f69ce072cdc528a3b4140dcd9cb24ff257bfa06c6659ad8cf739a954de23511501c47985e6ce79f2c4961d8f1e241b7ffb)
(pk 9 27 0x6c0f3267cde38b1b18d91f876e798c2589b7122775cb31bebc63578b8f64e57a2417f98a60a7174aec139bf477b55cfa2379c7ac0e1ab47780ead3a4e5e91725a50cfe9f7c95e07bf9a3bcaf07b2c54b324876633a4f44ef17259bcd59f5b91c9473199bd9247e264dc9ec1969ca51a83cdecbf48236a64b97104977acd66fcf31cbfcba091b1abce2423389984ed4271b2eb1668e7b08d8e7b1379f33d0377414636d359661d86ce106c5c1ef635b254d767f0240bb5ba2f0fcf656b9e5524ec9a214b8f59ced63596d1c4ade1df56a148ee203cc526f64998272f7fe32e3bc1b3fb62e2fa2ec1bcb15624fef6e539cd81945eda53b2f8fe1270a9859fa407f5f9238febab603dac739b1ac47e2bf624776f617a6f24c9b194776de03c7a3b3d2cbe4ed3f2ab248ef2a23bb5d02824c64d8ec6c0786c89d7ac9179663da25d66f5523d510ed36bbdd45d8760278ab466bd7935b54decb0ded24894a9c437367ffb)))
(br 168
(pk 6 21 0x37b41bf216b25c42ec6e59bdf178f464dfba4b3db56c72d66bdb997aa64cd94c729472891d204dfadc365b63)
(br 200
(pk 8 25 0x35eb90bea1e9388cb3af19ef992537c41f8f53217e7c12faeff57cd069b24966f8f8f38e92aff8c7b13884ed294794cafcded43ab249df2f145b25f138b95e24ed2517f095ec913e597ecb6d03dce4af9ea8bfd53190a0f6c47a4a232dfcfbe4db5cf4ed7be4a836c532a27f85f1dd825f326d5e2f25c1eda09cb625ec6c4e93d1b124c3ed22f99727e3f1877300ec645fb1e9763ced990ff03ffc07d79e789e93276bfee244a746d3f93fcaabd5111b84e1aa4e16b092719e907938f483c5c327e9f2e56cc3302ff985092a8742342d13cde85a4939b2ce2de13bce4823097f97914f2c6bbec4f2972edca7b0ba29939db2cdf7e01c5eaf5b2652c60cf2579acbb091774479630380393812f634e07fccaa79ec94ba50b694ab9)
(pk 8 27 0xc1c9d03cd6c95de27d51e824d5bbaa92cc0791e585a7a58ca63e353830e53a23da13b2e72547204b1f904e83f552f3449967baff5e6cd501ebba6cbb21db447966d05792cd3bcf8f2c68a5da7c9d1e9fd964911966531dd9127fa6def9e45cbc355a829fe3d0badcf5634a5def2d899d44b9f2d8895984f141225f4f86505fc245dabbb932ea3bc6a1fdf977afc462a9b64a5a26f848ebf1760f63197369f13a0fd510a97d293f39815d38cbbbba725b194f180cb37ea53ebb9e87becf54aff5e1660cabf0fc2cdff2f5db538c678fe3b2ef349e9766d4a4ef63225ef93ae9))))))
(br 157
(br 155
(pk 8 20 0x4b3913a141b239669b225f5b15b28c559592e6094b893e456f8caa438c3b25099254b7d48c9b7d896f14d4a2884a40f5b826ca395b26cddf84de490f48a77437e85068d89dfe5f8a48e5e158e6cbf66d0e7b6fc97d720e855692e4be32a38c7795bc98cbcc95f9a7522ff6be6635dc9dfa77279395fcd35284b717f77690a68bceecbf3497f5e429bba934467bab4ace447f4aee23f4e1b6396c4ebb1ce5e72fa890689cbb57832bdc8902a99b4735a2b0efdb5)
(pk 9 24 0x174143fb7cc39bf8a34e3943c398a87bc6557cc92b6677a7cfb07f3ff48af6456b076b74b1fee9115761dadc8a8334e7b4deb841ddc3f0b92d38d0f72da52246fdae1d92c94d6d26d1a49def25da131bd24cfd458866efcdbae3adcfec127dc2932666b3d9f6365b024078db7e6dfb41ddddde7da75148072a6d1b0f21d41b3bd7da33d5e8786d14553509e5ac708ec33c6cbdf2754caa95b06d3f72bea44c6836d3daef275429a945350bfcfb0276a6a2dd6f98d748adaa94c9aa15ff931af25c842078a98cb6e49f1c1a50b2489150edef93e15952c91a6ddefbd38e5bbf3d824367f02a38e57e7f9376e6a6a173992d17613b5772cc679c294b62a02be6730496c1b5dafc2a8e35c58c98fdce171591edc8b291d8eb733429216d0aa52ef627924aee33c956ea65fcdeb878c8b5eaed0eea792dadcf64ee8e27199798e5bdfe48d50e5fa45f4bbfdbf88e4592a45ce27258cf42b29fc1bb7176d892d131c1542439fd6ec65e15f967ec57713ad945e4bc290a4adefaee6c24a59b431279d227be77cd0c7521c2bd1de6bade7e15e329cff4da9625993e7fb08f6ebf7f6a5e8c38a4bbbf25a6c59a1125f5378e5b9dd92e4cf8d))
(br 166
(br 116
(br 106
(pk 5 18 0x2d394e9cacf41dd7b9fdc41df4ecb5ddef30d973a8373cc0dbb5e21d52bfe907)
(br 98
(pk 8 21 0x2bdf451977d39f9177ca0b4248e64a4892e5f7dee74aef79277f1659fc3b187a3269a5167f9cdef9dbecbf0934692edc2fa2d552c965bdc4bcfc148f328e583816a3824056db7d57b2c177d491a3fe7aa13fb4abd779e5f72c6983307b7983648497e7028e9fa4d99405cb41bdce1493ffd38095dc590710d7e798bb7d0ec36ee395c82506497b8e6bda973d6f30ed46e9d770bbca78a32171568753f7b8cf85778eed0634ddc8c2aa48eafd5)
(pk 9 33 0x1f5aaa1aee835dec73f8e60f3a4c932d27ca92df88754e3215196539fb84eb66e63f04561f248e7e2af085d32fb289bdc55afa1d398cb52861a327bab0e0a96ec0aa25b61afa61d3f3fd5a1d67724d4ac5b8bec76cd3e994e3196bddc43f4ef13efe56a37b192e73b1871a98e69a24ebfead32e7c55e2b29fd142fd398f0f336d80fbb8a20ffa5137de9f58ee75dd96e2f7459a669e56e4beffb8aef6b85cfe3491969c195d272a6a789e0a3970b8bd946ced5a6973dc454a653f2785c765c06a136db9d4e71ce350646e972a481432b87989d3ff4e2437658e9cac14919942307aef3da39e53f7c6a34caf4dee7bebdd65331cdf5c407998492e639f46c92fc27b3faeef73fedcf22861e71def2ea37d70952694d6486d78de37a8bdf2119a8dee4e91983950f846f4f10cd0d64aec56b26653f9caf4ffb25ca71c719f089f995a92e8eaa4c1cc73d8dd5)))
(br 123
(pk 8 28 0xfe5b1d3ca1d7fce495964235e92ecb944ac61dbc736b0954cc1c97d32b75077aa96758ef4a5cbb4456d4ba1229db25d470d6c3abcc54bd21a4f2eae2c98e6dca78533a87ecb217d0d3877c6997a4dd9cc2deb299bfc8bbdced5349b6df4aac72d86d7967bc938ee9ad2479afb6596298c70d85f2096a194a3b30e79e62df0ad923bcade62b3972679f49e979972aa1412361cae4dfd66a75a8aca35077a79271a99756371991caaf486cb6e541c06e5c97a2e506c5a69238e427856c8b6a6d8b2cd57616e68e577cfb8e214f8b98748f75f4e4bd11c6da92fee7bfe93760daed172892d63305)
(br 165
(pk 7 28 0x75f093a23394855ee75b55270bad2412276295bf092d06e52eef4a70487483869ac2d86f5c4bf096c95cac9825fe2b73dccba92e4a31777412492ab9d1c23bad9da5ecf6f5b211c6dece12d9781be12d8bb9bee0fc7fb90bd0ea8b6187bd2b41aee536ea0fe7ea3271165d74d6f739ade62715e49d66744bb0e5ee5b110b9a8de91cfb86cd7e4422e3905)
(br 179
(pk 8 30 0x31cde92469f94c248dfabbb89fc1a36cb2508cbecf19824491cc68e68a7d9d90f931e0c436c8fe42a9dec7fdcfb81a93342f273febd049f30ae25537b9c6ae89d32fbd65e8852575fe395d0da653fbdc4faa0d6a8a26b491b255d3d837ac4e330506d6c2359e4931b2c5e7f20ef7471e614a6e26ec53b78746a3439857b2aaf4667fa8a7c97051fff2fed985384a5c6c1b2b60dba27af38b55f43d284a685048ccf6bb5dc5e0dbac1f9a719a6f1739c45c9dffec6510e74079df33a422725e7673e583fd875b8dfd1a7df707fc6e5de92ab992449214dc77697ba8527fe45d5be2f71ec564a1b25db9485c435e90e95446272496cbc6631c362e885f34e7d57206e5828b6f22f3fd4485ce4ad57fe1)
(pk 8 30 0x398e715b5535d0503d1c2e248d934bb19aeaef2e26f3a86d78a7e5a239a88de1c0295db25dd070493437841a4e4fc8e3373c9537459cdc25da6abd2f8e23bd9ff7385dead482483fd08d655d5ef91376ae473d1d8e912c5ff7d39794dd77538e5e40a9bb847375a18a50a7b158ce64698a16cd9e7b2929bfc5326a489de5a1b87dc0be5bc5a4484fe3e9cc685f02b2e7c776830b82e4332967fa289e88ffa6e12ecf4713a4bc9797a237157955ef967dd5b)))))
(br 180
(pk 9 27 0x3c612a383f2f4d4b5df1cdfe1a75d84a5e052b03ccb26b51d88495b1c7109fe2a8d89a92276a79353d97b8bfe2388e5f961adb82843f0d7eb85bfcf5c964ae7996420792f92d225a192c94523f02ea8292dc8d757a0b71edcaa1d7a4d659b8b54968ad4477c9b97ae1493f088e5e6bdb22390d79a9fc2125568fd34de3fc5a533f9a8bcd72bb3cc6b63e67f9db69c68529ceed89b6dd6d525a22c76847b39af7249a893635e3d83cd8b1884ff3d978153ccb57a6fd1c5bc548ec96ab629a7f35511cc6ffa9b2f04846cbe6f28e6c922be4af01cfeb2bead8afe2192e647594b6d725963b121e69fcd5462d1ccc95ecdaa92f6ca2f56be3513d8740fe10ff3d0a9b6dcc77611eea5e876969245b9fe691fb1892d41eaec876ea5b7a577b543bba1cd96c656863f30fca31bddf5ee7421bd97cbc926312454b2aec5d966d76aad3db883b7d739a0b56caefc7cc762da157afd9621d57fceb30eff9760ec6e6cd5213bb116b6fa3bee72534b2c3b30ead14b8cdfb)
(pk 9 26 0x1c29e9a35d73fc872247b473de6e25c72d817edcd42eedcb685ff1afc621d891263363149b7fae9ec5ba1717fe69367c7ff2f10a787b477e277d74d6861b2c9711492977dfbf8b328a55def490e0a7d89697734759acd3fc8410df2c761b24d7590a58b76ab100b6ef3370ad34bc1de38af1766c890aecafb721fef96fc4afa30f58cfe10e85e4892c52263454d3fa51de4b5de1d966c7cbbf691ff694dc9e4e0ed8ea27f96c5537278f7cf58e8497fb36dbdf3d81e7aad2c5757725f21716862963bed926f4527cd84e5e2da6e2d392d2761c64db6d9620777375f2e637f7c37987e74fff0ec1fb18551245350783b55256239783f4f28e66fcc73629efb57a51282ea825cd6a7ff5c8b8e18e6d2e6be5996b30b40aaf26c1f7e7103c951436f624b2e14af12fcd2581e4a1b2d76a9ff6365b8bf9d62f26b544fd)))))
(br 168
(br 151
(br 182
(pk 8 33 0xd50b301d54eaa6c222f755ec7323048d7b326dd2349b2f4b81dbac973db298362d17bec1f0ea5c467c623bd358cc61f88340c2879a647496497d5e77670b5497c9d514b86eeed48e9984e19b035d2d4bb6a26357b9e892ef4f86c867f5b03672b6d54b9ecd6b7985f5e94712d49fd62077c25ef6d925eeaa5c1a36727a0b5aa8381b75d6a26b05354d59f2d8678d39394c97b0d116cc5e9e3d3b300e9e73354ff922b6962d4b898cfe74b78399ca370dc66b69b36a98127a5e918890f85b739e83f2e26f55ec9baf2f5bc6f3da0e759bfc9b105498d8fab9e76d2ed4bce4d922f1b16d1b32f8b24fede07cf4dae78cdc4729643185c3963a5fc33d4ad9973e1ec696c7baa6aa6c66a26f2db9e2185a2f794493e3d10ca65b6b8d3b9ec65105c7)
(br 166
(pk 9 29 0x1a56e4572536b8178e7b1a4153bc729d06f664c346e19a143f35aee516a341b32f56ef1922eb70590e58bb297394c299278bcde8a9b90cd49166e0b10daebbc37c97eb65de25d741b670ba2eca653c393bfdc1a4641ca63a437c206d0a12c95914d91b1bf24d6537b277824d24b31adcb61aafbf2ee1bb12e9ca36e105289146809ad6e4f57b906f269772d11a89ec1b0b06e4abcce4ea337b8339b9edf1af54d3f5b950c3f3594cce7b5c6a2337ba7f3bc6f7beccc9a77bedb3593b24be4c292e8ab12bccfd7e44fdc9446c966764b3a0bc2f3c7b0b9319e35dcd2b74ee5892d5e6ea6c727ae1732f660beabb2992f434fb1765e917a783ab3a5df8bcf03bc945eb31cc9b95b074b6c96a9d06c9f96dd6ad675cc927b17bdf6ea6bea93dcf2c8dfe497c93499d9957afdd913c3be35c977df73749fa896938c2d6ebb90e588d8cdebc1b3b9cfa94c9ba9371a531983e6b8a795915fcef6197277a88e85c51397bddeb7892bcc7d59f)
(br 206
(pk 9 25 0x19caa76d6cbdf24f60dba31c14e4433d7dfe1384986eed2355df1264919c211e39e8344b73ae1d99b3356c47a635c62a56e1a6c73be4c9b5c17d523719cd9f956874d467b4e795d452a8687497708d8b29df526a5c8b4677919f9f9da93b746bb107f3ad9af5f67b3999d3311ba6172b69c2d12e851b6f1c46ee52279c978ad893a0fe4992366e6b2fdee3d0d5b19d2eb8cd69baebc93b3fdd6bf5e8f50b25fc83b77dc3a7ddc2b8c46eceaa93398c4597cb75b941dbf0dc933a970d971b97dcd89e88dd3ee64dcb276c771208399fa49d9acf7c9af554bc8476600f2e67199cd6e6c235e9ef927b30e8a59639af7e9b9ea35f2387bf08f2cf6f73b73672658dcb9ef749b5b044b634121ffd59dbc79351a99700fe724c61a095120fea726b9cb62b72cc4302f12bd348759616cdc925512421f90a90588dfdd5a76c6a6dbc9bb38d5933f1bf663f8d468fe6667395b2f)
(br 178
(pk 7 20 0x1b2d735e6c2e4486bddb556c364da7489638680e17d441ace091ef36f61fe6c37df1eedccf61d5104f08d7cfa843324f5f7e9c343d7966c6d3f2f5a86667f765ebd9eec5f6bbc60deb3e9def85f729d28616ab664904bdd96cf605ebdf85ef76aa16732b55a41f)
(br 202
(pk 8 23 0xd98fb14c27f578b2d0b9cfd9227d4114c2af5fb6244cdc97d9ba4e2d88d359b11ccbad9d667da71c5d235bf0be41d927b0dbddbc379ec3641fdf02ea897d8f14f733afc891eb5514bbc6d521d3ea24c226ff70cb4fee37e326ff753279d4ce7bcf87a0719cbbba42c1a33af5b6c5c0b5fa0e5dec9b2784babd5f912da77d9adca64999aa038f571b66bd4287468037ede5fa0e5f859ee4b9cf250a5b72907ed99c3fb7b9c343f0b9074fb88db3a8f50b5eaea29eb7e2f8347a20e16710cf26fccfef85ea4fd42e9f38df99c2f93a039feeb7b9b1efb1c46052241f2982dd2d24d91a7cfe9fa1597d6cf3a9375ee12d9ea3658e11a5c0e4ddde4b80fdb12f925b02c0ea62d992474473ca1bcf592bf6382d0725da42cc6aef76d9ce1092f)
(pk 8 29 0x25b1d92ed977b24f6f8c6f3b6e6e524cf7c5939b4c82faf672ef37f10b93cbf8be41feb8d3b1caf24deecf63d33e483eb773b565c85383a299c1f5bb9daa7234e115a7324cf05cc91a676a9c969cdd45e0dc933b66726b5e9d165620de78e9f7c326e9299ed3ff29933bd5ba821b99cb674d7b9e04f26bba467f7d8e1a0ecda5e6f8c2263b50b25c2faf39c482f2beef7392dcf1a71bc0f11bda937c936d837df1eb541696897c94c8f58e1a170eb6605b9ece5b07eded5a206cddaa57ddf3e2993a25ce94dcd751df5ed23a515779adb333add3657a9b5daa112c5777be6c71c5f228cee905))))))
(br 123
(pk 9 24 0x2d95677885fc96db9c9ebff489af370b6369d1cf6ed264d28bbc948755e99f89d8a7a9bc9514f18acf64efeead61cce86c2856baf26feb3fe09674ad734d15ab71404dd9b8bd9b549378514da43a2b796a0d37908a6cf651e95d5b6b1aeeb15a505bd27b7906d7456f3449bce4273fb9cf7e2defdd6de5d37bc9af1109d7340e1586dc41d6f9b81a9478e69098db5eebf05ad8d46733e2cf8c7359abacb156a7f94c78a6ab49eb374d90b8cc8ff967d53f74e63594736b4c8149dbad0a33dc4eb4a9e5d1db6a4edf1cdc9bc4853672b3ab8da9457f2e919b485ee8bd66d853d8b63a39b6b383656215ab699cf7e4555f95b1689746a35e4e62a6ca6762a7663508d6e646a2df14c8cdaf1202d6c6de4e4859d739257bb4d27af5b521762433ea9a42d15908ce650f16e29ff35cd4dc72fab5466ceb9cb253a6a2a7d373485d3a14e66fcdb0a93)
(br 116
(br 157
(pk 8 25 0x5d6d4d9cf2ee90d943cf60e998e7bbea7acca7c9907a2823c9b70ef3bd2b26f93a71d2d5c5929b9b85f444fccce51fb243597de904f839b439f5cd214c25d1f867ce674ac5e2697aeb1ba613d07602428bea0ec099a349b82a4bfcf83934fee2c99b0ccf495b9d93543450483cd485d374cb89fcd4752f97ac93272664cd8246b74f6a610bdfc94caa1d3d9e6f76619bdce6e2499ef3e2b3dd0866092a98c469f6cc3bcaa2b65b937373fdc4679fc3ad9bd29724c123fcaf9bf938ad88522173fdd3d4bb371a2dcca593e5d17ccb66f51ff8922e23bee9d3bbd42f372662b9c2f3477a6cc9aef7658727f1df35ce4fbc96cfec60bd8cf63de9c0a2bfddd6e7db6e36dd11b95442fc91587515acef)
(br 167
(pk 6 24 0xeedbd5a06bca6f3fdb64a6e49aa5d6512c458e5b6b8acc657f5dc873a48c9a6f4d9d3749327c59cb8ac873f850deda91bc93017915a783424e9c933199934660a8a2199)
(br 197
(pk 8 25 0x159ae9846f0af5fdc043fa48cf241279376a66bb26ef89df9dfe11a5c667bb76092f33a2f2dccde67e61bb24a673eefc50df9d5d39af544b27f4ef5b813ae8ad47b8100e49aa778c90233c989e9d326617bb27fd63f002460f6a96de4aae79fe4ef27bdb1babd376b8d3dcd76f179870d45d98049b80cc21a2e8129e4937c6e64c35fe4bf93c9bd6e03f5d372f1ff9e97b41f9e4bd6eaf19b6259cc89e1fb539b0dc72849be4907048ac49ba53da64cfc531a393d325ec3a50b2434f60b169666d0febc6bb7bf80458cd35d89ae9b9666c6de599177c67b628899d275cf35cacde93)
(pk 9 33 0x929172bde718fd6e5be373572ce42d1649fda3c7344b022c877a1eff9ca4508dfaed9885eed52d8b9346ba16feb0ad767ed89b6292e1d3f94c964e3c94f85f05bac129de336b83ce77b05a678d5c7598d981ebbdff1f9fccea9de17d96095d73cb6d77483b4f86c962079c809af9659d793e024df2c605f9db36c5ca0a5787665978e62f2594c9d049240f57ed7fc33cb136e3aca731990eec8249d6abfeaf6bdb96ee4a713e84e5ae4e81e7ba9c7e7904b18560a176c473166e13be0e70b69d2d99b4976b3712d4c33c9354e99a10b794cc69a748ce6da4559de27da4fe6bae4dc54fdb1110248a2e930de10b7cddb35de3d059d207b4abdae9b1af373dbfec663f3a7ed89b4b6d5391781f149ba29edaef7c2272d8ddc7fc3ad981e74b493e51bed64a28bcb6f4a6db19b98c9d33aa778ec635989d49b2c863b392498cc7f235d2db5ce5e94d8d3c9ca780f99))))
(br 165
(pk 8 26 0x25dbb9ee9cb17fda96b93e57e499222d4a54c92f6ab53287b5ce908abdcef56a5d6ff36ac86d5a9f0e9ac9db52eded5e9fe67649ec0d39f54d82cb623ca1c88b520b6ab9ccf3acff2cb18c94d31bc9ca575b7954a6932da229f4210a7fdc909ffeae55976a7cbc1a2f1d7ea84e592932dc7f8d4dc5c3ff68765993ad48229ba1318436746c73499ffc90b89deb4ffb8f24b50b941644aeaee0bac94cb66698daae704869ecc910937b25888444126374e8761faee5913a360ecff74fa8368dc96ed4f81069355ee71edb6f7bef56a9a942d7268112b188934acd50f806df88bd9705)
(br 159
(pk 6 20 0x11dd0d99db3709129b319fe498bcf63d7bbca892f9790e2f9252cc7a33fd4b11c3eae529d260bf86bc498ce5fc42cc2f54f2f79b3195e7483288566075cf3d670924153e2569)
(pk 9 29 0x9b3e7a9fe7f9a9bb37fa9eae4225a751b99cc935f204431c98e35fc7fac81722008d11b8ba7f68f56bb4e79397fdb10be6308a446785c7a843540f792cbfed9887b5cf1b3f2dc0efdb90e376930c885c9afe729ef9d0f01eb2438933b26fead54d83bdc29f9edeeca60f9fe3de242fee349cf3ec49acfe17498053e9f8e725893fc97e13245cbcf56598ca705b626f0124a2b54b2727f0d41a9d3fa8ddba9a74f8ba04b1bbc1bcb338d0bedd4469ff4bfe356f2ef069ff5dfebe95798d5bcbbf1d46e7f4f90cc741c846b3b73b90aeb2c4949859ea672988d97d38231c269dcbe921fb9ee4eea84985b2c3f5b929ee69dba823ff14f0ad52ca77355fc97d3f770fe2b0594e11f54f8ccce72f61a8d5245e45e12ef5e8d08dfe852520fea4be7229f67e768de6397b9c11f208cdb546a368a45c6539d8f9601727fbd4b2d23dc671ec35242c6b7762776bff14fe4876897ce10ed11394d8beb873ddf56a9ea56cb1796d3667452537f5876e8ae9b75c35da7f3598cd29fce85a925326b39462b2cc90de4ca736a522fb92670f5b120a35dced892f9133e9a24a6e1a4dcbce49534441b8eeb579d2d4b12b702a2f1))))))
(br 180
(br 123
(br 196
(pk 7 23 0x6cd9f6c1f3942aae3e515d107dd6ce6b199bcb6049aa172675dd05abbe5a0dddec1c69aa6c8ce1de476eaaa7955e177b38daa96ea0efed86ab69a1f428d7ac4d5b33a999e653491446dcaba7a87dd797678a2366f7b289af911de6fcb3c5bed81d8b56ca383e7cd4db3791266a1)
(pk 9 34 0xe45db3cc1236b633cd76e62a412335b1cee3675441fba6db176475502895f1b5ca673ed812ce7b312333d825ac7b4fc7492025ade8b6553d87466737e4dc331d857906ce2b7b3261093335d34aed0a6ed45b3793383e490e7747407d6db346160e64d7ea24ef5b6f2eea8e62d8bbbad6ca7f1871aa994e675c6ed9ad891aa4934cfd64dd99fd9d376f78ce124def46a61d977ef238ab597936f3dead5ebfe664f9a8e97ef630762689ca0ca1cf8b39931b19fb2d3def0e350524bc836f7b10e7936240a493d93bc745bff9936a56b073d6fcba67556cde67e6a9e5a92a2eca35729edb37fc36f2330ec2ddc0b6e98ca7152eb2a83bc286dd554bb6cea143a76cccd2bd33cc66855deeda997689db0f836d676ecaf2d99bc5b67422ea3974cd0a5d59d8aa1dce976cf248b6ce0e96dac5df78cc9ed5249458742f28d7b601de8ed45ba2bd64c6c5b0b6d45ffe2143ad7ac4dda90bb6cedf8c3f91655b715fbcecc094ef47a8886caeb7fdbc8f517be71876a89dd99b6ca6bf367e5370a68ed43be0b6fce4d461cd4d66f36d9bb51b3dc2b65ea512614e11b2b))
(br 114
(br 134
(pk 7 19 0x17bea17716add1af457bc24993b5e9cee8c3e48c394dab3e64f1288e9c4cc53276c9356b187098f08de9538a3e96a81236b63d3c4b66abd37638b9cfb24fe2b4daf3214853c4bec93f5a51016496515c4fe4f8b)
(pk 9 24 0x3f8967f86a8e3a23d9e5d676ea4561c6a1dd6a0d17345524b35ae1d447b768663b64855d40241eba7624b5fd22d9030e38831d113a43611d5fe049d4fadd1443e927e46e32d1ff28685022aa2e4d8b3398764a8d3caa43a0efa220ed98f28aee718f29c56ed91ee39233125548ffed8d8ff1254dc28e0e89c3bcd75d111afff76c0a438cd479cf55d2110d46c947a78534f1ff1e1b51714a0a695ce0bba331589d5a5529223877fa4852768b2c40496f993c84e4a7519fc2b1d64a6a8b38057705823db25714f83b1e78723c329471ca76baa13f399fe2b0bb137aaf37a516a24639ad08c50cfee2a36ab9e0a18d89466679a70b94aa233b695aa461717be8eb611879d9e6076d3ef97a05964d02a8dd29c46724590d6c897ae51ad93cffad95b96c3b6db22cb6bb0e746ff89ce49bcf2d90836930973724c97be72044b5b2d76a0ed749e77996e3c3bb0d90fd74e56c9761432db3cd187d4c94f9a5165df99088f34e49a93890cbf48e79e6d5018f56a2c929a7211e337))
(br 105
(pk 9 44 0x27f7add5f3275c5ea4998711948f32ea4ae7564d6c4fa1b3cdda883b0a14d52b6403098d4c9be8626e5e5bd763714dd2f497a9264b397a0a8e4296ccf34b6451758be6a388eb616d1ce7db7a4216ea66ca14d632d5b3ef6798142d248cd92aa5d6f4f0918a65682924ce726375bd528938a6677b08cd6aaf2118ed91b24f68ede147844955d737928446c273989273f26f0b99c36333583c9b8733f79239bd37f503c0201ebc91ff7a64a51bc44471499c9d39ad8f2ff2a8d85d3c3ca16249d250b9675d967b0d84467538233f3b6b6e27fd9853230758fd3b8755a6a73c938751075bc8cc60f7c630f7a187c97b390ec7907b9d54421b8766fbbcc9d505a1d6aa381697a6e4f419870ea7eb29cc164272d70ed77b5544decea7d54a3b30c383d3f715e9b6c6f648b5c237aa9cdaa1d325eca3b327f3b13fdd42d3d85846765bef832b84e43acf3738d33e74955b338382daabbcbc119bb7107b5577bb6ce9eeee922b41e661183ab7b66bd1985a61caa7367672535bbf)
(br 213
(br 60
(pk 8 24 0x424f92439764ab65e951569ce6977d573a89449c6b0a4a2ab553c0255c778ab1e6a956d9ba2d94ddab751c472f5945c6c99a462ea389dacb64924f0b7c974246617e9f8b4cc33d71ef5d7c6e52c9bb16a388d4596717a401babd3768b2a88d1ca684426ab296d8bb5deb4aa5dbd11a8b3cdcc5daeef7b9d9e66eddb5e8d917462f45a47d7938ba5e86daa8ca7392a8b5e95111b3cca63313a51cc855e9e212f5aa3dc53e5eb60bee335a8c85f2f62753e5da6ab516eb17bc89c6b7b738b62f6abacf66b7fc8f37a6779e913d109d6cb542d7a5ca1b179bb60e73f656539ef4a70e7e53f7befc5b4fcccf4a510808e6369e0f)
(br 165
(pk 6 21 0x324090b8d934457eec9933e422abfd373799de924d374fb668f3594ddb11af6cf7bc9fdfad877d924e47db24ef4617f6ee60908a14f6d8acaa33fdd6278b1933f2f)
(pk 9 28 0x3881d63c1e475955e6c3742a7c937610f1dd6a28b518b2f66fc36bd326b4872db6f07547ab43617e4af50aaa7f9d664f249cc9b25a8230211c0a68eb718e58e356db4b1a45beebaa02c70b13ebd5b139ef121630ac4eb8e3baa8a2ce4437e855186c17b32ef2da505307788a4805ae53f59925e519bc461b47192f8735d54a776dfe0daed68360a6ccd98da8cd412bbc0fa235cce2f475b01fe435ff8f760fe2d56b9876cc12026ce8975e1c8556f906d6c5bc48163c23cd6a9354c6f2f326467b14fc98df89e55af8caac9b9544f66f0780f0919b66268245a5d40f016765529b2d895bbf731f1c293b01119bb5e8cdb35f91f926aa497a7fb50ecb51d7e2180bfe69ff4d6aeb93466856cd891382d92eca2c6a06771ec31ef57fd7786d920b6ccf4eba6934090eb745bb20f171a88e7308ee8242e852eebaa8d46c6753a3c537b1cf662ab5bc8b2661c5cd763be6a1b274b2a3658bc277d40947ff2cf1712c2c033e1985bdb11d2ad8095b118f87d9938bf027964962b724daaa31e6aeb89a07ad6523cb2163275ad70bacbff1773e5ff64941f3f)))
(br 165
(pk 7 21 0xeb3263cddaefa7c431675c2b666b128897fd90768c2aa6eaf3d99e6bcbfc4fc3b4207aee518157adb98175d08b3cc1e9f845b337a6e8bf4855e1490bbe5f2d02d359c1213b8fed91ef64d26f0844924613dbfc7ff902b98db545e27)
(br 195
(br 151
(pk 7 17 0x6ab242c4bf48164a05eceef4ef16f122572bbb25a62593f51f325bb325e2252e9283a078a778dfcec905999ce19ea9aace1b579928a6f6dd42f33ecce6f30a354855535c6c85bd5c4596b8f3bddab412ed8123667f49ec242d69876a962d9cef35e88ce04c99872168b55b33cb99ab93718ffa57a4b6b65a7acef64fac3336695bc1b10f0a51c99f07992c99ccb6ff)
(pk 9 24 0x2dd11b121b64f6d74469a6a8a5cce7fa81de945bdd41d051ccb6f7aa8b76c8e6f52f3def68e5699ccc9f93bc8aaff9fcd53464f59c56c464af786cd4edd13d8952c1b0eb751ce44ef2de0b6960ee7dab94a6090b6e7750a25e48b6e772bfe4ab2b9f71896ed86cb68ae7a89285ae5556860e86dec4ef2713329f8417625c24a3fe6111adc23e272e91a41e513545d89710bd47d4553fc040393739baf08766adce139ee84e92dd836f67099bc8932c5aa24a590bd6e27a998083cf56fd71244ea37902e9204b6332571d9849ea9aa5e168e76f4fc17355e57dd3b3ea748ffe4c1ea302dcef5376a3f251d982fe29fb84e6e5790599975c4243371119cd6cdd574e292c96aaca092985c73b8caa39cfd9d875c3cf01e17713a48bbbd350614fab5cff6a8102dba33050ff1d37a8db303d3bc66c4aca097bbf))
(br 177
(pk 8 24 0x367141c7b2c41faa9c6b7a5a85529eef5b23fdf1eb1fc21cd6d718bc61c12d51c47c90b6e7477f16c5b6a857179648ceb46a35adf64c97138adbcdf853c908ea69f81596e5ba09511559c36f26486decbf5b21766339a5d35e6a162c33fccff5c6d98276bfcc93cb2e815a18769c6bbc9d58e1b6b9ff062499d2c78fb2715ddfc475b3b317aa2153bc5e5ff4fc96695bb1db3649260b2146c9df9639f8ea90f1e356a96efce2d5d70cfb264c58bf6afe0f)
(pk 9 28 0x2589347f50ec125394d454d9796ddeb65a7223dd1189334cea2ea24a58290af6f2326bd3929d2ca655e111d9e65d92bd25337e382d385f1b8aca090e954dd9185719769fdd37bcb45e235b06f66014fd3e0f3d21871b2b6e27a712836cd35163b6d51c2235492153fd60db78ffd0c6ebc207b6744249763646103d9365b127285ce8d7fe14ed43b249db42bacb42859b30bbbbd6d0a06e2e6e6f03d9d24a1c79079bcd9ad97eb971846b6c73942af5b371a30de2d0439acd076b62d088cb43a675baf22d91bb64d3a4469264bd88e232ec660a3502b2492f2a62decc5e7116c0508a4d4927b6483c72dd04a38d9614302b9d5db3d94c5e4908dde1fcd9688cf6531252d04bc802b071d9a6eb6ddf99e65b01bc704ad8b4ce49010a53e6910e97a328bc16c90166beab736134b8897d1953e339b8b64ff15312e59ea7a4465ecf8d927eb4aa63cdd6e693d20401f4f113ed7ac2af5e498e43b79973bc1e64870cc2967d6f7184e34eaec96a8808efb910e74b5c16b8c946a5ec935d625dfff62614d701710eaf4463333a0d7194c539fa14d7b38f))))))))
(br 188
(br 100
(br 134
(pk 7 22 0x17e991486d7a2a485496489284d74b1a5bc3fed37ee2d7e70e161d9209bf17b8392eda70b6e9aece1a724fb9aea2c956bd9ace2bfcec4a2918dafcee273b490a6a6b37b66a2338a0ff242f738f39ccee25ea8b4529c941fdd21349acbbd889fb8533ea5d592733ac5f27664c5aca2b5fa78998f709a495ced9be3376b28ac7b709a5162b4927)
(pk 9 28 0xb784927ded3a3c3f3788e5fd496d738a5f05debfb1777f2e3d848d6924b3ec5a03344be250edf6495f80aca3db7c573ba7383bd29e1eca664bbc4f1524bcef742a7e21a45ff625167fa64871fcb9087fa7cd1be28de4f9de26c2ae9071135ec408fd492850dcb90a1de4b848decec902df573a581294978f6925c6f04a65cdee673d92f5a08c2af497bf6773b193974ca14ff1524a02429e335719acba30cc853f4caf46f4942932f625d25e9a234d18f69e38b0ea34fc9ece215457f2f9deccbf3fe8bead7159cc7b997092f35461365dede915bde674abcce9e42bd2f3d42163f6692ad5d7093946991c3eb97ff64f33cc2d0a73ad8bec051ee64789e92f628cca567deccfb27bb3146ce3cd545aebf15b785fb9824e957dd15b666f29c1b246f4bdd455a51a4b250a0fe3c4285454f13d1e361cd8757866118b659bf5c8f675ee5c8b34a3d96fb712649d9c04df93dae42e2f7d7a5f37))
(br 200
(br 60
(pk 8 23 0xedc1c5659e69c98476eb48b3b2e72cd13ca3f61f518bc1cd6cd385a3323046bd47ad939f62727fa44b8dbd81696ef51ee7a15c58976516f49cdac27399ed7193f7bce0e5d9d2b6125f9d98ae21b47aef6a44f920b41b8f692649a6902c492fce08c44d69fa689c5ed724d0a1e69226b52bbebc1f279ec9a85968545a8dc44fc9249a52f817f244e73458ace9d8c4e816b861efd921b27a6a13126976516a327c8944af5b099b92e515ead9ca660b4acf6ce9ace74928978664e0f)
(pk 9 34 0xbc2f974f07c49029767873583f8f28865b927f9acd4286ffbcb44978723f2c3b3ae2c94663587f94a3ef048bde9154e49fe8539bd2a34cb5c922cc5b89ac1f15bd89222c79ac94f5995a76485f14b2cd99097a2dae9b93c56f483e4e3392496d9e242725cd62b5ba48bda404b983e8391837bad9d14fca29d87970ac5a75cd2747b2f4fc27fca6949c9154cbaec8d9da9b209bf2cf46112eb3c8d6c0eefeef1bcb643f64fc841e338460cf9dd17593a9f87454a4850de919c1e111992d9e3d5bdaf45cf71458a5930ebfe053951ea2ce4acb0894e5ba3f26cf4ca8c59f929e2de3d46d727b97cb4f79986e5c5e72ad80f0da0e0905ac9a38c9e23649bde0e4782894ac1d4271d7273c393f4cbec0f19824577ec1c59e4b27e4b66d77d99d2b02a53f7499b28a995c67b276922b65929180ba2e2c9bf326bc97169cabb1ede1c455f967241464b7999158c6f51f48d2222787c6ad65151abcd166f7d93c9d98ca3e93768568ef0b51c67872eecd6c97b3fcc1d2e111b289edca34c7bed5e7a46cc61135fbc24e4bd26f5def78cd071fe37926ff3b08cc932525c5ec225e0d9bc247307d7782cc6cf3178242d6c56e65))
(br 190
(pk 8 28 0x488155e4ecbb5efd3f418acf6d0ca328bcb27f1081164a41f1d902975d8769117aefbb2c371f9173726e2f9cd9d768607716d0d3f7ce282ff0806612f5743b33bfc8a35ac4161da5f1febf419cc3f158bdae4202529e22c8e3cedcf35804442f49759ea0a9fb143cc1485eb645c53791724d8889548afac1f82a7b5243a50eb8aaf248acf77f893d442ff4b2ff2c1a72fd768497896e424590e744287092432d8a96a4b10fcfed730f062178db17fce1b288bf74fc950ae53f90e9bb99648b2965a1e614e24f76b31242d4ba734c2c99bc5659e3f625a2cbb12813c66acb71a3)
(pk 9 25 0x593d68c4fd090e5d9a9a49210cc24fc09fd96e374c92b3ddf9924e13979aa4b12c0bffce015f9fc0332ce89d37079ea0221b8a8947563c3347b254e014a6a853ff2c9092a8fd84e6a90b0eff8a5cf09c45220ec09925e01e70e99f84a1e67a8452a7847f3f4e253fd65227f45a671225c6f037ecb7fc93488d726eb4e72dfbd20fa16593a24cca498d79bafca32886879976cb3494f327b3bb0065e29c79c9be2445dfad93c4f6cd2885eff084b8125b4b625fcca64822853ce167520dec997f579a1c510d4778fe69030822f9a513d6fd4f5014c8ceb6096cd378f059f7c9e0faead384fbd515b5529bb5c9c12c0a139b2464b77c4122948a7793a7f6586fbfa347b126ba54525d17ff2614f4b41f45179a43f6a59612d098f23e8b431491677b1241886cb8b1bb5d9f3ff89e8a17c529d712fdfc4e9874bea2db8bd50a8f4984ccef8b6b8dfc5895d12762c913992d2290b77f141f1af3296458dfae9e458f9b9a723))))
(br 196
(br 100
(pk 9 29 0x10ec49eaf0657a43b383b07197ea25d85cec968f2ffb63fd465b653bb6ce6c524de6766777e62537635af79725cf8ee929072fc5a6ecba8d425e93629237acbdf5c28dcd0a7f975ced446c41d0aecb25462a55af651de8bb7e4d425d412f720e67251aa899c6c973390d68d4de9a5335a499d47c2936f5a42fda82d048db2d47ea27aef255694cd3346f4be1a6fd244f7b20f328c7325ee6a4b19bd26ed45f1a8fd4674be42bd9f65489f5a6f9720eb8d7b6c866ce92f45344f6f4fc9da2cd7cb211a6fcf5a3d98675d99384fd894ec92588dc8762466f4a88cea5f4c9c1efca2bf6f13dec4fb646a4e27978e74291a317f2f149939bdd34c61d92e736ab715b6224a133a1436d22fe5de94cab65b10d9ed33963573a17ec0229c57dc7cdc6a25f51158ccb3ced71ae5a299dfb9ec56c7ec41764de91fb323d154e1cdacc8ad09027dc6c0dc785335cbe3ce6494fa2ac8b16badce5a4ea9ad516cb8510b156ef56ba2d4456f7cdec992d7ecb39a67ac17eb8cd44399bddb7ba2e777eba694227ec98f35acad9af4cea26f15a2d96424e0f)
(br 70
(pk 9 29 0x4d16fbed983e994365838c92079a70299ddb10892c3a3c9c6ac9e7509ed900fc71a770700ff57b1af3478ffe9947b07992caa409bb57ec4babf5deec99c0f3dbae2cf56aa655524de6bbd5e8a91011989f768c7fa3cd529346eefcb6550d93c6276b834e9a8b011707b624ab26b88ec39ac665b33815db26e8a6b7b05335247b9913975b14de3f127b9aa5430233339acbb4de681eed89c61c6c8952cf9d52d23d4aa72dfe49d263d79933707c734782b5c07eefb90aedb3becba4e5d1345f241e47998cfb31875ebdc3364d525630ef75b359755e5503cbd8f29d657d924bb0a4a6b0291e4e5b6a5f81e5d557a40a5f97bac4e5b199adaefb6ed3acb31264b49efcb8d37ad722f3ccc9bbc947b6b3241e348776bbcdc1f6a81546bbc0f25ba3481ebace27a3d3735939f6626fd3f13adcf85e6aa45349ef541e4a297f743342939eb37313b11741ed62aa51550bac42b69309d2e07a15db09d6cf66b09)
(br 108
(pk 4 10 0xc7278cfb35de9bb540f2d9edee49)
(br 174
(pk 6 16 0xe51bd75f9db9f7cdd96b07183aefbe51b6472e79fb93ebfcb177de2c97e753df696c407fdf0ef3dc1de0f)
(br 190
(pk 8 20 0x1af397553653f3af951c7f602d57be0785214ec5ca8fee277294187e69c0dd52f60b9ce1df927b94f0a6c5af969bdeac93bcc92693ee2e28f63ad9f9fb276d80b461ed9db945e0ffb92814edb24a7975926b2d9169e6a69253dc1e671a68d2f8e5f2d03ecf33b05b2e492ddf825f3dcee2e2fc5fb26ba2d3e1fa4564d7c49281425598a248de6739937ed2624539302eb26aa712bdf22eefd88f5f7c43729bc5eeb5f9647b4a9e7a9ee8e650f6c9f2d265477dafc920da8ecfc7)
(pk 8 25 0x7a8d91a4f71a40b5d5ec48d98f0159b2327c1ddb3799cd753a5f3d92e5b048d6f66776e38d3e0e6366f995140ba4d3745c912e7cc981ebd33aecc8edccad46ad720ee755e99c3bc8f513599c15254645863994365b1f55e8769f92cedb31785af49bcd4a72d92a8d96c12471cfdb6ea2f0b59e6092ce4d678b29235f7c6b4641c0f037e93da89890babd8c8f07b6641c1b5b358cc0aad25c36078bc12338501f9203c0d83ce99dd6c92fabdd91b2d1ee719a893b1658a93580f73d921f2dd9e27d1ccb8e069d465ccead9e765392a655de056c49319d6c8eb3d7a07907325efcb4029a928d2cec6d83fd8c7490496d2ef76767b34867995ddcd5966907b51b78ad6ec7bbb95e5a9f9ca9d97238253e5b67732df897c69de5bf3))))))
(br 176
(br 40
(pk 7 23 0x471b5d2ea4ed54bd2553761727c66bbd16b93d1e6758e2bbf00ed6ccd092453737df292ea3679affb2d1460ae703cb6424933be647271a9f3a8d30663aeeceb4aa93dece9de2a414ceaf98cf065df1bbd23491d4cbb87c432103ed9144febf00b749ee0e28fdfdb2dc6c051bcdf328e719a784b60799c8506061067758ebbad94be2f31c0f6f)
(br 124
(pk 7 20 0x11cb2da3694fb1c577ef483e3fbfff64bec4e719f1e89ce61ce7a29f35b5289937ecebd8bbd19471e64ffb3bae0c3f1e74fc79469e35675928f7a4c9a22e14efd1e6aa30625aeed747b3aeb11efc9f64d10acccce1de75a3cbbd103bd2d3ea328d3db327)
(br 30
(pk 7 31 0x1388f19ddd448610f5fddcf013df9cd22f5185f21e12f54e09fdc36d8b8a2cd2d751909dd8437a5b3398cd2e53a5843ed99b276daa91c3ee15de9cd2e53497d85b21b3aa37cd5e8317ad9249a6fc4f6f086e14719b22ea92ce72b886f334a2c1f519099c5e02e79a3948603d356c1941f6c4ceedce325)
(br 116
(pk 8 21 0xff4dc21f6f242eb2a8a0d5ecb1993ff78de97a329cca51b48d2e27365bfe534d6495977b2ca6d47b146f6cb6f199ab945b793ee42355129b1b907217bb2537cb410cf7f1ba9b75511eebdd96b9d453e514d24668e39cfe424bfcab611da9ef73accb74974d0a99dee26939c7ecea125d4ca37357add977433c6e2d9dd9efad92b18dc70fceb2f771ceeb48aa94fca6e7a8d92871cf50273833e55b4f83ce715bd9c4a3c92fe1)
(pk 9 36 0x5113eee7f5de3263c9eba33ecd4c2f8a6d270e5abd46059f9a0dc2af4f1dd90e6371f517570977f7719943ccc75ddb6c2770b4a8c861a63d2f9c2596587e293fcd66b772bef592e76cd4477647e38c96a5cf24f853cce4e6497a4506f073f8b8c90cd9c9d47b613b9e2c2482e424f73d6521e774de3373fbea2af33b66438db643276ba5aa935d4e4dcb2424993fec0b893e53766fe9d451c51a7cd0bb1efb5111b9ace63325f23096c1df781e552675c56b2ddc07a3ab4bb5ee781b3caaf5324893066f9944f21596c6ed89ad65534a0e121b6269f75173a691d3286cdfef94efb1dd80b5c958e2f76ccfe5a1f7d393fdf9c63fc361db5df64b09cd61b677d5167073fb620dcc9f6270b92c53963a717e213ed38a69979e4d6c436446529de5a4f9c605cd62721a652f8434a3ff09bc04bd5dc874d2ab66336b9bc97d325e0db24de6720f46e77b)))))
(br 184
(br 100
(pk 8 30 0x7134faa69349e6f5eaeeb9897176da90ba2c6f351bca42ee7f55efd821a17a832a653dc5a231794c124bce3796af5937e39da59db621b429edaef497e9e64d7771ea33390a8eccd737b257786d46690ed7aba096cca6f54a6cc998f2703bbf1a6e89c36d8a8d349d0bb535b22753e449bf65fc518df68b89076a72fe64fb21c70865da65676539c1c194f6d889c21a7fa84bef704dfdde4b26bed0a233839edb15de27e25de8a698f06d33af37ec8b97b66985346bea0baea4393b38394eb737bacc61b6c589489fd3745b88e1198bb8b662333a6164c873f9bdb129dd7ae3dc176b676d8c793d171544971521737647b7b66bd358cc3f23f3b139fc561be7384137e0bafcd6b71269a2b13f3b48d2cecbf35e15d6c44e2f420f)
(br 200
(pk 8 29 0x1370be0b69b81fef9c616be33fd464fb36ab6554dc0f76544fe539bc2f9cd46126cc0c21bb47ad9bd3703ca727b25db519fe734be9a6ce6507b4bea3378afde9c68375bd51683d73fc2d16dacde4f7151b24a6468e329ce7e5a13d1fef9732685f61fdf32d999a8237b6f4584317fa9fe15b98f59737de8234615a98079784737c93c3a0c83887b2d3884df821dddce83519092fa6b397e673188d1c2194c97c328d77b25f23bec3b2783290b838223612f82df7cb8a9366a6717ab839eb4651833589c144f2cbecde1b4d3551a0c873b)
(pk 8 30 0x1a40bf14111724d75324312f7e3b3fe0a479cc479915b5e6e3a50929ce7dc57a9cc3f5193a292c9ecbf452125f172ff12b7017e75d897eeaddc2d4b625fc55de85149ce0aa3e2d735d3c7aa2b5c149e1b4e32d9bd297e473d97cd1281ec9939c1c2751a9adcfe9de1125a1fb120309bc8a17e27105ca20f27d735d4e8b594c25185f520d65d8ba7495f325a113fffc2c91b364531156f8638c7bb863caa2b3994e1b33a5d2628c86e33702e4df8a8c867f37b66d88df32b838b21fadc0f6935e68a669fb09ed79b85c95f614d28bcce6f3c735a926efbbbce11dbd9d63265c4ed49bc793d460a25749c417b4fbbb626dd26999bc598b4fe5c4f4dc2414f0a6a89bd6c1fb8d1856ba3b0dfc5ee7f7094c5ef67b8a647937f77)))
(br 192
(br 116
(br 82
(pk 5 14 0xe71981e9941a2b1b897bad9de89716fba8def395248e1d51)
(br 98
(pk 8 27 0x7bf375ddc5a945a6404fe17675149b94dc405d7472e5e9eaad62516053fb885fdf67571db29f80448b0f3739a0d3f5526ff673884a66edef4fdee17975c69ba0ce70ca73829ce3b3862cd00b37b288af797714fc97a3f24df249ba393701568a397f2051c2853f0ba284506f7cd331cf2e054185a8ae514c4be9da7ee625f4da239d65cad3982ce3157249ba90151c97f3e5a0285a23d1a885d068b32885ce7382a8d3732ccc22491d1ee84e96f)
(pk 9 26 0xfd359db3a11494dc4ba3b66ad0eb257a63b998dee9a420ec0f4ca2f03f4ba1493de719465d8652310fd9efbec5e35711fb69c1fddc4b86517d93cede5bf0870747530dde4ad90e845965d9efa99755eab79d9642b292f874de9a234b9e1cf7d8dc32a3b3b3df4d61c168a2472e3b0088e7e11d45c1d342191fbc1ae765c53c208d085caa1d6761db85373df97f709217df69dce0e630baf5ff659fcd79eee0a73ad9cc958de3252689d2cedc422cb2ed653996ec49c1f75796cb83bdc4e1c94a1a7ef70779d837d14bf5489334adb65090727e6a2d02d735327ff186f2b7db69d9db2d6ca2a7e73bd0ad446ea9953f494bfbecc6a019729b674605f254642977b97f9109fc97ce0ecb00efdfb62d56b1dcea32d7c6e26383c469a30e6f7c611010bfbe03c50cf75b26f638debbf7cb85728679219f8df46c920e6612fcf35453f41964e6e54ca8c4d6b376cce7334505)))
(pk 9 23 0x13f1b33791c7b846bf61435d3ecbb1e23398ae6e0b529efa308de5bc7bec36176ccc988d08ec01849297ef4fb158cce617254b916866fd9761fa7dc5228b5dcc62ee685d464893497a3f67fe3fdc49499d3e38de994b23de497b30bb73d7724fb9ff8f4ca2c96a39b86f8f792397975290c05fe725f8f10d3214bff14fe15285960f3881f1d07f370129bad39370cab6514f223319ad457aad2c53724c63a9a57fdce020f8f01e03dff45489fc9485ef5b22f230d41e422f25f260e094be19d06bb9629baf515e40596f78fd991ede4e1fcd5924653339ac36d0d0b351c5ecb9accff66ecc951a295beaaa4661b1399e8835e7450da3bec4e6731cdc9a325a86c9d37627319266e1df73240b4ac8c0fa586cd6339948ab7517fda91483e277bdd26e4dfec3a7f7ba76429aaee5311992964bdd11c6cecb5935649f9f8523a4dcace627551ac36bd1999da97ba6e61d4e2763ca3b305))
(pk 8 21 0x6a5ae9ba7b62991d3c633593f8179c6f2974b05c5f18e2a0c4f6f5184fce6b93d92aa27a1f51afc52f8d79bbdef535d71938089ebb5de1b8b1ba89d467490b3b4908de496a71272645aef664dc28e65976f7bc8385a99199a976171ecac97f2708f3ea69cd56519875ef6492fb888d08ebf57655a1d398868b649e5bc2e8311ba41684df97ee70fc2e21897fde25f2f05d083f3451b9d32170ec2f92fb6260ec93a4865c0ca6746de910fc8248389c1fcb35c6ff20fa6a5))))))))))))))
(br 152
(br 136
(br 113
(pk 9 31 0x157149d4d2c98c35164b76dcf5314e3d65717b97538939bc7bb78ccb3c32df5e80e0b7bc8b6b876ac6255a78f4e639c773c17e3c23b7993a7f3de6a9c4f4db8c1937c9e8f37648a17a6228cf289e4e4d378de4603966cb57109bc0cbc4dab864274f05b9f9d14c0744e227997c64bc2f8a2781a687302c0c32e28f31b69f4d4d44de1af639b4dac457b2cc3ba459672426f43c87276633f8cc96e227eb8c7c8df4d9ea4492a6a0c5e31389e82f4c65f2f723529e8a3269bb7ef2c40627c31cd8627bf0646f61d5bdef748875cf412582f619ef4d14a6afa2d466f9cddb5957a6f4f1a69e6f512723c7661abd6557c9e0655b2d05e496a3ae39a8ab89e191a1c956699cd567f1eb1e6519aca621acb2f4131f11e4ae190d8a826ea9ee2ceb59c6fc24732b)
(br 99
(br 204
(pk 7 18 0xd70aa13dd473e2fdbf9213848c4ae12cf818df27c78866834cbe0d27e22a42c92ac64a70195cbc430443c4ba97a7c8f821a178caeafd9d82cbfc307503956730d5d14e32bf6395cc4f70d270bf4c0c91bdc65a574125c99b)
(pk 9 30 0xc7224c6197911876ba4a7bb255b362a4b39e2f5d25730c608d2348f45ffc9e5d21388124e5e8338cbaf28e453491d3ba892cd64f6f9c537462ef1215109cbf5c3dd097adc16ffabd15743b25319ac8adf4da8a8c422fd741d335cd782e7b0c2a84c6b29fc2f0becaec8f74617e4c234df285e84bad3e78a7cf307517e49bad6f13c91ccf34251dd17e685c7757fc4579b26d0ab494c639c3797febcc2c9fc7fd356a8d5e9a4bf5415799cdcf278185398c12ad3995e6b92f6131e7736d913c48b9a4ea31a5bac165793e3ceb4da325135369e98546096b92c12dffe031f8271fd77887e472797a689794c682bf5194e23a110f9152ad1e72f15d4587ea3159b00b66c752f73a955db72a082dcf513d91d7e491579c938b7c30e6e2afc0c2f2bcc275c189c80c5395f5632b3cbcc60b2557d7a8201f3cae65f42f49bea3515d265e5024f62fcf3269fc6263415792d46d7074be6c8a1785fe2ed98d04ae7bf3c066fa8d47274f52152b4bc7f0331bfe192b4f8ed9789336c356b2c34f624939377e038cb431f20c7d2944bca75875eee5ba23c9d74ba9269d5863ee5384e3fe3819a6e6471579091165574aeef))
(br 100
(pk 0 0 0x0)
(br 85
(br 204
(pk 8 27 0xcec793a0a79a462d886b2d5f5f84e73a316668bca2d456410fa6c6ad35381195a9c341f1392d091e09c30adfc2b26c679d259beba2781c822e2a59179ed5c2b39a0d0f3957d56bb92b0c349e6b0b8c91e4b279fec30d43eb482172c9fcbfce8bc840678c33922c87382af20ee15b3355a6ada71fc9cb32ecdf63bd1e426a70cc9539861204cc975ef882b6f977cbce6031652aca0d39e294a9e2cac91a7f190f7ef3faee2f7fd96034e34deb9045f06834bdae03412a39b48b6d0664f9be3ad20f19f)
(pk 9 42 0x625d9a5d825d722b4f1af9e59b2ce7b985f2cb5d5e1719ee155ad96a4bad6d36d394e39d6cd3507cbb63bc73865d7b729864fc4d7139ca1e4b6a5862b2f0739b05a907c4e0b3d9aa8d1863db20cc9ae57faa64160fb2c20f35ca1e6913c69eb864b2ce0c8f2bf0c35be05fd47636272878a43b863a64de7a8c560f8e60a7b2d5f354a4d4d8764ad8a0c34aec6618ad7e2773d92062e9ac6792d569e4ac91661e05d3d3a2598434aea315bac4fd7594d4066321ffe33b7532bf512745434478addd720d59be2781b9466ffb0c4f07d864eb59a98d92ff39e1726e6aef0ae092c067113a79fe4cac5464cffc34e3ae842aa3149a82c96af93c56a24a58bfe82320852b994d252cbdce546e5f50ada864192f3d9ac1227066eb24c64e85d868f0d2b974d42d07c4e990de2fe9f))
(pk 6 20 0x83a612f6434aebbb659fcf6553f353dd8b5eed3729ec570d569795f8639afcf7d6765af88ff65058a34f7f8a6e24fd7ba3581817a9cffae56716ba1)))))
(br 154
(br 134
(br 151
(pk 8 32 0x1c42e392ccd23d709ed3ef49b62ca3831af3da7ee8ab2c89252c4160a84e75f976d66b459539ac2c93b972cade205bdbde79098a319c7c82ce4b1154db386210d643aba274fabc59e50b9c8f5c592fe05cc6eb57989cbfea24b346ff1f22f55a6cdecec67be60c6bc9ce909f52578c48657fa43b43caf8338f6c95ca0ed62d895f3e18cd05dec1fffc57ac8a695d98a649ea7914d20638fa427832a9e9588f51412aa4ebc921d960b3f9a85c670372a8c10ceaf35853f2f5339ecd6a765b962bfe14fe592fe0c6291caa9a093490d54bd2b7179c8953c063d41c7)
(pk 8 30 0x1223134aadbd65be5304f10c53c69ceb13e431ffbd25527e893e9506e57d0c46d8af4f4d72faa221bff74b71733829e304ba7a217ec2c9f7f31ca91c0b4db8955772794e2a59239be7d95f04b8b78d8b7cb270e1dcde56989ba91ae8aad96a35048adc635a3e466e58a196a74caba164be917d676ff8db7bd6e2de1575ca2b359bc6da44c67110e69c5cbde677ffad44e39217153f80c8ef6074d682036a36c9eb73fb95449c1898c2edf14ff7164508ebcd43aa26948bfeb74f9140cfef78467b4182cdfc902d4e2cf94071ed1ccbee47b9a091c94d9c7bc7113db7d152f))
(br 162
(pk 9 33 0x6a9b1ff353492f8ebfb4275b9f2d9875cadf26d1c2f8b2b7dec6757fd224e976530fc856e8b4a835527db895e394b1efa217dc545dd1d6f64b4f437f88c805e2927cb5af810defae686b1e6fbf8fa490b5a825c27244bdeaa432c0ed4adc3b9a7ca7c8afb597ac12796f3f98e8ef9b7c7a57c6403c587476278194438f2394c7a6aaa7da3c431e9c864fe1d0ba2cabafd11cc2e9fb8497c92eb48874324f01c8e6f7d3490b24892f13d92cb253193a915175bfe1f89e6305c7bc63cb14f9fc4f8a1795938a6e109ee5beff3ad0f3489632bec42521dba71df43c63f5cf9353a7129d8e43ea46360e589e4531e217d95232e6ddd97cb71f8845cff01d9ecd1ff8c58645a7fa45bd58e171d2cc0f43f8f15bc8a945967db85c32bbc44e589febcaf2114e2fc51fc2a4ff1e357fb2d161f909f506af7a8a9e34f9fd3bd1e8b1485e2ffc75dba3c2efa91bd931ed98649ae60941d7a450f0ef1108ed3e7f843f714af59bfe9e793847e29c13f6e5649cc7afa45172affe717aa2cd0d8c9a84b127be876f8dff33ce23a39bfb9e0b5f43b3f5fbf)
(br 113
(br 174
(pk 6 19 0x33e980df5cf2c504e6a72a8862f151e85c79bf10f155f10d3617637338abe683c48b6a4549cb49d42e1d1510d357e9e722751)
(pk 9 34 0x156734288cc67f5b2277b4e43aca1d2ccde331585a17b3bc89cd29be21cd2813349dbecf19669126f10c90e33cc67f34956241cd3c9ae9cffc424c65990e695dcfb78e770624fe3b10631f9606bd3172519eab274621243b523ffd31a4432cb6240982fb34b90bd1efa5983a2edf229c8979c7b523182ab3186596c4a45620f2535e9a5fd966fc5418f5f61d3984b62face9776f1fc7a69f78125e17cd883af4f0cce6faab7bb159befc414f1cd29fcd2542ef174d5e9b890a8124ebcf19123ce2faaf7dbc8a9d325625ce389e20f88be285ce4c77f0cc58338aab7935a6ebe23c4c31e312cd5e297f0ef1d56fb31d8d9d4196203256242c7c9bc666b2a886793ec6258aad066b3cb39a5ef6f85f76c4be0bd30ee6f2a8bcf243c73ed1e0317a24af98fefbf8a3e7c49d34bc9c6fc064ac4cd0bc83bf0ed0f05b3a8ac49280cdf1707fc721cced48a556e7bebc8773101bec2e5882e4434e2aa91ea0c129dc54b2d22ceabf8ef2bf82190a4d31edac7bab39a68acdef24ebc4549629e699e905bc98e3c9460edf348fe1731274178b32fed5f72a700612faaf86456ab790ba6d1))
(br 99
(br 171
(pk 8 17 0x122b2d6084aed3bcd6794f7fcbf421381832543135d7c6717cb8d17f61af9b233d9d43c9d993676be2ccbcc6efec6ee2c87dea9c8799d9664544874ee47fdbfe6ec4256b421dabfff5f7ec8ef1b180d3bd6e826743c53b2406b73310ffcfa7b410c89dac8b20cc4064485f2ca78cbc727859a922cc6ffa7535be8cebe7fcc715712aaf495adffd47f57865759314eaf0c8bbf2b710ece29c0d64afa221fb0bd5f5f065a603bb9ace3f6ef)
(pk 9 31 0x630e99d5ecb17864955f14cf935e4d43f699c83f4889d5ed372b2f9cea5ed564ddf88e92095d37cafd31a64717a9d0e4d72d0dfbf4610cbbfc72cb072afa7164876a4745934d0e4eaab23b243ad4c47b6735812352b29b97c922cb3a0cd76e269e9ccdf395bcee26996a73155f589b16912c8aa4deb45abd7799ff611d0eab5b9adf657c7e9dda457cd2c87e6f99d8f3e21c72b7c72cc78f4e3c1e2488182934d7e39f798f96675e24aa2c910f163be71e9c85ea62030cebc63c8927d6432e55ba0bf87aba4d6b70be69e29a75bb66b7a4125b2df6a5fd7475f9670d7c8f5097ef35f18eac7b030b243f15d4db53f61ff1d56bb965a972714d80e08d4e39641723f4c9193176a72f2cf9a6775a475f95ee6e53de3a489176e1dc93ad37f3075d65994e73046a60b5f10125e54737d8ec8b0b0d6d48775efa8a9054b53c446565f39b96dcb3ccf26fe6748760eedf1e72735b105863f63c599f0d32b1e1663dbe2718a6d0f48a2d28fb398c6fc95ca9f3599ebe9e4fabefa4a832c93c54d2191494e72d4bd4851683ff))
(pk 9 35 0x1a6f6e22a44b24d45e23825563e8b6e906af8bd4dca710b9fea20b3f98d3e56fcce338ad96a29175b24838bd893570b93489e353dddde2a267178c5cf3fcfe847b338c5f4d485ace51fd1e6b338c4537b08717590b58eeb2ffef119d626917e2ed375aef6a43b72b6258a1efa9e69b5251cb3509925e4d211ffe9abfc4f0befe2c7f71c48d51e065f8a9773e07c47a7bda7d7e5db528345b12030b063c494ce0317be9ed442b7fa150f5593a8fed84faf179e32cc620f9a59642a243b1258862c68b35b25773f80c9c2cf13f8bc64316372990aee7fa2c16196580c87624fefa17518213b245e6a82037d0583e6735a8a7ebe392c928bd30b2d5f21cd4d27f3189d7afd210cffc9e6fd79669a4a1d9cb59672714ead88cf2c473a95175be35d21c327f2fe2c394f18e4f45aeecbe43ed3f13102dff6902455fe13b8a123c2e7f21d44d73a459ff120c9780ce2599f17e5e17cdfd3d1d45)))))
(br 151
(br 172
(br 134
(pk 8 30 0x7fcae29ff98cef83ef70fe1e0cad0f2caaaf7a4f70d7fe0fe59893baea5d531ac18d50e09d5d92589ee620f99de4d6d9abcc68342f646aec8633e8331abc195ee9d3522e02c2a6b77fe830d792acd0c467d13242f6ef51bd3fae13867a1f755e4b4c6f565e244de3bdd891886bc85dfcf7721fc6adc1a6239f9299351218a5af7453974fc43d07c0c6b4dcc83172e22a4356e0f9cc7589d15ead4bfe2a4278525baf48aaf5b307e1e13a98e5c49d0b8e94eaf4f)
(br 113
(pk 7 22 0xe78e4ff34a633fbcdb67f7be3d13d4e29899c4dee90745fe78a6a217a61eabc6217d964e511a024dfcf13818a6e6339c84d77512c406d722bfb2d56ce89ede378dfa578f44e4f0980ed74d7d2b86b2c6294f49c74c9e0b7bc555f366386aad966fbf10b3f7b8aa8a6f9)
(pk 9 33 0x2ef64621a4382d45897d55b5cbb8d7d0bef731b9e31e20571d2b745c53236b9c57ed723ab5cf51090aa51ceac0b6ef28ce6967b9639b4e5d5313d75445475174c2baa853a646163bda938763868aae32c466a2ce20c0b2b938c6837e8ae3f9a39bd52dd2e9997562c7039921f2e867578c78adc3f396bcd3a495a92c5328ac707f2c9a06252feebf9a62387da8cb64824e91899c2774e5ca1a0307cfe6bff02ed365aee9f7127bfe9a73ca55af71762601df8e894a9e8a6264249ee2c9f50c59cd4e42d7fc314af772938d6569cdf6e9ea314531be321ce61af4b39a8ce549ab7571c85934620b4527bb33e2beedddae7bdfcf7aefff3df446a169fd29f4340cfa5133e9e39f5efbf093cf21dae7f05a895dff5686be9e9ee032785a67276f3e99d16f903a47ba75a54a19871adabe874ed42e3abf69be94f242eeb4e3f4c9672c467cb02cf55e7ff715afade0f8cc55c2b3c96bad7e5d471aa52981c7f64f99b)))
(br 178
(pk 9 24 0x7b383ebf4d80e1d4fbc9cc735a6ac919fd407a39155418cfa0dbc2bd97320fbd4d48e55649be2a510e176c5063d57f1506af21c96b70eddc3bf0f0fc4ad3891ecf5f2553a467c93502f5237a51ec747b3390c1f709a92ceffe9ee449b3bf07d38ce9312cef21da6c9b797be6cd1213fa454a19d4de1f9a83ed70ed6ff42c2709d5e44876474db882cfe318a6a6f25079c20c7255be5ca37c509da966e20fa6c967c1895be57e2773df38a39fd9901e2a5a95b9bce90ec164ae44a2ccdff55d64c48f62a730eb245938fd6f2744ea2ce36607f257db2717492ce36e9f017e47a78bd8b2fe71bbbec4e0fbd4960f15a9bfa2e37a1e8e571a34dbc9f673dc62218fe17367d6a720779bf233bcd11bc7e39a6dc4e4d4d2e287639c9edb10c8e33d066db6a4d2f525d683ce21b890d285faf79cecc9fd73e954e3b31721eae4b34134c9be1a6b07da6bf13a613fa14543786e48cf01e2643a1455324af7ff1282a7d256b54f9e32eae20d35fa75cd26bf8bb83c968f90894a6fffc1757012d5c6fd963cfd1eefd96573903cdf3073fc4ef4fb8357e37d14712a6f3cdb)
(br 100
(pk 8 22 0x5680f2b54d6e44a51890b43c39af4f5380f19b13f3229c98897fe2b62b5c633e732b41e166db224957725ac3729c2ef5624e4681603e7dbc394a879b60db4a1b75a459929d896a0cb5ee5929d335e724a27eccdee90ce267be3538cb33e36aad3994fe8578ed364a317ab8469a4af1727dbda66a7e8362b13921d26db34b7c1957e9b7a462676994e6f63b6617f889e3633ed46a6dbdc921addfb2e99836ee84e1e5d2a21c2cad6f1d7366a6fdeff487b389e36c16faa675a1ec925a3176416af153f85c0bf7378e4dff5ec9bd31ec6ffa36c357fb313e7b7d9a9c8d7b85dae6fa27dc4cd)
(br 184
(br 108
(pk 7 22 0x1cf1d0bccd7ac96eaceab5747183659c74dbc53ed87617cf906540e97bda889e94d98622f324525c480c3797aebe6e9dae8a14d3dff175120f1c712f7489effb1dbe0d6a459919d5290654067f36c240f)
(pk 9 30 0x10f30be297da0da63106b3ab4b20bd6576ec8be68d6f7b9751223fbcadbf2fcf46d9be6a6b4df108f3fff0db165f3e258f4e17a6c0c0add9f7a8f5ee9b19b4cd4a764965d9035fc679bc41b68e070f391bd742d890db99137897f5aecbdc9d1b69b397cce69ebb84f9f4a33934346d8f4e4d3e27f2f5101b1299255dc162e33a1ee7954e4d5449bbf6997f5abb141d11cf7362b6fc16f7bac480c9f991ecdb455338417fb9ace757bb1269199feeb3bb65d80c6d93f44957735078ce0861d1ef35bf8bff749ba91b4fc5acdf2ec1837ec3b0b3f8dd20e6f876473f83ddb26df9c87be21d35beda6717d834c5ff76dbdd38769e13cbba735f6edb1cdf03c3b5117059e3a64f3d1cae8586f4f4fc51bca86755def56a5ef395f80f834dbaa21776d8e1d150ec624769b51753c1694bb9762e241a59034c8418fc2f7271e9c2ff71c88cd5c1cbf7bfd9f73374839eede64a5a537a58e2a6d849ea18704f1f739b84098a6fb3aed9350f7b376038f654a6179e8310b96788d4d86216229674e64f8d2be61874db3a6e248b7ea2031b7b3))
(br 113
(pk 7 19 0x1af8962f76f78fe349f34e434b37155203a6ddbfb779ef4469f183164362817575134b12fa538366c739aed8ecfa17cdd71f614e5db1515dc426d79a7daa49d51cb067b5a6e64552f65773d45ef38b5c2e5893bee714f4cbb672624d638a5064d8d73d32f78c42e2a0627)
(br 171
(pk 5 16 0x4d7aa203855d3783d3f2993afae52b724b4e723795)
(br 76
(pk 6 26 0x27b79a6315936da1fae5d832bec7a449cb9e1f84d5a1eb243ae79cfb24b3901c126b57099fec48baee3385bfea205cf80c6ffa6b341336d7e27)
(pk 9 35 0x310ba0f3dcfb5c1f1a41c069b0695624aed4969ce46705a39bc7afb19f8aadef1779d19ebb9c43fe79f6ae33b593e6d8d19d4e5fa1688de5d54d90edd97582cae41fe832d1a236d3af4a7098cd44bace2f1b67b5338d68e201d9cde366ce259722fdfda85e399ea2ff1658cf3e60d675902f1a69c2fcf8ce3f11e89caee0bd71ece2716ba8a6ded9d7735709775726fe8d6b417b3b84d54e3d3110635ae39874a6c71ebec67c4839c5d619fae27d9dae1d6a4bcfae416c71ebec3f6f5f833d9f7615c23595351b6127d0e8fbcf6f5b2a22f1515ee9a9c7857fa63f965921a3d7d8cd56ad5dd362aacffa261d71e83c2ba66b890d6c9673ecdb1207349f3f82d2a642ca6c7ad3049adb107ee5f57f341b3e238f789c4c4338766a746dbe69e0a9adf191e7c0b6480cff346daee6a9939ff80f0bc1ad9c34bb41aee312512d645eaa2e9509876c77cc963d5dd064edf462090d39178ea78b37e7f06757ba4b7cc7a17b956837eafd8ee7aefc40b178cea61f9126b625f66e683e034c8db0db6a2717))))))))
(br 67
(pk 8 34 0x4d8ebdc4538ac8c69aae031ad286bda0863d34d7dbad3b86fd00f674d8d7a42d1486484943b90e9fa65398abafcb7c7b19e6cd9f9038fbf39d3dde496b457c9087ada6566b9a7c4742912c50c8abea095c7ad399c495af2624cab5a992d337d1407b187c096f3122a6fbdd569b793eecc6f0b3527483328b7e056ce4a177d049acd2f0098ae564b887b0d6b15ab856547d676f8d9c1bf10f5a42b575e249e367a7f66ccbc8e4e9bc1f5504ce98eb886a2c7b69bdd062aef568f60d6ccaefc2b0c9781e71eb38cdc49bebc1180c2d6fe7989357f8db)
(br 157
(pk 9 27 0xac227defcf6d71799d0647764e242fa637bda64aab7db5d06d4ad729af593eff01a8fc4d487d7af4e57721f04b70b3fc1afe48d5929ee82d482417ae179fe2e0d2fc2fec5981aa68e5917af43f0585d6e724a7fab867e26af7fb74208acb3348fc431dd33a0c9673078a1cdf355792810f479aae6ae9f8929a47342fe6bd10ec097f86b09f16c5f64ace8f437e81b042cf510fc4649a822e0cf5cbc20bfa2ce4f6cbc737c16575d7b9645e190af8be85ece7f98e647f343250cb1dc4cbd71ae9c05b4e6a1c9bf41bdb35e08fb3507dc9bb122cf7d8df3258649577abc76999f1d4526cdf30e735128bfae31987ffa5b24314672a33bd9be03d33edfabc01c18aa085a1ace99c24879387f3daefa61a590f7a6aee9d34074a1c4840737d8efcac69c52c435ea670cbe9084d362b72b8a697ecc3d4d3d9c928f736fa0b28e8b21c666c22b56aadf4e78ab8fe45bafa1602dad371c7f0e7c55d6e8b0442579795f2457af8cedf0af049c3972827acdf159fd92c6265f7deee0f83c2dce687aca47acd275a11cf88b39275bf93f35042ed9abef486afcd5a67fbef9)
(br 113
(pk 0 0 0x0)
(br 163
(br 134
(pk 8 30 0x1259278db188d6689e39fd8cf5950416a2af928771f1b9b26cbe6f7b9c42a275a32776dc6fd12e8a195a9256d7da8b297e5f47b96cf96aed8a94f25d6bd249bfca646dbebdde9157bb4596db626329b25143b6b1ccc9a28e0489fe4f94c94df4c6fe674ebbaad677bceb5de5175f75a473599c317905bd2f7733cb79fc55ef9b2b44a63378e6d7048769137a29282fc8e6d7f72173a64b5826fe7d8c788e73236c67fbd60242fd226dd5551151ebd8d43e1ad698cfe4aa256e4939ee05bd8f64df705b7ad906b074cabb9072291cffc264951ee6ce16ae576ca6272f)
(br 162
(pk 8 28 0x5fc5aebbea243b1df66b06a6d8e4f0be15461d1cdfeeaa94d976b6685ecea39fb8fe17f1c906fa4d63266c2d7a41296a380c7b4a3edee35e37536af9ec9edf0bb19eaa4f6cbee14c8ad22f737d977e9b2a13dc6efcc9b7baee9ae78a8867bbd9ac958c23dd5305ff11563a642663af0193c921259a6c942f8ac9ce788e56cbeeb258bc9e7bfd7cc944e6b1d889d897409afc535c6bf6af84c758b66ae82d4b56935d75e3eb9ab50f04e595ecb32eb416fbb2f887aa41215bef5df9757e5ffd37c3b259b3fec7253e7924f8a1bb7356a1446f73dbd24709bec92b8d368855b125b891c9eafa8ceb7f04a9f918c3db7c54678bdcf1ceeb86fdbaa64d627e5)
(br 99
(pk 8 29 0x611ae9af7e5e25822527679ab5362eb0577c1bc456fbd60b3acc43117d6535c04b3e86697c623257d05978d3e7e49a7776389283b4e5dfb0ce8246fb133aef4d3412a09d6867eb6338b27c8f62f5d6755b36153dae97434d2f2f8d7a8e632e8ab2f84d37ef3deb4077f3514238693d77154151bdc2774090d5b2b3cf6faa299524bb144149c91245e2d1250593db0cb5371cd30319c5d45526be5dbd38b2454064afbad0a9925d49e69455ea3df8cfe47333cddde024bc92c720818133536fa4db18a993a6f2d44d0990417a1b4c4e63eb26df936f4bf16aee04b502e292f28f6df)
(pk 8 25 0xc5ae9d74e292ed180cd79dcf1878ffe17dfdeed3af4c83bc72c4a35f32d646863b4f32da43204f106acdf4ffb1c4e6fbe876af93cb2d88bcfe94d3324c97f2b0a84bac945e71ad51b94cbef7be929ac46eb24b511c2fe24117c523d86ab59c313ac6a0afd775537766b38fb837942d1ad947b3582d05ee316b93ce3a6123f88e2fa51eed7ec67253dfd15feed3149ccadd192e7b43675b2e15e8cf5a17768b5c6e6854715ab482a77483ee56fd971b2536541af7b25c57aff82a311b04474f09bedf99d3ad7efb686357ac6398ff7554acf65f7bbe9fe3db398ce795e9882e7441a4f6b2e3715fbec26c7178a9fcce1d98c242f33f28941256cd8bda8ecd4579))))
(pk 8 30 0xac67e219d1c9411d5d7e1fdd2ad9df668927ab701bdc26e6d304374e658cd7fd6ed4e2d60499c9c5d7333cd98f328a350b556997d255522333bd2e7b4c4e6b4df2bc8e46715c67d39a33e39927a39959465d73d3cc6ba9fc5d671af3c4670b0d3bb3596727fd7675443206a6b3fd7fc2bbfed3678a6b98ef7d7e2eb9be8cf01df1cd0d79e2cea88651508122173648131528a3d73f81843effb6f0561a6a4b019620b7fcff1dad1c9bcd4947ba7a6c3c2f87ee9cbb7d18b3a5982c94b11ac545bfe7f575b2f4916b40d25b5d5c9eb7392122fddf4fefff295acf749849f9222eed122d926a7f42958561165775ee4f31f2031c9cde4cf320f))))))))
(br 97
(br 162
(br 151
(br 155
(pk 8 27 0x27d777b84d74e9cd536835dd7eba4b45e220f8a8bdf11e68769dc5cf26787ad274e1aef32ebc9a73c8be0e2df73a6d7a3e69f2aa4afbf63877f48aae5dd3f2726a0c9b772ec9beef7caf078cf7d0ec35c8335fd7f3daa43c7b199bf9c07939fe16be80f1b1be542f9ef9a13bea99ce8e355f89daa571539cdb9ec6118bfaf6add378431b2995c5c7f4d4de349f23e6bce8aaf713993fc8e6d5ff9d3aff9e73a389f69ca6df9ed2e4b43b29886cbe5391cde5fc514fe5b13d4e4f64f65ed6395edac7ff9e58caff99e5a46fb6ea8aff27a2febe6cf982f749c7dbaffc3)
(br 165
(pk 9 24 0x1cfb4ad3ded73bdee82e5ebf450ec171ebddce4e87836e76339c8c24972a9b1c8c3b269472399dec642c52d9378d2bf756a427e44a0396cb494c6830b8aafdc8f5aae7f7c6fbdd1c07b557eda0b93c1174243682169bf9e53053f2b75b294343f1ea6c3aab43626a55711efc4ffc979b7542f6336aff9e45f704e1fb109d36ba2a4a6972cdceb75785c72d639c731bc10e49d7fd3e9ddce17b65bb443d5e2b379896de78607e1709f96aa2a1e630be6b37be61b152bcf416a50bdecbf7373c0fde0f5e0e8ee1d5b139a1e6b239be44a2be6aa4a6578d2fc4caed5ba0e8b77613769a4a6c2e70ee4cd6c7453c8be8795f0f88952e9ad49d639a50d43fc906b48e113758e092a6dbf1cf392fcf208a9e9c7a796f3589d8d9be03fddc46b8a73b9e5992d8e33d063d0d37928aea9b49c5f1f)
(br 180
(pk 9 29 0x1485e4a7b6aa7f9b25783bb9fda63128cf11bcd4110a292341ff993258f975de6bb8961ecbe4ef6ad13db983bb0eecf5fd1f3be13e5e4a637bb1e9de628cbc4cbf0f3db9d799ffc651e79b283ce6d26d1d97c36277f89f4719b95cf25516a9edb5c44e1b5d7fd04750c60ed6fce7b8939e4c25ec4a7cff5d251556fb55ad512bd78b1967e39cdeec26df9b27c2749c966b74d9adff3273fba71cb2be778cf39c9d633d9c79e04c3ce7d5514d2ef04716a877742ff98cf73c967b51632bfe878bbed1b037b5cf965bcd326c62ce77a0cf9ce77c9f5dcc9f1318cf00fce2a6f2de6a1ee79ed045a7fdce8f94ef53913bfcda82b739cf49629398bf123f1751cb30d94101b1d5aff97769b4124e3fd8ca626ecd8ec24b39944977534fe51950467a779ada975ce36412fd1d767973b9089da4766f3e25d5c65531ab4360915e799bccdb6f362528d7545c1ec2768bce67f4db1cc617938cc6e3b15de4fed198c6d4e23d276bcdf3787a7f8fa1e1281d1f6d3bfe5046f516370eb94f6bb7e6d7ffd)
(br 200
(pk 9 26 0xf7c829b2febdcc4bd7cf9045f3898fd70cf2f6a2e7928739bd53cc51c7c966034d39256afd1eb14ef9e4f2e4946b96e78b83d47514bbdf1dfe125f43d6f31a70be3d1df47def96ee6d8f91cda494af8a254d9e58d87f40485c95cbd82eae5e794d9d2d49e6dc8ac6292585d5e57979365472f63939c3cf294b715a38920b59b5e4f2f68fb548e23ab8d8092f271ed1b79d16092b5417af2708d5e82636191d7e61cd986da5e418fbfc79362d2fab7dae207ec65e9b0b8cecbebc792fe130cf4c3576a954df3c9512c7c4ff94d85caa51c4c10464e2f37c8e2a57cb09c272f157f9f4ae475137ded4cd5790039781e82d525107ab43d7a4e65bd9579b21185dfe6f368d9c24527379ec362f4938b985e2d4d9e5b5be45413517a6c3b73cdf256a95e5c2987e6ff93d95d1d87f3)
(br 190
(pk 9 29 0x1dfdebc92e53a4892ccdafaf641039fcda828e7babd4cff9fc8ee7579ab628b861ced23bdf88dbff45c373ebdda4da2db758eec985d56ad2490ab73ad4c2d1c8fc92230f63e61b9cbb9238f42e1fbd4b6d54876b657a4956b3a27771ca18a9017853188d892f1e87efa5311dfc723b09bd8b7298a93191c072f33124a661cb88cdb6e4731af688a673676b656e6d7b4ef1efac2603a5cba75a0e3bfb8a67aa08befa721d8f5af907e7d236f11cf62a8fc6c530ec398ef2c4bb143c0bdd43f882e5e9f8363f02f868ae459c11e9fcc6ae2a9634f9a5b51473f4fb04ff2ba5a2b86871fba6b05c441ba5761b9a7c3b6c496a291f17cbd63378f4a87ffa3d7cdff3e89acf0b87a3517570db2c479f12ec1eaeb5833615ee93704966947db11e98de4d48217e720a5a792f208193f0bed4f82efe3495e7b73e2398bdbc0905dc98dc4d4f67f37fd2ec5bf)
(pk 9 30 0x7903d062a9b298e53a979929fc0723adcbf4d9cabb185eff06f9e74a7d2eba59a2873e44eb1906f66a6ee5332d1cf2d415cb9f5b976287a831c8fe1e5d5ff3c3d5cb19506c696807cfec41b4a5d7f47ebcd23192ea8ab25fdfcb3a42f9667244abde79d6e6750797611b592d23bde6f5dc7bb515eecd86583ee85fd525c0c9f85ce5d6af34aee031ebd4124e26e5dfe5dbf73e089d2e88d7756badaa21dd8396418fb6227529c93ef6cbe0ba39be6f23f6e250b95f2e6937c3b39676b7f24f8d836d62eaad6f04ae47359fe6f9bc4e1b3185c7e1aa995d9d86d3e6b2bedd043f7b9cb989f82830fc8ee720dece4debb39ce7cb25a7d1f70df89d252be7cbc7b0bed5410d9065d2d2e8ccdebb892a64feff9fb42907e24afdca0cef277bc627473237b708de2975a9065d0f08de7c4e9cb1996bbcd921e6b168d769289739cef7f1c83f0ab9d53fa0c464a3c6c66d16adcd4699f32e2e4cda575b87e290edaaeb11942bdd6aaee8357e58f5363fa0b6b9c96876d55b87e431796dbd45f1c9fcc65dd507f36ffc3))))))
(br 163
(br 172
(pk 7 19 0x9e2bb7e702b5edbc3c67b9efc065b71393d4d8e15b3a88a1b7e15427f94d2f45771fff725bf4abffb8cad8e07b433787feef3cb8e744fffd2fc43790d5793c8e8b37848849c3a6e955455e8bbb8d4bb03e444905da4d81faa65b6f3ccbda4e8a49e1ad0eebad458ef2bf21152cd0f4dd197f5f)
(br 144
(pk 7 26 0xfa9b0fd75ce399af839a429a7754bb96b3ce78a5d4578d2fff511aaccd531cdc8ad51b22a12a937293ac853c9b6b076da4b73abcda09fa29a16ae380f513fd7e0335bf97fcf36f1)
(br 158
(pk 5 21 0xb73fa443b0acaa8b2ce742f9acf6a9ed3f7092a5d151c0ac71fe4e1b)
(br 116
(pk 9 28 0x84ad166304a6f1cb343c5e07e84b332ccf470b5b13489c127b13fdcc7159b47fc576bc2b2dc7589e6be0fe695f1631b9dc1edcc99ce23ed2b17c8829da2a9b048bcd39930fc9be0e3b26e1d9c70dcef07632976af8bcb127966913d096d7ba743d22dd5fc7f92c1fed275ce4fff93457b0e57aed89632db874892456e3b1cf7373a1e357fbcb183a9ffff2e95e8e7feea23a6c5e9af2ef339e878740734e1cc779637cf7dd65f03d5a491a875479c4e7b7289213b41ee86a261d8ca07b9dfc57db9ed370e955cf3cb99e58c73dbc23463ed108a70cc7af1ccaa6c2aa75a1a88ef8a4e6e78fdee1baa06a492c364195b15de5d886c48f40ddb741a56ed5e8f7ac1a3a8d21239f6d7966d5053689b731dfc328b13745e6abfcc3598c7b74e9620538cd176a3e743c03c88bb632ee329aa3579274f4e6234d73ffce78ec9afe2fa295ef074d0d65a6e5b8698f62a235783a8849969b67835667fd5f14ffb6a8b2cf2c67bc7176b3f898faa7fdfc0937c352d2e82fd)
(pk 9 33 0x69da599ccff828c9b51cd3f06ab5af95ea5c1bc20578c343b2edca1dd7a6f7fce697eb068ea078495e94bd87bee1fda8a925a23274a82f1a05379beaa6d589cee9e6e8e2cc95355f0ee8852f2da6f2a8754fc9d028d512c52e6fbdcf1af42f9766e07bfe8f6e17aefbacdf7bdcf2aaf4bb7bb8478c87928d6c4bb7baee589be9bb1952f755f3c815d2658ef43318050dbbaa0963768da283456cb8ace63d077d6f781e79e1152aa39760d7b6ae3834cd0697bddc4e22f98f151daa6331f0e6cc4938af90885be3d39c6a46dc6c46a74738de7856aa6b06952dfdcbab705005daafdd17ea85ed59b014aff92c50f2a99df71a70ee280f1d7b46b4357d143a874bb73cd6556ae38345ed535abe8a9de4e6d158da783b6d0d9fd7a9748b55868a631877b7f8feffb7502fd)))))
(br 154
(br 131
(pk 8 25 0x9d25f19e59a0c365eac768674f166ed0a5b8fcbfe751928577e1f8f534365b1319283f72d52ff4324956f6534e8c7cb8b624984d57701d97cc6c4a5d165fcdb79122dfcd65d3facf02576bcae5ba5299a5baa5cbbaa538df2f358866cbf493fe7f192915c7fe447d6b8e422ae9cdddf93fba2fdf454922fcd25c752adec666b70c539cc65ffd709fc9484d669749ff11d5df41214a2be9258fb49fb58aca37497e73c497eb74dbf8a77741c1)
(br 155
(pk 7 21 0x6dc48cf712752865382f6ca45f517e42b1922a78e53b2e8ea0501554477ad1139ff0676f5e83279bb2122ce657a128fdda28e76eec6ed8c2e7d57c3c172efadebc3b33c632c5120cf5474d5539a3bd35ba98757b9c8712149aa77b62d0ca79120c1533c5cc6f52758e2eedbff597cafda7d9ac373550c5bf1b5a98f22e9)
(pk 9 35 0x119355e3ca7a6a6c577fc5d5f2905dec92f532d5f193e6d215e5d77cdd8cd0f35a0d8957e084feb179bcf63a92e6c4bad45f9fbec5511ff4ef7bebabbc3b2cc5eda3bf962198c85aa82d8996fef517c707fb1454817e7d7c9ae673d3c3a5dfeb05f125b8fc1f9cd3a5dcf4577e5fa0ba42ff12d575a093c8e2a571f5c3996ae4e90a08a73315458be7d7aa24bf1ac12bed1bef6278a7bf6f3cd793f2bfccd7143f1ea8c5673c70a7277b92492a50c9df921ec75bbacaa74924e66976831065374327b1a82b54bb5f10817af875b4bb5187e910aeaddc9d07ee743db12a9764ef7387e8797663b722491573df8afa2b8e9160f1c6f8a9efaefc6ea4bee7519ed075e6b19e4a74be61717f6ef985c7a8317c4aae2ed7a2c58aea72bc64574498c3a9e0666ed9372824f6bad0ebe9f85d222b22d15cf86f7effc40cf8ac4a2efc8affbc9d26b564e93cb113c7e2b38f585eeb217cc950629353d5127)))
(br 157
(pk 8 29 0xe72906f1c3548db8a6fc974d825f9066c3c697f0bc0c4db725cf3ce1347cbb252b86d043a93b510ee73999e61f8e2931cbdce170498d3f25728771551c74d10b567b293614884d0f178ceee5d5523edaf71793922274eef75d3cc16a13a2d3f35210ccf55b97a8a1e55c7bf1066818a64a3877b05eeb5c5268af03db9fcb7a2031eaeefa82341b139a96f7efa2284ebdf6e937b108f34760cce77e26e7522d452514bf20be21e9d778f97e8fa2d22561ed6e97fa9a85199127348a0d16292ea2dce1b7722fcc8b2b29cf2bf4713ed9b88ff39f6ee87a2c2bbf3d95d04fe4a00e2afebeeb05)
(br 110
(pk 3 3 0x1ef14e63547)
(br 90
(pk 3 3 0x3afad3fba2b)
(br 178
(pk 7 18 0x9118f567fcddaa74f7a223bfce29b8495f7f31fcdf9297ff47b1b388997e7b3889c53dd377d73a59ce9dcd69fb48b34154f9dae2921b2d52bbdc3b43c8e274192828928272192bb3b253d8bdf5774d72b2f94c13cf)
(br 187
(pk 8 28 0x1468aafb1c34461dc666b43c96b9ed503ca66f1392234add065dab983b555ec71cf55a6ebf37d97dcdc4f6343b8362f6f1cfdc692fdce34aed5277e2c72e898dd9fe0c1af65b648e5f31c346c5b7778ff44acbae79297e56e49b976d90ebac2e0a73c137fa2b58fef56a92c9e91358ff32a8d5f397bb958e1dcde8a0781608569b938d0e685d440a2709d2d0981e4b37abe4f411fab8240f0d92ef1f5de1db2db1579ee0a53924834483aa72514a27bd9452c825611899ee8e392f639be6f97da05f2e2b0fcc77338ec4c74aa222a57283b42758eb7daf50d5115d781bb5fca33719e87f9)
(br 171
(pk 9 27 0x5c7fefc1b9131c4c8241a23871c3cdba3dbfcaa7395544f1b8ab44cbbcf28add24ffb7cd4b1cbc5509a98b8e78b935a89d77d5f64ee32de6e3e65e9fb53bc7fa752e99e35aeff59ff3da68bd620a4ff89ed1786cb101ba713bf820f9d24a0abcce1cdda450a05da2999b2c55f97b19e9de417f57c82d61b6a80fe8dbe4f6e780e6b250186dbc4714d3bb526fa47ac79d493aadffe33cb13fa77a6eafabcda364ded527962f56a55f2a9e371149d626107eb254e812bb13d4c6aeba6c9ffb5cf19d13c144f1329ed13ba7d789edf36f2dd43cf2c72f19e5d7f209fc6cb541b414717c4296f3bb43176acf582b1215fe7b0e4c4f6f93b94ed2a9f31b06d1cf1873055f252ccf66fb1c8e4b5e6efa778aa9d483cf7119e278278e474117962bb9664ad54e9d6695d274bb04f2afddf13dbe0bef63c68e638dd79bcfe87f4e0397)
(pk 9 34 0x844e825ff253383d786c9d7c9e365a0cf62b7a95cd3a92495694bfd53cbb095fefc48417d47ff1ece5a9f9be814911492df315dd3881f954d85d61ddce2f353df115a74ef31df7d258d244564a1af9b9d62a23d5d3bdcf1b2d5fe4fa4774ee7adf9c17cae1af7b94df5d3d95f49158d85bb5e774e4ea9dcffa27fdcc1cf9e96f10cbc3773883bddf9e71c965fea94ca72dd24734739c6853d50d2b4e9cf738ace93bccf29d1a70df98ab17d22d558cdc3506856c7e20dffa3beb194559dc96f741a740a361f2a22e2382e8f88e568374e17cf7c477da92c52e14ffc95f5fcf7356fc8575d60523a89627f7fc4c276e869ff532b9acbba91cd1b1e0ed07f0245fe20754eacb17fd44535d56c12ecdc7fb8959c44c5bd5a5035abad4507ced028f49c10924e5ef744e96234947f93747717b11d374b26ea65fab9221e3e7e24a0a17bdf0d7fd221d9c8e5287e3bfe41729fd15f7e4926e34e545f4ff2b8849617ca52e53e79a94dcff1b0862f3eabc97c94dcf2be38f61792d78158caa37385df48477dfc1713ac6e7322430427b66873e5ce62b1bf2239570ac6bced759ec67928bd3d0f))))))))))
(br 157
(br 134
(br 151
(pk 8 27 0xa5d387e8fabdcef273a39acf2b30fc09ce8902e144319803cfc464c0cc22dc0c3c44bca6a1ee4f7f5319299d8f8e7d665a696613c7c1f6900d182139fc96876598d3a0c5e7b0fd45934d0326bc61555d7ef23326dcc36a27b6c4e55e2f2547c2663c72bde4f6674d638e6957466a20b3f9c85d6402f20fa882d8e17bb8c73709de5052e7314a7e6912e3977791642def9ced2af09de71cec89c945483e1fa77f6104de3018e7c757a77822e2bc4cafe70bd8f88b26307ce6c7a29bed)
(pk 9 30 0x29af15729e32497f046b1315e26e61cf1c066b424a6d910177ef70daeb944e725f89ce6761579b0a6842ff0f25e7c7f694183f044fe5b1905297ff4fb863ef38ec274fdb95abd0ec92971199d67824f6f71386c0c34e1b7c2b3995492f7b95089b26f72541aea7cf6270ed6e6731b0df4bc7d5d0b0edac0fe5d3b8ad0f7bc97e539905a4e70921ee1cd62f39d9c3641272085fe529044f7e4b87cf2c6bb8c7071f209ac3987f06f4419dc3f9729ccedf98e3b16f061e4ba55dc831326172ae09d2f057ebb96659148aee5355e49793180e440804940bd457e5ca17d77225b110c7a8368674824ce9131b1cd24b0b9fcae72dab78b15eb219dfbea0c59411670d5c1d63e1652e866d78cc6af90f2c8b3a97d0ea8b0fdd3aac59e757c952e7284f2574147c4c9f9cc57134ba7639e68a5fc472dd541373a5dfdd390feb1aeada9791d3c7ce6c37d37cb22f5fbacfe29c9905f4955ebb98de6453e042763d459ca0a0dee42263ffd49f10e6e2e742148110cf92cda69c2bb71c87c633d28c897e0639b89b6dfe9b70c0fc19e5862f37))
(br 155
(br 151
(pk 7 20 0x138b811cc2c0c0266133902f358c4d6387adc8ff123fe57669ab9c9b743b10d6ed886b95960b46c090dba5a60d8183e9b2686886cff47386849de6173efb9f7ca8a0c8e984528fbe696739f363b180979e71a0bf34ce9ce66e9ce6a3742d101fe7bb82fc183788e50a032ef8d0687d3f4b9d9af1cc38c529de2ed)
(br 116
(pk 9 24 0x34a2c356e1745716984e4314d87ce39bd8e65786472d9d329ce65d70e3330cdf2a37d75db051dbc3f27bcdf699cc34268fb6848fb6d4f1de5eb4d3f29cf873edbbaf767bc1270ec9b3a53b9dc626dd739cb6ca654913fc31d36939ec5b66a5bfdb6578dc9a04aa4f9e35b82eef374ece8333bd223d4e1eac67149143c669f034435914d43ce602c5f0c197fa3ef510c59178853b48799d17b72dd228a348b45c98c60bc3c77dc52cba45da3995bd9b4867f4336b3a424eedf368ae7d0f398ccf647c1bb44724cac2f7447158187b15ed2732c060711c060b4d9b0162e00c5f4dc50cf6a7c21a11e82e8a19cbc308c061a0a47c69235e80a6d96ab14dcd34b8c57ee6d6ff9175145d3ee20b9e986e67b47de473da4fe9806262709f99344be459fd79140cc3270df19724d69159144c431f08523868b2df9d4769142714a1228bdd02e52917a92d777134a610147c321301addcca206537c91da42d449334c2e26c5ccf22d22819344c57f6cf)
(pk 9 25 0x1c47385818afc989b029a0657c8b886a0679d35524edee4907d2253140561ba48afac68b01786e4298b91dce9f192bc57dd3c6234d3198714e62e9f7aa2f4302ef2169ae29139fea586adf796c56ca6d35ef1be0605b49172c431a488c30b1bfe629d23d0d397b9e46419d4bea173b52a82c560dc70af436a49d96f452e258bee9c5ba5fd2afdca31673a7d08cb2389d098d35068b51258efc880b6a9fb4303f86e9df4aa1d49d957444e337bc5186d5ce0f9ce962bd31443e5892c2d57d96457d658d89d2207b46182d56038a2b1df399554e156c6a2728b4f9f55e2e9852dd394e0b8253e674d34ae94a44fb860befae719a1ed0c92630d2a85da714ab021385df5b165be69a4708e6d86a20636c880df5ce9f171d5c28cd0f3998605450bfcce8244fa17d6992c069b6a0533a2cd3e27313277216d57a8b433a40f908f614c65d0139138f41f5bc3c03224b06815d3a5da6f757a88f6ee4880491471ea10b1cdc5b4d522552b1ced217d2ef757ba7156989d148b223d19d0856a6071f)))
(br 190
(br 78
(br 154
(pk 5 16 0x3529f1c1285276143f255ab99c7fd9e550a6e96e9263bd937a603)
(pk 9 29 0x8eae23f74ff22987bd2ec795e08494703fcb448fd79b48ce4477b104e78f9edb492afadd560ef0ae25398e9d87ff3a1368b6d9677c95f130831ff25457ed1e8aa3e570997833b05c48e5968bc56b446ab452484c1617fb080df456ce3523b85caaa07fdc23abeaef7018f484e5f55ef2365ee9882ff15c96da78f9dcae25591c55e63e0f8e356d882c8e73f910cfa44ab2a496ad30a5ec87b89aea48344e229bfdd214bf94743e2916d257d0ecaa7f42b955f34a1e7b3ccf8f6361700ab99f1c9f033e80a3e7d57ce82ed8db95e5e7942b4c4c711df3616a4b278c3be72ac5c5525898bc3bee77f39c1f2c8efa51ec0cb73fd1010a677ce41f215b09ff3a3e83f04fe0387c7f6424496d4b6596ff3b2af044678d5f00e4ec767b81842a7a6af099c522af6597cd81433695f8e596278ce443c50cc9850d3e3f020a1cdb4ccb7d590ce6dba2868442c9b6ab53f9d016849f2195d4c4f89bf865c7c2aace1d9d69a7cd577e28af2ed1609c965f6daac920221ff5b4e47e050fc8762642e5f21ee1cd39f3f817379d804d40c879eb16dc798b23d639b3a2d3816867f5ba453e23f115dd209a58b))
(br 100
(pk 0 0 0x0)
(br 85
(pk 8 24 0x1cafece55259d547f472e84807dc02e470f7a1312ed0abc79c331734caad6ab352e7399ac96da017f1d47f0a55f433527f3be38ab80d0f5900aef9cf1f2597eaeda21596a1af15fe191f8b0f53f30c3e2b1195454267b0dae8a6d0f4df4c779aaebf99e7cfa9f00e1b69788496fa0339c073e01a534e09f5ce2fbfc29a3f75b4dbce6312da97aab0f81f031662e25e38670a4104a148e55d305495d0f638ab4cc602125e3fd5a2f67013ee670d42b4c8e3603f75b406fa632572a141de091adf8a99c3612ef74d56238ceff5fbd883ba5e30ddecd6b6a914cfb549f6e8a621bfab4830f0ba15562f9b2085c36fa0fbdd5a2f355f85f36078f)
(pk 9 29 0x4159e61cd4892bafccb414f912bf02057c4043ba0e080e5515d9728d73a29b1b0cbf69a3928570a69d7c2b5614da87543cb21dd5fbd3dc03672591c951fad34e882623b5699785bee537d6195d0f256ea2f57d7ae159e2325b26856d418574dca29a3b3ae60fc5e9f1df1485d9db943b9cd0f256ea8a3517a9a8848c3208a812e6d3bf35b53392a1e850eea2ff38a0a3eab397a8955cff488bb2cc927488eb3efc085f36ac99d150592567afc2fa3e02168bc13ce488b9057e598a6d1668b04dbc223979ca11cd145ff42521476de51548aa38bc771257ee5395eb051f20952b8540fee6d2fc554cacbf15148c3ab97ee46b678770a95b9d0685c31fe1dc460ed5d14d653558ad9ee82afa7243df5cc1fc136beb9b2bf05a0b27ce7f32604db1f21629aeea8a18443eef8777d638f73a0331b4e3ca233e7492ba39f0ab4132b1b))))
(br 197
(pk 9 30 0x164823f8f1678f39cec32f395fc820b47ce3b406261cac8760b3fa3ed4a12082cff77277ce9f6ef9cf16191f41fc133e4c530fdfe8b075eb00e37f510cc3b0923e0a414a698cb2f9934d819070c33458770ca8b0cfeb73fd7a8e415500e341ab289fee1c5699cee2390bad5a2f2aa8a2d93ce811642a01cc22f47ce333b7185f6a4ceddf04ce5af18643f81e2bd5dd0a8b23f9e1e1a44d2633a84d4322f1484db4931df459656247ebe794798f860163818868b30d080ae51f33a3fcccb7a2faeb3500f4d0b04e9c2fe2b7239e32c51e2cdd165b080cbbe6c236510f9aed8a63a3d16694b10469be037d7bc7a3eba2b6b38877f9ccd5a47c28e6d8546e38a0b4f9db1686e9c3b419fd745e5271d4825bb79c5647fd399c3b4335253fac9cef763be70e554fc3a9b0aefba7399a9e336b59a5a939ce7ba539ecf87337f8b2324173a11ff0c1a3fd662c1b9d2772778f4308bcaa7f387699fe478753fccc82e9cd87e85233871867863547954ff1073ffd3c1f0d16d63fd3bac811fc161d85f1df74e63686696a43aa3c3fc0e182577d1f45b9e1e5dda1562714b38b3adb5f1d)
(pk 7 19 0x2a27418bda192d5e04bfc277d7cc0c851f1f5cefe57e2d4bb2b8cd0ace9acf7dd76c1f39c9cd24aabc3112fa008c83226c6472cdc7dcaf018ffcb10d1f1a349cabc34c6bf0ec161716417f414fa1a25630a6c78e7f82d1f8f08f5519b4c2b7e04bf1a00e75a8374325962343bf9f2d97f98f2e8fc1)))))
(br 172
(br 134
(br 151
(br 154
(pk 7 29 0x7fce63f3793af523abc94ce87bc89c8ce4559dcffbf97b063d04e11b5c3cd0a3331b3a72833791c8781c67f3109f5408daabe3812e718adcfe3d225db4fcce2723a0caa431545c27032ebddbadb4ce53639bd36f26ed3c0bffc62030b1bd2627a7e173f87727f3b89c4f879e4cc4f984de1d44f8309de4c991f395e53b777e3b2f543c0d1)
(br 98
(pk 9 34 0x7385d36475b93469dcac6feeaf1a7d45489369b41fe74d0b9b7b20ba69a739f1b81b7198750abd24a5c364195779a5ea2182c71f73482c9d4d4ecce4738aa8063e6205b9d35362a31d50078b926acc314b99e6d4a73934c61e34c185bf1310771749862fe71eb0da89737fd5a311df07c31e70652b42c6a2e9b419b7acfe3418b56372ab88a455ca058d07c118d23b9477c567e0d9dcad71499ffec9ffd59f08eeccf8cf74ef761f9cdea833481f3981a209bdc97ce89ffb9cc34a807169efb44336957ee53e53dcf7236d254ee21a63091e61a55271349f954cbee0491869efb48ca64c4ece59e4ffdd1c0905fdc8e0f99dfcbd4d4d96f331428cc1f08c0e4fd1c974fc071992950db641fa1e1cdac9d67420e3ffa15cfd62df6bde8ab92e2b8759d55795781b1feb23fee41b92141dd0b0f2715e70f0ab0f2555abdb7b2f617acfc8f92e3f6c239ba79dccea0d3403930be5436dc28b90f3de1407010f8834d4ee097aaf40b9c2f869282fb50a13adcc4bd2e3550f9ee0f8ea736ecf79f4f)
(pk 8 23 0x552e0f8132c021fab05dabd84ab6b19a1e7f13e144f9f019e49e6daed711cd5cf70f954d21a350930e73ea9ee9e03fee8e798f8aafc853688c5c662a4e7acfcf25589817cb2721ed5d908ce6d613aa9561f356f413bc8a9372e3f35e4c08c3b550f76483a68cce697238a81a98e629fb8cc629fa5d1f75a7cdece7fcb6c550f4d4fde4de6d6a3d167f3cf8e7ffcb82e4bcfa4ce73522e9f0327c57e74a4bc7c31720d254b95c9339cf7890f4ba78de4ecb6c572a2acb8f32f1f3d67e0b81846af36a579de87709c3f188cf2ef58781ad0a64e5587de41a4287ce6bf09cfd1)))
(br 163
(pk 8 22 0x33a93e4a69fa15ca51731cca9ca2b2e5f848e68e39aa9ee090f8a62a9b1313545a9cf4316ccd95a6256d5261dca398d048e683dd1cd3c0b4a7b97e169b1884c97e99c42674c4264a18ffdf4357e794b824cede4fca826b64f76598be856fc1218a389a54929742030b2d93391f1cbacea7f589749675ca090d0051c3e23b98d4a673f9c999c02ad35712ab26de2381802bd378c5cc937e3516f758e674ba4affe8795d23d1bb0dffe2a50ad0caaa2267d0d3ef383e094a5fa78d53f2527da5d513572b1c555f764a60bd5)
(br 175
(br 203
(pk 6 18 0x569e6f5fa6fac152b6a547c9c85cfe2bb52b52cbf5d24fd5e8ffab8982c570309fc1ca7)
(br 121
(pk 7 23 0x2de45069ed52d9e2ab7285634264b04bdd77cd66a0b0eea2ab5ea7e158df21d7d049cdef327ca4b8ad9c25d6aacaabd4fd1c2b67545aa49130695412bd0ee6ad7b4c993b72bdd9d3595496de6183f0d2bbf30d1f67544a9c66c3f4fc969151553743b8f5f4e6c704956ce356b1cd1c731a6f0aa0cd5b4dee72b17b224b4f0acd5ce898577eae046ce972b03)
(pk 9 25 0x388bafa46c714e6dd9048a996ce29e771add9ab23abbc8aef7664edc9fddd8c43a6edd97dbf1bb35c3cce514c8cdef7bb647158a9cecec7c6e0aa9d2e4779739cb5d389dd95b8aed6bac6e67a370c754d53ddabd102c29b9e887cab11938aa526a4d856f3411fb91b99df2511a2baddcc0b6b12e271491d36ee4c975113125bc23046aade270d4d7fcbae66b6714dee4ba8f90a444f3b1c3e11fd03e34e9c4efc848f79767358cede79278f81aea9b715242cecdd80de0e290989ca2a6732311f554907de48e569d9555e61707f2e985aae756bdea2093c85dea1a98452e555a8b552c72dd2aa7f2204b793f57985cde4e1d1b6ce1c770273a0994e3115b3a496a875866f39bded629bdcdeed88d36f4e50fb501b5e641d86474ffc8472be7069cdbdee5702795ef16c8ac925561aef6aa987705acf5e9bd9d188963a4efb7fb4e23d46aad6e424f399bce70dbf0981f2708d34c42e6714ed0c754dad48aa6d8e0f8ac7a53b55d3b8ab91f6b8b)))
(pk 8 30 0x2e36dba2d76c26f77bcce4fe5dca792a9b0953f54fe6d1515ba729d5c57fa0fceb74e1f94e6edef2b1d4662a87c2b53154770e7d6de12c9d3fbdf687ed44e25e6127a1e1f863cefa53a764884e958579fada922c7e6a72a5834771cccf183cd83e6a7eba7f761cea7b5061d138ccde317b93dd3a6c678a8570fbf1ce8b4bba70ff6d69b57ef76a9fc9d8cf7d4992e2755c9334beb9449b7893e9ceb4b4919844f9dd167f6a89cd5b70d5f))))
(br 176
(br 125
(pk 7 19 0x5c7b49c32472512adb6983ad673c3e031268b3639b788bcf37b389f1f34c8fa7a7d7e7334c4cfe3d18a281086159bc301c0ecdab81f6d45a7c549fd337d10c3bada27f7b843a8c5678cd32aa907c06676984fdb05)
(br 116
(pk 8 26 0x13f0749c9f2b5319866c1d8e5b2ba8e27e03ef0668950ac0cba2be3b514c93010a95adb1ca9e5d8a337396c95a7c8f571880e69b44e6d2b4f82c06b3ce64fde8535502e7e98e702c70cdcf1771452b8c42749c33de36b0d1d25bc43cc9324c1a681c23cfd9d274a6ad0124496a34f8abdda9374c60e665b673045cec311ca6f73fce67a2a6a2930e2c4f8f30c5da69f1d00b7cd8a7573565a885f4598c32dac3f7a7c621711b8568d159e661e985777126cf0af6cbb3280e0305)
(br 197
(pk 9 33 0x6b6287c0fcfdef8a9cca3a69b11f037402eb4be2b36b5096b489966016d830adfe63391125dfb29bc323e7a4b39d3536766e8ad6effabcb302b0ce46aff258b883035890673c7f9e09f684c1703cb23eb739498c4132eed0a99dc9bc4ead73946e04274a5ec5097ba27254196dc7bad9d568ae1457e371139cb7429ac7fd939e8a5dca47a58b52af274d4f3ab4d4db8ac86391c8fc944324dd96c22ef5a59742add8f82851bc7cd9b4f28b9c9e328b05dfc4d84629a929350fc7aaf3992cfee76da303e0ee218d5ad1f199cfb6e8d6ac9a5636adb25d689e01da0a8b00996563d63ab7ace5378f4d2836d499d63109a28ce9e5d8f3ad1cde75951bd26c7e79755e598143f1eba737b1c54bbce221bb0ad9d25549efef327db013c39db532a8174c9a359269b766cc70169e1f1)
(br 99
(pk 6 31 0x268aacf09bfe92499a4628b51a2ab4d454af5c8ad678f7bd77c4e9f0197b449586edb1c229948e9b)
(br 158
(pk 5 13 0xbbee7a324d1eff9c31f2efd6a44bbf961700bf977dfe9f)
(br 98
(br 124
(pk 7 27 0x7e57d6b739711e93c0bfe0392d36d83bc2fa7c2e598c5865dd2aa94509ee3c22b1f12e038135857ac2fab84493003468aab2bb3a2a6b19e0b23bdf0ba0eef81f1501c2e4f4ffbc57454ab79a67)
(br 251
(pk 9 28 0x1315929ef6d2700d19cc76db3a289bb8c4f53452b90c0382736e1c02aa08a4c739949b75952ac26ecb59da65132ed2b83bcd49536b3dcf2af2874565c09c7b847a690884eb3a2c05c4566af7c19426708d3eea69c6472719a7147c28957ed13d2624e289cae2b1f0ff53228899c03370641971ffc9b4b87c7be7f91dd69f61a2ae32bf2a0d9c4fda99c773943bcdb329ca931581f8f3fd1649579ce97c32e203b4260ef2b8a64b89fbe3d1893f6a9bf710b361d2a9532720c9e9c6ff9c7df2b8d6933bb1ca195359ec9a6c4f1124d5481f474a34bdd67864530f926571e8d24b9629cd8c4db86475524d81f8475a3e9e8a976585caec32a7be830eb69cb7724c9f9247a6daf25d9c832a31f7114866a972be3e3161aa986833381c2a459b4adb76c853257be6af9aa98f25a2dc25dfac96966359f27d172d865dc6b8f4992e2acfd1f7b844a8e29e8a17448e14fb0d2a2dee47d9c088fa524cd21773a65418bf8dc61a55ddb43f36b481fa3368c804a85f0bd1)
(pk 9 31 0x348f44e59b0cdb673a285c4e3d0089b0cb3f7c2f8454cae3e64f398ff08db6ee73fa7d16729320c3487c7a13578653ec6e038119cd2313fa2d462770a7c223df7c1799467599167f2748627b92b80fb3b2c5fbb83f39a8d863d1885d16994e4ff450be03a7caf449f93caef714c86542a2499c1fe501c4fe1513fcd5151601db344f3493628c7fe9b0cec1abf643fb653eff88de3c568b45059ccd47c8f327dfe3ff1e2f8579a8f9c8cda95792d2217d168b4401686a3723fb272ff9ac9b442b7ff38867644e2fb4e272ff95d1f0393e5df9d627122cfcfc3a7da068c07d5e5991e71f362bcb659dee2b9a51cf91fff8cfb5147bd618b9cb328a2d3fb44402327be4dbff0c6a72d1f4fb8b6a4eef9ca018aa328cf8973141bac521347b9eef8860cb54d3f343275ffc9e01dcae74d1104c9ce26a1908a8f6a5)))
(pk 7 21 0x7093a655526b6980527c3512520defa45ff278f4e6173f8ab2c0753124acb8c075520556a883bd1c53e54fb4d877a17d9d4523e944bef31c9dff0e79c62570b85f4fa3d16e377cc1d3280e1f0c7da0f8d95df09b3a85278acbd6724e5c5369a891c73ddf452bb3a4f765c43e2b9a00926560fb6b0d46e1e788f9f459b)))))))
(br 99
(br 197
(pk 9 31 0x62077e3b50f45aa1874e66ec4935b38d6abb43f1561e7465b7519d6e633377cf0743b80c94a72a3395794e781c29e5c3a879ad3b8a924022a9fd3be9b3a7780e0bc33acc3d30cbb6030ee8e69811e4cdde9e1c513d1f0c68d86539573a64fc92e47bd39e6740d108dee1dc66e5048757bc95459d2711ff700d1af97ad42b759b73a8afa67688afed193432179118068bea29b60cb3ed8aa76aaaf4e7d19b469ed472cf0c47154d0ee5b61a277bfbcc3038040efc6d674661d6a50f376837d679f3c3a9a99d8a550c8249546035111c5a457101dbaf4bf2b13888a26202519773cce51c3ad2299345c333cd8d671e7b9dff5134dbb49877c2aa4d3d15ff7174e5ebe1c7d67e79cc6224c7e568eec98cc7d24e9bc1c7a310b550d86330ee1d674549406274d9a84f7a736b8f)
(br 218
(pk 8 26 0x5e54454ae118f4ca492c58e14e038f2a4b43c87926289603bbe392a42a7249f7ab42bff0de78ce01734669f6ca21101c8e87869761686cbe826f41a79bd24938d55a119b1ef9b7fd3295454cece8adcf0d7f147a6316d2ecaaf2d59e8f868e40eedbe92b756191d362779e23974c549d85e5a99495868fa889de62c63a6525553b0886f7dff7d79686bca6c933e0968ac70e8cca776f9e1fed569b63e24e74543239e69dbbfe4a6b63b95f4359dda1d9f71139a69a0351675f4a71100ab9a77a046b66d875f0dd45616a488689b7dcd59df90ea110e9e5cc112ae501def138a3e4574cf79838f68a82cb35e95d868f8e5497bd1f16a39ee03b0dbabde2b03bf)
(br 211
(pk 8 43 0x552976c26b25a1e5992a45ef45b89b54e4ec661d369265ccba30c80c0123573b08db631bbe7bf968f7024bca19d77db36adcfee28b48a8ddb29c924ee651acce548ab11b48fffcf35074549406b728d546b8f45eb1b49e4afbc4ae8a8f499932a81c36e9864fe58bfe49a2dc4926ec3bcf471c93855028b276039a9cf13926472a688bbce91e8f873b53b9bb43d77c9325aaa38c8f4923ca9aa8d68c980e495c661c2d75918aa8f90e7e9a2f69cfe35f1b62a3cf7e2a3278635a2b111a7b49335a3c9efa2a1179bd28c62fa572786514c6cb2cc9b065d8f5d6159c622cac7aa30e93c557aad11f9e8aaf30eafa840624c7abc2203df83ae25e9a9e6fe3cced39b)
(pk 8 27 0x515ebc9a6dd52abe7580976490889386afbc909382b5af769cd8074d95d1e79d32b44412f7976748f9fcae11012b04ca72ef9e63976512704ebebd551cd86019b0e937ee27b8a6c565431eb30dfc478302d264d88805ff7d69819171f1a1cdc791f8dcc357bf073e5d9ce66ed559315247d9e73d259d83a9bb451519d54da15e233b936cfbc1cac41dcf9723f5a4608fad1e59acf56a3ed0db794eb47c0e1ad55ef4a75f923da92e2208def55471555a0233c7ab989c928a56e630be5387e0385a0324df47ae2112b8abc9a6e75f2be8f01aefacf2ec077bc8e69f599d849ef2f4457d24ad9725357bd44ae1115247ce91492f21688fb42a2495fb8e6221d462ad3cfd2bacf01efc30e8e0901c2d536435e5a24f915bd1aafc3a6733af074bfbcdcd))))
(br 190
(br 71
(br 125
(pk 5 16 0x46af3783a8bb20514ae356b3a07c8b9d4fbde69b384d1c0b511dc2d34ca844e6bf)
(br 116
(pk 7 22 0x73f0727cadd013c1c155a33bf072b7d0aab80c6765647579a28757d5ea99ef7b890dd1c61d5569f8c5cf7d7294d5a2d0aed0cabea0e3995c3a8aad5e83bc0653bdca6070ec18a5d95b27f9a5838cdda2aeec92bd30ead7b91cd6cf0dda4e993e8a02e7b3cdf5cad0c8c56b51509394032a8f04a2d1)
(br 224
(pk 8 25 0x855e826327eed30995b3b955a7bd1c54abce9cc056a0153d285373f4e2a3a7d3bd0f686317282c227f80c3515d90b483bac07677c1c13552ab238c4e6e29775ab4ce121189e1ad482d6e4bd609299fe14dce562d13c0e02b991cf7e52d92a47dcb14f7c6e0280e2208bddadd01433cb9a9cf2602858d67ce14a53224677fb4c2746729cd14261dc4b3f0be3d67462faf072ef0ab63c6dbad323d14caaa7940eff702cf5c5babeb3b01c0623fe5aface4cba6450936a8f0946a600c2f3a20fef19c5a47a3ebb6c91f23e9e34892b497e29f3963c8933a06552076ea1691f7bb3b4c675304e4c3d3431a23f2a5d0a20e12bbb2d967511b78989cfd3ec8ce561f)
(br 233
(pk 8 31 0x15b5202e7e22fa615187ed8477c16a271910ad6628f8c3dcf2d901c161d159f3695f3a41ab47727dff7411b895a443b84d9d51b381687e1b74963cba2e4ba7dc7943612b1898c67926a2112585cd68f2543fd43395a7c2e113fdef510592a8d2e5347e9817bb1473f4c242b85eeb6a4487d19fe70cf9077bb4dcca37227c040ef1e9f05b69d91772f3a46eb4c1a128a7213fa277dd43ca7099fe0b454bb9e3d0b87e5d59b9d223fe7d44ba958e535688da68e150ad9d140c358585d229f224ff0991da77a7d00a57a8471294d774be4c987b375f4046eeb413c44a570b36e394e3d7b22e73f4c0bbd38c889256450338bb2d39f3b20b721f)
(pk 9 36 0x455792d3c3f48a0c0497eb00d135884e6d44fec8cf1e518444f052a4b83e78739f084f2756e0f9cd464b4ba479fa63528ae330fd15e9e022e3ad3df42e292b13cd6264b83e6a028d29ebda4a5307c07352b0d45aa328efa1e73fd0d70f3116e2d9de09239c794db9d03f1445e8ca33c8ad66a8787e9dc96732db11057b52e47d3510229e1633a9e3be6c3d9369a9b4ac4cec9d9450f819740195b8f5b43088d3a89aa29508ed36863beaf0999d0a4bda2e07e3b8e5d90134dcfb5a1b58541f5b664f893bc0cfa314b8cbc987e28ce263583f0f8f1c5b0b1c553b8efb521fb4dce4a878c545d61dc33c2e8cad19e1f92a1ee739b3a1373d44061749fa873726918b4df514fa3f215185d2275b509f14d6910ba8c5f0980ef4764051e9dfd495220343c8e8aa331bfcae9f)))))
(br 78
(br 197
(pk 8 29 0x39e4beb3101ff725b2c8b46eb02b3a2a2264dcc47f3c7e0eb0f23d283f1a73925a3e42ce92a2fb21723e065d0bb51934f7383e174535023ada907dce178f458c5142a226aa30b3b203693c9ae9947440239d150f0cac98cdd6313b30a1fb4ce5971ef203fa3cf58989e8573da19268b058456ea2560b5f426ff3276ebd397bebbc06f785aaf39aafdc128f326d5d60539fc9771f9d93502a2172e9d9023163745a29c825e4d54634f3c2c0fa2abc920579fa2110c55b8a48b16493523bfc47beadc93713ffdce2d261d5a72b8f594e490280c8ece35d31a8eb16bfc77dcf7b93d6e8b69958ff1feab0481699cd1ef7af43ab9e4989ed)
(br 233
(pk 8 25 0xc4e44c07059e63e097b8ab23053cf10c4ff9b0ace45a5708d9ccbce82991ed2ba7e2b9408e8f969825ee0b2b8159d33d187fcdbeb9514bb6d0288857ef15ca83e65a3f7a47cecb2e3ce76923fcac6e3fe8c7a2a7655ce293686275ef36370143cb357a3e2814eca2e7c73b534797c4966c2bd3fd50d22ce82ce79f01458d853ebb33b8a65a8cd25772edeb22cd24ff38af1e310bbb291391f946e2ec893579b1cab64572302917a1f1343b3c8ff7326962b0583291fff0b9c9c644ff1139eeb2ae29c9d99f2cd5a8fa272a3dc42cc32b2f9fedd08c56a303)
(pk 8 23 0x4734d4dc2f714e6c53e279052f5a7ca097bc359b01bde1f09f3641c8be6b4cee7b3a47c533ddb551a2c3a874458f84817699cab22bfe1fe4c0380b9d338245f5b8cfca39dc76f64e70beb0e5c9f5a285df4ebec94c1f27d6e51f1dbee7105f8a9307afa8b039cf45f72982c0a220845fda59b3a0b36d6d1bbb55ee2bbb2dee7bf3c044f790be3f24c5ddae750f886884fba1f88917e9f5cb1e2791e8a17f94ebfae2ce73c07b2173ee9b926171239c4b6da80cae115ba8b4cac23299148bd6710579569c53b2281353ac079f29876e99da6a27b8195ca85182d51a8ed70966112328f4c066704aec92f7af44f82c41f699c70f38b5769de518894d6e49ba8f1495dfe36bac9bd30ea460b3fd3e317baf4ae8f13)))
(pk 8 21 0x18e032b67dee4e8c48f8adeee7bbe01afa2d46e78bb5fbfdea720757d0eeaf7f83e9f2b956ce0519d2bbf0f870fb508c134ec41dae9ed0d7a619df93a599ca14962e6a45d83e9d8ace53ee7a789fa9ab494ff9b1cc2b3f1099db485ce9cc47bf261051efbbee561884dcead4b2ed18563bb94576ad3eb34ce658bd4e3ceeb14da9b6fcba541615e7ab41f67456030bbfe220b5d969937ca64fdd868e619cdaaf2c73ce82de7977e3e9fba4f0b925ca02fa6704b4ce5e7aac3e2cd362633955681f42856ede8fbea177124aac5323675a9ce73b52f4a530b437a93c2e4904b9e5b374fa677e39beb98f)))
(br 197
(br 153
(pk 7 24 0x3ac22d488a3ef227c75fb4d061f8f48a626939abd3b92dce3acc57ebb96775153ba0da69e08ea464cc70d1f30f69a7cf09f109f15a63d149ccaa5880cd29dc96e70b3892b539ebb9a53b9cd063d7f1aa2bfcd493d127f9621f8c47a03e9c52038aa1e9decb3f912af6a5ce4b39a77062ff4e817fe18b68d)
(br 78
(pk 9 26 0x2e0bf28f7f89ec28fa778f1eabc84979c170338f581475a3cffc70cc3c6e4b39f3a0b950148e1b2794abbda62a6d422a819864b366759cd6282efbc7ed39a1ed34d93bb522e191e177f862fe423ddfee5699156df3c55c5fa019505cac97ff228a71e263e83fb4067231155df43d3babd45a66ab70992d6236c55ddc62c0f8fb1f36baf201d5201e981494524b40fb4c551f1f1661942b8647f28ce2647f8a2ca75be5db7bbfce61f976882d55674ed87c0a73c5869cd28e2af3a732aaf44643d66a07d2cba04b57bb0c924745817945538f5a3d8ece376f2eb5b83e6a42f75145958b6d157ba6154f5a3fe45d334eeff1588da61d4e155253389ed020133ae3b4db44db86137ba2c7ae78c5364511191ee6761fd212505c0dcf1fc648f0bed029b63e1d44ee87f384c2fff23f6e6da2718b4986ec0a150f2cdff7115422ed376ceadd3bfbdd23c78a6467b950e98ff223fdcc404ed4a5daf167368b259174c0ee9e1974140fabc3a6df70759b029c74c5496220ddb3af76c2a37059d85168781712b1e73b33bda8f928f4e71102807eb4ccef0c0fc095a6c459de59a3e020933b0c565df1674854525db9cf1322d43eb4f)
(pk 8 31 0xdac356aad3f0ea7f2dbce8aaf516c9824966d734d8f4e70f97ba63f99866bbf863e1c55d36b177683e0909efc0736818aa6fdceb698c8139cc4096d214fe1a0ddaafdd19b4cad2787c4f6b1a6ba27dabf531083e312784fdceb7d9be204f7fb4ec21d57a6b43c87e18b83531f7bed0c8ab7e5b6e7a2d46e25f58cc08061ed0ceb7f4db0c2c29ab40b9c54feeb274039315b3a6b4d8c5a8735f802561dce6e745dd729aed43dfe3f868a82d0f7d4d9a1a7962837fc2e4a031139c6aeced5d26d06dbc49dc5b777cf8714b0ddd92aaeb9ead2efea5931261c62a8ee7f9f4f5c409d66981878e70217c31cd288e675d75b9ead14a77b0ce472629b3fd0f3fffcecb944e1dc54e7e99ef9dea3713ad4c290aceeb5f8ce9861e33f134dd99b4f8f)))
(pk 9 28 0x1d737749bbf27c458e8f975c3ef92f86d3062324bfbe0727e9dd1f5513a75818326c563c9b5d2aa3ebf28f0c8c9faf8c797418843e277e26acecd809d7f326d5caa67e11c598f1e014fc0c9b11b4c566326e7e034723c189fe7f2baecd91e19368347b0c9f03212180623c0d1d867f8471b8071f243700e7baefcd2e3b2dd0cfe8f41a8cc6271145975fe5d8f8070fb4df403c6e49cf326c1161ab4a776d8ec6e995a655aa454ba32d1569b3b2e94a609c8c11babd1508cace87c9f61d7c0151b9e06bb7e2baeb4fe977ac038f8bbdd9734dfe124b91fba0a71a33fc47219a42e1927a5ce3a1baf0c842ba908cc4c31503854249b51fb9464f5d2c5ff111ff63888ae7c9b119a46217d2e4a9fc7936bf21189fc689fab8c422f73fc119f1ae3cbab666cd351af40773c124721398691b364d315a7c4c5d118f854040c359fa7c11d0d1f2fe3f3a5d155dd964b434c68f8442fa5c060bef))))))
(br 167
(br 144
(br 124
(pk 6 27 0x3313b4cd5eec1d2b56ed11a5cbb43c94546793df379049aa07454dc4a7f429762357129e89e87b1be89526359f)
(br 166
(pk 9 29 0x790d67b47fab853f090b5ef0ea530ac237a97cb9eeaa69a39e46d1f0d16c927ea5a773b4c1af744b52534bb385eae37ab436577cb25724c95baabe7b2723ee7a7639fd5a8e70954330e6ed3e49868bc6f7b5b2f37e2fda51621a29bb1890abd5f0d30e49bc9a8bee8a619b9e037ee72523d9cbf2f14ee997dbc5317a0c73bf14f4d5f1386cde672189d0e9ab4d38cfe278f8f52b73c05ce8fabe4a6f0d983e39ef2faa21a1e6494fd1f5dc664ecad5d8b29557e4b3ceeeeac87739b2e6e72ed162bf24eefed483f8f91bde5ff28f37e70e1d49d8c50bdb4b97eae5d7b2fd54f24e1b2e8f6572f6706b9d1f159efe615bca385fee7a8ddab5f30db489cfe672748e8b658c4565a1dfb213bc66b3d9f35712dde13ea9f32ee7cba274ddf90b99c6270e9f2cb1b9ad161b1a046ea4efc9fc66971fdbc3a99cd61b76c56f7138de3d95dfa4c10d777295cbcce2a5561ddea42e72c8757bd5a4976c36271cc6956be0f)
(pk 8 22 0x2ee9f2cf551f43e3c8f0241a485f348ab18ff14836a15bf11cf73db397a6cd597253e92ae94c0792b1acf27b4cd3972ffe6f708f2fc8a64a698946de55f6318d9cfb7790f3018f47d5f2791c89390db199df4541e57cb848299ed8cdee7ae8368f1e738be29ba40db3fd4b83163f28a9b9b88f631bcbdf47d2f0780ff9807fba286aedf85efafe9b4b83df5967d313d8addb0bf52039d28af9b4d75679972fe4f981e95265fbcb52f5279c86a3e8a57b52e557c076592d8ee1010d5f97a13568cd4906c63257)))
(br 209
(br 134
(pk 9 28 0x95260203e25ea8f4627f5688e05770bc5c42ab92e4cba122bb766b8f248577e6a8b5798e6bc89e3418a762cb29bb9caca32ab50f36a4fe56cee032b4c889df9fe618da49c7752caf12e6edb624cb3d388e5376d29e4b29acb3583e6729bb6e5255fc78b72ff73b6ad7b0a754219a434fe1f8b9163fb764a590b8c4d6497ba44968f23969c089dc9614e95f8092f8c5f3008d00e4cb28b16495163f19954825f34b1a644f9a5a1b0e4d7785d3ba2d770d48955fd5f6808735ca596922c6935245dfcc969e526792714f55efb467a1e02039293d085ff4139bdaa9b156c4fe9a2cf93ddf99d7765a14af472cc951e3d3eb1cf82ca54d37c5eae47f964c34b2d3ff24ab3def310bca93bf38f26fd7b9c55ef72874574a637cc7a9e11c184e92153afcf6c854a18aaebb68e2bcbcf28e4927cd84e49aebb7aa2efe9960c7decb3d1185fb141b3b2d941d9ef989c4be2d728624dcd6d577d176c98484f577e6b0cd2e42938bdd6ce428af5a2f797bc3)
(br 116
(pk 9 25 0x9d022312770c3669be2f479a4331082f94857ce34accd1a43a63b40edb235e5fa3697ba7151e80e8fa3f5225a7c9cab9b451061a8b10c418ebf9879a0eea45e9b37d1f2cc3649bf515225dab805b5a95dc65e41fb52c7592ed77352933fa6868922210dec046fa444e4487e8a21a3e9a1b96e5dafa119be7376c2a527c88f39f99b1fd34edf90891da6d4ad2a6d576f1fda907769a1b7657c3c0a8f0fc5c5d08b0dbb27e2b196aa8372f9869d0bfea6c192736a589d9f198aae1cbbed4a7c74bbae3570876b7b4312cbbddf0eef0d34f5834515270ed423dd1151da6273d8bd4c9ffbb95db1a9520d5c9a2761e5f126c34fcd9b5bcd3fa61b68622e7b6f8184190bf0c579a4fc45eef50383323c5d97c37689a23f4da84db3e0386edb7b69a1fa470de339ce72795452bbe82ea8d42d05495a38d4aa3de4e1cc3993157304b941a170752b27368ad5c6a27ab0666ce772fd2be28cc0522a4d1e57bec7c55398c5176a2c8b42029a1ed9fba3b6dbca5b35e5ddf38671556231398ef1d2bd96c78332cbbcbe2b8647aace6f62a92661df5e4228f6f063b53e8b6191f6a7a70124cd38f2b83ab0caf9f37)
(br 197
(pk 8 29 0x2ab1c1d76bad170c8bb5374fcaa1d4e66f419e3368eee9ceb70e626d2902d5537aac343aa4c74db9fc8b5bb533b84996768fc1d0752fb4ccd4daab0e9a9d2293e6077d369d232d60a4acfe8a14b946722d6628ae1bdc8b4de70d7b7ac35ed6a2a9872e6f2f2e9ec35aa42eb3a497c7bcf471bb11f9e1fb9c67aee2f7d8f857b76d843ae735a287e30db0a7733c9d4f0c69ec74b13a877199ad968b17887526aeb259fc0885fadaf9b1d068719fdaa7d9de4ea7d173493be774309edb27b9c1778c4bb55b5bb8f84993b3bc7e6a84eaa9430147c772779edb5ac4de14d7144f4b8f)
(br 98
(pk 9 31 0x96eb1a1139ebc6754a691ce2fb9684aae6c2af4b2ec4bd4a456e7f369cad4c29fd6e2e2bcef68674a2ce75de832b80a4491c37368d0be2c2f9881121a495e8f8fcd23e3641a934526abd3c0d1eaed082ce3e6a7d861b28fa2b97e81a973a4071e8351f4ef3a45554ebc37d1785e69ab528f4578c3225886177d2b95f15770452f89b86627d15f0dcf455788cada9fc789273c79a844ae4e13b6c7c1147db52eab498f18d6864fd502f1e3498a7c35f432333e8c52cd5107b55c0a3d0c7e9d218b48b4e116d15c3e8e8b3551f36b52ba595e4b148c95636ef8ce798f599d3b94838f23ca8553b6a41a62b768618a588f172c4d6922fd6c538d067b829547a27157293e349f2ac4464193614b368643587ef1129d8621a8302a2d5d7647a785d8d36817b85cb3014abdb5e213d017e864916a57a5803b4114b5736a768b11c296b3e4f26db44e578f1b337)
(pk 9 27 0x26e3d0d26cc3148b4aa8a2a2f477d2291dbcf70875e4d4a4dd268a02cb1ed9d1f0fcd6276d8f1a9ac546b37250489c3b5665f3757bd378f1504a192f47ce68538761f9090bc0e0526ece1d7baf99711dbe378acd40a6f8e8ae4fe534f844a9f157bd1f029386bba9cc55ca6f9ac943a27ab8f9a80abc32f78d425f4ae236993d1e29b58f4df0d70cae549af79be3647986a6429f2713795144e8fd49ce9a1a9713815b5293e1b6d6f30cac7bcd23c9c325eaabb6a84e6f04643866b3733a6b5206cd26e05771bf86238cb527bcdf5d93bddfb4190c5167e05d51a9451891c7ce74b15e4701dc23d6191864bc473b787363948dec11c79249bed0e9bc11a38c8349b8c85a3d178a8acde4f93aad687a47fcb945519658921f3381437e847f7808d914dad5d3833d6d4a3c1902090a89c3a7a1e979eeade3)))))
(br 105
(br 116
(pk 9 26 0xf9a99860f6f877199cc1a8e0df39673f581aa62d32e7c6f8be1cd9010b48cb30c98d4c9c5df6a4ae98654cbe791398c8c2d3398a954bcdf6f15576683257c7fdc9b80f6fe4d1c5a1dc07b9ab5a91fcdf6f12668496fd32d9ba37978df553dc9c0787533da5b8f67cf3f4f991d355c4883c0457ada42f36873ed8c535770cda372cda6d17a9b85db398ab4997c9c24a3b79373336fbbe9bab1ea81383cf66faee181c9f1d32c916f047496907a3efa37ea9b6bc236762f8e7db3e37c6ff9425bcd355f4865b2a665fd31a42d0be49a7e03bdd9647ba5d66c9e48e5337c6fea80f551a5352574665e2993d9e6d5685f01c3acbe6dbacb0508e3230e37dbb5431bb9b95554ae94d6c8464fb49e2a8a828d0d4c0aae17a6e664deb0cc743fed1bd567cda0517a7cde317b8f6434d0e9b5095c67aa0c926074880eab1d74fe4f2d9316d0c576429dc5d9879a6ab1be603e0c5db364498c8dddc66acf854742b3734caa1d4930e8e68e7f4eeeb32fcfb78b3d3456bc0716974552a7b0ab7b543d2f1980e1d00e0f217387ef)
(pk 9 36 0x3d42f0bc2f7f34d2506e734d1cf56f8a7169889c7a98b5508623a9db551507c69bb8623b38633720fdc94303dd68322473c773874f60b8ca4c3cdca6be6af2519e5c2d73d5a0fae86c3a37b7c6999cbd742d41be66fa39a7db167ac04d4a6e38e5db6e72bc921b07d74df23bd89c4b97f08d6f519310dfce470eb370bf576833aea3b2f99d495345e25d52983e271bbf229c1e9b95768d14e37baf0fe8b65244e27fad2e8e9b8281d1a9b99b24202fb8a9d22f068ea310c435d67f63257d2ac7c53869fd6ee730c1e73dd11fac0a2715573ac6f39a50cdd8752a9d7755a857390aebb3c6fdd452188b44e29d340f25fac54ce02912f1ac74f50eb7d37c301754fa6713a063e179363eeb03cc602fdd4a7892baad57998cdf07daa1d69846baf52442ef518cdd1c9f18c3c6fb5b5))
(br 40
(br 166
(br 248
(pk 7 22 0x73cad47277eb6994cf51d222e7baeacab2ee3e57156d4ae0f39ea706a511c4e5e34c2f97312479e18b389dbc169dbcbc9f1d4dc9bdd10cd3e7df9cf17aeea965f32ec93f547d8e4be83189cee9e6e5a74b9cf21862c67cc36283fd49295cf52c8f54283fdf252aa5d6e4e91cae44a0d8e2e1543e37e37d539c5e4ab79f8f)
(pk 9 24 0x1e4ce468ff510d37bad5038cedb12c3e5d4a53843473cb980235ee27738ce1f8f84f8dc234b80f0fa9893a64dc0f47cfcd310cde07ab6fc674b8869fbd4c45d2194c11234fc2d0d47c6feb1beff9e4ddce73fa828d2724be1891d7ede8311d5d5e5d80f1a03d28b6f54bc0d0f85daacb2e809e5a55f465d1fb4ca32bcb82dad1779bc52fd564e24afdbcd510b797842a60fae814432e57378bf943322cdcf19371bf9e1fd6875eed75ea1a25bb6c0a6213745f5e79cf49b1d06e5138d535ba35e4860141be6cb07c837cfd5770b81d43e34f51f9bc9baee879a0d97c3f7ccc79c1a1976cae0913bc97637a3a50063c470f9a1df9282e9611cb90f33b6d5e573103faa47deebf2590c1f9bccbb847751f39dcb54ce5fe38f2de4b88d69460a571be0cbf2ef77949b91fce4e08774bbafdcfa356a0fdd8325723815e402dd47f3b52bb1375ff3cf1ae89cab5f39e9311c6294bf728ce4e0f2e92e8f55f91391d7e2cabb853b93be3b54edb2f0b37e498bdcf33ae95d4c5f))
(pk 9 32 0xd1e97b9d228a219c86aee74bb6492b66c7ac7e59fc2f2a9893dbc6f8eecc383f67ae94c984f50c4463d15cb2e0be3d309fcc61785f049558eb7016993d22493191e21dfb9e7f6fd48934227d8e7f57c34c6736f4a3d5cb393623c472c1b74ce2f39d53d4144d9af3a2abc6fb7822a602b180ace59e349f433717e020af992b9c96f26a658851e7da624d4c4f6a58cfa7a02bf89404747497e932173a2fa93ede4518d1f9e418f7ac5dbf05f4f3f92c620da13e90cd5728967f18fd59e5b3ef394741d168f4566c4259886cbe715fd527a52b538de536de220953dbdaa691eaad0602bf2f19126bf0782ff733893178d13afc498bfc8865c6306c783c4af733ea85ef2424a9703daa8e7d32cbcce10dcfa364d239e3dd2d511e0f219e52a290d784fba0a318c40a4e9fc21b80b965a719feb524a976a92e6f4f2102319bc0f48a2c63027f0290f580a43471f062fb8e834d8bdd6590d27b54055f01536e129b54ff16bf3381e4757))
(br 53
(br 222
(br 154
(pk 8 23 0x33ca0176d18327aeb063355cbad3d50332e53578748506542ae59b823db0a86337f20792422cf323048cce6f78a8752766a07954ae4757d5ade3de07a9dc2d541954543249558f3a6837095d3cbcf55595daa9b938925d096391c66974fcbbf34f5f273151e9e5bcf2f52f7d3ce9c7914aa2737b945e570b2532f24be609152783c472a92a275dd528ddb1d18fce5998dd6a36d18c1916f2da9b9267f5dc6424ed0514cd4dff6fc4f4780f9a2f67)
(pk 8 24 0x2ffa4983ebf4d452486c963ccbe336f24c0f7bbf283729e58f1f09e32548a848e0cea99c8f93a8c4a17dd5727c14af1ea03cd2f1755d7fca4d291885e9b8c9358c9bd64d3d06c430a9c8dcf5f825bc6f6b129bd2e3a5dd1534968cfa9af79acfadf1bd2f389ccb2a7d065bd0854a6422f13b1d3754d57d5d73e3e226a9ebce72aeef25d052bcd3ce3975ca1929bc8c5ce9404ae8e93974f24e420f25c85264d2adca6a53e7198af1ed329c4fee9adf832e73702492e51192d7ede23824365fd194cae47d9cd30ff3c4df54d6957fcb95a611418a6aa39ebdc8f20fbb883ab967a49345957671bde5db64d79e1043f2577bcce933e38cf8dc2cb78c93f273c89d2613ea97ed))
(br 248
(br 154
(pk 8 28 0x5d02864deb645457298d4a4de8eb3c4701ebbf24ecf261d2429c9253f2ab2ab940ae7217d2beea351aa383f0675f6c5583d9c27685f2ab2f2acce2af24e09cae46c6e05150166e982269a56c432fa3117833ca8a33ab936be10e6e758bc1e9e091799d96bbd7769bde9f94d0673bb6c1790d3d8debdca57c53f8894a2a76c44bbe69e58c2f69ae99ca7f427d51aa0f228948e68a87e7f578f1ebe45e37f5aadaa1d2a85ed4d60287c85064a5733e395ea345b9d148466cf37be4612cc4ef20875fba98c62d326f67844f7a484fca0efd368483a57cdee8a63227e6a55b4a627796b75d5bf)
(pk 9 25 0xfa94f335462a272693deb144d1137abdf37a8d15d35fc8ff7a2cf204536326cf8aef7d9caf0f49abbe4963d227949b2d469f3189cbc45889bda6913a45e67013fa3974afaa832105e1211155191def41df804029ef768a23bfb2d5ef500cdc4ac6a324d3e0a1bd751622af794b887d45e0ef5823aa6ab4d2608df81337029378310a0c08c977beb55f3357580a2d964263794f83c4e8f2bbc6ade68e71b5e7d6312c889f166ad180a9afa29ea8108627420fd5c6f03c4ef748a5c849e576abada9319797534a66b3197fcf39f8eeb02a45fe3e5de29b9e0fc0d592f837de8f83374e7a48e92f0d383f349469079bc73dbc5da3970be449afe37b839cf1d2ef3726b6d9db6378fcbb93a0f0bd740f5dfa73529a04470de7045349aaeeb0e9a81ee713a4e0f83f76dd58f20f4a620c7d5779ce35f50135ade0f8d07e9314f1cf5d484ab2a376a53f346f189acdc6f631acf3cf1497e783f01f355e3c8f95b1e3393a5c9b75ee19d53d48e8fbc824f266c702aeb84591d1566a6e07425e5cc9b9a8cc3f39e9892f7b78de557bb56815c2537b825374d0e90c497094c4609e7dfed))
(br 235
(pk 9 24 0x3e8cb07c7be6e78f2748d31cdc637d4219518522a479f23e3a6eacb178aea906e9c7ad503c678bcc7ef2b87f7d8f3545a451f27c5ebf3545b9e34572a7d1547d5faa06c7f93dec642a39a18e3c1b1f3edfa8c844eba3fabf28cb57998aa5cd51522d5139c9f7c8651643ce3e99ef541be64714a3e4ea8d224b210ca2cffd647ce94d0525c3fa465c1adf6ea2b96632b8afbf8890eabc218d8f51a2cc734cb10f5429ea8a6363e7d4d47d08fee725c857e532ecdf9e2ff79f4c68f9ac19178f434c68f95dba98848890618cd26ea83b37169ebc4beaab8092aa357909e8b4e322f03c1d0494e556aa38cc3b7507796fddb0749c9b81fe4bb63bd47be58dcbf3573cdc892a8c3b90e8af9b06398f01eae03dac1f1fc64bf72f6cc6e4e4892f1414ba9a53aeed0d8ef14815ba9ad8e2f3507f572c2b8a84463340f0151c323a41ea762b37c8a64e0c7ad08ab977aa0def72925aa47152f0bcbb4189d3703de6fcf27583fb608a5c843e4303e2b99b4c2d17a29cc55eaed89d3767c3)
(br 261
(br 154
(pk 8 24 0x246acd6eda8c1d7944a2bcd1cadfda8336a0dac8b190f92431dbf2e039281fe46b2a24a7655939aad30ea83150c95caad0cf3565e17846fba6276f13f7af913ae8af5839f99a45b783e6b0ea6eaf84eeb07a783da335ab53e690fcfe497bd75f40f73b500e31bc43275ea3f0a52601e7450ce6e00abe372efbccd063e67caf35a7935ea4f35b2dce0fbb7f63c9fb979597ccbff5bc9ef2d1cc3bc9fa99cfc2168b4e9211e9906545dcd395f6e9ca3a07794cccba314ead0e925c20529b946f63a6e9ad4e5153307f3ff785597c9c9a1d093433781fe49a9b95c4255e412535d7d419370790efc0789c5407cd67)
(br 166
(pk 8 25 0xb437c86d7e272e3d33a71d4d34c83e79b852622740f13bc1da6f757c3e7339ca40a83314fd46779947371f0ee623b611a72eed46b5a0c46b5294afe9c31af8b6469291d164b6a532afc0a78d718fc078c53749807919db69a03d2f1f068cb540dd25ce59f8c5a61a732e8eab507eec9a7ab9d473729d8ebf69929ae285b662de0c92608c44df371bd5c351f1a6df7fcf25c0b4522a4c43f7395f73f2bf2486684edb41823f2de2bb3b1b8de4e2bf092fa65fea8641d4e60973b1d06e1238d2f)
(pk 9 25 0x6c949e13e68d1bfb617fba44e57bea92e3227c58c6cb4d0fc43638a5089e42634b9bee7cdc8b4fa385eeb10d9c9a4a0a1ca9ff4d24ae9d3e2f0fd22ad5b8a51693034bc1b9a477f1289faa63f980a47f90920b3e9b8642f6f8a4fa848ef9928126b9e697a7e1f9f661453980e9b93e84c60ca69093c95ef04b78a546271533b1c9a35ab5e687064ddaa4b5f333b9e534781b3383e2ad31e8948e3d17347f0fd16be6f0f4bd5c573383eed89c3a9bebf31bad2e6af242e718e7c1e3186b791a068febcde33ea9a1a6e4f3593a9ac6ad17f07cf8f2144473cd23ebc3f418bcc624fe9989d7387e944e8a644d57d26f5e9a9624c147d4f23fd40a6f48f59368c4b88c5803c7be9a52ef2eb254d4893a2753d46041131aea12e87eae479ea1d3337b9ef61258091ed61148bac0aff1f)))
(br 154
(pk 9 28 0x11e7f97fc83e497bc42cb80adf03ecf73a0cf39d907094aa07a0cd5efb640e3cbeb783fdb0de62323eb7d3f6982475d9e92f79ac8c4903d9b2795319b3562ac8ed2256f825d6f78b44769f284d539881e530491cd4476f7280e5541b54925e0c74cfe2f03d355f570a76f1785e8ece188153f271cde5a64913953c99ce64719924492313ad9ba75808df8dd77807ea7e053195e972196e9d421abe79f51480cd26a4c571ea74f225ba2707a6e9e1bd2e9a7f376332512e99cfcaeb95ce8315453940f0b56cb752ec7a6f188bd5c2309207b7797d371997770aeb20c74549c270fc922abad614ee87c21906460ff6c2f3ca698d77274d74cdf75875966b76d741ffa7d59e4e8868e3396e85af5278de620f89d153731bb6ce39d97fccfc78394071d42d31bb9b78cdbe4cb3f0288623a4ae834f7669375dd358ff4bbe5a658df03f755df222cdc24ba09271b49d4c731cd5d341242e7452a379abca6372f7d21794dd3bf)
(br 166
(pk 8 25 0x14e5d1f41865a5464bab868c40a73db21b08ca76f3cdc611c0abb9be090f80f2897ad07d71886ce7908d4c9c0794cde7221ae311a480247a65c6e5199befc5d8df252c83d2e359ba0c03468b3f39967bc868ae117307c738f86c6607fdc322700a3e7e2b9286b54d219bb84676db9dd255b5496f52181f79355cc32f74739c141a9fa8c699a9b9fdaa8a7374e923b6c437387536fee8f5168bb2f6c94ea375b4c476f1ca48d2573b7cf1e10f549b8d1cebb8f8e77fcf0e41e4d03c84321a47a6bdcc4e7e497e501e8e276de490c6fd062bc8668c4a66f55005c88e359cf2bf23abcce5529bdd0ba623afdee53c6e0fc8ff28333825a6c6eb8caa112712c53bfd52f)
(pk 9 26 0xb70f67d155a25d55d1bf5221f53f9aa931bfc862c69b8c604bb065d052d97a8148fe526b1bac9b3e3ccb864360937dbce5533df5432e3d28d035d796219be5331b391e37f95d6ab4d366e37df81f31bcfa109f349866ed5499ea6f794dcd57e0d6737dd60548866281ff43cb794dca039bf1e2145be4df3126acc071efa936fc971951b2c9b3e378d3dec6d515418e59c19420791c4e5e1384a06e9379efa7f3799daa18df94c5e079372e83ee7aeee74188df4ce02d31e89ee462bf9a1660c2234598440f139be74fcc7617f0fe3d5cfa6718c6bca2c9303d3711c11f7793cd9ec75fcd0c63408ce02125b26f08912fa3d5f8bc4ef39624d370d7d179289c9a05a407a0da66fb1ce97d3ca526e937ba6b56bc6308a692a45a9e474927370515fe4232e03d7495092e2737a4487acba014bd7d1935aaaf1f)))))))
(br 222
(br 14
(br 154
(pk 8 20 0x4926fa6eb7928c74fe798f36f295c57d523da6112b9391ef7979a627bd48c4ede27a6e2b978744f5f3ded41d47ab74799c55e44e5757cbad53735d59aa913fabdce3113cbc2a4eed83c6a796f3dfa6ba8e1251c9b6f08c9db49ba676d4cdefaaf6acdaac3a9b97c8c24dc719961102b1ca66aaf212a63bc2adfef2bd96d31526d1d565e36b7aec69eea42a3150869269c71f931de4d918dee62a07cdcf5350e848bb1556bac8e1dba10ccb5794e3110d8f3703c3a57cd83bf)
(pk 9 29 0x3ef92be5c6f8cbde65cd9379f4189e94634ffccd6f761d12e6ff334f2039be1d5323c8ff3d67d671260f12d08328e57eaa8c2f19eeab93e8f82884076a928f40abf0ab788de5366a8add4d31934e59b0e95adef3f41d45155300e5dff5ec5924d349e4e92d1eaf293e93e8f248a91cf6d3977bdaa5e270e78b19579294cdec7274969a434647937164dee8bddb2ed5f139ad5c441705fd44e3a8f8679caf5d98c0a7273cd14d095c9b9884ed57b1463a8e3dc1827535de9dd1f029cb757bb4ca9b8ef79268319979e29757e5de2b8739472f38ed68e49a39e5bb2e6aa52cf5d253918825e48e0f12afd2623eb47b4a53b78e48a53794bafc8fb792f39ccbfa33cfbbc70227b08c64aedeaf6aa8ca6e1147d6bf4fee8ded6450ff3c51b51191c54912f7b957195c03e3c8ef7aa9ba6f1c98b4c9203ce709bf34de4449bc2378c8924e5fea97ed))
(br 154
(pk 8 26 0xd31541eb8d372f03d9da5c1f8474c8f277e4cb76d7ea64919603fbddb29bc957d796997aa9299eb14922a4ebe6d24d937352301cbf531a9544807f9bbcbf2fd1f94f26b46a707ca3ba04939366aae3e1c4edbc57a3151fc46a676e3c9e5fcd39fea7e350f8b3ca21e7ae8e8ba1929dfadc435523d3483aae63a6b2cae272f07e0c07e69bda6276b39454891e88faa9bafc4e0a0895cde079564e2afa8d63c4baadebe4ae832f08c1b3baaef252991c275573f4c5d8fd5125e4739b8bdea6add0249c73331bc740f26ab917477fb4c70ea0d0a591cf76681e5d2a2f6d28fc857312cb515c0ad62ff549c07afcd3e7b78e79dc0f7d6aab6445fcd0c7d577b540f5dd22ffd62efa1f3443739a4fe4eda65dbd4f1926afa6e42637d57bb69b13a9e2ac767)
(pk 8 28 0x26f937dce4e94ddb658657e634dc6acd914edff48e31c7cd607833aa7942a31f7ccf88e3a47c14fa8f6717e7283d2e6f477d189cab8634d88c364707c55ef3eacd4e354bc1f63824a694fb9611f3c53e7032de3142a8c4ed48e9e40b345db2d16ae150cdd31d16634d424551b9d763e1e8476f196abea3fd60eb54ded6225fb5534051393a72949ba900aaae713a5c9bab74317a91e9baad4ac8aebf2c83cbba2a4cbf559a8cce645d334ce71e53cdce729dbc3114e8d7e4d471be3c67d508c779e03d1eab638a9739baa393f6984955ca2ed7dfaa97bcbf491554cf3c21101eae03c9c29dcb39eaba3263ea97ed)))
(br 212
(pk 8 26 0xfa1d4451f868feb970751d419d684530930dfc8ef25c6c67582896d47588cbb599f2bf4c1d5e324cd50653de4d53b1f445f37bccdb678def926053398cfe8321d480a836a5a78e618bd5cc31d786a345a45aa61c53f92462472ac14f63fb5970c475a69f3190cd0a786419d2423a498bda90481535e4af7e0eafe3e05a528a1d44ead51a0cd5a6571d3cf7d33a3f370677e0497bca6e4b2798cddabe855594c8fad3511e7cf68f85eaffa420f)
(br 232
(pk 8 28 0x19febc8ae0f6aa2c65cdce506ed937f2792f0f41e6aabb4c721f15d9c07b589f0c8afa079ec4e29cf5a6477cd8e6b6aa4c41e18295ea3138148ed4b54747d2f05f978649552169be74bb64494cb34d8a3f77376a4d6518e8888b7e2f6308fe508b666ea31395d15d64dea967b523a2f278c91e1fdc937570c3a8b24c57ab3dbb6271c829ab5f1ce3956323f95e6917aa8c3baad5b861d049bb24c0b7e4b355473e27b0d08f7f54325990a391e914f909377e270797efa72c7ca02afcaf1f1878ef7c5ebb7e4f5dda6496374783e1b6a5db3da0cdfd51199c931391ebf5199c9e912b9bed4a5c5eaf2589dc99d4ad078cb61c44aec77653259ac3aedb526f99d4451f2bce58c7284f7d8633ef)
(pk 8 22 0x10889d2327f0e9379f26e524fa2c868c8b05067acbbaa67418620acdefc8e05e6ee93f862052b6fe2897c7a849bb5137bf4999f0c3b362a090d99c9302bc80b5621bbc21c333cdcc6d4e382b3773814ce8330fc9caad2e39a320ca668f2bfc32f136eafc0a6f99d0674ab937559cb1ca6094d4ee3bb239355cc683338152c56a7efd7556f2499ec966321079f63e419eed5d2e2bb93586d364d0f97e9b759cbd7e6453176c2afa7a2bb390ae65d2f11c5e317b0bd8d1f8fcb)))))))))
(br 177
(br 151
(br 168
(pk 9 33 0x31fcadcfe4ea779e31c9a708a1c6ed99ce75900e19e4eec4ecd82f6d598539c8605b2e28e794cbbb80be765e38e4f70c2216779fcf1aee02111d1755e6714fc8465c8931eee335fe7463f94b1269fea17b6134c3abf224fe79af4d966039c99caa2a4c6266b13a113c60906d3d36bbc68167b089a86b4d99cb3e765fb9cf9d26cbc23f2b71e4f48978c4abb0ccf5568261494bb3c6b7032a9dd06c4bfe5767e2b82e28676125ecebddb2dca673586c3b80e8ae476574ecfa9a69426ad6185fe74fc0b8a2bb93990a5eaa4ddf8260b319fe3668b3c686d2e76dbed4addd94569966034da691569c131b26a086ce1b3ce738be2983b36226d02e6b48ab67724d9a6d6fc6f8237436d309a5269cfea731ddbb787aa4e30ef9a81de04baf7ce536424ecdde9f855ec87c4bf512fd8546e35d4adc70720e4b9dce625f2d7786b7626dd794da7737d457ee8ca9f94ccc25e5bb26ad27674c2eea55ee53d9c85fe75df3d67774f0a068ec6ee6886032f66cce7674c04f6577cc6d37b876034d438e14ce8443e39f53c99c52e813e5362737)
(br 166
(br 134
(pk 8 20 0x85ba12c72e9bea64b03e8e1490abbb1c961236178be05f0ab2ce156aa54d6f359376024a4e19d6170cf7cde60d8988ed62a9f34bd695c8e23f6cf6138be15d83f4e0bf35ee33ea82fe1849dd0d1870fb1c5e1b1385e58df2156ec35c617fabfe17c049567c84ece93c8e093dde56e472f09f0d34e77e5d2ac9c1871dd71e3bdf6d93b63c285f5a7b9ef746c78c956fe416b9dbe10c4ed61b0a7986941610fd8577dce78d97cab02792b443f79a55ffcf76b39d97dbf9d2ace77fd904f5a7904e773a9dce69432c8a92db5e89d874c617db62331e1853461f549bd902c2f8fc9ad65fe1b5)
(pk 9 26 0x530b12fcc4ebbc55134d621928583b06256301734c7d42917ab83f07fffd92684c0b7b3192a889577d5ddb15f844ef2363d5cf345fd90b03e624d4af79e311afc9610f2de4c6839940b02cf59dc626c32f6e0abd99a1d31bb60fd5d96086572acd2d3a292ee306c0afc4eb76903b34b521341afc9497c16bba289fb35e06c745e1f9ac9dbfe6f9ed71afc4ef2b73fc69ce1bb0b25fbbe23099a55eecbe6835f9e312eaf85698ff1abf4308741a4e63f506b4ffe56a5ac61591838365713f6596067bbc9359d17b0c743f152596a1783b0f82c0fbd8977e1a270ddfab3be4cbbbcbbeb38e708ddfb892f713fa2a62ab39ee3a4e27964cb1a8e0d6f834bbdfb9878fdd7f3281f5f8ab53270e9bef62f49d7e13d33dcce271b0f7d913b599d510eb52ad3f51659ee26ed9acbea8d54d10caf758ed31075f9391cd634f933))
(br 193
(pk 5 22 0xaa2f9cf132243a4ebe69b85e22f7c59bd4942cd23113c69775545e55e33353fb2cff)
(br 213
(pk 6 23 0x224679a52f585189d98313b94f5022bb59346c2ac63d1746c4c63d48431a392b91f54060112603f5275358c62601b8dec2c7789fa9091995f966935)
(pk 9 27 0x376058afa62a6588563268a83ed3673537629c4459cd81db9ecab8ce62833b2cb039b823ab84668c5eb2f147a2383c3a07b5f89c0e6e3838e82c031a0ea52c83b973909dfc04819fdb081e673481af793e66747b26fe4631483272770b2cd7806f2d2139e8f63d2ef85fa8d41e01570e9ce187a9eb9596b1858e2700f0c09a42263390982dac4182f0c67adcb363a1c66b251b0894e6158e83176d73401e77c364a32ceed3438cb30ee1f65e546e049ba9268981d15d873726b5f657a07b19865deae9d0e70c9d277cd07da92bc0f4a13970bb35e4b8f0e15a6429ebfec7579ac9a6970e821cef0e8ef8084dc9c1d8e438fb3ea1398873866b58c297993a93a9b937571eb5239078c7d84295def99be720eb58c4e0ef2af19f4c6c1b03c9ac6353c7b16536ae130d26ee57e271e9ea3a4ee57390d098f5fcd6f26303ccc30e6e570d8a7a81c6346522a5f0dbd8577c2bfccdd92b52f7339ea06b261b5395141a1e61300d7ea2117bb3a1d1ce5b1cd4cb6b059feec8d6273433bc376628f416f739350d9accf5e7fd5)))))
(br 134
(pk 8 33 0x15d7e7cc6db8352cfe11e398f6f3092d38ba5f34563fb5227b40bff8f506598c4bf72af3d41ad47ad49ff1325a6b1986c7025877e0d4f02d2c5613fa27bdf0f2acdf09b58bf07c25352e673da0c5e2a2b13abc7a061aaeed17817e4b25398c26f786cfe3d15579ca52104e1bb63735f993a09253f964ec25dabbc826341b167670f69c8f55e13a105a1f9635235159795c4e5a73cd6820e39a356b0d26c5b0f6a1ed27d9b8124d22d5)
(br 155
(pk 9 42 0x53296995e3570aaebc9253c5ce8f40bd569a184dda8bd429e7066dc49accd219ee70c5fe1abdcf8b00b7ef7d365ff9d4819bf70e37d9c539a1a7f8052957115aa2b13e1916ef8197e49fd343224e42755a4d8c2cfc329c120357a5c3a6180d5e0a32f7353fdd237c93853ee393bb0cf19d9af32fd6d8aed85164ec05871954c7a2b72291942a4aace85fad38cabc52fa8af21d82cbfe534bbcc03c38c871958038aa7878af659b0c56ecff020169926573dedcccaf34f0ce60b55a14d4b7d34aec7459feec893d5350e0e33459675e69026219e148580ccef9a6a588b860333b1da6473186c47573988f1645053fdd9259ac892ebf37caf294d89641df8cd2ea65feaa450ac74d0e7766446b0c269af4d8ac6792df48ee9d140c9b01a48c66fb4c16850654ce913832352e9a8a2963b54076e02ca4474b571ef6e397f98c071b55443a80f374f16765445419e172936341645a49c9a88e9b24b1917aa45bc9ab55377e9afae639e293533c92e9d44af8a6ec66538c522b7c31118df40406e7a2c62d50c9fe2628a4c49fd6a43284af1ef3617d48d798c4457f733814960892edcb7d48c556d54f)
(br 176
(pk 8 36 0x7f896ba2755a1554f6994362ccb9ac276a1385627554b87e6b13ad7df0b2529bd9037efa106976ae2c4bea6dcb8ffeff12f4357f6916072ef1473d718af97292a99cd7143f216dc30a6554d5b93a9c61b09d9c9532a5dff8e2ef866257cb2ff86adcf733ed4bb9e067fc5faec51393a06566efb9c9d99d6ab715c30fc961aafb1c84cf0a625cd06b2c061f92b9d3aff17b4cd6265fa686bfecbe09fbabe9de196380c07338cffa7217e9d45c57d57064857d07360f74327b1549c29bbb2686b9edf68aaa711f2f8e759099aaefee6d6b199340e8b7f8aacec32bbf80329cd4d786fa83397b99da95782986138acc1cd796597b844ce9c61b3922abb1df4fe42da0309a4cda3a4f)
(br 145
(pk 6 26 0x1442f1c945eba5d9ece4851124a44553102abcc61afa05ae815470cf1c511b8ac849ebf01cd)
(br 190
(pk 9 29 0x17956d7529dd86aaf70a7433fb84929de693df314189dfa35bf11b88e551330c1434e40598ebf132fdec2b2f7b8d7c89d877ff5b82706148dda2572699c8687e0a797384fe9b5087f1df03f57d4add07b4135907f860fcc4872c1319f1de4479733a624b829d21db483951d6e5de942d962cb5ff11ba0f6b0e28116ed0f0c3af751393a57e4261a784cfb8e1a0731c62bf0d397bbe895ac445302f1e447f4b09dcfe1d9669108b1c0afb2e721a02bf8b5e0d414ce377a6c35f80e456a56e831557aa868110cd29de11031fc2b55406aca70190a332589821cbb1ca6830d17aea38e77e6b45138d24ecd7b2da8430d7bbf97e21a102edc1b05ae924432b6719095bce25ffa20e27e7680e9b7f89e61c563009fe4e88b2e523136c8966039d2016441603be683c7278b7c3726d09a125dfcdb7e630d8b)
(pk 8 30 0x5588e384d77aef9b4c44e8fcb32543c0c8cd0f25f09c503086ce6d053913b861ac50fd0f3902adffe13a058171cf1bfee79575a1ffaa1eb74d86587f4ab432e6b4ee33c134b5795c349e630fe321f5f3065c70fc0b295dda7f0140c051b1be96af00f0cce35d330ca83220e165e17814acd39b0fe292758e41c6b23107fa55b55686787b50f02d2cdac301828e84b0b14be6697f820ebbb405bf0bfe9ac8474f0e6ed2868a5df213a16ff11d56cb74e29a0e2f3fd140d5a29c1a6c0713f504cc40e8aad7b462054f30c9eae051691)))))))
(br 134
(pk 9 33 0xbb1c81bac74d962f992de5aa131383e31c7c629e6a690d17b2c9d510582fadd6c9e5a554875350ff97f9312b9e79caa27b55e42609b489fea271570cf26214a746742468a7cf749a0b4e3099bcd596333ca744b1a33ab2c349d199af3ac9ca551b3e68f87d44346cfc5660e4eb3a0f8ae4f7cf952f741b6ca8b1daa0b15dc85e0fbdbb62887d6c9ed2e8f8ac6c59516f3e60b3d89872538628a98a774162f2709cc47276ccbdd4bb1ce3e3547a7634732e0d29238e4d5a4c71ca5988620d4e338389d114c9664e7186d86b291f207682d9178ac7f90d89c56d51e87e9e0b349aa3ea291af0da0fab94e134e33dbad1f7cdaaf2af39058f40bf95e4a184bcd2d5a855b8a40f913ce4f8f0fc62ec8d3c817fca79ad7ed1e98c4fd59f0120a98f5bb2cb3e556f7b94e4aa1d5db0d9763e2b07c55533cd1dad561a44d67f498349e2a53b54368fa6d560f8c4b2911e9b67d06e73f927164275fd)
(br 176
(br 136
(pk 7 23 0x1f3c331a7c9eda1f8f463a393c68ab1a96830e78ed26d9122f39fc8b5da339e851f25e6b7fa26e7c0cc32700c1d8c869b6453e14c526f1cab277f8f6474d86d2242031393c340f82a3efa499892e3d7d70abcde9b086f64fe19364e7bc4e067f8f)
(br 124
(pk 7 29 0x13f680c624b3569a0dce2a637a94eab0e1539a9ee2b4dd62af3914a875b70c9f273f81f33b143e916fab4ec9891462f683348657181f3d2c8ac8a36335d067955c6972ca783658e3f3d52c6f80c3f57e7cb6463a6274064e4dda26ab8649d07d8eb8d14060eed3759f0abd8d020570e2868ae8a044eda7f47c47d373c59744c5d8a93)
(pk 9 29 0x2b83e032781f1d81f6347ce71a91215195e320c98ebe5d4fadd16340699436d328d45cf0de5f10c3eaf7d7389f47518c81abbacf31bb6cbe4f63a681133fc1a0d9ac6eaa4e1a24e8367d67abc371e2f1ce9f7d27a986e5c472ecd0ed7acbe6b51068d8a641c3efa6fbd92edfb40ccf952293d467f3b0bd59642afbe69f864af0b31cd8578a3127a2cfe7611e86c8762bb184dd6a3489095e32af81c5d13e7c0669c7857ba9b69abee619458c48f35faa3a4c21a88cd8dcf6af93914323118dc773f1a77a3641b2068f0a42c47debd8bd470c71e31637cbe9707754acf2980fb6228ae3b5ba7daacf759267b2181f159be89a647952713f1e22c7acf6d55f0a5c5245d0c312256219cd827058a4d22a7f8f4fb431ea44b10ca98f693ba1d774b15798df325f6c43b35add97143f4f82d22039a0c8f5968b3fbe6daba270fc1642a3f50c66faeabe29fc85b5ce6b378aa6c4f5fc3)))
(br 99
(pk 9 26 0x22a68043772e4bb7d1fc88eaa0cf3c2f69b3a6f9ed44aae784a3e39e919757568dd441e5c097b0cbca3b4c6df41b04b0c8a32618f48a22df06e3e0898edf1a699d78661d1f08b9ce7e46b0da4cbd4ca9a232abaddb0d1898c84d33d9f3ac2239e9fd1ec09721930722a4d3e1a8f80fef135a7b4b76f8749601d4bac935736a7c048b1947c932bab4bd3c45c317a6b1d44fe6a7b0d30cdf638255c968f952dc033efa6330e499acd49736618442b023d7bd3e4e1781de57e650448c472fda11db80ec31e9864e00668d8d30c066c7faf229524c5dabe1a0493a6caf8689c667c0c1b05e69938135b9e11cbed11c69a84fd605e04122a4ec21dabeceed0da8d0f217df22a03a6c4c969af236ce84cddba328bd71907398932e3f279974dda11e19966b8a278c66ce739bcb19fc234d9f2eed86e2f3d907031868a9f0d7910cf7ddd98939648a4f1267aaced31836e69b618aa17e691f18b9cfe3be1a573d4fe396ee78a92a86c7a4d5b8d31e7cae7b3ffd3c953753d9932bf3d4439092f150458c8e9b12fb62ee7ca26b39178449c7b1ac9a222a5cfd025362a994df36a9d2e51eda2f9d38f)
(br 190
(br 71
(pk 8 25 0x478d045c88a0235ce17c3e390dec8add647bfcdb5e1313f0cc62a23dc84c064729e988e8a3992f148aec88b95a630f869e35e71584ca603e6781f0273b18f4e61f9d20113258aeef98664c9fb68c5323c47e91e27c52a450303e09c5af81b02ff30ce456eb7f570e6da8e8f7bc0772a2be93c3e34562185f4babec7151eabcc6c369cf89eda2cd5d8e41c26632f03e6d0fa3bde1dd7a44ae32cc531b0c340212232289e3fba2bb0ca9d611b59f4289fa60d9c39d0315cf42a977394ed0c52c75169a14fe0f95807f42b1305)
(br 124
(pk 7 19 0xb2bb15286a274836065ba767f69817e28a95ce5a6d55c3acb47c933fa44561f8f4e40e4b399ac14ed61b956eaf34a89fcd5229f33a068a04c6758d27fe815ed019ca2811521a6335a14937d13)
(pk 9 29 0x13e3d2b8db748e091cd786da60f8226d2ff20883fa94f155180f9aab9b5ecb71b7d6591f3639af1efac0b2ed5f659b444af27e4c072cc37e48f2ec360fb2e7e29ea1dbf8fa2207c37b544fe9f23ebcfa7a8b49870aecf61b07cd4b9da2192c7b220463c2bd58231ecb07e29ff9b05a1f155f7bda64f11a3be64792fb9d5f6933aa3552477fd5f69851def647bf976bc0b9101fdaaf9b6ac9d411eb2797670cfabc0b7b4890c51ab82e2c9f3d36b913fb26d758ab1d97ca757a7da647e7e199330d3c5e1b0b3e51e61b529e5708f4c37b4478587c573d1d69f224573c963d5bcf873a75e04b3c542be5ce692b71da1b52117d70aeeca7353f83e1b512b15c45a32c95c4529ba2ba5f2ef3ed3a47f4b1e915ff3fb4d3657fa34cfbfc2d9ab11876f799dad2bb9ebdda2b8d8abea6ccb8f1ea8ce44c0edebe4430b5755ee56983e692b844af72911ec7cf52efc783eaf2288b0c7a9f3fc0cc30d13e3e06a7ab86c2ebdf5abed48bcd5678762b87ce18f86c1a57179abff69eafe09e521bb5c97436735e2b9ed1f75b18da4f8f4dfd15cb2d31eabc5efac351b680c9d111d)))
(pk 9 35 0x9f13b3b6570cf5b529ddf333a2261c7a78228442637f8f65e479389e03e71a8d164af08a779f3929dfc268f8bbcffd1868f1675aeb0cfe6a1d828299381674055773a2d467f8bd1f7d06c4c348f7f0900a0b03114468f47d6e1fcb91f0efcd5e275dcba8a635b88c4ebbb1d1f6922f3964624518e398d6ee513b4dcebbd770fc962b7fc269d27abc140289da4780cb2071ce4505da589655aeb18b4d6c8bc7a7f8a92d5f44678694539dafef26c213179fe333987e9dcd6e792d1fb4a687adc894d8f4077fcc64f57fd11f090263c6827575adcb135057cc661fa1e9de5d1f22407259fc2f72a2c791c97030589c4f2aa1e2f396b43758acd84e66a292c8d13ce49d3fb6b188827ed0263c53f98e2c5525e2cc6f168c8b4245514192fb4373a2ce975b9e4b2109852026b41a7705a1e4bed0dd642b719e8b0992f1b81234029eaf00b1a8df4645bb2d5e879fe3df52600714168b75a3d8f2ef987eaf391e98d069dc0f91e9de14d84895b926f998c0a588082fc3dcf1cb5811978b008fc8f42e9a78f32eda448f44e7263693ac0b8a848aff23e8915fc8b45a308f4f0587e590ca2e5d28607e2a89fc4e833190a8cff2a81c6387ea91))))))))))
(br 157
(br 82
(br 106
(br 126
(pk 9 25 0x1ae6398c63b2dc52c88a443035ce6934db0b514d0d7a0f5715d762bbdf864c92d8e6bb5157156d789c653b3baf2a8d771658fcb2a235db03c07b8ab84786f76cf6be8645548a5c3febd861d26e0232af3456a579d94bd732472657e7c70d7f661dcd9e9834cc03c6d91b9c16daf7c67ee6b81605374fbb6d495f86cb452a0601b755c9de4b11ede25569875446afe7d3513a65b6f402578d030f5a7b3041ef5a6fe6da39d9c4d43a07f6c35ad39af4ffe43d7d32c43aff715c430d5781ec631a7765955d6ba6d9c532d998d38deef2af2b1e6d73ba5701b194c6cedf19c39543aa2d4a0d7a347798e7e7735dc43432637b85d2c5de30f2ebdf952e3c82db4c69ae61d18c320780d30e32b525eb57f2e86417a636dd1495df43b82dd969e1dee797bd6a680d67998461928cf9174779513)
(br 98
(br 96
(pk 6 15 0x11bb5acaab2cac30b369491d90de086cdb565dd55654fc8e7d91c3bca6153c3b4e64c9c278f0d54c33ca3df2ec32af83397d70a3e9b86c4c15266a2b2acf97)
(br 108
(pk 7 23 0xcc953fad7b88ca83471b957188d5484c8f0cb0d06134cde8d6be0ebf18adbbbc983a928cd3f7b8e81382bd350f60c5299b28820d4a8309d6bdd161d57d93594770748fa26aaa4fd7a2989834a3b784c9d953229dfba43364caaa3ae2bc2d0eecb4195f682d8672aaacadf)
(br 111
(pk 8 23 0x4b4ca5e08a46d954e6b29c393755c19fe10ee2ab9a88d61be8b3b4e36c2e99fb25d3f7a0d06f8898fb1b7d64bd7036ae731e8659dbdc46555956470627d32035a38388cad16cfce65515a2d4fee303b8b60cf783f9a0b6d388caadd43bcfb387e736a7e268e2a9f7456511c776baf42714171d234953530a64ad8a0b6cafa20875e14ec1ae623d10a6acc32b669b64fc55bdd713f477dc1c893f37c9db84fba21329bdcff55f28a6792a48c2c77a50c46551559c38e1c33fed06d701459fb3b39b95d71e11e7e2a5ee4ff853e291c3c53fc16f10085aaa05aaa2a7acda267094f942a5d388d77257bec86e33e3c9fd95ce736b)
(br 103
(pk 7 23 0x38729b3b152da5d4df0eeab1eaca1d7bc1afa8b6ba646d9f1f36404f8c1b3f7281e53e10999327e1b1a838773e31d5653fdcc23f273fe5411b6136d7d24d1617455949fbffd93f027094f69c153c23a5dddbaac83bd57394a60b2ea136d0e9046d95ca6021323a38d327fb9af63e758dbf70cf4ca7c2e8b64c1dfa76bb9b27f0e8f6be0988fef19)
(br 125
(pk 5 13 0x12e8b32e50d64c9647414fdc5776a20ea518a82830dab)
(br 123
(pk 8 33 0xd27e5720aec7aaf3c6fa36c9667b5ce3d67147dbeda344edd70c2173ad1f8ef06a1e971373450cc750ec8d730ea1d70e388f52ee179bbb2a427f1f7385d14b24ec7afaf2984aeb8ce1fe37bce2548758ef4b93f1dd4c3946b9bf81d3ff10cf8f43d221773b5d16533263bbad143a9c3bdf9d9ae395cc69b44c9f9b64b23f221773a7d14268de24a4b7d1b6da8ae78f3f94c83ef4b8a95527e0ec7d123e55ad12a6e4dcceca0f8fc8b4077bc4ee5d328aef0e13375cb1f18d4cb67b98a367816ae1dcf0e8f6d3ae3e5568d854cc80b5c28613c3c7caff1a5ce1c2371d446cec3a2a5653ad7eaa7099a88375a4bf9ab19db94a9f7)
(pk 9 31 0x11fe15eaac0db9f82d1b776153565d432d03bcb5ef333ca3ebf7bc8dcbd0db1dcec55a7f1f11b86a7d1e861a225e3dfc14f26f799af59d91fabb282d5951e83098759432a9650657ef561b6a6e07aca06cd5735e614cbe8bfb8cdb4ca6d4fd4c1b1e2ac718b59d99607a3e1a260264385d32c3168a66dcfc138fa38cff4bf90a44d021d9264bb73fa7ce925a6eeb594b16b87667a2db59d8d4784ce1533fd1c6a246e7c6eb5ed58ab57837313202d7e147874e27329a8877decec56f0a453e4b0e8a94cad76769764e7eb299d91e54ab7c9547733b70954a6039193f1051ee11a36caec30981e1fe7f50d168e329b991f9725f3b453e31d473a219a7e739939d5fe104cdcea238fd5ae302d183df8c1c0e235599b2e6193fa88a95512f7e64c4cc1c464ed71955576522d062a59d8efca3debb57876748647a48a7d6590dd86cb33640f0689827b42e9926a6e6db75472eec7874d04fc86dc7abc36f2cced9b26d7bc326f8d7288f67847daaf27603bde0ef4d1b69741d1c6e6a236558cc3a4612aa0def37c0ff7)))))))
(br 91
(pk 9 27 0xdd43607d05abc1caa7347b3cb3c8dc1be56980654471cc0d9b259ee4559725c1f0651da6e5158e30351fec4bfd9cc7967b7c9fabef4b0f3b0ad582a5a834468e3556de954e765327e38c196f91f878329967e37c9fbd0651d77636ce6ad69fbcf8cf4deab40f72c89564fdecb95aaf95e1046e6986a3fece1ecfcf3046fef150c998368b3c380c7a0d8d6188c16b29c35f25ea955864e12a01ef7665581e030bd9f558de10ea8f3d3f6dd46bca72b7c2aab97264cfb66b9c22a9f906be1ddef0d9be5e83c08db12c4cd3f8c07e6556594b9afd8b3c7701d77a6a095b41c64613edbf1e19df83aa91fb337d2864ffe34ba38dcc1b57c04b3e5c263876a1c3f0a5ef4e68e7bd5a666191def195727e2b65d331f2a8aa8fa388dd2869f0a94c84d2236cc6570d25c5dc2237454fca807750ad5866ad7bc563cdf0ae19ca23cfd3e1315730aa7e8b5f23e032b67ec355abe2bf77e2507ff4cfa4496728f956f4074583405f1d940d03d71c3c19064fed55272bf1333b991c38977b1e7bcccaf69865864bb31a95b3f532b4066a8f6ba2dbe23dfc3e57929c9c3bd532a3daeeda0caa039527)
(br 70
(br 146
(pk 7 21 0x6d3846620cd2a6d97450578a29655c1a068300f331ea5c27ba9b57e3a8f7fdb5367a7ce734c88a874187773abcdf2c80db5a61a7f21188392d76da3482169487ab51533227db77ae6ad15eacbd9f97ad77bcccb115fa70cf69ce1ed8277e1dde4bd8a7be8312ba58dc5707ba726c52a164ccd79c5701cb97f3241d3020d4d20eb9cfb4ab134895c7374a0cdb)
(br 125
(pk 7 25 0xab02e0653957a52a6b68555dbaa7f7ac983203972acd60cf56cd7194ef8d3ffb2287c6b65053aca8305deb9b2557d956b0b6ef7c82a03955b359e83794acec5a154d4a5f69f0eabbb64cd60fb6aac94747086529b61dc558eafc6da2a65676d99ac9da7e1df94035f938d5ca9f8776f95e19d3)
(br 111
(pk 7 24 0x910301c861d77aa7e148e954162589846e653becfb1dbfbad10770e05bf750cbd91ab4ca25fbc3b85470e9b8688ebdf5d6c35682caa60e03bee7c2a403cfcf0e5d43a5505b58d6edaadbe708e6466f87705ab5f6edd9e11f28549c2761acf07db4e4ec32e105e989741c239ff9)
(pk 9 31 0x4d060e4d32419f208c8db0192f7fc24d7873072a8321605a7c41de9fe03cb0c97b5a2eb57db0e139fad5803bbefcc86eb11afde56cff6401df89a03bd5fa0e085a571b7ae1ac3de7bd1b61959435f69f4c9cc74a0d3494039f02fe2f726ad55a7c1786198d6b2de9cd7193b7bddb2a81cbf153ca2a938772a0091e5d6082d4a83319323201f9d4cde7db3df8670abcc6c38a1dc552720f28db2adbb31181f01d7adf1c25581874aa01c2c0f3b786ec800f96051e03fb2c3825905ecdca1dc1d272a234ca6fe76fa2db16d9acaecf33c3b0c3301d3e01cdf679a0dcc46fada410fbf82d2f7a19aa9f8dd97289c09dedf87756acb3f13f6b8a94d19acafeab739eb86fa0b2ae980783d8296f46dbea5db44699473f8cdf765650eeab56f90940f2a0fa64c62370cd5c269437c66b83e461dcc3f788377bdf5ab3c6186d583e33da15270a8c8bbbad9f84e27e4e66ab6f9db4b8cfe89ffbd67955c22a0fb67a6153df3407430865f44eda6fa5efc9f8cc4ee76cc57cf1))))
(br 77
(br 111
(pk 7 25 0x1c2da7392505922ef31e8960b80b9ca4a80e0ea4612f0f6c5ef3bb67f98d777a85ce677bdcaff900c759e6797b9fee2a71e6bcc3bb7c474dc05ce9f0e9caf4b6d548d82d430a2bdc06ac14d5806089628db4d73ab97a0387737d3ff48201c88a93805b44c4b1e00e8392e542bef2a9562bdb06d5c4a460b47567bebdcdffb)
(pk 9 28 0x4788dd3215138b2962374c611c3c71b85f6da643f156449786126a392e0701dec86f2f7764a181ae76d387446fa067b6c528af791ce1c5481c9993538c9adb0fde80d85a9636d142991977db666c89634e11311b811be4f843605cc9542e5403f7ab16dbdd2e5e954abde1b23a1857760fbb2e33e06c7ac539b3d654ae8f917e30a868b5ef567c68e450393b0ea1187d1e538a94fbea7ff606eeede929c4fe4f4993413070cb528367982c8e9f4c95797d7c6e29fd949f9541f796fa3efaaa515865739410cdde01b7d2e4a0985bb453bb73f009b4dab2031f7d2680cc6f270fee2cf4f1e70bec8ab30c247802b6c271f2a4034fc2d471931a7386ed251521ed36556477ba18789ee64f887c0b07c8612a6648fa184060f0e51f4190764c0b691c0f7db60fa65c650c0fb261bef034c1d3289d649a47ca945d4af40f01a6ef2da7b289fb8554dde76d07385839c3bcbdce7450b9c3b898cafd38949cd4beca92ca8e992a6603e47c30998a88d5f2a86c77))
(pk 9 27 0x45270595dcebb9071d934ba6bc85b7a538db2cb56fb729ccaa55b97887715f35bd64db34d728777d9cdc51671ab6b1ae988b7a665e9070b556edb95328cc468e5e8c66673bf1c1c0f8646a3daef77906bc9cc7c334a1a4b52e41c07c5738e45ca95f70fb8378894039f48bb21d59e5ecbbcb50e9eca2c7e08e903e063b05dcd920fbdc2e7790eec375f96421bb5c1f459bc26a190ec943b83e734c964161b41883ef3f85c7a0bb53a43babe1b07c3234467095471ef1a078fe2e8a3d5dcb2bf0d84370c8340c4c990d154a89db55c60dc9f591e4a0fb186b6aab20aafdc73f20f8d7d203de91b19fd041ea957a691c082767a5c8c2bb883f086de5efd300d2e43035d91bda47c9684e2c4aeb36c36c32da912fc5c94e74fac86d92bdf141745031f693823b203dfe0a69be45ab22d7db4650644372cafc3b0210d05cafbe222819bff70d75))))))
(br 134
(br 114
(pk 3 5 0xae37b4a66341)
(br 158
(pk 4 10 0x6d1e5929ab545db17a5cf657a095)
(br 104
(pk 7 26 0x2f48b1cf4665a86af932b59328b49b9da3eadda0b665f8d14d6b71eb26bd569a567a7eeda3eaf4715d9c47b968a69ef1f6331dbe6d23abcdb132fbfbe3d80b6974063e4756f97a436c7cf7e65c1ee3bca8bb602c1c23813a4e5448a169f76de95795)
(br 168
(pk 6 17 0x460b9992c1579be7483bf726a5915f67335a653fb449bf8e6926d1312cdbbac75f8bdb3)
(br 178
(pk 7 36 0x1f67be71e80b8a4504e29f0147cbccb4ecfef757c2e82ad21cd6fb24f955b3b7a4f6e701c8f73b52cea0809ec66fb74e171dc4ce7c34c817c2a3e020630a7c3bf955abe478a1d3cde8f31fd9a0c63b957dce7f36c39e1abe7f714ca2b66336d41bb68faadbe026e7e5f6f4aacab7b61a0b66cea2e5)
(br 100
(pk 8 23 0x13b1154ccce629059655a998f85a1ceeaf4d236d5bd647c765795f47f5d3ef7489fcbc639b6adbf04cade16742f170ce643dc4c2d04e14ed56470befdb397385757d8ab2cafe5fac8f86dae85c594faf4bc4d229941393de5d7ee62165d7466271c290a13e242e756514dcc9fd432f57da4bc9dbec46d9af56525ccc2fbf5433593f731ff3a57aeaafbdc5a1ee5e3b72ee6ca770a94311aacbabed9d35af4e79ded11feb39a50cba8f55f4d0b9fd1e040156dfa3e1d8b3ee2f2a1cd646d8bc26b28d6fe9b80abe3d638abd915f63327f7e17b98e62eabc30af9372f7323b0cdb05b9cb29f7156809fd328adf)
(pk 8 37 0x7d8cc3980ee70156f0a3d3eb3c827347a6e41025948a2acf4cc7d5636ab94d564957aa88fcd4ff58aedf265b7dc2bb9b3935b5308f55e1364d71a8a3882af8612ed225223361a291c467f7ba09b620c56865d53e9113bda15266ae6fab43ab29ad9d3c6f55145a442eafa7d04a23be1a64397ba3f69ac463334f386fd5a3d32b11e83bd789505b530a7dcc822615e6abee7419285a6f8f55f772ee8a6d873ed728f9bfd88923b3b0ece90136886cedaf96134fa65227f33be68f8db1ea0d5e60e492f3694cd2f2d2ef32983be69b8080e3bb47c263d7be28bac0c1339070e5c1301d04a673a663e17744519714d6b745b9c96296b9629101570bbdd328326ddcce5dbe61c91e6859867b7426a2f7b1ca636d5f7b6cc557584c831f6869f57bdcabb6bf)))))))
(br 155
(br 104
(pk 8 25 0x2df4688a359ce49f131b6f73de695499d0757c4d8e315a363d448e49307552273fc26d37bdd1bf329ecba6fb4fde33cb89dd228fd7b4caf1728a7c2ed313b38db19e287a36cd2d4a8bdf224f6cb69b1d17e9e919d73556389d7a177bdaecb4bb4c144b05c0d7c0c9afa6709f900cdf7919064196a0ce9a883e3ee3dee589a55e74af4e6b70198d224bfa83457d9a5328658e9ace915cabda945ec6a5235ab0692dccaf97458ab01c5913ec9ae63dcbeb9154516f774e1fd7cf7d5f2274c2c56b528b98653f6983edf13ed)
(br 111
(pk 9 31 0x533cb45310e8f47cc6d74282d585a491d074a81fad0767c975feea27604dd73a5fb69c0e01d3f440f814baa15a6df27ebe7392346f442d19f9a61f8f55e6e2171b64b489240602c336b4e7d9d152707e3d619782a342e9101675142636d3e2f4fd1c2eff46ddf80e4902d1d06ad06dabdf66971874fd87ef7d38ecf39a8ed23edf2bc5caa346daff70e957b4f9d45d3a442ed719e02bb88caffa6f9240702e6b9389c8dffa9701179e8e51b69fbf558bc92320dbaf47d064927099f672985ce299b6691e8e6155aa256d5a5d06d0c8e578c88e4627c3ba3426bf397b85a4976c469431b6634caf4854cfd142e239f6cb9d48854fd8a92fa6f072db0fbafdafa7663c5e1923c2f5a9f2498c34ba270a6d2711f5a476fb5c36c2f4edaee21aa86632167e277db06ed4898ef7fa50cdf01732b456cbb0df4321a47783c2aca132be92a8694337d7e8c25ddd5f9)
(br 114
(pk 2 1 0x1971)
(br 108
(pk 6 16 0xafa7ca6af27ebbed0136f12be887a320bcdb1723e2647ca9440c9fa3eaf7391f136700db51f0644ce74cda0334814bfaf7169806261b147273f1c3)
(br 90
(pk 6 17 0xe2c69f65abd864b8ec2f995b30c9ef42a3d1f298bac5594aa13d32b414c309b38db559ed4407)
(pk 9 27 0x45b886d86896f7e7da13388dbc3ba2feeb1d5aa2138a031ccbc1317a398c2df6b4f5cf619618fb25b5c8ed3ba2e02e2030998ca314ab5f0bab934cdad3fb1791d44277417a8db956beedc291457e5d060ef4c477414e274e675c41a52d709db83475059a70a69b6c534d4cbfa25f97bdee98c0647333681a41b9da36c8570bdeb46d73d3837df27e2e0ec6d829c51c718af7fb24d037483133180e3c748a59d8a91cc785c96532491dfe391c86adc5e4d06ed0685c7b0eeaa19b6bec709bb60531886036700ae223a459623578ce07028f4fbe236dc238cd028760b259a4cf1a1a7e9c338a8780bdb2e0d1319cbda7741f8122b180e3e7113f978f6191c355f2e3e202c3394ede908df1dfbc1cbb3f6984289aeba73943c1771c7cafa151e537d7b937888d968fcca0bbfdcc8f2a416ddbdf94e4773b5257a1cff47d16ca27f0a3984eeb0d9cbf21d1469c2c7acbf657c46bf1ce3fdb249a7b327ee2f62775a7c639bf39b3b39e3efb22e9d59b34fc5e8547ef42ea4cba627e54dff1058db25dcbd255bfd286d99c4699d0988de3e4bfb9993f1f76a7eb747dcdb30d7a55abd6ff9))))))
(br 162
(br 125
(pk 8 26 0x20f9559cc6775d15868b4a259f2ad5a8b4f8286bae678af0f7b89d4563e251aeb93836f60d9aff74456b50d9ee645c6c9b0d155a7b4292fc978996abfbf14814bbaec9213410fdc95e1dbc68f97743896ca0fedd5495c8b864c99e5bc3c5e4b20cf80befbbbd7977da134190704da2370abaa902eb9ae3d5943b21ce516b72b96f0f4e335e08cf1aadf0c5e254b4fac4823245ab46dd)
(br 200
(pk 8 29 0x15ed99568a2d3e47c114aca9a470af92ca6b2efb1e1c4ee41b5d9e427a229d79447e2a4060d3f94fcd154a5c6791b1d91f2528ed4fc3b37df6993991ccc15276b1e5286c27556cd654109f84e7fb0e8e5cc275d8951f3991cc6663ec6de5d6cb356cdac1b792b9d04e944aebf2f612f923e4e2be89aca64734b7cf70f0cd442d3ced1d2134b80f2c3b3d8addc1b12ed571ebe4d6fc1ce3e03a5c2e70ef79543abd018cebc4bb5b32495c8fcd3dbdf2f1c2aa4064bce6b2b4a9cea61d5771adf9e4d39be5fd13ceceac34abfc8bce4ffc3187b4f3567f9e5be1a1d2aafd7a0b512039e50b041bd99ac1b7b5119dbf3317fd)
(br 159
(pk 0 0 0x0)
(br 190
(pk 9 27 0xae4eaaa9f22fdc4b5aa3eab7d1b035f5ee731b43d0577149a7298bd8616abface66a2f0ed06572bf68ae3b8d5121ad7fb8735efe70b68bdf4fe920fdec7f4fe18e41fdfa153a8e47fc33dbde2c8f47c6c2cbf1b9b84ebfb12cfc294ea411dd8661abaf4c377b3751b47ba27c6def11dec0623298bdc21a78f3defd2eaba247dc2bf2ea25ba9069d4d71d4b8bd1614bd96f8663239992e7bd991f2b91282f719b0ca826824fa1454b5d05a9977ef8c2aebc98e5763cbf331293a8cf595ce9963ebd0d27a1a1ea506c7c23130be1e8216897e97f8669c8fd59ee7b6b1af1f7bcc92721ea3eb2b1b9ca65249ec8b1bba43c5fef9170c7bfd6c356cf92fce5245ecfc81ae111f4ffe3bf05aae23f5e1d95df65c97f72141ad4fe494548bebdcae5e2bacf70b0cb7af53ba238d836c62a07)
(pk 8 25 0x8f91f5f6ab48fc590eb7baa27b3d5fcbadf19b661f767ed39a890eb72b9ecfe5392d05a678d8a8d7da4e6dcb2debcb724bd6080a0ef5c0c5b917b75cfed997854e58c259f1cfd66b459d76e6cf3afb15d7569bfe4b7fa139ec225473edaaad7719ed096d414abbf179f71f09fac54fa74bacd4f62f4fce66d35176b8cfba1386c2e2abbd79b72c470dbf85217155bb667f07e4f0435b8c6a8fed3d8a80a94366ff98f)))))
(br 113
(br 108
(pk 7 27 0xa2bd0d9a71d50c171a58aeee28780c79edce14f6df924a282535f819b464823dedaf3007a2bbccec9a0ab97e28cc92c16d0c9cea06f23feea0e8d97f9357f3a57a09e905eebf0cf0801a31ebd791ea4504060b78516e2498f81b01c7abee164d7e41c93a62bd9d3dbdcd3af3597684732994071eb75709b58c322b811259d5f138c6c7cbc2a0103c3)
(pk 9 33 0x5101795ef019ca59257d0c82d4c153cb5f2897eafa4b1f68020b5e70a0e57c83daf67d80e18e7da73c10b93a92a45f416e59a4131b0cf2de120e2afa83ad68539bdc3b8aa0a20ef0e544bd7de0e32d39077bd2f792bea3e53da7154a1abcd54da71dcc3265f7a9c7bd49ee665ba762eb0a1a715f7b19ae315783abc2e8986558a9ac0bdc95f72601525bf141efdfb4325781be8a8e6463daa8550b7bd11ef1f0a618ee6d63eb9be2be164ea02fa6f877708647a928f97e9b3a369c9a16c988c0ee6f29bec70779bae1e985a76d04a8540e39dde3995f3a2497821e9ae36756539a652e03aef7dbebe37b1eead9c47d7f04ce1d85af714f69eff48f866a7a64ea6d1dc42a3fce52150ac57b2fc6442c5674b1011557f0c850eedff23cc7a6a280c95ce172766f865f556573edf9ec5ea2fb1a0ac7b8a2c966775c2e9905f754ba291f7afb3c3a655529ae7429ec921d2445397b1e04cefd112f4bd91ed619551251fee47fc9341d7bd305715e3c6b98cefac7c0344a15b4e8af2d37393b0eaf5be39935cb1e47db8a88c22af66daf9d91541ab9162c32995ed11b))
(br 190
(br 114
(pk 6 18 0x1078567b51198dee7b4a193b51452a91ec0cae3635b9567a50c9da8e1836ba837a60da39ee6667)
(br 71
(pk 9 29 0x14d8dd5e851e8daaf87f645b2bdcd32985b933dd24f8eac728b7aee915752e807577e6ea2cba7751c9fd68b3deebf0edd0ef9d0bf5d4d61dd9e623077b6bad3f0b4a6ad6a839cabfbd34d0a8f01dba87773bdd1f2bb3aaa688ba1ff2aadb4e41d6e035c65d55ace9747767002d5d9c8fc1637252ece957ddfb02d6aeb0ea8ab6fc8e3d20e341a86df83bee8c37ba6d572ee1a155f63f288c6ba64720ef7732b4d65fa9898ad6ab3d45a6699e8ade739a8af58dc83baebcae8a2af4f0c8fb391c272e19df3adccea5a9fb94da3f0a916a442e4be9dd1ad56e2495fc53cb4cbfa0b1ac96afdce0b0bab87eab31a88d0980ca6afbd95afb5e8770eb0d0a9f2534dad44f6548a5582d4ca49e72a9a25d4d3a6ced0136abd4d98f84a2d35512ac926bb4e1369fd01dbded3819f5b65caf1ce0cda893557990701b754b85a1de7b80d67a2b4df55e641d9c2b8f7f603f2d0999c3a1dd46b456c789faf344925ae8351559e5b8f9d18cce8fb89fe03b4c4aae54455747c7b036d1ed7b2e6d0ef42acf471b2ebdda6038f4164747d8e41c94e2ae7b29abe5384cc6c3152f)
(br 116
(pk 7 30 0x105e5caf7595f5f1abe4ed3f17b4ce6a2453311ef4e92ad5d161d3ccf86bde493d9d6911528b2cbdc8af7de789f6dcfae4af1ea9abe3f8d47c0a789af3beadc5dc557c921a44c11f37b5723dd0b3e5e0a45ae8b23964340e19beadd1f0d2b9c8998c1773e18faad9770b4d9644b0d44469f03)
(pk 9 33 0x171cc12baf5cbb4e73319a84c39da361cee8d0466d3ddec80fd1cc7f868a5549ad56594fbedd1682d41819c4babd858dd30a0d562909b94d4e77fa98366ae1ce87bdd24ed7284c04a61aa20357c9f637b2e877517dd68365439a7639bfda6236705234ae1306cfa1e17018b2ebed44d70c7fbac5341d5f0290bdaaf43c05224a57a462a7df4e935d2ee9d6a71d61692abe5319a8edfb02d2202af01e3e3ad5c95f5d9637709d3ca12d5d404ae0b0e8d25755c7d653982dbd31bb91988380e75b3be43a9ec3eecea22edea17395b809c475ecc117bc3ce8ac86efb7bcd38c3b10ce58dc16ced54dd7b90794af03a89d257fd39cf4aed43b2e37769d5f7b0a2cce6ba63cbfd1f00eae8b7badd5f1b06cd5a68e09bcfac3b553f6727b39a887e8b7d4f8e72602b7638cc05fbaafa669a3af4e5539e5459c6aff15dd38614fcabe0da0ead517bd7a72571315be48a36546a072e2bc17219280b2cfe838f1e9ecf3ae6bd7ce11a3dbcde866467099d5cf23b238a98d8603a3e492f))))
(br 197
(pk 9 27 0x7d5f85f9d82d16ce9b44dae67607c9b6085ee936ddcf2cec64e738f0bcd4308ffa19412c404e514976ef48cc16474a543676f7c05ca5551d3154ba9febf7a45e6de27b23b4d4cad7bb3a54cea1432d42ad6af46cdb1f02c658ec95773a7e85fa629214d5c4aabd0db5c5ef79e52b4cf2f60b60a8ed38a65975e0986c162f5169c7f1c36ddd5f757a1f8cf06529b5325545b4cbdc4968fa1ea2035f2fcb2da701ce6a22f3d864263333abc8a0a0610be6ac5f86357a554bdd4466670f8262f33b6b5d062a6d2702e3e098183e6b41112e22a6b3c68543ce5f6d700eee2f57b681613c1358f4065ffdc71aeb2949dc66bf7db5c058f9cd7718b0088377e7191fc06be0bfe9656202ae80306589387f02326d2f3fc2729df8043e6d1b06d9c256b9ced5912c7cbbf106fecc8f481f8f827be2fda8f9cd7eba44807d9029759c6b47fd00a3c6c479386c8976496c60107d0b5a56fd8aa5903e047a6a33d7efbc46b2c9284dae8f82c5f165fb69fc6469755f3881c31d)
(pk 8 20 0xdf1b1afde47818164e098c801ded17d569ae081a071f13e99ec540720e4956af55f5309cc666252081d58ae3b24e87b5c0efc038346c661918dad1f1d8323582ad511eccda61b2c9049c3e2083227a672fa1a8fbdcf6bf0ecfadfba419709c27632b8aa3e5e0141686d490ec73f8e76b7e2bcfc6b2a019384e5e17d7f0c832ea2c4c54df6751e478d83e2ea9a3c9c8f01031a8d02c05ae2a8b61df827bb1f05))))))))
(br 87
(br 162
(br 155
(pk 9 30 0x429aabf2d22d70d06cd63c6617a1421db0cf217b7459e4ef83798fcb7293d814b736f9724bfb9b6ad0a61952ddfed98fb6e7f8d85e723be31fd578a5463c3c7f4cd875dd0f0bc29b72b087c977e86afc32b6392e9be2b17f94f96caf31ba76b96e2f7d9f4e32dfdf3fcf3309971e1736b905eada8c1c8e5b74431dba2cbbae911b123b147c3c4f99e6343d1e9102b2654170a46b7f6f863694d578684eec1dd948871deab72588e368f438ff16d367b632de3dae916d21832dcbf19e8b43cd50a6b864c687a15a1909ab69784df7e4f2872e828a9b46d075f25c295f813a2e4437a9706fdc32b29abed6cbd5330e6cf60dc781978c5178dcbe661d1e664d9eeb7560651d6e2d8be13034c3a114b430ecd56ef5bf03c91fb0846a99eee97e0a0294d36f76dafaec8b196af028c3ed4d41a2c57775cb7ad2ef2206cd3a40f37deeb2978e61f1f)
(br 125
(pk 7 23 0x17e2f05f6a89549625b7104bad60ddd4d2e78d97cc6726f8bd7e5dc6a94e15b97a699d7ddf93f67688df4293b4594cf18aa8a0bd31ff241afcd4147f7b368146f5c2fd652f7df95586fdcb7fa02f7f7a4d3afe483052c43a95436fa439460ade1e10a6adbe75ce55687bed443657417d3de391f254d2aa8a0ab5161b2ec872b9fcc6fada34517fc3)
(br 180
(pk 9 29 0x368ff5b3f8da192edfe524233d223fd8cba0a25f22b179087e6b2985d3bb627b19b68ad1c2b1b65f37c54ba95773691f0ed6e570cf1f9ccd37cbb5e0ec5c2f2926ddceb2b0d9037462d6c4261e6c2dd117a5a1aa54eecb5788e5675ddc5e7b3925ad8add8e359b2bb2f9bff314c03dd0514d0a7b510b41db1cdf1525a532af433d8ac0e5b16d2a6c2e1592dbbec532d8bd6ec721dbe75c9a6d795eaee9dcd4adf6a25d7f8ef95d965d4b2dc5d2243ab4fe9b8221057b56ebf4dd712afc295ba6ebb510a585d908bb3bb3dafd1cdb7b11a80a679298d8f93077962cdfcbf4d2d818c3a49b4967ffb0fff6d701b2eee15a450a9b5bc19f27d653a57ecb792c52217259cbecfff4720d8a534e72cb5de6894175cb7af0971f39da15daa3e5e252deef8e02bf9b45e520b8bbee8d3ebadc7a0363c11fc97f67aadd8cb77dfd8f)
(br 200
(pk 8 33 0x21bf70b6b665de093469d72d9e6bc698221579ea1e4fa1cbbc59593f86517f9778f1b4b64694985d6555e82695f66bc79452c87569fe21993cc59a63e28afcb683d745b0ccc47d0577b6b3a174efae358f7cd86293fd5cd737cf1a655e43aef14add9682d985c56ac9a631527f0d1736578d725f8f92b698c2e6a6948f92db94aec319978b7bbf970b3a425885e67a3d9db975c877d8ef8d72f03ab4bb43c54534a7f8573e4d999b5e96b45aad8657850d4b6f8d4492c629a50ba1ff4faf6514c91c6b4a2b958dbe5ecf33e2bbfc15f98f908d90f20b959e69759eb641fabb8b6992585c872147a53c83cdaf657248ce9ed45b5f335d73fc9125fb64ccb5392556fa576f8425644a1eda51ad4d4fdb3417d559a807cecf77e1548bc90e1b9)
(pk 8 25 0x7d01dbabd048b0bbf96f0f4887f9ca09a7149ff0dc9698447798547ee37b0a2cd25dfb3191f15ab974a83b9b0d803290a55dfc2beea8f80d96a21fa618790f15c1857ba834d91f87c10ba949eef7bc8fc36cea89778b3db6b9106dc77d2f316dbc6bb07768f9a70181dd5c7ef9a611ab4abceb725d9ed296e724a0efb45f5c1bccd4bb410ead885db4692f61a12dd0e18cefabcd21d87e4380cbb076364a6a579666eb0f6194997222ed0f57a110ef7e0cf85e729b156d3ec773df23e3b9aee5b4572f57dd2eec61df47c736e94f614d99677e1e5d255dd0f9848714d6e520b8ef9afd0a494877d7f8f)))))
(br 134
(br 144
(pk 8 30 0x933dcf715f90ea9f4595fc5ef28aac577e6b8bac9662caee9f9a7bf296e05c5e94e374e8792d16fb0ec2e9dd561b01592aa527630e097d64bdefe50f01c67a8a6e031e826596ca8eca3e0b91745f4d3910c963e158bd7e4a8fb89e80bcb2d38863d35818822f06163c23d17a6c55e212cc7c53436d70141150b877e4db7e72036909ff2bd2aa3d5a8b515f9c38aa6d0f5596df6b2026b3901f581605fb9ae6bf2471d3c7e0805c297808ac4615c7dca477a5ef2a924234bcdaf40282f508f5d1f5b26dac17eba51ad3fb55625fbeb13b2eaa9e4bf88235f80ab7cb66f7368d92a0d120aeb94227f7ef73ae0b698c97e9ae14c087e5892cd2e24dd78241af80528b77ec7268d8b736518b3957)
(br 158
(pk 4 7 0x1717ad996690b07c3641da418f)
(br 126
(pk 7 25 0x8ed729c04df7095a14ca7dca4b47928f4f6f705db134b4afd3e5393b1525f6385c95aef737d0894f405c24fd7f9137680e675700e00f148cd24d3ef2632157ad9c42f8629db55f42bb66f9edf33198734a3ec3215fecc42925d9b7d)
(br 168
(pk 5 14 0x129cabe0f932966d916cd6e6d1b2bf2abc2e020b)
(br 178
(pk 4 8 0xce9507cad8afde4f602c3)
(br 90
(pk 8 30 0x1226c2293b0817a92dae15b8dde0ed0e3e0cecdd2dcac01cbeb15e1e014a6b9292d3dc16ae7a00a3b48f3d74456c7a1c4b4ee9149c16c55f008d922b232704cb0b30e8b3c658b62ec90ebb8769b964179b7e5bafdb1794d21c169be1986df35c05d6ba84022b09aba815690f045d70cbf9730eee14b3bb66f8d755a3d5acb2256d74d267722bb0eaf81ec157f74dde4934cf109b75b3572656c568b48a8bb62bdfa6e7201f70d926f241016b7ae9921d22e278d16595d4dc8334432eb486d088e5b76d97ce933a65b37b86ce7963e2ea6b1e3e9bbded891f6941a444b0b6badd1f5e2535d0bdee54d21d16e21b37db10ed5e599f)
(pk 8 29 0x6bdd392582cbeedafcf669674822ec1f2bb67b4704b04e51fcb30bdc9a16127aece5bac5777926ec44a264a496a3aee272aee4330ed02cceed9b8da867c45b949508a5eee287bacb667418f505775b95e4467395068f25d5dc60930cd244b76e0af060d28120ce442299a9f5926a0926f2792a9bee487ad9652242bf34928b8992ba3f04c39042d309643635e6a5d162bb930e9b90ebb928ad30f120dd68fa6a4c17f223e161b57dc4e4175d9a49768e44b376224d3495b6453e72b68161745b621d849a1de53ed735fadefb536879ef34a4f7831d655820436dc14a845a1d3c1028b513ad29b67c7a02f6ec5ae597120c7adebce29a4a4b5e57ed88b3b43b21d16a2c738d7c38abbaf947af258a8b1d07ed5e0b00e7530a6e9fc3)))))))
(br 155
(br 146
(pk 8 27 0x2bccb011a72d70cf9a43adc2b01764df5bb49e62c96019130e2384267ba4b37def1eb66341b6deb96349603e5ee5e01033ca680d967291da2ea6f16b8a8939115966c706d78340ddb10ce5a63d7b8beee1a66abe1e55dd919ad9b2fbb649b4bdc0a5b10de42655a46b40704c5f395cabc4395922066325adc01d0bc8107b22db961616ccead6cc0bb287a2de4436583596af07f0f9135258968bda6db736c7d1)
(br 168
(pk 8 29 0xbc84c6c35b8f4565b1305e15777a87e4b4b79a43e3c9f1b2dd774de231ec42f7f817471acdc5096e4dc71d791f3085e871a8bc179c658a5e59bac8935c93632e3d7e7f81463b7dd4d469ba9badbed32d1e7b5f8f7c2c1b34367fa3fc96f5e1e45c4cce2f81dedf1a818cf2209fb81403860dda25c4dc805092ed983e670194e5d0bf1efb15e76cf1e6fc5ee2c33fd1e63168eccd0100c7a614719d228fbb199c92c31580da41d8d4dd56edcd8f13d9fe64df73e3dc893e43b4d26c5c8146398402eea045b26b18163cd3ed87226c7299ed36ce3755b028de5)
(pk 9 25 0x1b1b4abcb143cb74b9f74ed0cff45bd4874196e2e239456cc382e931afcda69f0a86df996040b2f0366a17dd3bd4cbbfb71e9fe9845ec65b828c81b1a18edc651687b95060d03b11e6fd0602a287a2cdf18cbdca1b339269b5f0d207ae0d8f16cf23c73f96796db06dcadd55f5d8969ad3b41bf7e8b2ecb355b6a0c655ec77d9e4084c0d0134b7d8d1e9a676bb908e792ecd22fd765665f2ed19e025b898de2728bc3f19a0d0a692dda806b69a632ffef0c170582f03693fe444380b2185f579a6fcf217ada7c044c2f277d19f97e136a0085e3817f6391c8ccc228bc67612cf6ad34197fca2f45c8986035609883138b22c0e4981df3efb55a4743086ab48bc924d24f8c86b1cd5fe2bd7e02160621e523c8998df61d8fda190fea3a7cb13e6723beca466d9a44f1a8bd42e8b0b02d8ce75c8b28979e4561a3df225245ebbdefc15df8bda916d7579545248a1cd7e9c328e6ba2eac0fca443e75aff60d42faed1351c5fbcbb2afdaedb2cc63dc34189a69da632f0c83535b38b396ac9a67843878a8084f8a1)))
(br 113
(br 151
(pk 8 23 0x7b8ba82f4c523fb7c0b1698e057ba68a486699876b809793504e768437b02e8b3a6980545eeba951a63df4d872f390560810eb2c94e505516743bc0b37ca634671e1c55b43aa151f7d1d95d7de09edac029182d9320e6b4a1a898d7a2b50d36f4925ef0ea14c3b39ec467d5365f02a3eda555435170e64c0e09b6df9c4051fc698c5d7dda69a7e807e6da1259c3b44130d6dbd3d8d9ee72c1151ef531a154a1b00e72fa7f1e1f84fa13f75d4fa1ba867101979d9bf1f4bd5c1b1f3eed00d0455b56eb8daebf0ed118df5b506656c820172ad817364d16905b4e49469bef9a14998f9ed9dab)
(pk 9 25 0x5e04cd32cfb9ecaeafb38696c9769596bc1c1df0a0eb90409063e41bf10f03d900f0e8b89445647c0ed36b8bcd747d9c83562881570294550f6805b46c2f4d0995f88f4b3a1b47ecbf71c3551ae910d3969a62f424a87864ec26b81a2c342b8aae2cd310a2f1301f5dc4ae6b125be4cbe95c6c138f8bd390ba5e08123e067cdaebbcc1d6780bdc298215b7c66b280ec9df8fa2756019b3e80468ac068b1df2a1aca88b3ae5f8b98f3264e0c52558b49a5e17b5c4d6caf8525bbf019e3c3b7015f713578577e0a818261cd6d7d8b316844a82e9d5c572cdb884056f226b8a4ef9b5053661d0a13459a55f1916f04ae9a41a13498c323382964369b3d8bd1621b68d18e04350427f41a836d4d8b65ed325bed16879f7a757cf64ad70ac2f5b571932bb5d7f04080467fa5b9a358ae1f110f2bdde767a71e929a496c74d00de310c262f438d0ab76d170d329b6aeaa2ce81609b5251f3e9785e5614f4cd32b7e248d854cb2569b620b7d7366e32df943a1d5062f5b997f))
(br 106
(br 190
(br 144
(pk 7 20 0xb7396c4849f0ad0a3f964b10da195bb4b247421b5dd6e3d0d4deb9f1ab689b5060c2b7d1d8045c016b06cf87e87add5610d64064ffd0b0aa561b0ba6d5afaab5ba0c5f3ad5bf66ba7d5a8780c58041bfa6a7d5920eb8a4ff1e1ae85f4bb7a876595ef9109a8d4580a38dca2a632f208ad7e7202b757)
(br 180
(pk 9 33 0x3682d33d6bc1d7a53b5def11a6cae47c9be27ad691f5775a98578f809778a46ac8fa5f2b416a7eb5b5f4aeced96c779752aa9dd1e9740ef788c03ab2d75f09f77180b60a3f7556a201eb4c6672ab2cae2305bef47394ae714880b5ecf7214c8c0c537dbf8e5794acb11b99d36363dea6032a20eb86c5629059fe595b8373e6db8c0522fa7d630196e930e18294f19c876537bdca8f36daee0b6c596544aae3f2453e70bca7f2df416748679c2f22d1eb2def3acac54fba215cfaee71fa0b35d5c8f87c5767824135034b42b38a5510598ce9018b08ef24365a6d7a0380a44c671fa5e6d0a81acf36dd714d99c9698cae25530479308f84a72aaee671508dc0e019f1588fb6eeabd2a875742d5314c2c5dbcb5d3f4d94e2b2980ed4e1384a99c2a8e53fbe0832d2ebd477c52c995455aed608d51c2e71573929cc603fae550b8e789fd3e230ded0abd55617479656786cf0e0f9db6d73194ebaf284bb62c25da5e838bb02ca31f6c75d167f3752f25b2d227284bb85602bbb6af42f04f7dd121b94e0b40e01f2de42aa657f093eda41bb92cb2727f2123e8a2c43e520fdbf)
(pk 8 28 0x8a60afde49369966ea88ac5d161b3fb624a2b97a1e338bcd7e90405ea21bde8b396bb185f866bc7c6b9ae022d7d57186aee421e9986e21b8fe2f89d72cc3c7158ae5e6ea7a396c50687459ca94c605a53055ef3c455fd5fb5d06453e2fe1e78ce53bc77c165948b6a7cff3f86e61087290a4e404829f7b85f28e6897fb119dc12b169f0cd8f930def38609775e6b97b2c7a20a1c366a4b5b4ff3fbece5d8fd422b416bd00b2d0c3c2e5d54483f64b3588644e33e2f15cbf4259876bd79c320a52a03)))
(br 218
(br 180
(pk 9 27 0x1badd2b4db75561b473931de74a55dc16aed068f857dd219d25d54c128bf1debb976137bf6a0cdb1f07c6c84a8e5d9caf43b3fc649b673cb7c540423f90b06d5c23ed2245633c040683210ca0e7befc9f0384491c5253bea3d8eab09afc87699d1f0119e03f285611b8977541bde4719375da07785a6c572f1c775393563286d56e55ffd1f6e2da8b6c496324a84fa574993e71fa196d131be9b5fbde42158cb6a0c8e1326cbf4778892bafdc2f21d9bf1f1ae16af36d8cf01212384c5ef7aac54db1f67cb20c56dd6b94e1dcaaf49364ada53b1e7e2d00e46eced777d298b33a4bba5676c707cb702fa5df2894c6e942d5985203fbebb85c7aaf2ecaf7488f3db74ab2ba770270fd2b4ad4471594af75ada8669f594bb26c1deab56dd01fc8ff427bc84faf7cdb6bf936025442017f6768fbf0a8188e3ef8f284df416a2ab1567369fd1e4a7faddf4baafcf780ec755b533de86710e86e82c1f967b3bc818fc1)
(pk 8 22 0x15217d95d1eb70afcbb4562505eb8325e5f8192d0bf0c176af96daafe2128cf2ec06cec7ac317a19f1f6fe984e577795785fe8e3b5f43257a1459ae2e5ba2e7d362601e615824fddf2ae64ff06171e83ed8addf43b7901906efacf17a6f313eb2cc80d2965c31044f8a3e411cf2a1e72db907aebf7085cbf591e8943272594d950a762410b25c4c33a25b97beab8322ce092a1021ce1857c3e52b5faad5a57166053e637b725c145877d0f2ba2cb21b170a4af96411095af008af914f62261994fb62c32b858ae5e0b819862f014179fa21158096ff47a720383b2a574199c06278e23e4be2b05b12c957960320f686656712115899059653fb2ddaf451615212ccf9c4164af795cbc8386fa93))
(br 225
(br 151
(pk 6 22 0x1f40dfafe4a5d0efc97547696204d8c085fee7bf8976d0de469aa3e2aa217d8e976d764c641a500ac4761af43e0882540cab99)
(br 180
(pk 8 36 0x157b4943b2124ee90409be9b6c46be44a36722b17eb8c7d73fd2d20a24dae95fbe8644b359fec98cc6ffdbb273678d741c1f79b40b47e0865f4ef86baf227924d64870940b6d100a77af20bf98c15026324df6db9665bca8bc65dc948727547c6792d22596630cbea0a44860af1c1bfa2f10876bb837f4bb178c9fe25eb80c979a510c10a813693ba56bbe37839be7f0dbe8540c837e173e419071f212edb57ed0d220991d7ed70fcd4ac834a0c9fd04bb2cf5864dd84d86081176e415d6b19d67ffa18c86cb1fc4cbc63acb6cff1)
(pk 9 26 0x4e378cbf6317abc2f842324a060c6323fe5a17d5df025fe399c431f1fd0f25bd55f04196394eab47d064419499f4b249b0f883b713387e2901966f543d22828ffd98eaf589c6ee7110b58cda1a8bcaee58a44936392df637dfdc80b3fa148bee0c4123a0c94a2461b5581fc1029b5d0a75347d4404c6f7e5420597aeeafd720a1e449e32c43f5df5c66b4f8a8fb8e8f91283222cc1abd777f84305887d4df5d5faadf65885913164bf5c2f917d3de0d04d77f10e19efb9108bd3eff3952912bbed006bce4263fa4496c6154a31a4d04b15dd8e18e550ebb8884949341aeb2d778f9e9f416727f922bb43c936d59e6b07def148fe8e393f8ef912913fe08dac7f68331df4b2636d1df05a538ddcb1578bd0e0d3853043b47c166325f3f96263ebb626bc198eff104a4093e5d9075cd695f5086a327249b1d7e2ab8bf9127bddc9b833e9ced20bfc6d53d7e535cbc599c9075d8ebb95fc48306418842d5ebbed1fc640df2b5d8c2ff78983e2d11fe50ba33cab4e4a5dcb0660df4910ee9f05ae896b5c50704829f498fb6dfea71c38ff91ab31dac472f99)))
(br 197
(pk 9 28 0x41a38971da6e182d8afdee19958f55e57aca1e25b8aee58afd77c66878ac65e48f5fd11265e0318f0483ca3d0cb26e287b2c09058c49afcc68231f901fa096afce56ec770eb2bbe498cd164b3e8080c03aea86588f4d856e6b4796577d0fe9cfa5b8768f5945a7792d1482d0f198f506498fc593be26150e65acb2c9bc92601865325e212b511095aa2e3043f1498c06f29654832e89a1e2a6de2fa7d5d413e5511fd05b63fec4f6eb9763d39578766ba12c4358fcac33c56c73910d0e7978ce22b7f2e9df0cd8cd74b3fc8fa271fa578c683f4576e65a886c0799c1cfe78c870fc3642c7121f680dae59e77c522a5e3ad6e8fa3e0bdf6c4364990e4eaec9c909b0bea53ed5613277d7327c4d7160fbc5450ff617948c89dc96c123f9629387479127f00c2cc6a27610219e333872c5169c602038048432db9610dd6bb6fd976067ca51f71d6e0219355c744cb2a0fccb337d99cbb6336b2d26b234827290fc4b10ecff7d0c82d6e2fc3)
(pk 8 30 0x109284a553ee25fcc9fe8f21e08766f932e55e6347c01176b92c0c33e7789909e580c874185f47c4378c0142b1128f18cf099ae5d85dd982bf458114ee9beae3a4943b210e919293923f5e0f9761472ca818d74a72af8332f7504c86b2254147c3b6ebe483f405dd2546ba59925c94b305ab8860bfbcbb47da66db0be0c8ec1f6eafb770e92a218fa0cae037d6eb8e3841b36e4b4a62b032312d2f507f790ebb0482e9393faee1d875aee0a10d82bef21cb14c2c828e65b7c2ed08863fe48fb181da5fa4189996eb1900b42061d97672e21947c43e44375f4df5dce9bf1a24d44462472c93bd4f886c718c682621f915ee83508c6325e2b80a0adc167f80ccd97d8035f814155a444321c162e9f24cbb2a180f757dc3)))))
(br 190
(br 78
(pk 8 27 0x10a6aaf8094deeeb29c9247b397b5d560f86c8421bf25e53de3e5bc59b59d57368acda8405e4e2d26bcf9b6bc5e52792a5fcd84322fb258861e3333926af5105fc928ce5e9f4da382917017d7ae910842c0806dcba19dfab8d4af361aa1010b9b0a45a5f4292b8bb43854acbbcef795bb1bf1821514818fa8f213c60283e4dd48c8e70e1d4ba9557aab1523e36033ae6c56f97d1180aadee9b3db95ef01df9ae0203ab8987bca42e2d728cd443b15bc8aef24a2bda7480a44553e985f45e03c3)
(pk 9 34 0x17e9f0557e8e21eea0e086d97dc2a22ea0ece41d32be67fa34d1d45fc0bc311f677230d0869af05fe6197836f67d6b85f1f01fb81f5f8bcbfc365f352e95aaccee57bb4c1a366bc7beed368a9ecd6511b338ad7e260a51c63287c16e18bf6b2f80ee547cce71823533a3cf1a7eab5df25511df02410b3185ff55c686f19063d16439fdf45c0745a1dd06f8deec46728a9c55d1f2cca68e6d7b15f0c5317b0d1f394374536d6799b4bc06af9c9ef4cbf5dbd0a777e8ad1561bad0a83536b80c5e5633b1a7f4885df485c2da2d7bbbf56bad3f08c374a907119ec06d74198dca9d8b3caec339bafa7b3180c0e69a9c69b694ee9c9770d5f3dd165f0ae2395db63e4b571967c2a9b29433cb7de0d7bba3dc71af4a7248af56032990757da62ace698ce44a14ae57ee69bdccea28f7d898fb47f2b75783a38c839cb8e47d8ca74cae136a491cf6f7867f72b89816064a4f80da68f951b5579))
(br 197
(pk 9 22 0x540cd0816d02964cf745e178859d022aaf92df7e442ba1f10bdf3fc6ceb3efc6ad3c9502b94027f8daf4668bc700ddce2f251d75e86d6e2f4985372df8757a56e8f3fc6a5e1b7bcd872acf122d2926d73f864c782bbe47cd408a9ae6bc2d7cdb7a42a6d5ae1c676ff1277a96a214bc99cc96ead0cd9d3fb9b2a8601879d6e1cd4a4020170e4761adca926fa5f9795dfdff905a2df314b5c8e69217695f588a8b20675a10adb63e2fdf6b2f715bac161d5871e7e9e942bd33875391e9a4065515c73682c6c8f0cefe6c42eb827da4c4c0640ec601efd1eb3cff06e3e0d03348ba0700702065f8c93732c1e605af00ebf7bfd511aca374562c8d9af1e29f1da5d4da3ed30d974360700ea3ca4782b387f42fb7131dacd31900828d3b47f4a19eb23fc3c33ddb33fd0f1fdd1326ceccd4316d955d7c6d64b00d7cab1af16c274f7e7106b61da1ac6fd95a9ddd38ae778341302891acd8562198a4d86649b0580b3aa22b7db8e380533f429878fe20eb6d36ad43cef84eed85cae9c89e23be990a6eea287a1c991adaaebfe085efb3f8b2ffc31d)
(pk 7 15 0x2fc567b67416ab1ee56d21ae19f795ba0f863471b03bdeecb4968b63abce4c6618ee34e29187c5f5a41425051a2fca97e8fabf7414a9e988c056990e4215bf3499d0f84fde159701c1))))))))
(br 77
(br 134
(br 151
(pk 8 21 0x36c5972690db1b2c53574450bb1f9259e4a80c034ba1e0534e58ee70eaad77d3b8cf2c045b33a992c5487ef9ab80403b1859575b7957a5f88e46dcc9f62779710be3d154ba64d2138d82d763e2512b892fca7726b8b95431cd10979caff304c7e9915e69593c899ec364b5f636df34cb180c8a5322f95792faef1b6e770187ef99eaf992d17a6abd2f1c251382d964b62be672b109c2a7caea7717da6d3ee899d7e73998e726f67ed3f5b5eaac73e3f9384f41f81228cd0a58cb8053bcc99d19bec9b0a2e15019b13be69f715569b13a5dd387fc45e9381c1)
(br 159
(pk 7 25 0x96160fa779a456bb99c893a5968ae62b1bdee53489655e3a57115853771cac496a77ed3d4cf12c2bbffa5ffd9e6be759b5098fe625797bd968a0712becf91f79910b8bf6302457d8948f38d5f1299eae12ed13afcb1179e30bbdcdb1098f14ba8177e4ff58e6442e2b07e9f020ef87e2934a470ddd844185bdd22548968dc8bc50a0157368b157afc1)
(br 167
(pk 8 32 0x7390eeca8dfe30afac96d4acf2ac115097b4e95909dbe158adf9cf169126bcc3cf66d2ec14a256321463693a494bc61c278b861ca4768bce92cd968b6c506d48f4c68af18d273772082f9b17e91456850e8951ce782ae48b2672d75811b7ec54cb593d8f4535ffd362d27da1129f1c18f91f270879a8aebbbb2692ab8ae73e919da0be7f6a86275515df63f1efad87c06ac64caa4b41966e70157ac86343ca185f14e4f1887da6dbb8b295f4ae72d0ea4ed3e82267917bdc5b724b3d8070cc6d48f47bfb3719347cb28715a50cd28557a2c4398d165e7493b759be19dfbd4aa0b6cce2c3d3e15c883a8a429ab4b4981572af31a2fec962b8ebc87e9f43c5e035f)
(pk 9 30 0x2fc948e638ccf8c673bad95f2912aa95f570cff71879a148d99649b94ae36de302eaec9e1817e3f0b5657e1e0a416e3fdbe80eca23f569743fc8f183e03411df7b8774b89d75e466979a1e55a20a5b6692e3961a8ba74eecefd987ea4983f149a94f22715929b6457a90e9dd5e61d429be8792c524a422f0bd7e2c51b2c881f7da139d8d36acd26f9e31b67b15a1ef522f930e45b292c23f9910b9140c8b8615a45ce172f2afe93b519b8ab64c70e4ef56e4ab7dc29efe18e487cef8e4d03253efa73df911e58f56c3179be035f9985b25ab43e1c632efcd2f28501fac501b5d78c07f629cfc8b221fa1e970ee337913a1688efbe6b23c89ebcbd454890e2f7d83e52fa8b31a159d259f1ca5226e7715c94c6a868f8db16d0a0fd90be42b9d00e3f01d5af522554fa7e1dc57d6352aaaf379087acae4b9d03f566a47e0fc97abc98a74ec87b18aff42b862b8ec0b03033ac95255dda5d748e7b0dbcbedb3c686136155de95fce9de641e9c83f4821f2f6cb141582ec80de4368fc897a8b3e3ec8a0b9d0f1df0ea8a1de881))))
(br 162
(br 155
(pk 8 21 0x1b63e56ab23867efe4f627318077f8866cbb8632edcbc2f792cafb6fbc65591c562f551e63f5f11ca81472f8cfae70fc96fb0ea294dab7b8aaf196e9fb3d5f5b23eda4ff391fab2ec6ffd9edf46c47d2e88fbe4850aaf619fe5b244356e8e2ef1761977fd2148d583d47488ffab0d80f1d1f037e8d3abf693eabe9c5d85489de6630c80cac635d2115a7c4cfac32ac9c9dc4c8f149f738f4c6c34d8148fd58a85c478a19fb6a0e58c8e1a5df384e0a397da5f69e4e7cbaf06dbba533433cafcb7acee3196f970f035a97934735e039d20525abd1626798df61d19934c797f44bcd2a2db68861b1e91dba86bcba711de3cc28f5d3a8dc35ad12298f620ef8fc9601d444e3d2587ee56f1f8f)
(br 125
(pk 7 30 0xd52ac70df477da914c2bdcfb5b0d8bcab7b2ddbe61953ee89569de2c58a8f4e5543d7b147a33cbb8fc4a96b2827c701add046b167c515d4297b568b2161c55791529c38276e2f1e87e9dd0f25fa85d7261948efadc2603258ae9d8e45fa33c29878bc3f258b8fb0b864d2f515bb90b6ec72131a2d3e794a7b17cc93e14db8d)
(br 200
(pk 9 34 0x57e4e7bf419948a2d1e8acb13f30f3baca67f9551c0d4d2b417cc94a6bb2feee5ec3c1b1d7d1f36b446a170fc965347beaee4a8b14d5897f2e72aaca87a88ad7e70e1df48d70c2b0dfd88532b75dd0f59446637d1ea8ebd0e9e9ab5fb51ae1cd8369729b87de0daf42e8b37c56cb5723d322b45bde1d2b979ec11d12776751756bf3d86c9cd4b6999e45e4ac34ee2b3d8f23b6d4d178cc567b7bd048bc3f551851771d9290b0cff55a6c4e0ca6f986ae5443e2adc4ac61a471cf8bcf52b45935b478741d678d8362af7b1135b51c64229157cd6e0bf7725f2c322c3c8b16792b00e4e70e16becff723c836e9e2f39292c341bf619c58bc56273fe3e4f8efa64942e33105d3928a4ab6aff72265cb877dbe305c5e84991b1aadcff2b86c379a0df19e3e726497d4431f39d6e1b3947df1c3c6a510b92dca3e16be323fce41291782e94b70bb9c6cfa639b1e4898757164bb2664eac5436f247ccc87b276e1a32c88d67c6fb6b0d055cbd1986ce454a45319b9c5e9f273e81c55b)
(pk 9 22 0x4eecb0d93b92c824b6c6dd161f9e306ca5973e17015c9b5231f1ede403896e76a55156bce1d872d9e77515410f483f6438cf2c4969dd56219c9662a15b71792c7db120e5c796e296c522438a86c29dacb2ba3e72f50ba2cac2904c530a4533f519e61bc890e4b94db8031c94c2aef8bb9c963521c97299f3e868f4b7171b1fe9df0f27c7e149584af539ca4e5aa7e1dc561d198c9b5ab43fec170d05316dcc665cfa1e9134c588269579ca462986f168430fec66a21373be80e28acb70dacb3e2f27eff2e909fe031e868ade522d4b288ed43a335faac528b5b43de3155b8b883e7820bdffa8a57abf2ac503bcb9b1c8a46c291e3e75b1caeccb6d7b1ebce8b0f2bc2e5e3870bd105d283f6310ae7e8b71df625d4b94c527dda9b1cf9239161e7d631a97929b44b5bd88e4963e69cb7ab8f9a99))))
(br 155
(br 192
(pk 9 32 0x2c56fb154d0d9ca23159be2be772a6f39be1f24d44db66d0b1074919e02334703ec6ed934a89c685c4d1a262165bed755e2b10a2bef69222ecd42161715f70d63e27152f4b88e7a6d2ed757715721cabc477437f40d63aeed5f6faab1188697298f454845e33138183427360ad6e338f8091f0b5581a56362a099393b23e1f0b93f04cacbcda27ed885367df52e1586df575c8f993a6bfc0b10d67c790f4fbe8cd54a5c97447fcdb380dbb9efaef692633d368782c04ff09be85c5e320ca7c6bb4930509c0b10e56855ee25d70ed2656f9fe368fe3c1fb8a7d163be2ab7010a62cb956da17c5e326d4b084651e7a478b83997710d3b58f258bc57f7c9ea0193b88143239ebfe9f6e56e8b3e68ac60caac08567faadf7f18bd0b37cce4ece4a7011718cce292f51c3)
(br 202
(br 52
(pk 8 34 0x33fd9128782ddb7b809ec432cd8e9f7091e7d926af8d4fada44d4fb3d8dadc9136f380add2e8e4fa452d1605bec5c35fb3d86ffd8faf3e9742d093545169f01457badc2e42fa1f1ce19b43429b73fc643323aca8f61a9ce17ba2d6ef985c966dfa7b2f12e9a335b0316d867fa292d1e2f4d0d9b0078f339260a1486a3e19f20ccbc439591c6d42fb738c7dee058196e327b23ee41b1e0513)
(br 42
(pk 7 27 0x4213ab05d2d062289a3b846bee356318cbc528f92e1925ed2afe30d11cac05cbfd9ec47516f9cafa139b2898db5371e510939b3dcb8185b3e5465c5e8372b8406fb1f72e66f8f0c9705014abf25b4db39443e06dd10a2a3eda19f25dfb004687c7a673d814966d8f6180fe611c0c6a32f28b4d5d47c8f630afde15b3975147a554586a6a11b)
(pk 9 30 0xed8651f20ef8c1f64c6784dee3325d9c2a36739490b1e4f83ee103833f65103e077c6c610adaca2aa241898bcce6fa4c4f8cbb66707c348e4312c9f6a2f3fcc6bd47bdc8e239b11c1b7537f31f51f4daee36681719c301360eb28df0399d356ce147cb663098a867dd86e423ed0d865ec0d81d860a1adc7572fe544a207db326c39577af737c79edc38df1a3df67b36fcceda8aa8b61f3682865f61d2e5b1beaa7763601cc3998b6af827e51e9a7b5e9e5877b868c3fcc137d01de92d8dcd85b555e958f3b4df7db91f67d73b53e4b5dd0f7cc7a43966b74580b9c2eaf0996c86e8d5746be457861086404e4c6fa74859f4aa70cc372f48752ad58e66bdcda1901a1e3348a77be9cb7cda932ac036b440cb531aca49fd884c6a25e4d8f0642ff3d48530dba7b9cad98d867bcd86ca3e48f056739dc404b6439c66836c61338979f7141a166d0fa5d5f579ce060d3d8fc71891ba5b8363e8f5b18c6c7fcf9ce5bda0ca104cbc1f0ff199b23d6e0f85c84ff2389fed8f80d9c1a7b0b85f07e283387ef)))
(br 212
(pk 9 25 0x2fc98751eceaca9b3fc5608fcb551488f5421a5384d6547a2de83ce4d0fab6a2a463e1e36a2f1723c6c6a35175799d1f07ca727c0cf6fb2deca8b71af9f41bb427420d0561b914e3dcad9cf68f30e2f5119c6d935500fc3fce341655cb8d593fb31e4417a5c84658e8f17064166a230d3dfd30c3261fd0d4f9870d8b75f33b8922ff11a3e6c8f86bd27b7d07df62a4d1b248b6260d82b9e51ab6a2cda6a5bcd5b2595eff39d8c6b4522158ba29463cf606ed2f16c5f8673aee7b0da68844c0ac373ef0f4c9f96ac33383e64fed1ef7ab138bcf9958472b7d82d15f4920347d9e139fe5b3ec7998b6aa19fbc421391d128fc67b3de364fd5e636d4d0d1a898e76a9dfdf6764b5bbdef71546c332f244e1e8a3ef46aab0191c2efb7a5ca0f9e66cf671277c62b510dc295691258871a8b47b6adcfb8a053dc6c1f0c3f9e31f3c85e8a45136a037288a8eb68b1385ece1a538d43efb713dd7f75)
(pk 8 28 0xb68bf6a28f0da3e35422a2f1cbd81736531f736422f19032dd56c4c4dd596c3e3682eac171927249f35d3d8bd06910bd0a2a6a3c43b4db8e3347d1c0ca398cda063189a0df68f8dbf6e4db1e099cc5f78fb8a8b1cfbce5422b30c5c8ffa0357b3832dafa0af2b4e3682d093f63397b621f259f1605c1827ba83e2b4fa442e728d45cda15b6d9ee7ecd09b62ec83eafadc55f314a7dc51f41a2cc60bf3a59b42713f79f44573ed31c7d78da1d199264494ecf7bc5556632cf01cc3abdf3e14ffd957862d96e4e05ed0336856df1784c062a1b7b1e8d443b5ef1923eda15177941a2c145f0d))))
(br 106
(br 190
(br 172
(pk 8 25 0xd4b5a371df361513fcaa2187aace1cecc8836dc0b690e4b016ecb2d6e43aed77e7c02ab0ee6a725463ddf570d84520530d7c022e19e98477dce58b52f7954528f82fbeb543c54ef30bc50d7d50f30fc2e2a477d46e55f3aca94325a450f767ec9433d4aaef947edf41fa2b90cca4a2ab010eed46a2a2f1e21d566341abe724ec3bbd4e5557592e9f4798ce5a87a73b51a707d2c87a53dfe9ea5404babf5deafab853a94886bce1490e35f192946eae5961e25ea405227dfd19cc248a1e2a29b710e19f6e4ae714abe6a250f9f6562f1)
(br 182
(pk 7 20 0x11e74b0cbb1ea3e63639f61ec7b91cfc4ff4b22f9578042c3f18f14351f91096355f3e5bb1d6529a44d4c74b3fd3eafb887ff64466fb5585db53e5db85baa2886e77d47a1eaf6a58eb703)
(pk 9 23 0x914784216630d9abde21725707c6b5f8ae22ed67d79f6f51df57dc472175721fa213d2bc260b9f385fe098ac7fb5f35e1741b94893dc0ee273aba3e0bc500f86e0d80e671a714715df4d71ce2578b069f40d3f2217715098e338dda33abd77847ef0ec8947db5c8972392f753eed0d6a4e45e2be429fd3e8d0d9093fb4fad41b1f03e29fd098271f210207eaafb47a7f9caf4fc596ddc9f84dee5e18f14355c854538c97de53e29d7beb6d9b6440767e58ae2bb96d158e45c3f2588781e2914f9ee8413e115c0f813190eea03375fa36afdc3ca035e91dbaaec5910fd392b82cf4130190b9df42f9ee73c25dd78e4c77d576d11c7561347c5489ee855e036704c04f75fb968f31f95a70ad144be2c709b9c5e2ef8b453e879170c63befc266eb1f33d78f78d031c86caec601afe440d8a2306525ad8b1cc68333b523d394223e5743c96b763f0a38d7ec99b44d83cd3e5fa13924c079631c2b7f153e1631a7c8b57354780d5fee47cbb82c5fb5a93931b0c57c93e0b8bcf182d22429fa2292dcac362148a0c36f41f3882d8a01c897a961d2bf3ef76a2db3cc799d9e43)))
(br 218
(br 172
(br 145
(pk 6 18 0xe5ef157e660fbde588ac960eeaa39ccc2b3e191dfbd7a9161e0eae72c546e1dc5496da1850f7a92d6574ff64ee2e7dd7cb7a227f14ae3d3dfec54562705abe259f7d99)
(pk 9 29 0xe7970e8ad67be9ce3f39c7a47790fdf48fa1af4c97e422e33a0c85c8431f86100ca66bbf3bea6d068ab2877264309c3d14f9e4725484c6f3e0121ce7b72af11e9f67df15dda943d7a7f8f4960b0157a8a50d3f8f9d3bd532e22a6585b0c055e3934e178a45fb8e06c30674832f15e85c16051f57115091f325dd5d3e940d90263aede45b80661e709912bbb6a7c87430805c9663f4c80bc6ff64fcee013d47efa1d0be9dd3272fbaf16e044f5e67aade5e601764b371571cac40b4b3ee885c574ad42399df41f47b9de49de5d1d53099baf89f63aa20ee54fb5580d8e598f41f7a94afc77c108accc545b7f7c42b5551058671f815f8040c7a0fc7c75e4c877dbd0cdfe17055fb9f809eb1f150585e29f6e255519f2ca327ea5452151d0b97576af37926c95f68f4507c7ada034ee552aa72fbcf52910e542e8e5e938e3935b83e8a9dc2eae4fd16a3b36e7f90aefafdea172dca52c68c376a1d55e9b0e99c6f15105bb22907d30aef85f39212c514030f096dc558b3ef50ba367c7a57394b1afd0b93f327aa644399e28d67df18d6885d0f14acbf75f))
(br 154
(pk 6 15 0x2cf0b44e396aef141d792864e48aae38fda7f9c8b163ed7ce406b743c66424a2e9484d50f73a7d15f452f2af29c3640604bf1cfd82e02ae21bd2bc0ccfef)
(br 202
(pk 9 30 0x1f2e2da8f4c85c7e8f95d1406192ae771f6bd6ae5594fb672f7de8b1a352acd40e6fabcc06bf47a65142efb5ba2f0799c4ac543a5b8350e193fc42130bfdfca3caeb2965f79ef0d33b94a1835e4b35b95e3e9915332ddc514b7451347df4ae8f878df00b75fa8b47c5ef78055cf32e036d10dcfb210ed77d3b9e317b680c3201dfe1d5b9b4bf7bfd06c7c06fb0ea660d8f4c8671600f8e1917264acb7af80787cef027ba833ab09f92be0643fde0d8f14fec835700e6c552d21eb77390f028b5882e4ca14b1e33e897b63c5e0b74e0357aef8aa1e1f83508f1c59fe387b73ea299864fb39990f1c5af88f1570eab0225f9a20354d2e4272ed9c385fec327fa64fb6e43e2c59af308ff14c9c85df4cf6d1f84b46ddf2af2638b5f222d13875df01b2699af855fb355ecef50c2cc785d321fa1e8b57dd3a775b80c05c40323ce93335152ae8aef9563f7dabe0cc0f932ac33398f267ec8f9dea910a599e7d80c83963b52884191dbe7dabf01c69b6282604dabb36858176e05d785df3876c7456d033ecc70d6a020ddb92fd00cccf8e7fb1cb1cab9917458559f451a7d0de26db7116adef7d217170acf01d293e0693)
(pk 8 27 0x17eb205fd2392625a578a8b217bc431f10948844c59c795e8f0b9260609add1fc4428f92d6a489713a4e0e1b249a2dcafb8e167898979d335e4f80e295cc77b9419ce57c5387138cd1fa27d8967fde3df1538c893a5a92bbe92c5e70722c58878e7d915abdc5cfab12642ed2c5498c75f8be1790cc75daad5f4231c274416c9a3c897b98e8e1d288d99c1fd593bccf9768f7ed14eee59a6c4206af9b46cbb951767d9ebd06e52184328d79124b5626d06fca0c3b25a5dc5a718437875527d499ef10dc3eed21a3ce432425721c96876aa538c21ba0cbb19e49ba407058db6e259b7ecaefaf50b91253aac6780e7fb52af8a0d1e4294f26d4eee294e29307dd9199c90a3e038a8cf25ae0e340c84d1f21f78342d1ee52bbebc81))))
(br 204
(pk 8 26 0x2f2880defb753e8be31a7cbd164b417499f64403af0bfce5b0caf1d8a204c70624c05c82fe21d8d1e4aa0c5e1a5781b0d093eb70125a0c31f38cb2ce703166447f8b9cf1f2bdf73220d8c96aee170bebf00b95732c068f8d3880e3fde6180d0f5b9f73e99713196e2e64ce3f6c3197d2acd88de71184064e01711a70ee6f8cf572880c791e5e31f94a39738550a71a7792d12cf8bd1e03139445c26598df63108d24de5320d8f897ee385405065d82c59a67d5755f08409337e354cdbb525fa4cb7afd11ab2fac42ff7110fc623f9e3e4fa1c03cd6e3be33d960577cb14790ee73fc6b5235429929d0f38fda4475e4e7df528618ee5416295702a07ce7ae3926e29fbde43ae92896649ffa8f95cf5432e15c09a868a89c1)
(br 211
(br 145
(pk 7 20 0x7575cca2cee8b19ff6f35678c08c3f6c1d93ab19b912ef445d5c893252457d2bb692c52422f171597763b9ca2f2a48a2707c962938747f9d0f11d640e7eeadeae77d4612762f0ee595115a1e4b550942e962b17b0cb2c9a1c6e74ee87a44ab6e03)
(br 125
(pk 6 16 0x82bf21cc601428b1ff6c9dbdd3bc968d55ce43233c3bf687804aefbb2af455bb61743cae70e190eff7441708357e2952c45fb99)
(br 200
(pk 8 22 0x104ac665357bd4ab74584b822e1b008a9cb20b0c85f65bcc86c8315cb9253190665961b47c2e3942658ee38c41533df2a4f7d2d16da61a0b18072ff610a99c61a95a28be7799682b717a5a48be1cadba2cb34ee5bc1a29934ec59910205c176e4a8a4b45b9682b833bc5e1a76300a5b5480eb321dfb770eb2a2c91034499015bfa9569100e73f6575ba2c8b442e28fda3d32e2e1ea1905144386270db6a445fe41700e27418bd2818056e2a9748b2661ac87e87a3c431f4580dfe3183b72b710c72957e1ccc22f4217f94a1fd)
(pk 9 30 0x5fa64cd67930ee5385c577263257d7287473ade0b5028a2b87504851789221d245655429c560875935431de643f170e4164cc3da634586df495125f8538738c3eafdce832bc129d1663029683f318fa4393454c85d77dd907ce1cb31494f04cf30c5b8fc940b6aefa77387452243a1710c8818839321c2e994510d16619c84e04532233c41c9916472c1501914c8c8911fa2de618472398fadcc614853e5864b43aac95cc32a6600d6433d087e748860a2c48818f9e46c4cc12a39bbe07d86890cf7b0b870bab2ac79737e1923cef00667872830be175be1c8a77bc63ea0c89fef5459e35ba65e5ceb114c27f29609633c9688d6497def6d18e77837f49df97322f73805324a8f870eb356219e32456205a3bebfc338b2ae2a0a18689161e4100e67865ab81cb782412a0347ccc013378c33d2d0f2c5b63c51ab288af86037d7b9cc5478a9fb))))
(br 197
(pk 9 34 0x21e26304f578e1dd770d1547c064bc105929ec233c3b9e51c088356969e51edf27e03217f9059cfa6a5b64387529db6f4821f1f9efc30e97b0f00c523e8a2c569904c01438e7bf3882f263e9c26fb150c221719900ee453aac3e47fde4fd170c99479530c8ff2194ca2ce472b910d96af277fb864fb3229a5b6e5595267de0fac884592e8ee07197c4bb1f4523f93e1c9fb870b3e4df5dc4305a2c46e7fa9c9f8ea410182d77ab1777c4ac8f87df44ae42db8255ef1a0b6c6b9e3e1907d3bdf577642994fe89980562354c8a8960d0f0bf88a4324cb8a14b12ebe38d5a8a1e933881a8774e59ed4552e72af98e09e351b8ef964db8621d891f1579c3babe63af1a9b09d2af964a50f2c4943b05a8874f04edd10d80dcef71520a5b5655821c373c634e68957c4aa53b530dcdf2752ac6d2956826663cc95659c343c725314724106f88e7e80db4bbaa8d06f6c2dba37e20e3aaf2c5ee998f10a5857e8d58698c261b7ba774a1a3eeb718b0973293fb)
(br 159
(pk 7 18 0x3de292ce38b2737e41c46e22ccac5eba48beebcaf861209c38118e832248d9fe44b2a1b9712ca4c498a5c6be7da44438f3e0ff2ae718a97bc3b4b63bad3eb282499c523f6358a4102afa5)
(br 167
(pk 8 25 0x3f1aec84df5060d598aa965d293c621d08af2287b0c41c14fa779ca1e4b659c3e3836bc15f2ccf2ad1840d4ac37d9f57ac9bab6abcb30d92c95058cc73eb3a76165cfb4561ac7151acfbafc9864a822b0216434086b393489663f5df6afb41b1c1f338a874c67ddfa1e21df6571f02679dac347152f27c96930b2fa9139fb7398fe565087fb151390bccee49a1f14c72e99e820dbf16df9115658fd3b0c3b8a90133)
(pk 9 23 0x4191590d0ccfb68b38e64e0c82ae03f8204b14a4172056533ee1c59015b62eb5797f814812b27686187923f42440bbce88578d9106c11280926d886a13c6dafae9eacc9a458e9de78d050f6318e82639f099e355a1c211501e60493067ac8d17b690e132ba184c6660986aee2ce39752bb24ecb1758d60fd8b232c06f180653652abdc36af83e588e57263cee2ec25f78e7f2247ccdf48f87c23bc6c53f7018660f810aa892837ba80d0433e3e438d6207c08d09d42943965dbfb7d792101d7eac634eef25102f0e44264ee298203016a128d5109afc0682589fefae9c04ce78e7c594cc94e61f14a2190b1a4714ed3fdd3b1c26bf2bc762a8568bc73e5187bea773919aac934195cc6967d9645da0b927763250d210c8d408746a9603f56b2fd15806f725152a24b11de1ac72e9eeff513959e47d2a77ac8ef87723ff643897ef331feba590161be8fb1a02322a482b6dee0c89847416a1d035f99e7d0fe7))))))))
(br 190
(br 78
(br 100
(pk 8 27 0x1ac7ed94fd0f558d50e198b93b4291fa2eb48a7cff8243c1602595792f9ee29149f19dffd105779d0d3f6be10f1f213fc2e7222d1fb965b3b12fd67bd4bc277045e8e310cd24542260b8e45ff5b12fc4c432cdb92269058ecab2dc76134896455c48b1f27545a7c04169405c78916a97dc4eb218478b6e453fd3f6d3d58364b963547c8ff54892ade083f7d17a2d6e9d8f58517976bf459e30dabe2b19a7c4cda7722dd77e296f3eafa3c579dda05809c93bc3)
(pk 9 30 0xbf8f8fab5ea453e85512ea7f91e2eb738aed1608ab8285fa0361a997edaa28f5bb0cb28b0b9040976f43b57d5ca717e72856fcba478ffd4067fa7d22b70bbea297582413d6eaa661aad8e538757a4b01158aa0afd5cba82dd4bab94db7e3daa4b3f3ad597c6740393452290c8907ece79f61abcda87775a8a388ff57d87659a4448d5f12c846565d48e8557d9c671311cce5e1440ec3157299eeb8afc8e6665acf65f5e84c8e0307dec4cb7e32d25aeb29d9dbe6f788c0709abe856c43b1520858fb82412a9145796b2c469f7bc61d0b897fb170876c309abe8e209a446af53ba13fbf82d8abcba9c51c0613b3c03acf0ec46af154ecf62f9b047ca530b3b893799863b08c753ed07238d54b3c2e1d92c94ab5480761bfc921d3ddd6c455133500fc23fccd97c557ee4238087eae7b3384df42bde8adf5555e729f211b))
(pk 8 25 0x3dc23fc43ed51e429561bed7a63be7c9da8a6cce2f26dfe4583e7f8840a7c875128953eeca3dd58bc57744da39ece3ee4ec0454cea22f43d169fe50bd0bfb8f73f01d1f61909656b7446351dc6b0470ea614d5cab2f98c359f43d1f65f675c446fb20f5904ce3a59ef67dab974bca7026f7acbeca8ce065615da8d37e0efc28e31ac11af285f678c36a1dd8e87acffb38bd80cbdab473699cc60319e3e2b91dc2546c534b7da3c3ab3c83bd5567b07eff299b4770980d1d5f3907f86cbec715a511e36b7153fd7e02cbe53a2aa3379))
(br 104
(pk 7 32 0x253c92cf9c780d1f19e4486a8ff24b7d90f5e2a8ff909a2d38c65a02fa8f5b9e67796e679b6bce925a0359f8e793e96f143244a6c5405f6136a0336c7ce1ea91e79c8e721d6d0ca2d1f15054a18c3aea158d338dbf302aa9f69323d8fd49da8bdd3e57)
(br 197
(br 175
(pk 8 27 0x52ab6a43f3a333a78f23eb32614a2725c4c56059e8276f05442b8302c3b325908284cd0f8a33821f2cb82749320acbf2e33f2887de677ee418337c95c8261d684e9971589dee0ca7fa6e0adc3b51419641d99af1e6fc85d67b07cff37c56456aa2f7fa4ee34511d791915705366a05030cc8b3f728673b8ff9b3d83ef7abef73ce74b72b139679286a29d2834c9641f13bdd36530ee2b5e91da92e8a2945c3d440e410773ac9bdd44ced591cd56e1faa807630ff97417d4571c3)
(pk 9 30 0xdafb8e1176f133b6e6f8bc3b2ca6c6de35e3ed7a08998ef18db16ef2e22b6815650f4a5b8c9c435e3b43b5f8bc16ce8d02f27757b53ce73ddda74aee2a1d90416b74acb39cb319aee2ab778e5ca28234bf0300e7d57cbcd90f278f11ff221ce76b6273c551368fc7aaf34a8a8de5d3b83bf704e7d4915e59633de37d25178330fcaa2707f9dfe0f3b487c701b621d9d2d492de707d14a45555856ce414717928d2be1ece82d08831ea2c715b192ef4ae8cc56a22f2aafceb6d15fd9f7ef98caf36a2ac8bc161fbc98cff5bbc6414492f776744f8657add2641453eabedc321b0c5414a449ec37767577d3bbec93990fa8b0b6eb110536e2279901ce4320f80ce3f43bf7426b7148963d0f38aa98c352c39fb3a57ebbe2902b0c06194ee1fabc6bc4e296821a633ccd89d0f2ad7c130bd1789fe0b10be57e0f89ce9513c644bef69f75f259868a7fac497ce9876e0eddca2344a938b))
(pk 6 11 0xc6c6c786aff7a3ea2ab4789cba2747d7721e069715c127c532755e382e01c14d53e4f8122dfe8f17a5))))))))
(br 106
(br 91
(pk 9 28 0x60e557bcd9dc65c7562c83d286594cc99fb2ad9c991d478b4ecb6f8df0f8dff8cd4fb00d5cfcab19b27492c5e276d199c3acf9f91fbf47dd2adb35d7bc4cf8c3a6aab1b07403ca6df9facf7bb6cc565ace6dc715f4feadef82065be54b8d099dacf2a4ab1b19b219ba55b662657cafa45b3abb2c193207e3c77119f609fbddb0e8ff32ab4789db5076be27f496555bee69b407fd9b6ac6d90926914faca4ca7c64b79b86a688ffc6f195613f48f1d7c9103161988b6bcc809f73499f07412a81f8355a3cd5596807d5be3b8c919f81c013545914a1bddacf412fc7ef070ee23056fd3b2afec3a01f8cb737ccc6a279fc312356bf2afe33fc264fc2d32875027f6332aca8d0d71a995eedbe1f0cc133bacfdf1b7c261d58393f2aab4b9a8bd5f2a433b293f9ad33e31dcbfb8c37e7e7fb4c843b81e2f4cdd47)
(br 95
(br 98
(pk 9 32 0x669b6b9ca690b8609f1fdb4c4e4610778ce7ea86f70d82dafb3b7580fb8d1c64308ccb16b9a85d4c1b70e678348e9bb42e34cabe736582ba89f8ceca01fd4e1d3713ae357cd4373288e54820f05d68f8db25f10c973403a0fd0993f7260e01f85cea570ca2c8c32e4b8978b3f2b2d3d7079a185718a92e3b291cc9f5a652659467918917dcfc48f114bad16e7b2909c38cf0c7b8ce5c1d73b11bb69d71869ade923b527faa1b0cd436afbac4790dc9f848f1823a98392c0735a184e1c8ece17f861923fd68e3038351c8c2676f93f3523918497c31186eec9373649f93833fec4ec30d9aed39d771b4d540b5a94c4efa4fccc4719b3b353957339222eab8c6b9347d5f3947cd2a92ce1cc1dc32e6f88ce2026b73e189f93f3373c53874986d1654303ac1533925b9c5299359839c39549345aca03a3ca975be1c3079cbe4cce13607c9b69d71d94c9a4c9fc89549f91922df61a771939fa38937b95264fad50d0c270e6bb7)
(br 88
(pk 5 13 0xc6aad516e70bbd4bf424132d03c555f1ac746b71be3)
(br 145
(pk 7 17 0x2bedf595290a3ee70dbdc7143fd1559608695df416d7390dabe2a233878a714cb5df515ce8f9c386deef872cbd630d755530d6e8a335fbddf5ce916b9c987360cbd4e1c65ae77bb3b7bef8d1f827bc59868fb8f584232d773bd4e1caaf8797)
(pk 9 30 0x97ec4b22a682da757d7198ed78661cd03ee1c53e765f26ed710e3574ee169954979c9617059c7eb5e0a3c136a7cf04c3410b38d7cc34a99267ebc3841d70b33c715760e61965163261bfc74535fb665703807b0c9c787d3459f5cb9d36ca418f86c7de1956387e4b4fcc34a9153594aa72eb367c2137d76cdf01cb229ab8c6ea77e194dc8afb4dd7ee70e9f1f58975d328b2cb6616418f86cc345d7e5c6a2ebf7dc820393f2307d97d222726eafd9473bb65df651557e0aea8611adc382b0769cdf20954ff1d14c3a2372681f66594fb221dc32ca7c60761905351e0384dae6acbef8de1cf872c41f0edc604b29365c57758644ebfc32fccb44fccfcb08d0a3ed99751f611e189ca708dae7e4fe44aa08e7e85ce4b327b309db37d7a536ce594cb4b288d7538725c0e35eb47e08c6e74592b7c9fbed2270ecb6cd1f3565fda70d85940c14df7dd42a03cf56bbdc079fa98683aaa586193fc07353c4080761eea4fd37f459586fa72bf6bc16d0d152849b1f33))))
(br 103
(pk 8 25 0xce1dde0e8e30b454be307c07250105865c26a277b8c33f82d30ebe3a03bac9f49fd94e271758f6f8ba274c94ee115330956ca08d8670e05ea5501c16170eef70e9be541750eeeb7c69fa7e081de4e57387de193dfbaae91904a98382defa637c33dacfdd3a1ea6ca65a638758b9c3b89f867ec0e2be193f2a8134d267c3acb741f1529c9b1d470c72be1fd9085d32d314e7e39498cb51f7bbe9989323ee8d85d52be85a6737c07595ba94fb3)
(br 104
(pk 2 1 0x57d75)
(br 94
(pk 6 18 0xf7a7c75f181231d7d7dadb26e7e20eaa0c98ec10994e04ab753b65e0ee18332bcd8afb31789eca03807dc47cd8ee3dd2869b7bc96593fd8765ba10ad3b7c5547)
(br 86
(pk 6 29 0x16d8094c2e7dbfa3ef7455baa92fc0e4b19e499082d69c9429d4f5c6d8ff1e3fe59987530c770db7bd1c7fd998774d53e55)
(pk 9 36 0x22fdb1ce435c227b2a7d224b59e03bdd9db2f8fb48874f7cfeca1dcc6f5471362a49672aa74e5da9c3bc1cf872db29ddb6ba3caabf208838657efc348474ed859eec777b80e7d952540169c15d03d2ecbeb3d1e5507deedba91be32be4d86474bc7d84cc69b89f7d918e83aa715d370afcd38f01d4c0a704c657025550dba85a038a923cbcf77f194fb309bcde1b8b684ce515776d30ba651e7bd752ca5d5872e7bc9df6c2a5ef2f05fefd98c30be5ce567bddaeed3254f9688dc5db28bd34f0eaa5679c380ed999682f974cbedc2596fdb305acf552ed91f2cd35d23b2de0e2f6cd77670e8f943009eeee8bc17b0d75937bb23cb986b7b2cd937776596651e2db70f3f0c303adbf8c2395272996cd4e7d8a8544d1e5391df19263b874fb150e91c6965176ca137db5d1e1d3879fb66f529c55f1a996513506caa65798ee7dc1aa938778387453d98a6551e5396dbb6478f853193d32cbed33748f6538747be32db29de0fee665d6983b9ef7e1477bd5375c64b4facf65f01c3abec9d8741fc99f75f7c670e0766c0775b0d6d8666a0ce6eebd2eb131f61357d3fd3783be35f95227eede9bdc07538671e0eaa954ecd9dfd)))))))
(br 134
(br 188
(pk 7 25 0x66ab411476915b4e16faffddd6893dea97cc0fbd2bd2561b19c292973d80736a246c4ca37b311397ccefad7419642e1ddd3df695c8516024a6320f0cba2d552cbef79257ed9cd13484328768fb624a6f95d97d7ed99506db1ddc276dc7)
(br 110
(pk 7 23 0x4109d9c42a5e0a6c16cd7acb013dd5a7c4fee7d1d88e957e09e0a11b675afd8cabc31b3571dc31a0d5b0c54fe3a338ff86665f898b2c36394d32029f0eb2d97c072113bebdc265e1b)
(pk 9 45 0xa2032a4c893fa4516bb9648f576d823333a6e592beeb8a7aa2516457f35eee73aec57459fdcfc53e38fdfcd23344f74e7aa439fb2eb3fc17cd75127e909b747e992cc3a6755dcb2041fdae150375ce915700ccaa908d757a4bb15fe6015985cceb06106971988704b34d22fed22af8610c7611f69f64ddb04da6657d9d44eaa4ba88e3b65f00493baf485dce594d198778624fe694266ed10bb9c043e6dd89679568e821dc472a6d1d8cd5f27660e4167289384e1f6c5a403ba3dd57d549d2ae4b29c464929b0cbc23abb7ddb288ff06fc694141966e14cecc67417bb191457d5c5e74bb660ef9b9da4043f4b83e11456897b2e2759425abfb26c2dd19975ce938259afd328331b671f14cdf5ea0d964a2f20cab2f7de3ecb11f83d64901c53f48766f8bee98db36c508f7274136c4cb3597c3a6faf4472af9a8aa91194e671b6bf6cca6f62b8d944823c737ecfb5515dd221eb20e188ddb166f641214b12dbe3db19043e538d292d98bd7ff4f8c6760d5907ecf7fe627e56ca4914d9c4633a76bb9f6890ee41850ade87466eb17a6b66b3ddb31afcf6263073facf4111f82da7b677094e49758bc26299ed7a33bf7d7da5d35864715c7)))
(br 155
(br 154
(pk 7 29 0x34daaacc6b7676d0c9b3f3a5961636c43119572ef782ed27b09ccc17852ac33c55f00be17a77e83559505cbf2ec17dd2841936ee89b28dd39d4d5f3ddf8e90576fe8c39abd22317e27baf79ecbf7fbd20765f15418152ed329dc874816ac4e190f9c4ab1705e2bd40b63fb086276714c54697d85fd3c7)
(pk 9 35 0x3ed9c3e23458d4bc7c3a33998bdb19afa7b0be4d21969c6774912498432e9b649bb67b7dab6391f7239f76cc971b26e982ee6b6202710fbd27f9bebf10c6fcc0ed9d753659a0c5e44afcd28b6b9a926f9b88db134f82441f699c3aca9769ba139ac7390d8cdd385db37d0becb4d8db42270c89b23b50674d8e1a72f782e6927050c6cfbe9249ee1f06c7c6a9b0d9509cccfa1b7b2fc6b1e9b6397855d31991c36264d7d0d8a83e473d8866c26cec63a4ce9f6baa931b2fb4ce12721116e99c9d8757a4483bc66787708d4661d5e91367b4c435524965f07e688d8e2bfa7b32ad6efb3192c840bd72690df34f889cbe4913bdf638d864ab7d89c69a65d425d9de0fc6a3c9a23698643e20f549449ce17d9f29c1bf613a8865a6661386b88866969bea4c332f3d84efb0ea7ca710cf6d36723e2733ecd4c1902d3e5f864e1e8b3afb6a7dfc64f87cf65d2f14d261d338cd1f69a66593e1a1d9c98d9de77d6d6a418d99c9305))
(br 162
(pk 8 25 0x2b5212398dce3339c82aef980ef765d4261931cd9049c82494fce937c844e345de6fa09249d87b5ee13b0ca74482affd0a68e7bfd11f62af9c90a7c53dd50f14ca92446f76ce8aebf21458a9c9a70caa4decd451f6d9a10cd2f35cbb9f7b4a2264219531718d60e7b81d16c311529370484531aaf36ea45fa3a7dd6220a9c79b4f6354a428e3ef0e5c73ed55226081caed43b2510d38c55f3419a4e905d0925163ed5f0ccb7b08768d3ebf9063e7c6bd0d348d257eb14e3e47c7e0bbd8f65e8e0cf42c373344ddde66e9b449051b)
(br 113
(pk 9 36 0x4cd30772ad0de9a62704d3f76156b5942d20e8fa9bb64dab9c88f539737c92ce868a64e4d7b2081ca86fbf7d0c241f7987529c5b6a255599872c74cb231898766f90446faaeb28af5609e2a115f2c345b6330e89d1e2a29d5deeab5966c5d49969b3b65abe53a21b1f13706ef1557a6f81cec9a7368b489eff5c4851f23e3a0a9877b90abfa683acaab0d9a01ce9934caacc3be329d657d6ea1d5aca21a9a7bfd57ded9c425ec5358aa144eb280e8fa526d1f13978a21a1d47c84492a27714b94516832165a3e059cbd7b34dac03f30ee85251b14c5eab19054a684c2d20e03ba75945e8b37d4cf77e34c46bd2ea1d65b3b59461eadc5eececeaef2247be0aef0651f74c861905a99a6f79782a54e652519df5456534eacb137ebe1b03ab387765f7d717da08d09d74c3ba2d6524aac52e24a2f9a69aac2d20e6997af5f49233bf08c35ec6769b5ed19c31f9d5f7d88b052b84a70b9674c823229efc69c1ab1074d7e26a60cf993dccf3a0163bdd96259676ce86a17e9f405f63615d225432fafb7cc6682275f81c7d8f7b05)
(br 190
(br 78
(pk 8 33 0x109b4e92485a41c072b88c95c25ebb2910b90e14cf9d98f5b9f71491e2766ca1cd9e70b492bd4fcae23597ae160dd13f1ec357d61701ccf057a5388c92c74284ca9eaf713f73d5dfbdd9556517a38845e16924a7118a8e8ab824923a28757a1f01de2d7764ba88d3f3f5eb2d6e454fadc9daf5ae570b07d1ea705b12cb2fb3b7bcfeaf84dd6851516e1697e8a85eee08a8766baea5599e774ba926bb33cc0e0ffb8be6c00e670fd1f117dd088df3eb70acf0b95ee92b2fb9021bad4f65224a2f5b9cbef101783b5c87c54791ccc1ae17750aee878bc3ac701099295e2c675d4525153545b857a851b174fbd48757a2a879ca2d5d6e55816ea70fd26dc2db8e23998bcba1f2ecce9fc3)
(pk 8 32 0x1cfbc334b3bf79d6859324acf10d588c421de27e7e7b673de7b8519c0716dd1efba555f107a6039a786472aded7a6a994842d42bde4a0237bf1c37fb47dc2424fd1cfb1d423cfda88769d14c3851ae4c47f8c3b8a987a775acabcbe338ae54f7631b06c230dabcde0ef792964a90525eec3bae3709aa15f1af6a91eda62a1aaa5ef10a388efce111aa94ca2a16a3e23a133afdf58e1365f31b0cbc55e989f88f4dac2182d742f7db145b2dc404b3ce4a6189854f9c47f597c3b3f9f6d3570986cd80e2ad7ac327f4cc32bcda9987ef7bb30efca74734ca9545ecda7d16da85155d407eaf3a61a0e88ab9b7b1ad24af97936362bb38e8c39b698f66b5333))
(pk 9 27 0x30cc98ea58a892ef40fdef0497560ac173a1eb8d6e8b75e747bd15500f549b4a3eec3936335398797c416a8e390cc28d0cff5eadd968f1542bae0acf0ab5382e1155e80eb3deec5ed545db39c71aa7e1f2ad869b7b97aed9fcaa194580d1af803059d7d759fdeec143ebd34e15db2a94556df3dcbc927bcb8681f233d37e7d07d5968461d30534d0736c585e0728bd90441c075e8bdef42a9bdda380340f04b35687a9808bcf73613e18df6990abf9b1fcbd451e8fbde664d952645331864df47b6be805fc3ed309f0c02ba9a75f1754920a3e54352c58e1a0388cdf6c54d873661bdb58e855765f62f09a1ee7266deebacb2e272cbe8b0291ce3869328a3c34fa0724df6135d1b3689cfe47179be0ed15e814f672130763e75a8af5e937c5e1dcf6fbfa17b199d1a23069984f86d3150cd87366b67))))))))))
(br 162
(br 87
(br 154
(br 116
(br 125
(pk 7 19 0x3cf96dbba68df2f7a4922a8228fccd86601dfdb51226e071d3e34dce29b86506e84916b741a8bea0b6e383b4f7fc9b974562f9e22edeacd98528bfb1fd4ef498c890eaad46ffac41d05)
(br 191
(pk 8 20 0x3e8f486cb0ed221741bea0aee3ed62d7688272af239ef6e39f4bae66922aff674b2c56825896536ad95f7677975c42e9f2db9b16d763cda6a5511b669bab26eaf725d050cc9bbadd4e94127f1e4eaceecf1c6bc84c77b93a507cfbb0e5238e42d52c505ffeb1c89de9b166a85cf7593a9f47d11962f98c579a21a2174dabdfc2141fbcdf55bc81e8216a6dff2a3ce3720aed9e59fef20cf247386bd0fdb641884435f8dc565dab26f2f3f76ffa1ed99c50644540a9f2b85d3cd55795e9b8dcaebba3ebd8dc33ca4c71f8287eecaf5d95c33fad0657b1a442fc4e54fe5e64fd3eb141395d6832ba1e9dd7a7191029bdef4f85d3dff36bc9bdb315a6d5efe1df10e3d1bbb)
(pk 9 28 0x3942af224c68793a6aabe3c873dbe95c433f0ba09169fffc9f7fe8cafd8887ac470565fef15cd457b3df53f6f98fb311e6d349be1385348506da474ddd023ffcbd5c2f3d0f66df4cd9709e9bac1c0a1cdc73b7c87f6fa6cb6df535c223e51e9833fb66bd559be234d953fef4909cbc85c23e5822ea6fef0504e5885b147b8a787161f2c48b88acddc9c6bccb1707e178f412cc9f93a39049502beffc61dc51e9e07f1fd6712bf2e7ccb32dfe6acf94eeba327e0951b88e82ed42a2f4d98d3e57a14588789acd13747b915c9b8dc87e22bd6ca93757a116c7457adec411b7f2c5d7662bb89589a12d4d8cd8538b4d8cd8651c9a0abb27d1efb5179712bbfd430d5873ccd3fbde59f9759d2ad4fa3cf2fe2331865f4f4b5ff88546e2de6d82493c83c825b8316e6c1091a6db39de7b2681cd40f1d26eba9a4207b666a9b5d937711be69ed4e2751e6a9fbd354ae112af34a8894d793551a09fd3efb75a3e89e5c4853ed52cd16a31be927b1c56ca88596f5a26b8e1fe8f4e93cc659a2dc4d4f20f3c98390a9cdd8b63a3dcd8ad585db6dd41aac173b)))
(br 106
(pk 9 27 0x176a98c9eff9fc544f106e8a8cdfee23691c7e4dd603cfcd4077d6a98d3617459fce59a1d118afd8a682c9904aaf638c6f4ef198a94d4e28f94e5724123677564193767aea23dc76a3916329f3551e174598c85365d94c5556479b8a6230184776bba6d41c65d44323b62fa73a8c8aa6d78a0e3eb25f6762320bde3a4757a7cf44d47f15e9abfe7f8e5fdaa63c14f90beb58275775bb91e9661db669e439b4e58f5b85ffe5b9ff2221d522ce4ffc7bf82ab8d3f3c6a29affa318726114cd1790ed53c62b5978be9b49d3fe251bcd9dabce0e3d5e92fc7a2ca635dbbeb5443c709788cf512c44f8f759b45cc6d523dfc7fff9c68d055ca33fb88c861c2e8b23c87e2ff8ad6523ccd44af2ae48edd4af2eedca7374ff0875fda3ca7728b519378843b55a8b6c4c6a3714f73a94d3e4727c26f1baa23345b1d37318f4435e647cfb0e30e5461daa8c8723dfc8f4fffcfb47a5faf08ef1a3cfe4beda1deea48b8aac9f630b9fdfffa2ea13fa8c54d60f9)
(br 110
(pk 7 20 0x2eb05fe51ab907adf64f4fa6e19f113ef4322eaebab57c842f2eabb53ad349eaf8766a08c8e7b78770bad5c85ac5d4a967b7c7b6f31df6358f3f83d23472dd3c47fd658ec6f8c8d60f9)
(pk 9 27 0x11e4f0b32f0e45cffbfb8c7945e3458fefb3e36b921658ec6a1710fc5220f0636fa2dca8dc53d5f0e63ef4ad3913f1edd789ffafc91ebb12f91e0c0e7680ee52bb55ef5b91d96334bffcde7f8f3fc9f0430edd62d3ecb279ab7c6f9a91a89c51e17f8c4f8275de884767f1462d3f0fd8e87be3712785c1723af9ef8266f91991daa5756fd874aad9924072c39e38718eeedce2873ac87853ae8ceb713899ed43b38c7872db70c8768b51a78d4e40f5ea2c6603d0e4f2751fff16e8bdb042f2c6bfe43a955aa573fc3ad9d582e42fa8b17771e714fa45ffda47fbb2491e6e23bf8cb3fc7ab8fe3a48aa92e2cbb412e43b3480bc7b88a5aab87669f68b4fa6e7a1ff173fc7a8c8f9af63495c14fb3951a44ff4442a33fbfce2297fc873f96291eb3ebfe7d9bba432028e18f4fffc97df4f195ff61cffceef549b906fe0ea6eb1af83be5c71e8b7cf68ff573683c4fe3d17aa832aa8bee09e90238bdad8912bd43c43374fa3dfe6b032950ede42347b7c171ced5713aaf2145bcf115414217102b951a0b693ae7a453e577ffac8232afa7dd))))
(br 151
(br 126
(br 106
(pk 7 21 0xe4ddf11a78770bdcad1dcc703be65883b8c394cd513662355aea880f8ef12d7a61d45936a2cc7a577f12ffe0d06f17fc2fcf8c9a7f882f35ff3e6afc727df6db5326e336d993effae0d107573963957c2c635e68171a74fb1b8cc65792cb35b9fcf4af1faf40fffee473ee7ff6f91a9cb6732069973f2619a43f131b69620d64d36ab5eb2ce5a82fee993ffd)
(pk 9 29 0x38a6cfee9d327a45d371349d5ff1daff9345f3683cc99fe60ef4bde07ab8feb11bcf51ca623b1af447a227e9a035685f1ea5ca6634d9fd443a8ed5f4ab3551299ffdcab6f9cb2f834175ba878d5eba7512c42f9ca6d79be07a14ae3af8bfea3b5ee74ed5e90194cc612715d331ef664f82e9a7f63bca757992cc635ee5d9b8e2d77a85c8712a58d6ead417c966d9f4dd627d38b68db71fcdd61f50c7f6c44c2d469e9e9c52f725f5d0bbdf5b9a550ffe6d3e3af7ba5c7e318c734e5a6afae2dae421ccea7fdd38febdf4941afef73ff6e6bb94dc2fc7c318bedb33e472e511de5b4923532b71afccb79a5d80c03fca995e6071e5872adabfe31b90e9bb01f620a64edaf931adcaaf4924dd9c9be0900e8ee12b80dcb0a29ef5ef1c29a1be5ca4b1f0d6ff2cf2093cc7dbc6b45b3c7))
(br 168
(pk 8 24 0x1716c1db94d6ea3d4d9ef1d0a530175be3ed3971f21a7f719db572874bb3db2d8cb77582b555e12897b75d34bb6abdc0aaf176879f3c8c63659addaa73324d26b932e1608f2429bdec3b530ebbedaa057babd624d22661268656a92d37d3e6c21ff12c496c717fc412c6268bb916e4b4bcd355f3eb8cbb3185f689d6ba7dc5a9baa6a1cf7cb33942b8afcdf2be6c3bcb1a8d75e08d10443ed259a4349d5aa1bc75d01929b6bc8912e65ef1f15f96d89a4cb4d1ad52fd8cd43b2bcbbfc81406f7c6fb192fb10ed34d2bdf512f696226f2cb61ab8d3f0b4a6f732da80e438f1de1d80c1b1bccdfd709d61c63bb6d727165a1c6a7be364dcf9cb8aecbf5786876038fcdc37edc9d43dc42e439a53217cc6e9dae4d9f7f)
(br 182
(pk 9 30 0x74bd8dbaa25347cd4252e136a88cae04f08b3c6dbe7cf2f8aeb4e5daf06ec4b3d1f44ed01c7a7f154d8fb2e8b468967f9ff17c27341b1adfea29f7b21c671da8931ebc21ea9ff7f0ffbb1f19a3834307095d0ecaee11b56a889f1f41a642ecbe33cfe448ab90368e096327544b16c51f354d271b9169d745a268d4711ed15b372f9354474fe0b54c1a0714d662ecc77121ca67876b88380e2e717483745718d6c4fe59fcce13d0254e15e6be7d62b93dff6306b0dd8e4d23b6abb5871638da3e438d3f966438d5cdbff41a66cf1769b5e70be68fa5d362a532247a633f966af0ef546bcd579fc2e06b60d8df39712bcf1db106b5a5d4769667b23e263d348a98e4eec74faf0e7ad46697433c68ba261b1f1ea99348fb8ed21c2fba71eadc266957eb9b6647b06f101e16a79b75cdf1513dc6bd5aa2994b96fde6517a42fa64b671af9f27d8ca2fe6d06e4c57ffd8fe9390be29bfe2629b1a8a5daf93d42f896fbb726a741b9f0ef9b2d21dae299e9d7d3a642e7f2c415ba1af3ff1540ce28f8ab85ca9f3f88d932386dadb31997786bfe1bab2e93fd63a8c1e8971bca7c3b64cbaa8875bab686d2e0304b505)
(br 98
(br 217
(pk 8 21 0x8fcd02e4f9a7f05e0daaf4829aac1c7fa223f36eeccb32ffe9a9f1d8d736410285af4b266b4dc2602b071afe34da38d65535079be35b590fae35a78d767a7d3201d37fe01efd06659eee68764ea0d7e2e5f898d6e920c6ad704d729afd063e299af368c23febfcb10d3e7493cd637c6b071c5adf6feb6358748d26b941098af06bf73a8769720eb8d6c245b4d29a0f91ab044eb90153504696ff316fff589a4d54b3073fe2aff1a1cfe7c8726b55e4bbc1397ccdf2e31ad0c1a0f2ef4395dc477f5c0599eb)
(br 210
(pk 9 26 0x5f9838b7351faf224c1ce92ccfed57be5ecd84c3b03f84920d15fe682bf099240fe506ffbb0dbace785060795f2c57ad9197e70b9482a71f1a55cd48f9190614e1cb03c1a36d8ed2bc73cea59b62690b35b6c5aa6fbdf1a37d5ee92481e0878f9abde357ee56585f3846c5307b55b1da03c3af79661b1bbf76a27c3812464929893048dce25b57b3caf0eb2defacf11846fb12be3ed52bc137e2de4ce583249ca264db070d876079ca107842d5304bdf118d6c407ab83524ff3fe260dcb16ecf1aacfbf068ded41c9f2a2acffdaf61cd79c55e093fa14bacd73a9d2d89f672346ffbe57ea9cb060d573de262a7b0ec0f039b4b6598b39a17c9e6d37e3e4bc10d734d21af7d05c9b4767fcc986dd66dfb6c469a85f152cce41e3dcd9c2157d82a8f347d56a33bd718d34a99364b13f226937da830ec4ef5d331f73aa7ed89c9fcf63fa7c9eaa579ca09fc5f0d7f63635cff34349b2861da7d9654b8c7513d5c2e4d4fbe3a24badc9ed50b869e45a7f15bf05)
(pk 7 27 0xf48143b239e9f25b0493af980fb732d661d41a6905fe727f35d5c1fbdd80e34bcc77fec7fdfd3e521e51e67487536378858cd6c5eaf992f3d717c9a1a9669107dd8990435c58384b21f8cdc829a4e92dc43f4f)))
(pk 8 34 0x6ba7c2ec98cd06df7bcfeff90f1d85a0780c87cd6746f84b8a1492bd6ccd69b1370f0496fdc9b51471aed0ab78de7a5367a5ee574fdbaa3a3f0f6a93fb4bbb2f9bb238761d6d4d5b18ca2bb4cbfe47ad14537ae41cddaf40f64db7c8d8b603a1f0411f30e995b3dd95bb87413448e9f16dfdee37f66ce9a9aedeffb8a6efc6bbfbde8530e990b9753519b943a696a95cbb47c54b6ad658f7b505ff23a99ee31a39624b5f341afd3c570e52426c9b66eb3565b2f85b7742af57e3335b8a0ca62a0aab)))))
(br 166
(br 116
(br 168
(pk 7 19 0xc7c76a9b9bcb61d9a4c6d54d3fe916abd5d6e4f2799ba6fbe1f7ffb77f2bcfe346b89a6f967925bed3773c92990d956b56be266be597c829ae091596c5c9f835fcd5fe2d8cb6a1a1ff99f)
(pk 9 34 0x2aa88deb641c26e13c382d1bef5e9cf3303c2394311dc374e9dbe7bd8ecba30adecf7a48e1ba1774e636388c248f8a72e849279e46e7096cba925448f3f27e6eeac5dd7dca04656c7471975f7a69075e8cce546afa7e995c2e53daac4491ce9f85ef9c53f9aa2977292486e9788941cec4720e33559bb5434ca5d45e4904b85ca7b30e9fb3b0fd5f32d08c176b7ef107ba8274bec2ecb1a726f857c2af8b8ee9ae5e129941aba2f5d4178d4902416a3ba77072b8844c23cedcac1c23d98a25e2355abe4edf1af4df56847cad41fd6c8c232b4d4cae16ccd5cabd57c7097add962b2123a6dd32dbe2d85e12bd6ccd4662b707b3c2311cb6492b0af8426ced57ee3a4e20f4d1a6bcaf9f3e30a1a88d4cf923ee105013745d8fbde4b9185b8f81bc467ef6a9beab23cf845bfbda6bcaef7dca7be82972ba88bdca9c6e91ab883c03fce588fa8d6ce23f65abebbcd45e0799682d3df2ff70acdea227e12a375e40f132a1abe6f491bd46335d0d7b144d7f375053f196868a3ef491183bd56d99ab95ee0b77))
(br 104
(pk 9 26 0x5d0b597cdf4b8ff6fa71b62a30b95d1629c73f8b67fb5937df47c7da7670d1352c4566ba3856aa0fc9d50e37c3b8ba8cff1a393e6348e7f47cd2d506f109bdfb716e8b7f9be9c6f24b2dfed468f9553c3feb9aab4bb71af946913edfffe16e6b3b96e9e9c6ff92db164c4ed19c3c4ff2e9581e346fbd8b75f3e7fc9e1a27aa828e665296ee3ee491f6e51af7cb13b6d2e99556497b8355e9967d3278738668975df49750d37b3a2b1e97db96f8dfa20d8f8b1adf225fc86a0e28f94d7b093442d4d0535dfe7fc4fe98e18fc2f9a719fd5e341950759e7875165f37d96972489fd3835ec260a42774df5757df79e03eea3bdbfc2a6c9c21de37fde09395072b8d29d6cc7787558acf60fb4f1ad8b9d4d2fa99569bcf6dff2791313c27ee4d7ba7c96b1c13f2a2517b0d1590c4e30b45213639db65a727a0d74867b49097ee34b1fcabe8b27b949241cf7579713cae1a4b45a6e24fd386886ede65ee9f73e63050279f77)
(br 106
(pk 9 31 0x1afa7d17571dde3ef79be8b3ed94c6c735cfe56d5af2782da305bef3238ba1b5fcf658e7beebd9db948ed5e20bbc27f35bb8d417bdeea373e719ef936bcbc7afd7238ebb3b319af56d775a2d22631a74d41b1f88329e1dcaa3175cf14f0b906a5f3860b626acec5a0b7ec1a73f48f35d84747d56e7ba72593c0ef820b5c1ca673e5cdf0bfdf85b11cf29fd9d9b6c824f4d299c1cf1af4a76b9bee57bb8d9e0df2fb4238f09c9fd8dd069acec8ef7571af042b7d56aacff6aa0cc61dffd8e35e0c7d16158b85de0b1ffe5d8651fd126ba789e9f3ff3c7f5771131347f1b5e6a726f9e1c73d762f37d098df6e53eab7c826db60d3fb95353751ddc7f57a223abcd774a8cfe0dff95e96fad53185db90dc73fe79ba2ec6bded9fd8bb7fce18f91db14e33506ba44632dab06b9d4f0ed572a78bb574a0bbbb8762acbf1df3307e105a892ea9b2db12395e26979c528253e8221e785cd546bb1a11d9e14ee8329cbdf65876c6e0ef411c294bfc95f9d842345e449bb3fa694ea0e33c392c8ed988c9ef769c683ca1760b2c3b19f09b6dca4baa2eecb41c11339426722f11abbdd07)
(br 100
(pk 9 36 0x19d7a43f2594c0f31a4596f52f66aafed455f0b93d46c73900bf67ddd11c594e3ae151c7fdd6f4aafec4c23b52b47c8f82d4b98dabd20957c4ec4ad4c86f2ef495e27748f81eaf98cde16aea4d3181e99413963575b912e74babbd102d1a6325396f9d66c426bd378259d03cd16b7276f4a7eaf93fa237f2c6fb97ff1d9deb869ba16825ef9973f04835a6388ef4912f995fc74a70b92c505459dcc908a75155bd22b2384c4aa337dc2ab56a8883e5f5bd89e13f74dcab4f85d2e5daf93f6fa149742fbb37af5ee5bb1c89169c9ff57c34df3a63e23f6e9741c6b5a912bc89990d6bd5616b2d22c79b883a8828df42bd8fe429be826f31e5c3f39d748a64c78f82fdd27e6f5fd3ed1f0fc2e4243ba73c61ffac6856fb6fabe3ed2aeb5109bed24d35470fe95744d377bf1384195566867fda90ea27f5b8d6ea7fe640fd8757dc9566abd5142ab5178e55a1069d8ee5776c455e3f12c7a7326d21635655a593b517093b3706b1caf349d2c7e225e9cafff89664bbe6e6f3fe0f47068cb1a43ae6bffd329bcf9ae6bd7c2e57cca456e7f63aca9f65fd2f)
(pk 9 31 0x2e349558b8f26ab41c248d07a5dcea24f16745da0ab993994c1c47c8d5f675c4aa263afa71c9192a0a6869d64ecfa379ece91255b5e3e75a784c7f51bfc4f2bb7f844f3930e8f84c85fa970ee494dfb01eb2bed5f09d1268846b95f104a8d1f3fb9e6aa23872ecd4ba82507b8d67874aaf4a885e928e33c3b2de5a46123ea3ef34e71171a17df60dd50987f09a55703ce7aca577d81f051c27545f5ae9f7ccf98d07835244604aed341a7be12bb8b4d724bd84c7dfb4fa2d327f9f0e7872bc121e51f0eab11e65dc1e17d961320bf9af5f39f448284d76ff09f47484d0aaf909a4834784c1cd5d616a48ad2ef8532eb4ddae6fabe6af4bc389e41eca036bc2db8c0f37d655d417c379475ddf880f4a23fc217bc31f3fa14aaf7b3b65b62413876aa2b28d09bd26f90fd87f8abc784ace781e55353fc268e2883df323a0d055f20f5c9b9596e8b676474dc5ae793d467f4d575316e99532eeff92d654c9c7efac5dfadbb4dc3f93bae9de9126fd84dc554992aa6abecb45c11fdff4293b2ed049ee33e3ad3ea8661f5ce182726b5959309959c25306fbdd3a3971aca1d2391957f4f791cced4d2eaf84e89372bbec968b714fd3ea35157cffe905)))))
(br 165
(pk 6 25 0x26dfa147ce98b39f3ea34194daa07bed5f8223f04dfbb9761e192ffdc87b63362da50b7746c9a3b1056dd6c66c4c6b77b1756cafeb3d98fc95cb70571)
(br 163
(br 155
(pk 8 31 0x47ba5dd7aea687e58a45ff31df8246bd7828573a24a98a86566ecb15b35f2f83576b421ebc0ba18bf3180f2c767144996bf4b38afd872b46b7f44d71ea2c0b770f2d47a6c2ba054d259edbb715a610fcde78c9d06d6cb7e21a44fd2bc74557b05fa31ee1a1d8f48eff80d77cb3d91210c97f311ebc5305d52fc74d78860380c897cd35eed97c923d2986cf6632fd5e6347e7934438d28ee783476bb88eb65d8366e59c7ea8c59ea924065e26a395e1ab6493d86c5b2910e394ccb0304be8c722ff)
(br 180
(pk 9 27 0x21544d4a5ae8374ebf7c54e2dfe26aeb14af4fb77609bf1cf425fcd7103cdf17a1ce792b8aca3bede3aeed188ef764b41213527536bd4b42a2f209aa10192b07388295b17dbfcc7dbebff7e82c6512bc85aa142f5ff12b0aaf407f97fc4761cde63019254797c2b5d05197c4b3eccf14d78d7e615b18d41487b73ed7e6f8bbc7780c77c3f25924c3f5897fe4da3d895e429b16e68f18181ef76633d9240a3600e3dfba42ce98dc6dc5b1501af4ac9661459c5e5bc35b7053d88ef7b0b58d47901925a98c0bd6bf178ec2b3514bec968909b46877116da9ac363a150e37e874131eeabd488552cbf6ac7798728ffe75ddc2f536c4e28ec77da1f96179377726133d0f2ccbf4387657ffce7b196ff41b490760a57acaa2fb0312e8dfc15ed51eebd26db248766b3186d8e4abd2101b2f9be11c36a33fd7bfec735f2cbf6300e09c2d6b6150d9ac5e4afb36238c77e890a8b74685215dd7a4941eb7f8427097e59de678701b9ebb9b6c892528977e12573c5e1ea3814f7f3d5)
(pk 9 29 0x2b5e9aedcff2596e60ef7624f5956ddef92d0e95b6207826fc691da7e5ffd177168532e6c57be90f7fc44157a449d34a2d0af980cc657aaa320846276bcc6d8876fa135b2980f9e4a077e5ec2b125ec6d7edff2030acab74d937aa7dfb03c43cef5e493540cfa2632f547e1db1c57e5accf295223be353eec5aa1b3cb2fecfbef9aefe03c4d8c43c956fe4bae78bdfd22d27d5d1fdf7adee6b12d1b318298e1ffca6ebc924b4606521c87cdbe8560607c1ff9f44bec73fd792ebf925ae56867dd88329f6d2552de898ed463588767b8995ff30760a7bea975244ba1e081bf74bb2d75cf63928a426ff027e494b17cc0af63c94f5cbc0777033f2ffe87a2d3b9be7f04b9e2b0edb125318157e04b7a88bcffbea09281e588bfca8dc51206cd4f5d6093de8a6d74598ff0f1afd60cabbf5fe58e31ffe633ffd11d122b4f6fbee0a23a1c10efb6ebb87e3be8b5b02bc8a577d47045d827ff3c45b5d093a219842b2862d8b4927870b685b6c127b12e86e80c43cd8ef8764c2fef22edae4b04a6c77d74fed41ffd10f114df9ae7f7d3fd8e1da517e5b94ee33cbd9760937bdd655df052ffc6bc42870ed226324be97cd)))
(pk 8 30 0xbbc1874ddefe439c92d31bef5abe155db54ae7d07936069dc2b9167475fddb92ea63a61ea3ff96e573ac727581cae9dccf086e5baed3614bfc8b8780a15c7c7764c57ff96e875ca343becd569ff35e68b87fcd4487fbf86db5faf5463ebb814bb2c4e93ca13ed6c579b674a647fe9feafa77d70142da69d3d6afdd56c59af462b8b8d79b0f1a3c959fea34d8529b5bc71fd47cf39ef2bbbdcfeba9b99))))))
(br 77
(br 154
(br 125
(pk 8 26 0x1bb2dfdd9f73472d2dd068272af17327c48adda611bb1fea482e233e1e3968b7afe26ed079cfafb0fc529d47d99ef7619e7ae738ceefa6a47e496d41c71a9e2bd42a28a5cf4fd4a290ef22af493d05742e290198ab6172565f5d3ed3d7f567da764bc288bc5be31eade30298f44a23337f3c699a38dfd962c87aac742758bff0f7f45bfb7bb428bd443a1d924ffea9a67c0a45f16df6ae297fce8b0b756ceaf5e90079b57add708a8566c378aa6d362c59cfd85ddfd943f32cf5622d8196a095eb2f8f5b7eccbe5e538cc92a337)
(br 111
(pk 8 25 0x4a78d1f0bff20f890a497db93ed6c530523c9c43ffe8e1e81e7304ffa0ddc8f22fd935d24779f183d83740a58b8aec72ff85b932e94fe605d5cb121cbb0ece50f79a862effc4e057924aee2b23e743be3fe2e87b8dd37a88aca91053bbe714e9177c6dc7d8f217cc7ad59f0a4645d15cf95cf1b52294fc2e1d2e85e3d7719dffcef85aa86a239fb0c957c454df856ff0b18a7f9ca0b8a7e44558b51e237900f8bf19e7e9f7c457f98f3f1df8b6ff3e32b08e5bb3e7f1c4748b543a054f89c59e278543d3ef8c0a6aed0e8e72e3c48f9748ac0537c4329a28f45557f657997ce588b11d31924647c7e47b8f37)
(br 167
(pk 8 23 0x5b99e5d97fa91cfda7c170bf1e7be7a42aba2ce93492e2f2a874b66ffa5f99bd4de9bb3dd6850e967bdfcb3d6ac1f9e9ebe4b3dec545b1cb6bc7a7b7d4545a4536d59732d5c941f9bdd6cb55fc64b95c943f428ac6655fc6475d9f62d99fcf1cf279ab2afd255214a9be492ea398f67aca4d8e8ac69050c89d4c0ba25a932f94e2b7bb0b8ddc5aac3afb13ac290a6796e8b8b5e29cbb0eaba78b617a38e53c296f9bcb745fb1be2c3a7ded3ccf8b6f2ba335dd997ecf7bb0a8e87e5396fb473aa59f9613acf7b354163c8f2d91fe58e8b238640a2b13fc737)
(pk 9 39 0xb9c96c15428ef966941a8ddf19e35ea7725319747e43c67e556158a3d8f23d56bf17cd87507eb63bfff379ea8a03ccf18e677c72151ff62b26aa81d0fd0a2261f1e9e2a98cb164437c3af4c791d7ec75e8cd365b3fe7a0be3c8e2a2f9bd562dfd82eaa2b489496e39fb8b117e4fbba9b2456c57b13e9149ff76531c4f0569f6efae4aa8f3c6ff2e89db5aa8b318cd7ab28ab1d222b278756c4de8a552d8e52217c2d58522a4f7fa88cec7bc67493f15489555621be3238f5b1246cf0ca2a6cdff7370cd1615a78570a9bb3b4509e894db123847566fe7935c23d428a92a5d45f3639f1cdcb716e6e85676e53ec0e7fb9eff95e33d3c45dfb790a3a3ed6eac4a5430eb69f9389f97dc8e7c96f0f0bc4ed225d679fe98467db875ff7c6f9b2d4487823ed44ff82bf0ee6f6c4cbe50ff839d8679d05f550a7e6d53c6e789cd314ab4115a687e34faaffad085bbca7bfec773df75e7b2fe3cbad2057d9f))))
(br 151
(br 146
(pk 9 32 0x7a6aefce598d7c8d390a2a7a8e8537a599771bfd99d406ab199cef8dbce9e7e27822df3c37ff17a895ff433d28ef80f6a55e57cdc9d904afda79f4afd627917c1a753f986c57bfeb6d50db680f8396076bf41e599e5f8197eba2f0dbcb687773c955f34ff937af4d639764385f01934bdcf293693c52bc292be6e4ea14ac546ec9a88efa6fd8d104662bcebbbc876c74d17736dddaf353ea5db9e2770f7cc364384e6f21e662a438d558ef8bd45f47e033bf828317a89bdf4544fce4a7ff56dc1bb01f9f55eaa3743d6ea2f29a4a962086a7743f9c4e055b92c3b0da0cdf179bb4d7cd45f494f41d012e4df118cf6afd9bd97ca71bfdc8e4d6d5b217caac879e86c54d54b39454bade4755afc521eadbc8d20aff9e6d7da167e416d0d1f8bc056d274f3fe63d7bcaddf40a7fd298e9732396fcd46ec652750fc557ebbfd9de6878f45e832cc26f2e9ce96a4960e5bce5287bc9de6d4b1d6e9725cd10f39cdee5af993b19adc9d7ecf53d6a4ef32fd2c1a3325a3faf31e7e3e634cf01eba837b92d37d506a1cfb8a098be0bc693a9a5775ba2b524b21c67b54897bfd26a7f1)
(br 167
(pk 9 27 0x335f8bd2e9a850e9aaaf1c25ce66970cd28e6694c461d26d59a95e9f2ab637fc67b1ecc75b1b31e6c59a682f9d3ac61c725adebcc74a7a9e82ee71f82e1fb1f910b5e73edba02fe3f921cc6e7929ed97c7a8e2145df6e7f71290faf25a0a3e68792c67ba715c725afb1664a87add06a63d1e34705c143f7bab83b83b74b6361ab05f8a0dfd9ef0765de538d77b7a781fe3abc95a45b1535199bc5bba0536a5acb4fea8bff20557a29e512d5354cb8a42d78143f7264fdc9af1fd2682e2dcd6a506e47a7b139349bf5cf63097f34d6a50a1d37a0d66bbcd27a90e1fed3dedaba63d504daa8e6a9ef3414639f1ebf4b184e5bce377cf1bb331de70f39d3b05e6852791773a58973f5f3702433fc94e43bd40a5b238a8cc14ed3780e2da9d3605790d8abd24764df429856ecaf37cf60df96d15a8616d34cc5e5398c553e7b02b686fdd867d59f7d63edbc746f2145da8d)
(br 188
(pk 9 30 0x1e61fff0d63a7710bff1bbf51f8efbed8ccbfa5883f4b33c6ffe2afb6cddb19446c72591258abc54acfd48c3d1075b7e60fca439dbf3757bebd53fd526e0a833ed0f5dc3aa7ed4b9f046a608be685231cdbe79d35373c68783fe79effea22f7d97253195ce154fdf63506824a19f50c548a41fcb92e9d44b3d07e835e9e03d87b1b52dbff36cba7efa3be2919e4a8325a1c677ee7b33b3ded048359fad9bea18ddd59b614667d9536bdcf64ed0a091b32c9c6aced3f6d27947d45b23bd0f19a14cec6e5c6d3c2f936bc89c6661bfb950d6ca628c3b543f4ef25a037ce976b1c4f1a837b9b60b52eb65be8cf31db82f0922d4351411521fadc1bfa4b6a929fe58cc98e37fc81257f90780fbf3ccba0cf3744a9e39fff0414b1e779e45f9a07e85ba4d27cb89c941407b2c6857b7c9dfe1528b7c7b08fe6935bb26de89cc7376944cd5af6a1854746ffdbdcf715832778d208571daad87aaf2ed6e3da7537c3596f761d5119866b6bd32ee8b6af2dfca58f617b6e68a72dbfc42b2d8ebf19af4839249dbb2f17)
(br 111
(br 230
(pk 8 31 0x1046793acee292e93afabe65d5980cf9ad9e66e8336e38b975a487003e734aee83ff90e78db10edf36395fa7099ce9a2f92f932efa773d2eac49601d9d42b2dff41d53ec174ba205f6a502f7ebd638752db64c77cd24b4dc8712d1631285c179de7e06cd252f0681494c6827392fc9bfe97483ff8785341ff8e7822ed563997c264395d3f17c174a7d96c0c63c2a6f449a5e7b95c9406bf13bcc3c820ef35b49b743603fb1421f05f30dbdccf1df5125d2a8ddaa4b4ddf42ecef8d21f341a7a450d6a949f5bc1a879f3fe632585c4b9f99)
(pk 9 32 0x83ff2cc0a4fa0818826363cef14837720ac4824f81bdd0f14cd18c4cbb93791799ff874d2c73191d56d52515513c978fff9af3106eaedce7d8793eb69727d2860cad514e4c974eeae2b80f826fa6d7bf6153d05677052081975564ea6176085cc7ff2774ea429380d44dec98c7d6992a4ff80c9a2e6373be60bcca589f33b8f14639bb5453174c9172750c1061577dd2083e777bc46bf05debf64eef1b52633d4769943c0dfda7c2199e57c3d8e3dff9ffaf364dab3bc03b6f31df34a6b1f3a4a33cb105cb79e74de589a5358fb4179bcee73c3caf4d73a09e9f7d623bc61d2d3f579b261ea77632cf8d08e0386d2deae743ce79f1073d2eda941835bd360650bc116d8c73abae9bdf6293610d6d745dc1f711efc4b2086ddec98ec2d8534bbeefd597e0a2eddf4ee87a7c9cf52ea3be35788cdf6a854680f9b11efcc6048d89de092eac1727028e70dfdfb83afb03946e5b0edaa4721c3a6f8aafcc61b0d13cf93e4b6f05f2145cbc82f53dff9f41bf799cb))
(pk 9 27 0x368546bec796fb621d8bb10d8ef98f52eb6f767da9c7b471383b050989eae690bb177fcf997694aa61cffde92f3e7da6f476cee7fc7b171d31c0561db1379761dc1bf7f4ff8df0491c0a34943b2b81fba8c79de644d5779097cfd13817526d798a3d814afaa0aa3abdf3025ec5760e0380f37fc944549d8c378477b1a16dd934c93d15abee532a270ec067b83cc65d092e97977756d2eb7c512a8e0cc5c2f814aa2355bd87500e2a23048143b8cc85f7fb2ebdefc820bd78cb483bdd56b67fc85276398dcae7a1e9b92c27a25b0ea7b4f8e82e41bb363d4e7bf4fdaaa2f481f04ae03886da053682536235f96c8336e82f37179ee5c2dffdea1ad54f80e9fa6e2f029ec4e7a216e92cb613f3e642991ded50d7d81497ba99bd1ec1dc1532826363fd18e4e1afb1ed1c07151eebc069b0695d6c1a0a4db6cd0144f323d9bea3f49a052dcb8d80d9fe72cdaa7d8a59e9bff3565d0604c16fcb)))))
(br 163
(br 167
(pk 7 28 0x1226d36e3bc4ef76ebf31496687b1dd385f4b9123d4de76a6eb650fc9161ce9e2c9611afc564efc8af6d5b6f2fc6a52f8cbc4d632dba497535164b03cf1f59743547dd49ff9459bcc60fd250e2531fd2eaee78c54358ef57c0dfb3bb5fea98e23ad899ba84e14e71d)
(br 111
(br 207
(pk 7 18 0x2771a82dae9c2f9bde48743d8e4130e914dcdab17b874acbbf34914dcbfac892c55e02ed74ebb8bb9b9d722638be4380bba8f3065c963df1dcd12cf79c829ad8815e50f178761a435f26c5)
(br 173
(pk 5 12 0x1eead1b9dfbbb9ce7427da5453ff0f162562c40f30e9a37994eec7)
(br 227
(pk 8 28 0x2c76b54562f2512ebcf7f2fa68697677816e3869b50b55f1bddb14d1d3a5ffe6112d5f038cd519ebbb1fd84b465174952e1c610b6ea22b257ce6163a77968caf61438d37ac307c75dc4ef65a7193a85fdbff1083596c725ed02be64a9a73bfe9a47029286aec9d6dc1b2e7eb3ffb1c373542d06b9eebe34d7b81e66d7d252255e1ad893ae329043552f6b1dce33aa56c70dd0a599df030fb7ec56347a03cc4e130196642af7bcdc2a36f3e4dfe06ed19ef9b2c96f76a8ec7ff68e8f782d89fe25fd1df158750e38798e3e3c70d82ffb62fa9ba1c7fe77bad5e694d5dc34432125396a1e2b1e874879dc077f7f45e4af257c12199)
(pk 8 25 0x5faefff33c3b186f0628efa8863db814cf1df75a2f3883ff4569252bd2c82bd0e96d965542a8aefd277ed2141e98cbf57763b57ff6e692561bac47ba39bebd4d87454954436052afd85bfb25cb1bf2dc56096eb30e9330a55250cf033ce3d7caf45425b877e0abe68b6c8265ffc7aa272d3db69a2b275b7277afc561d89f1c3a7df589dc28b12f39d092cee0270abbff35535964bc37579558e9dc849dcb18a0719ce4efff96f8e3be4eefff4e42d57d4ca1cba4ef2b7f87a9a030e8ef8bcff21c051321077e58e276d25cdc5f8a9051c073bce92561b82beb17be80c0798f57e58be32ddfe44874d8586ed533c967fcef8d17fff26d7e396c1b70d63867819124b25214501c70f))))
(pk 9 29 0x5bbec53b5ba8527b556a88b4495aa7f98ca837fd8db844eb63c8f4b637ee26d1d449e2b0a2ec2becde42b75292dd942b034ac97b45e5ebdc4f7e9725c0e9b155bc47036f587512cf6f72945743a262a15a38cde1d63bc549c1a4af99e88a4efb9f8aa367da6c57dc15aeb0e179ddeaad85dde8b6dea29712f7a9fbed345e8561cf1adb056ca11fedd38d3a1e2f65a685f4d89c7a2a9725b7ce9ce152b51630568e2dd14286d97ca7cf2281b8ca5d473a496a2634d28df867c38c61f1c947776fe5083b32cb6fb4503c6d7e0dafcaffc550525c19e5b94deb3a230e83a2cb76f4434fc97b423e79bc5b2a5bbfcb78b2f628e7a5d12dc0d0975b58e2aa30a5d910df6ef8db7fed58216d086c7b4aa2822f7d22403bb9ff58ae98f0a41fb02897ef326db7a2093196d8771549da8adb853f3751b7fd2e4bf3c0a9b79139f6552a7b16533c9e4a3be58a1e038cf6db9ef4b70ad94a4298a04b6e746f5f80cbc27bea6d045f3dbdde5153bd54b26291e3b2b3ae7b0e1be2fb773e145bdecc94532ceb9caa3b5f)))
(br 203
(pk 1 0 0xb7)
(br 100
(pk 9 32 0x2ef8f51f2785c662b2bd1f8b0d90a14d26abfc72491c264ed04f6112ccd131ce53aae9a90ba7e42bf419a6a7fe376561a10b172e9e09f2e177fc36ef319caca295bf39c50bd616e94f1a0c513cbdce2b0d2adcac445b532e999bed157b4856a5ba0cc8cd370bb8fd0e562eb1df150ee993ff7727538b785ee74ca0999322e4f2082a8916566dfa75a51f93734917c4949bac5f532190d910af2fffec717c925398c948ebb915de6691a71ff8bd3bd417dff55c898ee91d7167e1f85c21da6642948ac4632c5fa3a58e2b9b97e348ae75b9fffb0769d6588145278d8e335dcc69f8f4561fbd42e9b89807716298a17da9f3b93516992658c43ff09bfaffd5ecb31fd15ef9cca50d78924df5f8648544c6f5458f51f1df14a7effd7cfa3445ed719136a789bb49dbd22a7b37d7aa2e77d2786a2d370ec5d2ceb4ef0fd5f0d2985c9e8f96ccf)
(br 178
(pk 7 23 0x30727392eabd7b94412e2fa2db7f84512755a99c2364a25aae3076f159ec5347145eeb66a49cae394f162267bf998f0413ed051be652ddc42b9b90ee79fe588d16ccf3ae69d654e79b)
(br 98
(pk 9 26 0x2c7ecff8e7b7fb58c1177822b8b3e9185c58cdcff98704ea44385d5c364bb44de779543f23a442f4445ed257582b8858badff7dda1748a6e3445414dc8e057d7b0928af6a8badbb0e4353d16fa78caa17357b0b2d3751257f87fcda9e04cdc96ae2caa58b8ce32ddf40e455dcaf05e09a43506727102a15f186c8e5673a45620ba51d707e83b8fcab9b8178a9120c589d6dc58fd22f39f47775878e2a12294922949de9df8fd86f4e30aeca058b579f6d928acff5895473ee577fc3b8e5beec8b6a4aeb2a75154753f6cd1f67afd087224de27df4ed5211cf39cf449a2e05c6ade2ce2ae014f6e79a94b783b52c2ffeaee05daeb0da8a6c5407238ac966422dddc47334b7553eeca35314bbf1ab162574134e2efa94ee89137891935e313d77292eee23f27e5dc7f3713dc4acd52be9eb72f1622507ee5153d96177f8b74b738d13f1a472b9ed04b11387e7ff584b9baef33b4830545fccff909549ad4876a96cdd8cd3ba3e1d2587e533fc2eaf8693ccf)
(br 90
(pk 5 18 0x2d8438a9dd5fcff653259179f2e1d1985d32197b9d7449e6f)
(br 187
(pk 7 30 0x2efc24649410e9be1dcbb7173d9d0b8ff0ba64cc2f7b84c92e2f8f9443340b99a38df51fb3ed5c0a51139c91dcf0ee367b39d56de4286814df3d9fee7a65c44e9768f6e205eb289fe9b93df647198c3d58766db356eeb65702ed0db3a519913be24b5f316dbe33c5b2f3d92bad0b2e264eb5bda273794c72f6038cf7cc0a850d9be569b)
(br 190
(pk 7 22 0x3ed6c1b2c458ab8d88dc28233097286bddd65312a8b9e570d758ad222bf17d1cbecdce77d135b02456470ba5ca68292255797ed244bd55a4493b565354287466a29b85dfe15b9d44e11b298cc14eb397b1f67fd6eddcf7120a381be2eb5119acae794d28bcf69616e299e9b)
(pk 9 27 0x2d896df94c096926fee05245fe47279377db70a4e7f12790faa73a2c12be2e0493b7bbff98e976887ac8a2b8dbad6513869fe4a2b418a722317aef8689c94566f01da8b751b9664ead48771d5f39250d3fe8915126d913ec14d50d15a0a29294ac45dc57e70d8bdcf6c6ddc4b33ea75208d25748e9c521720dbb9ee22b2fd2d12d1b2505e888b3bfe313dffb48bd6411b5e1eeb7e70d88627a51a773c589791241175dcaee27b1ec2a2339b82f15c49f6bac37e61ca88d24ef702afdf6820dfd2feee5fb51bb2b388eed758236383f4297aef6eb148837ff991a98a39354526a62e3912bb857c42e4ef22c1ff98ff3122ae2db9213dcdf69370516ebc372c26fa9083f65ddbcf6853925178cc4f8cb149df221aa370366fea7cc5c2529eb03ff98acc7470d4284df6173786f8ed05dc4b37a962ffa4666770e79b9c9cf5e4239f8abc8477f1c35ff278e7f98b82eff9aaee4ff50693c2f85d7eb7293ec9e94f9b88137e5eaa507680e41050da2ef98cc85d392d7591cde2717b9eafb7a27d34abdc5224a588a5d6ffcca58995b9b2acde73ad89c34cf)))))))))))
(br 151
(br 167
(pk 9 27 0x6c1bf2299a5f75e348285ef655df9e51c837ccf437beeeab9062fe5d6492a9e32ece5561d37d0617ad9b55e21bad2fcf09def950bc56fc3d473cbd8b6276f0bc1fed73d9613691be2f573ca6fd1edb46f1c792f2981e4a378bfdf7b0b683af583b87f3f26135b51cb4a4477586cde7b6df98af1fdd2e8745315eb3fbefd8fe1ad561dc7f485f0a6d1f9e91396c875b8aa6abc0acb535ddf4d7ba33c5c47878d05d5cb69f73cc62f21976f982ee4738e79692bfa716ca87e5dbf31cf44a17f7cba63dffd31c557ef7df32b85cff7731dec4a0a27c320d93f704f742a468a7b04f76bcc64939ef7c28bd7e5d4fdbe35eccba17050a95e5e8792d34c6f4b667b254bf93c9932f7a5cf47c0a4b6ccf6bf2d876718af6b17a5dd68e37d2e078cf4d178969514c6de25dbeac73f93dae92d57d3a79a9376332589dcf6586c170a79ee9c744b029d26932736e9cf5d14adc63fa43b783a855592d5de9f2748e69619b6de5379c7387efb7a5cb0dcfda73c4e851bbba5bd8c2792da993b14d2c2705217dc534d7b1ecdffb5e2bcf69e078f6de4711dc3b46f33df43d2f1b37)
(br 146
(pk 8 22 0x9ec75eb66272f4a9bb0d837e92f50733aa23b8351c73c9dacfb1f9f7c9cf5d13b7915ae87a6535a81f8e62cfcd73d739a8f19afecdb3275fd2ebca88776f23711cbb5e5e454287ee9cfe41e63d386093d7a973519e8795e5e5436f19949e42bcf3f92eaf8a4beb9144d3dd73c8be94ab73f9d4851f99d55962eb997d897f2f48cf37c3bb9e33fa3d7a73d60e89549a89c9e5eb6d9d33daeba692e8e9ba0ccea7b69ae3f5b8770bcbabd97290cf1d4de41514b877356dfb06b5dfcd73accffa06fd43c8e4f6cd8e3edd4a0eea642f3c5e2a7394fc8b6e9cdf4414fd8289e2f41273ade4de9babdff1ffa8ff9792cc934b602a99bc4ef2ab8b71befacfe8a1dc3abd198df6f1501e364743d061ea7b2c1b053cc10f79e558ccd6fcaff7264defa5ea7)
(br 202
(pk 8 27 0x106030ed566b35d4c175716fe8d5be35eea333f8b68e73dbd9d5d0e6ebd83ff7428ae59e07bdbd23d7b8d834f753e2d954cf58f6af7bba75de3d03def37cbc6b0da7c7a39feb78a43f7d9d6e50f1a4d1efdde90510ac1d7761d3adac34666f07f0f1ea0d749c2bcd6d37c5514a74102e1866bd4182b7bce73eac5bf70befcf5c33d8bbd78bbd7aaee32995c57132bda5346939da3a40f35b0d344f04af7b9839ac9d88dda83f42b5fac36e8bf65f3daaef45466853594e17470af7414ba7bbdaee367d86c3a9f77194edfff15e9a0be1b929b1c5e571a8ccdefad729dcf29b6ad98c5b73ca85ee7b0c865fa38e1baf67c67a25ee828b7b339e7b2b95e8ef7028d88e2f5dd0f0fc7a73fd1b37)
(br 188
(pk 9 26 0x337d85f41a6e3d3de328a77f0d5b92c83ce417b6c29da39d3c967b6d284aa78a0fc7a5e074ff71a29f786f7483d75112fd09a52e7aeea30514943f7d6bcb9d6438d715d3bfee73f9d67a274ef98ef7fcc39fdd3bed2c4bf453fc6ba2b86cebbb9d950cd6ff3c9f54fee417d9481bd741971ae1bd6f719a89fcd73bc7f6bdb896fb0ee977d17857acd50a0eb567df706df84e0a7b1ecc6367a68adb33c7b09fd4f3241268d2bc4b7fed66f834bc8739c9e7798d3b9e0ff0f69f7060ffa7135ac5f5118cf472d1d86dd29f7148bf44f973f896ff9ad3a88afad7a905e17d8d2e835d31cbbe608f4824645fa73d4e791b152e976fa341a82fe051a933db42b9d43d440714bdf373b0bb31dae7e7db53ed2d18cf4a32e278fc4f7fc6c6a62fd13edcdafa439f79c68369d41afb14a2bfd4322a0bfeb799f50745b7ba6fa901e36ba054d3dcdf5d7903c2a52a5ce9c7e63cd1bb79428cd56ba9a5f5e4dce7c1a9c10f521ebb6d3bd040a834df6118e1f8153467948efa79fc029e7a7279529625db84ac6258a5053d060fee8bac2be9350b867907b584a967f5ded74d028d17)
(pk 9 27 0x3ff74f491d062e5d0d4a25413d028a6c6259ec236882f3709c13ba4ad22dbd21d92deebf20d1973ff86138f5d6694ba297841f1cdb05374d2fd8c064a05759770fe8c64b32558052a1be925c953cf5ba0da26743aa15ee4b376da74fc46ec393f9a74e558fcf7855112e6efa134d1715c35340afaf611bbab5133ca867b376bd14bed0a6fa5d1c0df527a2bfe33c9db669773dbcf48636df4bd82df27f96cdf1be47577b8154e250cf1e3f517cbb7ccd23d0d0379fe835566f0e80e5b2ef6b1e93f6f86c9d43d273fe978e6b96d8749d92e6e6bcf9eb46e5fbd43a454a5208de779154c340af4afc069f151521b25aa194e5b3587547ec41f511baa18f435f477c96539ffe71d50a9dba75c69f876f99e31ebd5566b513968743d830f66e61fd238cf3d2960a7ec3e94fc68b974fad6bd028aa09eb4665a8ce771345f067cd09be33fdf30eb1bd487d7b9c03ebfa705f588a425fabec695e7ffec0714795debdae6db03e086f9a7dfafd0be642380c6b1d8d3c6e9c26577d58c2824abba0d862e1781e037fc2faef74e4a83098352d7d5dcb4e74b0d5e9d45de9c54add44ae0531a094efa17f77f)))))
(br 154
(br 116
(pk 7 21 0x727fb9d153e8b3d8177283ef02e54addfc7fd98707bad42a550eac0eb52f1c98d5e57413f82f15164e794d37db78956bd154f0a9a36fa7e9f14a2dea472d9eff151bac3abd157bdcf516ccf78e089afda2f3d9072b8178bb970761b8aa68bbebf1cdb3e0b8fc6f89d8c7b2bcf666a2c7f78af2f152c59613b94fd7464e57fd6ee7c1af8676ac2d6ae20f)
(pk 9 30 0x18e395d33179ecc7f216ffe5d8a25ff2d46a5b37f887b3e1e65f8a4574e931a7f3715c9bb5511793a7b3f8b8e50545373d81e54f4828c7415b7fd3f179ecb11045c7a7f4ffc9e415374fd7c3ae5c2ef529c2ab652c7791a96d44ff2eebc5e71729fcd369be419fa49b49c7f96d053757ce47e18c3f2f2ad7a538bcdf5b3783aa2b5ae874715b38cfcdf0ffaceb0be3b1ad5e2e0f7378bfe8b39151789cb131ab91768af4622ede7c8b8208d34a87742bfc57054f31d9672a27b3ff04ff2dfd15cbafe78e68a4e5ea87a0c5cba3b739c55f8b38b49d7e4575d5e939c9d6f8b6c657d622ecd9117ab29bc3b42cd459c1d77be64f199bef203c51a8e56eee2eaba3a7c2bcd7a4d414e12a392acdcda5b1c1da85f419c7ad345b2a470329ebe62d92f9c5128a472a97511b2eed78f2d55e6925f3f93773f43df5f5b7593b041aed32df56e1da45be37d6fc96e077297a5be126ee48b5716cae38b2ada69bcb2a6dd4fd1fb))
(br 67
(pk 7 27 0xdfcf792bcfa471abf1d9357c9e5e2337f9b2d7f2179968e57671708d1565fee39b3e5ee2637a4813fa839e46cae7917a5c9e1737df637e6e19cc847050642a39ae35c2eb3fc78757ce93f7bbe86dec2f0cfcdf85efb8b25cf6bfe7ed228297e550f)
(br 163
(pk 9 27 0x1c26b3789d322bc0c264e82c999e97248d7c97bf60cfe1796b057ce75ee125afd1ee67bc868d8d69e33be4fab6da8241d8cae789dbd6d8b6dec7929512f06d1c1b790504f45f6fc1f9add1a9eeaf1fe293db42189be90a19ed43a342f0e876af96db534a683ccda96e9348e36384a5eca2542905069fc521f86d1505b49c33cff460d8bcf612b557b9d7e9dcff455f25e8cfb293ee742f9925dadef288c4ed7376e104e15ec2a2a30d91d3230ef7b47f913ee57d3c27c2f5876e96e5151ede7d1b824c2a1e33dab2f9294dee429793de93dd6c9635eb3767bf23ed6c55466a2f6fb8c2f2ddbc544efd89c52850f474af972be6f0df3cbf0a86c7664a311d32a32588d7e5fe4af8ab59f6472cb7e4afe51051fd2e5d899cf73a8c18b1a88ed21a853686a69bf5c43948521afe42cb9aff41d0eeb7319bb2386d2e051ebc8a975bfecc7132edff1)
(br 90
(pk 4 11 0x45274c85db3299acdef2f703d0f)
(br 178
(pk 7 31 0x95af910df4e5c27873fcaa475943abd20e572d8b6662b8cd75513edf9f47f8b9784bea2f3efbb79e436f6510b9144c9c7fdfc571b250bdcabe5104d28bdaacb3f1fc365fd7cde73cf384a647795dd5e6a70e45fb9fe21be6fb323d9e49c17cbdf6f737f1da9a05)
(br 159
(pk 8 23 0x73c6a0f5ef937cbb1996cd61b1caac366a6b7fd295ed7ba3cbd9eab61b19ae9eacb1fbafe9160c31d2f95789c36d20d3ebafde5243f92d16d2727d8a290fd06e3f62c44be527ffd47f44bad96a34585fc6ee3ef88b8d6393df5f75ee2ef5fe4ab07bec7f5dd28e52436255f93d7c4b0bd456e4ec512f5c29af35e8dc731617f10bc9e6e5780be6cb52a3fe51c73ebe7279fa07c1da05)
(br 69
(pk 8 33 0x7df501f15ff2db1c41fd7ddc6ba5395fe398ef671b73ec6a096241e74d74f7fc7d8d57cdca86ff3d87e8a328d4366ed9d13b5aca7d3343cd3bc510e1f962bb95cd21afa1d7fc9ebd2f27721cb17d7fd04e7a79c529eafa4aff9ceb8bdf535a0f32be97d38270ac9bdef8c9223376fa72d5432a877259ecf37a1d5f8fb6d4d6c36e3ea5b9985f0f30cf9eb6c23d4375d12ca7fc3ad5c4963517de8d688a2b18a4571e7dc7b44b91209f504ffdd252aebacaa21f7ff73f68efdb8b6d3a7d1a4de287bf914141d3d7f15b95f577d12f2c92ff95f048e519a6b8d4189d4f3886f3c1b357fed393fa6e2e51171f5dd2d96eff0779e0794d0f1985ccf)
(br 166
(br 123
(pk 8 26 0x12f9a52bd244b3b098757a5b06f94b2a88d1995f5e9bea629a39eff12eca2ae41dee82bf0b3e0df19124708cbd79d06e8946f43acec55d167784ce8e46e2c4d8b27cb9719d68323b3b6a8be6c9cd945f120d6eab38c3cccc2273b1f09eff827eb77349c96241e68f9ae520ef1e9ee81b1a72abb8a0977dc8e37fcb795e6babcdcc99e4ab4bb3b595a8cdb347def53729557a6f0d9c83745eebf3ac5a07f2955166f9eb4538cd20b6fc92af7bc8e851ffdc57e2d0799afe4ff8d9c9afc48513b9d5eaad652a9c32e237353783b59e9c6749a537941dd1c36f78f97713bbce187e5390d9bef4965f21a3564cdf48bd3d60d96d751f6f23e66759adf96e1a723bfd)
(pk 9 28 0xd491d167fbd4cca32a15d38f77ab2a88b2bd96c99614bc7b6b15ec757d9683e4139a5d4af7270d101f7e12d7f3c41f2e92ea080ff7d762daff94af389fd3495561db2f86ee57269e97bcb7c2572f04d7ef2f61bfc94dec2eb5f977ba4f4596e3b9e43ba8ca5c744d747dfe3f33a573d8d8e22d3c87ef73ceb83cce8d9e497c4ccec5b9e8269eee2921c9d7ab9c69d449dc729d8a5322de3128ed9651f7c7cf9c4cafab826d22be2f9e5fa2d62397f8e7cb7ccd2724735fc9a9bd4609c2690e9627491caebbabe6e5d4dc877392b5d0a13e227897eace4bb14c4d05ef0eb94aae786cae7b16efc53bd16e8e3f4f2e6bacae29b9258ef199ac9c857b0aacd657c74dd8f32e3613bd84ebf2b912470d6a2504f1fdf06d5f0ef3c134ea7abf8f50d87738c524eadd96f77be7a46a693cfe967b09ecf2272f126be3d8986cf9f3c44ba7ba225fc1b96113cf9a3dc1f104cae65dd3fafc9eaf7f8b84942849e9c6c5cb10d47d3723ede6bbf9c915372589ba266997ae1a90c8941c731c1bd71a0df3cd71ef1d06dfd435e3fea55b5eb35cb7639afa9fc2e7b4d1986dffd))
(pk 7 27 0x75f926fda5c32c65225ef8532247f2cd7faf2bb887724d851ca7a8c2b83d46916a4d8bd60e8ee2ba98ccfb832fc5ee8b6066b939468ff3c2ecbafcfec77a4067a42fd7291d061dcd6ff))))))))))))
(br 167
(br 87
(br 154
(br 126
(pk 9 28 0x9dcba6c3a92ed46a56097bdb337f94fb9497c04b75d4fec701d2e1d5e9159ab551caa42f59d66a2b2aa24118fe470fde375b954fa659e03d1d6c2cfc9526d5c21dbed99838a95d9c7a7acb69badd5e62ad50ead99aaae156f2a8f2d3a603e6c5700f33fc80b516c115729b2c97d37ca7935af996e5217cbdd5936e534908a88672b3cd456674915eeb3a4cf4ddb4af813510f169f3f8c8de1febca7f2a36ccf6f79e4ac922767f2a2cf15cb6ea9b795581007cb508d36667bc5643a7e9b4dde51c493ded1f7c848f7a9804258efaa3214f91de4b3dbc6f59d3183f2df8171c8b3e5572756d8e63578c5db3d92f8e5bc7a4de58af7e2df64d213bebcc2ee57e3dd37926e011f9c3bdebf65a0c55a8f6af98421c62eb249a6ec7394387b3e5f9abc9b37d6f2dbf86fcbf58f)
(br 153
(pk 8 25 0x393d32d67d3b6946f064f8eac734867c583e2db9b79378107419f3f5b591661e2fc0a74761f5155e49d2cbd6be19f3487c88bbdf9299de44a57cb14a0c5dba419ef38f04ab5fb91b52cee27f6a10c5053a9143956277b2879be2af22ac0a08866fad89dc889d8fc9bd521c33ebe34f56fc23cdba0ecfb5074cec705b590291552753c33a44def5312500a99a42d98b5564595390e18ef6c35734916abdb6da3d55f573b86f02f54f0b26793cbb746548b68874ed3a9560c9893a90a1e824f2bcef0e6693c9a622ee097474df31fd53a6acf86219392a8090e6f34a49c279ab37b54f5bf4fc9b1d26cdfd311eb)
(br 54
(br 207
(pk 8 27 0xe4cee6eaf5d218141f38389b90c932e6f967cd8e7623dafd74cfef311cdde4dacc55028d39cafe68b4e3d82535cc18190c5cbfa1c2185d7e6a916c4b69ab24fafc8700fbd083119214a7bc857f6d5586487252ccde0963a0cb297c026a8f57a0d34957790776db31be32053fb489d1cbfb6a6f297e11dd5799eb1e579965a6aafb85771a725f02c11cafc039755dd90e87a0cdf4fbd2557cdc237dcafdef2396cf62deccc5341e21578d6f21fadc95341f4dcba2e6cd6e3c8f4e8653c6f0e668fedeb66a37d58bbeb26cf6532797685396b65f119361f3660a2a88eb6ce3f964bb4199c3a2318abe4f01ba156696c5a72191c31bf3497406cf0780f91008c4432cd77639fd6e43c157)
(pk 9 29 0x5f9bb276f4955d603a0cbfe5994310908bea5cc1c8e72a98aed29b1cf09063241c1ba08ee9a4ac3fcda9d97ce50f812694125759febc6a2bdd412519a5c145367607a6ee155a5c8e7b57d8ef354fbb6114d8e88e0ef36336ce2ec19355dac55d999d84cb3fba0729c576ada6b578a76799c8e23a0e2bb070e82261cfb0482d635a0e448c3ab8c38c887752ad75b14f18eae4f15e681df6789e320f88393fbaa64d6b8331c60ee59c1917e55b791a89459392cdea063d3e630c8e7ed5e47f904508676b4e0486fc43c12fcd60eaa84484df158824dbf72d795b4f1081e2bcd7a9be9f089a7ac418bbf9515c5715c94851e647439d69e08b1c08aed263c157874997e8aefa6f8c857b62d80e1d5b6d9b2f967bb6ce7b2ca5565f01c8e462aefce9c44bf6fcd823eb5ff926b667b21796b2ad7e473f94e78cbbe6caacbe67790e9275f6f))
(br 72
(pk 9 34 0x2fdd64b8882ec98bcfc665b6bf2ca3d564fdbb026db27510cf4a0a47ac536e1129d6c5b6d61d16dd6de69e5f16ebf47a5c225927516e4f6194382199c9461f84f6cb7334725b7f0e473d3ada6d960f0f9df8e7acb7194f65f07d3608f6cce439ff6200fa96eb6ec92f88616e0bdf25f498b6a678c3a4ea44f58b03cbf9b97f35db5dcb2d89124a7f3d867697e3e77e4d8b42cbe0f9ac7f194fd1e7b33a0ea832bf0d6ebbac3acf07cf62deea29c116d074c9743081edeed8c1d9c29d87359bc2e7f6c43aed99c0f3c3a69ed97e6cbf016c6be0cacf2185fa067c165f01db142114f93a8f3f886cf7d26eea0bcb87483aa079f465a96cb469ed82d89aa32d24ba6e0a2edaa970e9d2e1153c6bb9a4fe8b3ec123dc9aa7255c73ac3b7e232febe4180872fe4ea1e596eaecaef8fef180949f69d485e79cf1d1876f10f162bec3a52ffe8a62f3441cd275d39664d174148a2d3c5deb2e8a810779b12ec443b6b2d224e977e35bac8529a2a9f9be4ed9d1616dc399905db11a0c745b15bf2448341bad443b7976be0f57)
(br 111
(pk 6 19 0x7d80e82ab5691c17692b486913ad0e2ba7456492b4745de5f05d93248282133efc9504324e9055d1e053491c63bfbb23dd6df2e85cdf2dbf811bf9f)
(br 90
(pk 8 20 0x47897c9e90b8289fdb06510c595bdf96e6b4b473fde477f1ca1173bb725b9e92fb1ca73faad1e05013599f54550b9fdd66723dce58f4b2c12c9a5d65720bf6d0e05fb67221bcb496e7f6abac642db54bf426fa6fef0e833a697559bddb3484f8e3f209358898dd2e59a2d6e4a27adb54d243c1074df3494aab61bd2cbaace795a6cce6b4286703ecc5b5ddb342e4c396a5338fccb12ecc2e1991128a497d9674b3cc4334aad2ebf137debbc2e43c38f49d93a7faf35fae81596595adbe01074a76597575a6d285ddb33936fc4a6b65c58f481dc99369169dbe0f2be07a3d8e4ddfa69cea8de670957)
(pk 8 21 0x7584eb1e6efd484b6d160fedcd3d99053b0238eb77f36bd221825391efc4599f1cb2ae5fb66563695bae44038dfbf238df994460916e466fadaea697f3610ada6e5cba33cdbd9db4d9e1da7de1bfba9e407d27b6b26bb67dad956079d7967c73e4ec9f6ff91aa840fbf2fd24af365c116db57e69a4a0b1ba255b5678701d679a7f6bf4124bde4b9cf7282b669bde38395b31798f2cf01d77a0b54239a53bb67b1be0f04a5d5c5776cba9ede4f20f6711e572303cdf7bc0726cca7b0b332acfbf4b99ee822bf7bd74f611cb99c21ad95cdf9b3b67b4d997e4ab6f96d279d8dd6fc92975de6b0491c08ab557964a095dedf362832ced3ed05aa476911d5c9b5c64ed06e8fbbf4d8e954ce49d7c69afdd7ef25f29c22af9765cdf33aee6778e9b30e47794f)))))))
(br 166
(br 126
(br 106
(pk 8 21 0x13785ca7dca10d0a640fc937350c9aa76c425ab1431352ab87bf22e66e3cdb812a1a7f5c21c042e0f18bc983a0c576721cb1c1ce157531c242e4a6cb7bccee756c478f4c44abe382c84d58c8e7541fa2d65b10b8b3964991685efe4096351bdee541b5404831931d5c4c0990db1254dcae4599c86692657aed8ed54707ef28b0127534fee78ad5a2ed96f792a3c8710faf3e4fa993e61c3f35090254d929cde537930edd83f24c9fb76029a428b276acf2ad2754d2765330e7f3327fb3338d)
(br 98
(pk 8 23 0x2bc42d7cd39307224ae1a4249395e59cde2adec44bf9fb84f6bf60e35945661d47355f0884b5184669a5e9159c1fd48f32d398395de51c2e3fb6e6a5cae4610b493f4d1a65dde2b9192c7222e9c08cd347791adc0cdcaf898891d384889c99d646d897555a5fcb9465a5a70d20970b5dd7e51c47420b8099a95221a5dab93f2382465ad8d79e435c92e79b3dca47673ccc83c9fa5c22132a808848c6499401e147d5)
(pk 9 33 0x1575f1901d9a3dae29df9260ccdc84af898cbe2fe65d98c91e637fbd18429844d3b35a7366e40334164249d4d7c611d9e3e991c090b27204dfbdd8b4e04594e9eee6ef8c7f9ba7b32391b2c7f2b3fe9aee1fab50a554f926afa690776c66ab37b2d77a657a597c2273aa378d3662b29b9473eece1599e5cb3d2b844ea6ab9a65ddaae6529acf0eed54f8ccaee16591c352e6772bd8676f275ef428cdee33a383cf72151e470492a642e4ecad132eaaf90eab3c60f2bede2cf6c4abbd3f77156df8e4b88707df8429c6990b90eeb5dc1ecb276973c6f4bdcafd8b4c22f7ce58e467a81e04af4f9e35fb2ce66847a248745bb26f29c8feb04ca44a2b01310791d5629dfbd27f23d871a3c65fcfba7019b8feeb5b928c8855a4a193b21c96219f809c94e4fe3c49d688547eb13baf9753c60f1db07a507332cdc0fab0932192f3477007c2f96a5d7ef751967d4239f69f23b24ffb6b2bdc941202233b793025c89da5a44eb28fa70159432538ae5ce9ebe4fcbbb4b0993b54304fdda4565ad00a3e6e5de8e21f48348e03eb6ffc935fcaad524b5)))
(br 119
(br 144
(pk 7 23 0x6b43255dc04b25708b5b1b1fbac7558ccf62da3e3613bd0eefbdc4e80a2c3a4ef3f3ffa86ecfe9dc661df57badb2e86cac8f88620f75a65db78ae6faf8195b6ae5f15a96334f8749d9291834b3b3)
(pk 9 28 0x2496c33bf29d562d9586cdf42837b310e4b0d9fcd37a6e9be08a48a74ecba47fdc1a1957ad95efc4992c8b7ff512c4d18a5a775f0235b56de2d802629857e471cafd35773db1dbb22ea19fdbc9abbcb9b35fab862ab5fac8de524ff0db82de763db760d8f89612276cede9142a7e57eb4c83a2e0e8f65d8c4b3c2b77436c711abe720ea9cf74908f1b9d756277718b69b3083a9623b84b4e6facf7bb3bbf06b481d53a7653b488acc60272d5592d32e9e6e0d63ec4376b698528b6497b94c97dd38cd6e2355ecd2e2edfa50de9037841253676b66f83e9b94e25b38fe369120c2822660da48b75624ecca43de8e0dada3cc5bcecce5b62db5dbdd97c6ecaf3bf8f93bab96f2255eccc9d7c1d48dbc5a3793b1774325f51ba6e195fa59c8af5b2524aad8e82bbcbf4de5d3a28dd2f54414eca4c74ff4e354750759f5916c5b1d556d574e4ec2dcd6aaeebf74f04b2c7f764d912bee9fd434a5abe1ac72ca45ea1b34cb6f5f777762fce5f32751ffb6cb6c469f65f63bd3f2fc6259259c335b12bad99c2d8d824dc73574fac1a67639caef6a811d3fa8b29d48a6f50db3a3))
(br 175
(br 144
(pk 9 26 0x8223e1914addd63896f3aeafdde78c7b0acf6478c5d38c11a0c6dbb5c0ad347c12dc5c9d42987ff374e7b0916c3f0e99d6459a8665b1e5ccbf28bf50831e8c24b23eef45bcadc9d8c52d074b7261148c46a8ddaeb6594e8f1855ba1b33c7d8dc0a1dcd64e91e3ad25d15bf35b2bb1c3641d33d5ec0a159f3bb7e7088d8e1756bb27b4ed69c6f0d09777989644b1d639a67c1e1d3ecbbaf7188375a572c99356f90487556b669248ad46d46ea76135a0cef3f55b8f9fae4dd951b92d3e316babefe4a3485b8fa5d3edd80b0459af8d37e2ca2c9683afaacb2d9a4624916eae09d3ce365f20add1d7725a6759e3765624b5bb64ca3620dbfcc6f0dfb9eef63777e35fe68f8b63494d3e4b73e696d59f1547bf9ad1e56eeca7672d2751afd4692bb552ee874adab15afda8f234d24ad53d60977988375dd907eb31e0f)
(br 153
(pk 7 22 0x8d6c7a5aa9683638ec29d06f6554349aa9db96b1e6e414d4eee83e6f9243647558ae1a3ad49bbe3f220f54ec94e23cd9b9d86a19064e93b1893f348ebf791c8691de66eb2b7617541aab78aa356396d77795952d3586e9dc83e9fdd8471625ac8414edac88c6e366f4ee2302a69d859bcc8f311bbcacaf65de258c51659ecaca24adb48f58ec3b3)
(br 54
(pk 9 27 0x1c904a64e8fc5a7f9aee25f0936440925e3883067074d149e37cfd4c77fba9af99bb4f9becbe9f86d3ba3e1bb5d429f04df8839bd5f4fd6fe44b4e847227f6cc0ad226c1c6e379e5c96c1f0294d065a7d89ead98c84c39d9a725f3f9293ab77aa6e7b6c5165963f6482d994c1f5d1ee6889566a6f76caad9be649209a4526f2c92fb627374df1184482ce568df284b34949c8538e18f6516b70a64404cde0c5b596c44b7662388853ecb5d6e7225a59a29d348ebf417f57128538e5d5720e681e2e27464c0f093bcedc05f21d7b09a96e4a590ecf809f54ff58f2124a04b07230c7894f61b15bde053392d4c2f22983dc1c2ea129f10dc4a22188b77efe47a6e670292d08a7ce43ad9a0ce923b1d166f3f829461f5691290a2dae310b96668d46758fbac0a2303c6227668d67c9a94396fae39eaec25de984f555d73d63d16128fcaef99fede08d)
(pk 9 36 0xd73f8b69d5bbb247a764fb5daa2cb73fea930a50a5653713b6cc5b6ec72d5deec96586f6e9f32e6ea867b23f54d23f1bb2c93fd935f588f984b2326d53b96516d51faddd91bbeb3261fcf83cf48257e9737d564ec8380feb06d24322762b34b381b1a4933d6894df11d9f6256a3e6f99c8e56add6c47eb421283f82357e4ea4b37c9be5d98f19dad9557e470d99c2219ba0d068484446f2f77b129ed05aa19d312d7bb1ca70884b8f6ba2c8f59c9adcf608b7cd65de5de35cdc9bf8d78ca74e5691576f1308b6e5ee19348ccd69bb6684dd92f824833e1b33975bc9d19706689a0fce92ec97cf1bb269c32f985d0bac364e8260c29add342e9f76497d09bf1c195976c4dc6ed6db3378a78e86fc83bb9124d23b5f6205479753d9fc2de4d3b378fd358e293bcc22f554335864a7249ecdf16d1c9d5b32edf85c8f3336756050baab1f825cb535f3671bcd6671d0b6d61f16f057e1d6c452dd9e923c253e4e844d564cde6252caafb3d607c29ba177f35c0a6ec5b8f4f9fc6c680f3665234b66b79b9bc69822dd642f3407bb08b3224d1126bf934de4141c32d99ec0a1b76eef57e5))))
(br 182
(br 105
(pk 6 21 0x44a3dd07d8e19395b29c5b45919ed2e23f59346c5bf49e9d9b54aa758c3adb783bab9e44cdf)
(br 77
(pk 7 23 0xaf0dbd23d3caaf83c4774c1d6783ecbe6f8fb474887e4b579c865e96c45b748f6f88c49a6964ab2ca2c4672c71a1fa4441ccc3a419845717e506acf57a64ae193071b5b05ae5112698e575d81e6918a5c46ed9ed5f6f01e419ad4351ae537c660a2d9bc6f08a61759ad5f922cb24149b1cde262dbe644aee970ea6844df03dd6c72595e1b63bcaca3d22699f)
(pk 9 29 0x14dd64ed932a83d71b1c6b5633239bc6b2e08a3c6c97051ec75a6796f9f61685d6c4d2314a458e8b199be590d9c9be8c13f6f35583fc815ef4b955a61b64cf226726ffbb0a6048d9bef7b326877af95f414cbb6850d9bf540cadbe361d3f47de90eaeb2ea1908b66056988eac3ba7d9314daddb428a6df238df4b81f5f392a9bc551be51a413b2951943249f2abe1d177c13070ee6f9642ef48f79c3e4d568511dfba8b69aaa08c1e9a6f9653ea329d7d93dddc603d873de3a346915deecf8724f955f0e9a3284611be1dbc575a727e172babfd38dd4eb07bdeec8d4ca0db8c47692a8755f3b2eb9a61d2ee9c03cc535be61130f2cc83441d6785f3a497c8934a4496d8aee4707844b4e9a9737bcba757c7c45882879beedd39a4523157e8c41079a8abd380f5769a3e267d85d1e4b0993fd974eaf04c3465460d1103f0533aa4d154682dd)))
(br 210
(pk 9 32 0x2d9f34798465b218d5f844967f0688c3a7ad7c64118d07c965569969d2e57829106d790435a403c8d055f24d7f3b907546aa3cc6207cc8af0789846b213a094fa0d5e7ae5a77458d259aab20daf84b13e9cf5820d1f9b11101eae04965bf5c4eaef10fea976a9a4b29157d19caf24ef0522af41905a44ed30a741370e5509d411ad709925bb259fc1a3a9706b78df1106dfa64bbd04def2938f8522fdfdf0ecb03cbbfd49d3cc101e96f768b271a1c0d82af259a506cb5da4457d715d6451945b4b957dd92e8cab47824a6e1249183fddff6833ad07eed7e598f946d7d5154838579765a61d23d0a4bad5c62f349b3e749e34eeec94c3b9f3b720ddeaf10f341691de173adc38b6265b826e30cd3a7f1a694c9cab22ad4d9314dbf063d5642fd3835574603c134994d6785cd2e508cca7093284aa8975f06c9f07a09657eaf519eccfaa69b84a6af8ecfc5faea9b1d0aedb5492d99365cf655032575b6f0d8b6ce2b9ae5b1adf0699ca69f351d1bfdc6ed3eb279417b9aedf498de2dafc694e8319d4c9299eb2b2fcaf13bea49a7c1a62bbc9f194d2fe8c1faef8bba45abe4443a59f6bf7babd23aa1277664c737)
(pk 8 25 0xf07bf17f936f19c9adea72dd1dae55643735208c57e6723f5847f7ec53bc2e0e81e670d9be9d0de053391faca42d94de97b8a6085f352aa6ed891d321741b3646f4981ad53e4ebcc15b6b9545b2a9bf7e4f8ea5c294fbc62ef82f9a770bcd06e3904529f696cc079a57e559b8699b874bf5b6cd77c18b8efdb374ef76baef75a6c5878d269f396a2c7b9bad38d2316bec4a86eb24dbc850db66a7168874dc9b1649e5813b16c77cdae3f1495469e30b866ba931aafc3a699f13))))))
(br 136
(br 146
(pk 8 27 0xc4a62e95668f4535b4dcbbaa6bd0c46555680969db329d37f786c2f9be633a485a6f22efbdcf2a37d35bd3c019ad2279286fd10aeed77cc4baaf71e8c4d4661b097052643965e44bf443b137c4f8b659a4feaf97053340aedb5d7e4387e59796c4df1e93ba77b26313269a1dfe68788760e6ab7cafad7a47a256f0fc698c4d1ad257ba41ad51e954bb0b5eef55ffd2fd345f00958f0681fd3d3b3e0bde65d96735371e94e04b7b85b3558a8591a0f8f55e21ad9746caf017594ee17288cbb1519b4da1b666a0a1ae9a112b7c4bdb06f906fdc4b250ea45d6077a4a6eab17d7e3665b79535fba68c637d99)
(br 156
(pk 9 20 0x136de37b2ce94db7cafacc7bf7936e78b5ca2a53097665e35c2f8f359eb95166cd3c9b311bd978e2a63acd6c759a9fc09d28f72895bc2d1d0b631a3659662a16b9608689d259fd5f06c106a0e39065c6c52d3c1fd98c9ec0a94369b1e895bc9b7bc3771b4c96b1c09ef3798974bb04f6e10be6f3a49659a6e8c829b2a2523c5504bb5b3c64753bbce785c599362e5e632819b88f4a2502eb1fcccd64b00c7948b41ad22da6c432f13d6e5df43c5897c77b785e179dde580269568bd566b10f194a8725e8b17c1936a8eab27812efeba335d4605e51fc5e238b974971ea375b0e378bbe556badd1f74049f9345a7716f9e25b5e779af0f12a5ce79b2d5dc1f676cb17cbaf76994cd5b3b2977fd82199e306510cb341379eda61b1551e024eb758e61c4eb16410d3613a4950f7bdde75f3c297feccd)
(br 164
(pk 8 24 0x4c33e8b355baf48d1ab45be79fc2e27fd0d7b30dbc8be1beb25ba7b7874d19fd042fea165bc8be578c45988de9e534c85c46e931cf5d5b57c4651fa94cf62d10b2e544f4fc08946fd58a87492ed91c62f52fdbc68b62a331e83ee78abb32fdbcd61b1bfc9963462a3209bcd6f22d424589f74d6499bcba547f1a25afa080ea8ab5190edf32e2d3e532cc96310b4066e0e894ad73cd434aadb4cd67b6a89f8d154bdd4dfde14f9494025221b2f9e31890e69d7c230d06cfee894f44b7181a870bf371ca861bf4b9ca9217c9e4bf47bbe5d980d43a088eebadb3a315b9654badf363515e5b55ab21c43c5adcbbdfc1a7f4918e6e5d9f2ac97d625812f)
(br 178
(pk 6 23 0x13642e137d349b7e37f93586fbfe53c9beb679f8cf2124a169ec7acdc102abe4dbc825ea2f4d1a358687febde1b15)
(br 172
(pk 8 25 0x27c784f13f94038b468624f291a18d050353ca8526675f3dee278ae99a4fa874ef29a1ed745bad56a64ed16eb18a30831c98b6e883a3b85ee2ad30d525a1cc99274318dd1529dc2f711fbcd0c5466d52d8eed9d1803dd2e94beaef638ab4dcf6f9a4b8a94cd5a643b434210cbcf8341f0a6ac46eb6afa15cf0e55b53bafa6f3fa0e20e8e6b06976cf21169caa364c4631210e8cfde59fa60a6b64fabe1394145980e4eabcaa05358c4de5d3dd52ada67f3797535ecddb4a343ba4bb796637988deb4e5dfa21f5112e925ccc4fd516f665d6aa3bf28c86644acb1ca46107e55b23da1a791c6ae34bb54d23113ff4d0ebede3786a113e64530a6e977ac9d804ccbb0f4f83a03a6016f2e8ee42d9d197ea32fee8b6e5d32fa6f4f8b4ba4259959b)
(pk 8 38 0x4dc9616e6c1f5c6349301ce5373a47765dbb609cb0e92dee6a7b1ec7b6f94c3b74e525d8937a66c65defbc8d2d8929c84379a4d98c7937ac5d2d8d794bb4e7ce54d2ec0862ad39ee9393b604f64dcb9293cbbe68ba95765bd7dbc9b1c9bc0a94a6cb1677e4d31275221717ccb04bad6e37d7780e7b2cb9e1ecf8c3e4ca72a85a4f13d1e95d6de531a66d784dad88c07709be976ccaa6f69b963c25a50d24cb34d7209774bb8fcb7588fc65022b447e4de85016aa6f3e70a486259a7fb618a6cf19aa5d966fbca7fdc12da8d3883e99ef3679baedc79376f9ca92e7d5978bf6f4d39408bd080d8f10d0ad9b547a5e47b7c2f8de94a617f08945fcaaf90f9a4fdfbf8870bdfcf5af99))))))
(br 145
(br 146
(pk 8 31 0x2083c94ad9a4b4edea55709649d4fbaab34836bcdf2bc6cc66afd698cb1a19d682272c8712a755a7f1a0d27f5a2c294b1ad0dd343274bb31aad777dd89054d6c8f06f84f41a4d4a5398d8eaf34b4c7a0a33f6dee412db2fca645d2acd5dda6599beed90bca64a765f049d21b3498c99af33883bcadbdca84e88f5b4a360c13b4f55976b6ed85374379e2459cc697217ac1b06fa6b4c9a4d57f57b2cac18bb60f7292d8e977b95ff484d2d36a978831a2a9114adc5631a38c5db2ed785f3a4af427b9e857c843f92f2bf549219c6cd23c166e1bb699bff4b6672388f7459912b4adcf6f)
(br 144
(pk 8 27 0x13e636b97b572c7a17e9ae8c6e46ae58d35fe9aae5a3c9786be9a412634debc1a4efe619684894db2f86aee9f358ac74b1bead8c9289fb9e6b5b34b5df608e9d6c8495e53c9b7f067c2d33d4c607f9249acfa3657cd9366f6bc16a80f256c45e9b92daa62e9c8eec93def4da5c5e60e293f93a172c92c83f427c17d73c257f93d2cf74cb319281ef62cbe9ade7dc853592c664ecf6d37b8bcde9f4dc8c01f3f6bc179f9c7841ea9765d563d7bc79542aa9a52ecc62b05)
(br 164
(pk 7 23 0x699ac99e54baee171ebe76e23bf89fdd25d55b10b788e6203e392182595b37cd27f18e5857c8c6f6155d653c12b1f34fdb9053d778d6fe690ba5ca7188b46f34f56bc6f2dfd3566e4ddd60a4b9befa6f0dbc9ed5e9b029074cffee16d8d3eaf3f8d)
(pk 9 22 0x27cceb62dc56b62dcc8b4eb2ae51cab6aa1eeedd6c54cea9a53a513f540ae67acb74f795dcd23117521c6d684fb7530576e4bcf84beb9907ddbe78b6b74c9547504f73fac6b94a69b419759daa2a2ef0a529c669d9064f1add6d54a3116c5a15f253a5fd25d299ade4d231579cfebd308e8718a6d5f5593b39fdb7956b78870d841ab6d0ccf659e5cabc21c6ddc4bae9715ba536abb2d30cf41a69bd46e9e698f26485a607a6d1e5308de52e8f4ff726535374f94e4918f4c26f5a1e08f6ebe9c4a33e5a0ad8d20b18cede2ea83b4c537b13acd907b637a6fdc5b3d32cbbdbdcc7834c67b4db4ccedf0c71e4eb62bacbf206d586e58f4de41e3d322b29d0a6fbb6d31db1ace2ad1eb64b4e5ad88de63e4e1d526f5f2497833c7b79ad5f29977cb0d166688f6f79274a6237d33c635dbe7c0f4ca6f5e4b88235eed39a0bf43141394e5e4526fad8d6de14aa8df062a170d4d7f))))
(br 151
(br 168
(br 126
(pk 7 20 0x17595f9a6dcaf022cba58e5d868366e37aa8ce57b7e586f9f65b195e3d5372823d301c09c74dd9843259b3ca6ed44a10cbab24b5e3d2b89d0393a7f37774a6972ecce7396275ecb40991fb8f4dd65a308af1c60ee039bcf7bbcaaab2985a123384c0735d67ca3c86d78bbcb32f5d379f13e9a4be5a83df779635b)
(pk 9 21 0x534dad8b3fe36776c5b2319d8cf607f04364d4e90513c242d8b7c8b3f2d36555fa38ce4d4c61b2f2095932cc68f86c924f655028246c1d08723700f96b64ea4f0bb54aa72c98150f4a27de55e6323736705839369a59e34070be9714e2bcda5c3e3438d9a0bfd398dd3c74bb09cc126b4c2f95d7e977bcdc5de278d9a125347e083bd9e67b6a954362d8b52eed95ce5a694985a60a07ccebad32cf2eb39767875b17f359e7ee32d9fd225631879b76d1fd8f2805cb03414bf63e51675e65fbe169a5e4f48b6d79849e727f5798de52a5dbe5de7b86b3afda61b26edf1a5299de799ebae5699e5c6fb194e5ff92e98e6c318488643868dfe52ef056e415dfef9d38be31a520a78d203afd2ed39aba86379e9c894d14e072abdb78ce6b1bde6eb5cf64a6cf4cd57e1b31cceaf3c39b6d7e3d6b86bdd6c2deea671bb3de58c3c10dcd9ae556313))
(br 146
(pk 9 27 0xd50e9693f92cb30280f339889e94080231252ecd2d7361833413d884a0ab2439be5d8312e3904f4f2c6224bc31a79a5749d4537e0c58e6e09f0f4ef0bf049d5bbe6cb63b622a135792cfed720b490e595fbc9be8317ddc37b3907568155afdaeb3c8704e099da1997775b3f83e052740fc3ef5274c6bf6a41929516d67815be0fd5aab275189be05339febc4a362dc87b79b5cb2d0cfef52ed772399d3bcc61a783327778779a2da087ac1c090554301e367f275357e9df0f0041fe441bd7e6d88c6e6780e5bc9a4f8d96219a6697780f4db79bd4df4dcde1d7a50e65a0ddc850ee8789d7bdaa0737d67815293b97687be65232fe6f783e4725a69189969467054ea0e90feb4ee4ea4e92d3775e4157a6bf8f7619e072df31efabf2c1e61c62f23c83e09968267bb8fee95e07935bc7a5335319374d01f24ad9978d)
(br 178
(pk 6 23 0x5bd9a149fad4180ee50e99cd2bf351bb7bcde41999ecced3349a810ee6b0771b34d286baef7d3baac97ca08982d81339ec4333c96be64e9fd369fd521d34df)
(br 126
(pk 7 25 0x13564877642f8f5371640ba71663f068d919dc977d83b1f2cd22d80db91c623729abb6b737a14d26fba49df36bf31d762acce354dee19d5604a750cc0ead5b4d833e5976722933c120374d26f8b82fae4d5ded77f)
(br 156
(br 98
(pk 8 32 0x35c041f8d32c683d2e722906f088d069b2cce59a0d377679d6126bdc635d0f14811683f61c4ea79fc9a61c9e96016f5b03f7c6eb326ddad85c9e6fa6d0f42b58a89a0f6b86a6c46eb26e5937de5de264d2a3580b7a38049ed70b8a47427c11485d6e41021f92df3008871a1f9fc2f966f826c38b706a637516734fe1b225a3bd6c13826bb78dec3804aea833293f9d67f7a51e676127537dd39764d02ab06eb82f3641136701e20c09af0f9a59b2c674ea1c3ada74f9aec4d5b4ab26ea27496b66c2672764fc749d4cb43cdc673df0265cdc7f87bacd66aa1e3a0b4c48317c2a16a53546c827ae33b7c095d8281b6c56c672758dcb35c68525f3940782d8b4cf6835fcd208989a2d4116d4cdf10f3703cce17c994944e7e12ada68748c99536090d9be236f0772b77)
(pk 8 26 0x45b5b824a60f3493ac719d3711a092d07ad905766a19ec38553a0919b666b08dbc1fcb0b60f4714f5c537f16c298a76f335ad866ba83c2b0f14c3ed30a59c03ae9de17e69350633699acab35a98280f4ddade59be9c604b4e17cc3a779a5a64e9fc12e41b37843702bd8b6824fd4c3b93a9be5d4126969905a815b32696e6cb3bf196820f1ecad5bbf1ef5c479b906a0aec821f03ed3052cc05d6c960534e4d29de17eeff3))
(pk 9 32 0x1eeaf02803c7e3d2efa1eecaea0f2a9d8586e6203c361078fedcd9ea827a6720f9a6d20a43f1aa6bf07e69d73f80f07f36d98157ebbbddaab71d872d2e673a5341f69fa8a3731e9c09e4627a54ce50e3d49d896ade1e0fba705a625de3f2b5e961bba764cdd8ee0443fd6ee5de4a317af641dcd61fa7783b0f276bf07c4be4ceeb5b94805bc9d4f82254ea9f09d25a021b0d9e43f437ccbb7914dbaee5983e34f55bb43723435bcb2dc06bc4b45b6863fd726deafee9c9abf6901e4ffc9d911b9acd3ca6acf06e76f79fce4ce17c9e835b01e69f99365cde623796ce9099fc46d72ccd29bd30a73496946eb33a462f5155f9fc2f81a62bf791587867eba5cd2d33269b77394380b4c56da185f07dd3977a6a14db6876b814de7f1501e262de9a504b5751a4e836ee2aaf09815ae976864abf34bb2d39f04c2a0a670d19b8567b944ecd34eee2089ad907a73780bfc226622ee375c011369d5ba5f8e9c4f879b0aef02014d5da7c8734c16b9c8c71caf016ecdc055dc03810d92d4d99d64027081e974fa6d77baf62c928145cdf))))))
(br 163
(br 144
(pk 8 26 0x2c90c1217cce74b625d83c07ddef7c07b197e893d9d3bc6bb84c2430184636ecb19d8dca691a5f8e862792dc8678d4676c7e1d4263224f6578c4696fa60d673e8524b312f9b8433761d5d459764eaee5d658d10df92dafa19ae5bdf9e8b70c76eeccdd086aef190bc07ad9377e691ed9cbff70b2357ed734a1d5005aaef3969ad77686e7954f6448f4356e19f98321a632cdfc26fe6dcb4ed75de6a57ea912019b3d8cff316dfc985d23d04e3812eeb52eab6dcb7234594c56e7ad8d4752e6701fee063c374def733aa862892df4c6b7701faa51eb8cb5b73f438205)
(br 126
(pk 5 16 0x1e812c8698c072aae936bfeaef1496c261311bae07b54ce47)
(br 181
(pk 4 9 0x6f2d837e97f8e7dd5251bf5cbf9a4715)
(br 164
(pk 7 25 0x3c997c35097f37376997eb251f5966911e66ec796b765f6c5a617cd621bac525f98bdea33d1d21231a6c895785f189d28e0633086a1e6b45aee4b70ada512be996bf315de5c319aaeefa2a534b8a4b3259d2b6af72928247431bbc425dc946fcc5d9b518a94cf62b73c2f89694520dbf76c4b5faa04a48df6a82a08c6e354b5dcb2cbe9dc0ad52ffebacd291b71481)
(pk 9 28 0x10e1d1a7ddbc0f4d0495a26cc49468df8e0d9a0dbffb35d379443a611f87abf4dc2183d8c21c0f0ea6e4a9abf1a311d296ba7068fc96f7e1062dfa63c996b635a8c6924d05268675b1e9b6ee9372c6912c716efd2e14f93592c4d427bc6b2de4895ddbd0e1cb7acfa438438e67a46dc42c6d735d2c9b7798497f710e98215b7cedcce44b4deebbb2c7e2d8f5cf72f4e26f3c03ee8f42eeecd7bb5d09371cc6bbe860cf5b26f333a91d964492d28de1a448a4d6675ded35bb9ebbbdda442c77cc6fcb2cc0a10a5cd3481037adcfa328c8712d658868b7da8dd6ef756afd769117ede9a0b5287e75f4e3a566bbc9d08edd3f028128f9e4c3f45d0791c4b66a15cf76c922dbdee7ae324bdda8c8e46758e9f4ac16aa8b6de15df9350ae79281e26d0e67bdde86053c856b6ce34025dbe9ef33aeabbe998c106b9e8134c10f58c9bbf31d0862e7cd19d7ef62d8d02ea8b64215df8aad4e78e936eead33808f229dd01bf33bdcbaaef2e2da56a9abae010d0795)))))
(br 126
(pk 0 0 0x0)
(br 178
(pk 5 12 0x26e07130ee4ea41316866f2112f9e7d9921cfe3c8290a6cb67f19)
(br 164
(pk 6 16 0x9ffbcd5355f3b7749ca1699e7af5904a96604620a3b33f11ad8b6c3bc9065c4a82bbbfa6c87)
(br 100
(pk 6 22 0x2d215b4893d7f46abeb7b80f5d42b5d2a11fac968729ab45b9969bec16c44f6f4dcfe13)
(br 124
(pk 9 36 0xc76c4a5962b05bd63ff284373ae8cd2ae9842e5dcd27ba720c2b342ecb4c36e3df2a0cab74b9e9351f0a5a4df1e98937137a96601def0c4977bc2a079aed8feceae01c4dea4fd53926826bc1a65abfd354bbf3415aba611887e5dc7c665d6b05a1f0565c6c57e52df662bb7d28276eab4abd44626b56ecb99b25f91bb4df41d0748e599a5228b643721cf5286bbb57336446eb73fafee89faa5df50ad0ac77d9712f4d4c03b4df766094aead7834cc5769afeac1f3b65767075a6fa7f6b0075d2a97eb0afb3e50abe92f76644b9d64f5529cd24b5789f6e438ccd6fa986682b4f099a567be87776dca438ab1cd6cef4a64fe2d2adca984877a8072b1884df4342d6a299d62bbad55e910fa6b8da19cb55d388b57021edfdd067cdf51754c3e4d332695c3bb38aa1687e1364cce5d01ddb2488ca9743e475fcb9abb363d1c1)
(pk 9 25 0x18ddea985a18add392a5c536e26dbaec8b5b8d1ef6fd32166c3d2eeee9e4389ed614e58bae116c1ee7bb69e73efce7b3a5d36296990ee9d5a6215b48d6fe012ef1a9176496d734ba773cfe43fd0badfbec968535568b332c7071a0f7bd165a76a8f42d83d767bf9e1edfdd39e562db9e549a07a64349ed72e8b5baa380ff71751dada616ee9ac7aad9b1caad1537b9e5d4bb6394937aa7dbb0beb3ab896997cc7afa028789f309ad8ecb0d764f51eb1dae8780b2d061a6c26a7267ab48734a110865e1ba2e5c8416d437bcf7a3ada14bbb38245bf72e831ba3d6be593a33ab9c97754cea4d5d40956a72485bced3c2ecd274cf4597536dbe659b2c12023106335d22dc18f4ae671a14eb66aa39755d28b643a6c7008691217da6095dce92bb558f7e3844775a6497b9968e579ba3))))))))))))
(br 154
(br 134
(pk 8 29 0xba9ecc9ab9b61794f615f0dca53f0deae3ba7cab039838aedf20f75773943bc22ba980797157660ca2f08fb67d93c3d2cbe3010ba5cbcf682abf233ae9986f8f01d3ef788d56e6c8de04aa6b2a178cc55548754bb94ae7b47277ae9f7045d33573788cfbb3df53f04aaeb3c46e77bfcb5efa99ca6eadf9d977af1bc67db0097834fc3e4f7c5e178774fc3beaba7a009af6616a7c33ad23bdf72aacaad8ae6cc468574eab76caacf4b905f36f239be7bf48023af541a085c664737dba877797cdca30f567ce7efa7bbf1a44d8512fd87e9f4888ba9afbaf7d5f0e9bca77cd772b5560492632bcd2df411755fe8d33715cf4e739d062efa826f72f4857f094e03e53e9131be924bc8f55955fb5)
(br 155
(pk 8 25 0x3e623dc9bb3ddf8f5b3138d40ae9cd79b3f7cdaaf113438b2690f9ce739f69d2327db1863988c73169326b29967b594e5ae9dbcd5c81428fc016cc7e9ba91ca3ccf177d7be6973a4ce9430fc5e01726914c043fda632be2c6ec636ed4fa8e5a90c55e72d49d45a68d60db3198626daf41a6e8722268c49d46789cf79e875e8b48add75a9339be1b2f7ce91be222f2bc653c310c5ca1c0223c097a7d965385ece7a9ab9eac9d4d27bed7e73d7a448707fe863693c1c642b962929dce5de6fd7a5cce57aef9a74e6abf0eae5fa2be77886316593befc224ef2f21cd2e4af658a98cd2fbf62e3de6aff26fae99d77a0c117b7ccbb7e2705f65a5c645de9d48b9defb2c877a867683129797aa45f43134ee73180ebbc0ae7e3c5)
(br 113
(pk 9 28 0x2d91c7a685155fccacf31cb529a6923d7ccaff797e57ad8bc96be111e66b484d8bf35711f153f34fecb6f4a5dce6f9d2168bcfee9c3b89fe325c52c371915e0904ded3a31b49cce8f5f9bee10e8459d8de1137d1fe50af7aacd64a7bcf4cc43d5ded337cbb25086ae19393c64de71cfbe82e7c587d8b043f1e9be3165844675d904a9ce5e416b10cde78c2fed9a6ae0c5ad56fb3792aca2a99dc2f18abd8ae6f3d8bebe4d08dbe671cb529a72e37ebe0b56c54497b36a7673e40e9e353abe72e73fadd962a0a6ead30eaaeff1c337e72c7519a4ae1fb3b4bbe8c4f698c2497939df462f21fc1658455f0757e46e390d84463cf8ca7af998b2f9670aa5c667b02afd466765bcabf5619aaedcc98cf1e53aac926fb5829c8f4cdf559073b08b9edd432ed9a697f208d7cd32f23c9cd34926537c93f42be9b9cab78134d5647fd88dc4ead4b78df5f15c777930e275188776b4a183af7a8d4e0ec2a2c855437ddb9e0f65326396dbfdb66d3c519de4d61de7e2a9a604c1d97cd386174e2ab2956b64df255d7c270ee4637954df39765651576c5fef3df7e0523c75bb4f)
(br 106
(br 190
(pk 7 25 0x2994e2a5d6b255bcd6564c04d3233edfd6e3954d5603d7cf98778b1fc32abbdf7a9764880b52f243acf7da3cfefa630bb909eaebbd3e34e835dd1e3d23bdf3c6f50652edf37941cd31e9b5cd7916fa6207a06be5570bd4e4bb18bdf7dc734c979e22ccca6eb0e8a9c3efbf)
(br 211
(pk 8 21 0x3d71cd631720ed7d046fe3a50c6fa7637fde55aa88f750e51b1ee317556874998e3c649bd5061751a1e7711d1e82db5a0274e1dc538f34f69b4d43bc6f2be798dedf34c3e56874df165a938def4bb6e1f79c28e1af85a65423d79b4aeaf2983e068cd3157bd560cababcbc8c5909eea28a98ed52e6fa8caaf2edab45f3f369be16a291de49363acaf7df93f1755d03e2a942fb1d5f23318df5a34c8fd42b7e29d5a5c3791bde5731a7e5e9e178f377b7ae9bff412756232a8d0e6d359ccfc49fbc6bfa558e8e574ef7ed29c522a57c55184554875f6fcad2ea97149bd462af794c5eab020114c9dbcbdfda1d27e2a78443d5bedd33)
(br 225
(pk 8 25 0x143b920cc522f7c72df086e1b221a5e620fefac9d53e18a5d75fc7f6b1d2db618964fe2f82357d8e53a8e0a9906c60b4df518443656e21a5ebd14b72ea3c9eab14cfca775875ef5183e532313c62235514dfc0a2b9c31c731d14237f27513a7d6f5f21e7f192ebac8611beda1a3cd0d12c6e8aeb10cc6b273a287a9e833fb1ebc5931a1d289141748a6041ffa2e36f23cdf5f1a7ed311e623ab199793f75acf7839bd7193b568bcb2970ca4c55b263318c11befe55df89caf2f5d0bcfee52248f3c4ee8d5a9f1fc4ea5392cb9df37a88fefafc73e4bbeee044fc08c98e1fa45ca4a9dc9d49ed)
(pk 9 29 0x39f6c136d79fc8363164059d46310dc07195e631b20d9313cb1c869703aaebf3128eacd6f7ca3e707ca6172308d7e29c12706f9181199754ebe64d7ea329df6479f89fb7fc853bad29d6df2764fc746ff7a79ef8322b55c09fd2a8dea547bc69d2aebdf3fbc90c8325633c8a94d3fc7095644a7f188127bd5765cf42d3989c822af2b90de30f5db0c71d06871cf7241f7a5cf7e0c03ef357ddc794bd79adb5db36aedef9760aee35ab8be4794756af56967fbc274f2ad5c8e5e378bd7e8221a2aee17c1de5d0c3f4971af6afd5663488a929d69e4e965168a3349823cebe72f789c46573f68f4f7c1a7e39ee419cfebc32df2293faf41ba23d655f13bb683298e7ed3ba7e2255d052914eb194980487452aeef461ae7e6fa782701d6790769bdeed94d5b3291d54749cfd2ac72af0bcca5370a7ed336a39fcbeef))))
(br 99
(pk 8 26 0x3a9cf6d4d35f5dd57c9ad70dcc3711458076f889994da6f8fcb3eee56e3bb65d976ea595ede91ecbcdd49ad493ff422467264dbe4ec2c979a99cdfaf99397045efc86ff91bff571b3cc3abecf32e37e8c6fe768203954f657552834d1efde7a1a8e4bcdf254ca620df61c8d9dc799337fc99dc58191d504aeaf3af977a7939e45eaf337d2e8e2a2559e6ddd4f0efa461153de552f7e4c5eb3c4e793c3a4f59e65c55bbc99769c2df6bdeddacacec92e52a8652efa996e9353b338548a74ec9315d55be2ecd62eaf0e2a275184474b3f9e7bd3)
(pk 9 31 0x14e3ee87b053e49273dbecae2dbbf07c02d62146f9893a095d7e662bd7c44d5843c189e8c41b7f945d6f9ad5f1685ffaddf799d807dfda13954b8e932f9083e997853d37bd5f18a5ca76a1be4ef79eca3bf3875c6039aacaad1525eade45f7710be40a4773defa0c924af788cdf01c1f05ad62abfc7369c4e34fd45fb7c9c1ddaeb07583ae31122d569a7566b3da2b96e8f56b0f9575f1a77ed42737cd6ee35e395a548eb28bd54ba9309de59c55277b9594ba3a2ef39d31ebed5addeaaf9cb966df7c8abb0148634d5da55ec7076daadd6b28c4bab8f5166b69816ef083284334da988ae1d671aaca3d63abdead33956f92e9c9463a493325cbbf605459d2af9f4c58eaf0651981c6b3e3d324abe237797b09fb5aaa386ba66b2a1aab9c91c3147999c3e3deaa11eadadf839f242fa91cf64495c07bbdef97cd))))))
(br 166
(br 119
(br 106
(pk 7 23 0x28d225c6434dc73f34f89aaca75927c9647af8591317d35bdc270abc261976e5cbaa6378c53e1d70976914be3971aac5cab9904f936b1ae7e4fc3a72a30f8ba0f8d0b8c5329ab3dee9fa5c6caf0d9cb1c26fce3a469dc6f1dc8ef8c2e448de9f94e476b55a6a64ab4d8a0ef222f14e8f4c55a0e3e3abe1568689cdf76eca22e99af667be4dabbf)
(pk 9 25 0x9c1d11330cdbe677a43ba5d4625a272f23deb5a47dc61b3dc5eb1858e5311822979bbd2ad37ccf56538751a5798be6c725ba706c35a4baf67a5c8e45f0375e67b193e69f271a4433905f34939ecdf0da65493dd365c11bdc952e62bbcceaf9ca3e02c74d82de7b0d4d179be5357dbb0ee174cb85053f568cc9fcdd1c1d0c63a4ed5f2bf468a9ddbc8ef8d3f09d04926613abf3fa625cceca11bada64ecdf3d59ca75585e16aee9f86c933394e2c8cbb6c7977bc8f0a47a1534b8d248eab4b87c3107737a3ef737dcd930e1d4a725faa285dd64983b35329fbe357dacf48e53b7b9bb0b9bc3b874f6112ed32539ad2e391b1fd1e491770a538e5bea6b1bea18774c2f2dd2cddbb7560d0c5c8770caad32925bfb30bcba46c71bd64b6d97d1f7083a8d85d3f107d41daf83aab42e3927a629cb9751c4c13b9bdd2984e3a53aca57866655b8977bd5a3e9965f2db6983b3f29fd4ba9a3b975ea358e7af6c1d230cc499bb7d5a47bf))
(br 126
(br 99
(pk 8 20 0x34329c27ee2d8d04c19375f77beeac9e5bcea0ded8ad64d6c7ec70359dac969cd2132ed8ebbd9cc993475720c8be24cb29f089293932bd9365caf8c1ddb07798a38e4afa52e3995ee57ca92ae51de29f9d4ba95e4630e348e4beb897130d739cb4feb2bad719bb01390780d9232bf71b2d22f7758cc3beead73d99cc49df909c971398867666cc72196ec9dabeb3c19133de6826ab7b3cb71c728f0cb1c9c2523153e441acae53431692557c26074cba272396cafcd57)
(br 95
(pk 9 24 0x21cb62325e6eb8caa18e9bd2e54c917a72db16f5c9df8dc041a4a269a4b83c5b0ca71836bde90674d7e4d9b808b6264d3d5646608d6c7508c0887f0710f3255c98666eab202b29ca652e0f0b24d977a43a9cd95b152a329cd96a7366fc07b761f85c23024651abd2e52a92e6a4b7a5cab295577e9f2fa750cc078657e1a9d7663910d9c1a927b06497baaf84c73ca33252ecd3c83c9a9be9813f72986bb6197a48f314f4c310b4266772ee1f257a7416cd1e4cc1eb669aa826af2a81e57471aa4975ea07bd9e5ca07b38d3f712ccf67778f25bad25fe33d8b66675eb99c69ad93616e88c9212f84bbb24e5c043f078d5755491a8669a5dae1a25cd33b02552475285c9897337c60285699acdc5b4ddcad351be3991d72e5533bb8dbb0dde98f750f667903c8e5d5e907eb657e986537012fd544d4b5c670ea342a6ed45903fac19490d233b32dc699f7529)
(pk 9 30 0x4cd44c6b4c21fb80f6926544826ce4bfbe72265afb74983c349da6fe5a60d4a6ee3c03fc9658e7246396b8685dcad39a57518647aa6ecb0d339a877f2630a2bfca39544ef79255f2dafc8f218b2e4ae4ea7f2484614aab295a9678c892395ab6596be57c4c3227da8d15e261a55498d4353f9b896499383bb764d4df4c25b35373fb5efee827d334e3f665d09bcafddb33813d8ad07bd4ce4ec4656b88dca57013dbdc5b429267b33abcc3a80898aa65c621d4135b2eaf772826c1c47747b03e685b07bd535466757dcad7017ba9c0d5b2ba397454df837de0d374260f2d864affa9ec07df97477214051279c72bea65f91cca29c26bfd32489212f4ebe1165bb6533d99cae1a0d8fd995e0c52d1fb3277df938620dbf6cc0f2fcb60d3114d2db32b833a7932ea49ef5d14d249c236ea8f3733)))
(br 175
(br 56
(pk 7 20 0x62570ae5db78674607b49f37b764f98ca0dea01879c345bcda45da7e5db089edae5b2abdd06171576e3469575fa3c7e3914eee195fcb8334a834dd461f0bfbbf3b5cc64a39311a707c2eb79bb20c8c49532b84e55c7297c5703ed334995ed69c6f35d5c4c670c49ba6de1dc47fca6a4977f4e191a44c73b4a6fa93784195b0d386577831b3311a07c1)
(pk 9 31 0x1561ae65d376c46e1729be5b1ec4dad326df27d6d1f1d43b8377515f4c7b196f2eed34d6ea732e3db4cd68e23e7b7a6b5a66b6ceca3df5aaf9accc4b8daada88fb79ab8608d4071b498d7733a92faef6bbad64e5a94d2b468f6974a170975a666770537358132deea62327566ec666b0b78441f6656cfda6a3f20cd2cc6eb27607a7c3a6fbc9aa6ed9b4dcaa3bf2b51f6ea6f95be4469b867c249416bb666b6995b7e4e5685529ab33836d660e1f1be63bd4aeb65a73489def06eb95692112245bf20fde4d24aed9255f131cad4d60f07e6b046aaa559fc4fb319dabeb3d3f5b2be6be5465597155ec9ba5d1c4d6a5b4189cf77e271a49678cb85ef6b8937e573d8f7ad89e9a98199b964b8c7e0c83272ae19a3c6ad946098fe083528660986965ab524b5a61b0e937232499cc49bbd9eb2e5de276ae313ae2c57d49c91c93ae1a74dd770c929648c2f7c235b2e36bfa854a8e77208d7bd77a5c9db786a941f8d0b91cf69ddee4fe09cf2e720f0d3964693120aec31bf0c79c5db2c6836dcec8bcd01fb48d3c107e345b2702635bda9699d3d18366e73cd8fdd))
(br 189
(br 98
(pk 8 24 0x46416bbed5e7b34ddc59f7d3b9e4b20f0cc5513b6f439563356cee19fb08876ec078ea351f8b64611b5f84fb7f04705f63a7db48ce61d6468b60dd71735c6f1cfa919a74c2ef7cd5aec99a8c3f2a9f6d57183a4e34596f69ba70be838f9770c9ccb81f1f2d3ade65d99d42f84577419120bee4ae41988348c278a47ebc3211c580d8fbd84971f778de0d5dcf8347443cbcdc65dde672486c944bf2e5da7cdef99aef582af2edea677cdefddecb23924aaecacaf234cb79595f835ec5de8f36bade6f7c36f9aff4cced5c4a251a2e2b886e0ee7dcfb4cd)
(pk 9 29 0x1b37f47c94e4b24e9bdecd6f7dba97519b84225ee69b3f24733dde37ad8f1e4c462b886ebf1ed6e4eb5dd842bdde673cb7d7c14a6bd84370c9d855f34a0b5fd40fafc365b3ed7534a3e6a37a51a3ec6b7caf7cce504bbd7cad1a1dc574e9fc1e258ab5a4ebedd39a93b455fcdc42f9379a96fac6f558de2c8d1beacdf25dc8772392f0a2312fe4f296235596da8ce1b570a5ed7e5f91f7bdee130ee9ab6bbb33ad6983e14b5c797795beaf7a6e496b88cbf6fbc1c3bae32a86cceb28ad8f459fdae596f3542b666b69939e42c83c25d693bf20dfd9baad865bc6fb28468e8507caf938aad6d35f837af3e4ddea19a4a14bbeac272db7cbbd375728dea6b5de169255a852eaaa2bcb81f0792e37d6cd7d31be92b2d9e0d03dea498f8ab079d90fcd34f663ac5b0de7cad708954baabcd22309a0eac4e4ec9213ecc271dc33852ae8d072ca51bd56fb620924d2134dd2dd6320d0c84d2e5956bb685414d9f366117b075565bbf01e8e16cccfbd99644eda8ddd5bacd9fa532ae31a44f3735c66ab973d956d9b5c26f50ee8f9656a49d31ab5f953))
(br 182
(pk 9 30 0xf8eadae07a7eeb239bc5b26a25d664dbc4e37aab5c44cfee9a6c63daaf66558f4ad9123decccc8b2e472eaeb099bfc9767c536f8b61f1f1dd1b16dd60785c9d8aaded42da5aca5d4262dfa5f6d88caa862df593f553db666f6b08f34078bb670a1cd93308f4d6c55c534f912e8c26ed91cf619b79c9360a6b2defeeaf985c62112c9ef19375132ddefb79a41dd5ce4e6c84426ebf2794eee8f3748ed757e5c8c613956ce4dea3d9882194fd71a5ddb3da9a8c3e366f63637607d74a4e6c9bb03cc7ca72cb80fda70d5cada7abb8c9d9e67e24cd39af63df3d94e38ab7bd984beba308cec9773429c72d957e45493b6f1b3bbebe216eb663bf968a6f7c324ec6f29a4db342bb6c714fcb7cc72cb664e2e989a67e1e65df6388c2a39a0794627d9b5d5f1d2e9142d3cadd464cd7dd2dc8ce4aa1dd6c576f8b2d4823a0caef392eba7df16e46de4fc6cf7f1c3316ee9bd3b25cb26b0a2db180f5d4fc1f13bc94deca36b9fd5fd9f4e14d5f330e8e1331ab8c22eb276f4975156507de96aed89d8d9ecab0b5549abb2e35da71a86c4efec8e330798c07b69c4b6be4af8bb1b03caeed9348cf62dc7b78461b0b20ff226386be721a5927ad)
(pk 8 24 0x2ca0d4ecd49212d879b93f6b16d37ab2aee326f0a30e1a13079652654edbc2716d13e41a0789db7fbe37967ac8503f5cafb0e4357dbdd6419a2df64c44d7f48c520fcc69c58317f35a4fb0983c5b4d5715e24cc56e644d37a7d060789c8b1e13af48bdf590335e48ab89e6e45067baf36506bf0c89c5c5b3781faf0f306593269bd5eb6d74289307a6f2e7be494dc74821a2ee6aef139aae326c29d72e194dcdfea8b177b5429ef1d10f372d93f01e8f33306dbc9f2305a2df0e4c16b85f6df13b378d4deb6231dc0b784c1d1618a1cdf2e0d2bc32b68a2d89a44236f1245caa4de38c43df93d68325ba7e23312675c57cc44c6f55429563a258874637ac9d9170b2236ba0add7904a68a834585daeae4fda43fb484c1e7acdfa7))))))
(br 172
(br 119
(pk 9 30 0x7bf4c5596ed86be327d9d6e6ed3f56a643baca85238cc4b51f5589c3a190753d3f6a4978574e294caca1dc6774978a4fb583e1e9d209cdef075943426ced7187727646f8c1f56fbc8b2e75a5c74d493f350e09fdf1f3ada97a87713a0c1f16ad9fca64ba68cdea1ad487729df847eb7bca7099a5f435653389d34b74f07d3f0ee37c7c993d7e34fdaceb9f26df9fd0a936cdadd6850e8a8cd56475d01d286f50d3a4a697007270acb895bc02265d8ab6b498546ad85b970ca299061a317d7098d6d2d156b61f2cf76d7508e3e75b66ce378c53b09d8d63aa90136d9d25d45b29fa85f3d0bbc1a3e8555ae875b3231570fb8b77e7b94c332a4d385215ac17e3e0774fde69cfc34d34b988e4a8f45bbf2ac3f363c49aac1f0129d5a8a1d27dbebe5d075b3579c27ad48084e348e7d1683e957e2a9911)
(br 98
(br 134
(pk 7 27 0xe34c99bf94e59f239f6854f74e2ba7cf5e7ad5f0f5d6e547c0cc28a3d41ba73491c46ec9abe7202134caf2535943a8f93e7e378ee75cb87e4ba4c66429f647e6ab5ba84dca3ee28be60ed4dd875565699bdc136f1bd3dd3926971972e044d24d6e7e3ceb99)
(br 190
(pk 8 24 0x2381cd2d31acdef70e8ee0bfae438357ed351b91283637349267182d18eea189e914341403ab92e43a29ef80ebb929bfaceb1af73957e8c73c79d2c6eb747d6f322a248ad22ed0e2ec873112f9a496b382d050082ff58c68c53255dda19d746341693d6e6a2dd52f205069899c6ff7fa738c48775a3c3405fb5dcb6e545379aaddee6b0175d5eef277aba3c14621a33c572bdcbbeb66f0158dc955f96b734dacda73d3523e34ddee543d486e4a852efe9adcd7ac47ddf4993bd7743c96b7f508b2fd66999929ad1996570dd757c47e9875eed75199c0497dc2fb7252479bc6f9725cde52f71abde97438dfa60b54c6fb708edf486e7de507487a317694e7af92f7ed79f)
(pk 8 26 0x3b6dbd0635faa7c6f1118b2ca37493ff70f40edd44bca27bba3eaa5e5a2bfde346ea7a272302294ae0d7490696afd1f1686feb27e4ef74b95d9c970c7d7840b7afc841a5a8f8955c3474935327d7e8a1e88d7c3787e9546765c29eb7982d70a0c68e14b549c34d913c6457fbd32fad36a47b9e669cef265b291e621d9d877832466b898945f1ac61def6f499d6aff2758631e4ab29bc332e479184d43a17ccee5d65531a91d164b4eebf75a3d32a8c436b926237bcc2f90e539f03b3e992b93d5f5f14c468a6b0b435ef0749c2f926bf115b)))
(pk 9 31 0x14a5dc32e19eb0fd9d832d6011a29fcbd42b77269286452994fa1fdde2d0963e0ddb067de75875f59c8f878140506809bcaece5b1bd2acbb319c55d641def5dd06550074f667acde708c2d2dbde971dc552952e931d6ce69fbd24f30a79af9f4ab9741df86f673ec691d328745454a155f5f8140e3e91afc660f046b62a6b7bc44fa07845c24772b4c0a677db5c49af8aa5d7e639f016bdeb66f3916fea2e69245b3798df48eeb07a143a56ccc9abf2398c629fa15f4670f24c977a53f1987724c976a9f0ca67c91eeb2b875f6994fb38de2a199bcce060c2213d33e47a03829343e15d9c9cf4bad32195de7580a7e330c8de22168041e1dd77649ad89335af9f6859f1c2049cf7b852e07aad0aaf80e3a350f8152d695602857d0d0ee03bc83a994555ecc1f08d56ad2adb3a866ecd356aacfbd98ec78b65523c01235fbe37be0f4c9c2bed9a5d6c355a5587c3ba140a57ccc4e474a22367a6114b9ab071297fa6697d23bc80cf89556557a4ae0f93e15ab07d655b19a65b32598df48e0f04f376e58f47c8385a03918cc0f57c542b56f20dd99e5ebf4324b6b3d4fab69353)))
(br 156
(pk 9 28 0x12a6ed99a6eb18abe2a5533add7e0cac714da837b307e68644ebbc18d70975283f963d1c374c52ed332d4cad2a5d5a7279978e050b706315dc436ea974b5b32ebd9753499c530cfba37806ef64baf0e76557ba80f07d8dd38d96d98f6ee03281878435d4ecb49d6cbe8e038a7672ef6370d814cee79de149bcd3d986cd6ab7b0f4a6053d80886e2799dc8bbd931c09ca53ec9d155fb9c5b59428fb1dd9cbab1cad3d2acbbf60a06eee987a055307f27363ccb1a4e17283c0a3d07c4af6315de6a6e37e39759c5f3dc049702dd6b88cce02a5a4481ff44d1c99897749bee2efe85ab66942821bb3afcdf1397801ab0519be61b28f805be078055b961ce360bf56506e1423d980ace4d6b0149c9a2a6f89c9c694d27f6bb4dbc6a8e03cf79a994d24a8537d7e272f459f325658145bbbb429ada6475f975459fc4fd6a30cba46f8bcfe8b1aeea650eb66d70b5ef2ea7b299568f4b8148e0f86c3a6b69b757d2ea765ecab1193cdb7745dc36de1de5d1acde46891ed1e9d11c4bd77f352ba65b79eebe3d8046f5da26ef2b44b2f3df08b68f4b84f754c8f0fcde0fb1dd68b1a017d2d89cab2fd9a511)
(br 164
(pk 9 30 0x7495ebfcb352be7cfe658d55221ee7e5ae369ad8a8ab044c5464974a7eee354bf90372c5516b41af0e09f2d3fba8b611eb0bb88ba57513f7ea609be89cd22d26ff31cbf4de9f63127ef26e5305074639f0208f39ec111261a6b4bc58625235dba28defe24c8e74e5f350de93eb3ae7c3ad9957777ccd4adc49c5138abacb4e7f4fd78aac623810de1a06f5316e9c5237d7a8dce311553b75861d2d0f5bbde9fba71e86a4c8bd0c450a578e8e58cd9b526b43e2a78a62a0a134a13d6e8ab69c631a5ad306991c54fc0af549d795f3bc5bbf42be61d6ccd60c0b27bcebe6531988cc75d4a7a29a9b743c872d395f97c59311e977634a27aafddef3cb7cab7b957e6e85df1756f1894689409ef2a9f110969e8b5de1a033722d240d117f04a9f315b96def6f0458cfe490156a17ac5d89afcd2832f)
(br 153
(pk 1 0 0x1)
(br 159
(pk 5 13 0x126af499798cf707fd7587454522741a2db3)
(br 168
(pk 9 26 0xe731b9446537bebf1e9c868c69d4f0c434974d3909d794cdf31a4c114dcb0c4c76e1b04414d49a04873f99644bc82febb1c437be579e5ae7f6394cd61d5b699ed7713089240a7be5d9258cb2dfcf97e5b5d7ab9c2e9125abc05ae726927b527f0796e72dd5589e62e722538c364eb1d967f350d4d01534fff6f7cc61321d28e924d5eeb8f849d7a6c51755d05f70ddcab531e88d7e028d14ea91d31f2ee1a5302f93d807639e4686c1f2ed7914147a94f7c944c6f0d0e56c3694f20a8fafc5a1e9286afd8caf029d6bbc6954466b07d9c177ce0a17c7a6b22a98d2f7face4bbdbc53cb2ef29aff94925d37b9d9c5d8f4de9453791a0d0fcd214943d9abbc26216684ebea256ff253af2486fced9c318f9342e03370cee72c56b7b18c64a85338d1bcce07175cb94c63d558223d47cc7eeaa1bcf597db12f868f5a65370925be33b848fd7eccf2e17c65d70d5ab5ee3791bb6039ee7a64e7e19ecd6c55cd31df84b1ccd2986d79e4f4df01c92bf31b52f8f)
(pk 9 33 0x5f371a70eef7cd617956b649352a8c5372b5bcd603be6f7c371e0d8b65fcf39e6b271a67c2f6709c74f25b638ab9e2733975698677e3b6cc4d703cbc08270dbcb2cfe551abaaf3596c1e8c7c9750be9a9c6219a5149e0b3756e6b6cebc832c83f02b604eeb78677e07b527976d9a0c1ddaccb1b76d7ef78df4737fd8deba9ea1f97836624d0becf671511c03f9cce022faf0fda4021f86c670dd6a6bec62c63188603e6b662be4eb179ac55063586c867a34f3ee0c69adeb2b3c621b06ada7e1dc5b2abf70bdda7cf035372f259ace9098d2043a230dfe7adb5dceba4f1f1f2ac0f01c4ebf3d85ecee7b9004622a55074d7ec3f4593de4fe3d3192629ecce90bf1f05088e785b1e9cb56ee18f275561118b1d164723f5cd9ac87e44808d0f5a55f1f34dc9ecfe9f4a97))))))))))
(br 134
(br 151
(pk 9 34 0x6dd5a1f80566f527487391ca4c03455e69318175141f66684decab90e3304b1c2c2a9b6712c3cf7312ec28a2567c0234990b95cb7ae0baac7a8790e74929a4c6984621bff0979b2d814c29a313484caa5886a1547663b2b77e0107fffc302eb67655cd21686818d78561bfea202d9afcb7b467075b4132f4aada6118cfdee5b69b10c469f0e5eecaa676627ee73a154a61b3a8572abb025b48ef75694db3850d4f07c4d2aab11b5d44d26bcca1437c804ec94a0c729e51697a90ed76d4f86ae8c5bc43c086a772750a0652beb83bd904cc47fccb03776977d443c6a1c57f735c05aa8518b49b6ac35811705a2ea342c15d4ca4da020b04a6de94f96c68c43e7dd11d775e96a82d8e3d08c2eb603a7ea2438c70cd70c5356d0ad0c9d8321e6b64d0a9f3482d8606bf1767c9405d900b4a5d861715f21ac0a7c0bd79936b96a0a49429ba6f5b8eb5b94c3c878be07cf4c60effcba629e04ee8a53a6a6b5105b5c18dfe6291df65faadc038e2987f688687852b35781ff585bec6793a13a29da87b5ffe3d318b3274c4683be04bb6902d0f1f)
(br 163
(pk 9 36 0x1dba26b6bb43f25156bac26bd6867943bde5fcd87524bd28532794a4f72954a212d0de88c8736d682d02caf596e0b5d411a99754f5b0276ec76752e43afdd7f4f30a210f879eb149b6c96a2d2e134d51299625bb0e850a74e0b4892ed7fceb4f166af4dfa5d6e9d65b4d07f540fc047e87be696038cc64eb194cb33c892c4b30be5dff9753df0900948ef8f5a189b1c8708c09bd225a19549235c09ac67adcd7855e8d7d910787846feecaa7a743230dd12b1c16912aa16b42375d4da870e8ba125d01de48c0649eb0ebe15d5b05cd9365b82c53da44b2775ef24bd26d2316849da0b43d6e1da234438b743c205f92a6d21ed9e5f4d7ee359745a515b0f8231aa37e16fb5f5ffba0ad42927b2d7eb01d6509b266df4841f6a30dd2eaeabd2b66d7767dfbb1a5d0fbb61d5fbdc57942b321eeab516e235b251c24611d687fd223f1a511308edc1387956eb5429e65c925d56b6a45ff256aacf4707ddb1adf95bee21ce988b69b671443aad21c9ed0efc47da75899efba97530e56a51acc4db745bfad56f)
(br 145
(pk 6 26 0xb4e7ae64a69ddd93aeb40bce96f44de1334868ad0bda8557c2912c2e3e0af5c0c43aa9324f177fc8f9ca65364b416130b93fe99d310b732ff80cd64f5b9bfdd22c3)
(br 90
(pk 7 23 0x638af360d5b5d61927ad5f3930d36d425ab69b64ca69ddd957daa9e04c347edcc3fb16d089ebbe48515eb99dd0cbaf344ab6396d1f5d4d57cabffadc26d700e34eb09217dbc85932429a1affb5d0e1af593ab74eeaf9094e97686694cb5c0c1dc4f2badb5c169921394b89feed0ceba20913fc94cd6fc5717)
(br 154
(pk 5 18 0x1f49eaf9bc6a522b6cc8ea2053f7fd7ece93cde675721c7fca45d1685)
(br 158
(pk 5 17 0x5583ed519a8a0cde6aa2ad2980e4b5a1a4532d505a7ecb2377bad99d5f)
(br 166
(br 159
(pk 4 11 0x6a69639adf4cef24aaf8ac1685)
(br 177
(pk 5 13 0xb702d77fc1d7a40b552c4eebb510f1614ab8b77ece96fd91ad7cce85)
(pk 9 28 0x3ec7c9d23e6a1d71f1f816873cac41b277c4ee59bc69c81311ac508588d16dcee567d3d23bea6f723b6d84a34a443e744ef4e74eeb6ab2ce48453ff12cd02c862c1afaafae5bb5e44352a89da9b264202d4eaee8134421048b5455acea2c9e225a45d09eb74e97f27929dbc6a2972353108fd272fb87e3fc9e4dd94b12d933bec6529c0919d795de6d7458d07e0b52cb2f5949cbd39c87647ee9e3e8b154a53c16bb2e55735cac359a74bfe720bfa107e52b9cb87d211989cab7f72b5e0e2355b7ad896912766ecd6a29f956120b29dee1f0aa52196a7e6b37adcb7b2a16595c62f74714795c2ed88e46bd159252e2913c241b3f10b5812e4ad6af706ab834c59d34fbc20eed8d299e1cd6f2f796c29f765a895c62ce0ebc946e9a83f5f3e35eab4566f24bd2972ea2f562f76ab56ad8d5543a35af53b1afac09f78a75f2dd1c387afd133b559d12d96677cc94d64712ca6bbdf3049de6674bbdc9d886dc1ad7e4ece741fab57a56396a78f9eb92f4e748bbead2259add905ea84b6bff02fec7c311f35b2a8fc49d707f962aa53a44aba553b0b5c2daa7ab4974772b57aba523bedd8981)))
(pk 8 22 0x2370b1deebf05bddab4840ad85d59d5102262bcef07fae2b8f96f362dcc9f6c3883bb3f0e55b18b1d3c566f3df3abf6bb933a6f09b58ce12ab926e8c416ad515f813f4566b4d8d08b8ffd962ad1590c2814ab8fccec72c5ff4ef0d7d4d9ad0a42b7ec8b6ab2eeb94e1304cace1997a4929776deefab76a0356e121d228794ef57fc262b35a6537bde975b99df6d74de58266f14a1532910b55aa2ff9a5d921c16d7352650f9))))))))
(br 113
(br 151
(pk 7 20 0x7666c46bd022eba61ac0b4cde69abbf937eec6769e39f5eedef0a1760462fb86da159a014f047e90ae9828558625ce84df52ee42a3ffb81c2a036d36b7d11bc032b7e708e7b27f7c6d77bb4b94eb8d4c089f86312bbeb6857dc2633d13deeed6c3eb5b38ecf2ad94c524a29930fdd309d4f2513f4c4c7d6b0b006cf9d0d3a893a131e90e69252b1f)
(pk 9 31 0x4c345bcb6fe2ecc42e1f8bab5aac09cabf9928fbb25158ced731dbf3a149096c3f1cd1a1556b10a7ed166d3b0d196c037f658ac098725e73f675566b4ee69a742e85c315668ce804984538ece5b1078e2fb47f570c907336e25131db35c4cde4ac311a8f69ac328f8a4ae3fccb3b5f1fc842e9dd0f274073951a2c320b57ca825d337824aebf22d6c5213b7518aa797712cc8ac9fa1875132d54885d16831be8b3a2bda2a698c9334663a25350e264062e3a33ddd115338128c3ca764c7f18adc078629a528a6fda174c9fabff42a033495e3e5dd80c3a956ad9d15fd35189a5c24810ca657e1dc06da8319ca4bf725123429582856159acb69a4959405fbda0301dc2109276df88d0a37d192856540a9582ab8d09798bb2903b45dab85c32030ab434f196df3532ce89e26e50de78b6a39b1bc37b439b03198b697570cb4c02a669849a69d1ae017f03674926f7aaac32d0c3a93c87a31bf68a2043a9fcaecec58ac72e980f9e419a516bba1e310c93c94aeb77d31bdd828c75bbf11))
(br 176
(br 153
(pk 8 22 0xbbae5f963064b325d5733933b4d79a08e742bdda208b5e2cbb5f3acebd757d169b36350f86203c30214b1dfe00bd70ffe74e2baaa788328dd060604d2310c93c876f07ed0caa9136111296293974e9de43b1d35ff3fdeaaff3c76409779e33eb802cf44871b0cd174a62e7c2beb97a5d1f99cb6c3611f93db5543d1138735def039ef972ed94a2cea45d7c490376c470f8cc08a78e6dc305)
(br 144
(pk 7 25 0x14ed1fc7d5f4f1eb2ca375baef4bb498cbb0615c15a8ae7a8fcc7ff2efcda1467723124c2e0126ed00c194dff3193a3d255118b2cd27fc555c2b364db58f23e73cf005029b834292672637f32c4a67154d05dbfd8062c7d8b9a4d4ff2789fd632155dc34f747a5b4d8ac934782ce42ecbd719c69bad32d934c5cf9f)
(pk 9 34 0x3d44ad56e2527e01d5c0814c3977a4cba2e2e399da2b2ee16e798e5701da93f030cc1804d4039d291ae6a52f5ff8af34577297533bac66ab3ada975acb8e6ce5555eb4e145102bf354c3ee63af40af724d7effa680cce2b698d55f1b8dbcae49f91e4dba03ca054f2e877dea1f9cf285f09fca4e8ac679cb9e036e691740f7a7f1e90e8b6b80e3e33b2570a3ee50a6e583254d1161dd15c3ef7019e97bcd954b7014f0662cced3afa0d364af524dee9147dd6632fd6cce5dbd2dcecc2b591f2b19d3456ba0531b94f2debe6acb3fa89a45d276bf0b9fd06a2afaada6b720da829adee0d95b23c0c5359a6c0700b3926ae75f3c8739f160112dfd1fd72eebf9f13dd69f192e809299d7a33adb9e0315a6dee972f56d99643126ae01bbe4ffacba871cfbb44a202036a02d26675132c0eb8057196efcba114d99d56d373ebe35874055eeb074153c4b959a92e9698dccc88b571df5dcdb617cb7033fa6134ca443008282ed27243e1950a51f1d86be6213ef5757e2dd3d759c8f2197eb6d3600a7bee0c91e78f55f65a890e7f45b5d86032ea3c59cd419a606b3d36677babeae33b0ce422496d4db4864d39f6f)))
(br 106
(br 218
(br 98
(pk 8 26 0x514d1a96e84621333d967d1f393fa0c3fd3f46293933adcfe42790cb94a6e7b4c8f651fc47b2c7ce7a8d0fb44386368d5beb8870c8885cbf1acfb0d56e1fa350b5ef8f385f664e5099ae438d0896a4acb21f68ab45cf4b9ae526f3fe1a9b09966db46fa2ce6a651f574d57b2c876d2246a3e87a2cde4e84c62358f35d5c2e8310e4a87bebfe17420d212c5d6577f390cb0fec3d1899cffdc6726f3fb5df6b714db5095c43e19cb1e4d1719c4cdb1f04cdff506114c8be0cf0d35da6312cd76f24a8fbd5ff0bbea1419ae1afafe3fc796f8679724d8b0c88665262fedc964fc093a1b28b2ca5bed8f96fea47c62a327d2bd668f36ff64ff0c17dacb747db526194c98de3c69cd37912bbbc83fa324c26e41d0147c44c3574f)
(br 89
(pk 8 22 0xbfd76d5764c97d962db9f0227613b02a777c538f0055e1e131ad1f32044de61611098fe851f21c2e29a795ca8fe158f6f23db5a738c6a2f89d82565eb23e1a4ea7705ae4d5329f659095fe85434849ec6e27c7c7a6769a6141b4308e384a429b27a0deea66f32e3e134985467fa0b2b9c9d694432e39f7965156a27804688c3f56790e578fd6934498871d3255d70c9aeaeff93cdafb6c08de67fa35c7c49c191f09bfc6b5f88884544f111895c931a560b937466a4bee17dc3)
(br 116
(pk 8 21 0x34d167cd792671baee0b468e9449ef37f3a836bf6971d18a9cab2f2b7bc8ba9551887293fc43ee0b2de6462fb3e72bcb3b0d29aac9a55067fa65469f9f6bd3c4f190a8867c03464f3c8d10c19fcf40dfa3f959b3de4c951ca7a69bc623f8d09e063e05a8d1889d65da8df4a6fb515ba655c977d6d397fc1dd3d32013faba7e3c0b9fd65e50c8f536575193c06473ef9c3)
(pk 9 27 0x31c0ae30c80caec30b9260ac7a1279c8a844f7e510e1864130dfa313949f650aab810aa3e640efc2c9a2ce19921c74992b8e4a8844c1f8dcb00ffcf563bfc4f152db0d95df2ba8a1e45c7dd390eeb658a4bbfb2e37b95c34aa47957da1e8b618b8972b91c0a65ad6875aec0b6d1b5c4cf593f017b9aed22e3e26a0e9e0111267e98e8bc995cebfb1b547c2f708bfc7d1b081729dc666b1e519ef321739f1601ad251c95094ba812763eef86c204ad573ed3c32aa7a82e34540c61dee49bea3d9ccecaa2a8f19aefa8dcf2b845f4af38fa988fa99d6426735fa797203378ae540b21d3347ae3913f9404aa8b378068caf87560436efb4782c67b2ca29fa58c6f2e132ea0b47955ddf4b79dc4a52d72755432314ca8df1bcaee7c02fe1a80c789e54ad498a6ae210995c9fd66590cf9efc32b6ef93e0299a39b))))
(br 225
(br 163
(pk 9 24 0x277ff886d0c5d8dff9ffa33fcc65b6d57e43bdd324f23d5a544f551ae38bb4632a2fa254226b68d0307d8ebb10d5e677b93c0625425d6b3df1df63a1c6cb277fe43864e9e1efa058c40798110dfa6442daa321c498ca694887bbe96352fe6644cbc9dd0b2fc0a38cad472eb1bd21b806cf0aa9b4300d126d7784029406849e64cba9ec765a455e6321c67b195ff010308bf97982b2f35d80a41c6c652c7b215278d90ac05ff4fc364c6cb24cc4a2eb686878cf2309ad36b3d1e01e11a8d92fc0c03cdc22a4983e9441d9cda6bfb1a27f77e9b44bed6376864b5133aec4b02f70d90d85269af7df6637b8a86ce58d4f49e19ff44c4bcd3df51e679dedc2dcacb15d31be61d0142d0d46ffa1e215184c549b02bbb1ca6637d80c9b7e168f03508a98d8e8718712627f4034d01f70adcafaf9aee8f5791cbaaea7799006eafcaa61c0733d1d7)
(pk 9 31 0x4a7af5a79627f74e17c563db719ebb977c321d065b9888fbfca4d47f423fd96067fe8c25db8a5ea0348c3c553614ee6f09a1e4b47df4341a3264bb72501ed2cd22c3122d4c41b77c5b74661c3c5bed098a50f7365559d643eca9e0401b296e9e7f0bec71117ec34f659a91fa31592885fd8eff84c3405d1af49727a8d9696396b00ffc968acffd6d0c87512a630363e13658a80cfe931267bcc68a5ff3952fd6671268535e63e0df78850706fa768568ef736bea3ef76f10e328ebfb28e385f6a03e4aba4e962bb8af68a5f319e5982c7aaf7f318084be5602542cca888366c1b4601a8c2215dfa1ee5515d5dd8f06011278ca1119ee447f69fc476aab5df05ffb7bcc364047a8315319c9669b13d709684fed0db46621866b6c7277cda5263488070d7712a4c6243a8cff19049cba8c9e9fa590c28ecec52a2259cb5a4e98f3bdec2a37127aea29dc515fa8d2d6d9b0b871fc2ad4969b0bb2314eedabaa20458ddf36add46e0b1f8ff222b0564388ef5acab5d594936987e86135fd990ff8a5ac9dedc6793a3d099fe3e2a9ffecfb0f1fc0cfab7cb36b57b9565427b5813fe872e92c18e1e889f863f988d65e81e6461cfe9b61a0c62cb01338f))
(br 197
(pk 9 35 0x3ecad1bbeb16252f762768852de47cad7723ff429ffe397189a718efa3e1b2a2ba3f3cdc614e376863be472718982d6b74e47dbc4b17d710f3c2514e3bfc0243067dfb90e0047faf1607f8ee768c4222a3760d4b37af48613fee37b84316547fce343cc770e3fdadd915b16ecaee4e8cf1543dd3fda7817dab70d31d3a87a2c622afe0abadeeca6d300f31a37777d45f408d668ef85c6fda56fd9f7ff3fc0c45a7b18056ee53fdf42a2f8622dd3bfdd66a31148a9621973e8c020ab2c44f79f28a71d77d46ba4afb322ea1f8997654dbb0434cb7643877ad18e05a8bd21cd71f099cfd3ec3c6ee891f3307e8f84c6273ff177d3c3f4ca1f742a2a8d0bfd86ec08d655a6537fd0ff71f63ec60a8ef860d31e648743dcafa6f7fcbaa8ae8c4c6137f8f1ae54d742630fc96fb0b8524b47c32164cc18c42b7dbf856de6bf4e4c99ebb837e883d713109ffb247ffe19e65ef1628cc9bd9319effbe8adc932ad19d553cb7c3029da943f4190e5d85665ae5be5ba71d84cf1885d8625037d3ebf854e40647ca4621761be9fc8dcdade6df25d137bc79324cbf933c20ce4f9e93)
(br 159
(pk 6 20 0x438ac1607535d88cfe7c3807d71286e1cac87bd10f3629e3bd77c72dbf005fd752b6897e539596a50cffcf519527d3cad1d5d)
(br 190
(pk 9 30 0x1fe9e8f65eb2a85f511ff6e11b6899b42dc765802e60c7a5190f02848f90a8ef4e780769fe17d223d65df98e137fc9d06d1aec8b7fd6ebf3128dff43d7eb70321c27edfb22c045cc6397da4c1480abd3f41b1b93a9e131e97643a8b2c62030bc78728f84c3a1a9b5eab5d951b2facbb0bb435113c264b5971e8b21ca80f8f4854409fe47ee9bc8718976cb518882c4d847ebb2de2d0f51aee4a51909b62c1dbf1a764868dca37f9d93be5b90949469e51843dfa14ee51bfca3da5b899ac2d1e5198cf90f28d7e1307d451f5d188f408d62eb77dab8598989f1343f4029f23e549fa377293e871ffff27c4c55fb210340fd03f04fad5658a45367faedff7d4838c77c43d1bdb84467a3cda2e8328ca4aed44989d1763f1480b1c064bb4c62a01a1f1ed3003eb8fab8447f8777582c2fbfe43466d00a104c2d367f8efa3e7c5db9d7)
(pk 9 27 0x1bf214fdb82c4374eb8f91c871a06819278dcd79f96e37a15df3a5d69e3de468fcb804df1e27d0bddbdf37f914c47c68081b3640046ade7c064993d16f7b4c8de6cf79ef81a6fdc7bcfb2cc4fa2e01ab96e3feeb45a6c0ab90a3e14d0a789f77c4f49becb70d21d1e5d53647c7f5c21bf2ec42eb2ea03de88da193c0deb0881846d66386a1c4b365ef92dfdd1f3e54bd2b5a8683508c516214f5df5d833fed72e94afc62173364e0e421afe4b85c04066305aee39d50bed77bf0d900f1ba0c9ebbe315d19062fa179b3fa0c835735d260b8c93d1f130ae027f45955fa8abc3a9f97f060318ae9093df70d2badeee15fa88bbc30466ce905bfe4b7cc872cd3ebbe4fb0ca908aed70335e7180545068f9fc862c43bfc9f250a813f8d0083e1a9f1d381114f0075eeb458be19a3))))))
(br 190
(br 99
(pk 8 27 0x25dc6b28fcebffbddd92c7685f36e86630a5263be2fe3eae368d8f15f5700f65ea1f8af1f2bf7eb779212a15d5f4c21f84c0c3c0be3f157d9298b1af7536ad1519e879ae07f65d7a8a5c9d72257c84c48f4396e7aadc09262a8ddc7877b27acef00b585562154b48bfe1ea116ea378f2590957d7f6157d63d19e6b02312164cae01da498762c562fc8e575b8156a777661e18e57766df6a1e33ebed0d3c6b95fad7af23130df6b437abfe9b21e8c2dfae1ebbe9733b8ddff09804a4aad336124c576ec9615915122c7e2b8189e57a321f9e764d3eb11c55f71242c26d335f699cadbd0d3b6e96ec3887294205ddf00d1898508a4c51f3e3dfcabe674d95c8748fd)
(br 85
(pk 8 25 0x15afae9ac5659abb94b17a856610a7fe1315c5ce4847abfc57eb2c546e3bec70b9a607dacb1569cb55115ed68615ae8a95f57518d62bbfd1c6d7fd582a2202130b90cd95f51c5eb8ff3107fa18b154da1e4e91f7b8afac0a9e438949e69ddfb05d30fd15d96a267638cdaeab7ba7e0369a6c576a08daf689ee41bf63cbf22ca90ed301beb9427cf1477567a8b43049adae5191a3c236a5d2a7df70af3d5a2b0564380c12551edafa9b72df9759ca3319f)
(pk 9 29 0xf079fbf2b85c4f00723aba7ca80bc241abeeec116a72154213fdd8055daee1047ace45b74bf53815ee81c5ace51f73b2d15b752319c4ea791ed70215cb3957c85ef563ef843a9932b392b8932b94e2d57defb57e4f1a693fd0a1765b5d06a2e79cabe66c97fb48e2a9f7b84956570291d5f0302b8b5ae9f2103dd57cf76d4a704bdc3e7bb9e9f21d30564f055114f4c4cd735d5d3e2336df9ef472dc85d69f11d6abe2a6b888144f1187cbba6e794ef72e8109f297433dd9f6b9ae5deb6583ea4370185cf21db55f5157019d60fb6d5b1e8c230455dc2498560afb3ac0b3e708993ef76b72a94e1f217b91cf719cd82bbfe3129098cdeaf7bbe4f8f10a5968d3b13b2a137abdfc8ae0b958c422794f0a63e2ba7e3ca70afdcbb3627e37bf245e4a38f9542e42c75b853ea4a4be572dcac265efb91ca21f10dfed23e6d4385c66f723eae13e51b68c564f94bed22173d59302844a723bddf7ca0b5fe14aba3da897cda7fa89583add7284cd4870bb907a296d577b91ceb9b79084a67c6b442cb4ac45a105e37155b536268f0beb808cd83ead34d5afc561773d458dd30a7c66072e05a35eeaf9092e267bf9fa6b)))
(br 197
(br 85
(pk 8 25 0x1b0b799c1f00bada1cd9073f16d8df0f8f863b5d2f6b50df1fbbe4d8ee64c521dee9a6d672a0cdf864d936fe6b19289579e439ae2b0161a6cd7160de22836b84c968161bad164ea3ed0c870d2a3105b7d6baab5dde74e1c3b9bb25a7e9b7653b9aceb1d53c5b74627b19d68f9dbe7b953f019ff291fd3a6be39b68ca36a6d6b0a61e274350f278898dfe64c5681517d5d73d2da198f5f21cdd8cc2bbbb28e747f291898e3a8d5fe3fd3d4732277d70c8a50f2a9aaad5a1727b0d37f6087dd1b1f3e39f96d924d36af776cfbbf31866ba1ac327bfe039b10e5b6549b671f776b4fb5555841dac9ef76f8f)
(pk 9 25 0xeb08bdc3d4abf0a50b0ceded1af77ec15a1c702c5606350f86eeeb1f948f83e53bac3ab2c8ef723e0a932fe8855294c9fef77a5448f81b38ba9abd24efef365d08817fdae4a55d6c36d13c3e4ca4cbbb3857ec4f8f10bde6cad43805aed3309cafb3363b50ca6c46ad47d9d257a577df68b0ac7a888f2b321549b2d87e4ce9b63cc4995d73dae4fa32ea8fd23cf487511a9bb6eb7bdee47151991f23fb42bf7f27be6df6a30c898f32ebaa2fad7339f6ad3ad763e5dbf1197eeb11805ef45cb8271c67113774cfb33dc663b2f9fb44be069b008649ef2fa7dd7f0c0581376d0dae9dc325892c877bddf34c01cb9b5d1113def250480dae01cb3596f3603bc99d75f643b0ca8fa030d794debaadcf18ab58675a7a4c3389409db75e57f1f5591fb73e9fc46ffa6fdcad5d026b89f7a55443ffd43b0e3d46de23f1e4f63))
(br 204
(pk 9 30 0xd7d34b92466ad7d0142a07196a7e470095d4c86ebdd1f2acab1502d45d6c2565d6b3fe11c6e5d04aae428c3ae193fd1e02e1a7c892905654aba3c73ac9b5b6050ad4c1f0ac7cd68f4f14c536a8f5512f464bb5159ac8c7a66caec307d9e68b02bed7c0212812ce64627fa2c2e6bc7bac8900e1886879d96a783e088c8569bc78317536e14612ab3b1d32e25af88c32f7131db53119e970a38146634d325d5cd45b73f73cc6c757c346aa30fbb6495fbdc54244db4eac1f6185da18ccd67fa3d3e2a238d158184fdf91c22232b0d422f7028268caba64d87c331a35a2675ac02a500c1aee9b14a885d81d7108d47c3fa54f89dd12b5dcf0458f32ffbed161347c06550c86d7fde13cf2bb6393c472e3a50e25a2f884c4c679cb7fe7c36fd0675fd61abe7f01c93108892a3e5fab9ef8f05702b76866b25f0e869547df649a3c0702204937fcd2c701d1f3ec303046afbee9a891fe784895ae9f27a3e2308afdf4e921ba7a4115699d57f72547b753dc65aba8cbbff2bad328f0def9b6f)
(pk 8 27 0x55b3926dd46bbbfe192575af4e4aec308bdd2e7d7de9847da73d9c2297ba2a95a5581da474b84586495e9c95da78e47c8f9870cb0e5fc89e8f8324f05add3ba5c94095d75e4a8cb0208fd9b2beffa1c4f498a3baad0b4060b52e54e7a39eece1a72fc8066dff0aa3cc212aa32a92bada62b5dbd00957ecf88fb9077962293fb2cd2557bc06048d249ffba3999454ae83619291f157dde4e5b43b45362edf50e9f8f1db5df682c073484467c7479c9fdee3395519472e2cd5cf733cd865a673d336690be0b2392606049b51d294672bd7b84d37a60893f7e572b0aa6d57e47bf910cd825a61a2b515d1253657af9cfdd7)))))))))))))),
(br 60
(br 97
(pk 9 25 0x245340b5453fd7e1c1ad54d57a78b23a8ab0477ce1c8f20f3bf0f0a23e1e9d81d7f27a79853a4565a93e1ce1c3aadf8c24200dff1e6279a147f8270e2bc880bddaac79bf0e43166a9ef1fc443dc58f32cfd2bd0470f164bb1e6af0d418529a79c6458e2b9524250dc0c53cfc448512f0a6aaac790a77f6829a9d649217c3b7a82fed118f63abf0e0efd1edf0eba4f33874593efc00afd65c4238f41392a5b5d9693df874b93cd6c7bd2e17c46e730ecb2ae2b97faaa1b9e361844fe8541032fdc817c79a10dd812c87542b54911367b3b4034f325cb683093cc04563c738ba21545e6e2faa1b8229e66af185ee7fdc41a032a85f578fd16d4bb31e3f0eb7ce13baa1dbddc617396edc3d0180a2dce5daebdd093c1121e9407047cc0efc4bfe1cc71798760327b9d8f39a279cf04a27e1c46b6ff85bfc393dc487546843d48b72e2798be2cc184fc3df9937bda6dd65b3e0b9746d5e2acebb201d51493cc6923c685d45ee5b0a8892f5e7dd5cb39cdb1ee439690440cae0dfc3c887a1bacb4da6d03ea4d277dbc516016d48e18ffea8f586748a4e435c40ef557fdb279e3cc72c345abc04a6ba2af74d23a86e3d4337)
(br 103
(pk 8 31 0x646e7f3beb3c858f3249ede0f443ab52588a5ea4101a1e02298c614184830fd16d5c00e3185f4aee741845c04525483a9e60a372377d6767e2a543739174184aa878a4b6da98f27aa1b88b60baaa391ea62090f147be80d8f305e69a422baa4185e313648308ecab3e05cae9fc113cf686b9d0f1ab6e50de3c0cdb860bfd08ca174f2747f0ee3cc5bcfccf3693fe313d4375b69ffb1aaaa63cd4d1e27e5544842d67452e30d0dd4e65bb20d0314f327b278ffb44e2db76e3f87)
(br 101
(pk 7 23 0x1c62d056eda54abcd225d50dc4f3f7fbb3df50c842a5873989e6f874fc4626c9549d9c386c0f86df429e753cdb485f876765922dcdaae54184c390f9f98f32aafd9d83ece88c9e60947fba9cda21272b83b0345a5cdb061a2210d884ba42b63d1a219910e3ccb110d0dc432e25f1babdf870dfd286efb0612ee11a18b9f)
(br 91
(pk 9 25 0x5e68f65f24b1cd58504bdec799b65cd2914582e7f8242a508f830aca2c8f3e123ab74a8db044edaaf3dcfa64c79a65fcf1ea8859f1e976b71d83ecedef36cd39c3b971fefff0e4d077aabf7bdee1d030179c7a66e9d22ac734a2d05224adae44df50b80cd28b2386bf0f370ab9de90ec35f655163b42f32ee180c8e114dd8e840d2a997cc22c700c9c9f3d279bea6130dc8fe1f73822bbc9530b5432d5df9f39fe80c3b06bfaeb0d08866e1393cdaafabf3961ed0a9540eb61365f636141842e60f04b217c994785e153712c8bdc171dafc9b96d061da15035727ec313b557e5710819249f89eea14e67b2ec184a7215061974de86e01bebf0e2bf2b69f871872db75552488fdb3d53cc61d3b2c469f4f7c7b549db9094b678c0ca834474f3728abf0f74fb8b31c06e51517982f326ed36ab8a93648f3d9a49239b3ea4ae5b3df87018a7470cf4ec2e8b3945e6f871b)
(br 102
(pk 5 21 0x2ce7dcd5e4a7f0ec06da9b965cae77d3d82a9f27a6ed542b989b23575ef0d89d1ebf)
(pk 9 28 0x27c1d458364dd3cd1dd6aee245a106cb29f01ac48b2bbde0ea3c28962f31437030ec9e4a8b3907c34ae2211636af06104a9e77543725bac2f363fa4ba27abb0df62bc101fb89acb577da9a13fbec22d52b93c65af7239644f39b89e73f019371b78396d9c38d503412b932e2034d7f759526e7d11952172db2386e5c7f0f9049b81be98dd3cc034de617160f3154a90ecf873e93649963cc9ec7717d0ed8de7c4f37593b077b948c27fd93f9f0ddd0ae9f9a1d86c84fe031184e5ea9b93d9e6aa17988c68b8d54fb018d91c5494fddcc4dc6c755b13cc1d3ed374f32ca7f744f36ec9a2b9c3cdc3a8a9428094e17982f3bb9653e533e9f69f0bcde9279a6f74bbc4b6c682f35d83093e852376c9f82e623bd8fb1d4df9f68554fa2cf6976753f124a909b2a713d6d82b05372b94f43713b4b918bbf67b05e73e53fd036e85e70a4280686e063b1e1511c2377d983cdbb5b276f5369365ccc3b3a136475418423706fec9e26ca0b3a830a7e1d55cc9846145485436cbe9f93ce3c1d53837ef0a91807d75a369b67c4647cdcbb86cea2cda855330c9d8bccb6c6aa1a1b8e94371101875272696ca6a1b9a516e50fbef9a4fc3019eca7bf))))))
(br 90
(br 156
(pk 8 23 0x1cc2e3fa9d7edecb390dc59a9ad05d0e5520afc91972de493a031cc063520792b2648b2de9e29e7e48a7982275a7c2fafae4aef6ab0cd258b2da97fcfe0bc14593f5b27988ef37a0c31e2fd64858bb702e5b379a40cec8fec1d06034fcce5b63fc7b59685c7323713ae82e0a0c285a2018079737054c7865a4923b568895cc2e032146c8b42bd4d203279a98064e01b391ea723ca74f4de6450dd071ed50191ca2aa4fd6cdec96b)
(pk 9 31 0x850b286c79bac479d65b724bf121215176e29d3ce0b62758ec6fbf4f12d1e8517982da7b2555b14c2590bb57cbcd75eedf684361dafd0f9f27c2f369117d68f27876f520a53d5c9040a45aa590bf39865b7f074279ad89b25b6abf68b56bac92734b9d776091f5e6912a7f54fb75fe1cfb2cefcb2851ad4e2db386e64832db24e64f0eccef73b33496bf13dbdce5935259429107642235793d7e5999e7c440ebac46f796e090ad6fc3964a1b8bcc9c4f96eb6d65b0516bf37b4375905ccb27f0b93faa34124459211eef5c17e1d7e75cd2dc5c3b43c42e4835dc3b2cc166f4daf32528fc399ce60ea88495f87913ac69049cd55fbf8ecea85d3bb62c90d905fc96410241720b4bbdc3b37b9c991196243a50d8f10ac905cd87448f9b8e5ec1116c8f9f93cc78e5fdd32fc3932f675fbc3429c5c9e6b8d22b77c6a228c15b20b7a7d2e2dcc93efc34bc6914ca093c1d9f7d9bdd743706a0b395a4e27d550405324f6b0b64f34893c85e307e225d5443b1b0aa228f0ec8386a5d322775a0a488375a7cbb4dd31849e6677e1d5504361ae6058768f8503))
(br 65
(br 104
(pk 8 24 0x42bded279a0cc9f6c9bcd71851663cf8169453bed3e8b71853c8f4be7de226517992a24f74d5d76cf49ae472c1c22c79821587559940ef1e8edc4996e9b53c3d60e4d73aa095542d1e1b2f7983818bbe3c7db79cca2048f6b7102d76c99c614bb3fb5c611eb1e6711b5f8725f0fe3d8f3f5419625b4d0f7b5c9b59dc61d51d222ed80c538ed16348b7184aaa24f30f54f4a60f1effb2c4ee0267510b9cd6f33617d4ba0d37d48fbbf69f6fb373f8340334940c9a8bd557369eee763cd16021db8c2010b4731e7ce29e7f01a1)
(pk 9 21 0x7d9f378ef8c79fc79a2cfb7a4bb2e855696c04f71d2149ce647fe1c7be3cc04c1c8523b4bfe5b45b7ac8de0baba2c4fc7980dd2012793cccefc39adc612d9f8727affe8063d8e2b8d8787afa1763cd86032995e092e5b516d3ddbcb25a71e89e4d913d3fbf2799b7eca242b79ed2e0bb3b8c31e4fc05165537bdeef13c60feec2e828bd502deef799c46d88761a4d4385e78f3726f29c83fd7397f062714806344189c53ea72fc38b303827d64d8714d37541a7bd5d06e7149872c9364c799ae7e01bf0ee67be2c13ea8e6defc3c28f539b7a6a8a7e7616a93a3bece9af6bf9340620c397b66e27f1c3421d8f36873f04e5ea01e18e69f7b9cbfe17da4fcd0de04a42aeafd8fbda2711d6c06739ba2c9a08c5a7a116cf6278363dbcdda6e4f313909efaa41da3de0cfa7e2656f7323c13b9c73486c9eb04116d5d91e3a732991ca77bb04c288e6d734fd0bf87077264781afe476f3f0e82e93e952f767b8489b067c119b9049cf747a0ed2121756e93e6eade47c2b6b5f1))
(br 70
(pk 9 34 0x3a0ecd6a9cc87419a58f3e2556a5ce5b2121828f3db622720f16599cc95b359ccd0d1fc610b6852c42a710a491c63cf253c8ffc383b5e9a388bcd8f33c7ab3eeb27efc2e23d760afd2273ea85ca9388549d6279f42a15f93fab3220afcb7164ad892c3aa6157b544e6b4780b9d35221afe086ecfa65649721738d69e69aad2ca450a730d1cd3fed3708474d6854184735b76cf6fc38341f6a9ecfe26ca3c2fb52f50be483a1a0f96f89eefc396df6e7239f87ed9074184f6b2255b26997192767d4690cdc4f3399eeb66c65d5a7bc29228539f6c8f692149b27a49e68e09325edd6163fa7d2e4f34fdf6ba996777e177d49d93cd372dab4d6232db1d2710935644d920cc93c538bf187689f94ef664cb924c92cfb9bb72ab4c94f30496c78dcc8278d9c78d7ff871e342fb1e36b3ae144e06324090a831e4f31e3031eefc856d7aa699dc61ec9aa83164289e64c95b7d89e6a1b9065cb659369ccf56bfb36810b3f51a7d96e448545ea9aaa1bbeefcf18b334672c81bf8b202170abea6b3c60353a4505aacf37bb2d9c3a65f69e0d48966176a8ce78c0d333757)
(br 80
(br 156
(pk 7 19 0x1d37a86e8b399666d2c4de3d3fc2b8c2429bc7601d8f14befd6ebde5da1b8aadee30a50f53b1bc6fdbee7dafd06690a27748d667399bd2e9171849e8e2799b7dce659a5cce41a2b7ce6f1be3d0613f82d731bc862ca153a1be5e2c553fad8de46e7292edf308df2214e1d5bcf453cfc8f7185ec970f63d22fa9e6729061f7a7e4f3bfc932434bffb37)
(br 154
(pk 7 19 0xb2af2123c43c5b5bc8f3be00c7c3cda8fd885fbfb780a089c84824274a1d0b8f32dcb7c9429e1c83bd21da089f946f43d1ed24b85c1f05e0a444e73216a48763ccd27f8b2dfecc7a234cdc976fb6492168df309ee59876213ded9ef9d31fd29f89e6e641cba97d88e9479258e279ed26a25db5b36784f38f0f89e65b24d0dcc941e531e617fb36dffd)
(br 166
(pk 8 28 0xfa9e093fb784e840201f5a2e4d6836393cc9443212789d5f30ba7488b3c47f0756469922f992e60f85c82fa1a276371bd9dc5ee0f8de856cf5712cbfe26cc28b33f0dff5e967422378d0be648ba45c613593cc1f39bdd3f2750ae2a700fd15b1366dc6a41aceb6ffa145b42f766927abe7c34a1592fc38449fd973b1d6f35790701f43049f1367e9d97b3ecb96e977fdc58f7e5f8b8bfc927a7e53a15c49e6e49f5f82eb2853f908be0139a7734da72c93cd3e85993d59602e2422c8a2b392ce92c6874a2f70f98ee32e2dcc992e737)
(pk 9 26 0xe414cc99cfb4f7b89c2f9c67c7a2d8b143a1326fcc90bb1e6ebfc3c145a5db114afc222a4c39cd3f29cb2ff9cb8bed0b32fe07b8f04bfc79822892cebcc9105091e9e22172c90e7f31e73241724bd7b62693dbd294c79b52ffb6202c94885cb27b393fcd1c42232d63cd93048f9f9cc1f0656b2d3f9649d0b9cbd2d88d4dc7be833e20ccac4e92ca149a5b4f63bf0e7e1dfdf6491fefc5393d45f6830a761ccd4f5d0be0cae9c924b4854596599fd7e22d489b202c77e1f24f75fcdc1a1fe5c1b2d4a7354b2fd477c04968959641fdf2764925cf7e91b13872dcb99db6cf5088b44bfaaa92dfbcf525fc38ce5b2d9f5248bcc04fe1efc64ba66e5df78ffa1931e855fa6bdd8f311f933721759973e478bcfe9074888feda54589c761ef4593044f8513e3dff27473a141844e4e969d30b62855f8773e5142845309cbf8838f3af21485308a4f6d8b2cff349f029123dd6e30afc099f0bf12c9acb48285d65930e85479fc9d390b8db7))))
(br 180
(pk 8 23 0xc923dbc833e0b0ed35443641573ae1429d9cde3d4fce6fe33b1e259f1e9a48e0bd513cb6e27f514fbadab1647b2c3b4fce6474d07d3eb271833e89b26b7fcc99f5143d16850b89c5269238bcc7d22c5dffec7a544165bf7c3b4fb1df73716cfe9ba12e9e0eaa37a397529c9fa7a149f93cce7db27c5aceecf0ece4f0e670779ad0a47491c8a42e7f4dfec9b9adf68557214b65c6ec116c249a7db780a6fef3ecdee30a3c9b21364aa4e85e6136564e46fc94f91f371cf17b03e519f93ed2bdb4497bbf2896c554f315c3e017f7d4159e7b50dc4e6f7d9aa857e8503)
(br 190
(pk 9 23 0x8389b29f27beeebde116d6496cd25b305ea472489b3ee1cdd4280d5ae309a44d9b3cbb7e355d67f7bd7e9e60fd0dcda5fc10bcd8641725d3383e9705e7ee7283f46f85439373ad3c8ec994e4fa6f4373dc0c6fbfd891643d0a6b75b553c040664c157354b67a85d97b50a42f58da168516279f13545e631e606fe50dc1fc33ed86da714f31d3374585e6e4032d99f3e810b83efb3ad1c4d927e86e8b6ac11efc6122ee96ce5c32ecfd937e45afd048b6750dc1f279a6e410357f2d03e4f73a90f827239f293739fd28cc26379f01f9bd79887593dec96f1cdca2e286e87ec6f8513cd43739cfce30bde4dd5d3f0486c7a26ccb89e77ec1c24b25edee20f3f4babcd20b8e7f71c4f3d1ee86e64eb2d38c130ddeec95705aebb8ccb0bc58bf97018a935a86e5b6b2db6447415d279769f0f8af0a2efb91d166b412764f16dffee65)
(pk 9 25 0xaa40fc7a0954fbcfa2f323afc7b07cc95d818942f3e28520c9ed535968185e685fb05e64e4fca776dca8320e557bc970f97726a1b99b20db999317994377b1390aa1b85e68b4dd3e4f7d1bd67ec5513652478c0c539549e641c4b4b3f883e6b2afd3d4248725df5fc3ecbe49c53ced920bdf745b60bcdbc6c1b37d11be144f39f84f30fa1686e12eb6d3cdf465a4bb7b953f732145b9ffd82e4ec1c973a4127b4fd9272a1b96efeee424bb25c612d83e78c5b5559e6d41b26fca2bffb3b6477302c6cc9327e8457ef67d1799b14173d0dc4e4f6f2db8c20f93cc8910c839c6109239ccce6b50dc2d286e3fa10b09e79237df96c853f35c128bae14e308cf9338c28389b24e3df43776c4ee24b9bf69243b02f548ec3179944edb7a86e6acdd0a361de3254379943b410309239c9b3cd513cd6e86e6d2ddb2397db0e2d8e76faa14d67bc8913cd9c8eb641221b547ade64b8c26f36b982212799254374281204e744f5270fede395b38c3926494a86e2726c9ef2799c89e74371b16cf28daaae287a889d3ce7e1df139fce66b6486c2d3945e6672384e06723b5fb07c7))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2.result
