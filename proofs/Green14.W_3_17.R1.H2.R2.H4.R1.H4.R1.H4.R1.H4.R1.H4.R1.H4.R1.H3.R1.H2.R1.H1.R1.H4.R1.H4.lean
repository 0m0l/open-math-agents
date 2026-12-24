import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4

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

private def cellTable : Nat := 0x40028600148769d98001440042e00214759d58007dc0005ce9ba4751d1800761d073cebb9d000e680019c0007a0002100027392e41ca71ce5b8c731c539ae24002c8e1b84761c18005340011e001366f9bd37ede1c06ee000950007a8006dc000b0dbb6c6e1b5372da400320d9b65000b98001e400098d7b5d0005e80079c003b4d5b550001b8000f9a869cd4b4c6b1a535ad21b068e0011e689a1362d01ba67e000cd0006933ace40016a000be66999336cc40030a001be659958006499464e00197000348001819063cc8b1c6498d8006b40010cc5b150006f312c418c61ccbb0c6798580032c00188c1b050007d8006a1805fe0017a5f97d302be40036600055000f08000e1785dcbcaec5e975800599745ce000905c971800319705bcbdadd000aa80070c000e600035000168000716859cb4acc5a9652d6b216c58e00187000b82c2b016257e000b3000382baae40036200075000fe8007895855e00201000292aaaa15654cacaa4569512b6a815e53e0016b000b78005414c52ca6a94539492daa418451e000bb000d228aa2400140a1a8500054800609404fca0a7d000dc8002140038c9da744f139800679384de000b84d935800539344cc9ea65000838005e1304be001950008e8003a400456002224a9298008840043493a4c4a1258007fc0001891a45000058000092047c90a3c4911d800014000008da35001072328c11c45e000430001222a8a40041889a24459118007c400412000150011221a8610e42c87a14441092568412c41e001ab000208007ac003d881a044110120a801063fc969fc4b8fd8004fc001160009c3e8f91f67c400182000983d8f51ee7a0fc3cc989e5000c58005d0f03be00105000371da76400278759d5000b11d2740ee39e000d5000ad80063c0012c719c4390e11ca700e637e000a3000318001f8dc36e0008c368d91ba6c4001c6000c8358d51ae6a400312001a0348d18005d8d033c6999c378cd1e26614632e0018d000491926440037600057000fa80082c003e46198500023800068c02fc6097c310bd18a5e40039c5d974318b9800430b82dc6396d000be800528b42cc5a965000de8001e8b02be0016c2b8ad8002940008a001f9000e9152540aa29e0006c298a5156520ac28e000ee288a1162504001ae000c22789d8002dc002c04d9342709913e4c40019e0006b000d78001289424e000482489112a484003344791c2588d8005a4001a2001d50002e800064000104390d0001910a42400056000282088110640400422002041f87d0fe3e0881ec448f4228791163c08c1de000f70006e0ea3a4001cc398e41d8718004d4003a20010a1b86d0de36400236000e41a8690d6344001d6001cb0002d0ca324000ec318c5000530c23006617e0015d000cc0ba2e05e16c338b41c05912e2c40021e001a3000e48007905414e001d6148510aa2805613e0009b0007909a2604e12e000b1000d38002b84811c2488c12845800604003ba001ef000ef8008640040c1f87c1003d0821e0420ee000820e8398002b0380de000ec0d8350861a40033a001e9000e2062180320be001240b82d8002a82c0ac198541102980057c0036a00080098258004cc001120005f0001880080c003f40f83d0001d8000981c06c0e834080190420c4000c80b82c088150460a02404c13825000bf8005181003e001590004f01a06400382001230003e0120400a01c0580c038050220202800c2b80432801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x1060040200000000000000000000000000000000, 0x40000000000000000000000000000021021b3150010000000000000000000000000000) ∧
    ClosedState 279 (0x60040200000000000000000000000000000000, 0x40000000000000000000000000000031001b1150010000000000000000000000000000) :=
⟨(br 154
(br 92
(br 130
(pk 8 42 0x458d849bbb34a59d627d2606195751aa274d1db4e00bf62f6b519feb549f3691b1556172905a08b2c5fa98f4d0054ac16f631e25bbcf0da6f52b0c5b588adb8a5ee774d17b140a5b8edeab5409fe235a1b5ea95ab81bf51496b6830d60d67348dfdfb4d5e5460625c5e6295c5adb284a163b1a3137b4bdd8a2514a8c3220ccbd45d346abdb753c76b57f55673f04b2e194acc11736aeb6e93e29129fea35ea65ff62837d4a2cf8ed86b55f1ff019b3a24c4a7e09d416d2b6d5920b3b88d4f11432a336b38b49425347561c71ac3a20d1bd74fc24de6d16b57ba6bd47567cb779e3b44d1d866dc17fcbff204b12a54acdbe534a576703526f3ceef9db1cf552b9d712cf3e4faacd1ff839ad0912a4fbd4daf98a4617291ed9)
(br 118
(pk 9 33 0x1a20fb8e331d8fbf339b48d59d4f35876ff23e7c8fff0663418057baf91b64aa3e0deb069a4ce0429f7ed3f2663829cd1591db6f7476f3109f495fec95e46e0a9e7f9cf63d56b3bfe07b581bfa3fe2078383ef504673eb1fcae078d179c746a655799d7827fe68343feb88c47ccc1f0cd541e294ac99030d1ba8cb76133cdb67c3b5a4793e3e4cbfaa784fc944a3c306fa9f20e2dab3cf49ccd67fbfeb3af8be7a311ebe5f6b24c173028bffd59d566083866b7059458636ffe3f9fe6b31d274b3a2622a6f94e643b0605e8a9e73c1a8b3d4341ac81c738101c6a0dd106fbb8201b9bfc2d7ae0e3c1ad16b01ff4fd80f6793306ac29895f28e4f49f0588c7353c3c97cec1f3b6718bb45542ee78c607d92ca2e3455514a32a9142efd1ce6f968aa0c77dcfd4a783c0ca74981da556feae77bab7f3ccba6f9cf04a79042e0ef3532d2666f932340e95c714704e0f3750fbcda759cae4611d2b5920b0bd5407319cd8255f468aa59d1c6d31cf2958db20789b)
(br 100
(pk 6 24 0xbd3309616183be6987ba27f83e99ed26b3894451736551fd6a7360bacdb55818faf3cdd69)
(br 187
(pk 6 20 0x482674a298a2448f866ea476352fe0271afd45a1a4a317d76a687436befeb16961b60b6b12cad63e9fe7ec6c583e12f58e090de28bf90c513dfd36f9b20ba6d2ab)
(pk 9 26 0x14f0fad4a91fcff8e0719964d3825ab2a381cbe6d27ceff4631f460bc4a33d0ded17876a3feb0d84c2af1a252b96e3ee0b6e6b1cdfe15f6b13311f04ffa78336d2fb381e07b9b6e8e0bff8dba6705ff59e959b7b20dba7c71db36e6e53f3e4cf9af29be1a47dab3b0d7a73359feffaf9823a2265a47b6e0edc5e9a5b82de6bcaceb26bf91e8a5788696e3b7a973eddf23a6b0724f85d40b1e2eafe8dc7a077cb8d8204fda1b8395d022656713dad4b7f46de38b1fa39b6ccacff2609f3b43c810fa0f4f0762c0b5e069d0bc4b2af87eed07d902c571204c1cd49b40f8a4f86dbba3597edeea586416590f478db253794ad6807a5677059a937a8a4cbf41b37c1236af86d1bdd64de5bf215e268cb62e3847b6d794f551b6e62f0c91e5fcdb8782c0bb20ee8cdc0b514551d07f5360d7eb4f0fd1af51eed4d0edff0278955b49b2604cc6333521e0b0995eb3e0f0dc5825f1fd86132f5a936f98ea9a0e03626813ba5fc740e3e9accf4df53fdff67d4adc63aedc359b7ffe4a298adc5a6eb)))))
(br 116
(br 117
(pk 7 18 0x17a6c0c6968e8ae1b57e25b4ca6ee24c576b0054f3b342f561ace9a917aac011ca895ea72ac9a73cbe47edb231363a39070af39a67731eb45d5654ac8f957d603bb335918b76e0f)
(br 107
(pk 9 33 0x536b7247f39bb37ba1afeaac015ea2d462e57c9caf0a9ad8f53cf600e2ab31ecc2aa75f94b160c1aecc0e9f8cec9791f4e479e8a4e1b1c3f98f475cefde0a6fad62371fce6bda653efe5fb590cff29ccf83acebae00a2dff5955a8d4b198f89381cffc46ba6815d701ccc8caf2277a2e17548bebd359ce981b82f6593e8570dc41c7b5e91fcff74c7968df1cc7f600830825cb6acc13069d194c7d230af4b31af1187db262c1071cfe8a2bfba51f662bdf9475679e3e86a9aad477a5415af2657f4deeef9ed6e3db053aeb29cd7a0798e73499ed7c1aa7ee8e66b5b8e78158f75600604a686539263a0e1b9cdeed3bcf77cb1aed547eb75230fa1a0723ad158b393631e2f3673de7bfebd1ea6556b3ad5647f03d509fc9bf6f3d69ac467b03bbe7facecfbcd7eff8f57a2fd60f)
(br 131
(pk 6 21 0xbb167d23078e9cc7f5a97d13afc247662aa0f8ece42306b5b71e8fdb1f88184a647529f6dc7a5d4f3fa372dcbea7a963f9cdb75a81f98b473f14c83c7adba9e079f)
(br 97
(pk 9 35 0x333b23c25e6b55d82ad4862353579ecee3e94d55166d8cc93ff4e63fb938af4065fbf6dcd6cf8c4be0f9eda73ba2776676c66bc8dce6cf83513e1c17b818bf75d7a03b6bf823f7e6eb37e382695c115e546b926bc44a3b5f9898c997178e57a7b7bbb30081ab9dfb2a84b3e2f82395b98239e5ca27b5faf517df24ece199e80c2ea7884bcf59cd6bd5f97c72609e9d298347dfe7bb08aca811d033d97cffab024345f159c757a5b9ec3c5d85d4fcae813be0a2c74ff1c87971b1e7daf212a6e4bcc347f67d675e9ac53c1171f078ec520e7665f3ddfb16e77d26af3f15de797d4b44cb7c79ccf700d9cfd8b9db037f60ca65e59eeb80abdab0af897fed9edee69fecc5751398e40155849d2263b615585f585eee2b258c625ca41371838db3322b7ecc4ba7f821db0ede112b6e194fcd67f66fbcf55bccecef424067d7b876ce43cc706a2c3c3f418ec927c5c98bf82fd9752cb71184f3b8485d5c93551cf9ce2a54b39ea249aad792895c2f76552ca57548488cfa0d22cb9d3f63ab23719de87d59174a9b)
(pk 8 23 0x7caf8b08c6c139bdd27e351329e9bf1c3a133659d6e1b0fd586ecb6e2bd1d8431bddbd226b76097a0a0da3360d8d6f6debcd8043635671d1fcd65b8376eb2071d4b874be07ab23ac6b52a20848eac22f44c130d634778eab2afd8942a8e09b79826f359e883eeffb3eb5ecc8f3421af5851c37163aa5aaca81c769ab50f9995e7fc5f5d14e7a6f97a7a15679babd8edd9867d3f31f4c11f0fa1ab7361559ab19a68317e2b9ec485ea88bd301eeb9c9cf04833609e1b2b6412393d2f4723f9ac24a2895e63b71bdc020bce79cbf6db8b8fb087a06394106c7d2f56471ccd36f6affea8ee1743c0163abd6ab3bcf3fd7a3fc9dff458e7021f5ac12a6c106766660f23)))))
(br 100
(br 117
(pk 6 23 0xff14ba3c552297ff480eaa570f39a221f60bccfd7b8ecce53392d0bcd304aa264d06317ffc8ab649bd661a9b45dc53c4b5d6f9558db4bbef56e8ddbd12bcf)
(pk 9 30 0x773d84bcc5d5e1f1d67d8882deef503e9818458ef916516dd2c98f0f2081964aa2cfa59d387da30395d375fe59f71dd464a1295d4e226c0f3b904690f19e6dff17a6b926b5e8ba38c84be5e606eb7b9fea353873e79ea0fef952078db15368b0386c7caec44575986ce8d4d36a6af986cb86fe45d7360c4aa55515d7aa04aa69af366605dfed1d293a2c674d032bae5e78e7b3154ddc4bb7640d17823b67c7f1eafc0e367faf5e612f70fbbe7b1700f936e8e7954d5ea94def3177187b1d9f7ac33b582a7d3d0dbfdee2507e99c84a079f5eeef9ec3e661bf906cfa7f81cdd54bb35a238b5e62f8b8df2bd6e8cc0d46af1ba6b5755673475940c82e49522af3dba9b77c1b39d25388b360e59fd2f953c11985534f409e6745d18cfe9ef9f43655f51ecc46d8f14e5c66cfacef74dd289bccae5aa560a2c0fb308a61e9398feffa4d7e3d758ceecc0c37ebaa304e6dd2a5df29c393e87dd2bd17558cc824da30f2bc3d1b444fb6449a26d2ab725e79b1fef3c7f55e3c66c17a83ed1a4331233bdd56ff29))
(br 88
(br 130
(pk 6 25 0x7b315b71985c357ba4ae89588a9336813956dc82d539ef336121b5a37f444f6eef755d03b7ae2afc0a6f774cb6e6dd5090526d8b6ad317cc2a66ae896a57faacbd25)
(pk 9 27 0x1b725129b6dc761f155b6c13d99e3437956d3d95db7a501e56bc1a2aa5197b817568b695ff6dfac5a01ddcde28da3379e36564f8ffae81e5a3b9149f9b49e53a4fabb7a15273e3f2bca4c76df48f1ef5abca76dd9f69471982c3ef771bfe367d006341e0ddbae74c8fa415555bacc1c2b5378f43e95575fdd5294366bcc5c6d1f095f8dd9f1ebfe9905a26f30359c66db91db4a97982f10fa77055cfda1a04fdadb838aaf66d063b0ba9288997b681c5c577f8eca297dc67b190e303973fef68bd76fd55d378b95d6a52693e0b3f57faa23c25c4eeb55c60b5f8eee42f5c9dc49b07eed4fca969caafd9f3dbfef307abbf215712bbea0445db43e075e97c6ce2227e557288bf6410f97c5da93d4775a952c5c767d23c13dfa608585eb52da55cf1fb2ab53bb7931f93e6bcf50dbbb4eb93f47502288955f3b722119b8a11eda2eb3a2b036152c826fde9815768cca939d3f5ebe4a23b36e34d49f3783c68f9db4dee5484b4aefbcc5c7d5cabb162a869fe5b703c7c7a07554988aefa945560f5a7eb534db973781ef94d629bc5cbc1a4a2ad303eeb1aa62ed520fb988df0bdeea729))
(br 118
(pk 5 15 0xef93e4bacfe6aa60e9c663d3e5c6b3afd3744f36b4fdeeeb766a5)
(pk 9 36 0x2cebd499d59502e488a3ebb3379ebbe7371873a40157455c13cd5203f9470e43c1338c5df2c137cd5a17770577f954d95155c6c117090eb783c27a9e7ebf6ef8fa22bb31d9ddf254dc85582f977c3ef319aed35d9e9c2a5e14ddc5cd85ea75e3b7ed342aa6b4719cb752a44577d345e3e153baf2bd77c762f67dff47f90d234d2d6ee3d031996a9e8884bf65f52f66530f1adc6f9f538cfa32767ee2d0f93f19766b38cc1e2a4a3b9c604eba53f9365142a454d17a3126b7ac4ca9e73da5e6fde20d0dd33fc36755d306ac223cf10dfe04355d1bb7425e93906e1bf19b19b4838b67e699a18d3e9832962f1eaec2f7f94eae8c61e8d9cf36ddcb44539bb3306680254951d9b582b651a456ddbd06f94ceaeda386c3d39b04ea3b4bdc451ba4b7b1ed521ac97df007d43d98f5b8236fdb4aba2f2a4a6ee71b980222a969aef8f82a6d4b79a4f8e968f7d987c943a0fe08f403e325a50dd53ddf1baee721f2e2deb0d85fa6898cea7bcf49f59dd9af231bd47f6935af4ee072abf3fc5ecfbfff2535eb0ddf47399f4c105f753977c454d128787b3bd30e6499ba6775bab1e1ebfca91ff129da527ddf0044507a6d1ed))))))
(br 130
(br 172
(br 100
(pk 2 2 0xb40a29)
(br 116
(pk 9 29 0x1c9465584e6efbdd177784e37625ebba4e7b29e68957b94c0c6ca7ab8fe029518fe46ec4ee0debf84e871c5777ca45bd2b24f707dfca8ceeb71c03ef9b53150ba340add8e58ac937722c98e5f1bae48d4e588de770555aeebcbb5985419615a8ddeeaed7eab39e0cadcda686e654226b86f81453021535c8f4d4ca268d5c6a115786f8ec6d76174f65f77c771b39bcd3f2086f09ec7f77d9f1e8e971b8bd4cdfb706f4a3b634fc820985dbd133b84f17da66935766f77fcb2eca8c4fd2f16532f7bad0511b2f8818b415f26bb6e39c508b5a7556a7ad58adb9ae6dc262d8e4a0d039c0a2098c391beab531284a3936039c27ad6be97562010cf7c31e9439ca7c089495a2feab1fc4b57aeda158f7422a6f52625a4ab61692c084089f5e93c4a2e98a9c3aab4757094de737c9aea7bf6c463dfb25350225c58052cebcaed)
(pk 9 39 0x15f1608a67daf761059ec0a93894773a47a36291aeabe5563d7142db7c58bd07a2fdb481b6318d9f379cd6927ebf83ae08a4f1ec6f9dcb306e2dee22ad8b3810ba2d0562ed36d1a69ae2d8e3cfbe7f3bff21d7540c75e8e3b6a98a49f3af96afa927c4a6ad9b316d6b2e85d1cd31446ca854d740ae4def6cfb08a7ded5e99c3ec146eb91b0cb68ec54f66a8e8daca8e2adaee8d4b43abc99c2eedcd5626dce9480c99ffaf6c6da25b2dc1c84f4ddbdf0b38b93e00a4e0529e291e8c93faa47db9df298885b08ab5b73ac5148a8585b3adb82defeb6a7b447c5ec3a249baa3b1cbd45494681b7daf408b4475531f6de8e9a2a193cd66dbc581435d6ca42e88e374d454f19734b180ce8ec72a7bd5ea4556a31928da5b36f92cd46c56dc5b6b8b6520553d5d1537006362c762b721d33a04cbc35f22daa362a25bb)))
(br 117
(pk 9 27 0x343f868357e747a228a5860c61cdb233965dc3fed0fe8259875fe295cd2d9666db3e7fbcd57f27cbf41d066cf90d3b1adaeff97fea24efd2094c7ea987e1d4312ad518bdafda53946958a327d5d0756bb94b7fc51af232bcce3b978a399031d3b96b69aff221d311895112c63b69d262f7cad1ed5693edaaf694455d3bfd95ac2377618b6a716d4ad44f9339574734ab19847a7d4d20bdfe1a3f566935a5e505eaf953b25929bfd133581b1e29eef27d76c89aa55d03f7f818ba991b4e53a316cbcbd53034cbe45e93e1a97f4103699d16dea4a17bd568825b08ca3f90fc0158d72f37fc745e11bb8c6063d90e980c6964b60da6c79ae0638dfe46ff9920c65cd8cead34869af130eff271f7a2d0d1d25a566c231d2d208b8593f29c4b52ba3b9185cb9af119b699de9597a13c534bda589458d68a4452fd34be3388aab11fabdc1a7f059c87c8dc45e2e9aab1ff1149f5e9666b97c4512b6ef3c523f95)
(br 167
(br 166
(pk 8 27 0x52ddd674fdee12a31d841a35703444daf62aff05aed4cc62c20d1aa4b3b72cea8d2ff251b55df612a2d7c5f3a49adc52798ba8c76334569307ea31da2b499aebbe4ae493fea981fe9bd3985d4c3f0c9aebe1457ba4e9a45f3b49abfa3512a2b5ebfa3b2781979e96b2d4e485f68f135e047b2badc3cdfe5f35d1ad944cfb51965522335886f631578134ffbaa61736607723abd34928756fb412c9e89d5e319bc4b172b8ae31f7c2ea2477742b5dc5d2b)
(br 181
(pk 9 27 0x3dd45bfe37358efa54f0ab7a4cbe88b2c8f77cf63ff4953b2e17991191e5f35d4dff1a5cf6f030bd3c2f26cba56378ede7b45112a4d4a4dff49f65d58324515c729f9aeff86f9523bc597d7647aada73d88fd43997444be6b7aa2c4529128a56721bee157bb462d3ba47bfe376251bf4ae9911417ba4649e5dd263fe8c45558dca94afdc53f2150dd517c2eab2f933dfe88896db895ea93ea31e7aba98ffb24652b7b34b9af4a567ffba3bbfe6f2d2fb58ee229514e777bb163fc8659f5d4d89f6ffaf46ed17c8623ae806d56f5d95c16db9eca57eeaeb4e231648d3dacbcf5d81fa927c588a11a8ca4a56a3d214970eed1ed18f39af5fd35d797abf5271bfa9a9e8b49f689ac17c7d1aef12959657bdf359ede781848f6133cf8b38fd4836eb847b1989db2df2f753115ea93ebb3bad0ff627da4f81a4cd6a79ed16ffa9ed255b)
(pk 9 31 0x36b666149ff58b5363ca63d701faaf527de62e00b8d6ce927ded72435143516c2c3192828d33bad96875c8befe0b21bf556ae8ee9b5048c770f5571bdf39086ae889cc6482d8f3788f926d0c9d2a7641a59772a7ca96a33666b533d86da352be5eaf323c33a4b6b93796ac8aea0ae5f25ad6466d06d925144f674a3574b6391dc7bfc5e2c16c2757f5d768a22af23d27d725aa6549ec74b6397244a00bd48c9559ccae235add846520f771f2755b58722f5442e90d07498fb514a98c635ad0df369284a28894de2f6d7f71e324194342b18e2c40a1ab9265ee9b228c17604d712d946de4b08eeea43b083df51d937a2b94698b418d064460da6a1165d03591736629004720d175b4b5cc15c6c0a2cb5a564a8efdea2ca6318a454aeb581bb1e625b1ea34352ac957f1921fa64495a2569d752ea045afb49ef74f756c3661f8b918820c23b227912ac9bceef7504e8628cbae425a962ea9f875d65e6dd769bf92175110ce846721068fe4996d2ba44316bec01691a0d297fd2b)))
(br 84
(pk 4 10 0x17f2c433a591f88ca7288fe339ae8b)
(br 176
(pk 8 28 0xb28ee54cf7b6435ebbe16d993e889b33dbcdaaa58ee74b2b588a338cc7f2dc313149c7d243594d677d6c67b4398d43be65ba04a23387f1d62f9177ba9a04a233de62c32f4c7db9a68cbae2ea631d027d9aeb3bfeb6330eba98b6b77a8aed0b6b4ea22115ec36adad4759a5967db11f4edcd643289282c13415e79b3129fe6b3193062dc7519fbb4dadb08e93992f915579afb4c626620c757f579239fc3ffb636b787fc5028ac8f67518e9b33be582ede87f6b3db5994748edb7a5629)
(br 181
(pk 8 32 0xa7e26b45bbebd7b96c3736d168996779610e4fb67d7ad75c5f23a8ff4ad162936fa92654db7edf4db791b94a2ed635c4c5b618fed70337f8dc76cfd2b1fa5c72f549f14a2cd731b6ef732c55dc9359b0e90cbdba51361618dfcf3d755ff053fe45486ffdad5534ea5857a5eb496b59ae8b52a4c19ff2bcccf95b4997ad71c8ba8c524ddbbddaabe1464dfdd2b1bc94cbc330dddffda3b53daa228a472063f947f2c21c976dcd709f3)
(pk 9 39 0x15e0ce7568e4d782b5d29ab8cb39235e8ffa560da22d59806756de7819dac19fcbc9dd27d6fb50205733a5693e1d7712a2d02b45ae232f3c8b6b7fcb718d2bbf4307c9b835e5863bb5275f09446165fedc597f948e4a4e1199ca3c305abfbfc7f0cffe3b5e8ffd14996e2a5acb34097eacc4eea265886295a1a4f9dd6472737f46745ed2cd038aba19b1930efc9aea36a8944505b6ef61ac37abe958b48d04e82b26ad94adaca7574a56547e9cbfdf389cc0c8ea7eb3ad45a55ea5ad2e2bca26cb332c9fc2dbf8b35c9a2a11a262a5f8fc751d8fea5295b5a2d6aba1739936a80f5d4e6f3ba0a6ed2328e34693e2966a2c94bf24e2c8a2caca997aef6f6ad57c3ab9c0be78ff1b32344c329a9f8ea95478848e455ee6f7cd2b574daa91adae3b08cfe57af98f8b2898829b64f9264a6d5196d4aca23b7724c8af3d66961fe742c33db967096fca2a7aad27c0a6b8ff7a07f7e62466b8ea4f8fe6716cc5fe5259e9)))))))
(br 92
(pk 0 0 0x0)
(br 166
(br 121
(pk 9 28 0x349b149822891e39f7dbd8607688453d2b8a5ea7f9ea6730f8c76f729495976f86c93b55fe33d31fe5f3fa3e3ad2c3c10907a0515bd4f373b7d671537538d4e297aa2567b205dda7cd6e49ff881e2ea676f7299dcbc09e32518896df3d65c5a7e2d5b5a46effb20efbd9ddc923c4771f1544c7af38bc454d75a7e93e172912e29b496bd10c5439eb22ab4257b1bfbeaf127bab95fb46d57829e73192c2a1f8b22d8e88f713138626f49186e04371d719484b09071681dbe638a030d3d6c1af038f65e6caecae0745adc59f2f37a3d471d17cf380acff31b04bc8df8cc6ac31fb8e96f91d7e4cd2c797ed49bed23763c77026c3b3ccd6b3bceb5363d1fd9f471db9cb218d6952045a868e8b15d10dea9706e3ff17b3056acabd3bb447735293022aec5316c95febcc4d625156a838a69d2b)
(br 80
(pk 0 0 0x0)
(br 118
(br 122
(pk 9 26 0x65982d246753794ed3e88b107b88ed69177689822b7a8ca71ae0f1c3af765b4fbf637a9d8af50600ad7a4ffef9c6a551d74178b306a6b81b55a7d8abb57476efa8fcc53815df0df5da948b51af0cec2e33fc121ea30efae5d2697c0d5d1be946fe1be17588beff6283caefaabd1149c0aefc9e3af1379731645e08eaec0e7aeaa0825ea3fcce1622f155917131ee5a8f62c5060f69f77c7e1dd61bccc504b75d9db7d2f8673d44daa3bf37d4bb0b574bbaf0cf6508c1ab859d4b898b9a7e44c7e0fb2d85e6994fc6d6487eb2bd4ec58d443ab70ed2d6a4c7eeb36c462e8ad859f1b19b2ca21f1efc6251c05f532d1d843ff5c119ee21a48f119cec18d6d12fa0557d213b75595a7dbe9b68d4e79bd4b313bafa1b9e7c46cb719d02d70ea6bac1c070e83d59a86d81aad46c1399468bd2d385c24153535de78aca17cdecfb451359d961f4171b4e0f7b8831669c53579c73193c178eee8b9410fc1c3fc8ca3074583dee9a8137755e0eba26e9f87621e23f0ead173e681f81e6aab608ccdb47691845cf364142b4fc9aa89729b165d88d166d97c7d96f707abd6d2b)
(br 172
(pk 6 29 0x75b140dd975e8bc75eeb5276903ac92c82805a566d0ac5fa6a52dc16259118b49f5186f8946729d5d)
(br 82
(pk 7 30 0x1a4db0eb9af88a36b3b9d77a92f5f6f5dbea09ce637f7b68958e7656a9ae6c1db35c457bbdb37e7188fc498400acb76515cc09d6178fc456aec62d5e998ce05717921f8381b654d9b80e8e1f0333222a233afcd40b5b82f4582d27acbdd4cd905eaf957b791735861e7a71218b201e99ae2db594676796fa5f0cdcc7319b7a69dfbae8107f864d7ceff)
(pk 9 29 0x3bea3a43321bd47a22bdd5ca56be2bcd1d61b14a749c0e0b19ceb1b275c51b5e298749c60e61539ccd7c46b9b6665cb4f9cb919d2b3beefe731ea960719ce85e3352ce6b2efdd83673ab6f4dc567ce79cde736d67005aa1f095d8d8e79d16830dc71d43b726ba68cebf3514ac8d4c0ebd7c8958a93e33dd70efad2329e4f2e402e90fd46a78a8ed531a563a6f5d8debe692f99866677f8bd57d2b71bd4b0c0e696d94af09cdbfabfb4473f38ed763fec8f62c0e6cf2b4be0cf98ed5058b6c91fd72f6e4a71d8a5776ae6b9b4d13568d9bc74cd8607b29df0b4b87e0f7ba8dea41c54d619bc7423888eb00dd8bdbb52d34fb2f85dbc740f4ac4d55e986c5fc593e1b2ecfb1d00a15a6b0c0ef71e95e2ca5775c35d2b93fdd0cc2e419c1ab4e0142b12d137a90ebcd55ef544535764329c751d95c0e6bb0c16b7))))
(br 116
(pk 8 22 0xe48fc0aa349e40e8a996aff35e20b79a9b7d80118e2c051f25d7a1fe25e815357da6547a47daf8ae0996cd05cdaf4dcc12caf54dc94dc5a2374cdc97a050bee2c10becc935a60c0f315a0e535931bd038dd32662ecb59a31b1eae00a4f5c801538662fc98fec1219cf0283fc51cc1d1b239e153669bfc2bc7e54d96f15d7a1fbec5729d77465da8c47160fda41f6805192ee2c8bda7422cdaa627)
(pk 9 31 0x9564062d50c0ac319b92ab29749bdd7648f2f8374f691776033381fd953b1e55b9bfc0dac84f62bbd335dc96903a2ca71751bac8c6b3d004696b7a9ac0c254ad7553596d98ae789bcd757d81dbe9323ec183d7aeb5aafb441fadcbdb386bbdc244d7a760d63f5c9dd7a5b9f633e29e9262ba5d7a5770a269a25e212a3e4a38dac4dd7a62bd5cb6d5e47b15854c2546661e8cf2cd205999d018ce6b268fcb768b086eb2be8103b5c0ee4deda25693b1e7758513359bad45969378e472fa52cdb3937a233bad1612f4d71303d858f8568e1de1139a8f10dbbd11b0ab8c745ae6223ddd0f222ad51334f25edc091d468b176d795cddd35f127cbce8d70bceadc0b17ec8ea04b7359ddc962575ae1957b79b9a8178b589b62a965f35ca92dcde059d1f80cb85f75474d15f448f46331e8758d2cd7ce1f6dea7aac1)))))
(br 116
(br 118
(pk 6 19 0x5d8e9bcda26b27ea2b0f826a7a2c360e1db918b7cd26846b4abd637b10311a2c24760df38d896a7e58bb1a5e1bed5)
(br 106
(pk 7 27 0x773a5e9568966fe8cb751d96a5991e09bcc5f723f9cc6ecfa2b0ec98bf5e0caedec2ad9856395e77cb1dcde8ae963b95f54c454be1b3a9967c0c7ab9d968ac6e348e0e1bcee32074cae5aa3e49b10d9aaa94daf40e1bf76112ec348607173f4e8745ca1e24560e3fa3a499fd511f1cbda2b8938aecde370c8b99624d1e74c47db5ecbd34f9f31371fc1c7665bbad)
(pk 9 33 0x2b8de21e38f5e8ed159a56f9264c0e0badd11a71f398e7cda7a0f818b9dc4b1c06752f5a4a83e2a258dc58fe68bcfd62336debb4fd9f04c04e71ad2c7b4e31f346d4499a12cbc4902b3124c5624977df45bdc5e00aeba69a95736dc83eee3486576f759f2f87c340cf67d0939bfab533d5417c4f02945173602700572d10d2a9a9015a2b2a1b01ada583e49598fe4fc376327d625b236d91fc5511f5927141b2cb4a4bcd9f2f8be158ef767cbd231952c96b7c75628fe3dad08fac4b5612449db1c038c9dcdbaf5424cc638d33dbe97c6f376477a7a04fb29f6fe58491635a5d166a5725544d969f82a91ad09a960d9a49a3aad4f40a2d6faf29f96e1a3e411bcbc015dbdccb2512dab138456bcad4b3558fe8e3db3b4bebb67da75be123169dad3aed6fa738497c8247964aad07c6da709158b11788c9b4929a5e04fdc2cc5712e16ed4d23c82a7b3e3a8fe592a20dcadf6f1257a52af8ba2c347f2dde70649988de0da6f2afe379b2cc7cb03f645d7653a2e27268b4abb87d81af1d)))
(br 100
(br 134
(pk 8 22 0x3baeb52c7acf9ba1f33c2b0ce6ebb91393bdd9616c2bd2289921b22b0c9a6d857dfc2499da55604a781ae55e8e0f29ecfbcc056ee229f4b1bacf24a99b0ce89da47c6e98a4b0ebaf381f6356555e4a79b1ec086eb0c0a325eeb1e6f5cbcf2723d03971111e19fa4da3ae4756186ecb8ddf07b7a5ead4a925891cb549339a70cd11bfbce7743da47f70646cf8c166d33aa99652f18acdac3658d84ae5df058935d34a19443d4e2d19d86c453cd46b6f8d503c8a6c9b8b2c6ea640cbd6477174d146f58c229769c1feb1bfdc0cb7fa8ae9b37188d9d60c651c6e8ac9436ae114a58fbd51d96e3059ddb7c538b5dc8f5d8ddd6b9557b)
(pk 8 29 0x5500e4ef6b2829ea40ded5d0ee38ab16988a6701f4c5d0cef337f7aad445bd9284a035012e4e67f9aaa6acbe70154e01f074eba6acaf56282a356ed7f3ce338a66733d1353c558f618fe1b076949f93806a53abfc094c0a09255d8dfc6494ec7e88db4c67ab1dc07a6a204f9fbeaf2bcaa376f95e361bedf7b75a686fd4541e2f6a97348ce55592b89652298cef6b283d160729f5794eefde8de3a80cf59f619b633895358b55ea0f148aa98be9436369b470be975a9cd7a8adea3abd84b6436a71b5ec18073711111a6552a2266e3d835a8fe8e739319d9f05ad33394fb40f5177d27ceb257a84a54d3949b526d155c45be749))
(br 88
(pk 9 28 0xb46f1f65aed88965a968302622d3cb571ea86c45678323e95018dad404ecfbd71b87d056c3620d5a1b3747f4562ac5aa5988a0fb403e27bb908a5a6d82b0bd9e5e4a90566d6b5e1a5eb89a4d9f424c4de4368bd749cbef3192f74ee356a598fe921524e7d7993f3ded4989a2cda4b5c9762ad14de6d2e17479b4bc1277517a2b44cbe7b04d9f619576bd6bc3b9b5cb16fb4b18a4e9cdbee3b9edb54bcb1b657bdf68f976070b446986d6a2286cfa9f97c5e58dea53072cc1ab5345d578a14de6cb67c7b0555da3b368fbd4a67b5287ddc552a6d2e2ab2f5432e82aa9b05e994f69bd9727c49511550d4a2d5170074e22bbe06ed5abd5961f5a178b4d0f0db14345977a3fb12a8d530bc93eef112f80deccb0999736261b66dc658d1e65dc98f4f21eef527d6af55367c7a8faa0d719bacb5e878362f196285f88f7ccf568a01eee555d91e55967b79b574e4a1780e1f44b19d2424a7c46e8ca9652f2ccf5a87d251eb1556bd69d162fd60d89237c3711a6af6a8a2be3b831df2c3e22fe0fa6497b2d1140177ca61bf9ba6c012cd5ef714cdbd97d8a5a1b2dcb226af1f3ebacda4b4594f5d3ade61f07caaebef97207c529)
(pk 8 26 0x14cda75e6c554b9599fa22de455073741be7126d15ea940e2f79196c68e6d6f0ab27cd9d6a74d1a28aa6cb5d6f71788b765ddbe29cf6c7b2c541e36b9115d693ef7ae82a8abce25edbb5be00ae5345e2285c3c338c95d5eee1fc5c2795da512c3bc6577aaf4efdf2df29dc6572ccb5962a3a2f69c1693ebd2df88868654479cb9026716eaa79c6b4ef75ea98bdea520c80d6a68abac1e2925)))))))),
(br 116
(br 172
(br 145
(br 97
(br 163
(pk 8 24 0x37903847d530943b3e0f59c28b693fcbce88879f1779d96da68b6c254d0f88eeaedf42e45e243439cf5e5a55657370aab7ceebb2ba3577def9f3fdbe807dee384c7ce45add84431c25bc9e69345189eac570c552d9ba82de77b3f4eebb14627408e7164fd85562bbe9beaba99d04af8bcaad6f89755fc76d6536deeb9d27a56a33e5d7c37315aa6b8dfd57b0c7fd92e7739af4b755829645113a2692fab98b457a738b0be755e5bb0d345564827fb2ceef3edcc4db086ecfab7f3996e77a77e01f3205de8dc0b9f62939875bfa69a4eaac5f875ce3eb7d151b07)
(br 143
(br 107
(pk 7 22 0x631ac69d9c75daf447d923e22d9e834d91c8c5f0de51eeac8e35f2839337fd9a4c0e3bed732813bfa2697f8fe5baf4e60395cf658c73eca271fd7a5b98c8f5e1ef11a63fb31499b79f1bd548ad37f0c31acc7a5c39f8aadfd03bdd34becf8cd8647598f596233e8470789c07bf1e9cc33ecd5e47198d2f9fb5fe5d3)
(pk 9 32 0x1dcb5b06bb9874cde61f5c1813c5560f5f8cb2bfd76fa7f6ff08ea11b49cdfd358324e76c84f94d44b727356f91e51664990361858dfd99a406a5353e65a27c6fec7aacfedf963628be94db6b9e738f6c1998c399033e9ee991279b19fad4fe989f0635d7c380c34bf33e506b94de4136cf835eea6b27b059de0d5eb51f58424db04cfef29325f46d3f6217d418e3cc99cb614fc99af7190e76e699674827a23cca1c74d68119bd737849e78af26db3eb330c7adf466f75ebf65ba4cb32f8b3994fd9f696284afc1c8e2cd566b7f57a1e8d871ae4e2cd6e7331bcb7d1cfd73957ce8a5f3a8ab3d931aeb7f1f6e79cb37c8edb0eda3bfc7fe97ec07cf9886b3e93bf18c73621c691dcc3ee7e7a3997d3cc1d7923af973eb8873dc36dd9f014fb0c60eb31636dd5473439d1acbe8ac5143db755a05a2d262ff0ed9b314dfbcbd718f9b793f693a17e4db61dc30ea6d9edfcc97))
(br 159
(pk 8 23 0x2f25d39e3abd74567bbba2fab2c20c799d47afc58d0f2fe8efd9858bf66beb0891e4cff50eecf0c25d7321ee70bd8713e7eefcadfde62fa9d497deec3618e2b7f514b1b9e26f895acecd0d6731998c79a6d8b7f692b1638771a5fc8f9f8aa2537b09dd477edde47eea4d3eddf2a97c7539efd9635e48f097ba3a08347b9d8ac66c4f905857e25d4df39e8e21c74be5fdfb3b639e31bf64d8ad6f9ac5b234fcfda3d7e2abf62339afe98cf687d05ee357cd39ed2563ea7f323b6da8b096ea2318c3c2ee2b1a05d79cc0d1dfb4588cdb39e474795)
(br 167
(pk 9 26 0x3cc6d9634df07bcf16fa176f4fdee1e57210bfb78af89c93c5799fb5f4c6220f6dcb9e78971ea1c8f096ddeee35cac6f5c5f07993cc0fce3bb767981f29dc990d5e526ab2647fe5d0b3588f090f0165fce30b85aafcc0b37f0fd34a3cb9ac4a7744e12a8a01ab1ea23dd372837b324efc24de5e6930dc4e9886a7ffb1b6f74118bcdbe825bc43de4ed97dfb06f28de0cb979413bc71a4181c87479783197b8cca6f97cc6d4495a9d1fc936b093321ab9d2498feb535b9ebb06ac97ce78febfe516be63e8be8fe1af5cfb028356af5ffa3d5cebbc4f9320e559ecf3592f8fa0e44e354ce5eccf33994daf18e39e6263f38e65972c7fd964347db9bb34711a9b941ed22c47b4e7f6bc6acaf4f373c920702e391ff6692b91c1eac7983b94fa54c7bf6a69f834ae1)
(pk 9 29 0x176959c3a4c59e177f1861c931380fceecc7fb98f6fce996149c68ffda37f5f8ff1718cee0d26f9710e9937cdfcee0709719d2c659a7e69177b691989ba6fcee599095c59341ce81e8619ac64d84f80e51486139903516735a96e6dce23ce7c72f21af4bffb33cc9a77ce1feb315a4c790ed86b09fd7ff2b750fd9a4ba618753565d9924baf2736921a6fc3bf676647593cd24b8bd347b67c674d1621838b305186ab02bfafdacd67443721de424bfc0b2655a4f9449bd04baff5e537cd634179968af4bd1af34739fd430e7c724fa906d6fe4fcbc9fcd5adf94dcc5b1721f9c599f76879df9fe75c6b2412cc5edd4132c78a61925853a9799e73749bfa123e9f6bd02af2b5438be9cc1e25e9b57ed3b0cd6f5c0bfb14866d8cde73f28a2f2c69be3b624c392110483627c06e7826c27a4c95)))))
(br 122
(pk 7 25 0x9ad5718e4925987a35eabd8475e3dfed7e107546cb31e8c62576b242db967157a08d5f85b739987bc59c75f8f81337dcd57734cfc231648cbce1a1aa4f3febda77ed357e6cd566b24ed08c6f131657a68487d849293cd6ab44e87289bcee8b7792c42be0f)
(br 117
(pk 8 22 0x25b5a9eefbcef76d2485c3c8424ad4d9fe689fe617bc46e07cd105ac42ae1b3d5b728495b7705cd9f293fb03d791b09ea58975e0efadbfc0e3d054c9ae47afc6d7fa6f9bf64dafb21b6d2bdec67f284f30a9d56f931430cf0b070da495e0dda74171f7717ffb3daf8cf3687c36bd85f27703d90f46bc6698bdc53f159f9a586ceefd95c378b0c0e5f434c53cdbfb5f6712c6cf8f4e6679f63772ed7b85ddcbe1b0736cd6124a96723b94cea688234c7e43a36771e8308ff67edae57b4586732cc36331e9ecb1b09c5e0444baf93f4d768a99663768f63684e5535fecc6d8aa6ccf611981ffd9056508e91e1097de6070d79d3f3b341fb7)
(br 107
(br 111
(pk 6 19 0x16da3a56a24b9e259d8de734dfb543e35838bc2dd99a59f70b66e7395e61d93da6afccf424cabe2cafcb2acd693a2f94367d)
(br 146
(pk 8 24 0x591f56a5fab7f375ce9384fab36e9af7133ce63379d4f16c47d9038fe1e60e8f2a5f34df813bd2d712cd94e753f75027cbe2e774823f9ec0e7239dd94f456af595f8febda66c365ad31d5560533cbed2bbe8a3fe6803a6711b76a055edfa4ed25f19bce414753f0c4d6b595beaf56a7d99e3377f23c723fd764b2db4a2c0ab3298d9ed890c8afcc5fc3359cc31e945bbf8ded3a3c0bf7536931fd563735b0c8cb2b69a22f15fa4c0a49974fcbed2ff79cd8d34df565c33ec66bd77f23cd6d28b59fc854e604cd8ccd779c18de1ff273981e25f45bce2a071bafcf418dae053990cde073dbcef32da9e3d2cf54227bb3e66d369459d)
(pk 9 31 0x1646f0389e2f7aed20271729c0ad5a73667253e8a04f8e6130e46afcfb0e4e800ddacb4e5b0398cd8de3e91854dc59534597c5cb62334ed99b038f5a2335a8dd9f6a8ef284653734fc5dfd5e86afc2e6dbcdfd77af54d15ad4e41f6f5166bb4b663767ca60f10cf1d119a413e2a00819b2168b3ee7853623936429e5de13caad25b7288cb368af47dab04603d3375679b15cabf62ebd1cdcad9b4a2c36342520a2c4b11bbf7ed167c75ac20b136cd739a3a9e9979a045e6c2eb4ee502aacc6989446fdf6629fd9aac3e598fa6bafdde8b2081d65cac47335863b30e6f53f44e82c791ef30d787325f87a3668341576e506ad8fa3ba3e8698c31b94a8f6598c3cb5fde56a73ca7a63b31f47fa13bce478335df28b18c6bf3679d997e93231f4b67663420f6674f60c636994eedca6c063f9ae0f9b80ad15b95b191e5e71102c47f4577935c69a78cbc98c67da9669b64390349a9e67835ad6afe9aed51fe543e9b0d3a2ff5a918fef394c6eb5bf0df29261c8fa68546c58f3c72e391da446e5abaf)))
(br 92
(pk 9 26 0x14b296099bce8a70b0482f54d5fd8be04e1b3f62dfc6d781612fdb0c36f202d5faad1403af3317c6eac2fb79661f20c70bca73d9dfdcd51bfe6c8ff1e8da49aa6b87c1f36e51d07074bea742d385e3ab955826d38cc59a4997f26abd90cd073376449ddc3cc3f7473ab1fd6a373ec0f77f44370b2dc53f9c25b5986aeaf32c261e1fd666bd7178a77db447fa6e19340d0e034ce5c729636d70ff6a618bfce28bfc2c6342b30d5dfb12cde8735c8ef6b25c9965ea9844c4dbd7308e8a73ae40d098a39bdf2d5558feefd7979358ffaf79ccf63c7f59179be906f3764a709f79c668e87493545d5e421f3d347940983f1c273978fca67986847ad507230021d37b95887c13a586d1fdca6e65717cb84a1623018ea029fec2be812ccc5e6816b1fc83a4ee2088d4ebc5734c7c3024d9277d9cc7a6587c5cd7d12084bbc81f8e05599df1eb586f946f661cc68abe7d88ebf9668d907ccc57345359ae331b8d0133a6c9afdbb81c1b1f03e524d3693f6208faa8ff2e1d47b4e0fdb9b752c4a42af8b)
(br 121
(pk 8 19 0x21e39095ed3e1624fce95e2e6c8e37961b69f8d1611908f816531b3a6db0b2c3e8b69dca41f706cb9663d65a4e7fa98fa16815aafc46ab72d7a2ca96a12d7654fb5581d9f1ba1c3ee5625a869714faabf2f1fec259afd262ec47a2f1fd96b91d219a438b52e163ec24ee9a3f8beb551067981ea90f279cd9f01f48751d5984b29c6f0b4e4dbf0754cbe2152349)
(pk 9 25 0x368e1bd2d1349f5850e2f79c7ae51fe363e47cb02d08934b1ef542112e56a9bc31cd0b9d47f0f0921e356383f441cc51c0f6f4daf3547c66071a987db825ecde4136deed39aa5ecb0be217022b9473b2cde072bf9ae126f7bad419b02c5e59fc83d9717859f42b9475588dd2c4ddb86cb9d25fc0693379b7aa2e872eb89315ffc9346ed709616473dacc931b0f5a74cf99aecf8ed8afc7d074936ebf4206bd834a765b5d357f5f4c33c1c7d79c36926f16ffb57f7f0d9241f1611e6c4731d783d4f37bdb559dc7d0c6a2421f7f60da66de686c1c51018e785fecb1e8d86dbc0e2bb0a136c9a744e7ef9fe6b883553cdb559094e3e8bd7858b1b2dfb2083d34851ddf5f0f59677210b9d0fb5e6df7f1b74735d96f952c2f5e35566d9099665c71b3ba18638126ec61d6f29c0f76124c60f4d8b11e1b1bca1b95e36f94735c1e354227d9084b53ad4425dfb0bf7f1186e986eae4fda3ca0783df95)))))))
(br 130
(br 117
(pk 8 23 0x336208e4752d5355bf6a7b457a73d6b8a69275ba12fae47f1ee9816088a66fb7031c839d2d65a623451d1c257acc3762d72ec3084da2669268d1feb67302206e9931af447fa12cf11cc87cbb44261d27317869faf733d46236196a7eee29ab814e6bd4c99e1a0dbf26a88ff7e8f66fe0de531168b9ddfe678ff417be934af2ab9334c89861ab30cd7c2ea7b69b0b9449aa6f6177717d0ca6ae256c6da3bdf937f684e81657868d736d388bc07ee35bcd462f7f8ff5ff9)
(br 107
(br 96
(pk 8 24 0x4b3a0c8da3b48f57a26e5d1518d3f0c6b7cd6486f94190f49688ac9afef82d4769ef84b8540d06a4238c54e39b41a934e48437d7c8208a39cb328352156a0437dca3667904856d322d152121b9694e51d2121a27825616e142a75eecba1be89c4b49c2b394598ec2af7103ef372dfa4e5b2835cb30e1d320cb3cb26945f1be42d2812cf44a91eb972b49ae068eafe25a686fbf671abd39cd23a819ae5c4b613dfa15927f321b2c3f4aa7e934caf2fd9346dee9321c73be2acfad3f68ad1cfd49df95e37d04ad0ae3539639cb3408d141aad1fc5bc50ad76cf66cd72430c9fa2d4fcc6a52125011625b2d18dca4293470df68a270d73)
(br 176
(pk 8 29 0xaf65c77a9594fe9678643d2d0265fae3e5ff3261b662f32ddf899972716cfe6bafc83343ee3d31eae5ca3abc8d88e777c0a29cdbf2cda7af239ad6c5be513696fd16c948eef9b1041e216d89b02b0dfb0b7f3ff2ccb3ec18367df7eca16cd8ae7b619cdfe8f6fad38cc7fde41befdf9969d749c0a7367c6e2e7a435cba0234caf61815662bcdb58fb4d811020177d278112ccd177d7f13175011572be222e95e36bfe501358dc62ea2f7ed0ada70babb6888c6b9255a222009667f8dd6bdc5da70c8efec6823de9318e3db591e695f138deb935a387b34960e89e8e58cb33eca2b8d5cfd729c8af3cc797ee398c5663025a579d2bcf4af599df6b9ac7f8e9b7295)
(pk 9 27 0x19f3af957f178262ea519f72cfa144cd606319fa18d6c5781a9bfc3ac2bfa6bb2e3bd8393b4b1e817b97b3642a6b791ca9695e477b230ea1ca4e5af66bb2d7953dfd688a96788631fe009b7f18c8529d6e817b5db0df1ec5d7320442946f75e0067e31e90225bb09c9e51112da21bd32be15df85e5ff5e85c33120a057e3a365b39f2893a9cd2514b59874634f25a13dca1b2534a15d7f005025f2dc37da286b51fe4283e2a6e395f49856f268bec8f564d00f2e9c9ca67486a174637b147a56665928f433e1485a50ba251ff794217e1d56433453e823aa63daf366598b33929bdae40885d3f401258b442631d1ead94c74434a71df895328e6c7f8829ae33667e9aecf9a31c54720444a009ed7e43a7106d0f5e3fd6f94313bf346dfe3933d4a7e90a275f9345dd2e52dc8c5c832e35a8bd3f3dcd1ba625bbe58ca6a729f269294ceb940143570e973b2cdec33f556be6b7ec6b9a5cecb3d9cd6b100a2d5b7b8e62b312741538b48c9a863d928af7f)))
(br 97
(br 96
(pk 7 22 0x9f9ecb63d5db150c84f044af63cb17f5cf6498c28ae54fd0afa326155b87464b9889fdf0be5c32d1427c7a3a2b76023117ec36506ba2462bdbda5fb0ca1639daefce8d81a38a4632dc31951186d7c3ba25ec0bf688aedb6353e1b1d36d132ff1439cae612fda3aee441d2eb31bf2cd38dc240ff13ae5baa44ea7fc61904d4a7ea224af7)
(br 176
(pk 8 23 0xe88fc4d86df6359ebf67a9bf2fe04efe9c738565dba61d59972e73fd1cb36f26abdc64d573bf8369da72cd177f2e88d7be82b52caf6586fdf7f476695dc67b13c7eee413dfdef8278046f88b4e5ebd91a975692cc7fe138ba171ecdb635fbf6330c8ef2813f2c2ce6bbe88802d38655dfb250e8c61f65d0ba65894cb3a370cabd5c1665bd89b4d7949acc14bfee7729785f9daf2d9663d12a4e368eefee5f714b2b8302eab95fef34b70db068e9a3771b2e95d73f7f42b72bb825d2b8c813ddcff1daf5088b867ca15ebc2cbd856fd8fee277cd966cb52fbf95)
(pk 8 29 0xc42f39c46e6c34c66bd44cb7357918d9f4996e5f7b1fe0c61bf439cc86a5e52f5778672fb9bc319be06bb2e170ed9ca0dee237b5ac75e87dafc0cbac6b90bcc98b9504ded8cd86309a7bc4e6d8c0d86856a516cc612ff2f8f8957a5edcbdcdfa41ae05a4bef62787f9777e732e6f1293fa63ff0c5f9739bdc4abb533674a6ee5fa4ea52dbbed2c2e5135fd1f4396e39032e5ce7a4fe96255ee889b7e12a5611b04c44fee25d25e0956cf6af4fc3ac318d5fd88651390e98bba6ee6fcb14e6aec311f8ef6b29970eefe8152acc2ed6e3344c5e20d51c161942a04a7d3f7ed0c3abe177fa96cb5295)))
(br 87
(br 176
(pk 8 32 0xf06a21ceae3033f46ff913c7f2ce3bf68564137f9be4764169d4b7ae0b2c647b4a15bf6599fe545e5f97532bdec5b7d8e85e04235bfaf6b2bd961f3d21c77948ecb3d9294da4a60a128ff0b6f511a31d272dc86bd7f4fb4447f35c2e945df12813e5f7c8eab88215e3549da4fb623ee04a95eff35dee3fe38266f85decef9fc7fad8fb0615e50e929b310e52bdf2091e7b17d7809c2780adc61f2da0413eef928894b365bf67bd2e2ca30866cd73fb8586870f8e856681bbaed9ecafe5059356c2e894dfb7)
(br 96
(pk 7 26 0x1a272fbaeddf3dc6e94a5574d7c85d95211c91e7eadd1d0d527abd5fcae4f23be89ec2a7ea690a95a51c7e9cf7c4dd1e51fac35f2e215dd66622f09efda384adafd851dca851ddad84e3b6bc8ea4f2e5b6eac2267bf68897dc6a584f7ca885cb97e8e51172ddb1448cf725)
(br 192
(pk 9 30 0xc40e8bfc1eea1528e588970b0bf93cb44542365aebbbb2eaca06c31356c46319040d5e20e8876f6e2a11abc5d7fceb85b12d6b3ae6b8abe596bf518fef755e5f77e06a3be0b2dbfd7f17f3dd598217fd18135abfb6eef82c31b45b757f379637c82d5eff081d15aaf4bf3ae25c5fcf637a8d7a3fada9cb313d648a50ee18a8bf45846c85eea39ccfaf7f873dfeeecb59261875f988ba38cd84f6fd8ee5ef9659ae4784d18ff174d1efaf44d2e392165d598fe615f572bc460a247446c9e55fd2782d0352dac9028eea30beb68ef9658cd0af39ac453a08836543549e0b156102ebf8e47747658cd9f2fabfa6f8a91f44cf178e4de064287af14e46a52ca0aab0835e9e5fe64bfa2fd7aa3f7252d5df409ad5fda2fd9b371a45b72b8575b2e2f1d1c8a85d1fe519b26a15054b37d13d7a6b985466bce7118745dac36856aee09e160db3d89ae3a63851d7aab5920b1fddf2fb44960148d7aa3bf0ae5cdeb316ffa2dbbe4a177b51)
(pk 8 30 0xc647a65c259d29f77d4b002efa688239094d9396db7139c09abe98faee8ca3f9008d33a888b627aee6a38266b908113ba9fa957a4782c725b1d24e4b5326acd11f714fa3cb7b3dff60e5ecbc009a34ca83af639288fee561b4e2f35d8a2268e59fafd929bc7b2bce84aedca9119a26250b9b0321fddf23e57b4f5d48eaf31bfae735d9ea30ea0640d4734f3f4d73782e25739b1fe382577961fff62f1ae2ecb9b2165bf6544115a52fd6abbc32ec3670b35ee2f1728c1ce2971d0a7ea8976de153a5db58e4848e7af12ca7e9af8a7c7ba9f1637f8941fe55cbd9bd5e464d19ad4bf5b80f0b3e42acc1ff87ee9671c85fd77))))
(br 163
(pk 7 28 0x689b7f2cc5c157a9905abcfd2bd05ec37ddf106ec7b123f8e64f259b455f162cf10e65ba15765c9f94d2965214b335d362ddd130a43717a73dff60fb143a4f52af2ab1d1b57b785f855db45a446dfb5290a82a2528f65397230478b7d48b6e774591ed3989485e690a0c7f1fa757612ae2508f2c22c4b49047544cde759e7b81f5fdba6d3)
(pk 9 31 0x292c6235c8756dd0e2f5d9bdff355e3ce6c4c6f344a27b9ac68f91daefeabc1ad5afa513ba417bcd518de6efdae5562935d135d8ed4fe50ac7c87dc63b5e5ee6b578d14bf623efe08deeaf7f895fb5da9c8825cd2469b4ef94fd72fd8bc2f11835723839ea63eff2ec18bc1f7dbfa1adb9066a266bbd86f5d9edb194f95d3f1d891bdae2fd3d1377c5203236dd72cb026eed38bcd85f2bf8d9dd20814523aa4db767c4bd2512b813a6536dda2ef8022957896d3963dc4a995dddfb06913a0942a44ee89482298b23a6f2818c47d2d3fca16687558dcab95d91dbcbe47027179afbb71048c76033a471755d94abd9f1b7f971cc2e8b15fd727e3476cf3871986ea6f74ca441cd1b3d077e6d38bd263d227cde331d5c91e8b36d1335c099b7edfa105162e3e0b05cea255dbdbf62f1d0b8145ebc8d379e7f2170db28df1323d357acc04cd7178f86112acdbfda773d651d485f926bbe468e7307f0cfe8d14971ff4d762530c4afd8a434e9271b3f46fe813b9dd618a47576250311b4e7a26c7535d8e9868ff3a2910df284a1ac31d5988f372c20971fa6c27a968efdb2c2eb38b06f354dbf1))))))
(br 121
(br 122
(br 131
(pk 8 30 0x11f4f782419421979b3e12f3bda4d6b0c6b7f8a31c8db49b163dcfc4d5a5c7b37accd2250090a7a6124ded7a853677e0580b2337905b576e154e1bc88f776289848d27905dc9f8b4ba44cf2c6b9093beb9235db129dc17643bd68fabd352853737af8f6379dc2d669637b692c93297641cd2209e765e7659082c2785e2e685c1da72ca2d6ae42f3f04bd9e765904f64b29)
(pk 9 33 0x368a40ec2e369c5a32163123db2295bf63212196e67a9607213a1db1a273ba2577b3e6f3dd3cd9dd8b20e126f9f9b40e5a1703d948e18de013d9094884c7b4fc4b2beee262d2ec1a88c303472e08c525dbc0e89df8f3c3dc8855e6b49e8ecf9bcd996eef772c96ea793f2955852237b9fe59a4c7d5cbceb406130944e68ea3ed4f0959476c325140d0561e4ee82126bce6cfa39348da749e0744e1f56aed7e7f97a236d0979c82126c81d4e2ebac6f677e4f0a446c39a0900965a91feee1180ef6da2e9223be9fd93663f6a4f0da0a6bce6cc9626e13fcd4b4ec22595754456a8274724b6bce77c8cb349e77af04b21bcec8ea06f3b69eeecb93527ac9dcd4abc8894964966d414883241878b10846f617da414d6f1280c8349e5c0e42775ca7e5a41378966a53517df882cbd0fade25a387dc4fb29ec61dde53db5274310eec43a9ddcbe12e2f2c431b1bdade6cfa1d268e20bec0bb91b87dc4eeb2c318846de32fe8dd8a478969f9dce6995d9a7bd16099a846942d1bf2fcef42be5f8272257bbd666183884b3658d9cca7d8457e52b7ed1f))
(br 117
(pk 9 27 0x2e6c6d07a61a6d83795648f35209a9e3ab0c0d9f07d12c49dc9861b65a7a658f6846591b48a9dde1a5c778de5296360e77d6e2163732499e47b6344c0d721a070b24cff2fbdc925a89cd0eeaca04be5a1d748c7a1a6ef4fc5e21484ff2cf1af0bc1924b86b635ce105e6a7153d3f06bd8ea6159a6e32094523c13619a79ad8c4a555ca88b70bcd869451d5caa6e344caa5a234d77168eae50392116fab9ccf7997dd15eba1429f2f73b13f8a7e5ceb43709af2612fa11f9ccf0c98b6cbe761ecca6f8b493a6b22586faf2f3a7520afa7ec4c6b21568305e3a8f53326e525d15584d74f31599325ac4ef3ea11b689c898d2fac09baca5b9807a77e12e7385ea235e18efc64425bb9220b1b1a01e9ad0640fca1081868d85aca9eef17abda4fa3bf128a47b3e6da6f896a5a1576ddf61b08dc6d655e777ba9f3f1f)
(br 107
(br 106
(pk 9 24 0x1d20d796bca372bfbd1d9657c451390a13c96d8ca2bdc473d791e89c56ec3ab3375c419e30bdca514b82e919ca1b5d86d4e44eff53e1ba124f895fd4a745f72828bf720daec6cebfbad7d13b10442587411851febb2188da765b11d552ec43c4747fc4e921264eb37b00e7af089eef2d73a39765584411178e3045a7175c8bc5d0d8ef291ceff3dc89c56aa177ba2b51413dca67b08b3ec352cfa35acc68b31fe551501ec75ebd1275f884f363f7344427d28aa714e9109f0a5794e9d75a84f7b3140a4892b967cb343177231cbb24af95624957198da95ebe1a12d7627892f65dc6a5db3c5adc979bb2227571245997658f53f04dc672a9f45fd0af62f6ea93caa728eb0d8b4ebf29f0ee59118e3d8eb973ddd782ef646b41b9fafc3d28a3224d969dc653e1bbb1244985d8cc46ccfa7a398accef15cd950df287b2e75d608db31f1eed9a121f3e7b832474b06ec7bdcd8bfcabd456cfafcb3b51b1a2757222f62ed389293bb75908ead07)
(br 154
(pk 6 19 0x3f45c4f1789d8c71795ea7c0f235de4320dd8db3f76323cd0d918f776caa579f42e7b3d15cf74f0fa55072e704c7555b3e4383a147a6dd287d11a94a95e367b49f3f)
(br 88
(br 110
(pk 6 25 0xde7a92d29206872f84bbb0f41caefeb8d5e027e39138fb3eeb619f4ab67819af4233c0b9665d55bd9fe24acc68b3c685992d7722b5)
(pk 9 27 0x49de8f22f4dd2a9ec534499b89e6fbe1903bddbcfa02b2c62d810dd1658d030a77d5c15d4fa6c0d7e5749196bf62b426164acfa4923125a36a159faadc62d248da35039726a1e4420ce71704cb5969fb17b24eb3179887c95979bbdc468e2e09e0cfb8dd586539c19a7a4aedae4131e89254249b6a8187d450da10279bef801cb6f009d5c494fd1dee424995659ec57555c28262377d6312576efbde4485488078a48690cd0c1a81128a02292ef9dd17413e44f66581380158c009704f0139f4489bc4fc8444909a9ca78a2a4a4e630ac3009c1c9142cf81598924c6450e42a165c567b8dc928e49e3d9f5eacc23e32586c199ce02b1bc7d4f629fa6bfc02704c09ad13fc78ce32487eecd565c7116bbe3bc937be1febb23a4f197c545e67bbe6dee62bb719c66c93cb27f39c93d34a835fe1ba57bbbf720ba940ac4347d816597237cff5db634777dbc1b20a9485fe1c8b3d6f0ddd90a3e2102b4569a61e21fd377a9a34a786f811a29f0d350b9626fe5c703433265f57f79b0d9f1ef1935967bdd9087fefc89a2b2b1eff13c89ccf2f6fc85223d3d9279f2febfbccbf7f91f8c374f3df0eacc53405fcdda8cb8ec57aa52159e2a63d248542b3af))
(pk 7 20 0x1e702aedaf5a21bec32b927350a4b6c6366f24a73bbfad4b5a7ef86192fbf5e4595cb8deaf30ee4869aa706fa14d61758f21fdc1c0cdcaa81b4952cb55e9391ebcb3e93570bb7bbf90b0cfa618d3f7cb9175eff))))
(br 97
(br 143
(pk 8 27 0x533416f5c463e8ff3b827865158a954c26695d5e7db8c8f0929f3b8a79651585b19d3d73c95813913d7d29362b50629a4418dfc30b78309cb79df8f5d8826bf28cd31ef9f83ac3f28c4139ab367cc79dd6435a56af5cd813071dcd2255e575297a46528394a2343075ed5e6d95e1329f444eebb5cf4cc419073e87d37cd3be125503bdd3fb28b420d44d7e915323dde65b1063be193566bc987eee567c6c0e552f18cd26e1935dd7e36e503a7f1c28f18be90537d961a2936d86075952c1345803c3f2aa9c6320644bb9c6133f155df5911a2da434877f9664277e59b67757530a5c6cb04cd99dddf17dd9265d83b7889e9ff49f8688c07555323dd8ba2cbb96bcac391eb)
(br 131
(pk 9 26 0x28dcf79e776851f4be718fb961bc6a3ff94cb19227b2772dc43074586e8ebc97cff04c32994df696167ce6357a27e03bbd0f13bf1116fe2346ab259a64b8ef458dc0e1a865f4cb0bb7f0ba192dd7acfa350afa239765cd6fa0b94bb7f533ed024ce3cb31d81cd7d0cbb7fbc979899dbfe5813cea898ef94cfbb7f853b7f9f8c8470bb7f55c71661d708dc75df7f7cc29f385997e3da9796977d84beb2db8731ed2c20c5e46913a68706acc37072f25d6a44c5f64e5f9524e3eb0868bf29a454ec6d875878ef390e2e17bf02d66292b9fa0acbf071677a1704f8faa789653f438af4ca205313eaef2c6b3fd2779d0e0e4c17e12b5e61d7aa659538d413760cefa9a5313313de50e860babb07179e32f22e99267da41807ef3e8740e9a9d48facfb4e19031ed7d64eed23babc9cd38a614878b420ea9fc388c1d7b5dd34158fbb9c84cb2a099eb89590ec5874bba7861d2ee591)
(br 119
(pk 8 23 0x1934542b761971abc51bd1ffbdee251c6a2aa0baf7129be7e342c6f42212a94523d5e24120e5dabcb877d5e16efeb944e3424d98941aaa42070ee16b92ab7c9e5f093cb84f65a1c84ffef2b84aed1ce9a0ebd7a277b459893f6fa9a478dbda2d13618e6342794551546bdd159630dd09171aa5fd348b2e3bf5e411781d72c487bc0daf3dcfccb09bb2927e3fdec2be88079fb2d0e410ba088ae07c331eaa195daf91ce44f96772aa18b703a9f0be59a44ef8f4910dcc4579635b1d3)
(pk 9 26 0xd98265996e5f2bcf40de79a596f318726c5916afc22610726f78a29eeec395c61d48a284dd5053373818bb432ee3e221e92efce7ae3b4ca4d640cf4df67e24e391c1a2d760b21266725643f9c829fb79b2e7744cd38fb1a47a263256484589f5e4de368e593b135f7260966c886b2f5ce3b42af28e3a9b3378a46c76e1c6106323d8bc7d2ae228a936142187be68af1adec31370cf7ef3f23512154b3592f11909bc25df2cb2b56135a4c5f50247b4aecfb2fa2c0e6f17247943b433cd237e1de69447793c0dba9662b489976bcbf6f3ecd6ef1f6bd22bb23583695a8fbab038a264a15a70b34f16459f6aa090d21a4451dd48b7ff2e244448a8a5d7a6f3ba9305abf12ceead3a73f7c5ea5296e4aa8b7281cee465cb4a2b5ea4d27378a3347d5da2c61c6a48d2ec90cbe5949c08ef846fbfcb1630b9866fbdb25127eeec22bb60bab7778d3d9598460e03aaa12a1b076cde494ca275d955ee6d09f208a5ec39639bc82f60e0609ae5b18b94302fe29cb09e770cd3))))
(br 87
(br 106
(br 88
(pk 7 20 0xc41ce156f49e25afcff01ceb3af7180e7572a98b569652e394b9131e52dfe48c29020a6af1ad45cb3770b922ee6fbb05829ca9b1748889da8b8f710ddd976be179a96f0dc3976ff2cd2429cbaebb8d22f621f54a79b2fc930a1b3531cd5e30d8f86d0966eb07)
(pk 9 29 0x430545f95627d9b5704cbc04ed394f807850df12a73b8d22516c616408d396380f7648947bc5f6a40b01cbcbe1f09352e35db48bae7e1d378bb96bc42d79a25989e6cc34af057786d451d88755ef657b78d990323760a23576742c850594fb2ea159c6278392c07a5891573095446126a537ca75a9fa59a1d4f107adc6f7a5a738549671de90a8576c027cd1852cd5deebb1929ceb50701dee5ddc7e90a1faae0e06513fc365d5e1d5f2a0ee555cf72e478b7f71ad4ff04d5f4f3d80c57039bcdc390eb30ac986a4e8aabd1c7f02ae5772292e571813e850714e5c2f76c6bc35f8550709e46471f095f6fe9b6899debe1ed3c3ed7809f1557c37cfb53c5c37ee49570bc17f29b1ebf4367ee2e6a4fdbb0324b30b077f5765f36cb536af0fa9f00af6175f5131e075d826099f8a90586cfa1cfd1d54fb923a9e0c7d8ae6c68349610d5c775a9178496a462bc712c5735a4d1c462ebd5101eeda15dc42b0d7e89b3ee32b83a1d5))
(br 100
(pk 8 26 0x5ceab0fd28fbb195f1a973de509f29f0de5965ccdb173665991358fe7b24c0911778944b3cee65531051cf5f556b2bd249967d2c9867d6f2bd86d145a44d64929f8107db27f31774d16c6ef27214a23e81a39ad96730ba47814361b4979cff93a448b2e545512bec93b179cee87b526ac96710ba0529c512ac8aed87d4d7b019b3783ee2926ad297e24c39ddc7b3fda729d6ab25cabef1562d0cc33b85668d497296967b0195f37bc7f33f7a01e27d214d67fe58d67f8fa4a093d8faaa1757b1b5179f3bf22fcfa42ac9c7d3babf94b21b1f1a924950da15642e95c1602fe5f544a23ea8aaa90bd61b3da107)
(br 76
(pk 9 31 0x1347b24b7847a9caea520b08b158d3f3ba12e225cfd0bb8cf6349b65a75c9347c598f43cb8d89ed672c3a1305ce9784dc3f7d51bc3fd4e92855c84aaddfc2795d4b17a9434ad793492863d87a925704c08a962f3feeb9df37b1008f776ca20370ebcfa7d837943792c42a497838120e17482b25b18856597e3d6539de70d9f4ff77da757ae43ef2837f13adbddfc3ebd8f6343ed2d544d1df7618feefe69c1c27a7eeb289fab24a53c4fc6d6353c854ab55e8b9d3f40be9444da45441fc42889579be6ae4d269251f4357a3fb594a01ac63ebdf83501436eeb89e1beb50ebf7f147541a599ac929f84bdcaa9146a3ea692c1fe87c79ada2913ef49a6d57a5bbce248df13af8f434351fc7d539270d6aad4a3ca273b5b087a921d361761a51ed083f78253417ef2aab52d0aca728b4e2f0bab506c54b9ac1c2e92152aab9ee131fe490d6fbb)
(br 154
(pk 8 28 0xdb0cf2b16558aad851c82288af5b54155158c5fbc130d979dede4445ddf1f556857f61a85d22eedbdc49e75255a9547f8dbfa0447d2d5dd76c2edd8871a2f5e3554b308d1db3ee35abbaec7d43523dd60984a1cafc22252a8bdeeae1df27b6357a39d43aeb2175505ec1a7f0ee751b155597c7f1efbc7d072bcee0767d0abb5f9b69bed5459dd1b1fc1304aa8bdee3e6a9aaa5baddceb2a098bcde3e955ee1fc3)
(pk 9 26 0x94ea3b9254b7f56a0c2f27826d38bc2fafa478ee825f02412ee0d1102224dd9a4bdafa62ee8d491e8269c7ad412f7de005345cd9b785c244b160bc887daaab1dd258454bc32aeb559453db0c7b1f11deeb18ef5e3e9ed4eb914e0e098ee5e01fbddb048cf03bb87d2cfdc3554f35724535d6098a9345f864b1229aeebd0fe27b825aaee5743a44a28269a921ef5f9762ca781daa2a6d908da2d1e2bc359fc31de45268e365ee24901f9aac0e7b28df9aa7b23d96b90d75f184224bba9c2cebc013db8cee95e8404e517110cd1dc0e93035dcdefa630e1dc1c8f357baa1b47803eabb8b549c40742061a8d4c5ec85219b7e1eafc84570c6a4478bcd908add855364487179b7d65c2ac7815df65b8c855615913bf5e259227bc41b34369124dd8fb130bf493fddd7247809c131dc6a15960b377eb91213db105d9a3e928f6c23be55bdb0a103d24bfec6032f01c6a0f8d91f965e8dc15826eb2358e75b3c1b07395238850e8f0a2a42abcff0d49e5cd02a6c029b760d977587c1c4a210fda8d4ad46c5e8757a4b7d9)))))
(br 106
(pk 9 27 0x222ecba4f44dca41af35448d8beb91d2f05cbf10f85e39762feb10b1cb14e46d8c871d1b44c8589043eeb11b2c86515c62bd1ce0894509e0b218a7f946ea869225a2267f54367d6597984e1d4925211d022515847aeb2e7e8db6347387d96c572e33ba3ba26ecc4ff59bd85e1ed0c7d728f722b509ed15f8978f10e7ed8c8596a7a39a907e973ad50fbac8596e55cafa96a2178f7d7a70cf1b8fa5165a38961be56c6bb3525dc8a22aea59660b2a23c28ea82cbdee1ba194562578bce9088cc22248fd6cb156f05e440c1254e38e3ea96d395fc367daf38c5f9633c756657b78b31b052844a432eeebc0c7a7352c4b059a284b9575c515dc88afd5f771b4e278d0d4a085eec4fc5e5d4e5d7f70dc4e5dc444b363363dd54aa7b14fdecd5a590f9f02c7ca79d0bc5fac3bc6092491b4e1f508921dbb212907)
(br 118
(pk 8 25 0x107ac3e72e3d960d6f106693482594bdee17af379d1e74ca3f9913e1f5cb0b4973897967f0b8e5122f3f9b1d682dd441aaeb9ecbb6eac2af3db2c5ddd1d62f331f9f9f86e943fc12d38d9bd8f7f1e2bdda115e44846c7acb0fb3fc67e90572353ee259d64d211bae4b1abb11b6a9dd208879a5c49a40a4632c792c6de0d2f2bdeee32bcbdec4def94fbb119ec5ef3c22b80b7e42a51ec560ed97c0ac498aca5c261af09e5dc89e763e4f4221d378dde711a9e37c5d979bc371ac2eb7b95e2c374585ebe49c6bced28ac233ba5c2f85fe0c4385c926d1d85d6e5118113fb110e3c3a7507)
(br 154
(pk 8 28 0x93c7d0696004aa262f499b6b567c757c57539dd1134e2ef6efe471520c59171394bbf135c6f33eca2b089638d317743ff0bcc76a7ad4759f1e8bf0ec6bc8b2310c342c2273454eac41fbf9121d5ebf178b85ceec88ff3a2aa50590c7dc781abb3babc0a412a28a462c2f931d9e63ed3c3bea2412a5d139ec3e1e9d4388dd14166c171f4fb40954de23209cc0a6dd6cf868a9fc0d9f4fe3aa6917a217e321d847f718dd2d88e8b1fac774dc2fa50bf3e05da8e89b279507)
(br 168
(pk 6 19 0x3ccfa7a6aaca0a05928fe1f4763c840bb555b089474fe7769c43c61d3740af4d612427828fb8f08e4f02ded165f36bf)
(pk 9 31 0x4132c3e6d9f67306b504829edaa612e423a775a7558d4904f6c52400b79221d625cdb5aa048642b9cd96b7a284544eeaf47d1449492cb77c871e873966f3a6435c35d112d4a324a5ab1667b4d2e6f0eb9cd0d5e29c5383050599fe3ec9c0a29f1e93cf7775ec56ca03bae412b771447fd78d9e7612f1a9414fc6a7ccaa6f344a9d6a28a3563d4bfdeeab57915e3c4f0ba10bde6f3b4515a44962115a52472c156abac3e8767d4f215940dfe5582b2de6256abd015e6f39dd3ed7ab3049bdee4a2889286a325e71209412cd56bd3baf7a46b55dd8516f23b2ccb7d830dae596ee8c4d894ff2cc7a9f9bce87f83910ea07d601c7658ff91578f66812c59f063abce6f4351923ec9e1b0d992c5e744d5e05476121966570fb7a1eb5915944b3358a2ddbeca8d0b1df1ac5e0c75528fb1b89248da1934548fb9310fe5d355bd02af0482ac22ff472977ecb57cd2138cd86cd63e91e5e0b9b659091ed552cdef7a5a704abc8f65b55d6ee919a4cb3a1d79e441d1a5712b554f2085fc68169c24d83a6e9443cf8b7425f3f8bf658ea88d8465e97f2126f58fe413ba2aa58b))))))))))
(br 118
(br 154
(br 97
(pk 8 26 0x1272fd268767d8f0ed1e610bdf86e237b6ca7131b78e0c8ebf124d3fcdfc7c0661c57e741d2e0e3d15c3b6061e5b74159ed89cf03a39e390d131787ce6219d4fcd80ddbb161142a69fe938148e0e730f2cf97fd9de31ef4e70957022856049b2bc5836ca55069d11824ef1a4dbb2f9558623d12441443ab0e7a4e47a39cf10db21b0724fa52a27e199ce68d1e81d566224b6cf8243d861ed2a3ec655a69facbbc1e61e318ab97cb815a2737f5652fd0c5ced60579a2213dde2368ac9ce04b2db298f80e240cfe88c5b7b7f91c0d13911c60ec2ab6273871fe3ff12ac594a871ff171381b9d8ea6d81b464d6e30b1bf27f0e02afe3a2693b0cd62bbec7f2cae65b8deb)
(pk 9 27 0x3dd16a37eda7409545cf745cd275ec88c8e7b23c5b3e1e47571165536d220f1744d7c34e80623eb1d3d269ebb58d8bc240a811d2dc753f41c072c8da4f2e733fca6340f102a76377b891a2ea3af352e13a3523b58ff3323c396c0a153d4d1f6371eb08eab2a1dd67f8dbfdf83c8e0a0fc9c74579bdf3bee61bc787aef869fd563fd84ec798f939f6abc44fc7a3a1f67d7d027f9880d89e83e2c2b905eea4e07886fb54be030edadaa0b3d0df3e862fd7e38ff0256c796e058752fdf87df661678d66600c6bfd4f63e1d5677c160271d2dc174463df4383784ed6ab6107308ab1054dd0e1bdce359f0be888b093d9380d8457d14fd4ce6912dc37ac2a3581f1a505f2e0e37488ccdb39b4638751d1b05e35a22e1d8b061d713173d4cef9517c0ad15385709ac6b4597f1eab7fd7fef))
(br 163
(br 122
(pk 8 20 0x1e04f0d349a4677d68eefed762c91bdc6f0f15edef663de7b8df1beec42c9d6e1b83de8de1fe8599097ae6f0387c580e6f625d838dd8e114fa4d7812e7a798af71e0635cd2ff0305dc2bb29e7a4dab57f03e194f2fff4076517e4c9abd73735d48f50aab7f4737f91673f0a4c935a066d97c4fecb0ca7efc35d1f0af442fa662c0cdb49d7a6118c3d6ef3971a4765f6fa67c0abc16917f40d649a5a128b69059bbac1bf5e2628b4caac7657f07097d607870e6134a2c766e7b308383cc3378de1cefeb0dc3e1607b985c3e0587825bcbb06d721d73824dcdefda27bc984b4f66d8b68f759a9c4372f81c81c26c1f379a719311777e7a5)
(br 97
(pk 8 20 0x7b938755407ada1f096308e690223bf17ebf4c9fa9b797e5c7b37ae694872dde707b3e77c7dcc9a68d3155e51311b0ae5e715ebf7e125544f87843e47a26ef1711fa212cfa9a1d7a61c31ff795f9cf100fc5651ba050e5f023a2f71fe2c68f2e347636f05e7f7e0c7df12378ddecab64df584ff4cb0d02fe814b68e70f84f5926b7a99ceec731ffa47fadbac259f34de5131fcc3865b9d6bf619bd7d6517ef400bbeec87f3976eba58b17c5f2aa641379eb3ad86bd6becdf1fc5393c0bfe7cbcb0d13afd9fafe759545c741e8d50ad5fcec0bb84db107)
(br 102
(pk 8 25 0x17a0e18f4d18cde2407171b81e13bdb5f44e3befb082c75f7c319ba974deb240ac261385867b09bd7e4fa212077b6bc8daf8cf3b48a2777f05a06ac205613dd8cf2bfbac4a44163702b09fc2bddd58ae0711a222ffba37f4882c4b5346aab5d80eb7bf04b980c75abafa06ac78fe93a4584e578dd035171d611dafc9152baec934414de33d4aefe2a1be81ab09c0a936111a2720b523ff7cbbab059ce8445739b1e52ddf9c7ed85eebf5f79cef87807df3a091f3ce7aab7b3084a657ee339a4e57698b18f4cf7d0ebd1b006ae637f592a6ab03aef11a40aefaec17a26dfd5fde731e377b7b66975c39871016fc992e32ee900d54dcd56ff)
(br 67
(pk 8 20 0x39a7bbfe2cc6ef8fe1eaf533ab24d576dda734e3a232a83f55fb05d3fcb99e2e80357fa9bf6af2ba2c0a850225f3523fd65fb2b811488953aaa1cdb39bfa06bd5c8ab64efe89fd44e557f814cf9ffa47f79f0c37458aacf028aae7762f9ae29f8707838ff79f1096c5a206db97cdbcd006b764fff68beb0c60ba1fd2bb0785c1d646a62cf3e27b8df637ed4cd5eb08cbea6fdbdde793a5)
(pk 9 25 0x1ee0f14e99096631b1fddfd293c077452ebb01e63178b0c6db07333d8689cd11e90605d9aefef38fe5f44ed8d16092352bad5c377bbd703c48630708f5f54abb7b38c4643970b87d903cb92f880991aa8eb55fd93f3466bf6b22369dee93c2e9fe89c174c0735725540bf6bd626dd5f4824e9739f1fe2f39c2eb98b2ca0f113effd8c18dfedb1cf3657a2da72aa9c4e21d1667bdb7fbbe5763d27f39d61f6aabd4cf70f2bbd8f623176186fadd7607824e9163eeb175f02c3bb1a1d8f5eb3e3b1b1a912c41d041f1d1ed164d235787916aabb0ed31e7b9576dc0b2e4db208ee5eeb9c5c1653e0e01c8defb1bf616f327b0bcd69c996b8f60a8982e919cf33c7bc2217077580f4afd8769fae7b8b87674d25f11bdfa283cb3ecf52877aded8308c415bff48c604565d673d4cf60f8f5d66edb0a7db9a2aec3aaafd89623533dc7c1e6ddd)))))
(br 106
(pk 6 22 0x688b71bdebae6a8394f91eb944efedd986089b7f1b06bfcafbb719fe345d46eeb7ec131711a04bebaf5fc074f21750ac072490cf6cb77bdd5c0e89e53e88df0118559)
(br 122
(pk 7 17 0x32c1f17ef7acd7378de12eb0383d26b91ea3accd3ac8c53ea88ede0c13ee2dd4e0ef30fa2236578349e5f2d0bf1c814293fd1c4bb0657a7eff09f806ed0d408a22efb4a0d908d5f72127a54ede1bf78af0dc457b0a007e4bb89d6507cea070379c1f165c2345bbcd726dd882f607a3)
(pk 9 23 0x5392e688dfb579e702117fac92e1be17bb3157312b8e815fb0eb9f62e820d7b32e7e1d68c77413c2eaed5063dedc07a55603cf892680ba4f6bd4fd4667e3b9e090e904ff9a863fcf38d3bb165951c1c51a1c6a172f5e689b45cf594d7811fe7a9489ea7bf9ad7ad228afb1aaf37509eae12e2c2b80404f8ee5d2dddfca7399f665d8b309fce65d0532edd7bb0db438d5561fe012dd567daf474dbfa39c9205698115c259d072a4589f8f8ec9f8fbef83ca8d15e37e58d0993474ed81ce30d5cb11d51c55fb2baec130bbd68517789bc36be77c1c2a923a1f121dedb7f5222b39caeb29a8d50a0caf2bf2d2feb2412ba39347cfb0781ddfee7580dfe465da3521817f15611208df1677cfc1e9a1a2867fb9e79e5d35a04aabd76e8a77c3c4641459ff34778df380573cd88692590d84af133e4c9257a05c41c5ba2dde88bfa7342802d215074fce8c238a21131119631e849ccbfdf5c9a3869fb6e45b7916747cbad)))))
(br 115
(br 154
(br 175
(pk 8 22 0x1a3641eb20e3fd0ca2bc84ad0b50eec6c1b839f4595aaa11b5acaec2569fe0f20a4532369a2eee2b87d3b8eaf26da4424aa335b023febc39e075a8548af2a7bad1c4fd5ddfc8f1753453ec1f4b23891b4cc58fb1ad0cd1fea39b62e91a622f0d1916e63f2566e731b1a399a288d31f457a51722e441e3186c14bf1e66e1b829b0ca6a4e811cf083d22341b83f0a4f1ca58aeb40712a31f41e9139d59eed7f795e4d1b1a2359558d6e6eb06c086cfa0701c35fb2aa4d4f49ce66b8fb48e3e986f2ab53d260f42a2606fe9cd22afb5)
(pk 8 27 0x1cf0ae5eba141e8e06164676eaf53299d6af4b30c283c1bc71a614377d177e3adb61d6af1c1f131252c3d0674eb03afc5c7ab444efd563ea147aa3da44cb41a4d5e2339e8ad0afe99e4339dfa2de65153d462e9f83d6af6d565fc7910a23bc6bed4f55bfa36c7b7de9915fbefb12568155b3c4cbd4957bd56e60701c26579bf89d72459ea3fb428a2f35a03d9e062e374cd907defa63a2444d680f1d0a7b74f55bfa212b678c85c7d0397c3c17fdb1a8647093f95655f796835cc1e3eb584173990646eab73c8e09ef061cfbee51e5903a2c1bc88dda048dd5e340e5f0301813aca16ea4b3847f4e798c056dba2b2dc3705079fd9955a148b679fdc27306c4d0233c095b4bb20d1b8ba1933720d17c186ed6ab3ece673d1d03de23bf3633))
(br 166
(br 107
(pk 8 23 0xa294e4fcd10eb5ec357f3d4bcca744d251c976423126bc86f3a2200aecbdd177f17425c738f3624b5dbbf9f60d052f4b4a7ce6d2490971726578df63c57a48ba29f24a7e99399dd02a4c84c40c02ff3ceb28b3fd4e3fd0a4642b4916ff2b92634bbc310fbfa68ffcb11cdd7cd7a33193f28d864fec866271cd818659643160d00ae8f10ba208025afb31a39caf93dfb06ab89628ad246620dc5cfd5e233ba5e9266bf64d5a1b8db0e73c57df1aef95dbac84b41c62f935e8d66d40cd1832349fabd048b25bf63f6ec49074d21ef7eed6e55e366d8ba81a495f262f69dde039195fc2bbf62ea4a3b09c08b2e9b353808c44af52eec5a8a2aba4d92c829d6cb49b15952ce6057f5fe0dcda39ae444738df022889ac68a753f4ca634a9ef449c58d5a9341dfb559d)
(br 87
(br 106
(pk 7 20 0x124cf2150d1d5cb90b10cbaedfd488d984ff198d06c36c96e490500e46738051b5e2490d228ecba055d96e376a2bbec05d0771ce046140d5c497f8cf13df2bbc30d471b02bfabe24965dcbede489d08f84853b5e524753e626bd198ae842f170b1f30ad502d2c0bbb0bce731b507)
(br 70
(pk 8 21 0xd3e6b25b93cbce4b1255eeeefd923c48ee1e5ec5a13e311322bb34f79dff234debec636a5f45a15a42ea4c85857a0e231a901d5eee5f5da2cb55c05213e598880fee90712dcc7e5e724d7c8e85d5186be0c5f30cbee798c99f6f38b16a0e03a9dfd3fafb79d86b2d71849389b1fab242bb6f06d8f99cc7a6b9dd7781aed16913cd6909664fbf970eefb2684f170df79c4bc55ebae217be7fb155a4493863b82996be04f91bb34f795edf460d153ad4ba15bba157679afb5f40a7e896077e7a44f77f2c674bcb3ebd960340c88cc409d63a50ac918b26ff43bf26291a30da46ec3a8f2bcaf366b81b78755fb73132ee10335db7209736e910f22df61db1572353fe38d)
(pk 8 26 0xb5af6f00553802435ee135c0eab1afb72e7d8ee57a6a141e09f221746f2595e04f9071bfbe2e7c9b6fea69dc07f98d2b81c3663f6bd5d4163a97c26207095c8926a5beac49379ae06334755a446c2ebe2f0487da86b9775a7e360fdbd93bffb2681d7bdf7591ea5b6309b25c958e94f83c5ed38ff770052fe8bf8af2e2eaed68851b6a92ca4ac6481be416af5a86f815dfca7126ca73918b4b35e8bf94fa1a811095d802478ee27b6e0f2bc84346c019cefd9f63b160796dd5ebd55b1eb513c0e038916a070b444aea5ceff7f3b9e7bb14efb4097d17dea3)))
(br 96
(pk 7 25 0xdfbf7aa59ccb779d32634081342836bd4b09ef30bc4485bdc40afa8488ec6cb1d77ad3522f0c68237bbcae1d73ec0e3a53a6a8444848a4c69b9a2be57a2ecba7eabf9aeedfb1feef924961bbb8cbb7625fcdcbd4b77cae7e81c7a93dfba30df)
(br 102
(pk 9 31 0x4dbb6986a017f98cd6c9581ce04404748b7f3ab9a525110c727bf60dd5ddcdd5bc23cddb74d0534e3c027d5e0b7ec6f7c63c6b39b6c64a6e95daf54e0d1e63449dcb739aad35fb175add714e5779af8ae84c4f3093f54b1bf9cf4991e0b13dfb175a2ed5e4117a1ab1e17bfc4f7ec0563cbad57a74c405d2462f46bce81a8dfc6496eb2bdd39b1e86a4934bfd565fa11015fb2ece8c90140844c65fcba096f5181b82f9d84dbfe2b5359cd567a95b9258f29c8447dfc1b634c91b7eeaad7a5f014afa20146c6a1d7210b9d0ee2589ef90d4affb06f7f15d4b12d46bae775c94e2f21bb0b918df06143bb4996eaebd40d53ae6b97c927734414a7359cd6ac786e022777f85ce863c277ec5b3463d261a875cde88e9508c083457cdc5f42ae6f1d34414e6b563e981ecd62ae8100d5db7249b9aeefb1ebd3982d5775be5ffa40c605ab8939bfccbb7618d6a99241edb11590c6828a7bae05a9896fd9d34918ffab7d88437d76bd626b16483d8fc4f38e0297d4c90972d72ed89083d6496b1e5f444621171d614fc7efec46bb1ac6b85ac609f39cc68c2eae25f7c12bb8107)
(pk 7 24 0xbf7c2785d004af0aea0dcba09ad5dc4f4282d75c2eaec5752e633bf4224bfe945fc044ff0482809c9a357a0b4445750d24c98846c5e8dc45bfa4da42ee7917f070baf9b1bfc93df3be8f0ba248b802a110babb45fe5fc2e9aa58211249b344d27fbb23b83d661585f0ae4db28abb58c0c010ba6cdb18da9647a260b1785c175e2c9731bad9612ae63cc7a1a05a40d7a3642bbe6323)))))
(pk 9 28 0x1aeee2221eaf20944ffc5792dc31698508ead87a2258eddd34de5133c75558796f7a35c2caa2d6bc16d396edf4a739a2ca25c8505a18aabe623b9d82ce7dfc0f30893f73c75c6fe59aaca26a5d673427caf58c75fb2b82caa25762f35e8519e0952d79fe9a5fb22ffec741412539a969e99a72c94414b34d8c88d982d883c867d0ae58cd9e11d2f8fe12898776a0e07f9183e6b635ce102d45766f27f4a772a8e93f1226d90cb4eb95d9dc0c763a556182face61ba05a761af22ed25f01ebe26f40fe47a7088776184a18baaf56e21848ec232e558b1b1bbf96e5f2a8ff84c43c23ab1d075a0399e5935c1eb2988386f27095c8d703679f467a894dfe39fa4738b79c19ede5a8b17195f362957aae2f8b814e62432405d163d7935cbe17ef59e07d28ff572cc6dd454a5997f0e9239c36bf4ca5efe0db1573e87d5e81eabc2175f08ced4c1ca5208644b345398d99e0f48c5f78b2c54f77a14ff1d2ad5896bc81ca745818b477713657d348ed)))
(br 175
(pk 8 27 0x309ad79023b43e73d1c6feafe6d9a91eec99b29d0a3339bfb7eb506b435adfceb9a21b653456a938123ad9a2376405174290dfd79a9e37f57f619397e1a741b1a471b5aa79ad8f29c7ec9cc27fe8d666168dfd8f7460d7716ec927af40bfc8e597faa806e6a7b695deea3bfa7d3093f53ce9b4b7d67a344eb856b4ea5158b7b4c7a16f2168bbbc329be3a826d61655169f46ba78c63b192f751c6132476cfa9e250fb4b628e98b0a99216f20a0df4493e14324efb1b07)
(pk 9 32 0x17c48dcb721a454f19b3e5179d7f6887d0701cafaa0c9702fac134d5a84f6dc3722259f19a4c1924e6c34bce7f45264ea8270f71213cd637db61186bf987db264dac8cd04371b0f81c4c68f79d14db0a09ca21afddc9fb07c6c2fa7339fb78e75b6c370ec2f7049780e19413bdb89a056cdb927361a74127a428b25fd13ec0b07579c6f77f5a7614c8b9b8e439d59f06ebfedc5e039d21d0c19b911c7dd6b66c67a0f4874f214485c3e85360cec2d5ee38cca5b6eb291178ce6905326dc5e0cb544bdd113d9a36532ae1e86a44dbb93ad223d199cd794f2771c71c3e0e24466ca0be331cd81b34ea04877e5f80c377e9acfbadd163a1f683aff44f142e8e04f68fe86849b5ced1bf297fb4091343019d4360e6d2f3ba686dae72090d72c53f43ca7e9be9a5cec12170b9db8ec4f8cd9f04c6fec7a7ec29be9a4706df96e827067e8cf83fd8aeee1704f9ba834d954ee9be1623df8ecea33e76862fc4cda061a278371c1c7cbf24d273b17c184b6e850ed7e6111d91e1f617451769cb6555f097b639bfc3b878e44c0d0e34c7a185ce631a93865fb3b84f1d2aa26b540c8f5ad)))))))
(br 164
(br 145
(br 106
(pk 9 24 0x2ad7e3f63abb0692e561935af18b1e0dd9a4d6aa72bd6ce7b41d062ed54d4683ea20d79e1034be1f2bb683ef156d62d4255704f12ec7d5e664a375a9041339a4d1dfb4ea535c25aa8866b64def03efe998d3f65d68f684392355d6a93aec0afe90cbe24ad845daa429ad92387c5f5aea0b091d74514b3e7d97d8f6199e1a8d4760e36a9eb3887561d5b778d60cb2720d2d5cf849ab6f12f9cc5a1d4d065fed26b8b083fe66661989dcf8c6ad86070f9b68714930386a3875deae546d5946dad9981573a4e0de338fbf2ca7afd88eacec20619ff4764272c9846b2da42b2da9b7b31697e2dc52674cf471e6d6b399e333ed2603c71ac1ed1b5269e36c71d8cc0d355f8f80e1f6f11c925c3ea236e23b36df97d58515f49ee601e3a4eb50317d27c7846847beccee0f9480b656c5fababd352a62bf1997f6a1d2d9da4f3ecbfc23240a5fff5a70edccd39256342a2e1a7d8b52f885e38570b941a0c5f2114b983b2fe9fb2c7e977b087e7b4a5d53f79b)
(br 176
(pk 9 24 0x547295658484bc5b71920ee5ad8e419ca1f3e4cc1ecb3ed8c72fec996c59f1eaf28fe611ee483591de0f9557d3ecf6ecada126fdbcd9e7bc4ba56fc5b12fe9b0ccbf03456e35ab92c424e5da6cb6ae2fd1cce685437b3a42cfa42b8596571d7ae475f4dbf728f4e63767cbf46a8edaf6d37cc4cff4376a7eca96cae93398dcccef72b146a8e46a3ed2cb05b6a6835a2185475357246483594d2bb4856fdaa76728ab0bcdf2cf90d96d383cfb12c64bd71eacafcea0cefcb603e5c30d8ed34da9ae5c5f23d1d40f142c84a06ce7d8bd275e45debfba38f58882bc42e0ccf3dce7ca3b2c92c2f8a6c6e0cfe668eacb3159ccf1d45a8e0d7903cb4d7e19f66eb8a0de399867ca01896bfb38f58a333a627ce95fa399e6f685c7573bcd27bf62f622da6bcc7d96ee3481ed498b9a712882d843e3a695cecb16c73e71219b14b793f5f8bad7925f1bad49d9e40a93cb3689a5f6f525d7f6c861b9d4ee3a8e57091dcd7b3)
(br 197
(pk 9 30 0x1f36c64a2ca23a82dbe8ea056dde93b92bf0b3a6f9bbf2ad678ef38dd9f2e2f2ff15348e0d86170f1eb0b2c2e3b62819565f819b8e2f1bb3ef38f4ab2062b3f71e074d0f25cef25d59433492d8990f26d9276e1b098a99511bab4f15fc866c7ae702ad5de6d8bb4d3c2e7653c6c496a0cdac317b09ee20138e6cdb03ca168c71c6dc748678617b6d8a629d93708ea37030765dca5bb516c33c3679867a3e2383d53689398e9db863b6a945de37964616fe6df16c099687825bc1f5148b592d03b7c8e5c83d50d8ccbc5f3cf472d97cd970b9e3bcf2e3b49dc62f33daa0e520ec29d269c31bb3ee79b66a3530fe46961e2636597ccf399b4d2b62dc32199986247530c7a0cd20b88d340bb712fb0818b7ca17bb0976e2dbb849f2decb0b9dc731694d7cb2c7a37558ec75036133d9f19cd7b3368da2f679c56a07058a74826478ece6f39ad9f1b8f42eda0ca7d94d5cadf268fb558a3ab09c86d25c71b81b756ab94a2198dc7af753f2bb0fceb5265695)
(br 99
(pk 9 33 0x2395d16997ae513dbbc92120b4d08ce714fdf23a63cd38aacf6da427c8eb995f8611ad3e44a6937141899688a534b4c33a9a9fb4d4b41e2f928935b5eccc4d39357efe45d4f7d98bc7a49398e4eebb4d1d908a40f6455b1717c87816a4db68e3b078e5de31e27367d7380a75b714ad5374b46fc8e5d8ea6b56546d062ad1e51ca8e0cf69a8e8e40eb2c34fd7faa5b1c6379e9bedf4be8adfd5e572a78ea73379b6bb3b9d99b8e685eb8ec99c3187a41c163d34dab95de129a291f394e506a78ed761d9d217b63d7f5673b90cd20e2dc45aefe4852924711cd4d27359dfd15211cb6d91df88e71d673bdf89fc981ee4291cfe5595f8e7169abfa7f712185f7321a09d1a9cf4d4afd980c86b3a6afe9e811c7c783831bcf8e47e497cd66f0bede4bfb3a048572063aa78ece7a4ef473bb944ba73d4f1d95992ff1411c721da9b)
(pk 9 29 0x1bc3ba0b1378f98a38796f84c09adfb2638665dc8bd9f07f547407347a0779c213bc1896ac0f516ab4e8e0f7b8666e523106de1b53e90a4ea09fb4d2ae67c47990a427563ad5211d41c1f1b6938dca407da57315a95d0ad033ab1d03e95a9cf4421ab03af93279f8d9047576f86600eb29cf233320bf7f2696d9a64e035f5ce8e37dbef3e18078ec2c4db592d1d586d12641f285b64b266366b72bceb505aafdb03c515a1f7c8bdb62c47d2b9211da4c255657310b147bc7af5cd302b503bce591b9997d17356c6187a0edf55e6b5aacb948c42cf39925ed97f1449e6f079e64e98eef816c86c2cb2794b26aded97605b295c2ddb865581b44db869d70ceca4a7ca89dc8e626c2fa66b2af2b96899efda9e411d986678cc7ce642932318e9813cf036a2a9f327d9dd96c38e3d611d90c9c51c536daad90d35ecc1f6aafdcac3593915)))))
(br 154
(br 167
(br 121
(pk 8 22 0x168eeac6e4390e8eb7cf16b58e35aa2f3fdd3dd42c48f565121d042e7431ea8ae13cf1daade6c273d9e472fb752753890d3014872998cc78c5ff3c55171f686ef35584a9ff48b19ebefebdd40df98f6267ba2bd71db6328afd56536b15b90877b8e67909d72811db1e33fcd4dcc439cd1c05412fd695c55165d72a7261b7ce380f88a9ebd9c2acf01cdb0e914df33d672138eaf8140fe28647e8a59d4cece653d51a2bd0e827e88c554c5e8b21fdd992986e28e633ca2be63dac6ef6deb90e6f8e1ce39521e042303d591fcc47c58e38eab11e3eb3b545575c84e67a04485c6330f9f880b7e43a6573bcda7caa6f157ba1be5f30d3458480ecf4331299da38def)
(br 130
(pk 7 28 0x2dd949e6654b0fd46f37b673c6ec2be1af5c932a3319e5b8e08efcec49597efb15e4e209f938b1e2faca5940c6965420d2af317dcf6133c009256a3f3c3dc72dbdb59504e5746aa319b087e8133eacab6296dac2eab2ba1ccf09518cc1b32559d90a182fd97b6b24ee233ec66516798e994090fdd)
(pk 9 24 0xd17fbce798f0d8b12567f402470df75139eddf97e1647071cfc406007bee435e2730d8106a18b673eac3fa3f2fd44ec1af70661c78be84c5cf17c831c430717cc50ead682f1cb55ec277a97b6031aefe075c85af6af725080f562fdf8b70bfa0517f21d94f6c245c6d8ec2725b5278d04d9568b73229ed58e39fa94086a09dedb6a64a7ef1ea7925ac23d1bb146481453ee6da3157d6c18b434fb4301fe48d59d4f030df08cc7a77829871e32711f62387edad54f2678b41a65de21e27757029cefc39ad92763fbd0bfb4c25fc8eb5b18b63ed53245bfe818f74f11e5ae78b7f61be4767a2fe521707b7536d724349e4f2f74a9416280c83a9635fd576db201ea7eadc936ca942b28bbcc7aba75cfb33c840573184cf5739c9c930661f3d7e8b2310a27c28b079ade7b93897ca2b285e386e3f07e6609678bf7219f7e8e0c83a2740b11a2c828c28f7e35d14bf1f8351cdbc40218c43869956333581e8d320f251c75301c0ad020feaf683f238d06828ae6b63d5605bf11a9a8c9936cbf638444f9b8f4b835d2e84becbe42062fd594ec797506c8835575fde36d588b3717ef52c3767aea5672446b995)))
(br 121
(pk 4 11 0x397ead3f2eaf39a4d86410f988d)
(br 168
(pk 5 13 0x14b57899e14c761618b83daaeb0f908ea87)
(br 200
(pk 7 24 0x153097137b3173590c02916dc0ff66151ab41a525fa89c6e66b63d7e54a2fea2fd8bd04eb259f218f53527893b30a8d19165bf3b35acbadf4d67b2884da9b7149de347e2fcb73212095f932c7ab90cd9865fd6193cbfc32fd456699de1fb2eb0c7a6b095fd58b5434752b25e792727a9eab3b10a4cbfa67ec6e283)
(pk 9 30 0x29abf1626b44e8ea476b2416fdbcf69f68a695c57bd9f43893b93d62933d843f4c815e7a2dfd61a194de69ab52b8c979ee4b44b4322ac343c70d3e8f24ca85389331fbc731f94c3f05192c315f9216a451693b6b8d5e8ef3fbc64681206f9e8f30c7ef4387ee4bfac3f740553619ace6feb1f7e7ed1c5a5fb310e43ecc571f9eebda9a46c873db562be9b1e93d264224ad4ba9387db5de2f1759317787e3a0fc022ffd9669ef75578a49c7ba6489cd26a6b5628babcae2bde87230611e527361bb363d56fea9e539ac46c55b315aa4e04bf61bdc3476377f5eeaac0cad6277519bc52a6541699268b710fdb7bca75e5e4fea1c383cc46da7e35fd558f83ec4575b1630de79f6356c2d0907952953711da1d4f33cad9fd14d30fd92056a462b9675e56db4572a0d2907f326b01d596b886feef6629b3ef3de76739b6ea79adfd408ae3f7baab5183c478a07da23b2bca46aeba641e6b29ce6ab62372dc733)))))
(br 130
(br 163
(pk 9 26 0x14c858737bfe53ab215656c678fce64388e232e3aaff13185032bd04c56d4f1d3990ede2a0c98e732dcd2fd88fc3a11adaca9eb2ad59e1b8331e9748e6173982bcf5a9ea4b55f0642ab8a75633e150cc5b6772fcdb62816dd102ea0a7b57a44ae53b6e93a0ad6a5ce667e91565908f4cd6dc6e7e97c878469c3aea61b3b69a556e603399d0eb1478e4e3c0d656fad12fa99cefcdb67c7f8a74cf62432a5767717511c4b15795dec3a2e5239e29511de6a0cb12a50ebb2bd9052b687d387494371ddb94a773905c64e6120981a1c8c17a51db906797d4b0ab539e8747192791b87cef4c6783aee8ff14a6de07e2bc3a4eb2ae4abb549bcf3a1f4cc6a31990ec39891895766f030e8fdc921a98271388eb3ad71399653987e6e47f3c99a78e79e7c749d28860cb51bc380c33ed4d31d88191e1eca6adfb4195d8336a930eee48f89dca9b)
(br 166
(pk 9 28 0x1f238d0ae32f5d6a6b23aca07eb547a4b5597d71f6d20fd68d14ed7891ca3c5bc0c35e23937a89139eda40c7bdd4de6e3edc9bb0b50debbe6e40ca19044af72a4e781a13e6f3a62238ccd44b1c8ef76625a57523c353f576732e59d1e1c9fa2a77370e4af6cce8f97edc91fdc6ccfd6f03239eb8351009a4b48c2a698e1d8d5dacbe4d23b3bad3cdbc73cdcd24669b901a3afd2e9b1a4a214711f91ec80ac2fb650774a16648ebe4717393cccc5b724d64cdb440ac3f74330d0de942b0fd13a96bae520fb2e685f51d1c822352df3a572b38eb0ccf7fdfa734997c1be20ad10596da0af2c31d4de67be45a748f9fd25f39cc9898e968b3fee8a3d29a98da95317ae0cb384f3a4ddff4749cd0c67e8af3482b2009681999356a8e7a63e459d2fd61e213cc283127a4ea42d79a64f16a86cf2930de4f8e348e7e88d674fc935339e6d3423cb2cba273b4691055cfd0b904466c16771d07b3a5d696a660d0642d3c422b35e27e90c5f4cf59dbaac91b3ec03f74dc9bbebcd09f67d79d26234e63f0eaf85ca3c446a6c2761632e77037fd4d34e4230683f9c5)
(br 181
(pk 9 26 0x6ef953d850e99157baa324fd23252c2651451a1a4d0edef70fb19120d1e5108b8d37d323714cdce7b1eab6bea7e9904c327ea4ceea5ad0f8e78310eb6a517ead334f367cbcc866db0a1c570c1af9ff854931da8c0c95bd21952dfa173723c663f7e4d8f3529b1ae65279d71f6f3c68f31da986ad46e6c8f0c8ed8f9a4aeab3d9cb0c2b4f16d9f11eea79dc5223619fa1ff9518b76aa69a90d5e2b359f054862317d0fbfe99774fdc6c37ed881254e79ed6a6acf9622729cdbe451869b6f3d88d671a61e69a70cb9c4f26e3e4da79866f1bead3454e43317cd87fdd30c86362330d5deee58de57e59cf3d87c1a5f591f6de345379bcd3e64e01d9a7a98b48d6c430dcd96a1bb8dbaa277ed2631abcae1be36b659252d44a8611eb7567ba1dd5b74504deb85f21155cca96b51bbf4b559559ce90b8c6119d68c9a51e92a19d30b66cfb1a57aacfb219a7dd2cc3c9ad4fc3c407c34cd9735a77ecd9a6a25a8dc66d9371ffed)
(pk 9 25 0x219b9b6af52c6eab4571ac7efd37956571f169d15ca8fd3929661151ab9ec8c2a190fec9353da96a393c4cab9ad1e1ecb967724763703798f8adc86b5d4bf4de3ab66c57846b4ba96a33666f0c926723b313e6610c674a324e78eaf5d4f03611f658b43f3a1b2ba415d0c7d992990fdfa06340bbf5655bf916e69a564fd24e4f9ad9d2a58156abca1d9f0328d0c5bf30aa6fc80b5e342feeb1e5953033d9194eac67b4a59351572721e14c9845f494b0cd9296e4a539032828f1f6d234da6a89f210da5e7a65466f5cbe709b0d29057c9e68351a96bb4eb82d6492736d0d021f2257d9a8771d7a965b3f4649522dad688b6a7da19d9c161a3bd22935e184d9a9b641da8149c350a0b148e7fe171f97c213d7253818cde6b3814a21b354b16928c334368c85559356e9936c87ea8cb9a47e6ca32d2f26b8d9f594110437e4af28c57af9a7e86802f5c8f35ed1274140bcdee8682cee5128fe7fe578a65d04e6c354b4d39c5))))
(br 166
(br 121
(br 176
(pk 7 19 0xf649ad310689daab38639ce018ef6cba9f99e56abd4bdab922c7b5a13db31a4fb8e18d0d8677573681acb3c2d2ea26263b699765228874b197cfb37a44bc1588f4cffa44ee47371474b11d2472c1a353d77d8fbf30d18ed2af573ded29a183b4736d257bcb39a4be6f1b8e854edaf618307ebf80e14bae76d5149df8b0cd3d71b1922e12cd67c9bb5ffc5)
(pk 9 26 0x6e10f108718147317d82a84dcb5579d0aab9b0df459f79cb36f8f6d517b6b1591d62a6c96fa8b55220a18d69b5ecebb39df4985a55c63f153e3db14359c0d898c0bd70c67eafad41473cdfcc54f95c7ae4948abc14bf8f31850deecd9a41bd2863ab0c5163c1aece80da7ce0c847de54b247d51d454b43b3a5abdb0ce68559d1596b2247eb7fde767ee71456a16b1f8aec515f37a3536da81619de55e742427c42ac82819364c5e7739b3ef3ad45f4053b95258cb4de92b94fe298f031494e038e2ad579b13fe3ac7688c53ef3156a8ea1e89705f48b40c98cb85d418cb87ce6b5ef23d762f5116af8a36f832b7dbcdb0c5d98f69898fda3bcdea86cab0d343ecf8ef99d6cb5c87daa3a2f3d86fbca47eb698cdc535455b43eae184486adb5def73b9bd976fe8cfcc5d65a8745d13a7521f595ed2795d646b5ae27362a14d8be31365f759f61f1d488eac3437fc37427365b3e8fb4570d6b529f3ec6e0fc4e6de686770c8bc2f1d9609badb59f5a59e4cc557a25c87dbab0a4cde2f1d149096ab5fd1565ac926426d8ac3074c7e839e6fccd274eec22ab9d15a09d056dd51aa6970f80fbd9693218b))
(br 117
(pk 0 0 0x0)
(br 115
(br 167
(pk 9 28 0x1fad2a31d9fa027318d22cbe8018116dd70ebb6336802d995f72013a128d4e2583f264c67e8fb4242ea6f2e0fb257948f3db764581316b57625bec5a18d52746f6d518961e5b79a8a90ccbcacc70966b2a437cf11d99e061f93529ce98dd9a43f4263463090f18b366320b863bae0a18c961e4056b5235316a6a2912c326c74c3762d22314dc8defb07e632498f39abcde19592417c971cf473ed72f95f02d7674db47560638eb9dfd4bfac929b6d187e51bba36e643191986e53fc423174fd6863df4a349af8c585fa9933d3f2a6048ed9879189cf1fa15723ad4b2e909e73458fb6cc5185d57b6e7333c254b8f27a140cb572370b836399e1e43f0ddb3b20c9d0583f232156ab223a633c6e85dc1a2b9b71bc910fdd24c341462878f0a4ae13e4f3923c91c523ae2ed0d6b0205b58e4e92a42791927927e98b22cc55ddc8169ab39892810a4ead5721d75f0158b6ad5ed90d56574205a2fe93c3205e217ababd5654b6cd48e47152345d40a863b408fddb8fdab0147967923c98db1d7398fd9aa45f62ba390474de231490d3ef)
(pk 8 22 0x246e0a4cc2d8466930a64f51cd4635a972866206eb6179b2e38eb3723524f05e8a4418d310a51c1c58431a2b858a4d6f3b7539aeb9a54e54aae271266351bec4381ef15ca95c9bc743ae29a619988a4acbe93ba991836c8270c1a2f80c698bf6c8366a1b63f12c7ea4cdf498d182f37a65da2d4df662d386188ff4919167439f88be6e6b5349c0831a8f480ac3ca0433ab35a1ed05f0c65ceb6b2d8446b21da60d86c42573a1))
(pk 9 31 0x2446b1a2d5e7b0dc42e9a9d534700104d4e6a89c822f7623b1992351f8bde6a5a9b78ea0dd942fa46e5f3d48d5306537f669c905fd7069ba4c6f8e0d359f7fc9a0df02a88663aef6ccf8fc379301f9af88c2e8e73c76f754613a4ffb58a74306fd5a041a36dc7c906fba3a82e02b4d079e5849a8f27262d461f9a7cd56815321e2474234e21a5f029dd1d90885feec46afc27314953168bace7745a6e8e02d3408b50cc5081f3b0f2df54eafa73c935393ae0b9af251a926e63336144e32e42be9a179a9ed890da54605f3f783b1b862d3be1ef7210dea988297dfd20a09d64893868bf875c649dfdb80235c5aaf48dfa2617cb3e2d51812ca06ca694234f7d0c8b89c9b353be2e98a6bde267fe811d815e72c9afcf245804517f53d977cba8596390cdd8657e2f3bf69add9715e51414da301a14374d711b31432173eb28fedf))))
(br 117
(pk 5 12 0x3de9d8f48abcafef0cb0cb4ef4ca76453e901cd)
(br 118
(pk 9 30 0xf39e75f31e93bd733cdfa4a79a4de3b2c3b0e39ba2ffc8fe7997162e73d0afe9ed6c3ed5408ebd753c54de1f818b6e66ba904133daec756b1e5d9534ff70987cf34c9932be1d9a94fb298418bee756692f9cdfd79e55cc9bd0e70047448e78143fe48052e737b8990739a2b5a1f6a87e068d522b38dc75fd42a3c7aeb68b4d504ee4848dd881ee42e9f9c976370fd9e0eb3d847293cd31e1c79e732d11b1615b44e6f46bed8c7e263c0e03878aa1d76a7c70322b2dc9a6a71c5904ebe43d922fb9917ed80e3fef36c331ec4127615e59f9961e2227ecaa79cf1e4cc2970bfb6179303c25ac98cd2e13eac9926d5afbce2ce5ce66c0c4d1db6fabcbcf23ffd7237f48aca8d4bf8f6133ce6febdb30e14c30663e70dcdc38b4612f34e799ecb0375cd4c3428190f8b1e9a62b9ead9f1f80be384c3beb3c97c73fcf107fe678ed1c623f3a8e6ad6579d9f4383dbe0b8396d8f36d64bb5557f67c5f734d5fd68b0c7b93d3)
(pk 8 32 0x368b9ed40ce42d41cde731b8af138ea697e98afde77ad0934e31965aea8f37837e48ed4f61070311f324281d9f5a9457d8f5339ad54f33cd26eb909298fb54b255226cd2ff830bd79186c4f0232eb9363a9a6a41315090cb3e06ae720dabcae5148a982c8da280e2a6f5cb6cfc1f5628dbe5314c0739eef5d8020b2e1fab45b2c433a726d9cc64a7fa20cbbcd38d569ce459cded77f1d9cc548a9a9511d54c8cbe00b6eaf2d578ea8ef73526cd4c8d677f476c29fb17fd762eab7ec836512339a4c89f7f576b2169ad59041e6dd28fd971de8136756da9368a94bf4c96033f619530977b10e757d14766de71f80ce4a14befeb3ec4d155e1c53c2a5cde6d35de4d47fed988694e72f6fa1cda0c5be2fb5353f0934c3b7d2fc729c896ff9c1673865b)))))))
(br 168
(br 145
(br 118
(pk 7 30 0xb391e753f0962a78e51d2fe58c5e0983c092d1556fedf4fe77826c797dc1a937e4d6864e263e78e4cf9e04ece35f4fec468b6430b26f87f6235022def79e5bf29887f1b7237d3bae33f9d16988d79eb282d577a21cbee3598e49def242c7def3d95f4d6a78b67532e4ae51a9d87463392e1755ae434245e232aa98efc85b719d6791dae6d9f19e857ec31bb5527)
(br 167
(br 154
(pk 7 21 0xfd97d6c74fc76b97b972ace5ba8c45cbf1c549c9ee63da06ad23971d84c390f26b79e44f8f51582c247687e30e45cbc1a54ba282c241e4791cbcc9b43ef7d3cb9c72e36d04ce98966382d723b4cacea78e4b7e487f7796919fb298f9683c3ca9e236dc501ea2a38bd9e22b1a6d8e930baab2d1995)
(pk 9 24 0x548e3256877bb7d2e44f9b371a9e6b868fb7ab3b48aa04be2dbae5485c48b6e58b64b2150a856658d92791a7d87be72a45a3c96e6b97cc63a285b14bea7ace876d490aeb79262264dfcbed8ca77b954ee4f2afe495d78eb962e3ccf211d8b51c1e5496c4a4277cb152733eac17953b56ab3bdcee212e2a93d75d4b1df75c5475265537a7edd5a75c9453b9de843e250b3903c8e5c2ea917816d716c5d1ca90985ca893b48f3ae2d91da4d6b3975a0fe55a182bdd26afef39520b3599f2726b3243f24258ba3a28a9fce4ee63cf32d7cf491cb1710b6cf43a1230a749aac776926a92dcbd393561ddb82fbcee47550a96b2fad9b41317210ba4c5eae04faeb96e54954fa176d10f143a48bd2ec4744f3562f4096e42b39afabee4ad16c596ed4bacba25ab8b664952552793ec2dbd3ecfa052ddde34e31f43eda87d2dc13daf916f14ab253e4ec499a96b898ad07d572ddde552d8d3fd3))
(pk 8 30 0x6792fb7d0f29be231f54fb531cf37e5f42f3ae73599e490d19ed77a3b7dd213f44c1353ed47c4b0b1d8c42eab23425fdebcd3f729e634ab62bf4c9457b9ed7225b6999b4bc5f8687cdc51be88ed4496727ee5c4246e428b2f925b4e98acc058d2ccd6a78fecfbcd73a4e123b718bc5d6a076aefc34bf1da9e1f176df321c45ada923699b3c24ed8f4c1be25a99c983e5f97cdeef17b1a63a8fe6dc923fd9094d1d935428ed2d7034bf33a7f217d526a5a42ef2a6293261d9d1371b6a9e5bbdc5a2f53ccc5bde177bac9bd32d71f1d9b33145c029aa59248425aa2a7a47627287)))
(br 154
(br 167
(br 121
(pk 8 28 0x6fe9fb1ef327e23799ac3e1d0fd9c572f6c6d3eb457b913fc25415217baae1750aa7ac9218dfc0a37172fd32ce2fa144c3e93f7d1ee4689c0117da533f9b4b2ad1fd4dd145a5424e495d37d08bfee8d775e38b29fc86e49f493c5308be7f1daddee54ad149fa0b16ab9044a772aae4c69849b464932f62989db10cec3e3a62f5c319d9ee3e1d9d2ad9da7c7749e5454ea8d3694c82e8a85937b82cee0d532f151d0961990ae8562b8e4e3abae87043e308c434cd6ae531f08c5d2a58a3243d5dce4fc02533e9bc6ecf0843eae374ca388632412d53299d10f1835c631a38f788b4f453a7e5ec788cb83477685f457d8ca87a2fc5ef)
(pk 9 28 0xb3b5421a6fa3dafab2ae4b9279db3b8d8f77f7ed5c5d5654f3b15754058496eb49f84deeb2ac882478c975c9c6b74c5b2dab23b9e06ace2ea3347a71305a34bb55630b65c3f32168d773ae40aefa67e91ea7ace1f078860b0d23d9e4b85ec90a44b1e538e47b29de1ae363cd6b18de8ea7b0ae41e17f9f6712261703f5b4c84ef73b16c75c85f0aadaa1f53ca9370d61f82c7fc2994080bfdd4bcf44cb707ace121f6a91821d33b5ea26b2b116cfa47ef3be6556b39275b94c5ab7850b78555bbc1e1f57f2321fcf3cf30f24b7374234e2dd6dee2342dba8cdeb91b83c3e2f6780cc7120cd58eb6304c85137248eb45d526770ba8505eaf08ccc781379a2b6ba809d8f07bbd6723d4f4c9747c41a2e13722bb45185df8849b30d372ca42b256e558ae25aa8ecf2cf2a06e5a3c8d727a14fd1763f10fd4796a3952111aaf6834413bc5))
(pk 7 27 0xb3daa65b58a663dd2a87e857184f98b4aa9711c9130174ca77ee4a65eea171298c8bd67ac5a8fee8a93aea5ea47542afc7eb70b8487e6cc1fbad6d59d6625a354a67a156c1be3845a5b0df3614dfc526991753c82da05b66a5aacbe129a3e24fac02074cd7e2e3a8fdd619db9de1e15625215798a63b54194287))
(br 177
(pk 6 21 0x16ad712f869ded72d43c2f957c9d8d7b7d3f5a779496e6bb69fa5314c70de350695f440d89af29974559d1fcc32536d1746bac677b449642fc8b48cf314e2b7fac3ec5)
(br 163
(br 121
(pk 9 28 0x7b8d253177185c28f70b1f6d2a97c77156ac0217b579d9f1f714e3bc9a4254b72170be15a9f8b62669ef438e81f4743b0b179cb76a8c8dec7682f4a146359cb3e7ad58bdd6163cdb565777de8aa742f8a2a48f5993cef1d2dcde1f4597bb51dc989c2ed983eb3b923ab455097b51c76cb37ad51e7972dc4b5ce134e2fe71aa27dc8c8e5e919501be16aa2ec52a4f693c631db6d459f4da4296b56b74c8b78990b84c38a6f2af10b7873b473dd7c29c664f2acd99bfdd0eeab57bd02c866dfd8a2e4f254f7976f70c9a7ce87d7a255a63d76b39bd1dde2562bd3f9de6fb857a853ed3362d073fdd1365d5a913ecf8941311bac00edbd0dfc4f14e04e55ec64277af648155bcfd293cb72af0edf348bdc2d269c4ba261269fa6b567c76fc1711e9c2476d79379ec37ee09a6ae42e166a4aa8998f3aeb29)
(pk 9 40 0x475f2e775a261db872bfad2afb1d64d5937f3e35f573b935789738bf0e6ba9ace3b076323a0b67f79ee48fb9e50e2dcedbe9574cbe5f09ffb24a5b29be9c605559fd9e2e7290be17fef479e5fab6aaafaf5de71535c84e899dd89bb6eb39b32ef5dfb378157af3a26a78dcdf5ae0b85814bea7a266b8904c761f99e09778b617aa3ce170a7fc3dc91562175a770ce3ca5296ae350fe17c4be63c9213bce0f43156f3cabe48fabd04cbf84d7938612eef8ab54aa521918c7f3bd7c5f5b1f43f1c3bc2cfebd5e46ee48b96a9826c4d747b504ba874759464b8ca47f5e826f3d134fc1e1f3be9f8cbdca72e7471d82d8ad8334c2aa7722b9f6c873e3a1476c42e3f2138b357ab6f9b1b1c2bcf04b85abeac915d13ecfe194d7a311fe91f54aefe93ed05d76cf95789496eb29ae1eca446bb458fecfbbe3f2ee27129527734f7964960518c16d10cb8d6aa77ec5))
(pk 8 26 0xc50f83f4b1507c345d6bbc1fa63d4fedf16e93ac49a94d4b7dadde1aa316d367ddfc45751f98cc85b889be63f692dca4c435674d18f2a3f2dc1f8fe1acfb12d4107f1a8b78c5eb50fa9eba85214d90f0d983da7134c994b3e5b8c7cc7ec55adbe1a25a8c7f0f9d74c5e2b847412c2099baa0a71477aeffb3e5bae44b0d0fd4db7e45b1db6df1d85d7d132df1f21468b48ceb5b9ee242325a8c75ada65bf4b07f48552532d517c7ef96dc1e631e63f32e975c869644802598e2512cee54bbd8f1fc636d536b85a851f314a6122f7fc638517d1fc3537daea59c7debbbd6bd68e31692499ed7585475a9d689dbe9aed078eb55f21f9ae320b)))))
(br 180
(br 130
(br 167
(br 92
(pk 7 27 0x10a8e5eca3ed456a7aad0ef77b68088285460dbd23b69ffcf3bf8f10bb40c8494b21a3fa1485572703f011220913197c8b8bc8eb4f3808fd575c8dc757d762b889d91bec57a06bb12a9cbd04f0b7b6d62027c891d058bb7b151a887cf9f88790bfae73d130334b585ce9a50bb85f253e5ad0b4c123485abaacd3edadc772c894eeaf6df3cd65123)
(br 117
(pk 5 12 0x2ca98bd430af3d0389aca6be5dff311a6d61a336fc94cee74bd2f834ead)
(br 107
(pk 7 13 0x396f26b1ce685726ca6b4a77f9f9a710dd7af3cf78779d58568c319a7157001a555907fe24d5e98835c5671ef86e0cd31cc50c479354915af965f5d4dff202b71a530e4b9ffab066eb802889d)
(pk 9 27 0x4d4efd785c57db49cbeab2f749dc7f4711d7a5cfe9540527444bbefee309e16691d715c8f35629f84f1526afd26a7e9636f049282689d4c3795777ba19c6bae4634ff5112eb8d05e275c9dcc1aa96898ff26872030252d7def64575da0835897819d2d9d37cee5bbdc0c7c2a0d69c400965d284627443e97ce17bc2b2ca42c54d7672690634a15969e0d6266bff26a0581af5135bfae6207f4a12308c171c420045c5bc3a26a579b09acb66aa322634d3880735f730c7430127e90add5f3549c9ac0a988ca9289a44f79e7f19e428e2e7351a957a3b6938d27792c5e7d58108aa8eec4904b4355e015304226caa35fa9a227e9686dd71ca3af881bd19eff8bd13a552df21ffd72f63afcefe272699df691a7ce1b2615fd19544c2e0c2aee952253bf3523c5e31856ed4cc2873a219fca5a9c7074aafc5ebe53ff8679d7fd5ea62477d445ce49aabdba8fda66b85ac94b313ab42e461d10a18fe2547628118d5ea62379ea75719))))
(pk 8 38 0x7bb0c0dae2e23532fef46bc39c6fbae17cf95c7221808be7f01c394bcaab2ac87d31de780dad4b7986968cd87b4d48370885a4e95eb61a37ebc96f6815cac2a780dad029386aade7e211fc835ca2bd0a3a99fbb45e6b94ff90cf1299cffc1a5e9090f4c28b65a8529c16b2bfeb323b4b9545227c8b6851d22e5930ee0b4253c40342bca7ef3d9f2e62d729fc9f2c556d65596e14571ca26c22e2b9d5596d9f1da026b97fccc2bd799f3461ba4809a742b32fd68bef7613ba7e5ad259a8de62f9110ac2843f9d93c5))
(br 145
(br 154
(pk 3 3 0x430d336d)
(br 158
(pk 5 13 0x2dad53f30d67d0e936935c55de2ce243332dde7)
(pk 9 25 0x8ed22e769ab63cd749f140919e7d92ac140b65f130d9c0dea5eb9a69e57b2f7779af7a1fe1c53ecdd8923791aed841e53cd45a433a7aeef1f502da2891952f9895fa469b42e2a15376fd8176894134d50c7271617ba275a7c8949e9eb3877cd8f1277d31f5c9ab5c3ab73583a9293e4bdce67aea7af8d6cfab0f7dede1b5efbcd77b9b5249ab6fe6fbd0a9ae8e1dda3564f762a7bf78a248f756b74c09af4b57200a3adf1c87c1e2e15d6d9778abb85cbccdc741e662f8f81446d5171a4ba995c33495e584d70dc424c22aa6ef0b869d288ed9b7116e298d9c5a2aee2f389bd85eea76459f11757316b8def323311d53126c312e5ebf4db45e729afa2b0d0eb5a683afdb387cefa584b08dc76d5391b43e232f8dd6b55f231da736f8d7cf89ab1e3b69ad1c46bf3617c98d31d98b6dbe0f156a988d2fc7bf1864611832f5353fafd022d5f31ebd79e9a99ec3a4c40e1c0280d7d7e750e6ba7ec4db49b0acd329af57e54615ae8adf454be3a1c977a92cb93268ac4d4865b2feb8e4ad5e96ccf1277919ebd59de017bcb9d0ded351540b15ea1ce7718fef62b2b6abac96e99c9613e85e1cda1)))
(br 92
(pk 4 8 0x34717b685473150a052633)
(br 177
(pk 7 22 0x75ad5f89890261cfd4dfb519b71090bfa4ae6cefe3b0dabaaddf059119ab1fde79f29528b16fd351b876347d5597c862f9b2a95078fef5c3ea7b0dff8e1b51b4a9425ff235be1fa4cb3)
(br 154
(pk 7 27 0x33e5320a18e78738ffcc47e1555d5e0b422ac2b590041a6dca76522125a77add7a05193dfc1634facb6d3d11a1d71b6ca6b00df8ec2b865909171f4ab566d8565394c196a8e94fabfaeb9dd65225b7ea25f8682dec3bd7cc4fe167d0b09d13593587eda86219fc016af7e34e6feb1e7b590054f1fc7d57aaf106c2830b7c2ff8c3068579af86c9c5a627200c09deda4693)
(br 121
(br 158
(pk 1 0 0x53)
(br 166
(br 122
(pk 6 18 0xf63d890b769081905ff67cd497def640523614df59cbe6d9f5ce3b2bfacc7c88bf5659d6ef310d4f8bdb23685e70dbac84bdefe9345e60cb96431e9129df236d1f)
(pk 9 25 0x1a0d531f8effb48d67cbb9129c517b63c4a1d724f7b0c855614c3409e89f55a8926cad10eb8af7b4b0d7c19b48c1b02431dca621f7a1adce532357b4a2703208bebb118fd693bd7cb71902269ef9095277f9cc63b82ed533cde3a1f0355bbc644be775c31fde7e9cf430f905a565037b1de7443f303150fad1245c2ef7b4491bea1bdb1b902a21e55d760974f251aaacd77a2b8f7de86a5a5129ea80f3c9debe25d3be3e355450ba4efc4e5976847d5a641f71a31e73d12b1bbd4af96eb2aac79c63ef4305361de0cc642430e8b73dc68e98cdb0d562385677c4df63c82065cdbd7618975158ecbe89a685cb4a90bd79ff91eb1dea23e3cf4c4e1b18d3457d17b97e7ecf8a724434b865b4b73bd30be5da2d2871431e5e975c87cde967d842e35aa6a4841bb54dee5e88e6fbe7e89446d5317dc9f8f9a92117eac369aeb63c82d5510b8abadb4a9a60c89570281aafa215c6b457aa6af352c524834aecfb1015bcda30a6912c790b560506392495d8b495a2077a5481615d9))
(br 106
(pk 7 23 0x2f95c169368acb158bfe236d0320ced36c23a6f69c137b9571fb476cd8e895859f37b1873b985b71457b26da52ac146d07a203309d3b863c55a867bb14e3ef12b4457dab37a428749e58945654997d5e93abc0857779dcb457c54369c64c39c629f513578e8b26cc4a89b0ae4d155d8abed396a4e3737b13f965c3)
(pk 9 28 0x79e5be906fcf128266a534efc90dc9b09e7ffcda5433cdb0a26e49dcdfc55f9e6a585b66f36d3c253ff6fe9b2ef34adef40fb4bcf594b7c4f611dbbd21b44d4955ebc087f050d8fef3c4a55594f6bb2bcab02d53b96e2d4315a534502f3de702bd755e19a5447d179194d1704d22f3a9ef706e7d558149e59f57f01aabdcb7f44c695e7430d953095ed12f643dde90deeb97fd37682e87eb84368dbf861b1eedf0daab44ab915796bcf79c4825352d8dd6f5c134d6896ef7b7d225beb604ffac814cf528dcdec367939bce2bc9cfe26dbe6794e872dc63ffec54f33dc961a044b7a5ef58abddaa48bbeaf43bcf2abdd37685fbc52f9effb3ca9ec359615cef39fcc794b0a3b7797b6f89e5eb92c2f3d1c5b640c1679eca917bd2156ac3eaad268561bfe6a565bd68a8918162340945a408d8749dcbe88f60aeb44c3f8a1755f))))
(pk 9 26 0x1f4fe6c118e9b35ca2b3350cf37e7725e7886ef89cef6d83fda81392f3e901e8862ab7b6efe4b096ef3cf6cfe6c05f7b6831dbd0ff861ba27a506fe33cfe55364afa3ac31226a1d5762ef6135cdb45874c19e24866db586be3b1a588685a27210ebf7816ae5f0617514f39ec8de8677a6a32621b0218da6acef633f369190b466d2fd302c35dcb701bcd58589afbdfb09065f2d4890d0274b259898d606a1af7c4d655e8b50c9ad59354205a9c0db2ef571cddec79bca789cef93fb20fc6ed36d19b84364641bdd837be980b3bfd4cd5b4be8131e63018d3a379a7083c8cef2f55da435e67707dc9a4d2db63d7945605348d167b2ae5dc4e69425e91aac9a925021a575df7a8c1a05319de6bae4e6c34c8e31aea4d63a43db89b1a711d484a95d9aea63f97f0efcb3)))))))
(br 145
(br 167
(br 154
(pk 8 24 0x26573cfd89f6c62fa9bec23b62a6296deeaf0b78c9b0977bb6352d72b21f4fd3217c53dd04724fd4c2f8ed61b9c01aa4c93da1327e515b45ceec50f0e8a28791eef03c4a5fda71cbb3d3e456991ca4ce656ce3bd4d8a745e9f87dd9b8d9e0b455be9f775273629d0fa1db5271fa5cd60c554996d134598adb8a4822fcfd15d9c2fee1df19268af69b4bd792ce97f2a67b0fec7180e657387ccf5e4d6e4b0a6f87987158e5eb3ca3a1d4cbd6b1dbcf0ed323b8a58c52006bb477b333)
(br 119
(pk 8 22 0x632bc71e924efd8975a157717eb7753e5c682da5f92c6d1fa5fbcef5a93c0b9a9df8d3310b7bc2cbeae2d28adabfc5016bf6dcbb14ecbf58c173f8ee1c243f85177c37c133fba2848ba642c76b65fadaf5d8bcdeef657d52e883f258c84ee32eceff906f39ef352ec7329fef79e77bdfce1fe0ac1de95dbcf71de8b6bd40aed35f9311fee73496be6ca12bf2e145b9e98889cc162fad2b92e0985cbca9158a8564dc658d0e3fff4a51765f3cfbd2c270bc6a15f490e057212cb7a7c5ad3efd01ac60fe592a7c83df65d0df03c4f84807a61cdbb19b72c57a638d1e3d9733d84def709178267757cd42e69f7ee28efad9d8826f51ecc47b694fb2d26d8c55652bae42ec42cefd26d0c65efc7ef6657528a57e139)
(pk 9 26 0xbf3bec26bbf2664caa3f90476c3ca38fb06b4af177cadab7f35dbcbf571d8412efeb0b4ecb17be479f3f2f527a5968710f65aec2068edea62dd85f2af71cd47dabf66616d766b38be9551347037a91d91e12570f73b9554e976ca53f75f6612ad9431ae2e550fe28b29303476f3dfd75dba2ace510595d4ce479a04b8b706526d148b9aea7de5eaf2e63d718edaca2667efda3b8ec8eca92e2d16f3c8ec265ed2c2e5e2d1d852e60ce31eed084eb28f7a2f2cb791bca482c5ecc22112d2df67263eaec06ecfbe05218a48ac3c29ef7b1263b029056c6fef79a3bfa0f62fc9fd078ec5e2e3f89017ecc7bb64c76f6ca20b6111db0be290ca28a4ef3f9c8e62fd68b298ddfb481b92dc9945a6766d703d797ec5b24ce6b484e2dc225d721da0965532f16fe5de44c727f82b20ac5bf96d35dde39552670e249b08af2a5bd1349d7a3fba2968bf79fbf5c76572a95)))
(pk 8 34 0x798ec332bd8ad22e17d0f3e637b387a6b9929c9c2eb604c4935db97ed70f668f8661e631c5437619bc0b7da040abc83cd6c7e4af36e29ca1daa06d23afea3bcdeef75df5e5b90cd99d9cd4ecd6cc5ac254b6dc1e22665d0603479d9e22c686bbda99095a6dd4c2c3fc39dc3a0b187fdecc8e8f16897783ccdaa7ec7f2a2d4729ed7181573b55777e19a04bffe8fea20349cde032a8ce39a45bf5de60fbc98d33bb6f672c7c9ac27b8d1c751fcb673da2a19f79f34d8532d54381c99963b3c3e65b17b4c6e7d83c84e2ab28999927de6d390ce3acc05e58cc7a6bb550e5996fce07419dff27795cb49cf9c5c6b9c6e2d59efcef9307b545ca40ccc6930f28ac5c5585ab67e5))
(br 130
(br 158
(pk 5 19 0xd4a4c5a3ec4751d8bc5df21f8eae472c53f45b122ab2904b7)
(br 167
(br 92
(pk 8 23 0xf5d69fdc4dec4ee9324e0ef6380c375bed8efad62d67335f4ee3f495422fb1fd7b64be2faf527a93af6ce681a9f7a4009920e9ec496427895695c2cf92395c48df1dfdfb0262522ce234fe2749323aba896b283311934978b6e711cfe06521ff2c8ff3e7988b8a4eea8c740d4459146fdf3ca3881848b1bfe3a8981948763565877dd0412de9fab70d7ddb1cb71db0fc1f9d9ee8267913b3b4fa645eb63734566b69f2afb9e4d3f4788d60f945136c7a62d85)
(br 212
(pk 7 20 0x6f3bb8c4abb6b4bfaf2b8b6eb876f5dde6a038516976e6b0234f35da2dc500ebffe57948dc735e1f178643f00d51321a65466f0b92677572af70912f28ae03a5d12a75c7f1b9bd27a649e4b094e51dacab54decb28647f1c8ee25578b)
(pk 9 24 0x15d4fe6795759abcf28a770fd67c4c465b718c9aceb9df3bae4def79398af44f03f1db3ed2788b74f9b8ee9affc5aef9dd7f8a46aa5d8118ad251dd446f291bc82750889432a3da99679170aa0824192b64930615513637b1df4fbdf943922b3a2f477514cd92546d416cc62547e0666a4d711c895752b2fd0edb7db0c7260cf6a1cfd3b8a90c95e51494babae7dafc9318cbd1b8aacef3c727431ac7897ac5dc49f7a62867784ac3bf6d0e44d7a36f1e5394a568392d3f8b79448b5ca257ae93865968ad130f90ccf0a589fd0e0c431ffc6f4c4e48af9489fb6078a0c806746e93c4392046377caa8d267f31ff8bf1c1d95122936a1c7607ca0fec50c07ca9314dc988e54d6c921bda1c0c52f6ce53bc73be7f595a611c22d1721b0bdb394e40f153cab8813fb7a6d89872564c2d93c82748ac2cbd44d351f935c22517b024137a15325984ad793ec74256790b17a3b415a2b42755f4e3a5cd44ca05fb650c64d5dc3aef5281b26fc5ac41864236515c416d623c74b3025f79af55fd09584b4ba49dad8ab917d79e7d9fc5ea26558a390c909de78ec0fdb0636112ad3cf18cab6e3fc702a7f0ac743afcc505644a322273517d620d0a3751239ed7a3f94e9)))
(pk 9 30 0x26985321fd230f2da2039ab290de66b7b934b668f8fb8eb39fab2ae4c33b0926a852a2d36ca22546a9abae74ccc3e35ce2e59d1daf7e6d5b0dfb61c49ff6a30fabf936cecf9b33f5ee6b3de3a1d86f33f87f811b97e2a219b9dc5b5fbec242afd40b3ef34390477f216ff38a594545f9443e58a8e82c528e6b59281028825ee58dd32325a27e944d63ac33bf1c1629d262f2a0acd49a70e2238ebb42dc71d53559c247c5e6d3ac5317104b6cfd04fc8af358a44a0ce7fe1d34e230c8aff6f5cd6056928915f29b4e9351e4165a6a0c0788a456fc2afd314d68c9ab64d8719848ec7e1af6895353519a256324de1e57a69bc87fa5d0ac298a726d1f10a64879594d37935831f71c8ec72c522bf281d19a15169a837c8a9bc3f7e4df4d42ed14a05ca375b87f62b7260b789998ab13d)))
(br 166
(br 121
(br 167
(pk 8 23 0x2ce06af0048f93cae3b7f5767da44eec4a875dfa591dcbee217f572f0e8c9d27bc59ca5c6fb23b99609f622a3a36f92077a15e991eef8ea44de1706a5a89650ec1a454d16f659c76a6510ba58dc64103315d95d1c5747e5235395ed7b8472e11bc9e1dadc74a6572a566eb83a9114ac9db0edc9f191dbcb9c65e2192975fdc02b25d658a28fad0838909c5ee2e36bea5fc5eb5d14fb5c8feff819dc4aa689e28b29f8043e37adc5fd22a7944b394e975e05aa5726f81b5f5222e9fb951c06bd02bbf8c986f318bcd99dfc4aee553514937ae81f7da62149fd13470c6128ee3245874831672f4c411f34f96d529b78c5176aa8a3a91fccb432f00a53ee245fa3f4fe2fda6a968bf28632689fb66b472c93b5ce67986990c2f75ce5811fba59672c895ef)
(pk 9 32 0x48aea451c445641ae93789502696b1be14d2b708f4d31acb0c1331a7e8e9101b6d056d149ae7695971f5a2c54de18c910fe3e8ad88362a7e1bcc72659d123f1ed1bd870a6bef964d99b4bbac8987c31e25bc9a04de2524d455fd0566b89c9300fbf891da5e7f5c8649c4ef247622739f7b4a28ad869a0cee25cb1ec9ce3e5bae4decb459b7ac544a4882e0e68bd79151b8062dd2a3d68101edefc2203735af28d56b2cbdafef06afe0385489d0d8fafbedbca0f71fac54cf7180c7d965da3ed5901ab9de99a43b768ad1c7d8f8772ca4eb03397bea7c7707cfb7fc6ec53bac8bf4c8acb99e54b719d32e35150c71ccb23c135961a69bc6ef3b48e92a15be836a46db2c18e69bd86bd36cee0c7b51cae32cf9683e248e13208dc6d9d17b141a7e1da66cc522e4372fb87a7aec4180ba4bdb39231cf6ca4c51d32c74156a14f6e046ee53af0c44faec9d68784ef22b290c9dcfb61a05c62557f5934c283746af70c8bac838ec2e5d5))
(br 115
(br 192
(pk 8 29 0x4d9af78cdfb3ecd9a39bc743257528a05018160271defa6a278379a8cd0d4bfb7063efc4e0fbef0bb28167d948ef33e6a9a3326a746351a277ed04ec7083a33ef0299af79b2bc478ef7d922b8c8663ecdb09d72197ef09352b9ac36ef295928e5f477b6c1f9dbf67de32780bef44e3a331be8564d8b40875d86da02a0ad3533c52572048167af769df776192666db9a9b21b3cd87b476190ef167491294785)
(br 167
(pk 9 23 0x861fcfcb2f2bccd7c5be99e1de1394769e449bf4dcd985dc4e6f79a47dd279292f9bea357ca4596b9028be99e0cbc805fe9ac0daafd94561c845963317cdc3cc7015033252ebfa02a193ca2b5ca041972fb6991b789eee797d8a972abd7a741d6106678631d96bba8d3f07a04866140cc89621c58af3530d35b8ae68a16edb5183cde8adbe97d9e40a8b3452bc03ca61c4a7646f132c933caf333cd7359451b663337a0fd0ce5899ca5733d355b9279d3cc7d8f29abf6a6e58fb4bb2b9df0227da0504ac108a15802e48ae5254c2fe02c9eb92ee84409291be7724c21ccaba44427c4371fa3988304f771de51ad88df75c6e77659f616090b9ac0f95c906f761644cfe0fc6e764884220bed9c7ee1c472bec171ce505c353960424cba26a5d36ce50276d40bf4938e444dc1436fbe5a33d769ce6f0919cc9cb221dcb04805b71ba0497f2d473bad8c1e0b72ac937c44a42ba1b2ea2718c160469f7f3be152fb5e97dfb5d8642522431de527ff3162d1fab92f2a5278486596da23d5d5f35ef)
(pk 8 22 0x12622bb3e236df649c6a6dcdcb2622264be5bddb6e8e7d98c25c2b45996177d84967c49ace7226319bf7f018ec5afb45693592f37ed035ef52e9b8eb29afe0f02f6e7ed46cb8e6626419e12662b0b0d653115e80f2db7ef0eb8c693ee493f0c32d6ddc08c37ea8d975261bc8b13bcae9161bed0ac9f9d27e37d0225ed39248a960caf48ed0ddbcbb7dae4c2321d71fa16773bf115f0cef8149f4c16d7a6af947335310c33c3174d49e452775705c2863dfee9df4b5e4acf75f227a3a2677d2e85d96b70fe8ad226babfbec3705cd459d1db71bf7c2b618281fa27b5b73ba6ab961029b64d8865026a6c922330fd1c1ed5621d316b0287e037d9653eeeb857b263a91ae09c93c3fda3bdea05ed90fbcb31361e5)))
(br 88
(pk 5 11 0x1f15cbd3772c9bbeb4d8b7dc1f9a4131c52bf69a9)
(br 118
(pk 9 25 0x4d4bbc6f4b70bb78de66a5a689ac13bd86f174271fd0cbb16e04535e651425b757a6c37b83c10cd827056c4d37aa5a6819edadd8716187a4cce530ccde702c9f5e1b408077a913db0de699377583cfb37a6b951c75b291c9124568025776db2bccccf02d35050ee58b639965af779c6e20b7b55b7537ed7224efe3bf9defbf68b1b7efed19a984f97491073cd0b5f2917edf605edc9affc0558d16af93c1922678cc039d760cdc868ecf9d9f62e911bb0bdc0a2dfda9b2ea38b5444b08fbb28891476e79cbc1df93ce6e9113d0ac1dd710c769135989fd7903f228ebe613e10169f98662e03029b9d7225ba9ae76c69f90f940bcc9097fd35975653db4f2f3af41b6e3a80b19293c1bcf353ce7f206a057de91b72e02200977df30aed27ad79c0a7ed3548bec139649c71f29ab57db073964816fbe5064301405c413649bd5e7f122d23735f17ae05963615d9da4f3baff973f28d16267cc7379770ac0bdbdd736c05f2699b076b43fe26d83a95947581ef)
(pk 7 18 0xb4d1535675480e458a3357af436ef3baefdd10cfdaf98418fdd6f75af3094299ed5214cf8e59c5ec2d50fcd3697b34cd5c7ecd8c52fa97f0cd9c6603da19f799e6d9de256e2ce2e02e26d34cf3f71c754cbadab738a91719e1f571d75b553572cf268828b614f7da0bf7526d6e2bfec66c541)))))
(br 174
(pk 6 20 0x7ed3f1cdd4bf61f93f5b07ad01a138b7651e88b3caca4d15aeba4584a97529e45a520abeadb389e4a41eb24273b150fee7360fcc8725a15f6f689f9b4ce2a6b0d1c75)
(br 167
(br 115
(pk 9 22 0x33c3f55f32930c9cf6848ba44fda2b5949a4568ee0991f74fd99e8ac1f7211aaf664245f6cea3398b825683c57678e667adcfe49c76100236ec65b802ae2e99154bf2257eaa39c8457b5b67302ae48ad68e6bd7bb02415815b0e2613686626679be8319fee80ecbb7f473ddc467d1a66eb8012f489db1ab9c9b195f7a7347854becba8be81d4d9221abcfe04f85fe446d970ae860c09eaa1fa0449271c4352e814e648c56c2cf3892240883504cbfd9c0a9312ff33e60f0fe35aa4e4325640ccbcf1cbdb678d145d709edc4c736da38cc394723c1d4849b413e6e139cfe05533a2fba1293fdb628e331b9b679e84e075fdfc0bcdf6a04ae997ec262d88dece3379a4f6dc37c25f33c192bbae243c909c00c4c91df42f1cc418bb1c9748a1af4fd904db213a2c2406c28149b999e339911ce58bdd5751ef)
(br 60
(pk 7 19 0xfe31a2caa2d3a97f61719dd885a75454cb1410cdc3f89b6018deea5224100d5edb136cba9b38258cfd6988c94523dfb3b74502fbcf6bd1db094df7ae7fc3f883f99b9c09e8f390cf6dead31efaa992d8e0f)
(pk 9 24 0x1d57458c55f73b8d46679fc5a84e622d9fa2d09f4c98fed57d51970fe5b84c5b64b3bf7650b85cedc72ca1f8b777f43a2d64b9ee3e0daa3f61fe2dba8cb9cb9b6f715c26177b8263333e39fbb911ee3173ad50b3dce7348a4f7ef1da0fcc56c3e9d76fac25f04c7677f2ef76acfcb9c3b9fe297ab707cf6170517a2606b2aec49cfc2f1f8bab8f6b67ee963a0797b9da6f88fc5c627e761db38db931b8bbf6f5d88fc26e704f2bc72f43efb61f8e9540a8898d2c0defb459c49ecec37385eea4131db1fa4f1d0c8b8cd8476d3ae73abe814edfb4df2ea43ff52b28fe065cfd15b56eb6987f2a4867e86489fbd4d0ef73bcaa758439e25d95d0255f5be876cef0dce0ea9ff72678c28cdf4c9ee4d165c5a4a2d1dbcccf5e51369c4a122f7bcbf83faed37d4fba2aca99530fe9ff7904fd12eb6a8a2d10e3cb8f68644a67a9c70a7262f0ffde8b0feaa3bb5ee8e59c64cf4bfec60f2745f74727f265157529be3b697f6111f38c7f2b94eeb85bfbbaba9175005ee51d539)))
(pk 6 18 0x1887d22db9dd2da1cfd2084ac95f1c750eb2f71f7bdcc768b8eb6e48e28362c4fb5d5131b8974db48a1c3ee8a0dedae5b18e4a5aa0f))))))))))
(br 164
(br 104
(br 142
(br 130
(br 119
(pk 9 29 0x12a1534af11f8d9c6b1e7d98b5901f6deeb24373240da6df4fb35a1834ea03ab29b153c0da60ccca3cb67da413c9be1338e4d9d0a6b63cfb6955ac92ec34cf26037b8db2c75192ab308c9404b67612cf574432f83621f1d52652eb5a14be9d75dbcc793ec36cf06e121625616f7fd203cf88796339dfcccdaf523c555d0924ed25d3f19c660b65eea1731d24365b3e3319fdd38c5deacb1acdd842fa4a712b7ba1beea1dbed7612432f828358f33475194246497d0a2298957b6367961f3499a2561945466cbdd41f33a4e8c13c35762e5a0b02b48cd0a02b12b6edf7e167428d9a9f82ca9692d358d9cf5923b3f4078c380b0ed4d4f4565cde53c2bdc6e936890cb687559ba846b49c5f5a4accf1d59f1adb3615746e5f091ac871a0c37f52ffdb31b243bcdd0ebaebb5cfc902b3ec79f6576150cc2437259f43a15589e4341a0ded8cdbbff)
(br 101
(pk 6 28 0x16c95dfd790f280ae72d8e42175c66d8ed763d19a4c7d671b0db741faf0948a0f978ca07c95bc6717)
(br 114
(pk 8 32 0x49c8094c1d71b355dda67acebb28d5c451d98979b56d4f0c61c499b8342bbf98b78ec6d33f5aea5ab911537cbe67b2d263b031986acf7e62a6fb2ffd4b9eecf534f1f14e14fb7ab4b92328ecdd5d9bcb198df8de0c5f845b439afa93d39f8de3717bd5ea5011d476bb194fb55964e31a8a38e24bf15dbfc51cde6ca6bb0d114650f9bdb600739cd6ab53c7e685935a72d7a88a12ef77c86ae96365952e535849a549bea58c16d25b37a13089b96dd24ed635fa8cacf8497c6e8330b3f7e3336a14bebf1a533707cb2a6a79ac65db1c1f1b85ffc6eae4deb3a396a68b61c3789ea1a545e213ba5)
(pk 8 25 0x23a9e3d438cec22e370ed865ebb48cc8f4f7ec3b77ef6d37c5c7ab3cd0796f23a645cdb53c13378f567da933746c7ebd4ff91cd8e6e33695f864f3c29f9366f9e61a8e133f4871e47cc27a1b9b1b48d64d3cdb670dd9adb960d3d6fef234ac953d791ea1d671ba3aac7c46365c6d9ce8adea49c699f103467eac54f4bf96d0e6e9d8f5575c789bd845d34ca163c47a5f0d3f486d222ace8719c768e6f4da50ce10e9428ceda6ba5031b042a29917e1625f8cbea33d33095788ce22f98c26b4451db5a7c44521986fe8c3717e957e3d19d4e211aead5d69c05622a157e16615198615ea3c885428fb70b854d2ae5840c5e5756dc6694a364cdf890b9c694a75d818ce362788f4c24a20b29abf083c89f9601391e33a14dd6dc638419d3f4c695))))
(br 165
(pk 9 32 0x10a33374ee2d91a6fabd737b6ef359c3fa530ed13ac86dd4985f0a1499c29c23756f8285fe60cf5dac55194c5fc258d726f004ee8549b6bce331b94e7ef317519500f846712eb6bfed750ee1d46343d4ec4567d0fd63ab8da77b8b9bdb546127592d290a3bac82d0d50e549fa58c128382b8d28a1d32a067dabaa78438d432dadf23dba3748cecde22b6a94d811e346654bdc1ccb6e9dced0e6f4d5a3d468cc0e9379ace877fc7c2a53c37088a4780d543bab2d8ea5a6f62bdc85cb091b8ceb7db45e027aec5368a84beb8144b2ab1469ffc4fff40ab3b09d12b49dea724ce2a6d896b7d4f198ec0d96c79490e0d9ac55be331da9ec79f6063c80da653840a4dc4a34d9ebaa4da4653242233895e6f5456b7c0d96da2ab29b6d1592f5cffb76ac1f667a75d0a5ff3cfd7851ea594969b8d6fa143c8a64ab6b249b0e338763584aa0cc25da62bfd59c3e3b1b66e42ffca42f11a98487dc94fcf6ff9ba6f6d2e2c97e94f8bd6097446f54c9455d2a9af74670f212d92871b51b0adfa50b38f952b2b69ba5569c6c071)
(br 193
(br 74
(pk 8 29 0xbb3b8cca94ef3129555d5cadf2bd8a387972252305c3f8ce4a10bd93d7dc0fcb79c235b03c481e3e21a3ad2e4c57aeb2f365bb82feae3212d239561c6fc52deb967b4fdfb2d17955c6b7dee634f328653d43c470e315c97cd61a934759c952bea1405673d4f119ac35115c98929b78ef34986ce4e07c29ceb39fd1e5325f2a7aeaf47a367c2a667ac38bd6fd283e52217f59685498cca728a9e7e885635fa380e462f3d5ba6be8bcaaef2d9ba53a73a22afc4230f36e23d9624c38825dd2a5d80e6ebf028ae3493f1835b645ff4b6b4c4b9b703dbe0d2dc5eb)
(br 81
(pk 9 27 0x1b89ba06fa96e061f1b851292e17549b67c4bf8b968d519530e10e514046a5fc04e64d968671cf512e17b298bec2fad64c87d33a5ce033746b49f60707b3e23f7093e25cf0acfa4d7687a6066d86d0cd8d7dee843637076150aec02a1feb486e86cf988d3ec6731930e94d32625c796dd6f86f8b012981bb7f5becf8686e641e7d96e33a4dde1f518846eb7c6777a8c465f7503d322f641f10974cadf04c424a231791eb443e7bf0133a421937573814aa258a56f83d0ea3cb1266e073ecdd1485f0ecb6798afd0a5390e0e2586b6e0f0dd6adf11896f3b1e8535b0aada3886e0779d11429faedfc858af30e623703aac16d3ce716fb9487e8d932672cc50e2594564465396d26625ef76dc18340e32316dbec3a436e9ea430e949badbacadf0c83c465cc717ac2904684130f8e30d31ee74350106d7d33d0e2321a39943fa25f50d366dbac96f581ceeb917530cadf518268ef3a5)
(pk 9 23 0x75824c4dc992e550e2a4d82588943cb92d0a897705695162575abdee0f190a47cbf2bcbbf6f72a91e1542db83ce81f010b85e22d381b1424525487dfa078b8e88708ce87030f877aeba317af3e0495cb18a326db1509d667ea3150dd77b9eb6f8c3d6b4c23df581e1c191b91ef7b3884c79630777bcd6fbf6a71ba0c870d53362641cc5a67b2e1dcf74c7c2bbd7eaf717bb03f2c0deed68b9b7fdbdca407d3b9b203cb753b4c1e1a07085f5efd64465f9281424b655149ea808a24069afd76545c4041ca4685c543c337a9ba4781424b6b3becd80c5e1cbf1f30afc1317031183d0143e215a53d55e9ce6eaecdb17e1c5b32f70ec98677e14a3c3306038924c0ea70f94f2c7b77aec1ec5c7acbcf5019d43874695588543ca95be8e2553cca0c952a5a3)))
(br 102
(pk 9 36 0x101067bf22b19dbab3ec20fc9a1cb636341b3f163f726a10ce1ec488abe1c66d48ce1e4ffa9caf9395da7de62f2ffd72199ef7404f65bc7880edcf66a5ef5d202db3dc96745faa7140b835796329d178f2197db191e3336d8abf2d86f5885881b780637698d916d890a02ab251086aa988ed28eb212563deeda0d07b79ed5e2ecb1b03e026d8ce55631c12f59457233b1eaf1b170fb136d64255512175c4b6f1c8526cf8cc0e0ce69d07fce49fb6092f01cd9691f2c8f013481721d3c6f3e3cb6ab611981c35edb146e05c467189736c4b0bc5d692721c7bc4b4848f69f9263c1cbe24b6438ce022b6a71c70e9b161d3dcb5b6358bd652a328c3447b2d4677069b8e338dbf33ac377d08e6cdd9716c791cc3d73458c3d8a55972bc6f4a52816bf8e3adb9a7083db18d81d08aab912a6927616797255d12fbabca2cbf6142297581bce1b895)
(br 95
(pk 9 28 0x79e263ebaec0e54cf404656fa1f2172cdd1eb8bac1368b7d6d379ba0dee1acfb8cb68738d340e9319ccf438f5a62a122e5beb21d0c6117c60209f701784a6c4181d0e6c72487eba61aae8246c86a7b06cfa1c039ebe682221e9aa96c87db89675f9c2e015f17e650967ccf59dbe96cbfcb75879d21aa981c8b4369f3ec945f934165935d7aea6072fd7ca767c7887a62e5b05a75c0fed9eb650241a1869d2fc1e07cdab2f9986573b4815e6e3177ae1a0779d0a6eaacaacb0fefab2da35afd272511ffc0edaade78b0915829c74d37c4559cc25cc7d72f90dee67e3c872bfff45d4cebf5c2e65798ce4cbaf09a414ab69850680b2c6c42d32a718d2901bac55ffc50af510f26cd6532ae88dea152e098af3b371129bacf94e1c2287b694cdb6edf4874a32ca8242d8bffcde520528f55ffc32f1ace098524502784443890f3d67fdd6cf3a0ddb852478947db58a75950652ad1b016e33a25012bde959ca4b6ab02a9f582ebd609c225c992211c22aa12d28b769844f5e953254f740b7b15233ff8a529eb8a91e1e4aad3b69bd3f29fad8a8b2dacd79fd0d36150fc43a625c54243e6e96c0e02db)
(pk 9 25 0x297ab9e6b57f5e5724da51961cf5cf9eab41e43e5b0afc0791aaea98365bad9f52c9865852feac931bb3e070121c6b809b067cb7d81c5a4d5ce37659b613664ed81bdc4968fb09322ed2b7cdb2d1b81dfbbf934ca362688a6d8f8ca29d8c1f1badf2a9b62933c70196d1c196c5cdb7b8644a1516548740712b499473fe52066569cb9eac3b7e47369310a6ddf8a20ecb0799e5961c3accbfb4cebcf8363a43bfc24da50e90a6ef383ae527d8d9541e03e7d8bea84f51baf6232d1ec86235be297b8f78a7e8bffc7b9304866f52d1743bdb6ed3adf770c52eab7c0af30c96b6e2770fa9c6a09621e07a9c54b7884f633b0868badf3297e33dd9a4f51a218519cdd14b3c8eab37585fd59cd8e8adb8f80f6acea52a447c04db2aadf67d0e148320feb120fafcdb14375ca955d52dfd628b9632a53568ca17538c25ab38fa28a41d84a79f3935d2984a9c0e1c6ed22eda00bbe6790c8e52c30afe9fd9321a8a7db11f6f9d60f5be53df952535fe2a11084a0d013ff8ab7c6c65f50cacf2675f0dd7f56c044dda61ba064ba25502945a467578962943e5d915))))))
(br 145
(br 166
(pk 8 27 0x2f62bb3312bbd9c2ad4d633af9d98585d1e62f794c5cbce98a2e46625a33fa8574ee9bb9d98e88ceebbe47bbc4562999a4ef64635d2ddee8ee0eeeef18c9d77b4878532d7678b090a39b6598a3ef511466521d97dd9bbc5eec0ce99d179df64291f078914ca7c6758a539de5e0f1d876ee3bd91a798ebbdbc38cb9d3a8a657175a9b6d62ac9095169d9ed9a530ef10674d56422f24bbc7514b7d4733db6b386b08a849b86faa10ed32876df)
(br 163
(pk 5 17 0x37fd428a53454eded96ac8dd59b556aecddeb7da467)
(br 146
(pk 7 19 0x520d2603360f6d3cc5c7714d7a8ca429538c7606b7cb36d8e17d50f6d40ced8c29b2d8a46ecb2ae4d9f17ccc3303c50dc1cc5668ed5a60a4dadf1bbdb4d5d9dddeda85119a41d6b641d6149a6955682ee3f3291d8bc1e2a0a4bb2c196fdced57a88d8a670a8a41e2296db56ac50a6cecb19c663a81b48d)
(pk 9 36 0x1b3afdb3ecbab5a85fd9a6f8a4b38a0f194663753c3f4c85f505a0d5da6290fbe56fbbe65676a88a16839a374ead27aaacf3d53ba68d796b3b5ee134c760091e0b36a6ad69379b43c135d7c94406d503b491e3b0905968dbe5ea6f047f3eeb6c79340e03d5db8962e6aaa94ca8360e5214f78476fc70dd269ba051bf661f1d83d5d1495462969d22fe3e4c999540987abab9f0d377adf23c5f105c650f6299ccb2ed8320eca32b0bd44b6fa2f6abfa5f092d1ba7ab2698b67676616f75a5ee168c915ed1b3303cb2c66366eb7506dbf7976d261f6924c2db77ba750f4cf59c89f1da4c64848cdb7339d590cb1cde1b2983290186467552cb696b48a4a9b43c167c566e3032dd37a9688a2aef81e2ad222b6be4b5eb645eef23cc4ce3ae28d0e83343063aa4d96e31e9b6e4a9874da9e32a17f79e89ac0ec7b0a15e77f4a4f6f116cc90a8c9c6a600bce2fae80ec694f799c15a659bbdba77ed16b68a416aeb4464b4928536f8b4b7ee0f8b))))
(br 133
(br 122
(pk 8 28 0x29e5c0d0ab5490a7546658c76f7499850b6b44323af5354322571bd474660b69f352db7ecb196f3a8d79690c06d49de337b090bdf69fbf3b9e742d55967d16da073747e7cad833a491996196d1d097c8250ffc2e1d1f8de1f8ee167d4f2172c4b2dbe4f7231b7ff051a76a96c1e532339fbce3b296d093be46ff91f2c743f1fdff88e67d243459ddb4dd4223cd4d761c249a3b57e97fb2c22076121458e8747f89eeb3)
(pk 9 32 0xf98e3427b337a1d162f398ceb21efa33639455fd9aac4b0ed3092ffd4f96db1e232cc9a671787710948a6612d3c3aaa470f23d18e63f17156a8541a870b58e667c9dd06aea9e4a51d78b6defd9466e99c5fb33b3d27fc8c920cc6e2f8b3e5f7f522494999ed2b32bb16766e636ddf2fa6878bc5a99c0c5b559dd7fdb92b0f29f83d056b9e98bf540decc3cbd77cabcb6d2ae9d298fc2a67e9ce3a937fd1d6a2e25966adea634c5e594fdff498bcdfaa8b0a8ea9cd3179869cccc69c68c1f7fb426a7e5b61731d1bcbd6867ecc2df93705eb6ba1d9bea78b788a94819cecccce8956a39d9d98a63ae6d51290dbe94ffe0d886eb15fd333c6e998ecb0ddffc3887a6673b37fcde2af6c676c73f04a0ffb368897b5aa59e929c5945c60b056aca945613d3258db18eacb53ccf1babac416e3691291bdcab2992878ecdbab6125514b0a1))
(br 130
(br 163
(pk 8 27 0x7b9ee2a5c3e9fa644d07ff0fd8a9447a5530aa69b8474f3eca59334c39c6873a23c16a751e0a23a653ffd88033b0af5d88fce31b62547a61bacf4a1bbec37339ea4615cb09710fc5b398ce2a1f9d6e97e47a65f686255baffa4d6a87c2ae7349ac94f7197e7418eca962538e39ad5ba0fc0239d58537323cf659f688a5f2d57e74646f738e6bfdb8742c2ff25ea02b473770b4bdcbf47005a494de165195ad3471b9be1c2503ae8a4295343cc976f70ffbcdbb0bbec4de548956c0dd1bbba5f52c47b44ad3ea96cdae7bdd76a7b1779775d3784d29b)
(br 166
(pk 9 29 0x1b71691f928673ab56148a4e69b69f96afd31432f29f998861f8e2303f9bb70cfd40ffbc48354438c671d659b60d22514ffbca41d063bcead7a9f7ee3d714a2b7ba45b70a47e0cae8ef50f97025c4ad28cb62674c38c77475d76ce393d4c6e8888f165ed611d1dd18ef1d65865c6bb11b3e0f5462b4e787e1917d317dbd7473ba770a7d4de4c988fdeb8956af759c4503cf18328977ea745af5b207d6d2874b9257ae9f9bdebb70e8de99eab51b9c6ee81b6e8e5ba9446efda629368ace67bd466b57aea78f032ae1a56ad10d19a7eb3b4e77d2bd5fb8bdca95dbba229bc6f4653031dea9b43b29c7c596889d16646177444773f10f2e98e3c21e267d92192d998ec61e41ade227c8ea6f34e70ff6848ed72d8d975113731bb2654d88688a12af33ce818a4a9b03e2f120306c7dac23bff)
(br 181
(pk 8 28 0x531998f9d7e5b3e737a9ac6edd69daf74dacb198dd85b1d59b48a55d3c77db84a945cda14e6ed36d67255d94dddb7171f16b6d742549867a539aad8f6dfbc3353cdb4adb8bc39b4dd15f90a3c4dbea37a6e305a5fdf27a9d433ae8efedb2229b51e59ef21dbdb7ff8da3ee37baef11432f522fa12f55db2cdd119ad4f558a997ff63c5c19ff2699bd58b494800fbe68fb5ab1aceaebfea3117e48f19d8f7a8752d2926b7a9ac8bfb8dd7fdb54ad2f743a8c87a7aa12864eecb7cb691edbb49a7104a86dd018d1731e6eea8254e2ec6edd0cd76ae3245d6a5f2792a036f149b)
(pk 8 25 0xea29ffc95f23a875958f2d591b87dfa51575275b53c3f1719cb25af90fc5d5ecf8158476b24686eb5b0fa9841b49f2b38876eac91ba5b017d72cb648d11ed2cf0a0d3258f2d55e6610dbb8433f74da7d8c9d202a4e230f26932486197bb6449f6bcdee96a0d5ec23719da6ac5b57d7669842cb210ca2af9af520f26d65db2f53275e469ad846763d565a99876baa3ef043193275e46b48cca83b3ddef214cc1654350e43992bb66cc3c88d4cd3adbd49a3e6fa52ece3613a2e231fa4aa58fd3925d4f0d378be942d9d0b36a945fd472695cf0e94419eadb64a32a53f49b1ebff29))))
(br 163
(pk 9 23 0x11145b150e75a82d22eb5794a8e122e0f2ac33d36e81ca52ae99dd92f8777377832994deac78b9f63a76d8c6e89059bdeda2cdbbe36773752dde6f17587716a66bad59deb1965bb2ed7c6729b4ed0d87ea6ab75bcee61defb3636f16f4d3bd6e629cf778307e0fdb552d175a7e259d1cd6a9ab397e96fc1bbf11bce6f3746752ea9ee620721572c48ee65cdb5454cb9a0ddf8fc0dad2e8ed8c55ea0763841b8f0e574077ed2c78a7f71d4562c060f8dfbad9ee672ff140ffce8ec52dbd53f0936dfd49a158876ad3207eb01ffcdb9a6fcb6dd4ee81bce7f61c9baa366d8e63a774f3c3fb8d7563321fa1f4403fbe9cc7aacd3defe9a5cffe3bc3f7319c5ba4ef7a906078bb7c2eb2e31752cba7d1ce3c50d8388fff88fd55d8ce9b4ca410f142416e48795e58f49f4c374cf4ab3)
(br 123
(pk 6 25 0x3a58deb9cf4737826cf9b62f150fb2d3f28896a30fcee7db1e57530c81602ddda74974507826bb53118fbf528a15eb8e9b6d)
(br 106
(pk 7 25 0xf5629a0cac8eeca5745a75c67ae9730ac2fdf41afb3fa17e38f166ca8f0daf86ee65b927ec623eec24cb5431cca6ba54abd766ce8afa7c4790c47e2abb566334a976b44709626f8dff)
(pk 9 31 0x8c5e5d5d5d8f3b1245b60cc4263aa7e8e2445519bc9fb19a1da6e580788f9dd24c93091b624d1a77b6c19d02f5dd75341fa80ccc6f5be2f01e27799a8ffe163ebc5184ecbe6f659b61ee4cde03c4b187d228fde03176585c7db198a492fe75672e72285dbcd84a1a77e2363f0b19b82f1a75899b15680c5e45efbba156aab036c63243eddd686edec797cf573119e764479f673c04adb1ba2818df56f5549165277953760de3ed34b6ef599079b05e0cfd2dc46aeaada54a1ff585e65d3757ae56733dfd42ad5d14467799ac9cc763abac0f09de1f8eeef23d57e6050d17aef2c549bd16570d69f5c8bc4632574063f1183fb2c7826931da95462e6d19079be686e09037599b6a444d48a8cdd056f525a9969f0d3ec64a14863f15d54ad58f2f9ccaec5818aef7bba2fa2ee2c0119949b3a1526c0c523ba4baf142f5912deac2bcaca994585b6493c4b55b1e856799d95d32798ed575d490be2ce8a0a2a47e7740d4937a3879b184ecb418474645cd06e343f51814ee9ac1e069963d96af5756a1256b8fc25199937cfde3d513efee28f51a3bdb63fdb895))))))))
(br 100
(br 130
(br 184
(pk 7 22 0xeed529f7c8962f821715d525771969057f5e6ba622a6ed369787e473768cd5f50bafc4bae8a5e247a3115f2f537b084f71a68bcb7bcd553578b9b6a787285ee3b610fd8bd5474a6d194cca321911ee3e522be997e3f488b8a546f5c5)
(br 192
(pk 8 27 0x7b1ee9a3f7709613f694eb296f15a212ef6587d32871cfd4bf8e6f21ce6478b6de6eb0b059582ddef34d095aea9de720f6725496b176ad50e7689bc398e2597fde5b19572c2f5058a534b86b5b61849280a0a6680beaaf5747b548490425fb9361ce6f61dfacad11aaa75b1968c2159c7edacb9a5a22af2f5bf0583fdd4a31f69dde5fea9471d0e8e723a9d095aca12252dab82f8b2caef304cee9a07c76e8c76808df2b37b5445215903058e5721968849356748be4e6cf82c5eef1b1fa1cb62951109c667c8a2e7254a8c6dee1835775fd95c873de7e849ea82428fc7660cd152775cb0dde25bd4a2f72d905bc4a1b3310e5663c66c14d17129b3378ea42b90cacb2b1ce2656166d172d87e3b19a3ada5)
(br 118
(pk 4 6 0x72bf61a398a13c735bee2ea3)
(br 208
(pk 8 37 0x4d3442937156a0560df819084a1ddd1ce4d86abb66563e2e1b3628655e995da50df0578effbbbd5a70df23f5415e974ce45187a5140e96c50fca59ffd54d53abae442479bdf5db1dda65353bcf435179b3571bb14dd4e761169d3513aba0504d76c5ce50aca7c37f69b4efeafbaacda42bc55489b46395c8655d2a43f0f8bdeea5228321c9bbb5bca6166b29c89b54c572ecb7c87eb5de2b87c941f98b4daa1c94b2960b4dc6229c6b4278729ab23a9b64135b3effd287fb41ced1b94dddff7b8f8052f5d3cccc3beaafc57a5cacdad51141613fbca5f5298a7829ce875754a331bf729e564a5c866ec5fa399fb54a0fb545fbdee20fa8ef95aec3a9148e653145c3ef5194177ab67958ea3b9a91a37b)
(pk 9 28 0x2e72c253ff94fdc5e5b2a4c7c88e77e6f114b4db4a1cf785f2b0872b55bfed38bde622a025b77ea97e37ca1b7a8b87e395296bbcecda396ae184272cac76c47c2f2995f6b14a732377dc0a29a73904aec5f3b58b5e13c53735fa947e0c95f040fddf15e7aedbd98bff42b0fbdd4a0b114a9258c1a57b9bad1439d6a6da6a7368d99c970ca2420b1445bf7fd4af74884d1d2def554ada42b38dca7ca6a3626c2ead413d4b5954bf653192697296438a5191416afcac51b2df33465216182c3f2a54a15f8f541f176ae15aae47b3938c4f7e8c651b8bd6afdb153427c5d3584ae9131c5619eea6e651d288a0b57ad865528642f4d5ef709e122596df2623f7ed694a1f8241ce295d6425fba58725e912948a5a0b7b28daab662daa6f787768cc564b78f28d0465618bfa31ee972b0317108ef64aee31cbe58e284fa8b61cad7696bf6df271dc7222abdfb77bd46ea6b141fa6e352b5572195a817705dcb60b114ef395784f93aecb55737a8986036b6f517865e6bfbb648d33e715c6572e7bc2ebd97e3f3bc2d867b9c995acb06956b272d25)))))
(br 118
(br 122
(pk 8 20 0x145a7fe846d7e497ba68d71609f9144d632b2b5b0e5f29af762d931595a9cb29aaa2671eaa2d532b072d8ca055ff9ceb1c81d646745bfe43ba935abe63ffaa5a22be5eac5e64921d445bebcb126e63d778edea539a74239317ac696f718ed8aef7eda7bf3e5def53fe8b53e8885d7e7314657abbc7a06c12482821ef5fe9ddf57aeda2de764b88b5f85fbfe595a1c76f74d1e81c6e8cef137ceef33a15df1e81486b25b558d8cd840e3f)
(br 142
(pk 9 31 0x5e176c96b977bda4efdb0ca2e48b6a7c6af7a9cb457ac07f7126ff8bd0a479694582c5ea1f9381c5b87174070f11d8bdd1803a3c55fb69c4b4d3dd1b8c1607ce700ac0fd607a8d440583ad9c9b3df3480fd2c34d05bdd0213d768b53e894675adb04f3fb818b6d69d74090c3e1be907cd62f51c39dea3192bb68149db60a0ca1e4d1f59c0c178f819bffe36d3b54546fe651e2b14df546d961f50881bfe5b8bdec86b28562586f94ed3ebb029b68b42b0586afe17699ff096abd50eb269f75d84f530df40a2ebc02c1c633f5ebd6435a3146edaca6aed4d165cb207628b96c55e167cc74e0687470fd32ed8df6088eb90fe183e2c1ff73482d0ec12daefcef3cf60fb4ac90ffc623ea6bb21d1d2769f380f56bb61ebcfff01ecbcf22f04f57b29adf5aa96407b6d4b126922a35458dda7578ab14622ba68c45f583d7269ef2e6285c3e688b2f5198ac90f7b4f8f7fe20417dc8b42d323945ecb711)
(br 117
(pk 7 24 0x3ec41fa4f64426714fc9d8285eb198d83da7ce555a60fe888749a72dac8bde76197347fe531dbce895a9753ae13da2d3e2ef719da6fc05f51ed0ce5f30f69b8d18426e33a4c43a5f236337aa8de6ff839a71794e9aef60bcebf79951ca07398780fef010da494c17c5ff4d595e768e9c338fbdde6f539)
(pk 9 33 0x3959c10ca12bb6c321c3934ce695104854bfcc43fca483f0e72ce17f9999efa70972781e3f05f825577f71abda7c674c5c123ee7bc1798b9ee6cc155d2599383e808ca55b9133826e05e21cae61ffbcd1664e3369cd65a511ba63ceca49a7feb60dcd8bb5527203f20e155324945115a7d355e122e6b0b8fa1cef75a76894455b21f855e524afcd8f62c054cb4f9556ddfda2814355db61924728b218cedd5762d85d21a649d65dfc6ec319c8516bb1c8f825eec36ea2f5969c25ad8e4672489e09f3916d648be5346ec368b4df9a52718c92d3a9f04552eff81ca21ff59822e1f94f9407399b1e9268ceb79c17535faca3df7d0fd6d1c13ac96535fc58f6a22287ef31b199a2a649a318c8b6f01ffcd2c1b269e9e3063b10fbfe5bbdd68aade78bb3e1fa1c93b059f4138dfdaea0b69c3fa4c1f307beb939ccf493df87b51c9e4cbf0f969b04bc1810a87e8d56553578dccc037b33acf29a56584634d68aad1145a1c6704bceff94e9aefb445419455e1f9a50fa74234f5b1179ac92f3bcc6c668151bfeb60fc04eb07ef))))
(br 122
(pk 9 39 0x758a70861f6aad4f038b9b9596e4939e6d9635d9046355aca33977bb09df04eb61731d90fde656c136c39d5449f33bc1432bebc11ebbcd66560a7779a887669c13b9b21f54caf2df222cb916da777bafc823190e0fa9aaa519bdc8f29c8bda3d7fdeaa5848dd18cb1b75be58c70345bd4aa656846717e3382c25371e3bef019eab8ef0e4938217733f4dbda6cc8223fdca2a5a68edfb658efaa1228fabe6c8daa379a1dbec74d45b17fcb5d66f7a9b4f492f97787667070d3bff0e8bcac390509ef3057877ecdebf2dcac6d8a2e9596656a7024edaa5a4977bcc1df24a30894effab8d33f2734e769cc4da671160eb466709345dd38ecbf382920b3154826681473f7369cffe474236a1390e7f28759cb28cec2faa6532b02ccac9755ea7377b043d6f2ca4bad6c1cafcb9dde63bcb97f345a860bc5ea1c873ff4221077c8cea3c53cc495b6ab6c045a3f)
(br 114
(br 168
(pk 7 29 0xa609e5efac9ee246b3b879abe61bef7ed16a616f547c8efd3bcea6f06dfb69e39bdee43010ed69d789d7ea404bc85613d23fff2b1cb4ce42e7d507e56f51c93c8de93d59599be4657d6491b7cbd45effe28a7aa9a853758526331d4f3c45e3d7cb15ff24d189254d521329ca3f)
(br 96
(pk 6 22 0xe317e0a960988a729a808f7958cafacabcdea77878250e736078d88a551f0caef490ccdd608cbee758fc9a1f0d172bf5a303f2257ae83ea61fad28c65f9)
(pk 9 25 0x167ff0c3555c8504eb516edb1dcecd3f791d572b2d1c8b4dd2afc62db1b7b82823abd2e560f62092d0c9c94b7e32a020543628bf2ae51b07848fc394052426c748a946d5d8a49a3531d6ffa943e2f40e560ed364ec1c449f056a09b954a720bb6263e560b624987305959df4cea3de994e1dea0c7ad29ef4c0d0995d7417e095d72b0536982f39b93061c49fbc84ea49fd5f20a179ddef0132b52999aa1d415017ca4e0f72a39cd5771796549cee2f473b9253a691e575cd2e9176d7f95927a69b467b98754ca75e294c7ef61d8f62687e0b14b4ee132ab374331d462ff7cac0f13e4e53bdb2af94d3ff29d28e553c0982ef09e6e8cd8a2f4083d23d679d2457c31ead939cb5340feb0bc49d70d472c303dd672c8d300a137ee559493ada1d56d1537ca1ae0875bff272d0fb4e56c3f3f1cafac7ad565bcdf26e9d776c6e8f8cd64a1d86431b62f7c7775fa8e56979ec360b13da738bc86e4bbef50f1cafc3913013d45b2f49055e9e4d2b0d8a8560825ff71f9995c39275b375caaa2a9dca97e62bb8fc62f5157cbbb543f32d9)))
(br 106
(br 121
(br 167
(pk 8 29 0x62772e4a2b545e17588b86fac95a968277796e7d9aca7d3ae8565145f19277835c262fba39c0bbc6aa5cb1e3d2dc8b7da14aac22eae1decb4fd94938231b36a3ba2eec0df04e66b15306a6cc7bb5aa609797365289551d01ab22c9253b44a21f3baed5d2a4c622738cbc5c634752a02f73050ad41e21ef7b1ec5eaa5aaa5dfcc1dd45dabea8c12d43a155cfb625b82dba8dcc1bb6280cb55d62b6f1a844c11ecbd4e0ba53a05ba2babbdfcc13d15c7bc1492fc3ddc608f4fb626e8bcfd0583da71bbbae4a96287caaa20298713bdbab523c5e2e911baeec86377b7514e5eb3168645b785e3b8a28878f6c9c6e98c6ec4ac21779d76136ea8afee54aca55e5108ee855587db52687799ac645c3bc4d5e51b9cb5d5c969c78a39769ba7a33dca8ec23bef07)
(pk 9 28 0x64dd29ca20f8e2aaeb7d0aeddef408e716933bc1cef3b103b464bdb0ed0dbe9af2cd5f310e10ec7c10f6eac0421c70fa1585268b37a038f179dec7e20bf69e8633bded76ceeb2a1d5de52380fd5da1bfe21e5beb1e935a86587399254a671de492f71a9e099bde6420faa9110f1569c808c85efd154afaa15c6522eeaf0f713b57dc03f8dee325704c8f29c92eb6ea8881ef62e3769d5f6439bd98c7294dd619cccf7bbb95d55fc71ad17013a9f0df2454e2d508c285d221e5dbd11a7d4fc2b57867153bd76f6af491ece5e30f95d4b41eaa489028ad5d4cbbc62e376bcae516c956495d987221f15d683d5f1ce77aed8bc1e850caba5cd79117283d8bd8f77657a9cbb89c55b24739962f6e08671b4dccf3983dd63ba1617babdaa1f24f11033099c1fa51ec17047b72513b54e633f79b4f6d3abd85963b77c5965537e1df8c02752d89a7d821eaf1dd4f64e30cab9825957d118edf31ed1e36e3de2136d5a4432f7498187cce2e7420e5fffdca3dc5))
(br 115
(pk 9 31 0x1856a06d3baf155e8e51513a11b41e8596e6573596ef310a85960b7594ad399f04c4ccc27a72ea96a5e0c9671359cd84db961f98418675b91e2f6abad577e16a8635902cfc177f413bba97565374a2ab02d543bd2f9488c4ec22615b9b019b9d6b4b4c86f1416ab44ed3b6a22af8089a89cb71790911a58f50157768662c43394eeaf55ad577b596d52ad198a62b144e8e6ccde6d36bf49c4b17b2af5db5552579b57ea96155bcc6365d1536454d18ddc11b0c716358782c8680f798249c8635b0e0b14fbbf0dd6e052cd595f86033d02eca0ca8bacefcb19d2442e08ec04e0f575dfd13aad5e8e54a2d465505924ca17e6d0a3bd29ab1c17abd19447aeb42b29f6d0df23da75583d0d1129dde54e5635b117b94cae38761e3387e808ca2acedde84c4cccaf4e3b8bd65de80b94d94b0bcdbbc3f728cf461bda4907)
(pk 9 30 0x120fcac8bda338cb1ccacea0cf827b03ad5de47b8cc10f125fabf1b1b41f9432e5b09958f9322461e0cdc46087bbf7d0f61941c3d0e339d8d983ece0db6e2bf1f9723da96ee3db8c1fb3014d1701f01da5fa3dde07f29ca57ff97e67248f603d0a46c818cfd603faceda267a1432f72ab8db43e9adf4ef958ccdd798ce4961bfe218083877bf2b9240ddea3203b43e6cef1fe286cef8082d32066cc8f2d090bcd3147e19fac5e875da3a2c6565b9901005e1cadd70a551b52a96493590f165b94672d0fcf4a58f6bb16b4be3caccadb668a19768de8f7296c30795ff1978cde68a9ce1223e9660bda13e1e296f7de719cbb4ce6566e42b8ddfc2e9df6a163dac9732b3da9485ff0fbacaaa36d1b40ddd39c24daf688bbd46ffc72dacab83b8cb75610953c7a93078bc2f07c3956e5da03c48f9af2b06f959acb63b07cd32b613288ecfe57e647808ce0e0b97fee479a95196e2f29c8f4b2b83f2b39a95022ce560f0ec1cf62e84a32ab08b8bd7efd77b69b3fe194ce5bafd5)))
(br 155
(pk 5 20 0x547345ebebceb3d6191723d09eda76d798cdc63d6a8da8d4a125b)
(br 121
(pk 7 19 0x1fc107d08b1ea80ed491eb026ae228b5d6b704426da7799ca5e28a35c31683395824539754e4faad61c2f80a94e552b05eac2c43d9121627d1a9230e48f7824671bb650ada7cae8b0483858c0c4f7b4ed8d73c63944da8c90e651a71e73dac5)
(pk 9 35 0x1958a3d50712c38ece1839bbaa248fe759c66cf8b90597959ca84d57b39704caddc3c0fda609d572127cb4cb3e4303ad43c07a9739cb795a444572908b8cd72f93287aada154603a0ea9ab6704c5deb8cccacd8ea193f45b42b9c2570cc3ecb1948417ff11fd4650615c79c4838be5679c974c181375d750141eb51ea4d0e3e09b22580eb6032baecb62590d64457b7fdb7ac2a4f677178ca5b5db0f0653b0703ece432ba1710bb8ed2eb3d42c1e4735d50b0837d5362f1e8380fd51bbb659e048f2763958eb4a1043f140f5299c93b14c5f3471b88a16c7df2cb613998a845b2281f19e764ef86a01c85a4f6e50f5495cc36d338b86e879b808658b10b2b5a15db58bf6bbcac7a8519968cad523e7957717e652b99b5dd079a8be43f754597195b6d2bb8ee2a7cc0c670b36aed95a1aae40a7741677c13bd4b462d5b47a7319f925a33eb081c485ab4af31e9cd8225b2d460633f9c776ead565b690bd58572775e78085f4e0be56652a23fc8caa3314db149))))))))
(br 118
(br 142
(br 99
(pk 7 31 0xb3e097d76d5d29f4fcd9abc0bfbd74359b465aa64deb115720653db80cb68081dff5cfb9ee8e377fc7a06f33061db7620116d83ea0f9734eec406e46f85ede51953fe15728d01c831c1e5b5c85e07d6aa01eab896cca17d82aa2ac77ae0f4217553378bdb7b2037b9bd76f53fe846edf)
(br 81
(pk 7 32 0x1f624179d3f0377a3cd14cf07cbd86ffb6ec2253f4299e37352d75616dc89f178263d404db7fc0987061bbe9d7968e2d9a018fbfedb8dc0ec53f6c6b9a64dd3887479b7a6842f75a9a4f29dfb004b64b01312a0242d3b0c7fdc1f0d36096df535ec132157472cb1b0bafba9fa887eb5ddbe32dca0d3f23d6f9356bf6d3f9809a3cdb1b091d9fa3ad18aa65)
(pk 9 30 0x23bbcdb61129fa6cd0ea60ebd6f70d61f5404f739239b194f51ef04654d79c7a03edcb6b45a3909c4f390f8284ebb7caa0fb78b6c8dfe62abac67217a95068471bee3ed3a1dfb62a623ceb23ceec387c662dfbfa9dfff3d4e4f7366ddbc5b5507bd6c16dca9ef64938c4bc54650bd6e341272ae9ea6c9597d33af4e07cbdee2283da786a0bfac343e0f18c861c2fdb9347a1bff0194f9307d9ecb069b628d77510d9fe9ff238f61edf1ff031eff5963bf368a627a8f8ef2a9aa788a8761bdda283349bfe9fa1cdc6e99821e153285639ffcba32a87b2c65090bdbc4b4fc6c2f1f29e084f17d6cebd118cd153983a730d085ef68e76dc1f5a43f9c1f75cd1bd86392ab6ed3bfeebb7cdb865552a7254cb7ea08a341ef579c87dc2285ef5366133639a2a955756fd183395092d2a9bd46f37b98e5a043e8560bce759c9476f9466c1582b3d8d3daf)))
(br 122
(pk 8 26 0x74de0f1b7d60ce83f556dd8467c352474f9bdeb8aab69ae6593fec3610fdb6990f01ac9bd96d3e07dd50964d8cc13e609a305daea6b79a8c7633be47351df81d265b4799439be55d5a744e0b7fd647612855f8df1892f95fa68aa121e6fc42584bb25b0ef1c044396dcc0c8633a6bce330962bf38e8c0fea5f96c6d1d8bcf199ada47219e1c3be679fe5c64363c1140fe486020751f79ee4fc91731d5658aed3487eb19604d621fe524878e264bb8cde557ab75390ca032e853f534246da29fb2c478e5bdde13fcc41db85743d65c61b6f03d0971afd42e0c278d7846fdbb2ddf7e0ba05eacb392084f61a7e2596deb90f9c32b2d8f11537d4f0ca92873f51c68974cb1e7efc83c6deb4782438b87eeb3d)
(br 167
(pk 9 24 0x3db42531d718870480978dce7819a2e360c717dc77647c56c17798353bf29a027a23ad8385e5b1eb0546f3ce6d143a4982d20729ce43995795eba15e796efea05b1aeded8f588e81c680c3ddfd34331178020f18d1c843f6dca8f58ea6390d17b15f91c3fa2e4b17ecf63aa6f36dcdd96808359c370fa114ce54f0e4488fbf2191311f8843c076fcdc82e482c8622db84a02541d6baa355db929319a3b2deb7e917b96da707a486f808a23a0b0340482543e404bdb70ffe7bc80b6e77fb954f7d3d91de99f5375379ec01608f41a76251ed117b64318dca808bd31828437dce95e00950b87508786e1f8b8a88aae96cbf42b2e5bb3941c407de385f4e238359c8532bf457d1f38c6b2dbf609875ec558f9316eba3307a3a7e1facb4f880f423d8365945aea6b32f8de671971bc8a3dfab4e1f390e893c2718de514792594316c1dfd0841d6e03152153172dc7127a3dbd54114ddc6f9172aa4ad)
(br 172
(br 97
(pk 8 26 0x53377bbd49900b09cf5df425e10f8a83de72a9ef5e2e6defd080f42bb4d1568a7e22b7a39b71a2112e85fbdcca1cbfdb902378c06db38db72e6271df8f97f5e579983ebf0f1ec544cbd9d644ebf39116b3a30cd6eb07c688a009d37d4381bd4dc1b7e1d9a4d0f07dd7221bf9da72bcb9c82e9157dfa1cbf1a22989ba381f862dd55a72df98558fc9a502476d97d7ec78ab17f43a4ba0fe9c045ac00fb91c75348d002e6033380143227c3128e7fd87310fa1d1c457b90eb61a25d108a9157b0ce6f90d4769fcc1af92d8ba9a3b0c37f3309d878f4ebb4e2aabca7c8678a498a964101935ed3f0042e1e79aa88a798d3a40a10be9dee65)
(pk 8 25 0xafe533a0bc7f44876b31e2f044c7b47cc5319b08ab13a37bf0dc479d0dd23d60dce95dd468f5abf8e874aa3b6ceb01fe5371a4503e73a701809f1ff721da7421cf871452be7075c78a4824453d92408a3874ab4ef379fe49121475d9bd0fb72f2d172a9e774e6c2729f57f79d8f0918cf746309c7acb36d0e33fe95fdccd31ca7e61a8529f1cd271092c3b678db82332257c935b1c70d0055e0d31b2f443b0ea7338f0b7563d0868cde68e19fc9ede5aed3c8479d69de61a7eaed5499f5e5c346acf2f6cb763dfd43954747cfeb58bb0837cdb7429cd27061af951caa7ba351aabfa14eb93bfac3c41a68f9882e625d30b5aba0081169c7f43d544a079866d31869831cc5fdc39e8b4ea6840f1afe6399468b9f9c2aa8fe46ef74d495b))
(pk 9 31 0xee9d37097fde64363de765a1c0d0617915d6870fd462ab419d728347cee9cf7fd85eea30fdd66e7587d961fa8fd73332de73a8ef1d80bacec7a4399635e7e30666eeb49ca7f1cd066e3ef407d41bb980cf6c6a9a02d3bcd460719c86e36dfbd971c873db19cdd268459234a2db96c86a63d7b67319c8f269acb53de62a1fc888f013591e99c80043f1983ff935bcdff2171867cb003ca1f08b1cdbc883567dce5d20fbd477e5969fe82f1a0f53c3f097fdd69a93c5467595fa397ebc725e753d3a94d222bfd101c387e33b4e1f759e7bdd5bef1c6bfef1e436fbfcc61ef80b0c2f19e3caab23d5cefe8535b8175d797e724389f217830ecd65968ce43475f85e7651c9e69b2c454ca09274cc3e30fcfe5d6f716ebc7aa37f522e30fd0eb9c72435d17)))))
(br 122
(br 155
(pk 3 4 0x369cd0577e3b)
(br 142
(pk 8 28 0x3f636d03db6e4a73b9b60eee4b9b5e6cb1d995ee07929ff1cfa9c6b61d83d5d185683ee5be89576366d6dbfe07a9cef4a38fad965b69c5c1f34de718cb461087a3aecee515f8654f0311cc2631e1ebdb79a2691edb0e7262240f2d5b297dc872daa81e4a1968c43ad361bebc721bbff50f50f473bd795f7e32b6c43d2a8dee12a78196de6c2390e5ea6c672a9b9df21c23dbcba84bd584b64d25209bbdcaa0f1cf59354af7759554637c62956937be5d425a720b78da4f10fa86f8aeed7a9ca22514353bec43dc6b228dd91ddc9ae7bdcaa213286e8cbe08f5eb4390f889424b46cc694aa3b0bbd68d013d)
(br 133
(pk 8 26 0x1a2a33d4eb4fbcc033ac43951b68cc4a93626dbf17ff37390e1e638f561c3af9eaf906037ce1c10261d327679aceba438e546a7955a2576672c735fa11251d463a42b621cd20d857ef712eb4e77c121c4a12e39a79b6c13114c1732ccf35b3e64e42990b1ea1659ae7214c8ba8db4ce2fa8e59c7f303da12e6b7d1259e2df73cf0c2f3219d1dcc8e84f9bf71b082c76045eaff8e4a2250965d9)
(pk 9 28 0x2d170bd90ed29ce094b6490e8625acef52f90de52e2f522f8a2b4ebfecb2bbd6f5390fdc12583ac38968684e52bba294a53ab68d8bbe5d7826d8968226c3bac4a259d8098cf75b7b6bbd270e555a2257bac9270418a50ba6fc3b45276d53ccf26e5be48705837b9a3d649c14cd5f480b9e0dfd655f4d9cf0b830ce0f57a4ebb0bc165896f98e3683aa8802f712b695d5a52d98748826574b74d2e2961ae88ae8bb7bdda779894113ad5501c139fed8679f857d282ca5fea4407cd2ef72dc3bde8087554ae82277b7e0877d93921a4f3597c0cb74eb8e9bf45ff1da7e25e3c0d6741d6fa51703147acb4e40e743512954a5b38225ace9fbe70c42b121c82f777abd641a3bfe57489cbd54a43a09c66ff98d295d227747b326dace019c8266cae977c890ee826c8c382306cc3d795d439d0c0b5a89c517a9b90eae79e449a5ab2d10396e5cd2e79823061d4419c94a0565286fc169e1dde556ddff07b44114fc4b42027d7bbeff8de5c52d9daf7396dc51f503f09b4186f8d96f91e6a5c17cb2d67615ce4274171be958596f919def83139b61773297bc092ea4a0b4fd337e57437eab6a3))))
(br 114
(br 142
(pk 9 25 0x758e5eea36dc6cbb4d092a9b32a59f08554c24b729d5d1ca8dde438efd539dee8e36db7ebd2563d7acb46d8cbb4a3361b2a3be4ee4bcf03e23d9686e7e766367305b5b75ca8cb7753d49ff5a3e13e7a9dedbed5c96955ee22856690e84dab6a397f073de3e0dfaa69d68f6d0695519011f21713d13f32b7d3523329d014d1c84a9badeb64ef6d799676fa5f1e8c469b1db4e1b55157acaac834ca7a9c94bee36c7c1f5b0d16ce169988dd194d64a39adabfdb87662db3d97caa121f758bc0d96033d3d4129ce554a8090ae5ca066c623b1a32f995d1b1efd68c60cd5b304cbadd3dd3294434cb6a3dbff5a28d384954db2c374651cd27fb706c38769f9657c7aa31f0dd290e84a54759fac51cd5b239cdd17b922b4c2a397b9096c655749a254aa6a32d1efd4dc2ad38bdb734ea718d72066279a2283e8455394aad7b81f9acb212dbb9368c2a65b9cf529412db8d2acb75abab217d32da8dff28ccadb5713fc564453d988efd46cc6b51d72b2228274a53bfe8432d39b4bc0c5a195b1ddeb9652aa86e8c7aa6d2d960b2fd6d30db1bdbb71c932062dcd7b64ca1518f588edea3b9ca7e3e21c8ff52df59ea65e3)
(br 154
(pk 9 30 0x1997f279dfedbfa53409e8481c345a162df377f0f70ca63230e9af81e031a7a90927c75f81129cb4174cd877319ed87ee8a61bea19489795d05827bf4812ee5a2fb22d0319b0d27bcc0894f342d472790f26b67949e1fed69f152798dd90d9b87e1755a0f23afdafbc5a32294cdbe9ac1e931bff4da7a0683211ec8800975aea99519e77ad213ae4323a8bd8c9dba1d8d192377dd67979afcfb0df24a67a070f7fa21af9de16096fba4a7dfd8672778ab8dfd51bcc5e9f8db0c538bc3fda1b5ff93bcb5a74d096d808ae81cebb63da6d2b627e1f84864ee3bb2bf498ccca0115b0e4eacb680104c8fa87569eaee75aa98c040693a9e6515dfd2d31f352a455d2a0e61c8a150ed3528d7d65bc2348d0dd9efebdc37dae3574e3809ece7bd50e445b46e7d8e51c55a75fd3026db46535b360da9a8d1e4584661e3cd68376bacaaa317bd501f9c1)
(br 166
(pk 8 25 0xeeef2d1de0c57086fdef2a156d9a158564897b3ec37bb6e09b08e9bae42a323bbddb55dc6f93da27c10ef39c1e5af70227bf198385f2653bfd4ef3e5896b2db70fbd5fbb24732ee2914d61be59689f05eb8ec779577db5ea5f6587c5f64b8e7e3402242a4e0892044bd7386abf94ee486e199def0aadc7f5c674ca0eb07bce698c1a65394f92f39535d0e405a9ae45e7b69f16dc137bb68d83d5dc1a50bdb49bdef3abae3531f9b55da3)
(pk 8 28 0x404194b7b566362d978867a309eadc8e49ef30c92548083c65472d69dd672404572f1e8abbc73ed86591074b4e895e51c1df3192543a8f35b4ef71de27ac5e1da6093dd74a6d14e41eda5b026da9a3ab0c8f1b69b4f8ae729a1058c34f2ceef710b2d68a7b6383c56021d405b4457bb0cb40177de7593b8a86fa8b63d9ebb43a920f17bae9a1c367e2994ceb6802ef9ddeef58083dd6d2870d31807890ad32104d74e4f75ada1cfab4e31a7e5b911de77396da5518a7a383d226782dfda66d1a07cd16a9e0f7eda7519a2b3ef719a5fd22245a724387468e5c7ea4771d749b84daa76445298b4491c8f5b114a6372cda09c53f2a30d34265c10c6ba6b612483224f306650695093edcd16e65eaebf9))))
(br 106
(br 121
(br 142
(pk 8 23 0x2ee3182f6ae8da275a2df5428cbb45564ae0b1d927059b4ddfd1b6178ce38ed38bf368769cb85ecbb82f777a84865a7d721e0dcda962f5907a9cbc9ed1f6365b94820b23d6728b3cb7d1eb4faba7e8ec5c54bdeb5e38d4b1e8bd5edd56407f5da07383c653795fd4e855f07af66fad397ac9fd53f58545797d9cc18e6d75ad15d84d94b1b1e8ecd982c131945fc640b087aa81e6debef)
(br 167
(pk 9 26 0xe3215910f78841a455d0ba9eaeb58b7f771dd0b102ea55ddf615d8ccbade551035d153f5651e35dd87c2fb93d54b0f15d772b91e1f5ca9c6b44e2e1f5a0ce9d112965a121d6f0c8a83da729fbf043be0c71e671cc90954747afe8cf1ba8a80818d62ff521c2a6ebe15a797713e08bb6ce381cc1c49115ef18f68afe064094b6b77c1724dd57c57550bfb62260adc0642b3ae744fded3857d2e0a9c1d1ce9e0b41599e5f5c96b4f830a439d8c6306955e992664f8887c18e2d724cf4739acbbcaade2dc1f1e3051e609eb17190a2253fbc37707686454efd107b4e4463809f7e9111f2225e0c911c1553054e368be0b928e1a371d94e19718bc16b39ba0f215cb4eefca0d627b63d1c2fda8524dcca769c7348886546e52bd91eaf03d5e89dca6f1d46a5ce3063ba9c818897c771a6dd38a7d6e08089efbc2dddddfc9bf)
(br 172
(pk 9 29 0x1d2aaf285618c966c45c551dcaeb3666f19565ea515ba87432598ca6f798aac94edd69671c44195d9f66b1942cdd4df721575e9c7b2a878aa2e89c445accb9386a457e09d1109451f3a21b4ff285584fb787b57438dd76e35783c6e83d8c06bdb2ce8641fde3d9942ae22a832cd73bbfcc1d4c8220b44e1f04d76d4a598854ffa8aaf579c70dc5f4eb421abbd5e2e0f7b42864d49d17b8cfdae80c5539c1e33d05dc29f1f65b3e32a961d2f2dd195ecd9b134639dba8d143d01474286cc42aeb1144ebf2234ad3a1aa3a16bca57f489f8ebf81316f727b574fd0699432afe8e85598825457a45c647aba32a15badc9780f3d9d5144844fd68b751783c555d57f2ac9111ee454b104645c7be359771c632c2869cb1d7643c8865bc8b33d826c30cb139bfab25750f296995d83d4507d0ec7cd542174fb8ded0128a43a9ecb2fa3c04e2a29faf5f8b4cab2dd46ccbcb3f50fd48bda022f07f781e446bc5caf2bac88dd373acf4a5852971c7ed7f53ed)
(pk 7 21 0x2142b148ade321cf41e732ccea391d5432c4e1929cfd593b8bcc48ec46e33a1719f66b2797794e063d1eb886a3f2ed0e9ec13595743253887d4559677179577d189e8361d723b7fc32ae90cee8e1f590365fb6dd3bc854b576fcaf30c3de607498ed1d4baf6cee4f2ae8c963dcabf52c1701))))
(br 115
(br 142
(pk 7 18 0x15e3d19b07f295fa730995763ae7f34d38caba578e588aec6dfd51768d154f9b1aef6e457d194b9bc6debd4e0de11abf1794bc77506cbcb82f57345d3ec32fd08ce30d5f2c434a0319727c2dadb96e366796e86c297ec638c11bdf8ce68a3352a3aba85c3ddc264bc82aeda5764f04e9f0c83c5d77eaef)
(pk 9 29 0xdd574881bde3a921dcb3bc5f0132f6ed38b95488f587e0d1915d82f046567470fc6edba1122ee31ff4075e4fcc1a3065478a3acdf902c4ba81cdd06faff946eaae35763d62feaee9f19f5c11755fb4faec241625817f18c0f2785719729e9cc6ccdddc37ef02e222fc65de4324c895d610ba86527816ba80ad3a90387e5f77a110c40d741f828e5f0d488f53f03edc49d39caaa576bcd8609acdfbc328e335db94aaeb69d1e15c928ec41e91773295e9142a2255065090c0e3d1b96e737591eb38cc3f598bf7706c369352d1cae9117b2efd76ef8286a5fe9f222efedd1c9bfef44e44e8f0a2f2aa8bf57c40dc15fd78e6eb3d1ad5e8e1fb13283653e32b15790e7195bb1114fafa9620c2b2b90aed0a11f110c97e4f574539ebbcc6621ba159819f7e6e6b6df055ef54d0396e2f725fd59d4f032f92274ef339663d75b2caa92238dd5c67a15781cb753d67779ba89c92550380ed))
(br 119
(br 133
(pk 7 22 0x1d9cd4692c32a9cd11067750be14990e2ed135315f43433c8b2cf31dabaf54fc1dbdbd57e3cb0e69221303d222d9ab604c488ccd7727e05bb8ce870426a483c09b6f04e6373308f7a8be99e0f3ba335fb3e0981f8e0873c10d19dba72a121cd1c339bfeb9d3305639f2768e639ed1f85bc12f)
(pk 9 25 0x335f97e5e3a85f89c6573b3cdccb301f797e840fed658da9e614235b0c3418ed6bfac26b57f68ae4767753dcce368a7a8ed7c5e22b17d36cbfc60b079b46f7972853597cb4dc39ad058bc6c925c4c97f75037f55e1c95a68bb0cdd613f5d14f924b30d29c3baa777176194b5517a1834577707f754990aec5c645a06a78bc131b6fc106e666dca58fb4206c4be09f18694e6134529d5c1bc09989993d78130fc15b0f5b53261e30cd667a9ef16d965e1d509b69e2dd7461a9fc6371983c5c35cdba0f569de6eace6cee372d8dddb739cdce4e3aafc66b4aad3e1be2f59caf5b39e0f009cae971eaf66b79ab954d9bab450b7eac2f31d534323d912966cc634fcc16c6d1404754d0361afd6954bf915778c7338ded8989e95527aff68f6e31b1b74aa416d5aae92c71ad86475a3042366b10695ff7b28b4f9cc1ef6dba0b68a8fbc1cf635a3bf1e0ce7bac1351a686cafb41db750103499b745acc10b1795eb635a8c269e2d398d9a7cd4f7b6d9c17a8c8f6b0968a213fb53f2e43869826e462216f4408a9cc107eda9a6d8265be3199a281767179eb221b424d2e1794be319c340e3359c7ad3e93a7e914d6cc2f0f77e5))
(pk 8 27 0x3d7d4ce6b665517e561923ada963aa9e718fe8c1f99485d6656c564b339ae736cd994b32836c72b0fdca33b8cdc8243b4374905a020f0d86f683c751db2c328fd6775a6872878cd110cad6f559346372f81ecac8f444d9acf96410fbada2982850110b68ce32aa9010b24ff41ffcb6eb958243284c42cd2f32b7b1ee204cec9bc66dbf2a87b6726983b4be044aa3de532d67466ddb4d86c7e4797284374c7017586bc149af0ec857e2f10eea5cd74677587e89d35ea5c1f060385c3f65dcad025eab3d195c93de0b6f5e5c191))))
(br 142
(pk 8 24 0x75841e58e6e6c3281613b836d3ae7179d81a89cb26627dfdc41e46a67b96bc68663b94fafe5758dc37075dd2953be1dff23b79d772374178ff189ce6d89f1ac46fcb312a71badff179455c86aec490e758d5721dd6150f68a23dee799521f6b1370132a09e274e28915f5b12ba9450c826da2a0f7d86e94e45a3b8dd795d966db8c39daa5624233b210bb86818ce03e24780d8895c22155b9ed13a1dff3785bfdcb8cb8720f0d0f28adc643e5994328a577196bc8f048691e6dff115b737b8d0e1f07d181f5a3d5b)
(pk 8 29 0x55b5e65f7c87d0f1d7233b0c391bda2f0de2096dd3d0da9e76150f3e42a6d8c04368ec7b0ce7a9e1f1bbd6ff8dd0f238f28adc63b43b6c390ee1c2caf0d8d3318a451c7a55323305b4a2b43b8c1f280922b6a4c682434b36128ac4133bb94e579c811bd61bc4f8b4124785b1f307de764a7879dfb5a73903c960906bb86da727953c1784f9abdb5a775a8a0f188d81e530859deb32ed012079464ae09ca2d20382540eff9bceeb94ca1c825c3a1bef04e09665b9ba60e1b68aa02842a211c85466b79416374a079cdde363d1d9660b1f988741ae765bdd1c82099083c2eda9953c240c548794c4820f1790a1cb6c8547e6506237956badff52ad94a170c3398b9d0b5a43012dedc608ca0515945718ed86774b6779141e91a3))))))))
(br 168
(br 100
(br 118
(br 122
(pk 8 28 0x1347a43bac9b0c75bf18cebcacc485ae8b24bce5c431c2ec14134ede21229c6c589987ddff027afd402bccba94e4759cb2b37904ae212e33870f5ea42f3d8a6b1c88aef0bb5d824936213170ddeb67ad1946c524f21c436b50e21417b8cde71f89a3f609941f81276cd79a5f90694429a6e2c775220a27dc6cadee5e91fea0dd0c39959b798cbaa0fcbf123d9af46637a60a198c5ac8cdd6872dbcdff1bf9)
(pk 9 29 0x10f5bbe3245ef779a6a531b192efad5ba4e0d7553da172d2b16947724e36ea35e9bcc6c7235f0442f62d9e8e55b1cb074e60979890f7c5bcd71437ff03f5b18783d6d662f9c427b35c6d27a2d729ac042f50ad9afbc79ef93d5e67689a642f2ab3bbd4ac23736c3359821e43f58ce1fbfe92471e9854a6be57fdd666619568c5b1ef04ca16924b194a8260b1717baf4c51fd72412e13d6d751efd46ba13ac3c22fc884547e2994e92332f3068dab7e2d908bd34d1bb4bbe6b5977b0708859ebb635a9c17371c37d5fc5ef716ffe7abd835d0af28549a1cb625cd5dec151aed8c949d6e8b61984c2f367cf5021b915ee6ba4c4b2daeda2d82c310adca71aebff598480b5c660549b3e8730a9d163d5ae0511539d164143bcc5e935b9edee528f4d85e386b973f5b1508bf498fc110ffc7f5514f95d6cf9ae5b94a84a5362f4dd50d762a4ee57fcb6aa1e1dbd42e1e9aa9e44fbd719b152735ace898bd46f3354dbfe52a1c1ef531c72475f24ed1359d08fed244af0d7935b15274d498bddf8f9f2b))
(br 122
(pk 9 39 0xdc9a9711432412bad7ad67358deb9c829ad149b0b4a6ab3df90f1304e791baa91136fabeb3d8779c3ea535a4c7559d9e51344482774cf2a51e295bff6df51da7dc6b26b9880171c15a6ba6a2653b3f7e1ba13776837df84c7d506e87dceb2d475b169d94a3d52c450f91f5443ee4171a4eaa1ae43eabcc0ae34c9eeb51e3796892971129c99ab09b4f4766cbf212aa1d32c323dafac2b56d35a96361b2fea16a149b3eb3a1d866b6979a3a9657596d1b5a87cebc4124ae306bdb4a8ec25954e550458b49c48434aee9a38610ed61bf1356f7bdc124a43fa9b4eb82758c63a9ad7e7672428ea6942572dc637b64361ad5c6a5905aaef10dfffc174d4d52544c66caffe5af3623b60848e4ca2094eb21e98f5b5d43ed3eb5351b3da89bd4c136ffbbc27b8deea59af8a31a5095f9ab4b0ce688e32b572bda40d94a59d586df4bff51dbbcc33d1146a9bf70dffc67a305df91d61ba6f68953439f569f35e08b639130be37e75e28ceff9aef97ed355196d24da19f14d4763f)
(br 114
(pk 9 23 0x6d4d1da5df7fd8b92f3cb61c96aaa1f1fd863be0a1199841e42359c8da2c37c9e50dd3935f58453d4f572c335cb5f2fda3bfe332da48a692bdbf127143f17fd6a642f3c6cdd47608e4652a29df8bc6d35ea87092d96cd404a188ed7a63959cc12a6c53c1e51ddcab48e7f03c8777c3392847cd321bf3e4b78b011ac650fb547abf77d1935108d9c65e759d7eed6241f35d180b1aa2c050f1ac6dff49bbdab270eb0739ad1ce360f2146a0549f92b285a60929bd4ae61f6cd6a319293cd5160f7fd1ae8849efdad6e3ac5e365ad512a3608fe61879ff72c9d5402f2436d6bf53b53fe47eb62306388aff9b2bad48e6bbfeee5dbd503fa23faccd47a42b63b849b2df70fa6aa3114a743a68431d26d7178a8f443a14779a262aa7d660c5887d46b90ffcc36add0d7a642eb61a15df7fc5e9af52d374ef8b95885de2a4968a8c3f198cbe7)
(br 110
(br 121
(pk 8 21 0x21c96c4c5a692b3832452d7a84b543b49a78527cfb438ed1c49b545815c34dba1258af767045b881fc1613f9b304ce0ddce3b2e75abbf697399e75adc116a726ad1693eb740bcf19f1ef3982da545cf4cfe43c6ac314f8ab6ee08f5a7d8f1ba6f150916e48ce43e1e90a7739ba50ed4c7ab56ab04c3214676d0de2b3eb54983e9b4adc575100a6e1c87ef0db119d0eeb61b3e8d46eb51247a5e5349b54f04ca779bad2b979a4ec51fc5fff)
(pk 9 39 0xc1852bb1618f698dc54971afded39503ece9923d094e6a229dfaa5a125b43bcc1970794eb1e88a6eed1bb1c2a8e6629b04d71fd277996e0b79e54d865e304fa8a7cb462995079e7f29ed72e38b0caebf7085de55474a1954a3362b0fce2d56e6b8ca092db946c3c43ee3d03dba1e95dee7b0fa1da47f9a968a62e12cf237d50f909aa6d3508755ba5cef76b825cb64895f7b0639466a8d8b8bc3dde938f7ce52e819c30f2d374cf7bbce1be9cef372e28514e76979d1d27798a8798b3523972d114b7d6392d76d36f9de6478bc6693025091ef5d4f6979b3e93171bea8d7439e87b2771855ad50f24b65b1cd5a300a898269af24d73eda221f3a4e99622f1ebccb47f374a5310c72d07c5e5663c3f99572421923ed6286fce3dff86cd510e2bcf798cdf21e6e8f6021e6992a432b96ee48bc37e7bddc660fcbce0f0d99bd42602930bc71bad59f61b16175a1c670fdff49))
(br 194
(pk 0 0 0x0)
(br 106
(br 146
(pk 7 28 0x6fa1e9fd7ec367cd6372d80b1ec5758cec26d0ef14611962816fd135d8abdafd8fb46e2e6d933647b3e0c9d86bda9bf1304cc7acda24f1366850cf5a021788b3e9bf7e6d3b879de1eed8ace4499533e08546c5e3d29cf66ea3ac8ce0f718b84aedae1bf71645f0119dc6123d4d2d75cd46cc6c674787198444adfaf22e5ac5c62ff91ae3f0f56d460c995ff)
(br 182
(pk 8 31 0x1c6855aa1d37c5e9953cf62965709b214b83c67e2bbce4b5677fdf26b87dd600a8539d569f7ecda778e5ac162a6904850f2884360bb950f9abd6853510a691e1f1955689af4d66ac711e1e5a678776d2a2f5a96849b45bff959020f057083d4f59ce4650acd5263326ad72087ccf17be4ce7fdd675cd4fe6561536efa31ab1dd635ffeb61acda38fe89be50e6b9696d356a90c04e48ca3f)
(pk 9 37 0x6dd65735d0ab517e9303fad651db0debb6b5dac1ad5e6a36da372f2fc6d6eb2d536f78ce547f72968e5826560c927d56d2a4ded39c8735d152da6e0985d0564f109361a971b69cb14cae45e3b4984d2cd706a4a8e6977eeb05a6a60b8d6bfe60879fb178ec93bf50e15eb4d51d7969cde1568a63b5c69a31e546e3be5090796bff95b58c26d836af9770d72a843bf29aec13309362e490467cad66b97907a540f9a515670c982d777558bb68932b350ed045a1eac8dca83dc6e520a6bbc73c919df97ff20f72b1f39476fd904b41317592a5de6b8fe6dff1859f02e568714155fbb96e3b4d556d51f817705ff5cacaad95b8cb46bc5179ae1f208cdf21f90fb9c60dd89b78f2b55bfe3d60bdc3f1872b0fdeeab33dff35477e545c73615f932b57397140fdfcd5ac23b583f2b7b87eef7cb1534ec4d5ca556f462d32b3b877e5d5629698f30a4f82bf69c8f04c85eb5a8b87d56ef629c9824dcafdcc59ab59463f3142f63b8f4d76181be0a9654b0d7a04cef95d66bbff1ce59a9a94f82cb58ab63572b072d66c843e1ced304c193217c878ef864999bbcb439c52fced8c147c5aa4237791ac7243ee62adc04728cdad8265)))
(pk 8 35 0x1d795b3e339ac4c9db0b451c669aa32dc2a4be8b086f4a799d9bc2fbc88f8ecfb5bdf2b1fcb432b2a2e4b6d67c668ebd4d0af7deab5eb3147f1bb3e93472d17b6f1b7d1e78a2e1be563fa4f3d28c7a3e07890ec55269af71984c0479952dd26fccafce5b375f28718be6b5628e0f65612875ea8d4a6c2d7583da4efaa50b8a3b1f83d0be2b46fc6cbfcad0e125b0fec87f1effc1eb74a767d34b72a43f35d27c16657e70ae95a91e5efa81ec53794ebb6196d2e35e39959b7bbfe69bf405c612872da110fff19d896ac908ecca3fe65d5)))))))
(br 142
(br 188
(pk 8 26 0x634a173b1523ddf7ba021487c37c4ab7c4529ed7bc7167f6de6cafa0544d4ba93e938dd1ca2b24685d1fbc5343975597cd7614749f0f3ac2e754ba17e8b8deb894d9e2851de3c34457b98e11d6db8913ea6b7c5f26475f0ea4f3e3389349fe317ceb6eb7deac23e4ca4ef51ddf41e4656fa80a263397d9f2dcf5d5ece0ba15a28271b9528c7deeb7c2a160f3ad6e0cf19ea2fb5af7e1738fbc36d7239bb691c7c75ed8d73a9b4bc65ff8115eac2d72d6d758d72f29efa2def29af913227012a17cd789b4c998f28f98f57ed1bff7ebd198a511c5)
(br 72
(pk 7 22 0x3e5343f5886954aa622895bb1a837d9e2f7b96c338fed2bd46a2f1b0b5be535f4587b7e1eb926e8fedf416bd2aa8c743d360045d57da4694ca70d4aaa31b1d2fd0a4fa4f2fc44533ac54f56fdd81684650adf8bcbe5c1e8eba95e7374655bf271d67bff17f1ec569f)
(br 92
(pk 8 28 0x6a68f4a22fa9c539945293e069ee249f8f0f42cb73bc558ed97d5f3757a27e42b7d166c16f3b3e932dc3276c499870eda64f407c76b8759ea5064b7ac2f3ae6bfe14a13ac9a37ff3b738dbcd11fde129e968bf6f185228abaab2ddff3d0a4763a165bed723e3c0d174a282712c5d57c4d29ef1167aff909528883602b7d5d6d93c2905953643d6f0e978de652e1eaf388feaea4f96eab374be3af7404656102677ed99e75916dd42c786e3836943a0bff8290b5e909e73aa6d13743b5f558caa20b82c1fa36d195ea0ad70b7ad1c35a7dff77aa901623b1982caa52e3c650be8477a1ff88f3b313d16fe128a74e4cb1148da9cc792c650507dd6c2331fd8bbc74161ae0d4a568909a24a0b1943a917e4fc1386db717d08a4b5ee2e93ef5b2591dff6e2edf37)
(br 204
(br 68
(pk 8 23 0x17eeb35ca685b55d03e6a8c3be741f7e3cfb734e542c5bbaa1aaacbba62aa8d4cb71de329c739012f574b8d7518271d96b4fa3531ea7ed9c65e71aaac955bce2515c40b136fc6defc69736609a352eb9d94e6e975e9802aeadf12c9e46a62db9768a1d6878d1d6f8bdff1b0687a8c4a6dca8f40d2e2ea552faacdda631e368a23c163d3455be8d64f0878d63122df8d45c4b6487778ecd769f591797e556fb69941da6bf7b895a71143d1f29ed35cdb64ebb7c5b4a10ede691e8c759ebbc4a6dcb8d953bc54ca0fa8c6d6f8fe89bdb558f5dfff370ec47b92843dc45fffa8d01c52fd3465374529e9562cfbce3a67)
(pk 8 21 0x3b6ebac3e3a324b38b3e3bbd1bae3528bb08d94ead08fe1dc71bbff0df5011fe09d4a58c6fedd718a4772786ed9156bafcb70f46c3d2fef2378a39b77d0f3bf2af71b6b965548e3e7a8fe47b3b70d9d3d47bff1a535f86e52f3bdc3e3a6719fd22a6bf58eb3d35e9a9fc91fd0a61ab3afcc29a5077c91eacbbca97b9aed1428fea536192c2c54a37f015a029949de685afe5e8eaab428fedb9a63ffca5148d17bc745e3d38c9ce6e4796bccd145fac3bff3af17ce470f4d7c2ffdf8dea5154d1bab5efcdb8786c6e4a4d5f8964e615f97e6e89b8fac2e7b9de791aeeb8703c53be9c6db8dc7c3b8aaceeb43b3ef33b693a0f8aa143db3b09d652f3bdda43b0f67f141b898ea3ffc6858727acf5ff36b5c3e3a32dbe5f))
(pk 8 26 0x6e19d738ab09527bd6a5052378a695b416a654bdcf46ef7c8f2e1db0a96353ac87ce6784b7e75864b7c43d61bdf8ce7af7b20f4b9782a2e5fd2bdcf46cabde3f9eba245efa94a85d219a96143bddd62f06cbf18d4edcc4fe75b74c6fc8d5542d3bdf4371f076f7367468a54fd133d092a57e1eafcaa1dc6375544a3a1f38cdbdc3d2f58c3f90e2f1fd26329d8ce2db7caa212a10d3529b0ce93fbc1533b5c22c6bbecfbac673b35ca40a4263a14fb9da1d4cf71fd12b37af37e3a90b44fb63c612ab5c7f49d5887485c6dea3a9367c5ebfa54283b1ad2857258ff38ce07e26534245fe68ec2b5d10c39131fc9433c043b367a16b7470a6873ed4af31e85a4f67da4e48d3740dfa8d1d6151bccfe435bacaf51ffe5f)))))
(br 145
(pk 9 31 0x2a638aab290e9dbd4b3fb607b69af27c052a59e14fb21d0cb4be935917cf36bb680a5ba9d9c3bf5017677b6f58985b9fca909c6859cfeb6dd0bc76e36d44db7499ae24aa894543fd908a84e1d1287fab6ebdeec03c92a7d9cff883b2999360b73fb115363721999de1322e6b9bb4cdadf920d16d6729bcc1537cfe1da18571e15530f126ed9e59152d82cb5ea2f636a0d598b5ac1708a09f1a4e53f96dcde192d6d3dec87f6d0f3e4a87f7bbdf16dee1f6d07a4fde5d8ed0c2935c9f1e68725b536094d74c6eb3b75ab1c3457c799bbedb3c82c551c7634cf0f43ec68a6999fee8b78f06f79b3cd661b45ccfa62f36f5cb31f0a61c0d368733c5b3faba1e63ed53411e93e348f6a6c168b4d1b83eb343b13316639ba3de485259d5b56f402acd8a670312eb6051aae8954f6d597258f2cad03fad85f1296d12a49526c7ea59c929bed7d23c25c94c909d1c5cb70f1ea490b2a47430a42a17566c8ed63719f4964b917952d4cc3dbd288bb6e1236e296e2f29b5dde9a79ad4751a2e1219edc3a8df445763e19949e6332f8798a33d2d5bf1ae68afa1)
(br 133
(pk 8 22 0x124a9ae86fb65b7c99ec23b591aed517ac8ee9966f56eb13e64f91cce375ac867fed5762f467b517b088a9a2a871fc2a33fc99859d30b0b9ad843cb8daa0b6fa3b35d7635ed6fcb55e83b1f9ae0ff54f62e62de6aa8b4df8bbbf4210ac9ae339ada6ffdc7b75d8b134e83faeb546f6b955b5f28744c85ff45c45a7cb76fbe47e5f1795cd735b8deed2ff83fd51af12d8fe6ac715210cebf17a4ef971a15eed26b1fd6ea61a0b29)
(pk 9 33 0xb23ac1fd74521e54d0ad635c0b3717f32ba6482285de90c5bbdb115a4d72f8d2acf9a50946fcc4850acfac94c87eff955ee3eaf6ca238a2c60ec0beb45c4d4a2e0fd0c8452bd2acfa1d4d69d606b1faf7cdaa4255477e8b7baac6b9096d334e2a53388638540aa52d28a4f218fab2bd2f9b08eb3945b18ed561fbbaa6c564db55d6b61d529dc3e1949e431f41e5f44448b486df108526c677995cd6e32d884ea07b7eeb218a94b3c8bcb319f105b6a9be6ec6b8dc435675af2f3b3c8fd8f49966059b0dfae12538e1d99d4b6a02ca9edb4b157a5a0549d320f02f08bf1c371104da9767d6d5fa1132d2b52a5f7aebb4709f33f8b536ef0d7213586b68e87d8af5c651bf1f546a636f77ff14243ab68e7ec9f15c93f6c3a6742a3a7e5b84b6b1e3fb4fa4f8b2525b49dc6d3e3fa4fa17c9456a0b539a1ff16f54d8ec2bdf49d6a6a8c8ea5a2ff190d64675f8f508426b8a6fd75d4c89ffcd2ee3b8a1af7f6ffa8b5157b46ed712c5e5aad4763c8fa212a51d5e91d4a3a9952c7ad484fedba29cf16f323d2ab7c3ec4cc1b9eb6329b5daa778496b63014ff11298ff8a5ea95677a977cb5edbbed47799c1ec53b2221ba6a2dd)))))
(pk 0 0 0x0))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4.result
